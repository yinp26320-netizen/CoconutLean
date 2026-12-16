import Coconut.BootSampleFlow

/-! A single fixed 44-block network for both raw prefill and feedback.
Its first two layers are the actual NoPE readers; no cache conversion is used. -/
namespace Coconut.BootSampleNetwork

open SampleSlots BootSampleSlots

def withTail {p : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (gs : List (Groups.Group p 2)) :
    CausalNetwork.Network p 2 p 2 :=
  BosRead.parameters L.base.base.reader.base eps K heps ::
    ReaderPadding.initial L.base.base eps K c heps :: BootNetwork.tail L.base eps K heps gs

def network {p : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) : CausalNetwork.Network p 2 p 2 :=
  withTail L eps K c heps (BootSampleCommit.groups L theta)

theorem fixed_depth {p : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) :
    (network L eps K c theta heps).length = 44 := by
  simp [network, withTail, BootNetwork.tail, BootSampleCommit.fixed_groups]

def EqualHeads {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t) : Prop :=
  past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0

theorem pass_heads {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t) (x : Phys p)
    (hh : EqualHeads L eps K c theta heps past) :
    EqualHeads L eps K c theta heps (CausalNetwork.pass (network L eps K c theta heps) past x).2 := by
  refine ⟨BosProtocol.write_equal L.base.base.reader.base eps K heps _ _ hh.1, ?_⟩
  change appendKV (past.2.1 1) (bornKV (EosRead.head L.base.base.reader true) _) =
    appendKV (past.2.1 0) (bornKV (EosRead.head L.base.base.reader false) _)
  rw [hh.2]
  rfl

theorem pass_sample {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (v : Vec p)
    (hr : Initialization.Ready L.base.base v) (hv : SampleCommit.Idle L v) (h0 : v (reg L 0) = 1)
    (hb : v (boot L) = 0) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).1 = b • pair (SampleCommit.step L theta v) := by
  obtain ⟨b, hp, he⟩ := SampleNetwork.reading_tail L eps K c heps hK (BootSampleCommit.groups L theta) past hh v hr hv ha
  rw [BootSampleCommit.compiled_step L theta v h0 hv, BootSampleCommit.step_sample L theta v hb] at he
  exact ⟨b, hp, he⟩

theorem prefill_tail {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (gs : List (Groups.Group p 2)) (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    let a := nextScale eps K (Initialization.matrix L.base.base c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 (BosBounds.kappa p eps K n)
      (BosBounds.profile L.base.base.reader.base (tokens (Fin.last n)) n)
    (Prefill.prefill (withTail L eps K c heps gs) seed (fun j => BosProtocol.embed L.base.base.reader.base (tokens j))).hidden =
      Groups.runScale eps K gs a (BootTransition.profile L.base c (BosRead.fingerprint n) false) •
        pair (Groups.run gs (BootTransition.profile L.base c (BosRead.fingerprint n) false)) := by
  dsimp only
  have htail (x : AttentionPrefix.Stream p) (k : ℕ) :
      CausalNetwork.full (withTail L eps K c heps gs) x k =
        Groups.runBlocks eps K gs
          (CausalNetwork.full (ReadoutFeedback.network L.base.base eps K c heps) x k) := by
    let front (r : ℕ) := AttentionBlock.full
      (BosRead.parameters (r := r) L.base.base.reader.base eps K heps) x
    have hb : front 2 = front 0 := funext fun j =>
      ReaderPadding.bos_full_extra (r := 2) (s := 0) L.base.base.reader.base eps K heps x j
    have hi := ReaderPadding.initial_full_zero (r := 2) L.base.base eps K c heps (front 2) k
    have hread := hi.trans (congrArg (fun y =>
      AttentionBlock.full (Initialization.parameters L.base.base eps K c heps) y k) hb)
    exact (BootNetwork.tail_full L.base eps K heps gs
      (AttentionBlock.full (ReaderPadding.initial (r := 2) L.base.base eps K c heps) (front 2)) k).trans
      (congrArg (Groups.runBlocks eps K gs) hread)
  have he := ReadoutFeedback.prefill_formula L.base.base eps K c heps hK seed tokens ht
  rw [Prefill.prefill_hidden, CausalNetwork.prefix_eq_full] at he ⊢
  rw [htail]
  rw [he, Groups.runBlocks_pair (by have := L.base.base.room; omega) eps K heps hK gs
    (nextScale_pos heps hK _ _ _ (BosBounds.kappa_pos heps hK n) _)]
  rfl

theorem prefill_profile {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ a : ℝ, 0 < a ∧
      (Prefill.prefill (network L eps K c theta heps) seed (fun j => BosProtocol.embed L.base.base.reader.base (tokens j))).hidden =
        a • pair (BootTransition.profile L.base c (BosRead.fingerprint n) true) := by
  have he := prefill_tail L eps K c heps hK (BootSampleCommit.groups L theta) seed tokens ht
  dsimp only at he
  rw [BootSampleFlow.run_boot] at he
  refine ⟨_, ?_, he⟩
  exact Groups.runScale_pos eps K heps hK _ (nextScale_pos heps hK _ _ _ (BosBounds.kappa_pos heps hK n) _) _

theorem continue_heads {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (seed : Phys p) (x : Fin n → Phys p) (k : ℕ) :
    EqualHeads L eps K c theta heps
      (Prefill.continueRun (network L eps K c theta heps) (Prefill.prefill (network L eps K c theta heps) seed x) k).caches := by
  unfold EqualHeads
  rw [Prefill.continue_caches]
  exact ⟨rfl, rfl⟩

end Coconut.BootSampleNetwork
