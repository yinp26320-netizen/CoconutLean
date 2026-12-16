import Coconut.ReadyCommit

/-! A dedicated fixed READY/WAIT query network with the actual first two
readers. It has its own cache type; the old 44-block network is unchanged.
The caller's request, saved bank and prepared dyadic seed remain entry data. -/
namespace Coconut.ReadyNetwork

open ReadySlots ReadyReset SampleSlots WaitClock WaitState

structure Prepared {p : ℕ} (L : ReadySlots.Layout p) (m : ℕ) (v : Vec p) : Prop where
  initialized : Initialization.Ready L.base.base.base v
  carrier : v (reg L.base 0) = 1
  branch : v (ready L) = 1
  waiting : v (reg L.base 10) = 0
  capture_zero : v (reg L.base 9) = 0
  clock : v (reg L.base 11) = 0
  query : 0 ≤ v (qprep L) ∧ v (qprep L) ≤ 1 / 4
  seed : v (seedprep L) = WaitClock.seed m
  saved : ∀ i, Shadow L i → -1 ≤ v i ∧ v i ≤ 1

def network {p : ℕ} (L : ReadySlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) : CausalNetwork.Network p 2 p 2 :=
  BootSampleNetwork.withTail L.base eps K c heps (ReadyCommit.groups L)

theorem fixed_depth {p : ℕ} (L : ReadySlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) :
    (network L eps K c heps).length = width L + 5 := by
  simp [network, BootSampleNetwork.withTail, BootNetwork.tail, ReadyCommit.fixed_groups]

def EqualHeads {p t : ℕ} (L : ReadySlots.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (past : CausalNetwork.Caches (network L eps K c heps) t) : Prop :=
  past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0

theorem pass_heads {p t : ℕ} (L : ReadySlots.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (past : CausalNetwork.Caches (network L eps K c heps) t) (x : Phys p)
    (hh : EqualHeads L eps K c heps past) :
    EqualHeads L eps K c heps (CausalNetwork.pass (network L eps K c heps) past x).2 := by
  refine ⟨BosProtocol.write_equal L.base.base.base.reader.base eps K heps _ _ hh.1, ?_⟩
  change appendKV (past.2.1 1) (bornKV (EosRead.head L.base.base.base.reader true) _) =
    appendKV (past.2.1 0) (bornKV (EosRead.head L.base.base.base.reader false) _)
  rw [hh.2]
  rfl

theorem prepared_waiting {p : ℕ} (L : ReadySlots.Layout p) (m : ℕ) (v : Vec p) (hv : Prepared L m v) :
    Waiting L.base m (reset L v) := reset_waiting L m v hv.carrier hv.query hv.seed hv.saved

theorem pass_ready {p t : ℕ} (L : ReadySlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c heps) t)
    (hh : EqualHeads L eps K c heps past) (m : ℕ) (v : Vec p) (hv : Prepared L m v)
    {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ (CausalNetwork.pass (network L eps K c heps) past (a • pair v)).1 = b • pair (reset L v) := by
  obtain ⟨b, hb, he⟩ := WaitNetwork.reading_tail L.base eps K c heps hK (ReadyCommit.groups L) past hh v hv.initialized hv.capture_zero ha
  rw [ReadyCommit.compiled_ready L v hv.carrier hv.branch hv.waiting hv.clock] at he
  exact ⟨b, hb, he⟩

theorem pass_wait {p t : ℕ} (L : ReadySlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c heps) t)
    (hh : EqualHeads L eps K c heps past) (m : ℕ) (v : Vec p) (hv : Waiting L.base m v)
    {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ (CausalNetwork.pass (network L eps K c heps) past (a • pair v)).1 = b • pair (step L.base v) := by
  obtain ⟨b, hb, he⟩ := WaitNetwork.reading_tail L.base eps K c heps hK (ReadyCommit.groups L) past hh v hv.ready hv.capture ha
  rw [ReadyCommit.compiled_wait L v hv.box hv.carrier hv.waiting (waiting_clock_bounds L.base m v hv)] at he
  exact ⟨b, hb, he⟩

/-- Equality of reader-head histories is inherited from this network's own
complete prefill and feedback, for arbitrary finite input prefixes. -/
theorem continue_heads {p n : ℕ} (L : ReadySlots.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (seed : Phys p) (x : Fin n → Phys p) (k : ℕ) :
    EqualHeads L eps K c heps
      (Prefill.continueRun (network L eps K c heps) (Prefill.prefill (network L eps K c heps) seed x) k).caches := by
  unfold EqualHeads
  rw [Prefill.continue_caches]
  exact ⟨rfl, rfl⟩

/-- Generated zero KV are still appended inclusively, not filtered out. -/
theorem pass_birth_zero {p t : ℕ} (L : ReadySlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c heps) t)
    (hh : EqualHeads L eps K c heps past) (v : Vec p) (hr : Initialization.Ready L.base.base.base v)
    {a : ℝ} (ha : 0 < a) (head : Fin 2) :
    let kv := (CausalNetwork.pass (network L eps K c heps) past (a • pair v)).2.2.1 head (Fin.last t)
    kv.key = 0 ∧ kv.value = 0 := by
  have hraw : BosRead.raw L.base.base.base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw L.base.base.base _ (Initialization.ready_smul L.base.base.base _ v hr)
  change let y := (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.base.reader.base eps K heps) past.1 (a • pair v)).1
    let kv := (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base.base.base eps K c heps) past.2.1 y).2 head (Fin.last t)
    kv.key = 0 ∧ kv.value = 0
  rw [BosProtocol.inactive_paired L.base.base.base.reader.base eps K heps hK _ ha v hh.1 hraw]
  dsimp only
  rw [ReaderPadding.initial_step_zero, InitProtocol.step_birth, ← pair_smul]
  exact ReadoutFeedback.ready_birth_zero L.base.base.base _ (Initialization.ready_smul L.base.base.base _ v hr) _

def exampleLayout : ReadySlots.Layout 169 where
  base := {
    base := {
      base := {
        reader := { base := ⟨by decide, 13, by decide⟩, room := by decide }
        states := 1
        controls := 11
        controls_ge := by decide
        room := by decide }
      digitalCount := 3
      digital_ge := by decide
      shadowCount := 1
      analogCount := 40
      analog_ge := by decide
      room := by decide }
    controls_ge := by decide
    work_ge := by decide }
  room := by decide

theorem example_sizes (eps K c : ℚ) (heps : 0 < eps) :
    (network exampleLayout eps K c heps).length = 85 ∧
    Fintype.card (Fin 169 ⊕ Fin 169) = 338 ∧ Fintype.card (Hidden 169 2) = 340 := by
  refine ⟨?_, by simp, by simp [Hidden]⟩
  rw [fixed_depth]
  rfl

end Coconut.ReadyNetwork
