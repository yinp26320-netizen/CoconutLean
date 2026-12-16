import Coconut.SampleFlow

/-! Two actual nonzero reading blocks, the two clock blocks, 38 ordinary
groups and one simultaneous final commit. No runtime logical state is added. -/
namespace Coconut.SampleNetwork

open SampleSlots SampleCommit

def network {p : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) : CausalNetwork.Network p 2 p 2 :=
  BosRead.parameters L.base.base.reader.base eps K heps ::
    ReaderPadding.initial L.base.base eps K c heps ::
    BootNetwork.tail L.base eps K heps (groups L theta)

theorem fixed_depth {p : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) :
    (network L eps K c theta heps).length = 43 := by
  simp [network, BootNetwork.tail, fixed_groups]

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

/-- The actual two reading blocks followed by any finite computation tail. -/
theorem reading_tail {p t : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (gs : List (Groups.Group p 2))
    (past : CausalNetwork.Caches (BosRead.parameters L.base.base.reader.base eps K heps ::
      ReaderPadding.initial L.base.base eps K c heps :: BootNetwork.tail L.base eps K heps gs) t)
    (hh : past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0) (v : Vec p)
    (hr : Initialization.Ready L.base.base v) (hv : Idle L v)
    {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (BosRead.parameters L.base.base.reader.base eps K heps ::
        ReaderPadding.initial L.base.base eps K c heps :: BootNetwork.tail L.base eps K heps gs)
        past (a • pair v)).1 = b • pair (Groups.run gs v) := by
  have hraw : BosRead.raw L.base.base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw L.base.base _ (Initialization.ready_smul L.base.base _ v hr)
  have hc : v (Initialization.slot L.base.base 9) = 0 := hv 9 (by decide)
  change ∃ b, 0 < b ∧
    (CausalNetwork.pass (BootNetwork.tail L.base eps K heps gs) past.2.2
      (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base.base eps K c heps) past.2.1
        (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps) past.1 (a • pair v)).1).1).1 =
        b • pair (Groups.run gs v)
  rw [BosProtocol.inactive_paired L.base.base.reader.base eps K heps hK _ ha v hh.1 hraw,
    ReaderPadding.initial_step_zero,
    ReadoutFeedback.inactive_initialized L.base.base eps K c heps hK _ hh.2 v hr hc
      (BosProtocol.gainScale_pos heps hK ha v)]
  let a' := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v
  have ha' : 0 < a' := BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ha v) v
  refine ⟨Groups.runScale eps K gs a' v, Groups.runScale_pos eps K heps hK _ ha' v, ?_⟩
  rw [BootNetwork.tail_pass, Groups.runBlocks_pair (by have := L.base.base.room; omega) eps K heps hK _ ha']

/-- Already-initialized idle entry is explicit. Both real reading heads cancel
on this domain; this theorem does not assert a query or raw-prompt loader. -/
theorem pass_step {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (v : Vec p)
    (hr : Initialization.Ready L.base.base v) (hv : Idle L v) (h0 : v (reg L 0) = 1)
    {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).1 = b • pair (step L theta v) := by
  obtain ⟨b, hb, he⟩ := reading_tail L eps K c heps hK (groups L theta) past hh v hr hv ha
  rw [compiled_step L theta v h0 hv] at he
  exact ⟨b, hb, he⟩

end Coconut.SampleNetwork
