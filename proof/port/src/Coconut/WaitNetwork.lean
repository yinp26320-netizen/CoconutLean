import Coconut.WaitState

/-! WAIT uses the existing 44-block network, the complete inclusive caches,
and both full POST-LNs in every reading and computation block. -/
namespace Coconut.WaitNetwork

open SampleSlots BootSampleNetwork WaitClock WaitState

/-- Ready and old C=0 suffice for the reading cancellation; I and the clock
may be active. Every old and current KV entry remains in the denominator. -/
theorem reading_tail {p t : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (gs : List (Groups.Group p 2))
    (past : CausalNetwork.Caches (withTail L eps K c heps gs) t)
    (hh : past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0) (v : Vec p)
    (hr : Initialization.Ready L.base.base v) (hc : v (reg L 9) = 0)
    {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (withTail L eps K c heps gs) past (a • pair v)).1 = b • pair (Groups.run gs v) := by
  have hraw : BosRead.raw L.base.base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw L.base.base _ (Initialization.ready_smul L.base.base _ v hr)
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

theorem pass_step {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hth : -1 ≤ (theta : ℝ) ∧ (theta : ℝ) ≤ 1)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (m : ℕ) (v : Vec p) (hv : Waiting L m v)
    {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).1 = b • pair (step L v) := by
  obtain ⟨b, hp, he⟩ := reading_tail L eps K c heps hK (BootSampleCommit.groups L theta) past hh v hv.ready hv.capture ha
  rw [WaitCompile.compiled_wait L theta v hv.clean hv.waiting hv.carrier hv.box
    (waiting_clock_bounds L m v hv) hth] at he
  exact ⟨b, hp, he⟩

theorem ordinary_paired {p : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hth : -1 ≤ (theta : ℝ) ∧ (theta : ℝ) ≤ 1) (m : ℕ) (v : Vec p) (hv : Waiting L m v)
    (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      Groups.runBlocks eps K (((SampleOrdinary.program L theta ++ [BootSampleCommit.flag L]).take k).map (SampleOrdinary.compile L))
        (a • pair (clocked L v)) = b • pair (clocked L v) := by
  let gs := ((SampleOrdinary.program L theta ++ [BootSampleCommit.flag L]).take k).map (SampleOrdinary.compile L)
  refine ⟨Groups.runScale eps K gs a (clocked L v), Groups.runScale_pos eps K heps hK gs ha _, ?_⟩
  rw [Groups.runBlocks_pair (by have := L.base.base.room; omega) eps K heps hK gs ha]
  rw [WaitCompile.ordinary_prefix L theta v hv.clean hv.waiting hv.carrier hv.box (waiting_clock_bounds L m v hv) hth k]

theorem pass_birth_zero {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (v : Vec p) (hr : Initialization.Ready L.base.base v)
    {a : ℝ} (ha : 0 < a) (head : Fin 2) :
    let kv := (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).2.2.1 head (Fin.last t)
    kv.key = 0 ∧ kv.value = 0 := by
  have hraw : BosRead.raw L.base.base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw L.base.base _ (Initialization.ready_smul L.base.base _ v hr)
  change let y := (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps) past.1 (a • pair v)).1
    let kv := (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base.base eps K c heps) past.2.1 y).2 head (Fin.last t)
    kv.key = 0 ∧ kv.value = 0
  rw [BosProtocol.inactive_paired L.base.base.reader.base eps K heps hK _ ha v hh.1 hraw]
  dsimp only
  rw [ReaderPadding.initial_step_zero, InitProtocol.step_birth, ← pair_smul]
  exact ReadoutFeedback.ready_birth_zero L.base.base _ (Initialization.ready_smul L.base.base _ v hr) _

end Coconut.WaitNetwork
