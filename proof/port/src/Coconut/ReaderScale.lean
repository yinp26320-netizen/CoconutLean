import Coconut.ScaleProfile

/-! The exact positive scale through both actual readers and an arbitrary
fixed tail, in the initialized C=0 domain. Caches are never shortened. -/
namespace Coconut.ReaderScale

theorem tail_pair {p t : ℕ} (L : SampleSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (gs : List (Groups.Group p 2))
    (past : CausalNetwork.Caches (BootSampleNetwork.withTail L eps K c heps gs) t)
    (hh : past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0) (v : Vec p)
    (hr : Initialization.Ready L.base.base v) (hc : v (SampleSlots.reg L 9) = 0)
    {a : ℝ} (ha : 0 < a) :
    (CausalNetwork.pass (BootSampleNetwork.withTail L eps K c heps gs) past (a • pair v)).1 =
      Groups.runScale eps K gs (BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v) v •
        pair (Groups.run gs v) := by
  have hraw : BosRead.raw L.base.base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw L.base.base _ (Initialization.ready_smul L.base.base _ v hr)
  change (CausalNetwork.pass (BootNetwork.tail L.base eps K heps gs) past.2.2
      (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base.base eps K c heps) past.2.1
        (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps) past.1 (a • pair v)).1).1).1 = _
  rw [BosProtocol.inactive_paired L.base.base.reader.base eps K heps hK _ ha v hh.1 hraw,
    ReaderPadding.initial_step_zero,
    ReadoutFeedback.inactive_initialized L.base.base eps K c heps hK _ hh.2 v hr hc
      (BosProtocol.gainScale_pos heps hK ha v),BootNetwork.tail_pass,
    Groups.runBlocks_pair (by have := L.base.base.room; omega) eps K heps hK _
      (BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ha v) v)]

end Coconut.ReaderScale
