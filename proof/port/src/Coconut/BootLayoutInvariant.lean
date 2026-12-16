import Coconut.BootFeedback

/-! The corrected BOOT fragment preserves arbitrary persistent digital,
shadow and analogue data. These statements do not assume Dret is empty. -/
namespace Coconut.BootLayoutInvariant

open BootTransition Initialization

def DataRegion {p : ℕ} (L : BootTransition.Layout p) (i : Fin p) : Prop :=
  NoPELayout.digitalStart L ≤ i.val ∧ i.val < NoPELayout.workStart L

theorem digital_data {p : ℕ} (L : BootTransition.Layout p) (j : Fin L.digitalCount) : DataRegion L (NoPELayout.digital L j) := by
  have hj := NoPELayout.digital_range L j
  unfold DataRegion NoPELayout.workStart NoPELayout.analogStart
  omega
theorem shadow_data {p : ℕ} (L : BootTransition.Layout p) (j : Fin L.shadowCount) : DataRegion L (NoPELayout.shadow L j) := by
  have hj := NoPELayout.shadow_range L j
  unfold DataRegion NoPELayout.workStart
  have hs : NoPELayout.digitalStart L ≤ NoPELayout.shadowStart L := by simp [NoPELayout.shadowStart]
  omega
theorem analog_data {p : ℕ} (L : BootTransition.Layout p) (j : Fin L.analogCount) : DataRegion L (NoPELayout.analog L j) := by
  have hj := NoPELayout.analog_range L j
  unfold DataRegion
  have hs : NoPELayout.digitalStart L ≤ NoPELayout.analogStart L := by
    simp only [NoPELayout.analogStart, NoPELayout.shadowStart]
    omega
  omega

theorem data_unwritten {p : ℕ} (L : BootTransition.Layout p) (i : Fin p) (hi : DataRegion L i) : i ∉ writes L := by
  have hc := L.base.controls_ge
  have hd := Initialization.constant_large L.base
  simp only [DataRegion, NoPELayout.digitalStart, constant] at hi
  simp only [constant] at hd
  simp only [writes, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    reg, slot, EosRead.slot, Fin.coe_ofNat_eq_mod, pcBoot, pcLength, work, NoPELayout.firstWork, boot]
  norm_num
  omega

theorem run_data {p : ℕ} (L : BootTransition.Layout p) (v : Vec p) (i : Fin p) (hi : DataRegion L i) :
    Groups.run (groups L) v i = v i := run_keeps L v i (data_unwritten L i hi)

theorem run_dret {p : ℕ} (L : BootTransition.Layout p) (v : Vec p) :
    Groups.run (groups L) v (NoPELayout.dret L) = v (NoPELayout.dret L) :=
  run_data L v _ (digital_data L _)

theorem run_dreq {p : ℕ} (L : BootTransition.Layout p) (v : Vec p) :
    Groups.run (groups L) v (NoPELayout.dreq L) = v (NoPELayout.dreq L) :=
  run_data L v _ (digital_data L _)

/-- Actual downstream physical blocks preserve all data with one positive
common scale, rather than asserting physical coordinate identity across LN. -/
theorem tail_data {p t : ℕ} (L : BootTransition.Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (BootNetwork.tail L eps K heps (groups L)) t)
    {a : ℝ} (ha : 0 < a) (v : Vec p) :
    ∃ b : ℝ, 0 < b ∧ ∀ i : Fin p, DataRegion L i →
      (CausalNetwork.pass (BootNetwork.tail L eps K heps (groups L)) past (a • pair v)).1 (.inl i) = b * v i := by
  refine ⟨Groups.runScale eps K (groups L) a v, Groups.runScale_pos eps K heps hK _ ha v, ?_⟩
  intro i hi
  rw [BootNetwork.tail_pair L eps K heps hK past ha]
  change Groups.runScale eps K (groups L) a v * Groups.run (groups L) v i = _
  rw [run_data L v i hi]

/-- At an initialized, noncapturing entry both reading blocks cancel their
attention exactly. Arbitrary Dret, Dreq, shadows and analogue values survive
the complete six-block pass, with the actual positive common LN scale. -/
theorem initialized_pass_data {p t : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (BootNetwork.network L eps K c heps) t)
    (hh : past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0)
    (v : Vec p) (hv : Ready L.base v) (hc : v (slot L.base 9) = 0)
    {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ i : Fin p, DataRegion L i →
      (CausalNetwork.pass (BootNetwork.network L eps K c heps) past (a • pair v)).1 (.inl i) = b * v i := by
  have hraw : BosRead.raw L.base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw L.base _ (ready_smul L.base _ v hv)
  change ∃ b, 0 < b ∧ ∀ i, DataRegion L i →
    (CausalNetwork.pass (BootNetwork.tail L eps K heps (groups L)) past.2.2
      (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base eps K c heps) past.2.1
        (AttentionBlock.step (BosRead.parameters (r := 2) L.base.reader.base eps K heps) past.1 (a • pair v)).1).1).1 (.inl i) = b * v i
  rw [BosProtocol.inactive_paired L.base.reader.base eps K heps hK _ ha v hh.1 hraw,
    ReaderPadding.initial_step_zero,
    ReadoutFeedback.inactive_initialized L.base eps K c heps hK _ hh.2 v hv hc
      (BosProtocol.gainScale_pos heps hK ha v)]
  exact tail_data L eps K heps hK _
    (BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ha v) v) v

end Coconut.BootLayoutInvariant
