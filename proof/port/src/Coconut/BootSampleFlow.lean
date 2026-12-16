import Coconut.BootSampleCommit

/-! BOOT commits LENGTH, without executing the newly exposed instruction in
that pass. Off BOOT, the extended circuit preserves the checked SAMPLE step. -/
namespace Coconut.BootSampleFlow

open SampleSlots BootSampleSlots

theorem sample_stationary {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : SampleCommit.Idle L v) (h0 : v (pc L 0) = 0) (h1 : v (pc L 1) = 0)
    (hx : -1 ≤ v (value L) ∧ v (value L) ≤ 1) (hb : 0 ≤ v (bit L) ∧ v (bit L) ≤ 1)
    (hw : ∀ i : Fin p, NoPELayout.workStart L.base ≤ i.val → v i = 0) :
    SampleCommit.step L theta v = v := by
  have ha := SampleFlow.amplify_range (v (reg L 7) - theta)
  have hg1 : gate 2 (SignedAmplify.amplify 10 (v (reg L 7) - theta) - v (value L)) 0 = 0 :=
    gate_zero (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hg2 : gate 2 ((SignedAmplify.amplify 10 (v (reg L 7) - theta) + 1) / 2 - v (bit L)) 0 = 0 :=
    gate_zero (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hz : relu (0 - v (bit L)) = 0 := relu_of_nonpos (by linarith)
  have ho : relu (0 + v (bit L) - 1) = 0 := relu_of_nonpos (by linarith)
  have h9 := hv 9 (by decide)
  have h10 := hv 10 (by decide)
  have h11 := hv 11 (by decide)
  have h12 := hv 12 (by decide)
  have h13 := hv 13 (by decide)
  have h14 := hv 14 (by decide)
  have corr (j : Fin 10) : SampleCommit.corrections L theta v j = 0 := by
    have hz' : relu (-v (bit L)) = 0 := by simpa using hz
    have ho' : relu (v (bit L) - 1) = 0 := by simpa using ho
    simp only [SampleCommit.corrections, h0, h1, hg1, hg2, zero_sub, zero_add, hz', ho',
      show relu (0 : ℝ) = 0 by norm_num [relu], zero_div, ite_self]
  funext i
  by_cases hi : NoPELayout.workStart L.base ≤ i.val
  · simp [SampleCommit.step, SampleCommit.finish, hi, hw i hi]
  · simp only [SampleCommit.step, SampleCommit.finish, if_neg hi, corr, h12, h13, h14,
      sub_zero, add_zero, mul_zero]
    by_cases h : i = reg L 11
    · subst i; simp [h11]
    · by_cases hz : i = reg L 12 ∨ i = reg L 13 ∨ i = reg L 14
      · rcases hz with he | he | he <;> subst i <;> simp [h12, h13, h14]
      · simp [h, hz]

theorem profile_pc {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) (j : Fin 4) :
    BootTransition.profile L.base c f b (pc L j) = if b ∧ j = 0 then 1 else 0 := by
  have hlo := pc_high L j
  have hf := BootTransition.high_ne_reg L.base (pc L j) (by omega)
  have hb : pc L j ≠ BootTransition.pcBoot L.base := (boot_ne_pc L j).symm
  have hd : pc L j ≠ Initialization.constant L.base.base := by
    intro he
    have h := congrArg Fin.val he
    have hl := pc_low L j
    change (pc L j).val = NoPELayout.digitalStart L.base at h
    omega
  cases b <;> simp [BootTransition.profile, BosRead.unit, hf, hd, ← pc_length, hb]

theorem profile_idle {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    SampleCommit.Idle L (BootTransition.profile L.base c f b) := by
  intro j hj
  have h := BootTransition.profile_front L.base c f b j
  have h0 : j ≠ 0 := by intro he; subst j; norm_num [Fin.coe_ofNat_eq_mod] at hj
  have h6 : j ≠ 6 := by intro he; subst j; norm_num [Fin.coe_ofNat_eq_mod] at hj
  have h7 : j ≠ 7 := by intro he; subst j; norm_num [Fin.coe_ofNat_eq_mod] at hj
  simpa only [if_neg h0, if_neg h6, if_neg h7] using! h

theorem profile_analog {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool)
    (j : Fin L.base.analogCount) : BootTransition.profile L.base c f b (NoPELayout.analog L.base j) = 0 := by
  have h := NoPELayout.analog_range L.base j
  have ha := LengthCompare.vlen_high L.base
  rw [NoPELayout.vlen_index] at ha
  have hlo : 17 ≤ (NoPELayout.analog L.base j).val := by omega
  have hf := BootTransition.high_ne_reg L.base _ hlo
  have hb : NoPELayout.analog L.base j ≠ BootTransition.pcBoot L.base := by
    intro he
    have hv := congrArg Fin.val he
    change (NoPELayout.analog L.base j).val = (boot L).val at hv
    have := boot_low L
    unfold NoPELayout.analogStart NoPELayout.shadowStart at h
    omega
  have hc : NoPELayout.analog L.base j ≠ pc L 0 := by
    intro he; have := congrArg Fin.val he; have := pc_low L 0
    unfold NoPELayout.analogStart NoPELayout.shadowStart at h
    omega
  have hd : NoPELayout.analog L.base j ≠ Initialization.constant L.base.base := by
    rw [← NoPELayout.dconst_eq]
    exact (NoPELayout.digital_ne_analog L.base _ j).symm
  cases b <;> simp [BootTransition.profile, BosRead.unit, hf, hb, ← pc_length, hc, hd]

theorem profile_work {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) (i : Fin p)
    (hi : NoPELayout.workStart L.base ≤ i.val) : BootTransition.profile L.base c f b i = 0 := by
  have hh := NoPELayout.firstWork_high L.base
  change 75 ≤ NoPELayout.workStart L.base at hh
  have hf := BootTransition.high_ne_reg L.base i (by omega)
  have hb : i ≠ BootTransition.pcBoot L.base := by
    intro he
    have hv := congrArg Fin.val he
    change i.val = (boot L).val at hv
    have := boot_before L
    omega
  have hc : i ≠ pc L 0 := by intro he; have := congrArg Fin.val he; have := pc_before L 0; omega
  have hd : i ≠ Initialization.constant L.base.base := by
    intro he
    have h := congrArg Fin.val he
    have := L.base.digital_ge
    change i.val = NoPELayout.digitalStart L.base at h
    unfold NoPELayout.workStart NoPELayout.analogStart NoPELayout.shadowStart at hi
    omega
  cases b <;> simp [BootTransition.profile, BosRead.unit, hf, hb, ← pc_length, hc, hd]

/-- This identifies the old 43-block circuit's missing BOOT transition at the
source level. Its initialized BOOT profile is stationary, not a LENGTH entry. -/
theorem old_sample_boot {p : ℕ} (L : Layout p) (c theta : ℚ) (f : ℝ) :
    SampleCommit.step L theta (BootTransition.profile L.base c f false) = BootTransition.profile L.base c f false := by
  apply sample_stationary L theta _ (profile_idle L c f false)
  · exact profile_pc L c f false 0
  · exact profile_pc L c f false 1
  · have hv : BootTransition.profile L.base c f false (value L) = 0 := profile_analog L c f false _
    rw [hv]; norm_num
  · have hv : BootTransition.profile L.base c f false (bit L) = 0 := profile_analog L c f false _
    rw [hv]; norm_num
  · exact profile_work L c f false

theorem step_boot {p : ℕ} (L : Layout p) (c theta : ℚ) (f : ℝ) :
    BootSampleCommit.step L theta (BootTransition.profile L.base c f false) = BootTransition.profile L.base c f true := by
  funext i
  simp only [BootSampleCommit.step, old_sample_boot]
  have hb : BootTransition.profile L.base c f false (boot L) = 1 := BootTransition.profile_boot L.base c f false
  rw [hb]
  by_cases hi : i = boot L
  · subst i
    simp only [hb, show relu 1 = (1 : ℝ) by norm_num [relu], sub_self]
    exact (BootTransition.profile_boot L.base c f true).symm
  · by_cases hc : i = pc L 0
    · subst i
      simp [hi, profile_pc, relu]
    · simp only [if_neg hi, if_neg hc]
      have hbo : i ≠ BootTransition.pcBoot L.base := hi
      simp [BootTransition.profile, BosRead.unit, ← pc_length, hbo, hc]

theorem run_boot {p : ℕ} (L : Layout p) (c theta : ℚ) (f : ℝ) :
    Groups.run (BootSampleCommit.groups L theta) (BootTransition.profile L.base c f false) =
      BootTransition.profile L.base c f true := by
  rw [BootSampleCommit.compiled_step L theta _ (BootTransition.profile_front L.base c f false 0)
    (profile_idle L c f false), step_boot]

end Coconut.BootSampleFlow
