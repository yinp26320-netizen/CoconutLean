import Coconut.SampleHandoff

/-! Reuse the completed active-carrier temporary after all 38 SAMPLE groups.
BOOT remains a distinct persistent coordinate and the sole commit is last. -/
namespace Coconut.BootSampleSlots

open SampleSlots

def boot {p : ℕ} (L : Layout p) : Fin p := BootTransition.pcBoot L.base

theorem boot_low {p : ℕ} (L : Layout p) : (boot L).val < NoPELayout.digitalStart L.base := by
  have := L.controls_ge
  change 24 + L.base.base.states < 24 + L.base.base.states + L.base.base.controls
  omega

theorem boot_high {p : ℕ} (L : Layout p) : 24 ≤ (boot L).val := by
  change 24 ≤ 24 + L.base.base.states
  omega

theorem boot_before {p : ℕ} (L : Layout p) : (boot L).val < NoPELayout.workStart L.base := by
  have := boot_low L
  unfold NoPELayout.workStart NoPELayout.analogStart NoPELayout.shadowStart
  omega

@[simp] theorem boot_ne_pc {p : ℕ} (L : Layout p) (j : Fin 4) : boot L ≠ pc L j := by
  intro he
  have hv := congrArg Fin.val he
  change 24 + L.base.base.states = 24 + L.base.base.states + pcOffset j at hv
  unfold pcOffset at hv
  split_ifs at hv <;> omega

@[simp] theorem boot_ne_reg {p : ℕ} (L : Layout p) (j : Fin 17) : boot L ≠ reg L j := by
  have hb := boot_high L
  have hj := j.isLt
  intro he
  have hv := congrArg Fin.val he
  change (boot L).val = j.val at hv
  omega

@[simp] theorem boot_ne_value {p : ℕ} (L : Layout p) : boot L ≠ value L := by
  have hb := boot_low L
  intro he
  have hv := congrArg Fin.val he
  change (boot L).val = NoPELayout.analogStart L.base at hv
  unfold NoPELayout.analogStart NoPELayout.shadowStart at hv
  omega

@[simp] theorem boot_ne_bit {p : ℕ} (L : Layout p) : boot L ≠ bit L := by
  have hb := boot_low L
  intro he
  have hv := congrArg Fin.val he
  change (boot L).val = NoPELayout.analogStart L.base + 24 at hv
  unfold NoPELayout.analogStart NoPELayout.shadowStart at hv
  omega

@[simp] theorem pack_boot {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) :
    pack L v w (boot L) = v (boot L) := pack_before L v w _ (boot_before L)

theorem sample_keeps_boot {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    SampleCommit.step L theta v (boot L) = v (boot L) :=
  SampleProtected.step_other L theta v _ (by have := boot_high L; omega) (boot_before L)
    (boot_ne_pc L) (boot_ne_value L) (boot_ne_bit L)

theorem source_keeps_boot {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (k : ℕ) :
    SampleFeedback.sourceRun L theta v k (boot L) = v (boot L) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (sample_keeps_boot L theta _).trans ih

end Coconut.BootSampleSlots
