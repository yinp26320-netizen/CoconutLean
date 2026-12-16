import Coconut.WaitFeedback

/-! READY uses the paper's control offsets 7 and 2, and analogue offsets
26 and 27. One correction slot per persistent coordinate is reserved after
the complete persistent layout. No live digital slot is compiler storage. -/
namespace Coconut.ReadySlots

structure Layout (p : ℕ) where
  base : SampleSlots.Layout p
  room : NoPELayout.workStart base.base ≤ NoPELayout.workCount base.base

abbrev width {p : ℕ} (L : Layout p) := NoPELayout.workStart L.base.base
abbrev Index {p : ℕ} (L : Layout p) := Fin (width L)

def persistent {p : ℕ} (L : Layout p) (i : Index L) : Fin p :=
  ⟨i.val, lt_trans i.isLt L.base.base.room⟩
def work {p : ℕ} (L : Layout p) (i : Index L) : Fin p :=
  NoPELayout.compiled L.base.base ⟨i.val, lt_of_lt_of_le i.isLt L.room⟩
def control {p : ℕ} (L : Layout p) (j : Fin L.base.base.base.controls) : Fin p :=
  ⟨(Initialization.boot L.base.base.base).val + j.val, by
    have := L.base.base.base.room
    have := j.isLt
    simp only [Initialization.boot]
    omega⟩
def ready {p : ℕ} (L : Layout p) : Fin p := control L ⟨7, by have := L.base.controls_ge; omega⟩
def capture {p : ℕ} (L : Layout p) : Fin p := control L ⟨2, by have := L.base.controls_ge; omega⟩
def qprep {p : ℕ} (L : Layout p) : Fin p :=
  NoPELayout.analog L.base.base ⟨26, by have := L.base.base.analog_ge; omega⟩
def seedprep {p : ℕ} (L : Layout p) : Fin p :=
  NoPELayout.analog L.base.base ⟨27, by have := L.base.base.analog_ge; omega⟩
def Shadow {p : ℕ} (L : Layout p) (i : Fin p) : Prop :=
  NoPELayout.shadowStart L.base.base ≤ i.val ∧ i.val < NoPELayout.analogStart L.base.base
instance {p : ℕ} (L : Layout p) (i : Fin p) : Decidable (Shadow L i) := inferInstanceAs (Decidable (_ ∧ _))

theorem bounds {p : ℕ} (L : Layout p) :
    24 ≤ (Initialization.boot L.base.base.base).val ∧
    (Initialization.boot L.base.base.base).val + L.base.base.base.controls = NoPELayout.digitalStart L.base.base ∧
    NoPELayout.digitalStart L.base.base ≤ NoPELayout.shadowStart L.base.base ∧
    NoPELayout.shadowStart L.base.base ≤ NoPELayout.analogStart L.base.base ∧
    NoPELayout.analogStart L.base.base + 40 ≤ width L := by
  have := L.base.base.analog_ge
  dsimp only [Initialization.boot, NoPELayout.digitalStart, Initialization.constant,
    NoPELayout.shadowStart, NoPELayout.analogStart, width, NoPELayout.workStart, Fin.val_mk]
  omega

theorem control_range {p : ℕ} (L : Layout p) (j : Fin L.base.base.base.controls) :
    24 ≤ (control L j).val ∧ (control L j).val < NoPELayout.digitalStart L.base.base := by
  have := bounds L
  have := j.isLt
  change 24 ≤ (Initialization.boot L.base.base.base).val + j.val ∧ _
  simp only [control]
  omega

@[simp] theorem control_inj {p : ℕ} (L : Layout p) (i j : Fin L.base.base.base.controls) :
    control L i = control L j ↔ i = j := by simp [control, Fin.ext_iff]

theorem control_before {p : ℕ} (L : Layout p) (j : Fin L.base.base.base.controls) :
    (control L j).val < width L := by have := bounds L; have := control_range L j; omega
theorem qprep_before {p : ℕ} (L : Layout p) : (qprep L).val < width L := (NoPELayout.analog_range _ _).2
theorem seedprep_before {p : ℕ} (L : Layout p) : (seedprep L).val < width L := (NoPELayout.analog_range _ _).2

@[simp] theorem work_index {p : ℕ} (L : Layout p) (i : Index L) : (work L i).val = width L + i.val := rfl
@[simp] theorem work_inj {p : ℕ} (L : Layout p) (i j : Index L) : work L i = work L j ↔ i = j := by
  simp only [Fin.ext_iff, work_index]; omega
theorem before_work {p : ℕ} (L : Layout p) (i : Fin p) (hi : i.val < width L) (j : Index L) : i ≠ work L j := by
  intro he
  have := congrArg Fin.val he
  rw [work_index] at this
  omega

theorem reg_ne_control {p : ℕ} (L : Layout p) (j : Fin 17) (k : Fin L.base.base.base.controls) :
    SampleSlots.reg L.base j ≠ control L k := by
  have := control_range L k
  have := j.isLt
  intro he
  have hv := congrArg Fin.val he
  change j.val = (control L k).val at hv
  omega
theorem reg_not_shadow {p : ℕ} (L : Layout p) (j : Fin 17) : ¬ Shadow L (SampleSlots.reg L.base j) := by
  have := bounds L
  have := j.isLt
  change ¬ (NoPELayout.shadowStart L.base.base ≤ j.val ∧ _)
  omega
theorem shadow_before {p : ℕ} (L : Layout p) (i : Fin p) (hi : Shadow L i) : i.val < width L := by
  have := bounds L
  unfold Shadow at hi
  omega
theorem control_not_shadow {p : ℕ} (L : Layout p) (j : Fin L.base.base.base.controls) : ¬ Shadow L (control L j) := by
  have := bounds L
  have := control_range L j
  unfold Shadow
  omega

end Coconut.ReadySlots
