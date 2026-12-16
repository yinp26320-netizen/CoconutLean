import Coconut.Initialization

/-! Zero-based form of the complete consecutive regions in section 5.1.
Digital stacks, shadows and the public analogue bank precede compiler work.
In particular Dret is Dconst+1 and is never a compiler temporary. -/
namespace Coconut.NoPELayout

structure Layout (p : ℕ) where
  base : Initialization.Layout p
  digitalCount : ℕ
  digital_ge : 3 ≤ digitalCount
  shadowCount : ℕ
  analogCount : ℕ
  analog_ge : 40 ≤ analogCount
  room : (Initialization.constant base).val + digitalCount + shadowCount + analogCount < p

def digitalStart {p : ℕ} (L : Layout p) : ℕ := (Initialization.constant L.base).val
def shadowStart {p : ℕ} (L : Layout p) : ℕ := digitalStart L + L.digitalCount
def analogStart {p : ℕ} (L : Layout p) : ℕ := shadowStart L + L.shadowCount
def workStart {p : ℕ} (L : Layout p) : ℕ := analogStart L + L.analogCount

def digital {p : ℕ} (L : Layout p) (j : Fin L.digitalCount) : Fin p :=
  ⟨digitalStart L + j.val, by have := L.room; have := j.isLt; unfold digitalStart; omega⟩
def shadow {p : ℕ} (L : Layout p) (j : Fin L.shadowCount) : Fin p :=
  ⟨shadowStart L + j.val, by have := L.room; have := j.isLt; unfold shadowStart digitalStart; omega⟩
def analog {p : ℕ} (L : Layout p) (j : Fin L.analogCount) : Fin p :=
  ⟨analogStart L + j.val, by have := L.room; have := j.isLt; unfold analogStart shadowStart digitalStart; omega⟩
def workCount {p : ℕ} (L : Layout p) : ℕ := p - workStart L
def compiled {p : ℕ} (L : Layout p) (j : Fin (workCount L)) : Fin p :=
  ⟨workStart L + j.val, by have := L.room; have := j.isLt; unfold workCount at *; unfold workStart analogStart shadowStart digitalStart at *; omega⟩
def firstWork {p : ℕ} (L : Layout p) : Fin p := ⟨workStart L, L.room⟩
def dconst {p : ℕ} (L : Layout p) : Fin p := digital L ⟨0, by have := L.digital_ge; omega⟩
def dret {p : ℕ} (L : Layout p) : Fin p := digital L ⟨1, by have := L.digital_ge; omega⟩
def dreq {p : ℕ} (L : Layout p) : Fin p := digital L ⟨2, L.digital_ge⟩
def vlen {p : ℕ} (L : Layout p) : Fin p := analog L ⟨0, by have := L.analog_ge; omega⟩

theorem dconst_eq {p : ℕ} (L : Layout p) : dconst L = Initialization.constant L.base := by
  apply Fin.ext
  simp [dconst, digital, digitalStart]
theorem dret_index {p : ℕ} (L : Layout p) : (dret L).val = (Initialization.constant L.base).val + 1 := rfl
theorem dreq_index {p : ℕ} (L : Layout p) : (dreq L).val = (Initialization.constant L.base).val + 2 := rfl
theorem vlen_index {p : ℕ} (L : Layout p) : (vlen L).val = analogStart L := by simp [vlen, analog]
theorem firstWork_index {p : ℕ} (L : Layout p) :
    (firstWork L).val = (Initialization.constant L.base).val + L.digitalCount + L.shadowCount + L.analogCount := rfl

theorem workCount_pos {p : ℕ} (L : Layout p) : 0 < workCount L := by
  have := L.room
  unfold workCount workStart analogStart shadowStart digitalStart
  omega
theorem width_partition {p : ℕ} (L : Layout p) : workStart L + workCount L = p := by
  have h : workStart L ≤ p := L.room.le
  exact Nat.add_sub_of_le h

theorem digital_range {p : ℕ} (L : Layout p) (j : Fin L.digitalCount) :
    digitalStart L ≤ (digital L j).val ∧ (digital L j).val < shadowStart L := by
  have := j.isLt
  simp only [digital, shadowStart]
  omega
theorem shadow_range {p : ℕ} (L : Layout p) (j : Fin L.shadowCount) :
    shadowStart L ≤ (shadow L j).val ∧ (shadow L j).val < analogStart L := by
  have := j.isLt
  simp only [shadow, analogStart]
  omega
theorem analog_range {p : ℕ} (L : Layout p) (j : Fin L.analogCount) :
    analogStart L ≤ (analog L j).val ∧ (analog L j).val < workStart L := by
  have := j.isLt
  simp only [analog, workStart]
  omega
theorem compiled_range {p : ℕ} (L : Layout p) (j : Fin (workCount L)) :
    workStart L ≤ (compiled L j).val := by simp [compiled]

theorem firstWork_after_data {p : ℕ} (L : Layout p) :
    (Initialization.constant L.base).val + 43 ≤ (firstWork L).val := by
  have := L.digital_ge
  have := L.analog_ge
  rw [firstWork_index]
  omega
theorem firstWork_high {p : ℕ} (L : Layout p) : 75 ≤ (firstWork L).val := by
  have := Initialization.constant_large L.base
  have := firstWork_after_data L
  omega

theorem digital_injective {p : ℕ} (L : Layout p) : Function.Injective (digital L) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [digital] at this
  omega
theorem shadow_injective {p : ℕ} (L : Layout p) : Function.Injective (shadow L) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [shadow] at this
  omega
theorem analog_injective {p : ℕ} (L : Layout p) : Function.Injective (analog L) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [analog] at this
  omega

theorem digital_ne_work {p : ℕ} (L : Layout p) (i : Fin L.digitalCount) (j : Fin (workCount L)) :
    digital L i ≠ compiled L j := by
  have hi := digital_range L i
  have hj := compiled_range L j
  intro h
  have hv := congrArg Fin.val h
  unfold workStart analogStart at hj
  omega
theorem shadow_ne_work {p : ℕ} (L : Layout p) (i : Fin L.shadowCount) (j : Fin (workCount L)) :
    shadow L i ≠ compiled L j := by
  have hi := shadow_range L i
  have hj := compiled_range L j
  intro h
  have hv := congrArg Fin.val h
  unfold workStart at hj
  omega
theorem analog_ne_work {p : ℕ} (L : Layout p) (i : Fin L.analogCount) (j : Fin (workCount L)) :
    analog L i ≠ compiled L j := by
  have hi := analog_range L i
  have hj := compiled_range L j
  intro h
  have hv := congrArg Fin.val h
  omega

/-- The previous local-fragment choice Dconst+1 was exactly the paper's Dret,
whereas the corrected first compiler coordinate lies strictly beyond it. -/
theorem dret_ne_firstWork {p : ℕ} (L : Layout p) : dret L ≠ firstWork L := by
  have hw := firstWork_after_data L
  intro h
  have hv := congrArg Fin.val h
  rw [dret_index] at hv
  omega

theorem digital_ne_shadow {p : ℕ} (L : Layout p) (i : Fin L.digitalCount) (j : Fin L.shadowCount) :
    digital L i ≠ shadow L j := by
  have hi := digital_range L i
  have hj := shadow_range L j
  intro h
  have hv := congrArg Fin.val h
  omega

theorem digital_ne_analog {p : ℕ} (L : Layout p) (i : Fin L.digitalCount) (j : Fin L.analogCount) :
    digital L i ≠ analog L j := by
  have hi := digital_range L i
  have hj := analog_range L j
  intro h
  have hv := congrArg Fin.val h
  unfold analogStart at hj
  omega

theorem shadow_ne_analog {p : ℕ} (L : Layout p) (i : Fin L.shadowCount) (j : Fin L.analogCount) :
    shadow L i ≠ analog L j := by
  have hi := shadow_range L i
  have hj := analog_range L j
  intro h
  have hv := congrArg Fin.val h
  omega

theorem physical_min {p : ℕ} (L : Layout p) : 76 ≤ p := by
  have hw := firstWork_high L
  have hp := (firstWork L).isLt
  omega

end Coconut.NoPELayout
