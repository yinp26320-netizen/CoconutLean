import Coconut.SampleFlow

/-! Preservation of unused controls, digital stacks, shadows and analogue
registers outside the two explicit result coordinates. -/
namespace Coconut.SampleProtected

open SampleSlots SampleCommit SampleFlow

theorem step_other {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (i : Fin p)
    (hlo : 17 ≤ i.val) (hhi : i.val < NoPELayout.workStart L.base)
    (hc : ∀ j, i ≠ pc L j) (hx : i ≠ value L) (hb : i ≠ bit L) :
    step L theta v i = v i := by
  have hf (j : Fin 17) : i ≠ reg L j := by
    intro he
    have hv := congrArg Fin.val he
    change i.val = j.val at hv
    have := j.isLt
    omega
  simp [step, finish, Nat.not_le_of_lt hhi, hc, hx, hb, hf]

theorem step_digital {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (j : Fin L.base.digitalCount) :
    step L theta v (NoPELayout.digital L.base j) = v (NoPELayout.digital L.base j) := by
  have hr := NoPELayout.digital_range L.base j
  have hlo := Initialization.constant_large L.base.base
  change 32 ≤ NoPELayout.digitalStart L.base at hlo
  apply step_other
  · omega
  · unfold NoPELayout.workStart NoPELayout.analogStart; omega
  · intro q he
    have hc := pc_low L q
    have := congrArg Fin.val he
    omega
  · exact NoPELayout.digital_ne_analog L.base j _
  · exact NoPELayout.digital_ne_analog L.base j _

theorem step_shadow {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (j : Fin L.base.shadowCount) :
    step L theta v (NoPELayout.shadow L.base j) = v (NoPELayout.shadow L.base j) := by
  have hr := NoPELayout.shadow_range L.base j
  have hlo := Initialization.constant_large L.base.base
  change 32 ≤ NoPELayout.digitalStart L.base at hlo
  have hs : NoPELayout.digitalStart L.base ≤ NoPELayout.shadowStart L.base := Nat.le_add_right _ _
  apply step_other
  · omega
  · unfold NoPELayout.workStart; omega
  · intro q he
    have hc := pc_low L q
    have := congrArg Fin.val he
    omega
  · exact NoPELayout.shadow_ne_analog L.base j _
  · exact NoPELayout.shadow_ne_analog L.base j _

/-- Global one-hot control includes every allocated PC, not just the four
participating coordinates. -/
def FullControl {p : ℕ} (L : Layout p) (v : Vec p) (q : Fin 4) : Prop :=
  ∀ i : Fin p, 24 ≤ i.val → i.val < NoPELayout.digitalStart L.base →
    v i = if i = pc L q then 1 else 0

theorem control_of_full {p : ℕ} (L : Layout p) (v : Vec p) (q : Fin 4) (h : FullControl L v q) : Control L v q := by
  intro j
  simpa using h (pc L j) (pc_high L j) (pc_low L j)

theorem full_step {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (q r : Fin 4)
    (hv : FullControl L v q) (ho : Control L (step L theta v) r) : FullControl L (step L theta v) r := by
  intro i hlo hhi
  by_cases hp : ∃ j : Fin 4, i = pc L j
  · obtain ⟨j, rfl⟩ := hp
    simpa using ho j
  · have hc : ∀ j, i ≠ pc L j := by simpa using hp
    have hx : i ≠ value L := by
      intro he
      have he' := congrArg Fin.val he
      change i.val = NoPELayout.analogStart L.base at he'
      unfold NoPELayout.analogStart NoPELayout.shadowStart at he'
      omega
    have hb : i ≠ bit L := by
      intro he
      have he' := congrArg Fin.val he
      change i.val = NoPELayout.analogStart L.base + 24 at he'
      unfold NoPELayout.analogStart NoPELayout.shadowStart at he'
      omega
    have hw : i.val < NoPELayout.workStart L.base := by
      unfold NoPELayout.workStart NoPELayout.analogStart NoPELayout.shadowStart
      omega
    rw [step_other L theta v i (by omega) hw hc hx hb, hv i hlo hhi, if_neg (hc q), if_neg (hc r)]

end Coconut.SampleProtected
