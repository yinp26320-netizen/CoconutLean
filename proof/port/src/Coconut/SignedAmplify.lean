import Coconut.Basic
import Mathlib.Order.Interval.Set.ProjIcc

/-! A definition bridge to mathlib's interval projection, followed by the
finite exact sign amplification required before a Boolean SAMPLE input. -/
namespace Coconut.SignedAmplify

noncomputable def clamp (x : ℝ) : ℝ := (Set.projIcc (-1) 1 (by norm_num) x : ℝ)

theorem clamp_lower {x : ℝ} (hx : x ≤ -1) : clamp x = -1 := by
  exact congrArg Subtype.val (Set.projIcc_of_le_left (by norm_num : (-1 : ℝ) ≤ 1) hx)
theorem clamp_upper {x : ℝ} (hx : 1 ≤ x) : clamp x = 1 := by
  exact congrArg Subtype.val (Set.projIcc_of_right_le (by norm_num : (-1 : ℝ) ≤ 1) hx)
theorem clamp_inside {x : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) : clamp x = x := by
  exact congrArg Subtype.val (Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hx)
theorem clamp_range (x : ℝ) : -1 ≤ clamp x ∧ clamp x ≤ 1 :=
  (Set.projIcc (-1) 1 (by norm_num) x).property

/-- Exactly the two ReLU rows in the paper's clipping FFN. -/
theorem clamp_relu (x : ℝ) : clamp x = -1 + relu (x + 1) - relu (x - 1) := by
  by_cases hl : x ≤ -1
  · rw [clamp_lower hl, relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]
    norm_num
  · by_cases hu : 1 ≤ x
    · rw [clamp_upper hu, relu_of_nonneg (by linarith), relu_of_nonneg (by linarith)]
      ring
    · rw [clamp_inside ⟨by linarith, by linarith⟩, relu_of_nonneg (by linarith), relu_of_nonpos (by linarith)]
      ring

theorem clamp_neg (x : ℝ) : clamp (-x) = -clamp x := by
  by_cases hl : x ≤ -1
  · rw [clamp_lower hl, clamp_upper (by linarith)]
    norm_num
  · by_cases hu : 1 ≤ x
    · rw [clamp_upper hu, clamp_lower (by linarith)]
    · rw [clamp_inside ⟨by linarith, by linarith⟩, clamp_inside ⟨by linarith, by linarith⟩]

theorem clamp_nonneg {x : ℝ} (hx : 0 ≤ x) : clamp x = min x 1 := by
  by_cases hu : 1 ≤ x
  · rw [clamp_upper hu, min_eq_right hu]
  · rw [clamp_inside ⟨by linarith, by linarith⟩, min_eq_left (by linarith)]

noncomputable def amplify : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => clamp (2 * amplify n x)

theorem amplify_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    amplify n x = min ((2 : ℝ)^n * x) 1 := by
  induction n with
  | zero => simp [amplify, min_eq_left hx1]
  | succ n ih =>
    rw [amplify, ih]
    have hp : 0 ≤ (2 : ℝ)^n * x := mul_nonneg (by positivity) hx
    by_cases h : (2 : ℝ)^n * x ≤ 1
    · rw [min_eq_left h, clamp_nonneg (by positivity)]
      congr 1
      rw [pow_succ]
      ring
    · rw [min_eq_right (by linarith), clamp_upper (by norm_num), min_eq_right]
      rw [pow_succ]
      nlinarith

theorem amplify_neg (n : ℕ) (x : ℝ) : amplify n (-x) = -amplify n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [amplify, ih, mul_neg, clamp_neg]; rfl

theorem positive_ten {x : ℝ} (hx : 1 / 1000 < x) (hx1 : x ≤ 1) : amplify 10 x = 1 := by
  rw [amplify_nonneg 10 (by linarith) hx1, min_eq_right]
  norm_num
  linarith

theorem negative_ten {x : ℝ} (hx : x < -(1 / 1000)) (hx1 : -1 ≤ x) : amplify 10 x = -1 := by
  have h := positive_ten (x := -x) (by linarith) (by linarith)
  rw [amplify_neg] at h
  linarith

end Coconut.SignedAmplify
