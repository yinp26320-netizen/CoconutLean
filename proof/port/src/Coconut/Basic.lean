import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact real primitives. No approximation algorithm is identified with these maps. -/
namespace Coconut

noncomputable def relu (x : ℝ) : ℝ := max x 0

theorem relu_of_nonneg {x : ℝ} (h : 0 ≤ x) : relu x = x := max_eq_left h

theorem relu_of_nonpos {x : ℝ} (h : x ≤ 0) : relu x = 0 := max_eq_right h

theorem relu_sub_neg (x : ℝ) : relu x - relu (-x) = x := by
  by_cases h : 0 ≤ x
  · rw [relu_of_nonneg h, relu_of_nonpos (by linarith)]
    ring
  · rw [relu_of_nonpos (by linarith), relu_of_nonneg (by linarith)]
    ring

theorem relu_mul {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : relu (c * x) = c * relu x := by
  by_cases h : 0 ≤ x
  · rw [relu_of_nonneg h, relu_of_nonneg (mul_nonneg hc h)]
  · have hx : x ≤ 0 := by linarith
    rw [relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hx), relu_of_nonpos hx]
    ring

noncomputable def clip (x : ℝ) : ℝ := relu x - relu (x - 1)

theorem clip_of_nonpos {x : ℝ} (h : x ≤ 0) : clip x = 0 := by
  rw [clip, relu_of_nonpos h, relu_of_nonpos (by linarith)]
  ring

theorem clip_of_one_le {x : ℝ} (h : 1 ≤ x) : clip x = 1 := by
  rw [clip, relu_of_nonneg (by linarith), relu_of_nonneg (by linarith)]
  ring

noncomputable def gate (B y z : ℝ) : ℝ :=
  relu (y + B * (z - 1)) - relu (-y + B * (z - 1))

theorem gate_one (B y : ℝ) : gate B y 1 = y := by
  simpa [gate] using relu_sub_neg y

theorem gate_zero {B y : ℝ} (hy : |y| ≤ B) : gate B y 0 = 0 := by
  rcases abs_le.mp hy with ⟨hl, hu⟩
  rw [gate, relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]
  ring

end Coconut
