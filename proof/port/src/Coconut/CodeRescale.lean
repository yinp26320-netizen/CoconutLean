import Coconut.Basic
import Mathlib.Algebra.Order.Group.MinMax

/-! Appendix F.4, Lemma F.6. The real accumulator holds the scaled
sum from the moment loop. Each counter step uses the two ReLU gates
of `Coconut.clip` to double the register and clip it to the unit interval. -/

namespace Coconut.CodeRescale

/-- The counter supplies the number of scalar accumulator updates. -/
noncomputable def run : ℕ → ℝ → ℝ
  | 0, z => z
  | j + 1, z => clip (2 * run j z)

private theorem clip_eq_min_max (x : ℝ) : clip x = min (max x 0) 1 := by
  by_cases lo : x ≤ 0
  · simp [clip_of_nonpos lo, max_eq_right lo]
  have nonneg : 0 ≤ x := le_of_not_ge lo
  rw [max_eq_left nonneg]
  by_cases hi : 1 ≤ x
  · rw [clip_of_one_le hi, min_eq_right hi]
  have upper : x ≤ 1 := le_of_not_ge hi
  rw [min_eq_left upper, clip, relu_of_nonneg nonneg, relu_of_nonpos (by linarith), sub_zero]

private theorem double_clip (x : ℝ) : clip (2 * clip x) = clip (2 * x) := by
  by_cases lo : x ≤ 0
  · rw [clip_of_nonpos lo, mul_zero, clip_of_nonpos le_rfl, clip_of_nonpos (by linarith)]
  by_cases hi : 1 ≤ x
  · rw [clip_of_one_le hi, mul_one, clip_of_one_le (by norm_num : (1 : ℝ) ≤ 2),
      clip_of_one_le (by linarith)]
  rw [clip_eq_min_max x, max_eq_left (le_of_not_ge lo), min_eq_left (le_of_not_ge hi)]

private theorem run_succ_eq (j : ℕ) (z : ℝ) :
    run (j + 1) z = clip ((2 : ℝ) ^ (j + 1) * z) := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    rw [run, ih, double_clip]
    congr 1
    rw [pow_succ (2 : ℝ) (j + 1)]
    ring

/-- The bounds apply at every iteration, including the possibly negative
initial register. The last expression is the increment of the register. -/
theorem run_step_bounds (j : ℕ) {z : ℝ} (hz : |z| ≤ 1 / 4) :
    let a := run j z
    (-2 ≤ 2 * a ∧ 2 * a ≤ 2) ∧ (-3 ≤ 2 * a - 1 ∧ 2 * a - 1 ≤ 1) ∧
      |run (j + 1) z - a| ≤ 2 := by
  dsimp only
  have next_bounds (n : ℕ) : 0 ≤ run (n + 1) z ∧ run (n + 1) z ≤ 1 := by
    rw [run, clip_eq_min_max]
    exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have current : -1 ≤ run j z ∧ run j z ≤ 1 := by
    cases j with
    | zero =>
      obtain ⟨lower, upper⟩ := abs_le.mp hz
      change -1 ≤ z ∧ z ≤ 1
      constructor <;> linarith
    | succ n => exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (next_bounds n).1, (next_bounds n).2⟩
  obtain ⟨lower, upper⟩ := current
  obtain ⟨nextLower, nextUpper⟩ := next_bounds j
  rw [abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- After at least one update the scale cancels exactly, including for
negative sums. The stricter initial range is used for the step bounds. -/
theorem restore_eq_clip (k : ℕ) (hk : 1 ≤ k) (T : ℝ) :
    run k (T / (2 : ℝ) ^ k) = clip T := by
  cases k with
  | zero => omega
  | succ n =>
    rw [run_succ_eq, mul_comm, div_mul_cancel₀ _ (by positivity)]

/-- Interface to the decoder: the restored accumulator is in the unit
interval and retains the strict tolerance around any true code in it. -/
theorem restore_spec (k : ℕ) (hk : 1 ≤ k) (T code δ : ℝ)
    (hc : 0 ≤ code ∧ code ≤ 1) (herr : |T - code| < δ) :
    let result := run k (T / (2 : ℝ) ^ k)
    result = clip T ∧ (0 ≤ result ∧ result ≤ 1) ∧ |result - code| < δ := by
  dsimp only
  rw [restore_eq_clip k hk]
  refine ⟨rfl, ?_, ?_⟩
  · rw [clip_eq_min_max]
    exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  · apply lt_of_le_of_lt _ herr
    calc
      |clip T - code| = |min (max T 0) 1 - min (max code 0) 1| := by
        rw [clip_eq_min_max, max_eq_left hc.1, min_eq_left hc.2]
      _ ≤ max |max T 0 - max code 0| |(1 : ℝ) - 1| := abs_min_sub_min_le_max _ _ _ _
      _ ≤ |T - code| := max_le (abs_max_sub_max_le_abs T code 0) (by simp)

#print axioms run_step_bounds
#print axioms restore_eq_clip
#print axioms restore_spec

-- All tested initial values lie in the quarter-sized working interval.
example : run 1 (-(1 / 4)) = 0 := by norm_num [run, clip, relu, max_def]
example : run 1 0 = 0 := by norm_num [run, clip, relu, max_def]
example : run 1 (1 / 4) = 1 / 2 := by norm_num [run, clip, relu, max_def]
example : run 2 (1 / 4) = 1 := by norm_num [run, clip, relu, max_def]
example : run 3 (3 / 16) = 1 := by norm_num [run, clip, relu, max_def]

end Coconut.CodeRescale
