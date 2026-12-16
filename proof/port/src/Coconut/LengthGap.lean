import Coconut.BosBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The initial finite LENGTH split from section 5.4. Position n is zero-based,
so the supplied prefix has N=n+1 tokens. Numerical exponential bounds are
imported from the locked mathlib, rather than assumed or recomputed externally. -/
namespace Coconut.LengthGap

open BosRead BosBounds

theorem exp_interval : (2718 : ℝ) / 1000 < Real.exp 1 ∧ Real.exp 1 < 2719 / 1000 := by
  constructor <;> linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

theorem two_gap : (231 : ℝ) / 1000 < fingerprint 1 ∧ fingerprint 1 < 234 / 1000 := by
  have hp := Real.exp_pos (1 : ℝ)
  have he := exp_interval
  rw [fingerprint_fraction]
  norm_num
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith

theorem three_gap : (236 : ℝ) / 1000 < fingerprint 2 := by
  have hp := Real.exp_pos (1 : ℝ)
  have he := exp_interval
  rw [fingerprint_fraction]
  norm_num
  apply (lt_div_iff₀ (by positivity)).mpr
  nlinarith

theorem four_gap : fingerprint 3 < (229 : ℝ) / 1000 := by
  have hp := Real.exp_pos (1 : ℝ)
  have he := exp_interval
  rw [fingerprint_fraction]
  norm_num
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith

/-- Discrete difference, with all original inclusive denominators retained. -/
theorem fingerprint_difference (n : ℕ) :
    fingerprint n - fingerprint (n + 1) =
      (Real.exp 1 - 1) * ((n : ℝ) * (n + 1) - Real.exp 1) /
        ((Real.exp 1 + n) * (Real.exp 1 + n + 1) * (n + 1) * (n + 2)) := by
  have hp := Real.exp_pos (1 : ℝ)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [fingerprint, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem fingerprint_decreasing {n : ℕ} (hn : 2 ≤ n) : fingerprint (n + 1) < fingerprint n := by
  have he := exp_interval
  have hp := Real.exp_pos (1 : ℝ)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply sub_pos.mp
  rw [fingerprint_difference]
  apply div_pos
  · apply mul_pos
    · linarith
    · have hh := mul_nonneg (show (0 : ℝ) ≤ n - 2 by linarith) (show (0 : ℝ) ≤ n + 3 by linarith)
      nlinarith
  · positivity

theorem large_le_four {n : ℕ} (hn : 3 ≤ n) : fingerprint n ≤ fingerprint 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
    exact le_trans (fingerprint_decreasing (n := 3 + k) (by omega)).le (ih (by omega))

theorem large_gap {n : ℕ} (hn : 3 ≤ n) : fingerprint n < (229 : ℝ) / 1000 :=
  lt_of_le_of_lt (large_le_four hn) four_gap

/-- Exact margins for both fixed thresholds, for every legal N>=2 prefix. -/
theorem split_margins {n : ℕ} (hn : 1 ≤ n) :
    (n = 1 ∧ 1 / 1000 < fingerprint n - (23 / 100 : ℝ) ∧
      fingerprint n - (47 / 200 : ℝ) < -(1 / 1000)) ∨
    (n = 2 ∧ 1 / 1000 < fingerprint n - (23 / 100 : ℝ) ∧
      1 / 1000 < fingerprint n - (47 / 200 : ℝ)) ∨
    (3 ≤ n ∧ fingerprint n - (23 / 100 : ℝ) < -(1 / 1000) ∧
      fingerprint n - (47 / 200 : ℝ) < -(1 / 1000)) := by
  by_cases h1 : n = 1
  · left
    subst n
    exact ⟨rfl, by linarith [two_gap.1], by linarith [two_gap.2]⟩
  · by_cases h2 : n = 2
    · right; left
      subst n
      exact ⟨rfl, by linarith [three_gap], by linarith [three_gap]⟩
    · right; right
      have h3 : 3 ≤ n := by omega
      exact ⟨h3, by linarith [large_gap h3], by linarith [large_gap h3]⟩

end Coconut.LengthGap
