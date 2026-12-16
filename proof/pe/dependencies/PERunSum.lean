import PERunPrecision
import PERunWeighted

/-! The K.2 injection sum for the geometric PE schedule. A single precision
coefficient controls it at any prompt length and every finite horizon. -/
namespace CoconutDecember.PERunSum

open PERunPrecision
open scoped BigOperators

theorem run_weighted_sum_small (B C tol : ℝ) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (htol : 0 < tol) :
    ∃ a₀ : ℕ, ∀ a n I t : ℕ, a₀ ≤ a → n+2 ≤ I →
      C * (∑ j ∈ Finset.range t, B^(n+2*(j+1)+2) *
        (rowErrorUnit a n (I+j) + rowErrorUnit a n (I+j+1))) ≤ tol := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  let F := 4 * C * B^4
  have hF : 0 ≤ F := by dsimp [F]; positivity
  obtain ⟨a₀, ha₀⟩ := exists_nat_gt (max (2*B^2) (F/tol))
  refine ⟨a₀, ?_⟩
  intro a n I t ha hI
  have hpow₀ : (a₀ : ℝ) ≤ (2 : ℝ)^a₀ := by
    exact_mod_cast (Nat.lt_two_pow_self (n := a₀)).le
  have hpow : max (2*B^2) (F/tol) ≤ (2 : ℝ)^a :=
    ha₀.le.trans (hpow₀.trans (pow_le_pow_right₀ (by norm_num) ha))
  let q : ℝ := 1/(2:ℝ)^a
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := (div_le_iff₀ (by positivity)).2 (by
    rw [one_mul]
    exact one_le_pow₀ (by norm_num))
  have hdecay : B^2*q ≤ 1/2 := by
    dsimp only [q]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith only [(le_max_left (2*B^2) (F/tol)).trans hpow]
  have hsum := PERunWeighted.weighted_dyadic_sum_le B hB a n I t hI hdecay
  have hExp (j : ℕ) : n+2*(j+1)+2 = n+2*j+4 := by omega
  have hqtol : F*q ≤ tol := by
    dsimp only [q]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    exact ((div_le_iff₀ htol).1 ((le_max_right (2*B^2) (F/tol)).trans hpow)).trans_eq
      (mul_comm _ _)
  calc
    _ ≤ C * (4*B^4*q^4) := by
      apply mul_le_mul_of_nonneg_left _ hC
      simpa only [hExp, rowErrorUnit] using hsum
    _ = F*q^4 := by dsimp only [F]; ring
    _ ≤ F*q := mul_le_mul_of_nonneg_left (by
      simpa only [pow_one] using pow_le_pow_of_le_one hq₀ hq₁ (show 1 ≤ (4:ℕ) by decide)) hF
    _ ≤ tol := hqtol

#print axioms run_weighted_sum_small

end CoconutDecember.PERunSum
