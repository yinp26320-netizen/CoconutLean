import HeadConcat

/-! Appendix I.4 p. 126. Combine the numerical error of each head with
the effect of writing the current K/V, using the exact heterogeneous-head
layout and the two Euclidean factors in (I.11). -/

namespace CoconutDecember.I4
open scoped BigOperators

private theorem sqrt_sum_sq_add_le {h : ℕ} (u v : Fin h → ℝ) :
    Real.sqrt (∑ j, (u j + v j)^2) ≤
      Real.sqrt (∑ j, (u j)^2) + Real.sqrt (∑ j, (v j)^2) := by
  let U : EuclideanSpace ℝ (Fin h) := WithLp.toLp 2 u
  let V : EuclideanSpace ℝ (Fin h) := WithLp.toLp 2 v
  have huv : U + V = WithLp.toLp 2 (fun j => u j + v j) := rfl
  simpa only [huv, U, V, EuclideanSpace.norm_eq, PiLp.toLp_apply,
    Real.norm_eq_abs, sq_abs] using norm_add_le U V

/-- Every numeric head has error at most τ + G_a τ/2 on the same input
record. The concatenation fits the head term in (I.11), for any widths. -/
theorem concatHeads_dist_le_budget {h : ℕ} (dims : Fin h → ℕ)
    (x y : (a : Fin h) → Fin (dims a) → ℝ) (G : Fin h → ℝ) (τ : ℝ)
    (hτ : 0 ≤ τ) (hG : ∀ a, 0 ≤ G a)
    (herr : ∀ a, dist (WithLp.toLp 2 (x a) : EuclideanSpace ℝ (Fin (dims a)))
        (WithLp.toLp 2 (y a)) ≤ τ + G a * (τ/2)) :
    dist (WithLp.toLp 2 (concatHeads dims x) : EuclideanSpace ℝ (Fin (∑ a, dims a)))
        (WithLp.toLp 2 (concatHeads dims y)) ≤
      (Real.sqrt (∑ a, (G a)^2) + Real.sqrt (h : ℝ)) * τ := by
  have hcap (a : Fin h) : τ + G a * (τ/2) ≤ (G a + 1) * τ := by
    nlinarith only [mul_nonneg (hG a) hτ]
  refine (concatHeads_dist_le dims x y (fun a => (G a + 1) * τ)
    (fun a => mul_nonneg (add_nonneg (hG a) zero_le_one) hτ)
    (fun a => (herr a).trans (hcap a))).trans ?_
  simp only [mul_pow, ← Finset.sum_mul]
  rw [Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg (G a + 1)), Real.sqrt_sq hτ]
  apply mul_le_mul_of_nonneg_right _ hτ
  simpa using sqrt_sum_sq_add_le G (fun _ => 1)

#print axioms concatHeads_dist_le_budget
end CoconutDecember.I4
