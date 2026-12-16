import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! I.4, (I.10), p. 126: separate the error of a written value from
the change in softmax weights. The weights may come from either set of
logits; only the perturbed distribution is needed for the value error. -/
namespace CoconutDecember.I4

noncomputable def mixture {N d : ℕ} (p : Fin N → ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k, p k • v k

/-- Uniform perturbation bound. The old value radius is measured on the exact
vectors. Positivity and normalization of the new weights control value error. -/
theorem mixture_perturb_le {N d : ℕ} (p p' : Fin N → ℝ)
    (v v' : Fin N → EuclideanSpace ℝ (Fin d)) (ζ V : ℝ)
    (hp' : ∀ k, 0 ≤ p' k) (hsum : ∑ k, p' k = 1)
    (hval : ∀ k, ‖v' k - v k‖ ≤ ζ) (hb : ∀ k, ‖v k‖ ≤ V) :
    ‖mixture p' v' - mixture p v‖ ≤ ζ + V * ∑ k, |p' k - p k| := by
  have hv : ‖mixture p' v' - mixture p' v‖ ≤ ζ := by
    unfold mixture
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k, ‖p' k • v' k - p' k • v k‖ := norm_sum_le _ _
      _ ≤ ∑ k, p' k * ζ := by
        apply Finset.sum_le_sum
        intro k _
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp' k)]
        exact mul_le_mul_of_nonneg_left (hval k) (hp' k)
      _ = ζ := by rw [← Finset.sum_mul, hsum, one_mul]
  have hw : ‖mixture p' v - mixture p v‖ ≤ V * ∑ k, |p' k - p k| := by
    unfold mixture
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k, ‖p' k • v k - p k • v k‖ := norm_sum_le _ _
      _ ≤ ∑ k, |p' k - p k| * V := by
        apply Finset.sum_le_sum
        intro k _
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  have ht := dist_triangle (mixture p' v') (mixture p' v) (mixture p v)
  simp only [dist_eq_norm] at ht
  exact ht.trans (add_le_add hv hw)

/-- Only position j is newly written; all previously stored values agree. -/
theorem mixture_write_dist_le {N d : ℕ} (p p' : Fin N → ℝ)
    (v v' : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) (ζ V : ℝ)
    (hp' : ∀ k, 0 ≤ p' k) (hsum : ∑ k, p' k = 1)
    (hcurr : ‖v' j - v j‖ ≤ ζ) (hold : ∀ k, k ≠ j → v' k = v k)
    (hb : ∀ k, ‖v k‖ ≤ V) :
    ‖mixture p' v' - mixture p v‖ ≤ ζ + V * ∑ k, |p' k - p k| := by
  apply mixture_perturb_le p p' v v' ζ V hp' hsum _ hb
  intro k
  by_cases h : k = j
  · simpa only [h] using hcurr
  · simpa only [hold k h, sub_self, norm_zero] using (norm_nonneg _).trans hcurr

#print axioms mixture_perturb_le
#print axioms mixture_write_dist_le

end CoconutDecember.I4
