import NormalizeJ4
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The scalar-score part of (I.6), p. 124, specialized to the same
query as in (I.10), p. 125. A cache write at one index changes only that
score. The J.1 vector lemma bounds that write on actual rational data. -/
namespace CoconutDecember.I10

open scoped InnerProductSpace BigOperators

noncomputable def headScores {n d : ℕ} (σ : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (keys : Fin n → EuclideanSpace ℝ (Fin d)) : Fin n → ℝ :=
  fun k => σ * ⟪q, keys k⟫_ℝ

theorem headScores_update_ne {n d : ℕ} (σ : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (keys : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n)
    (newKey : EuclideanSpace ℝ (Fin d)) (k : Fin n) (hk : k ≠ j) :
    headScores σ q (Function.update keys j newKey) k = headScores σ q keys k := by
  simp only [headScores, Function.update_of_ne hk]

theorem headScores_gap {n d : ℕ} (σ : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (keys keys' : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) (Q ζ : ℝ)
    (hσ : 0 ≤ σ) (hq : ‖q‖ ≤ Q) (hk : dist (keys j) (keys' j) ≤ ζ) :
    |headScores σ q keys j - headScores σ q keys' j| ≤ σ * Q * ζ := by
  rw [headScores, headScores, ← mul_sub, ← inner_sub_right, abs_mul, abs_of_nonneg hσ,
    mul_assoc]
  rw [dist_eq_norm] at hk
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hq hk (norm_nonneg _) ((norm_nonneg q).trans hq))) hσ

theorem headScores_update_self_le {n d : ℕ} (σ Q ζ : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (keys : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) (newKey : EuclideanSpace ℝ (Fin d))
    (hσ : 0 ≤ σ) (hq : ‖q‖ ≤ Q) (hkey : ‖newKey - keys j‖ ≤ ζ) :
    |headScores σ q (Function.update keys j newKey) j - headScores σ q keys j| ≤ σ * Q * ζ := by
  apply headScores_gap _ _ _ _ _ _ _ hσ hq
  simpa only [Function.update_self, dist_eq_norm] using hkey

noncomputable def ratVector {d : ℕ} (x : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (x i : ℝ))

noncomputable def roundedVector {d : ℕ} (s : ℕ) (x : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  ratVector (fun i => J1.roundDown s (x i))

/-- Each KV coordinate is rounded once on the same grid as in (J.1).
The vector error is measured in the Euclidean metric of Appendix I.1. -/
theorem roundedVector_dist_le {d : ℕ} (s : ℕ) (x : Fin d → ℚ) :
    dist (roundedVector s x) (ratVector x) ≤ Real.sqrt (d : ℝ) / (2 : ℝ)^s := by
  let g := 1 / (2 : ℝ)^s
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hi (i : Fin d) : dist (roundedVector s x i) (ratVector x i) ≤ g := by
    rw [dist_comm, Real.dist_eq]
    change |(x i : ℝ) - ((J1.roundDown s (x i) : ℚ) : ℝ)| ≤ g
    rw [J4.roundDown_cast]
    obtain ⟨hn, hl⟩ := J1.roundDown_error s (x i : ℝ)
    rw [abs_of_nonneg hn]
    exact hl.le
  rw [EuclideanSpace.dist_eq]
  calc
    _ ≤ Real.sqrt (∑ _ : Fin d, g^2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hi i) 2
    _ = Real.sqrt (d : ℝ) * g := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hg]
    _ = _ := by simp [g, div_eq_mul_inv]

#print axioms headScores_update_ne
#print axioms headScores_gap
#print axioms headScores_update_self_le
#print axioms roundedVector_dist_le

end CoconutDecember.I10
