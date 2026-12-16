import NormalizeJ4
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Appendix J.4, p. 129, (J.8). The common denominator allows the
reciprocal error to be factored out of the Euclidean norm. Only the
coordinatewise floor incurs a factor of the square root of the dimension. -/
namespace CoconutDecember.J4

open PldrLlm J1
open scoped BigOperators

private theorem grid_dist_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    (g : ℝ) (hg : 0 ≤ g) (h : ∀ i, dist (x i) (y i) ≤ g) :
    dist x y ≤ Real.sqrt (n : ℝ) * g := by
  rw [EuclideanSpace.dist_eq]
  calc
    _ ≤ Real.sqrt (∑ _ : Fin n, g^2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (h i) 2
    _ = Real.sqrt (n : ℝ) * g := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hg]

/-- Euclidean error of the complete rational normalization, relative to
unit-gain zero-bias PLDR LayerNorm on the same input. -/
theorem normalize_vector_error {n : ℕ} (eps : ℚ) (x : Fin n → ℚ)
    (L U δ : ℚ) (steps s : ℕ) (τ Uu : ℝ)
    (hL : 0 < L) (hLU : L ≤ U) (hlo : L^2 ≤ eps) (hhi : radicand eps x ≤ U^2)
    (hδ : 0 ≤ δ) (hsteps : (U - L) / 2^steps ≤ δ)
    (hbudget : (δ : ℝ) ≤ τ * (L : ℝ)^2 / (2 * max 1 Uu))
    (hgrid : Real.sqrt (n : ℝ) * (1 / (2 : ℝ)^s) ≤ τ / 2)
    (hu : ‖(WithLp.toLp 2 (fun i => (centered x i : ℝ)) : EuclideanSpace ℝ (Fin n))‖ ≤ Uu) :
    dist (WithLp.toLp 2 (fun i => (normalize eps x L U δ steps s i : ℝ)) :
        EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 (lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun j => (x j : ℝ)))) ≤ τ := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (centered x i : ℝ))
  let t := Real.sqrt (radicand eps x : ℝ)
  let den := sharedDenominator eps x L U δ steps
  let est : EuclideanSpace ℝ (Fin n) := (den : ℝ)⁻¹ • u
  let ex : EuclideanSpace ℝ (Fin n) := t⁻¹ • u
  let out : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i => (normalize eps x L U δ steps s i : ℝ))
  obtain ⟨hLt, htden, hwidth⟩ := sharedDenominator_spec eps x L U δ steps hL hLU hlo hhi hδ hsteps
  have hL' : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hM : 0 < max 1 Uu := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hrecip : |t⁻¹ - (den : ℝ)⁻¹| ≤ (δ : ℝ) / (L : ℝ)^2 := by
    simpa only [one_div, abs_one, one_mul, t, den] using
      divide_error 1 _ _ _ _ hL' hLt htden hwidth
  have hnorm : dist ex est ≤ τ / 2 := by
    rw [dist_eq_norm, show ex - est = (t⁻¹ - (den : ℝ)⁻¹) • u from (sub_smul _ _ _).symm,
      norm_smul, Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right hrecip (norm_nonneg u)).trans
    rw [div_mul_eq_mul_div₀, div_le_iff₀ (sq_pos_of_pos hL')]
    have h₁ := mul_le_mul_of_nonneg_right (hu.trans (le_max_right 1 Uu)) hδ'
    have h₂ := (le_div_iff₀ (mul_pos two_pos hM)).1 hbudget
    change ‖u‖ * (δ : ℝ) ≤ _ at h₁
    nlinarith only [h₁, h₂]
  have hround : dist est out ≤ τ / 2 := by
    refine (grid_dist_le est out (1 / (2 : ℝ)^s) (by positivity) ?_).trans hgrid
    intro i
    rw [Real.dist_eq]
    change |(den : ℝ)⁻¹ * (centered x i : ℝ) - ((roundDown s (centered x i / den) : ℚ) : ℝ)| ≤ _
    rw [mul_comm (den : ℝ)⁻¹, ← div_eq_mul_inv, roundDown_cast, Rat.cast_div]
    obtain ⟨hn, hl⟩ := roundDown_error s ((centered x i : ℝ) / (den : ℝ))
    rw [abs_of_nonneg hn]
    exact hl.le
  have hex : (WithLp.toLp 2 (lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun j => (x j : ℝ))) :
      EuclideanSpace ℝ (Fin n)) = ex := by
    ext i
    change _ = t⁻¹ * (centered x i : ℝ)
    simp only [lnEps, one_mul, add_zero, t, centered_cast, radicand_cast,
      div_eq_mul_inv, mul_comm]
  rw [hex]
  change dist out ex ≤ τ
  calc
    _ = dist ex out := dist_comm _ _
    _ ≤ dist ex est + dist est out := dist_triangle _ _ _
    _ ≤ τ / 2 + τ / 2 := add_le_add hnorm hround
    _ = τ := by ring

/-- The vector estimate for the evaluator using the least sufficient fuel
from (J.7), for a positive requested root tolerance. -/
theorem normalize_auto_vector_error {n : ℕ} (eps : ℚ) (x : Fin n → ℚ)
    (L U δ : ℚ) (s : ℕ) (τ Uu : ℝ)
    (hL : 0 < L) (hLU : L ≤ U) (hlo : L^2 ≤ eps) (hhi : radicand eps x ≤ U^2)
    (hδ : 0 < δ) (hbudget : (δ : ℝ) ≤ τ * (L : ℝ)^2 / (2 * max 1 Uu))
    (hgrid : Real.sqrt (n : ℝ) * (1 / (2 : ℝ)^s) ≤ τ / 2)
    (hu : ‖(WithLp.toLp 2 (fun i => (centered x i : ℝ)) : EuclideanSpace ℝ (Fin n))‖ ≤ Uu) :
    dist (WithLp.toLp 2 (fun i => (normalize eps x L U δ (bisectionFuel δ L U) s i : ℝ)) :
        EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 (lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun j => (x j : ℝ)))) ≤ τ :=
  normalize_vector_error eps x L U δ _ s τ Uu hL hLU hlo hhi hδ.le
    (bisectionFuel_sufficient δ L U hδ) hbudget hgrid hu

#print axioms normalize_auto_vector_error
#print axioms normalize_vector_error

end CoconutDecember.J4
