import Residual

/-! Appendix A.7 p. 44, composed with the exact two-normalization
scale recurrence of Appendix A.5 (pp. 41–42). -/

namespace CoconutDecember.A7
open PldrLlm Matrix
variable {p r : ℕ}
variable (A : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin r) (Fin p) ℝ)
  (D : Matrix (Fin p) (Fin r) ℝ)

private theorem rho_nonneg_smul {ι : Type} (x : ι → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    rho (a • x) = a • rho x := by
  funext i
  change max (a * x i) 0 = a * max (x i) 0
  by_cases hx : 0 ≤ x i
  · rw [max_eq_left hx, max_eq_left (mul_nonneg ha hx)]
  · have h := le_of_not_ge hx
    rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha h), mul_zero]

/-- Real-matrix version of `Coconut.source_smul` in the pinned legacy
`Coconut.Compiler`: distribute matrix action and use ReLU homogeneity. -/
theorem logical_nonneg_smul (v : Fin p → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    logical A C D (a • v) = a • logical A C D v := by
  simp only [logical, Matrix.mulVec_smul, rho_nonneg_smul _ a ha, smul_add]

private theorem scale_pair_vector (v : Fin p → ℝ) (a : ℝ) :
    pair (a • v) = a • pair v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [pair, Pi.smul_apply, Fin.append_left, Fin.append_right, smul_eq_mul, mul_neg]

/-- The last exact row normalization acts by one common scale on the A.7
output for every input row to the residual FFN. -/
theorem lastLN_arbitrary [NeZero p] (eps K : ℝ) (z : Fin (p+p) → ℝ) :
    lnEps eps (fun _ => 1) (fun _ => 0) (physicalResidual A C D K z) =
      scale eps 1 K (halfMoment (logical A C D (halfDiff z))) •
        pair (logical A C D (halfDiff z)) := by
  rw [residual_exact]
  exact paired_layerNorm _ eps 1 K

/-- On paired input to the first LayerNorm, the concrete A.7 matrices
realize both the logical map and the exact (A.5) inverse-square update. -/
theorem block_A7_A5 [NeZero p] (v : Fin p → ℝ) (eps K k : ℝ)
    (he : 0 < eps) (hK : 0 < K) (hk : 0 < k) :
    ∃ k' : ℝ,
      lnEps eps (fun _ => 1) (fun _ => 0)
        (physicalResidual A C D K
          (lnEps eps (fun _ => 1) (fun _ => 0) (k • pair v))) =
          k' • pair (logical A C D v) ∧
      0 < k' ∧
      k'⁻¹ ^ 2 = halfMoment (logical A C D v) +
        (eps / K^2) * (halfMoment v + eps * (k⁻¹)^2) := by
  apply block_A5_from_residual v (logical A C D v) (physicalResidual A C D K)
    eps K k he hK hk
  let a := scale eps 1 k (halfMoment v)
  have ha : 0 ≤ a := by
    dsimp [a, scale]
    positivity
  change physicalResidual A C D K (a • pair v) = (a * K) • pair (logical A C D v)
  rw [residual_exact, halfDiff_scaled_pair, logical_nonneg_smul A C D v a ha,
    scale_pair_vector, smul_smul, mul_comm K a]

#print axioms logical_nonneg_smul
#print axioms lastLN_arbitrary
#print axioms block_A7_A5

end CoconutDecember.A7
