import PEEOSFinalWriteError
import PEEOSScaleBudget

/-! The exact carrier margins at the input and output of the last A.7
write. The final normalization uses a second epsilon after the incoming
cleanup LayerNorm. -/
namespace CoconutDecember.PERunWriteScale

open A7 I4 PECleanup PEEOSMargins

variable {p : ℕ}

private theorem halfMoment_smul (v : V p) (γ : ℝ) :
    halfMoment (γ • v) = γ^2 * halfMoment v := by
  unfold halfMoment
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

/-- A positive cleanup-input carrier has a uniform lower bound from the
inverse-square margin, in a form rational in epsilon. -/
theorem cleanupEntrance_margin (eps γ : ℝ) (he : 0 < eps) (hγ : 0 < γ)
    (hγ₂ : γ⁻¹^2 ≤ 1 + 3*eps) : 1/(2 + 3*eps) ≤ γ := by
  have hi : γ⁻¹ ≤ 2 + 3*eps := by
    nlinarith only [hγ₂, sq_nonneg (γ⁻¹ - 1/2)]
  have h := mul_le_mul_of_nonneg_right hi hγ.le
  rw [inv_mul_cancel₀ hγ.ne'] at h
  exact (div_le_iff₀ (by linarith)).2 (by simpa only [mul_comm γ] using h)

private theorem carrier_smul (v : V p) (carrier : Fin p) (γ : ℝ) (hone : v carrier = 1) :
    (γ • v) carrier = γ := by
  simp only [Pi.smul_apply, smul_eq_mul, hone, mul_one]

/-- Exact inverse-square recurrence for the output of the final A.7 block. -/
theorem cleanupScale_inverseSquare (v : V p) (carrier : Fin p) (eps K γ : ℝ)
    (he : 0 < eps) (hK : 0 < K) (hγ : 0 < γ) (hone : v carrier = 1) :
    let ref := γ • v
    let κ := scale eps 1 K (halfMoment ref) * ref carrier
    0 < κ ∧ κ⁻¹^2 = halfMoment v + eps/K^2 * γ⁻¹^2 := by
  dsimp only
  let μ := halfMoment v
  have hm : 0 ≤ μ := by unfold μ halfMoment; positivity
  have hscale : scale eps 1 K (halfMoment (γ • v)) * (γ • v) carrier =
      scale eps 1 (K*γ) μ := by
    rw [halfMoment_smul, carrier_smul v carrier γ hone]
    change scale eps 1 K (γ^2 * μ) * γ = _
    unfold scale
    rw [show K^2 * (γ^2 * μ) = (K*γ)^2 * μ by ring]
    ring
  rw [hscale]
  refine ⟨by unfold scale; positivity, ?_⟩
  rw [invSq_scale eps 1 (K*γ) μ he zero_lt_one (mul_pos hK hγ) hm]
  field_simp [hK.ne', hγ.ne']
  unfold μ
  ring

/-- The existing A.7 gain bound and the selected successor's moment imply
an output carrier greater than zero, with inverse square below two. -/
theorem cleanupScale_margin (v : V p) (carrier : Fin p) (eps K γ : ℝ)
    (he : 0 < eps) (hK : 0 < K) (hγ : 0 < γ)
    (hγ₂ : γ⁻¹^2 ≤ halfMoment v + 3*eps)
    (hv : halfMoment v ≤ 1) (hone : v carrier = 1)
    (hg : eps*(2+16*(1+eps)) ≤ K^2) :
    let ref := γ • v
    let κ := scale eps 1 K (halfMoment ref) * ref carrier
    0 < κ ∧ κ⁻¹^2 < 2 ∧ 1/2 ≤ κ := by
  dsimp only
  let κ := scale eps 1 K (halfMoment (γ • v)) * (γ • v) carrier
  obtain ⟨hpos, hinv⟩ := cleanupScale_inverseSquare v carrier eps K γ he hK hγ hone
  change 0 < κ at hpos
  change κ⁻¹^2 = _ at hinv
  have ht : γ⁻¹^2 < 2+16*(1+eps) := by linarith only [hγ₂, hv, he]
  have hr : eps/K^2 * γ⁻¹^2 < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (sq_pos_of_pos hK)]
    exact (mul_lt_mul_of_pos_left ht he).trans_le hg
  have htwo : κ⁻¹^2 < 2 := by linarith only [hinv, hv, hr]
  have hlower : 1/2 ≤ κ := by
    exact (one_div_le_one_div_of_le (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))
      ((Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).2 (by norm_num))).trans
      (PEEOSScaleBudget.carrier_lower_of_inverseSquare κ hpos htwo.le)
  exact ⟨hpos, htwo, hlower⟩

/-- The normalized exact residual is the paired successor again, at the
output carrier used by the numerical write handoff. -/
theorem exactCleanupOutput [NeZero p] (v : V p) (carrier : Fin p) (eps K γ : ℝ)
    (hone : v carrier = 1) :
    let ref := γ • v
    let κ := scale eps 1 K (halfMoment ref) * ref carrier
    exactNormalize eps (WithLp.toLp 2 (K • pair ref)) = WithLp.toLp 2 (κ • pair v) := by
  dsimp only
  have h : pair (γ • v) = γ • pair v := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [pair, Fin.append_left, Pi.smul_apply]
    · simp only [pair, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_neg]
  rw [show exactNormalize eps (WithLp.toLp 2 (K • pair (γ • v))) =
      WithLp.toLp 2 (scale eps 1 K (halfMoment (γ • v)) • pair (γ • v)) from
    congrArg (WithLp.toLp 2) (paired_layerNorm (γ • v) eps 1 K)]
  rw [h, smul_smul, carrier_smul v carrier γ hone]

/-- With an exact paired cleanup entrance on the target control plateau,
the actual A.7 matrices realize precisely the residual used above. -/
theorem exactCleanupResidual (l : Layout p) (q : Fin p) (ref : V p) (K : ℝ)
    (href : Reference l q ref) (ha : ¬ kept l l.accept)
    (haccept : ref l.accept = if q ∈ l.accepting then ref l.carrier else 0) :
    residual l K (pair ref) = K • pair ref := by
  funext i
  have h := PEEOSFinalWriteError.cleanupResidual_error l q (pair ref) ref 0 K href ha haccept
    (div_nonneg href.positive.le (by positivity)) (by intro j; simp) i
  simpa only [mul_zero, abs_nonpos_iff, sub_eq_zero] using h

#print axioms cleanupEntrance_margin
#print axioms cleanupScale_inverseSquare
#print axioms cleanupScale_margin
#print axioms exactCleanupOutput
#print axioms exactCleanupResidual

end CoconutDecember.PERunWriteScale
