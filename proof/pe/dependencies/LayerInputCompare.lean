import LayerRange

/-! Compare exact layers on different hidden inputs with the same past.
The resulting inequality is the local step consumed by LayerRecurrence. -/

namespace CoconutDecember.I4
open I10 J5
open scoped BigOperators

theorem exactLayer_hidden_dist_le {d n : ℕ} [NeZero d]
    (W : LayerWeights d) (b : LayerBiases W) (eps R : ℚ) (past : LayerCache W n)
    (x y : EuclideanSpace ℝ (Fin d)) (heps : 0 < eps)
    (hds : ∀ h, 0 < (W.heads h).qkDim)
    (hx : ‖x‖ ≤ (R : ℝ)) (hy : ‖y‖ ≤ (R : ℝ))
    (hK : ∀ h i, ‖realVector (past h i).key‖ ≤ (((W.heads h).bounds R).K : ℝ))
    (hV : ∀ h i, ‖realVector (past h i).value‖ ≤ (((W.heads h).bounds R).V : ℝ)) :
    dist (exactLayer W b eps past x) (exactLayer W b eps past y) ≤
      W.realFactorA eps R * dist x y := by
  let E := dist x y
  let D h := ((W.heads h).bounds R).analyticD (W.heads h).scale
  let p h := WithLp.ofLp (exactProjectedHead (W.heads h) (past h) x)
  let q h := WithLp.ofLp (exactProjectedHead (W.heads h) (past h) y)
  let u := affineProjection W.WO b.bO (concatHeads W.valueDims p)
  let v := affineProjection W.WO b.bO (concatHeads W.valueDims q)
  have hR : 0 ≤ R := by exact_mod_cast (norm_nonneg _).trans hx
  have hD h : 0 ≤ D h :=
    (HeadBounds.D_bounds _ ((W.heads h).bounds_nonneg R hR)
      _ ((W.heads h).scale_bounds (hds h))).1
  have hE : 0 ≤ E := dist_nonneg
  have hcat : dist (WithLp.toLp 2 (concatHeads W.valueDims p) :
      EuclideanSpace ℝ (Fin (∑ h, W.valueDims h)))
      (WithLp.toLp 2 (concatHeads W.valueDims q)) ≤ Real.sqrt (∑ h, (D h)^2) * E := by
    have hs : 0 ≤ ∑ h, (D h)^2 := Finset.sum_nonneg fun h _ => sq_nonneg _
    refine (concatHeads_dist_le W.valueDims p q (fun h => D h * E)
      (fun h => mul_nonneg (hD h) hE) (fun h =>
        exactProjectedHead_dist_le (W.heads h) R (past h) x y (hds h) hx hy (hK h) (hV h))).trans_eq ?_
    rw [show (∑ h, (D h * E)^2) = (∑ h, (D h)^2)*E^2 by
      simp only [mul_pow, Finset.sum_mul]]
    rw [Real.sqrt_mul hs, Real.sqrt_sq hE]
  have ho : 0 ≤ (matrixBound W.WO : ℝ) := by exact_mod_cast matrixBound_nonneg W.WO
  have hof := (dist_affine_le_matrixBound W.WO b.bO _ _).trans (mul_le_mul_of_nonneg_left hcat ho)
  change dist (exactLayerTail W b eps (x + u)) (exactLayerTail W b eps (y + v)) ≤ _
  have hr : dist (x + u) (y + v) ≤ E + (matrixBound W.WO : ℝ) * (Real.sqrt (∑ h, (D h)^2) * E) := by
    exact (by
      simp only [dist_eq_norm, add_sub_add_comm]
      exact norm_add_le (x-y) (u-v) : dist (x + u) (y + v) ≤ E + dist u v).trans
      (add_le_add le_rfl hof)
  have hf : (0 : ℝ) ≤ (twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) : ℝ) := by
    exact_mod_cast twoNormGain_nonneg eps _ _ heps.le (matrixBound_nonneg W.W1) (matrixBound_nonneg W.W2)
  refine (exactLayerTail_dist_le W b eps heps _ _).trans
    ((mul_le_mul_of_nonneg_left hr hf).trans_eq ?_)
  unfold LayerWeights.realFactorA analyticA
  change _ = ((twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) : ℝ) *
    (1 + (matrixBound W.WO : ℝ) * Real.sqrt (∑ h, (D h)^2))) * E
  ring

def layerCompareBudget (pe : Bool) (q : ℕ) (C : ℚ) : ℚ :=
  (if pe then rowUnit q / 2 else rowUnit q) / C

theorem headWritePlan_budget {L : ℕ} (pe : Bool) (q dmax : ℕ) (C : ℚ)
    (M : Fin L → ℚ) (j : Fin L) :
    (headWritePlan pe q dmax C M j).2 = layerCompareBudget pe q C / M j := by
  cases pe <;> rfl

/-- Local error recurrence for the actual evaluator. The two evaluations
share the old cache and can start from different current hidden inputs. -/
theorem rationalLayer_step_hidden_error {d n L : ℕ} [NeZero d]
    (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (j : Fin L)
    (b : LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : ℕ)
    (past : LayerCache (net j) n) (x : Fin d → ℚ) (y : EuclideanSpace ℝ (Fin d))
    (heps : 0 < eps) (hR : ∀ l, 0 ≤ R l) (hmax : d ≤ dmax)
    (hds : ∀ h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ h, ((net j).heads h).qkDim ≤ dmax)
    (hvmax : ∀ h, ((net j).heads h).valueDim ≤ dmax)
    (hx : ‖realVector x‖ ≤ (R j : ℝ)) (hy : ‖y‖ ≤ (R j : ℝ))
    (hK : ∀ h i, ‖realVector (past h i).key‖ ≤ ((((net j).heads h).bounds (R j)).K : ℝ))
    (hV : ∀ h i, ‖realVector (past h i).value‖ ≤ ((((net j).heads h).bounds (R j)).V : ℝ)) :
    let ξ := layerCompareBudget pe (rowPrecision a k0 len (n+1)) (modelEvalConstant net eps R)
    dist (realVector (rationalLayer net R j b eps pe a k0 len dmax past x).2)
      (exactLayer (net j) b eps past y) ≤
      (net j).realFactorA eps (R j) * dist (realVector x) y + (ξ : ℝ) := by
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let q := rowPrecision a k0 len (n+1)
  let ξ := layerCompareBudget pe q C
  have hC : 0 < C := zero_lt_one.trans_le (modelEvalConstant_ge_one net eps R)
  have hM : (1 : ℝ) ≤ (M j : ℝ) := by
    exact_mod_cast (by
      exact (show (1 : ℚ) ≤ 3 by norm_num).trans
        ((net j).factorM_ge_three eps (R j) heps.le (hR j)) : 1 ≤ M j)
  have hξ : 0 ≤ (ξ : ℝ) := by
    have : 0 ≤ ξ := by
      cases pe
      · change 0 ≤ rowUnit q / C
        unfold rowUnit
        positivity
      · change 0 ≤ rowUnit q / 2 / C
        unfold rowUnit
        positivity
    exact_mod_cast this
  have hnum := rationalLayer_hidden_error net R j b eps pe a k0 len dmax past x
    heps hR hmax hds hkmax hvmax hx hV
  dsimp only at hnum
  rw [headWritePlan_budget, Rat.cast_div] at hnum
  have hexact := exactLayer_hidden_dist_le (net j) b eps (R j) past (realVector x) y
    heps hds hx hy hK hV
  exact local_compare _ _ _ (ξ : ℝ) _ _ (hnum.trans (layer_budget_fits _ _ hM hξ).1) hexact

#print axioms exactLayer_hidden_dist_le
#print axioms rationalLayer_step_hidden_error
end CoconutDecember.I4
