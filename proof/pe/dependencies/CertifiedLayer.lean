import CertifiedHead
import LayerTail
import ExactHeadCompare
import HeadBudget

/-! I.4 same-input comparison for the executable J.5/J.6 layer.
An earlier cache is shared by the two evaluations. -/

namespace CoconutDecember.I4
open I10 J3 J5
open scoped BigOperators

abbrev LayerCache {d : ℕ} (W : LayerWeights d) (n : ℕ) :=
  (a : Fin W.headCount) → Fin n → KV (W.heads a).qkDim (W.heads a).valueDim

abbrev LayerWeights.valueDims {d : ℕ} (W : LayerWeights d) : Fin W.headCount → ℕ :=
  fun a => (W.heads a).valueDim

noncomputable def exactLayer {d n : ℕ} (W : LayerWeights d) (b : LayerBiases W) (eps : ℝ)
    (past : LayerCache W n) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let out := concatHeads W.valueDims (fun a => WithLp.ofLp (exactProjectedHead (W.heads a) (past a) x))
  exactLayerTail W b eps (x + affineProjection W.WO b.bO out)

def rationalLayer {d n L : ℕ} (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (j : Fin L)
    (b : LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : ℕ)
    (past : LayerCache (net j) n) (x : Fin d → ℚ) :
    LayerCache (net j) (n+1) × (Fin d → ℚ) :=
  let W := net j
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let plan := headWritePlan pe (rowPrecision a k0 len (n+1)) dmax C M j
  let h a' := certifiedProjectedOnline (W.heads a') (R j) x pe a k0 len dmax C M j (past a')
  let r := x + rationalAffine W.WO b.bO (concatHeads W.valueDims (fun a' => (h a').2))
  (fun a' => (h a').1, rationalLayerTail W b eps plan (decide (j.val+1=L)) r)

theorem rationalLayer_hidden_error {d n L : ℕ} [NeZero d]
    (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (j : Fin L)
    (b : LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : ℕ)
    (past : LayerCache (net j) n) (x : Fin d → ℚ)
    (heps : 0 < eps) (hR : ∀ l, 0 ≤ R l) (hmax : d ≤ dmax)
    (hds : ∀ h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ h, ((net j).heads h).qkDim ≤ dmax)
    (hvmax : ∀ h, ((net j).heads h).valueDim ≤ dmax)
    (hx : ‖realVector x‖ ≤ (R j : ℝ))
    (hV : ∀ h i, ‖realVector (past h i).value‖ ≤ ((((net j).heads h).bounds (R j)).V : ℝ)) :
    let C := modelEvalConstant net eps R
    let M := modelFactors net eps R
    let plan := headWritePlan pe (rowPrecision a k0 len (n+1)) dmax C M j
    dist (realVector (rationalLayer net R j b eps pe a k0 len dmax past x).2)
      (exactLayer (net j) b eps past (realVector x)) ≤ ((M j : ℝ)-1) * (plan.2 : ℝ) := by
  let W := net j
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let plan := headWritePlan pe (rowPrecision a k0 len (n+1)) dmax C M j
  let τ := (plan.2 : ℝ)
  let H h := (W.heads h).bounds (R j)
  let hNum (h : Fin W.headCount) :=
    (certifiedProjectedOnline (W.heads h) (R j) x pe a k0 len dmax C M j (past h)).2
  let hRef (h : Fin W.headCount) := WithLp.ofLp (exactProjectedHead (W.heads h) (past h) (realVector x))
  let r := x + rationalAffine W.WO b.bO (concatHeads W.valueDims hNum)
  let s := realVector x + affineProjection W.WO b.bO (concatHeads W.valueDims hRef)
  let F := (residualGain (matrixBound W.W1) (matrixBound W.W2) : ℝ)
  let f := (twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) : ℝ)
  let o := (matrixBound W.WO : ℝ)
  let G h := (H h).analyticG (W.heads h).scale
  let g := Real.sqrt (∑ h, (G h)^2) + Real.sqrt (W.headCount : ℝ)
  have hC := modelEvalConstant_ge_one net eps R
  have hM3 l : (3 : ℚ) ≤ M l := (net l).factorM_ge_three eps (R l) heps.le (hR l)
  have hM1 l : (1 : ℚ) ≤ M l := (by norm_num : (1 : ℚ) ≤ 3).trans (hM3 l)
  have hMpos l : 0 < M l := zero_lt_one.trans_le (hM1 l)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have htQ : 0 < plan.2 := by
    have hMj := hMpos j
    cases pe
    · change 0 < noPEBudget _ C (M j)
      unfold noPEBudget rowUnit
      positivity
    · change 0 < peBudget _ C (M j)
      unfold peBudget rowUnit
      positivity
  have ht : 0 ≤ τ := by
    dsimp only [τ]
    exact_mod_cast htQ.le
  have hf : 0 ≤ f := by
    dsimp only [f]
    exact_mod_cast twoNormGain_nonneg eps _ _ heps.le (matrixBound_nonneg W.W1) (matrixBound_nonneg W.W2)
  have ho : 0 ≤ o := by
    dsimp only [o]
    exact_mod_cast matrixBound_nonneg W.WO
  have hG h : 0 ≤ G h :=
    (HeadBounds.G_bounds (H h) ((W.heads h).bounds_nonneg (R j) (hR j))
      (W.heads h).scale ((W.heads h).scale_bounds (hds h))).1
  have hhead h : dist (realVector (hNum h)) (WithLp.toLp 2 (hRef h)) ≤ τ + G h * (τ/2) := by
    have h0 := certifiedProjectedOnline_error (W.heads h) (R j) x pe a k0 len dmax C M j
      (past h) (hds h) (hkmax h) (hvmax h) hC hM1 hx (hV h)
    rw [← exactProjectedHead_realVector] at h0
    exact h0
  have hcat : dist (realVector (concatHeads W.valueDims hNum))
      (WithLp.toLp 2 (concatHeads W.valueDims hRef)) ≤ g * τ := by
    rw [realVector_concatHeads]
    exact concatHeads_dist_le_budget W.valueDims (fun h i => (hNum h i : ℝ)) hRef G τ ht hG hhead
  have hr : dist (realVector r) s ≤ o * (g * τ) := by
    have ha : realVector r = realVector x +
        affineProjection W.WO b.bO (WithLp.ofLp (realVector (concatHeads W.valueDims hNum))) := by
      dsimp only [r]
      rw [realVector_add, realVector_rationalAffine]
      rfl
    rw [ha]
    dsimp [s]
    rw [dist_add_left]
    exact (dist_affine_le_matrixBound W.WO b.bO _ _).trans (mul_le_mul_of_nonneg_left hcat ho)
  have htail := rationalLayerTail_error W b pe a k0 len (n+1) dmax C M j
    (decide (j.val+1=L)) eps r hmax heps hCpos hMpos
  have hprop := (exactLayerTail_dist_le W b eps heps (realVector r) s).trans
    (mul_le_mul_of_nonneg_left hr hf)
  let Ma := analyticM eps (matrixBound W.WO) (matrixBound W.W1) (matrixBound W.W2) H
    (fun h => (W.heads h).scale)
  change dist (realVector (rationalLayerTail W b eps plan (decide (j.val+1=L)) r))
    (exactLayerTail W b eps s) ≤ ((M j : ℝ)-1) * τ
  calc
    _ ≤ (τ + F*τ/Real.sqrt (eps : ℝ)) + f*(o*(g*τ)) :=
      (dist_triangle _ _ _).trans (add_le_add htail hprop)
    _ ≤ (Ma - 1) * τ := by
      change _ ≤ (3 + f*o*g + (1 / Real.sqrt (eps : ℝ))*F - 1)*τ
      simp only [div_eq_mul_inv, one_mul]
      nlinarith only [ht]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sub_le_sub_right (W.analyticM_le_factorM eps (R j) heps (hR j) hds) 1) ht

#print axioms rationalLayer_hidden_error

end CoconutDecember.I4
