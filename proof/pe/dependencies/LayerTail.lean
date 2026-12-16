import SameRowAttention
import LayerResiduals
import LayerNormGain

/-! Evaluate the rational layer tail using the same work and storage grids
as J.5/J.6. Compare with the two exact PLDR normalizations and the FFN. -/

namespace CoconutDecember.I4
open I10 J5 PldrLlm

noncomputable def exactNormalize {d : ℕ} (eps : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (lnEps eps (fun _ => 1) (fun _ => 0) (WithLp.ofLp x))

theorem exactNormalize_dist_le {d : ℕ} [NeZero d] (eps : ℝ) (heps : 0 < eps)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dist (exactNormalize eps x) (exactNormalize eps y) ≤ dist x y / Real.sqrt eps :=
  layerNorm_dist_le eps heps (WithLp.ofLp x) (WithLp.ofLp y)

def normalizeWithPlan {d : ℕ} (plan : ℕ × ℚ) (last : Bool)
    (eps : ℚ) (x : Fin d → ℚ) : Fin d → ℚ :=
  normalizeOnGrid eps (centeredBound x) plan.2 (layerGrid last d plan.2 plan.1) x

theorem normalizeWithPlan_error {d L : ℕ} [NeZero d] (pe : Bool) (a k0 len i dmax : ℕ)
    (C : ℚ) (M : Fin L → ℚ) (j : Fin L) (last : Bool) (eps : ℚ) (x : Fin d → ℚ)
    (hdmax : d ≤ dmax) (heps : 0 < eps) (hC : 0 < C) (hM : ∀ j, 0 < M j) :
    let plan := headWritePlan pe (rowPrecision a k0 len i) dmax C M j
    dist (realVector (normalizeWithPlan plan last eps x)) (exactNormalize eps (realVector x)) ≤
      (plan.2 : ℝ) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  cases pe
  · exact normalizeNoPERow_error a k0 len i dmax C M j last eps _ x hd hdmax heps hC hM
      (centeredNorm_le_centeredBound x)
  · exact normalizePERow_error a k0 len i dmax (fun _ => C) (fun _ => M) j last eps _ x
      hd hdmax heps hC hM (centeredNorm_le_centeredBound x)

def rationalLayerTail {d : ℕ} (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ)
    (plan : ℕ × ℚ) (last : Bool) (r : Fin d → ℚ) : Fin d → ℚ :=
  let t := normalizeWithPlan plan false eps r
  normalizeWithPlan plan last eps (ffnResidual W b t)

noncomputable def exactLayerTail {d : ℕ} (W : LayerWeights d) (b : LayerBiases W)
    (eps : ℝ) (r : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  exactNormalize eps (exactFfnResidual W b (exactNormalize eps r))

theorem exactLayerTail_dist_le {d : ℕ} [NeZero d] (W : LayerWeights d) (b : LayerBiases W)
    (eps : ℚ) (heps : 0 < eps) (x y : EuclideanSpace ℝ (Fin d)) :
    dist (exactLayerTail W b eps x) (exactLayerTail W b eps y) ≤
      (twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) : ℝ) * dist x y := by
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hR : (0 : ℝ) ≤ (residualGain (matrixBound W.W1) (matrixBound W.W2) : ℝ) := by
    unfold residualGain
    push_cast
    have h1 : (0 : ℝ) ≤ (matrixBound W.W1 : ℝ) := by exact_mod_cast matrixBound_nonneg W.W1
    have h2 : (0 : ℝ) ≤ (matrixBound W.W2 : ℝ) := by exact_mod_cast matrixBound_nonneg W.W2
    positivity
  unfold exactLayerTail
  refine (exactNormalize_dist_le _ he _ _).trans ?_
  refine (div_le_div_of_nonneg_right ((exactFfnResidual_dist_le W b _ _).trans
    (mul_le_mul_of_nonneg_left (exactNormalize_dist_le _ he x y) hR)) (Real.sqrt_nonneg _)).trans_eq ?_
  push_cast [twoNormGain]
  rw [← mul_div_assoc, div_div, ← pow_two, Real.sq_sqrt he.le]
  ring

theorem rationalLayerTail_error {d L : ℕ} [NeZero d] (W : LayerWeights d) (b : LayerBiases W)
    (pe : Bool) (a k0 len i dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (j : Fin L)
    (last : Bool) (eps : ℚ) (r : Fin d → ℚ)
    (hdmax : d ≤ dmax) (heps : 0 < eps) (hC : 0 < C) (hM : ∀ j, 0 < M j) :
    let plan := headWritePlan pe (rowPrecision a k0 len i) dmax C M j
    dist (realVector (rationalLayerTail W b eps plan last r))
      (exactLayerTail W b eps (realVector r)) ≤
      ((plan.2 : ℝ)) + (residualGain (matrixBound W.W1) (matrixBound W.W2) : ℝ) *
        (plan.2 : ℝ) / Real.sqrt (eps : ℝ) := by
  let plan := headWritePlan pe (rowPrecision a k0 len i) dmax C M j
  let t := normalizeWithPlan plan false eps r
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hR : (0 : ℝ) ≤ (residualGain (matrixBound W.W1) (matrixBound W.W2) : ℝ) := by
    unfold residualGain
    push_cast
    have h1 : (0 : ℝ) ≤ (matrixBound W.W1 : ℝ) := by exact_mod_cast matrixBound_nonneg W.W1
    have h2 : (0 : ℝ) ≤ (matrixBound W.W2 : ℝ) := by exact_mod_cast matrixBound_nonneg W.W2
    positivity
  have hFirst : dist (realVector t) (exactNormalize eps (realVector r)) ≤ (plan.2 : ℝ) :=
    normalizeWithPlan_error pe a k0 len i dmax C M j false eps r hdmax heps hC hM
  have hLast := normalizeWithPlan_error pe a k0 len i dmax C M j last eps
    (ffnResidual W b t) hdmax heps hC hM
  dsimp only at hLast
  rw [realVector_ffnResidual] at hLast
  have hProp := (exactNormalize_dist_le eps he (exactFfnResidual W b (realVector t))
    (exactFfnResidual W b (exactNormalize eps (realVector r)))).trans
      (div_le_div_of_nonneg_right ((exactFfnResidual_dist_le W b _ _).trans
        (mul_le_mul_of_nonneg_left hFirst hR)) (Real.sqrt_nonneg _))
  exact (dist_triangle _ _ _).trans (add_le_add hLast hProp)

#print axioms exactNormalize_dist_le
#print axioms normalizeWithPlan_error
#print axioms exactLayerTail_dist_le
#print axioms rationalLayerTail_error
end CoconutDecember.I4
