import HeadConcat

/-! Exact rational evaluations of the two residuals in (J.9).
The paper treats any unspecified bias as zero. -/
namespace CoconutDecember.I4

open I10

structure LayerBiases {d : ℕ} (W : LayerWeights d) where
  bO : Fin d → ℚ
  b1 : Fin W.ffnDim → ℚ
  b2 : Fin d → ℚ

def LayerBiases.zero {d : ℕ} (W : LayerWeights d) : LayerBiases W :=
  ⟨0, 0, 0⟩

def reluRow {ι : Type*} {𝕜 : Type*} [LinearOrder 𝕜] [Zero 𝕜] (x : ι → 𝕜) :
    ι → 𝕜 :=
  fun i => max (x i) 0

-- The scalar step reuses Coconut.relu_stability in the pinned PE snapshot.
private theorem abs_relu_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a-b| :=
  abs_max_sub_max_le_abs a b 0

theorem reluRow_dist_le {d : ℕ} (x y : Fin d → ℝ) :
    dist (WithLp.toLp 2 (reluRow x) : EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (reluRow y)) ≤
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  change (dist (max (x i) 0) (max (y i) 0))^2 ≤ (dist (x i) (y i))^2
  simp only [Real.dist_eq]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_relu_sub_le _ _) _

private theorem realVector_reluRow {d : ℕ} (x : Fin d → ℚ) :
    realVector (reluRow x) = WithLp.toLp 2 (reluRow (fun i => (x i : ℝ))) := by
  ext i
  change ((max (x i) 0 : ℚ) : ℝ) = max (x i : ℝ) 0
  by_cases h : 0 ≤ x i
  · have hr : 0 ≤ (x i : ℝ) := by exact_mod_cast h
    rw [max_eq_left h, max_eq_left hr]
  · have hq : x i ≤ 0 := le_of_not_ge h
    have hr : (x i : ℝ) ≤ 0 := by exact_mod_cast hq
    rw [max_eq_right hq, max_eq_right hr, Rat.cast_zero]

def ffnResidual {d : ℕ} (W : LayerWeights d) (b : LayerBiases W) (t : Fin d → ℚ) :
    Fin d → ℚ :=
  t + rationalAffine W.W2 b.b2 (reluRow (rationalAffine W.W1 b.b1 t))

noncomputable def exactFfnResidual {d : ℕ} (W : LayerWeights d) (b : LayerBiases W)
    (t : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  t + affineProjection W.W2 b.b2
    (reluRow (WithLp.ofLp (affineProjection W.W1 b.b1 (WithLp.ofLp t))))

theorem realVector_add {d : ℕ} (x y : Fin d → ℚ) :
    realVector (x + y) = realVector x + realVector y := by
  ext i
  exact Rat.cast_add _ _

theorem realVector_ffnResidual {d : ℕ} (W : LayerWeights d) (b : LayerBiases W)
    (t : Fin d → ℚ) :
    realVector (ffnResidual W b t) = exactFfnResidual W b (realVector t) := by
  unfold ffnResidual exactFfnResidual
  rw [realVector_add, realVector_rationalAffine]
  change realVector t + affineProjection W.W2 b.b2
    (WithLp.ofLp (realVector (reluRow (rationalAffine W.W1 b.b1 t)))) = _
  rw [realVector_reluRow]
  change realVector t + affineProjection W.W2 b.b2
    (reluRow (WithLp.ofLp (realVector (rationalAffine W.W1 b.b1 t)))) = _
  rw [realVector_rationalAffine]
  rfl

theorem exactFfnResidual_dist_le {d : ℕ} (W : LayerWeights d) (b : LayerBiases W)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dist (exactFfnResidual W b x) (exactFfnResidual W b y) ≤
      (residualGain (matrixBound W.W1) (matrixBound W.W2) : ℝ) * dist x y := by
  let p := affineProjection W.W1 b.b1 (WithLp.ofLp x)
  let q := affineProjection W.W1 b.b1 (WithLp.ofLp y)
  let r := affineProjection W.W2 b.b2 (reluRow (WithLp.ofLp p))
  let s := affineProjection W.W2 b.b2 (reluRow (WithLp.ofLp q))
  have h1 : dist p q ≤ (matrixBound W.W1 : ℝ) * dist x y :=
    dist_affine_le_matrixBound W.W1 b.b1 (WithLp.ofLp x) (WithLp.ofLp y)
  have hRelu : dist (WithLp.toLp 2 (reluRow (WithLp.ofLp p)) : EuclideanSpace ℝ (Fin W.ffnDim))
      (WithLp.toLp 2 (reluRow (WithLp.ofLp q))) ≤ dist p q :=
    reluRow_dist_le (WithLp.ofLp p) (WithLp.ofLp q)
  have h2 : dist r s ≤ (matrixBound W.W2 : ℝ) *
      ((matrixBound W.W1 : ℝ) * dist x y) :=
    (dist_affine_le_matrixBound W.W2 b.b2
      (reluRow (WithLp.ofLp p)) (reluRow (WithLp.ofLp q))).trans
        (mul_le_mul_of_nonneg_left (hRelu.trans h1) (by exact_mod_cast matrixBound_nonneg W.W2))
  change dist (x+r) (y+s) ≤ _
  calc
    _ ≤ dist x y + dist r s := by
      simp only [dist_eq_norm, add_sub_add_comm]
      exact norm_add_le _ _
    _ ≤ dist x y + (matrixBound W.W2 : ℝ) * ((matrixBound W.W1 : ℝ) * dist x y) :=
      add_le_add le_rfl h2
    _ = _ := by unfold residualGain; push_cast; ring

#print axioms realVector_ffnResidual
#print axioms reluRow_dist_le
#print axioms exactFfnResidual_dist_le

end CoconutDecember.I4
