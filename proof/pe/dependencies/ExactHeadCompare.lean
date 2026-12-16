import HeadConcat
import SameRowAttention
import SoftmaxStability

/-! (I.6) and (I.9): compare exact heads at two real hidden rows,
with the same old rational cache and each row's actual current projection. -/

namespace CoconutDecember.I4
open I10 PldrLlm
open scoped BigOperators InnerProductSpace

private theorem scaled_inner_dist {k : ℕ}
    (σ Q K dq dk : ℝ) (q q' k₀ k₁ : EuclideanSpace ℝ (Fin k))
    (hσ : 0 ≤ σ) (hq : ‖q'‖ ≤ Q) (hk : ‖k₀‖ ≤ K)
    (hdq : dist q q' ≤ dq) (hdk : dist k₀ k₁ ≤ dk) :
    |σ * ⟪q, k₀⟫_ℝ - σ * ⟪q', k₁⟫_ℝ| ≤ σ * (K*dq + Q*dk) := by
  have hsplit : ⟪q, k₀⟫_ℝ - ⟪q', k₁⟫_ℝ =
      ⟪q-q', k₀⟫_ℝ + ⟪q', k₀-k₁⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [dist_eq_norm] at hdq hdk
  rw [← mul_sub, hsplit, abs_mul, abs_of_nonneg hσ]
  apply mul_le_mul_of_nonneg_left _ hσ
  calc
    _ ≤ |⟪q-q', k₀⟫_ℝ| + |⟪q', k₀-k₁⟫_ℝ| := abs_add_le ..
    _ ≤ _ := by
      apply add_le_add
      · rw [mul_comm K dq]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hdq hk (norm_nonneg _) ((norm_nonneg _).trans hdq))
      · exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hq hdk (norm_nonneg _) ((norm_nonneg _).trans hq))

private theorem realHead_dist {n k v : ℕ} [NeZero n]
    (σ Q K V dq dk dv : ℝ) (q q' : EuclideanSpace ℝ (Fin k))
    (ks ks' : Fin n → EuclideanSpace ℝ (Fin k))
    (vs vs' : Fin n → EuclideanSpace ℝ (Fin v))
    (hσ : 0 ≤ σ) (hq : ‖q'‖ ≤ Q) (hk : ∀ j, ‖ks j‖ ≤ K)
    (hv : ∀ j, ‖vs' j‖ ≤ V)
    (hdq : dist q q' ≤ dq) (hdk : ∀ j, dist (ks j) (ks' j) ≤ dk)
    (hdv : ∀ j, dist (vs j) (vs' j) ≤ dv) :
    dist (mixture (softmax (headScores σ q ks)) vs)
      (mixture (softmax (headScores σ q' ks')) vs') ≤
        dv + V * (2 * (σ * (K*dq + Q*dk))) := by
  let s := headScores σ q ks
  let t := headScores σ q' ks'
  let δ := σ * (K*dq + Q*dk)
  have hs (j : Fin n) : |s j - t j| ≤ δ :=
    scaled_inner_dist σ Q K dq dk q q' (ks j) (ks' j) hσ hq (hk j) hdq (hdk j)
  let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hs j₀)
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv j₀)
  change dist (mixture (softmax s) vs) (mixture (softmax t) vs') ≤ _
  rw [dist_eq_norm]
  exact (mixture_perturb_le (softmax t) (softmax s) vs' vs dv V
    (fun j => (softmax_pos s j).le) (softmax_sum_one s)
    (fun j => by simpa only [dist_eq_norm] using hdv j) hv).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (softmax_l1_le s t δ hδ hs) hV) dv)

private noncomputable def exactKeys {n d : ℕ} (W : HeadWeights d)
    (past : Fin n → KV W.qkDim W.valueDim) (h : EuclideanSpace ℝ (Fin d)) :
    Fin (n+1) → EuclideanSpace ℝ (Fin W.qkDim) :=
  Fin.snoc (fun i => realVector (past i).key) (affineProjection W.WK W.bK (WithLp.ofLp h))

private noncomputable def exactValues {n d : ℕ} (W : HeadWeights d)
    (past : Fin n → KV W.qkDim W.valueDim) (h : EuclideanSpace ℝ (Fin d)) :
    Fin (n+1) → EuclideanSpace ℝ (Fin W.valueDim) :=
  Fin.snoc (fun i => realVector (past i).value) (affineProjection W.WV W.bV (WithLp.ofLp h))

/-- Same cache and actual projections, even when the exact intermediate
hidden input is real rather than a represented rational row. -/
noncomputable def exactProjectedHead {n d : ℕ} (W : HeadWeights d)
    (past : Fin n → KV W.qkDim W.valueDim) (h : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin W.valueDim) :=
  let q := affineProjection W.WQ W.bQ (WithLp.ofLp h)
  mixture (softmax (headScores W.scale q (exactKeys W past h))) (exactValues W past h)

theorem exactProjectedHead_realVector {n d : ℕ} (W : HeadWeights d)
    (past : Fin n → KV W.qkDim W.valueDim) (x : Fin d → ℚ) :
    exactProjectedHead W past (realVector x) =
      readHead W.scale (realVector (projectQuery W x)) (idealCache past (projectKV W x)) := by
  have hk : exactKeys W past (realVector x) =
      fun i => realVector (idealCache past (projectKV W x) i).key := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [exactKeys, Fin.snoc_last, idealCache_current]
      exact (realVector_rationalAffine W.WK W.bK x).symm
    · simp only [exactKeys, Fin.snoc_castSucc, idealCache_old]
  have hv : exactValues W past (realVector x) =
      fun i => realVector (idealCache past (projectKV W x) i).value := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [exactValues, Fin.snoc_last, idealCache_current]
      exact (realVector_rationalAffine W.WV W.bV x).symm
    · simp only [exactValues, Fin.snoc_castSucc, idealCache_old]
  unfold exactProjectedHead readHead projectQuery
  rw [hk, hv, realVector_rationalAffine]
  rfl

private theorem affineProjection_one_margin {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (R : ℚ) (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ (R : ℝ)) :
    ‖affineProjection A b (WithLp.ofLp x)‖ ≤ (affineRadius A b R 1 : ℝ) := by
  refine (affine_norm_le A b R (WithLp.ofLp x) hx).trans ?_
  unfold affineRadius
  push_cast
  linarith

/-- The paper's analytic D coefficient for a change of hidden input to
one exact head. Old keys are kept fixed but their scores still vary
through the changed query. -/
theorem exactProjectedHead_dist_le {n d : ℕ} (W : HeadWeights d) (R : ℚ)
    (past : Fin n → KV W.qkDim W.valueDim) (x y : EuclideanSpace ℝ (Fin d))
    (hwidth : 0 < W.qkDim) (hx : ‖x‖ ≤ (R : ℝ)) (hy : ‖y‖ ≤ (R : ℝ))
    (hOldK : ∀ j, ‖realVector (past j).key‖ ≤ ((W.bounds R).K : ℝ))
    (hOldV : ∀ j, ‖realVector (past j).value‖ ≤ ((W.bounds R).V : ℝ)) :
    dist (exactProjectedHead W past x) (exactProjectedHead W past y) ≤
      (W.bounds R).analyticD W.scale * dist x y := by
  let H := W.bounds R
  let E := dist x y
  let q := affineProjection W.WQ W.bQ (WithLp.ofLp x)
  let q' := affineProjection W.WQ W.bQ (WithLp.ofLp y)
  have hq : ‖q'‖ ≤ (H.Q : ℝ) := affine_norm_le W.WQ W.bQ R _ hy
  have hK (j : Fin (n+1)) : ‖exactKeys W past x j‖ ≤ (H.K : ℝ) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [exactKeys, Fin.snoc_last, H, HeadWeights.bounds] using affineProjection_one_margin W.WK W.bK R x hx
    · simpa only [exactKeys, Fin.snoc_castSucc] using hOldK i
  have hV (j : Fin (n+1)) : ‖exactValues W past y j‖ ≤ (H.V : ℝ) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [exactValues, Fin.snoc_last, H, HeadWeights.bounds] using affineProjection_one_margin W.WV W.bV R y hy
    · simpa only [exactValues, Fin.snoc_castSucc] using hOldV i
  have hdq : dist q q' ≤ (H.aQ : ℝ) * E :=
    dist_affine_le_matrixBound W.WQ W.bQ (WithLp.ofLp x) (WithLp.ofLp y)
  have hdk (j : Fin (n+1)) :
      dist (exactKeys W past x j) (exactKeys W past y j) ≤ (H.aK : ℝ) * E := by
    have h := dist_affine_le_matrixBound W.WK W.bK (WithLp.ofLp x) (WithLp.ofLp y)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [exactKeys, Fin.snoc_last, H, E, HeadWeights.bounds, WithLp.toLp_ofLp] using h
    · simp only [exactKeys, Fin.snoc_castSucc, dist_self]
      exact dist_nonneg.trans h
  have hdv (j : Fin (n+1)) :
      dist (exactValues W past x j) (exactValues W past y j) ≤ (H.aV : ℝ) * E := by
    have h := dist_affine_le_matrixBound W.WV W.bV (WithLp.ofLp x) (WithLp.ofLp y)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [exactValues, Fin.snoc_last, H, E, HeadWeights.bounds, WithLp.toLp_ofLp] using h
    · simp only [exactValues, Fin.snoc_castSucc, dist_self]
      exact dist_nonneg.trans h
  calc
    _ ≤ (H.aV : ℝ)*E + (H.V : ℝ) *
        (2 * (W.scale * ((H.K : ℝ) * ((H.aQ : ℝ)*E) + (H.Q : ℝ) * ((H.aK : ℝ)*E)))) :=
      realHead_dist W.scale H.Q H.K H.V _ _ _ q q'
        (exactKeys W past x) (exactKeys W past y) (exactValues W past x) (exactValues W past y)
        (W.scale_bounds hwidth).1 hq hK hV hdq hdk hdv
    _ = _ := by
      change _ = H.analyticD W.scale * E
      unfold HeadBounds.analyticD
      ring

#print axioms exactProjectedHead_realVector
#print axioms exactProjectedHead_dist_le

end CoconutDecember.I4
