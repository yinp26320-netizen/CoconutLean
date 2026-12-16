import PEFirstLayerWeights
import PEGeometricOnline
import LayerTail

/-! B.7 to B.24 at numerical EOS. Compose the Euclidean error of
the actual attention residual with the shared B.21 layer-tail bounds. -/
namespace CoconutDecember.PEFirstBlockError

open I4 I10 J5 PEGeometricLoadQ PEGeometricOnline PEGeometricPrefix
open scoped BigOperators

variable {p L n : ℕ}

/-- The two work-grid writes with the actual reduced B.21 rational FFN,
starting just after the first attention residual (B.7). -/
def numericTail (hp : 5 ≤ p) (a k0 len i dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (layer : Fin L)
    (eps K m : ℚ) (t0 rs : QV p) (r : QV (p+p)) : QV (p+p) :=
  let t := workNormalizeQ a k0 len i dmax C M layer eps r
  workNormalizeQ a k0 len i dmax C M layer eps (loadResidualQ hp K m t0 rs t)

/-- The B.21 reference tail also accepts arbitrary physical residuals. -/
noncomputable def referenceTail (hp : 5 ≤ p) (eps K m : ℝ)
    (t0 rs : Fin p → ℝ) (r : EuclideanSpace ℝ (Fin (p+p))) :
    EuclideanSpace ℝ (Fin (p+p)) :=
  exactNormalize eps
    (WithLp.toLp 2 (PEEOSReferenceLoad.loadResidual hp K m t0 rs
      (WithLp.ofLp (exactNormalize eps r))))

/-- The layer adapter identifies the exact residual through its cast. This
also identifies both rational evaluators, by injectivity of the cast. -/
theorem ffnResidual_eq_loadResidualQ (hp : 5 ≤ p) (W : LayerWeights (p+p))
    (b : LayerBiases W) (K m : ℚ) (t0 rs : QV p)
    (hF : ∀ x : EuclideanSpace ℝ (Fin (p+p)),
      exactFfnResidual W b x = WithLp.toLp 2
        (PEEOSReferenceLoad.loadResidual hp (K : ℝ) (m : ℝ)
          (fun j => (t0 j : ℝ)) (fun j => (rs j : ℝ)) (WithLp.ofLp x)))
    (t : QV (p+p)) :
    ffnResidual W b t = loadResidualQ hp K m t0 rs t := by
  have h : realVector (ffnResidual W b t) = realVector (loadResidualQ hp K m t0 rs t) := by
    rw [realVector_ffnResidual, hF]
    change WithLp.toLp 2 (PEEOSReferenceLoad.loadResidual hp (K : ℝ) (m : ℝ)
      (fun j => (t0 j : ℝ)) (fun j => (rs j : ℝ)) (fun j => (t j : ℝ))) =
        WithLp.toLp 2 (fun j => (loadResidualQ hp K m t0 rs t j : ℝ))
    rw [loadResidualQ_cast]
  funext j
  have hj : (ffnResidual W b t j : ℝ) = (loadResidualQ hp K m t0 rs t j : ℝ) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin (p+p)) => x j) h
  exact_mod_cast hj

/-- Reuse the shared rational tail for the actual B.21 circuit. The first
two terms are the two normalization errors after propagation, and the last
term propagates any incoming B.7 Euclidean distance. -/
theorem numericTail_error (hp : 5 ≤ p) (W : LayerWeights (p+p)) (b : LayerBiases W)
    (a k0 len i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (layer : Fin L)
    (eps K m : ℚ) (t0 rs : QV p) (r : QV (p+p))
    (ref : EuclideanSpace ℝ (Fin (p+p)))
    (hmax : p+p ≤ dmax) (heps : 0 < eps) (hC : 0 < C i) (hM : ∀ l, 0 < M i l)
    (hF : ∀ x : EuclideanSpace ℝ (Fin (p+p)),
      exactFfnResidual W b x = WithLp.toLp 2
        (PEEOSReferenceLoad.loadResidual hp (K : ℝ) (m : ℝ)
          (fun j => (t0 j : ℝ)) (fun j => (rs j : ℝ)) (WithLp.ofLp x))) :
    let τ : ℝ := (peBudget (rowPrecision a k0 len i) (C i) (M i layer) : ℝ)
    dist (realVector (numericTail hp a k0 len i dmax C M layer eps K m t0 rs r))
      (referenceTail hp (eps : ℝ) (K : ℝ) (m : ℝ)
        (fun j => (t0 j : ℝ)) (fun j => (rs j : ℝ)) ref) ≤
      τ + (residualGain (matrixBound W.W1) (matrixBound W.W2) : ℝ) * τ / Real.sqrt eps +
        (twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) : ℝ) *
          dist (realVector r) ref := by
  have : NeZero (p+p) := ⟨by omega⟩
  let plan := headWritePlan true (rowPrecision a k0 len i) dmax (C i) (M i) layer
  have hNum : numericTail hp a k0 len i dmax C M layer eps K m t0 rs r =
      rationalLayerTail W b eps plan false r := by
    simp only [numericTail, rationalLayerTail, ffnResidual_eq_loadResidualQ hp W b K m t0 rs hF]
    rfl
  have hRef : referenceTail hp (eps : ℝ) (K : ℝ) (m : ℝ)
      (fun j => (t0 j : ℝ)) (fun j => (rs j : ℝ)) ref = exactLayerTail W b eps ref := by
    unfold referenceTail exactLayerTail
    rw [hF]
  dsimp only
  rw [hNum, hRef]
  have hLocal := rationalLayerTail_error W b true a k0 len i dmax (C i) (M i)
    layer false eps r hmax heps hC hM
  have hInput := exactLayerTail_dist_le W b eps heps (realVector r) ref
  exact (dist_triangle _ (exactLayerTail W b eps (realVector r)) _).trans (add_le_add hLocal hInput)

theorem euclidean_le_of_coordinate_le {d : ℕ} (x y : Fin d → ℝ) (E : ℝ)
    (hE : 0 ≤ E) (h : ∀ j, |x j - y j| ≤ E) :
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) ≤
      Real.sqrt (d : ℝ) * E := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.dist_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _ : Fin d, E^2 := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Real.dist_eq] using pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ = _ := by simp

/-- End-to-end first-block estimate at EOS on the actual online head,
offset, B.7 residual, B.21 FFN and both internal J.5 work-grid writes. -/
theorem eosOnline_output_error (hp : 5 ≤ p) (plan : Plan p L) (w : Fin n → Bool)
    (B Cpe : ℚ) (l : PECleanup.Layout p) (q0 init : Fin p) (eps K : ℚ)
    (W : LayerWeights (p+p)) (b : LayerBiases W)
    (hB : 1 < B) (hCpe : 1 ≤ Cpe) (hr : 0 < plan.r) (hpSq : p = plan.r^2) (hm : 2 ≤ plan.m)
    (heps : 0 < eps) (hmax : p+p ≤ plan.dmax) (hC : 0 < plan.C (n+2))
    (hM : ∀ i : Fin L, 0 < plan.M (n+2) i) (hR : 0 ≤ plan.radius (n+2))
    (hF : ∀ x : EuclideanSpace ℝ (Fin (p+p)),
      exactFfnResidual W b x = WithLp.toLp 2
        (PEEOSReferenceLoad.loadResidual hp (K : ℝ) (plan.m : ℝ)
          (PEEOSReferenceLoad.initTag l q0 init) (PECleanup.unit l.rightStack) (WithLp.ofLp x))) :
    let δ : ℝ := 1 / (2:ℝ)^(plan.a*(n+2)^2)
    let τ : ℝ := (peBudget (rowPrecision plan.a 2 n (n+2)) (plan.C (n+2))
      (plan.M (n+2) plan.first) : ℝ)
    let obs := PEGeometricReference.observations (plan.m : ℝ) (B : ℝ) w
    let shift := PEGeometricReference.offset (B : ℝ) (n+1)
    dist (realVector (eosOnline hp plan w B Cpe l q0 init eps K).2)
      (WithLp.toLp 2 (PEEOSReferenceLoad.readBlock hp l q0 init
        (eps : ℝ) (K : ℝ) (plan.m : ℝ) shift obs.1 obs.2)) ≤
      τ + (residualGain (matrixBound W.W1) (matrixBound W.W2) : ℝ) * τ / Real.sqrt eps +
        (twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) : ℝ) *
          (Real.sqrt ((p+p : ℕ) : ℝ) * (δ + 2*(τ+5*δ))) := by
  dsimp only
  let δ : ℝ := 1 / (2:ℝ)^(plan.a*(n+2)^2)
  let τ : ℝ := (peBudget (rowPrecision plan.a 2 n (n+2)) (plan.C (n+2))
    (plan.M (n+2) plan.first) : ℝ)
  let obs := PEGeometricReference.observations (plan.m : ℝ) (B : ℝ) w
  let shift := PEGeometricReference.offset (B : ℝ) (n+1)
  let refRow := fun j => pair (PEEOSReferenceLoad.eosHalf hp obs.1 obs.2) j + shift
  have hτ : 0 ≤ τ := by
    have hm' := hM plan.first
    dsimp only [τ]
    exact_mod_cast (show 0 ≤ peBudget (rowPrecision plan.a 2 n (n+2)) (plan.C (n+2))
      (plan.M (n+2) plan.first) by unfold peBudget rowUnit; positivity)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hRes := eosBeforeFirstNorm_error hp plan w B Cpe hB hCpe hr hpSq hm hC
    (hM plan.first) hR
  have hDist := euclidean_le_of_coordinate_le
    (fun j => (eosBeforeFirstNorm hp plan w B Cpe j : ℝ)) refRow
    (δ + 2*(τ+5*δ)) (by positivity) hRes
  have hCast (x : EuclideanSpace ℝ (Fin (p+p))) :
      exactFfnResidual W b x = WithLp.toLp 2
        (PEEOSReferenceLoad.loadResidual hp (K : ℝ) (plan.m : ℝ)
          (fun j => (initTagQ l q0 init j : ℝ)) (fun j => (unitQ l.rightStack j : ℝ))
          (WithLp.ofLp x)) := by
    rw [initTagQ_cast, unitQ_cast]
    exact hF x
  have hTail := numericTail_error hp W b plan.a 2 n (n+2) plan.dmax plan.C plan.M
    plan.first eps K plan.m (initTagQ l q0 init) (unitQ l.rightStack)
    (eosBeforeFirstNorm hp plan w B Cpe) (WithLp.toLp 2 refRow) hmax heps hC hM hCast
  dsimp only at hTail
  rw [initTagQ_cast, unitQ_cast] at hTail
  have hGain : (0 : ℝ) ≤ (twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) : ℝ) := by
    exact_mod_cast twoNormGain_nonneg eps _ _ heps.le (matrixBound_nonneg W.W1)
      (matrixBound_nonneg W.W2)
  exact hTail.trans (add_le_add_right (mul_le_mul_of_nonneg_left hDist hGain) _)

/-- A rational, length-independent enlargement of the first-block factor,
with both local normalizations and the positional/head error included. -/
def outputErrorGain (W : LayerWeights (p+p)) (eps : ℚ) : ℚ :=
  1 + residualGain (matrixBound W.W1) (matrixBound W.W2) * max 1 (1/eps) +
    twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) * ((p+p : ℕ) : ℚ) * 13

theorem eosOnline_dyadic_error (hp : 5 ≤ p) (plan : Plan p L) (w : Fin n → Bool)
    (B Cpe : ℚ) (l : PECleanup.Layout p) (q0 init : Fin p) (eps K : ℚ)
    (W : LayerWeights (p+p)) (b : LayerBiases W)
    (hB : 1 < B) (hCpe : 1 ≤ Cpe) (hr : 0 < plan.r) (hpSq : p = plan.r^2) (hm : 2 ≤ plan.m)
    (heps : 0 < eps) (hmax : p+p ≤ plan.dmax) (hC : 1 ≤ plan.C (n+2))
    (hM : ∀ i : Fin L, 1 ≤ plan.M (n+2) i) (hR : 0 ≤ plan.radius (n+2))
    (hF : ∀ x : EuclideanSpace ℝ (Fin (p+p)),
      exactFfnResidual W b x = WithLp.toLp 2
        (PEEOSReferenceLoad.loadResidual hp (K : ℝ) (plan.m : ℝ)
          (PEEOSReferenceLoad.initTag l q0 init) (PECleanup.unit l.rightStack) (WithLp.ofLp x))) :
    let δ : ℝ := 1 / (2:ℝ)^(plan.a*(n+2)^2)
    let obs := PEGeometricReference.observations (plan.m : ℝ) (B : ℝ) w
    let shift := PEGeometricReference.offset (B : ℝ) (n+1)
    dist (realVector (eosOnline hp plan w B Cpe l q0 init eps K).2)
      (WithLp.toLp 2 (PEEOSReferenceLoad.readBlock hp l q0 init
        (eps : ℝ) (K : ℝ) (plan.m : ℝ) shift obs.1 obs.2)) ≤
      (outputErrorGain W eps : ℝ) * δ := by
  dsimp only
  let δ : ℝ := 1 / (2:ℝ)^(plan.a*(n+2)^2)
  let q := rowPrecision plan.a 2 n (n+2)
  let C := plan.C (n+2)
  let M := plan.M (n+2) plan.first
  let τ : ℝ := (peBudget q C M : ℝ)
  let G : ℝ := residualGain (matrixBound W.W1) (matrixBound W.W2)
  let T : ℝ := twoNormGain eps (matrixBound W.W1) (matrixBound W.W2)
  let d : ℝ := ((p+p : ℕ) : ℝ)
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hM1 : 1 ≤ M := hM plan.first
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hrow : 0 ≤ rowUnit q := by unfold rowUnit; positivity
  have hτ₀Q : 0 ≤ peBudget q C M := by unfold peBudget; positivity
  have hτ₀ : 0 ≤ τ := by dsimp only [τ]; exact_mod_cast hτ₀Q
  have hτQ : peBudget q C M ≤ rowUnit q := by
    unfold peBudget
    exact (div_le_self (by positivity : 0 ≤ rowUnit q / 2 / C) hM1).trans
      ((div_le_self (by positivity : 0 ≤ rowUnit q / 2) hC).trans
        (div_le_self hrow (by norm_num)))
  have hτ : τ ≤ δ :=
    (show τ ≤ (rowUnit q : ℝ) by dsimp only [τ]; exact_mod_cast hτQ).trans
      (PEPrefillBound.row_error_unit_le plan.a n (n+1))
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have he : 0 < (eps : ℝ) := by exact_mod_cast heps
  have hw₁ := matrixBound_nonneg W.W1
  have hw₂ := matrixBound_nonneg W.W2
  have hG : 0 ≤ G := by
    dsimp only [G]
    exact_mod_cast (show 0 ≤ residualGain (matrixBound W.W1) (matrixBound W.W2) by
      unfold residualGain
      positivity)
  have hT : 0 ≤ T := by
    dsimp only [T]
    exact_mod_cast twoNormGain_nonneg eps _ _ heps.le hw₁ hw₂
  have hd : 1 ≤ d := by dsimp only [d]; exact_mod_cast (show 1 ≤ p+p by omega)
  have hsd := Real.sqrt_le_self_iff.2 (Or.inr hd)
  have hi : δ + 2*(τ+5*δ) ≤ 13*δ := by linarith only [hτ]
  have hv : 0 ≤ δ + 2*(τ+5*δ) := by positivity
  have hNorm := mul_le_mul hsd hi hv (le_trans zero_le_one hd)
  have hLocal : G*τ/Real.sqrt eps ≤ G*max 1 (1/(eps:ℝ))*δ := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ hG)
        (by positivity : 0 ≤ 1 / Real.sqrt (eps:ℝ))).trans
      ((mul_le_mul_of_nonneg_left (invSqrt_le_rational eps he) (mul_nonneg hG hδ)).trans_eq
        (by ring))
  have hOut := eosOnline_output_error hp plan w B Cpe l q0 init eps K W b
    hB hCpe hr hpSq hm heps hmax hC0 (fun j => zero_lt_one.trans_le (hM j)) hR hF
  dsimp only at hOut
  refine hOut.trans ((add_le_add (add_le_add hτ hLocal)
    (mul_le_mul_of_nonneg_left hNorm hT)).trans_eq ?_)
  dsimp only [δ, G, T, d]
  unfold outputErrorGain
  push_cast
  ring

/-- The instantiated actual B.21 weights determine the uniform
first-block error factor. No separate adapter premise remains. -/
def concreteErrorGain (hp : 5 ≤ p) (r : ℕ) (eps K m : ℚ)
    (l : PECleanup.Layout p) (q0 init : Fin p) : ℚ :=
  outputErrorGain
    (PEFirstLayerWeights.weights hp r K m (initTagQ l q0 init) (unitQ l.rightStack)) eps

theorem eosOnline_firstBlock_dyadic_error (hp : 5 ≤ p) (plan : Plan p L) (w : Fin n → Bool)
    (B Cpe : ℚ) (l : PECleanup.Layout p) (q0 init : Fin p) (eps K : ℚ)
    (hB : 1 < B) (hCpe : 1 ≤ Cpe) (hr : 0 < plan.r) (hpSq : p = plan.r^2) (hm : 2 ≤ plan.m)
    (heps : 0 < eps) (hmax : p+p ≤ plan.dmax) (hC : 1 ≤ plan.C (n+2))
    (hM : ∀ i : Fin L, 1 ≤ plan.M (n+2) i) (hR : 0 ≤ plan.radius (n+2)) :
    let δ : ℝ := 1 / (2:ℝ)^(plan.a*(n+2)^2)
    let obs := PEGeometricReference.observations (plan.m : ℝ) (B : ℝ) w
    let shift := PEGeometricReference.offset (B : ℝ) (n+1)
    dist (realVector (eosOnline hp plan w B Cpe l q0 init eps K).2)
      (WithLp.toLp 2 (PEEOSReferenceLoad.readBlock hp l q0 init
        (eps : ℝ) (K : ℝ) (plan.m : ℝ) shift obs.1 obs.2)) ≤
      (concreteErrorGain hp plan.r eps K plan.m l q0 init : ℝ) * δ := by
  let W := PEFirstLayerWeights.weights hp plan.r K plan.m (initTagQ l q0 init) (unitQ l.rightStack)
  apply eosOnline_dyadic_error hp plan w B Cpe l q0 init eps K W (LayerBiases.zero W)
    hB hCpe hr hpSq hm heps hmax hC hM hR
  intro x
  have h := PEFirstLayerWeights.exactFfnResidual_eq hp plan.r K plan.m
    (initTagQ l q0 init) (unitQ l.rightStack) x
  rw [initTagQ_cast, unitQ_cast] at h
  exact h

/-- The actual rational first block approximates the paired INIT
state with the geometrically encoded stack and positive reference scale. -/
theorem eosOnline_loadedState_error (hp : 5 ≤ p) (plan : Plan p L) (w : Fin n → Bool)
    (B Cpe : ℚ) (l : PECleanup.Layout p) (q0 init : Fin p) (eps K : ℚ)
    (hB : 1 < B) (hCpe : 1 ≤ Cpe) (hr : 0 < plan.r) (hpSq : p = plan.r^2) (hm : 2 ≤ plan.m)
    (heps : 0 < eps) (hK : 0 < K) (hmax : p+p ≤ plan.dmax) (hC : 1 ≤ plan.C (n+2))
    (hM : ∀ i : Fin L, 1 ≤ plan.M (n+2) i) (hR : 0 ≤ plan.radius (n+2)) :
    let δ : ℝ := 1 / (2:ℝ)^(plan.a*(n+2)^2)
    let state := PEEOSReferenceLoad.initialState (PEEOSReferenceLoad.initTag l q0 init)
      (PECleanup.unit l.rightStack) (PEGeometricReference.stackEncoding (B : ℝ) w)
    ∃ κ : ℝ, 0 < κ ∧
      dist (realVector (eosOnline hp plan w B Cpe l q0 init eps K).2)
        (WithLp.toLp 2 (κ • pair state)) ≤
        (concreteErrorGain hp plan.r eps K plan.m l q0 init : ℝ) * δ := by
  have hRef := PEEOSReferenceLoad.prompt_reference_load hp l q0 init w
    (plan.m : ℝ) (B : ℝ) (eps : ℝ) (K : ℝ) (by exact_mod_cast hm) (by exact_mod_cast hB)
    (by exact_mod_cast heps) (by exact_mod_cast hK)
  have hOut := eosOnline_firstBlock_dyadic_error hp plan w B Cpe l q0 init eps K
    hB hCpe hr hpSq hm heps hmax hC hM hR
  dsimp only at hRef hOut
  rw [hRef.1] at hOut
  exact ⟨_, hRef.2, hOut⟩

#print axioms ffnResidual_eq_loadResidualQ
#print axioms numericTail_error
#print axioms euclidean_le_of_coordinate_le
#print axioms eosOnline_output_error
#print axioms eosOnline_dyadic_error
#print axioms eosOnline_firstBlock_dyadic_error
#print axioms eosOnline_loadedState_error

end CoconutDecember.PEFirstBlockError
