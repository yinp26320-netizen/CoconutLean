import PETargetEOS
import PERunHeadStability
import PERunRead

/-! The fixed B.21 and A.7 tails at a generated position. Their hidden
errors have coefficients determined by the matrices and epsilon. The
position affects the work-grid tolerance, while the previous hidden error
is measured at the residual entering the first LayerNorm. -/
namespace CoconutDecember.PERunTailStability

open I4 I10 J3 J5 PETargetGroup

variable {d p r₁ r₂ r₃ L : ℕ}

/-- B.21, detector, selector and commit, in execution order. Each of the
three target groups has zero attention output and all four FFN biases are
zero. The final cleanup's first LayerNorm is applied separately. -/
def targetLayers (hp : 5 ≤ p) (queryRadical : ℕ) (K m : ℚ)
    (t0 rs : Fin p → ℚ) (g₁ : Circuit p r₁) (g₂ : Circuit p r₂) (g₃ : Circuit p r₃) :
    List (LayerWeights (p+p)) :=
  [PEFirstLayerWeights.weights hp queryRadical K m t0 rs, g₁.layer K, g₂.layer K, g₃.layer K]

def targetStages (hp : 5 ≤ p) (queryRadical : ℕ) (K m : ℚ)
    (t0 rs : Fin p → ℚ) (g₁ : Circuit p r₁) (g₂ : Circuit p r₂) (g₃ : Circuit p r₃)
    (j₀ j₁ j₂ j₃ : Fin L) : List (LayerWeights (p+p) × Fin L) :=
  (targetLayers hp queryRadical K m t0 rs g₁ g₂ g₃).zip [j₀, j₁, j₂, j₃]

@[simp] theorem targetStages_weights (hp : 5 ≤ p) (queryRadical : ℕ) (K m : ℚ)
    (t0 rs : Fin p → ℚ) (g₁ : Circuit p r₁) (g₂ : Circuit p r₂) (g₃ : Circuit p r₃)
    (j₀ j₁ j₂ j₃ : Fin L) :
    (targetStages hp queryRadical K m t0 rs g₁ g₂ g₃ j₀ j₁ j₂ j₃).map Prod.fst =
      targetLayers hp queryRadical K m t0 rs g₁ g₂ g₃ := rfl

def tailGain (eps : ℚ) (W : LayerWeights d) : ℚ :=
  twoNormGain eps (matrixBound W.W1) (matrixBound W.W2)

def normGain (eps : ℚ) : ℚ := max 1 (1/eps)

def writeGain (eps : ℚ) (W : LayerWeights d) : ℚ :=
  1 + residualGain (matrixBound W.W1) (matrixBound W.W2) * normGain eps

def exactPrefixGain (eps : ℚ) : List (LayerWeights d) → ℚ
  | [] => 1
  | W :: ws => exactPrefixGain eps ws * tailGain eps W

def roundPrefixGain (eps : ℚ) : List (LayerWeights d) → ℚ
  | [] => 0
  | W :: ws => exactPrefixGain eps ws * writeGain eps W + roundPrefixGain eps ws

noncomputable def exactPrefix (eps : ℚ) :
    List (LayerWeights d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | [], x => x
  | W :: ws, x => exactPrefix eps ws (exactLayerTail W (LayerBiases.zero _) eps x)

noncomputable def exactCleanupInput (eps : ℚ) (ws : List (LayerWeights d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  exactNormalize eps (exactPrefix eps ws x)

def exactCleanupGain (eps : ℚ) (ws : List (LayerWeights d)) : ℚ :=
  normGain eps * exactPrefixGain eps ws

def roundCleanupGain (eps : ℚ) (ws : List (LayerWeights d)) : ℚ :=
  1 + normGain eps * roundPrefixGain eps ws

private theorem tailGain_nonneg (eps : ℚ) (heps : 0 < eps) (W : LayerWeights d) :
    0 ≤ tailGain eps W :=
  twoNormGain_nonneg eps _ _ heps.le (matrixBound_nonneg _) (matrixBound_nonneg _)

private theorem prefixGain_nonneg (eps : ℚ) (heps : 0 < eps) (ws : List (LayerWeights d)) :
    0 ≤ exactPrefixGain eps ws := by
  induction ws with
  | nil => exact zero_le_one
  | cons W ws ih => exact mul_nonneg ih (tailGain_nonneg eps heps W)

private theorem exactNormalize_uniform [NeZero d] (eps : ℚ) (heps : 0 < eps)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dist (exactNormalize eps x) (exactNormalize eps y) ≤ (normGain eps : ℝ) * dist x y := by
  have he : 0 < (eps : ℝ) := by exact_mod_cast heps
  refine (exactNormalize_dist_le _ he x y).trans ?_
  rw [div_eq_inv_mul]
  simpa only [normGain, Rat.cast_max, Rat.cast_one, Rat.cast_div, one_div, Rat.cast_inv] using
    mul_le_mul_of_nonneg_right (invSqrt_le_rational eps he) (dist_nonneg (x := x) (y := y))

theorem exactPrefix_dist_le [NeZero d] (eps : ℚ) (heps : 0 < eps) (ws : List (LayerWeights d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    dist (exactPrefix eps ws x) (exactPrefix eps ws y) ≤
      (exactPrefixGain eps ws : ℝ) * dist x y := by
  induction ws generalizing x y with
  | nil => simp [exactPrefix, exactPrefixGain]
  | cons W ws ih =>
    have htail : dist (exactLayerTail W (LayerBiases.zero _) eps x)
        (exactLayerTail W (LayerBiases.zero _) eps y) ≤ (tailGain eps W : ℝ) * dist x y :=
      exactLayerTail_dist_le W (LayerBiases.zero _) eps heps x y
    have hnonneg : (0 : ℝ) ≤ (exactPrefixGain eps ws : ℝ) := by
      exact_mod_cast prefixGain_nonneg eps heps ws
    refine (ih _ _).trans ((mul_le_mul_of_nonneg_left htail hnonneg).trans_eq ?_)
    simp only [exactPrefixGain, Rat.cast_mul, mul_assoc]

/-- A row-independent gain through the B.21 FFN, three A.7 blocks and
the next LayerNorm, starting at the B.7 attention residual. -/
theorem exactCleanupInput_dist_le [NeZero d] (eps : ℚ) (heps : 0 < eps)
    (ws : List (LayerWeights d)) (x y : EuclideanSpace ℝ (Fin d)) :
    dist (exactCleanupInput eps ws x) (exactCleanupInput eps ws y) ≤
      (exactCleanupGain eps ws : ℝ) * dist x y := by
  have hnonneg : (0 : ℝ) ≤ (normGain eps : ℝ) := by
    exact_mod_cast (show 0 ≤ normGain eps from zero_le_one.trans (le_max_left _ _))
  refine (exactNormalize_uniform eps heps _ _).trans
    ((mul_le_mul_of_nonneg_left (exactPrefix_dist_le eps heps ws x y) hnonneg).trans_eq ?_)
  simp only [exactCleanupGain, Rat.cast_mul, mul_assoc]

/-- Any supplied bound on the variation of the B.7 residual, for example
with the same frozen history and fixed query, composes with this tail. -/
theorem exactCleanupInput_afterResidual [NeZero d] (eps : ℚ) (heps : 0 < eps)
    (ws : List (LayerWeights d)) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (headGain : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (hhead : dist (A x) (A y) ≤ headGain * dist x y) :
    dist (exactCleanupInput eps ws (A x)) (exactCleanupInput eps ws (A y)) ≤
      (exactCleanupGain eps ws : ℝ) * headGain * dist x y := by
  have hnonneg : (0 : ℝ) ≤ (exactCleanupGain eps ws : ℝ) := by
    exact_mod_cast (show 0 ≤ exactCleanupGain eps ws from
      mul_nonneg (zero_le_one.trans (le_max_left _ _)) (prefixGain_nonneg eps heps ws))
  exact (exactCleanupInput_dist_le eps heps ws (A x) (A y)).trans
    ((mul_le_mul_of_nonneg_left hhead hnonneg).trans_eq (mul_assoc _ _ _).symm)

def planAtRow (a n i dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (j : Fin L) : ℕ × ℚ :=
  headWritePlan true (rowPrecision a 2 n i) dmax C M j

/-- Execute the exact rational FFNs between the actual J.5
work-grid normalizations. Layer indices choose the row's plans. -/
def rationalPrefix (eps : ℚ) (a n i dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) :
    List (LayerWeights d × Fin L) → (Fin d → ℚ) → (Fin d → ℚ)
  | [], x => x
  | (W,j) :: ws, x =>
    rationalPrefix eps a n i dmax C M ws
      (rationalLayerTail W (LayerBiases.zero _) eps (planAtRow a n i dmax C M j) false x)

def rationalCleanupInput (eps : ℚ) (a n i dmax : ℕ) (C : ℚ) (M : Fin L → ℚ)
    (ws : List (LayerWeights d × Fin L)) (last : Fin L) (x : Fin d → ℚ) : Fin d → ℚ :=
  normalizeWithPlan (planAtRow a n i dmax C M last) false eps
    (rationalPrefix eps a n i dmax C M ws x)

private theorem budget_le_rowUnit (a n i dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (j : Fin L)
    (hC : 1 ≤ C) (hM : ∀ j, 1 ≤ M j) :
    ((planAtRow a n i dmax C M j).2 : ℝ) ≤ (rowUnit (rowPrecision a 2 n i) : ℝ) := by
  let q := rowPrecision a 2 n i
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hrow : 0 ≤ rowUnit q := by unfold rowUnit; positivity
  have hτ : peBudget q C (M j) ≤ rowUnit q := by
    unfold peBudget
    exact (div_le_self (by positivity : 0 ≤ rowUnit q / 2 / C) (hM j)).trans
      ((div_le_self (by positivity : 0 ≤ rowUnit q / 2) hC).trans
        (div_le_self hrow (by norm_num)))
  exact_mod_cast hτ

private theorem rationalTail_local [NeZero d] (W : LayerWeights d) (eps : ℚ)
    (a n i dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (j : Fin L) (x : Fin d → ℚ)
    (hdmax : d ≤ dmax) (heps : 0 < eps) (hC : 1 ≤ C) (hM : ∀ j, 1 ≤ M j) :
    dist (realVector (rationalLayerTail W (LayerBiases.zero _) eps
      (planAtRow a n i dmax C M j) false x))
      (exactLayerTail W (LayerBiases.zero _) eps (realVector x)) ≤
      (writeGain eps W : ℝ) * (rowUnit (rowPrecision a 2 n i) : ℝ) := by
  let τ : ℝ := (planAtRow a n i dmax C M j).2
  let δ : ℝ := rowUnit (rowPrecision a 2 n i)
  let G : ℝ := residualGain (matrixBound W.W1) (matrixBound W.W2)
  have he : 0 < (eps : ℝ) := by exact_mod_cast heps
  have hδ : 0 ≤ δ := by dsimp [δ, rowUnit]; positivity
  have hG : 0 ≤ G := by
    have hW1 := matrixBound_nonneg W.W1
    have hW2 := matrixBound_nonneg W.W2
    dsimp only [G]
    exact_mod_cast (show 0 ≤ residualGain (matrixBound W.W1) (matrixBound W.W2) from
      by unfold residualGain; positivity)
  have hτ : τ ≤ δ := budget_le_rowUnit a n i dmax C M j hC hM
  have hlocal := rationalLayerTail_error W (LayerBiases.zero _) true a 2 n i dmax C M j
    false eps x hdmax heps (zero_lt_one.trans_le hC) (fun k => zero_lt_one.trans_le (hM k))
  change _ ≤ τ + G * τ / Real.sqrt eps at hlocal
  have hExtra : G * τ / Real.sqrt eps ≤ G * δ * (normGain eps : ℝ) := by
    rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ hG)
      (by positivity : 0 ≤ (1:ℝ) / Real.sqrt eps)).trans ?_
    have hg : (1:ℝ) / Real.sqrt eps ≤ (normGain eps : ℝ) := by
      simpa only [normGain, Rat.cast_max, Rat.cast_one, Rat.cast_div] using
        invSqrt_le_rational eps he
    exact mul_le_mul_of_nonneg_left hg (mul_nonneg hG hδ)
  refine hlocal.trans ((add_le_add hτ hExtra).trans_eq ?_)
  dsimp only [G, δ, writeGain]
  push_cast
  ring

/-- Mixed comparison at an arbitrary row. The first summand propagates the
incoming error and the second collects the new work-grid errors. -/
theorem rationalPrefix_dist_le [NeZero d] (eps : ℚ) (a n i dmax : ℕ)
    (C : ℚ) (M : Fin L → ℚ) (ws : List (LayerWeights d × Fin L))
    (x : Fin d → ℚ) (y : EuclideanSpace ℝ (Fin d))
    (hdmax : d ≤ dmax) (heps : 0 < eps) (hC : 1 ≤ C) (hM : ∀ j, 1 ≤ M j) :
    dist (realVector (rationalPrefix eps a n i dmax C M ws x))
      (exactPrefix eps (ws.map Prod.fst) y) ≤
      (exactPrefixGain eps (ws.map Prod.fst) : ℝ) * dist (realVector x) y +
        (roundPrefixGain eps (ws.map Prod.fst) : ℝ) * (rowUnit (rowPrecision a 2 n i) : ℝ) := by
  induction ws generalizing x y with
  | nil => simp [rationalPrefix, exactPrefix, exactPrefixGain, roundPrefixGain]
  | cons stage ws ih =>
    obtain ⟨W,j⟩ := stage
    let x' := rationalLayerTail W (LayerBiases.zero _) eps (planAtRow a n i dmax C M j) false x
    let y' := exactLayerTail W (LayerBiases.zero _) eps y
    let δ : ℝ := rowUnit (rowPrecision a 2 n i)
    let a' : ℝ := exactPrefixGain eps (ws.map Prod.fst)
    let b' : ℝ := roundPrefixGain eps (ws.map Prod.fst)
    have ha' : 0 ≤ a' := by dsimp only [a']; exact_mod_cast prefixGain_nonneg eps heps _
    have hstep : dist (realVector x') y' ≤
        (writeGain eps W : ℝ) * δ + (tailGain eps W : ℝ) * dist (realVector x) y :=
      (dist_triangle _ (exactLayerTail W (LayerBiases.zero _) eps (realVector x)) _).trans
        (add_le_add (rationalTail_local W eps a n i dmax C M j x hdmax heps hC hM)
          (exactLayerTail_dist_le W (LayerBiases.zero _) eps heps (realVector x) y))
    refine (ih x' y').trans ((add_le_add (mul_le_mul_of_nonneg_left hstep ha') (le_refl (b' * δ))).trans_eq ?_)
    simp only [List.map_cons, exactPrefixGain, roundPrefixGain, Rat.cast_mul, Rat.cast_add]
    dsimp only [δ, a', b']
    ring

/-- Mixed error at the last FFN entrance, including its actual J.5
first normalization at arbitrary generated position i. -/
theorem rationalCleanupInput_dist_le [NeZero d] (eps : ℚ) (a n i dmax : ℕ)
    (C : ℚ) (M : Fin L → ℚ) (ws : List (LayerWeights d × Fin L)) (last : Fin L)
    (x : Fin d → ℚ) (y : EuclideanSpace ℝ (Fin d))
    (hdmax : d ≤ dmax) (heps : 0 < eps) (hC : 1 ≤ C) (hM : ∀ j, 1 ≤ M j) :
    dist (realVector (rationalCleanupInput eps a n i dmax C M ws last x))
      (exactCleanupInput eps (ws.map Prod.fst) y) ≤
      (exactCleanupGain eps (ws.map Prod.fst) : ℝ) * dist (realVector x) y +
        (roundCleanupGain eps (ws.map Prod.fst) : ℝ) * (rowUnit (rowPrecision a 2 n i) : ℝ) := by
  let x' := rationalPrefix eps a n i dmax C M ws x
  let y' := exactPrefix eps (ws.map Prod.fst) y
  let δ : ℝ := rowUnit (rowPrecision a 2 n i)
  have hnorm : (0 : ℝ) ≤ (normGain eps : ℝ) := by
    exact_mod_cast (show 0 ≤ normGain eps from zero_le_one.trans (le_max_left _ _))
  have hLoc := normalizeWithPlan_error true a 2 n i dmax C M last false eps x'
    hdmax heps (zero_lt_one.trans_le hC) (fun k => zero_lt_one.trans_le (hM k))
  have hδ := budget_le_rowUnit a n i dmax C M last hC hM
  have hmix := (exactNormalize_uniform eps heps (realVector x') y').trans
    (mul_le_mul_of_nonneg_left (rationalPrefix_dist_le eps a n i dmax C M ws x y hdmax heps hC hM) hnorm)
  refine (dist_triangle _ (exactNormalize eps (realVector x')) _).trans
    ((add_le_add (hLoc.trans hδ) hmix).trans_eq ?_)
  dsimp only [exactCleanupGain, roundCleanupGain, δ]
  push_cast
  ring

private theorem realVector_shifted (x : Fin (p+p) → ℚ) (c : ℚ) :
    realVector (PEGeometricNumeric.shifted x c) =
      PERunHeadStability.shifted (realVector x) (c : ℝ) := by
  ext i
  exact Rat.cast_add _ _

/-- The actual J.5 head can allocate using the model value radius at
this row. Its fresh write error uses radius one instead, since the
actual raw input lanes are zero and all old values have norm at most one. -/
theorem generatedHead_error {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ)
    (x : Fin (p+p) → ℚ) (c : ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p)
    (hmax : p ≤ dmax) (hC : 1 ≤ C (N+1)) (hM : ∀ j, 1 ≤ M (N+1) j)
    (hR : 0 ≤ R) (hOld : ∀ t, ‖realVector (past t).value‖ ≤ 1)
    (hd : x (Fin.castAdd p (PEGeometricNumeric.digitSlot hp)) =
      x (Fin.natAdd p (PEGeometricNumeric.digitSlot hp)))
    (hb : x (Fin.castAdd p (PEGeometricNumeric.bosSlot hp)) =
      x (Fin.natAdd p (PEGeometricNumeric.bosSlot hp))) :
    dist (realVector (PEGeometricNumeric.firstHead hp r R x c a n dmax C M j past).2)
      (PERunHeadStability.activeHead hp r past (realVector x) (c : ℝ)) ≤
      (2 + 2 * (r : ℝ)) * (rowUnit (rowPrecision a 2 n (N+1)) : ℝ) := by
  let W := PEGeometricNumeric.weights hp r
  let z := PEGeometricNumeric.shifted x c
  let qry : Fin p → ℚ := projectQuery W z
  let fresh : KV p p := projectKV W z
  let plan := planAtRow a n (N+1) dmax (C (N+1)) (M (N+1)) j
  let stored := writeCache plan.1 past fresh
  let τ := plan.2
  let σ := 1 / Real.sqrt (p : ℝ)
  let V := (W.bounds R).V
  have hp0 : 0 < p := by omega
  have hτ : 0 < τ := by
    change 0 < peBudget _ _ _
    have hC0 := zero_lt_one.trans_le hC
    have hM0 := zero_lt_one.trans_le (hM j)
    unfold peBudget rowUnit
    positivity
  have hV : (1 : ℝ) ≤ (V : ℝ) := by
    have hprod := mul_nonneg (matrixBound_nonneg W.WV) hR
    have hbias := biasBound_nonneg W.bV
    exact_mod_cast (show (1 : ℚ) ≤ V by
      change 1 ≤ affineRadius W.WV W.bV R 1
      unfold affineRadius
      linarith)
  have hzero : fresh.value = 0 := by
    funext i
    change (projectKV (PEGeometricNumeric.weights hp r) (PEGeometricNumeric.shifted x c)).value i = 0
    rw [PEGeometricNumeric.projectValue_halfDiff]
    simp [PECleanupQ.halfDiffQ, hd, hb]
  have hzero' : (roundKV plan.1 fresh).value = 0 := by
    ext i
    simp [roundKV, hzero]
  have hrealzero : realVector (0 : Fin p → ℚ) = 0 := by
    ext i
    exact Rat.cast_zero
  have hOldExact (t : Fin (N+1)) : ‖realVector (idealCache past fresh t).value‖ ≤ 1 := by
    refine Fin.lastCases ?_ (fun k => ?_) t
    · rw [idealCache_current, hzero, hrealzero, norm_zero]
      exact zero_le_one
    · simpa only [idealCache_old] using hOld k
  have hStored (t : Fin (N+1)) : ‖realVector (stored t).value‖ ≤ (V : ℝ) := by
    refine Fin.lastCases ?_ (fun k => ?_) t
    · rw [show stored = writeCache plan.1 past fresh from rfl, writeCache_current, hzero',
        hrealzero, norm_zero]
      exact zero_le_one.trans hV
    · simpa only [stored, writeCache_old] using (hOld k).trans hV
  have hqry : ‖realVector qry‖ ≤ (r : ℝ) := by
    refine (norm_le_sum_abs (fun k : Fin p => (qry k : ℝ))).trans (le_of_eq ?_)
    have hq (t : Fin p) : qry t = if t = PEGeometricNumeric.digitLane hp then (r : ℚ) else 0 :=
      PEGeometricNumeric.projectQuery_const hp r x c t
    calc
      _ = ∑ t : Fin p, if t = PEGeometricNumeric.digitLane hp then (r : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases h : t = PEGeometricNumeric.digitLane hp <;> simp [hq, h]
      _ = _ := by simp
  have hσ1 : σ ≤ 1 := (W.scale_bounds hp0).2
  have hGrid : Real.sqrt (p : ℝ) / (2 : ℝ)^plan.1 ≤ (τ : ℝ)/2 :=
    peStorageBits_halfBudget _ _ _ _ _ j hmax (zero_lt_one.trans_le hC)
      (fun t => zero_lt_one.trans_le (hM t))
  have hτ0 : (0 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ.le
  have hRound (u : Fin p → ℚ) :
      dist (realVector (fun t => J1.roundDown plan.1 (u t))) (realVector u) ≤ (τ : ℝ) := by
    change dist (roundedVector plan.1 u) (realVector u) ≤ _
    exact (roundedVector_dist_le _ _).trans (hGrid.trans (by linarith))
  have hWrite := head_error_after_write plan.1 σ r 1 (τ : ℝ) (realVector qry) past fresh
    (by dsimp [σ]; positivity) hqry hOldExact (hRound fresh.key) (hRound fresh.value)
  have hEval := certifiedHead_error τ V qry stored hp0 hτ hStored
  rw [show PERunHeadStability.activeHead hp r past (realVector x) (c : ℝ) =
      readHead σ (realVector qry) (idealCache past fresh) from by
    unfold PERunHeadStability.activeHead
    rw [← realVector_shifted]
    exact exactProjectedHead_realVector W past z]
  have hTotal := (dist_triangle (realVector (certifiedHead τ V qry stored))
    (readHead σ (realVector qry) stored) _).trans (add_le_add hEval hWrite)
  have hg : 1 + 2 * (1 : ℝ) * σ * r ≤ 1 + 2 * (r : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hσ1 (Nat.cast_nonneg r : (0:ℝ) ≤ r)
    linarith only [h]
  have hτδ := budget_le_rowUnit a n (N+1) dmax (C (N+1)) (M (N+1)) j hC hM
  refine hTotal.trans ?_
  calc
    _ ≤ (τ : ℝ) + (1 + 2 * (r : ℝ)) * (τ : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hg hτ0)
    _ = (2 + 2 * (r : ℝ)) * (τ : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hτδ (by positivity)

def rationalFirstResidual {N : ℕ} (hp : 5 ≤ p) (r : ℕ) (R : ℚ)
    (x : Fin (p+p) → ℚ) (c : ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p) : Fin (p+p) → ℚ :=
  let head := (PEGeometricNumeric.firstHead (by omega) r R x c a n dmax C M j past).2
  PEGeometricLoadQ.attentionResidualQ hp (PEGeometricNumeric.shifted x c)
    (head (PEGeometricNumeric.digitLane (by omega)))
    (head (PEGeometricNumeric.bosLane (by omega)))

/-- B.7 now includes both the actual rational read and the untouched
residual vector. Its numeric gain is independent of the budget radius. -/
theorem rationalFirstResidual_error {N : ℕ} (hp : 5 ≤ p) (r : ℕ) (R : ℚ)
    (x : Fin (p+p) → ℚ) (c : ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p)
    (hmax : p ≤ dmax) (hC : 1 ≤ C (N+1)) (hM : ∀ j, 1 ≤ M (N+1) j)
    (hR : 0 ≤ R) (hOld : ∀ t, ‖realVector (past t).value‖ ≤ 1)
    (hd : x (Fin.castAdd p (PEGeometricNumeric.digitSlot (by omega))) =
      x (Fin.natAdd p (PEGeometricNumeric.digitSlot (by omega))))
    (hb : x (Fin.castAdd p (PEGeometricNumeric.bosSlot (by omega))) =
      x (Fin.natAdd p (PEGeometricNumeric.bosSlot (by omega)))) :
    dist (realVector (rationalFirstResidual hp r R x c a n dmax C M j past))
      (PERunHeadStability.firstResidual hp r past (realVector x) (c : ℝ)) ≤
      (Real.sqrt ((p+p : ℕ) : ℝ) * 2 * (2 + 2 * (r : ℝ))) *
        (rowUnit (rowPrecision a 2 n (N+1)) : ℝ) := by
  let head := (PEGeometricNumeric.firstHead (by omega : 3 ≤ p) r R x c a n dmax C M j past).2
  have hcast : realVector (rationalFirstResidual hp r R x c a n dmax C M j past) =
      PERunHeadStability.shifted (realVector x) (c : ℝ) +
        PERunHeadStability.projectObservations hp (realVector head) := by
    unfold rationalFirstResidual realVector
    rw [PEGeometricLoadQ.attentionResidualQ_cast]
    ext i
    exact congrArg (fun z : ℝ => z + _) (Rat.cast_add (x i) c)
  rw [hcast]
  unfold PERunHeadStability.firstResidual
  rw [dist_add_left]
  refine (PERunHeadStability.projectObservations_dist_le hp _ _).trans ?_
  have h := generatedHead_error (by omega : 3 ≤ p) r R x c a n dmax C M j past
    hmax hC hM hR hOld hd hb
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
    (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Compose the actual numeric head and B.7, four fixed tails and the
cleanup's first J.5 normalization on one generated row. -/
def generatedCleanupInput {N : ℕ} (hp : 5 ≤ p) (r : ℕ) (R eps : ℚ)
    (x : Fin (p+p) → ℚ) (c : ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p)
    (ws : List (LayerWeights (p+p) × Fin L)) (last : Fin L) : Fin (p+p) → ℚ :=
  rationalCleanupInput eps a n (N+1) dmax (C (N+1)) (M (N+1)) ws last
    (rationalFirstResidual hp r R x c a n dmax C M j past)

/-- A mixed comparison with a clean exact input while retaining the
actual old cache. Both coefficients depend only on fixed matrices and
parameters, with no dependence on position or the key radius. -/
theorem generatedCleanupInput_error {N : ℕ} (hp : 5 ≤ p) (r : ℕ) (R eps : ℚ)
    (x : Fin (p+p) → ℚ) (y : EuclideanSpace ℝ (Fin (p+p))) (c : ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p)
    (ws : List (LayerWeights (p+p) × Fin L)) (last : Fin L)
    (hr : 0 < r) (hsq : p = r^2) (heps : 0 < eps) (hmax : p+p ≤ dmax)
    (hC : 1 ≤ C (N+1)) (hM : ∀ j, 1 ≤ M (N+1) j)
    (hR : 0 ≤ R) (hOld : ∀ t, ‖realVector (past t).value‖ ≤ 1)
    (hd : x (Fin.castAdd p (PEGeometricNumeric.digitSlot (by omega))) =
      x (Fin.natAdd p (PEGeometricNumeric.digitSlot (by omega))))
    (hb : x (Fin.castAdd p (PEGeometricNumeric.bosSlot (by omega))) =
      x (Fin.natAdd p (PEGeometricNumeric.bosSlot (by omega))))
    (hDigit : A7.halfDiff (WithLp.ofLp y) (PEGeometricNumeric.digitSlot (by omega)) = 0)
    (hBOS : A7.halfDiff (WithLp.ofLp y) (PEGeometricNumeric.bosSlot (by omega)) = 0) :
    let w := ws.map Prod.fst
    let headGain := 1 + 2 * Real.sqrt ((p+p : ℕ) : ℝ) *
      PERunHeadStability.headGain (by omega : 3 ≤ p) r 1
    let headRound := Real.sqrt ((p+p : ℕ) : ℝ) * 2 * (2 + 2 * (r : ℝ))
    dist (realVector (generatedCleanupInput hp r R eps x c a n dmax C M j past ws last))
      (exactCleanupInput eps w (PERunHeadStability.firstResidual hp r past y (c : ℝ))) ≤
      ((exactCleanupGain eps w : ℝ) * headGain) * dist (realVector x) y +
        ((exactCleanupGain eps w : ℝ) * headRound + (roundCleanupGain eps w : ℝ)) *
          (rowUnit (rowPrecision a 2 n (N+1)) : ℝ) := by
  have : NeZero (p+p) := ⟨by omega⟩
  let vQ := rationalFirstResidual hp r R x c a n dmax C M j past
  let vx := PERunHeadStability.firstResidual hp r past (realVector x) (c : ℝ)
  let vy := PERunHeadStability.firstResidual hp r past y (c : ℝ)
  let w := ws.map Prod.fst
  let G : ℝ := exactCleanupGain eps w
  have hG : 0 ≤ G := by
    dsimp only [G]
    exact_mod_cast (show 0 ≤ exactCleanupGain eps w from
      mul_nonneg (zero_le_one.trans (le_max_left _ _)) (prefixGain_nonneg eps heps w))
  have hh := rationalFirstResidual_error hp r R x c a n dmax C M j past
    (show p ≤ dmax by omega) hC hM hR hOld hd hb
  have hi := PERunHeadStability.firstResidual_dist_le hp r hr hsq past
    (realVector x) y (c : ℝ) 1 zero_le_one hOld hDigit hBOS
  have hres := (dist_triangle (realVector vQ) vx vy).trans (add_le_add hh hi)
  dsimp only
  refine (rationalCleanupInput_dist_le eps a n (N+1) dmax (C (N+1)) (M (N+1)) ws last
    vQ vy hmax heps hC hM).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hres hG) le_rfl).trans_eq ?_
  dsimp only [G, w]
  ring

/-- The exact comparison endpoint of `generatedCleanupInput_error`
on a paired target row is the chosen successor at a positive scale. -/
theorem exact_transition_cleanup_input {N m s : ℕ} [NeZero p]
    (hp : 5 ≤ p) (r : ℕ) (hr : 0 < r) (hsq : p = r^2) (past : Fin N → KV p p)
    {l : PECleanup.Layout p} (w : PETargetEOS.Wiring l m s) (tbl : PERunStep.TransitionTable w)
    {init q : Fin p} (ok : PEEOSPhase.PhaseLayout l init) (hq : q ∈ l.controls)
    (left right : PERunStack.Stack m) (x y κ : ℝ) (c eps K : ℚ) (t0 rs : Fin p → ℚ)
    (hLayout : ∀ j, PECleanup.kept l j ∨ j = l.accept ∨ j ∈ l.controls ∨ j = l.run → 5 ≤ j.val)
    (hOld : ∀ j, PEGeometricNumeric.Good (by omega : 3 ≤ p) (past j).value)
    (hL : |x-PERunStack.encode left| ≤ PERunStep.stackRadius m)
    (hR : |y-PERunStack.encode right| ≤ PERunStep.stackRadius m)
    (he : 0 < eps) (hK : 0 < K) (hκ : 0 < κ) (hκ16 : κ⁻¹^2 ≤ 16)
    (hg : (eps:ℝ)*(2+16*(1+(eps:ℝ))) ≤ (K:ℝ)^2) :
    let v := PERunCommit.runState l q x y
    let next := PERunStep.targetLogical w init v
    let ws := targetLayers hp r K (PETargetDetect.stackBase m) t0 rs w.detect w.select (w.commit init)
    let z := PERunHeadStability.firstResidual hp r past (WithLp.toLp 2 (κ • pair v)) (c : ℝ)
    ∃ γ : ℝ, 0 < γ ∧ γ⁻¹^2 ≤ halfMoment next + 3*(eps:ℝ) ∧
      exactCleanupInput eps ws z = WithLp.toLp 2 (γ • pair next) := by
  dsimp only
  let v := PERunCommit.runState l q x y
  let next := PERunStep.targetLogical w init v
  let mQ : ℚ := PETargetDetect.stackBase m
  let ws := targetLayers hp r K mQ t0 rs w.detect w.select (w.commit init)
  let z : EuclideanSpace ℝ (Fin (p+p)) :=
    PERunHeadStability.firstResidual hp r past (WithLp.toLp 2 (κ • pair v)) (c : ℝ)
  obtain ⟨κ', hpos, hscale, htrace⟩ := PERunRead.generated_target_near hp r hr hsq past
    w tbl ok hq left right x y κ c eps K t0 rs hLayout hOld hL hR he hK hκ hκ16 hg
  have hbranch := (PERunStep.logical_run_near w tbl ok hq
    (PERunStack.encode left) (PERunStack.encode right) x y
    (PERunStack.top left) (PERunStack.top right) (PERunStack.encode_legal left) (PERunStack.encode_legal right)
    (PERunStack.encode_bounds left) (PERunStack.encode_bounds right) hL hR).1
  rw [← hbranch] at htrace
  have hprefix : exactPrefix eps ws z = WithLp.toLp 2 (κ' • pair next) := htrace
  let γ := scale eps 1 κ' (halfMoment next)
  have he' : 0 < (eps:ℝ) := by exact_mod_cast he
  have hm : 0 ≤ halfMoment next := by unfold halfMoment; positivity
  have ho : 0 < γ := by unfold γ scale; positivity
  have hinv := invSq_scale eps 1 κ' (halfMoment next) he' zero_lt_one hpos hm
  have hg3 : γ⁻¹^2 ≤ halfMoment next + 3*(eps:ℝ) := by
    change γ⁻¹^2 = _ at hinv
    rw [hinv]
    simp only [one_pow, div_one]
    nlinarith only [mul_le_mul_of_nonneg_left hscale he'.le]
  refine ⟨γ, ho, hg3, ?_⟩
  change exactCleanupInput eps ws z = _
  rw [exactCleanupInput, hprefix]
  exact congrArg (WithLp.toLp 2) (paired_layerNorm next eps 1 κ')

#print axioms exactPrefix_dist_le
#print axioms exactCleanupInput_dist_le
#print axioms exactCleanupInput_afterResidual
#print axioms rationalPrefix_dist_le
#print axioms rationalCleanupInput_dist_le
#print axioms generatedHead_error
#print axioms rationalFirstResidual_error
#print axioms generatedCleanupInput_error
#print axioms exact_transition_cleanup_input

end CoconutDecember.PERunTailStability
