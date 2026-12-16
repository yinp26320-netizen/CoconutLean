import PERunFromEOS

/-! The actual fixed five geometric PE layers, with matrix-derived I.5
coefficients and a J.6 radius schedule determined from the row index. -/
namespace CoconutDecember.PEFixedBudgets

open A7 I4 I10 PECleanup PEEOSPhase PERunInductionStep PERunEOSBase
open scoped BigOperators

variable {p m s : ℕ} {l : Layout p}

private def cleanupLower (l : Layout p) (j k : Fin p) : ℚ :=
  if j ∈ l.controls then 2 * PEGeometricLoadQ.unitQ j k - 1/2 * PEGeometricLoadQ.unitQ l.carrier k
  else PEGeometricLoadQ.unitQ j k - PECleanupQ.baseQ l j * PEGeometricLoadQ.unitQ l.carrier k -
    8 * (if k ∈ l.controls then 1 else 0)

private def cleanupUpper (l : Layout p) (j k : Fin p) : ℚ :=
  if j ∈ l.controls then 2 * PEGeometricLoadQ.unitQ j k - 3/2 * PEGeometricLoadQ.unitQ l.carrier k
  else -PEGeometricLoadQ.unitQ j k + PECleanupQ.baseQ l j * PEGeometricLoadQ.unitQ l.carrier k -
    8 * (if k ∈ l.controls then 1 else 0)

private def cleanupCoefficient (l : Layout p) (j k : Fin p) : ℚ :=
  if kept l j then 0
  else if j = l.accept then (if k ∈ l.accepting then 1 else 0)
  else PEGeometricLoadQ.unitQ j k

def cleanupCircuit (l : Layout p) : PETargetGroup.Circuit p (p+p) where
  A := fun j k =>
    if kept l j then PEGeometricLoadQ.unitQ j k
    else if j = l.accept ∨ j ∈ l.controls then 0
    else PECleanupQ.baseQ l j * PEGeometricLoadQ.unitQ l.carrier k
  C := Fin.append (cleanupLower l) (cleanupUpper l)
  D := fun j => Fin.append (cleanupCoefficient l j) (fun k => -cleanupCoefficient l j k)

theorem cleanupCircuit_logical (l : Layout p) (v : V p) :
    (cleanupCircuit l).logical v = PECleanup.clean l v := by
  have hu (j k : Fin p) :
      (PEGeometricLoadQ.unitQ j k : ℝ) = PECleanup.unit j k := by
    by_cases h : k = j <;> simp [PEGeometricLoadQ.unitQ, PECleanup.unit, h]
  have hb (j : Fin p) : (PECleanupQ.baseQ l j : ℝ) = PECleanup.base l j := by
    by_cases h : j = l.run <;> simp [PECleanupQ.baseQ, PECleanup.base, h]
  have hA : PETargetGroup.castMatrix (cleanupCircuit l).A = PECleanup.cleanA l := by
    ext j k
    change ((cleanupCircuit l).A j k : ℝ) = PECleanup.cleanA l j k
    simp only [cleanupCircuit, PECleanup.cleanA]
    split_ifs <;> simp [hu, hb]
  have hC : PETargetGroup.castMatrix (cleanupCircuit l).C = PECleanup.cleanC l := by
    ext i j
    change ((Fin.append (cleanupLower l) (cleanupUpper l) i j : ℚ) : ℝ) = cleanC l i j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [PECleanup.cleanC, Fin.append_left, cleanupLower, PECleanup.lower]
      split_ifs <;> norm_num [hu, hb]
    · simp only [PECleanup.cleanC, Fin.append_right, cleanupUpper, PECleanup.upper]
      split_ifs <;> norm_num [hu, hb]
  have hD : PETargetGroup.castMatrix (cleanupCircuit l).D = PECleanup.cleanD l := by
    ext i j
    change ((Fin.append (cleanupCoefficient l i) (fun k => -cleanupCoefficient l i k) j : ℚ) : ℝ)
      = cleanD l i j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [PECleanup.cleanD, Fin.append_left, cleanupCoefficient, PECleanup.coefficient]
      split_ifs <;> simp [hu]
    · simp only [PECleanup.cleanD, Fin.append_right, Rat.cast_neg, cleanupCoefficient, PECleanup.coefficient]
      split_ifs <;> simp [hu]
  rw [PETargetGroup.Circuit.logical, hA, hC, hD, PECleanup.clean_realized]

/-- The fifth layer used in the budget has the same residual as the actual
rational cleanup evaluator, by the shared A.7 identity. -/
theorem cleanupLayer_residual (l : Layout p) (K : ℚ) (x : EuclideanSpace ℝ (Fin (p+p))) :
    exactFfnResidual ((cleanupCircuit l).layer K) (LayerBiases.zero _) x =
      WithLp.toLp 2 (PECleanup.residual l K (WithLp.ofLp x)) := by
  rw [PETargetGroup.exactFfnResidual_paired, cleanupCircuit_logical, PECleanup.residual_clean]

def base (m : ℕ) : ℚ := PETargetDetect.stackBase m

def modelGain (p m : ℕ) : ℚ := PEEOSScaleBudget.fixedGain p 1 (base m)

theorem base_gt_one (m : ℕ) : 1 < base m := by
  unfold base PETargetDetect.stackBase
  have h : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg _
  linarith only [h]

def weights (hp : 5 ≤ p) (r : ℕ) (w : PETargetEOS.Wiring l m s)
    (init q₀ : Fin p) : Fin 5 → LayerWeights (p+p) :=
  ![PEFirstLayerWeights.weights hp r (modelGain p m) (base m)
      (PEGeometricLoadQ.initTagQ l q₀ init) (PEGeometricLoadQ.unitQ l.rightStack),
    w.detect.layer (modelGain p m), w.select.layer (modelGain p m),
    (w.commit init).layer (modelGain p m), (cleanupCircuit l).layer (modelGain p m)]

/-- J.6: a linear first-layer radius leaves one unit for the rational
position approximation. Every later layer uses a normalization radius. -/
def firstRadius (p m i : ℕ) : ℚ :=
  normalizedRadius (p+p) + ((p+p : ℕ) : ℚ) * ((i : ℚ) * base m + 1)

def radii (p m i : ℕ) (j : Fin 5) : ℚ :=
  if j = 0 then firstRadius p m i else normalizedRadius (p+p)

theorem firstRadius_nonneg (p m i : ℕ) : 0 ≤ firstRadius p m i := by
  have hB := zero_le_one.trans (base_gt_one m).le
  unfold firstRadius normalizedRadius
  positivity

theorem radii_nonneg (p m i : ℕ) (j : Fin 5) : 0 ≤ radii p m i j := by
  unfold radii
  split
  · exact firstRadius_nonneg p m i
  · unfold normalizedRadius
    positivity

private theorem rowUnit_le_one (q : ℕ) : J5.rowUnit q ≤ 1 := by
  unfold J5.rowUnit
  exact (div_le_self zero_le_one (one_le_pow₀ (by norm_num))).trans_eq rfl

/-- The J.11 approximation error adds at most one to the magnitude of the
exact common-mode shift, for any schedule coefficient and input length. -/
theorem offset_abs_le (m a n j : ℕ) :
    |(PEGeometricOnline.onlineOffset (base m) 1 a n j : ℝ)| ≤ (j : ℝ) * (base m : ℝ) + 1 := by
  have hB : (1 : ℝ) < (base m : ℝ) := by exact_mod_cast base_gt_one m
  have log0 : 0 ≤ Real.log (base m : ℝ) := Real.log_nonneg hB.le
  have hlog : Real.log (base m : ℝ) ≤ (base m : ℝ) :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans hB)).trans (by linarith)
  have he :
      |PEGeometricReference.offset (base m : ℝ) j| ≤ (j : ℝ) * (base m : ℝ) := by
    rw [PEGeometricReference.offset, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) log0)]
    exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
  have hn := PEGeometricOnline.onlineOffset_error (base m) 1 a n j (base_gt_one m) le_rfl
  have hunit : (J5.rowUnit (J5.rowPrecision a 2 n (j+1)) : ℝ) ≤ 1 := by
    exact_mod_cast rowUnit_le_one (J5.rowPrecision a 2 n (j+1))
  let q : ℝ := (PEGeometricOnline.onlineOffset (base m) 1 a n j : ℚ)
  let e := PEGeometricReference.offset (base m : ℝ) j
  calc
    _ ≤ |q-e| + |e| := by simpa only [sub_add_cancel] using abs_add_le (q-e) e
    _ ≤ _ := by linarith only [hn.trans hunit, he]

/-- The chosen first-layer radius covers actual shifted inputs throughout
the row prefix, whenever the unshifted data fit I.1's normalization radius. -/
theorem shifted_norm_le_firstRadius (m a n j i : ℕ) (hji : j ≤ i)
    (x : Fin (p+p) → ℚ) (hx : ‖realVector x‖ ≤ (normalizedRadius (p+p) : ℝ)) :
    ‖realVector (PEGeometricNumeric.shifted x (PEGeometricOnline.onlineOffset (base m) 1 a n j))‖ ≤
      (firstRadius p m i : ℝ) := by
  let c := PEGeometricOnline.onlineOffset (base m) 1 a n j
  let shift : Fin (p+p) → ℚ := fun _ => c
  have hsum : realVector (PEGeometricNumeric.shifted x c) = realVector x + realVector shift := by
    ext k
    exact Rat.cast_add (x k) c
  have hC : |(c : ℝ)| ≤ (i : ℝ) * (base m : ℝ) + 1 := by
    have hB : (0 : ℝ) ≤ (base m : ℝ) := by exact_mod_cast zero_le_one.trans (base_gt_one m).le
    have hm : (j : ℝ) ≤ i := by exact_mod_cast hji
    exact (offset_abs_le m a n j).trans (add_le_add (mul_le_mul_of_nonneg_right hm hB) le_rfl)
  have hshift : ‖realVector shift‖ ≤ ((p+p : ℕ) : ℝ) * |(c : ℝ)| := by
    refine (norm_cast_le_biasBound shift).trans_eq ?_
    simp [shift, biasBound, nsmul_eq_mul]
  rw [hsum]
  have := add_le_add hx (hshift.trans (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)))
  simpa only [firstRadius, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one] using
    (norm_add_le (realVector x) (realVector shift)).trans this

/-- The four raw prompt embeddings share this unshifted radius. -/
theorem rawEmbedding_norm_le (hp : 3 ≤ p) (m : ℕ) (hm : 2 ≤ m) (t : PEBirthRange.Birth) :
    ‖realVector (PEGeometricPrefix.rawEmbedding hp m t)‖ ≤ (normalizedRadius (p+p) : ℝ) := by
  have hmQ : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℚ) < m := by linarith
  have hcoord (i : Fin p) : |PEGeometricPrefix.rawHalfQ hp (m : ℚ) t i| ≤ 1 := by
    cases t <;> simp [PEGeometricPrefix.rawHalfQ, PEGeometricPrefix.basisQ] <;>
      split_ifs <;> rw [abs_of_nonneg (by positivity : (0 : ℚ) ≤ _)] <;>
      first
      | exact zero_le_one
      | exact le_rfl
      | (apply (div_le_iff₀ hm0).2; linarith)
  refine (norm_cast_le_biasBound _).trans ?_
  have hsum : biasBound (PEGeometricPrefix.rawEmbedding hp m t) ≤ (p+p : ℕ) := by
    unfold biasBound
    calc
      _ ≤ ∑ _i : Fin (p+p), (1 : ℚ) := by
        apply Finset.sum_le_sum
        intro k _
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k
        · simpa only [PEGeometricPrefix.rawEmbedding, Fin.append_left] using hcoord i
        · simpa only [PEGeometricPrefix.rawEmbedding, Fin.append_right, abs_neg] using hcoord i
      _ = _ := by simp
  have h := hsum.trans (show ((p+p : ℕ) : ℚ) ≤ normalizedRadius (p+p) by unfold normalizedRadius; linarith)
  exact_mod_cast h

def model (hp : 5 ≤ p) (r : ℕ) (w : PETargetEOS.Wiring l m s) (init q₀ : Fin p) :
    RowModel w init 5 where
  hp := hp
  plan := {
    hp := by omega
    r := r
    m := m
    a := 1
    dmax := p+p
    C := fun i => modelEvalConstant (weights hp r w init q₀) 1 (radii p m i)
    M := fun i => modelFactors (weights hp r w init q₀) 1 (radii p m i)
    first := 0
    radius := firstRadius p m
    offset := fun _ => 0
  }
  basePE := base m
  positionConstant := 1
  eps := 1
  gain := modelGain p m
  t0 := PEGeometricLoadQ.initTagQ l q₀ init
  rs := PEGeometricLoadQ.unitQ l.rightStack
  detect := 1
  select := 2
  commit := 3
  last := 4

theorem model_compatible (hp : 5 ≤ p) (r : ℕ) (w : PETargetEOS.Wiring l m s)
    (init q₀ : Fin p) : EOSCompatible (model hp r w init q₀) q₀ :=
  ⟨rfl, rfl, rfl, le_rfl, rfl, rfl⟩

theorem model_valid (hp : 5 ≤ p) (r : ℕ) (w : PETargetEOS.Wiring l m s)
    (init q₀ : Fin p) (hr : 0 < r) (hsq : p = r^2)
    (phase : PhaseLayout l init)
    (reserved : ∀ j, kept l j ∨ j = l.accept ∨ j ∈ l.controls ∨ j = l.run → 5 ≤ j.val) :
    (model hp r w init q₀).Valid := by
  let c := model_compatible hp r w init q₀
  refine ⟨phase, reserved, hr, hsq, le_rfl, zero_lt_one, c.gain_pos, c.gainBound, ?_, ?_, ?_⟩
  · intro i
    exact modelEvalConstant_ge_one _ _ _
  · intro i j
    exact (show (1 : ℚ) ≤ 3 by norm_num).trans
      ((weights hp r w init q₀ j).factorM_ge_three 1 _ zero_le_one (radii_nonneg p m i j))
  · exact firstRadius_nonneg p m

/-- Only the first layer's radius depends on position, so the fixed
record evaluation factor is itself independent of that radius. -/
theorem model_budget_constant (hp : 5 ≤ p) (r : ℕ) (w : PETargetEOS.Wiring l m s)
    (init q₀ : Fin p) (i k : ℕ) :
    (model hp r w init q₀).plan.C i = (model hp r w init q₀).plan.C k := by
  apply modelEvalConstant_eq_of_after_first
  intro j hj
  have hn : j ≠ (0 : Fin 5) := by
    intro h
    subst j
    exact (Nat.lt_irrefl 0) hj
  simp [radii, hn]

theorem model_stages_eq_weights (hp : 5 ≤ p) (r : ℕ) (w : PETargetEOS.Wiring l m s)
    (init q₀ : Fin p) :
    (model hp r w init q₀).stages.map Prod.fst =
      [weights hp r w init q₀ 0, weights hp r w init q₀ 1,
        weights hp r w init q₀ 2, weights hp r w init q₀ 3] := rfl

private theorem peBudget_le_one (q : ℕ) (C M : ℚ) (hC : 1 ≤ C) (hM : 1 ≤ M) :
    J5.peBudget q C M ≤ 1 := by
  unfold J5.peBudget
  have hq : 0 ≤ J5.rowUnit q := by unfold J5.rowUnit; positivity
  exact (div_le_self (by positivity) hM).trans
    ((div_le_self (by positivity) hC).trans
      ((div_le_self hq (by norm_num)).trans (rowUnit_le_one _)))

private theorem runWrite_norm_le {L : ℕ} (l : Layout p) (K eps : ℚ) (z : Fin (p+p) → ℚ)
    (a n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (last : Fin L)
    (hd : 0 < p+p) (hmax : p+p ≤ dmax) (heps : 0 < eps)
    (hC : 1 ≤ C i) (hM : ∀ j, 1 ≤ M i j) :
    ‖realVector (PERunFeedback.runWrite l K eps z a n i dmax C M last)‖ ≤
      (normalizedRadius (p+p) : ℝ) := by
  have : NeZero (p+p) := ⟨ne_of_gt hd⟩
  have hwrite := PEOnlineCleanup.cleanupPERow_error l K eps z a 2 n i dmax C M last
    hd hmax heps (zero_lt_one.trans_le hC) (fun j => zero_lt_one.trans_le (hM j))
  have hb : (J5.peBudget (J5.rowPrecision a 2 n i) (C i) (M i last) : ℝ) ≤ (1 : ℝ) := by
    exact_mod_cast peBudget_le_one (J5.rowPrecision a 2 n i) (C i) (M i last) hC (hM last)
  exact stored_normalized_norm_le (PECleanup.residual l K (fun j => (z j : ℝ))) eps
    (Rat.cast_pos.mpr heps) _ (hwrite.trans hb)

/-- A final write on any input to the now fixed cleanup layer remains
in the claimed unshifted domain. It needs no plateau hypothesis. -/
theorem cleanup_output_norm_le (hp : 5 ≤ p) (r : ℕ) (w : PETargetEOS.Wiring l m s)
    (init q₀ : Fin p) (a n i : ℕ) (z : Fin (p+p) → ℚ) :
    let mdl := model hp r w init q₀
    ‖realVector (PERunFeedback.runWrite l mdl.gain mdl.eps z a n i
      mdl.plan.dmax mdl.plan.C mdl.plan.M mdl.last)‖ ≤ (normalizedRadius (p+p) : ℝ) := by
  let mdl := model hp r w init q₀
  exact runWrite_norm_le l mdl.gain mdl.eps z a n i mdl.plan.dmax mdl.plan.C mdl.plan.M mdl.last
    (by omega) le_rfl zero_lt_one (modelEvalConstant_ge_one _ _ _)
    (fun j => (by norm_num : (1 : ℚ) ≤ 3).trans
      ((weights hp r w init q₀ j).factorM_ge_three 1 _ zero_le_one (radii_nonneg p m i j)))

private theorem affineRadius_scale {d k : ℕ} (W : Matrix (Fin k) (Fin d) ℚ) (b : Fin k → ℚ)
    (R R₀ margin T : ℚ) (hR : R ≤ R₀ * T) (hmargin : 0 ≤ margin) (hT : 1 ≤ T) :
    affineRadius W b R margin ≤ affineRadius W b R₀ margin * T := by
  unfold affineRadius
  calc
    _ ≤ matrixBound W * (R₀*T) + biasBound b * T + margin * T := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hR (matrixBound_nonneg _))
          (le_mul_of_one_le_right (biasBound_nonneg _) hT))
        (le_mul_of_one_le_right hmargin hT)
    _ = _ := by ring

private theorem headG_scale {d : ℕ} (W : HeadWeights d) (R R₀ T : ℚ)
    (hR : R ≤ R₀ * T) (hr : 0 ≤ R) (hr₀ : 0 ≤ R₀) (hT : 1 ≤ T) :
    (W.bounds R).G ≤ (W.bounds R₀).G * T^2 := by
  have hq : (W.bounds R).Q ≤ (W.bounds R₀).Q * T :=
    affineRadius_scale W.WQ W.bQ R R₀ 0 T hR le_rfl hT
  have hv : (W.bounds R).V ≤ (W.bounds R₀).V * T :=
    affineRadius_scale W.WV W.bV R R₀ 1 T hR zero_le_one hT
  have hqr := (W.bounds_nonneg R hr).2.2.2.1
  have hvr₀ := (W.bounds_nonneg R₀ hr₀).2.2.2.2.2
  have hT₂ : 1 ≤ T^2 := one_le_pow₀ hT
  unfold HeadBounds.G
  calc
    _ ≤ 1 * T^2 + 2 * ((W.bounds R₀).V * T * ((W.bounds R₀).Q * T)) :=
      add_le_add (by simpa only [one_mul] using hT₂)
        (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hv hq hqr (mul_nonneg hvr₀ (zero_le_one.trans hT))) (by norm_num))
    _ = _ := by ring

/-- The I.5 layer cost factor is at most quadratic in a radius scale. -/
theorem factorM_scale {d : ℕ} (W : LayerWeights d) (eps R R₀ T : ℚ)
    (he : 0 ≤ eps) (hR : R ≤ R₀ * T) (hr : 0 ≤ R) (hr₀ : 0 ≤ R₀) (hT : 1 ≤ T) :
    W.factorM eps R ≤ W.factorM eps R₀ * T^2 := by
  let o := matrixBound W.WO
  let w1 := matrixBound W.W1
  let w2 := matrixBound W.W2
  let C := twoNormGain eps w1 w2 * o
  let D := max 1 (1 / eps) * residualGain w1 w2
  have hC : 0 ≤ C := mul_nonneg
    (twoNormGain_nonneg eps w1 w2 he (matrixBound_nonneg _) (matrixBound_nonneg _))
    (matrixBound_nonneg _)
  have hD : 0 ≤ D := by
    have h1 : 0 ≤ w1 := matrixBound_nonneg _
    have h2 : 0 ≤ w2 := matrixBound_nonneg _
    have hmax : 0 ≤ max (1 : ℚ) (1 / eps) := zero_le_one.trans (le_max_left _ _)
    unfold D residualGain
    positivity
  have hT₂ : 1 ≤ T^2 := one_le_pow₀ hT
  have hsum : (∑ j, ((W.heads j).bounds R).G) ≤
      (∑ j, ((W.heads j).bounds R₀).G) * T^2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => headG_scale (W.heads j) R R₀ T hR hr hr₀ hT
  have hcount : (W.headCount : ℚ) ≤ (W.headCount : ℚ) * T^2 :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hT₂
  change 3 + C*((∑ j, ((W.heads j).bounds R).G) + W.headCount) + D ≤
    (3 + C*((∑ j, ((W.heads j).bounds R₀).G) + W.headCount) + D) * T^2
  calc
    _ ≤ 3*T^2 + C*((∑ j, ((W.heads j).bounds R₀).G) * T^2 + (W.headCount : ℚ)*T^2)
        + D*T^2 :=
      add_le_add (add_le_add (le_mul_of_one_le_right (by norm_num) hT₂)
        (mul_le_mul_of_nonneg_left (add_le_add hsum hcount) hC))
        (le_mul_of_one_le_right hD hT₂)
    _ = _ := by ring


private theorem firstRadius_scale (p m i : ℕ) :
    firstRadius p m i ≤ firstRadius p m 1 * ((i : ℚ)+1) := by
  have ht : (1 : ℚ) ≤ (i : ℚ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hN : 0 ≤ normalizedRadius (p+p) := by unfold normalizedRadius; positivity
  have hB : 0 ≤ base m := zero_le_one.trans (base_gt_one m).le
  have hi : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg _
  have hmain : (i : ℚ)*base m+1 ≤ (1*base m+1)*((i : ℚ)+1) := by
    nlinarith only [hB, hi]
  unfold firstRadius
  rw [Nat.cast_one]
  calc
    _ ≤ normalizedRadius (p+p)*((i : ℚ)+1) +
        ((p+p : ℕ) : ℚ) * ((1*base m+1)*((i : ℚ)+1)) :=
      add_le_add (le_mul_of_one_le_right hN ht) (mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _))
    _ = _ := by ring

private theorem radii_scale (p m i : ℕ) (j : Fin 5) :
    radii p m i j ≤ radii p m 1 j * ((i : ℚ)+1) := by
  by_cases h : j = 0
  · simpa only [radii, if_pos h] using firstRadius_scale p m i
  · have hR : 0 ≤ (normalizedRadius (p+p) : ℚ) := by unfold normalizedRadius; positivity
    simpa only [radii, if_neg h] using
      le_mul_of_one_le_right hR (le_add_of_nonneg_left (Nat.cast_nonneg i))

/-- The actual matrix-derived factors have a uniform quadratic envelope,
using only a constant of the fixed weights and the current row number. -/
theorem model_layer_budget_polynomial (hp : 5 ≤ p) (r : ℕ) (w : PETargetEOS.Wiring l m s)
    (init q₀ : Fin p) (i : ℕ) (j : Fin 5) :
    let mdl := model hp r w init q₀
    mdl.plan.M i j ≤ J5.layerMax (mdl.plan.M 1) * ((i : ℚ)+1)^2 := by
  let mdl := model hp r w init q₀
  have h := factorM_scale (weights hp r w init q₀ j) 1 (radii p m i j) (radii p m 1 j)
    ((i : ℚ)+1) zero_le_one (radii_scale p m i j) (radii_nonneg p m i j)
    (radii_nonneg p m 1 j) (le_add_of_nonneg_left (Nat.cast_nonneg i))
  exact h.trans (mul_le_mul_of_nonneg_right (J5.layer_le_max (mdl.plan.M 1) j) (sq_nonneg _))

theorem model_largest_budget_polynomial (hp : 5 ≤ p) (r : ℕ) (w : PETargetEOS.Wiring l m s)
    (init q₀ : Fin p) (i : ℕ) :
    let mdl := model hp r w init q₀
    J5.layerMax (mdl.plan.M i) ≤ J5.layerMax (mdl.plan.M 1) * ((i : ℚ)+1)^2 := by
  dsimp only
  apply J5.layerMax_le
  · refine mul_nonneg ?_ (sq_nonneg _)
    change 0 ≤ (insert 0 (Finset.univ.image ((model hp r w init q₀).plan.M 1))).max' _
    exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  · exact model_layer_budget_polynomial hp r w init q₀ i

/-- The J.3 head budget's value norm majorant is at most linear in row
position, even though the actual value projection cancels the shift. -/
theorem model_head_value_polynomial (hp : 5 ≤ p) (r : ℕ) (w : PETargetEOS.Wiring l m s)
    (init q₀ : Fin p) (i : ℕ) :
    let mdl := model hp r w init q₀
    let W := PEGeometricNumeric.weights mdl.plan.hp r
    (W.bounds (mdl.plan.radius i)).V ≤ (W.bounds (mdl.plan.radius 1)).V * ((i : ℚ)+1) := by
  dsimp only
  exact affineRadius_scale _ _ _ _ 1 _ (firstRadius_scale p m i) zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg i))

#print axioms factorM_scale
#print axioms model_layer_budget_polynomial
#print axioms model_largest_budget_polynomial
#print axioms model_head_value_polynomial
#print axioms cleanupLayer_residual
#print axioms offset_abs_le
#print axioms shifted_norm_le_firstRadius
#print axioms rawEmbedding_norm_le
#print axioms model_compatible
#print axioms model_valid
#print axioms model_budget_constant
#print axioms model_stages_eq_weights
#print axioms cleanup_output_norm_le

end CoconutDecember.PEFixedBudgets
