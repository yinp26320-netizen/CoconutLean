import CertifiedLayer

/-! I.1 and I.4: the newly written entries fit the reserved margins.
Old entries are copied at their original values. -/
namespace CoconutDecember.I4
open I10 J5

private theorem plan_le_one_sixth {L : ℕ} (pe : Bool) (q dmax : ℕ) (C : ℚ)
    (M : Fin L → ℚ) (j : Fin L) (hq : 1 ≤ q) (hC : 1 ≤ C) (hM : 3 ≤ M j) :
    (headWritePlan pe q dmax C M j).2 ≤ 1/6 := by
  cases pe
  · exact noPEBudget_le_one_sixth q C (M j) hq hC hM
  · exact peBudget_le_one_sixth q C (M j) hq hC hM

private theorem plan_grid {L : ℕ} (pe : Bool) (q width dmax : ℕ) (C : ℚ)
    (M : Fin L → ℚ) (j : Fin L) (hw : width ≤ dmax)
    (hC : 0 < C) (hM : ∀ l, 0 < M l) :
    Real.sqrt (width : ℝ) / (2 : ℝ)^(headWritePlan pe q dmax C M j).1 ≤
      ((headWritePlan pe q dmax C M j).2 : ℝ) / 2 := by
  cases pe
  · exact noPEStorageBits_halfBudget q width dmax C M j hw hC hM
  · exact peStorageBits_halfBudget q width dmax C M j hw hC hM

theorem rationalLayer_cache_old {d L n : ℕ} (net : Fin L → LayerWeights d) (R : Fin L → ℚ)
    (j : Fin L) (b : LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : ℕ)
    (past : LayerCache (net j) n) (x : Fin d → ℚ) (h : Fin (net j).headCount) (i : Fin n) :
    (rationalLayer net R j b eps pe a k0 len dmax past x).1 h i.castSucc = past h i := by
  simp [rationalLayer, J3.certifiedProjectedOnline, J3.certifiedHeadStep]

theorem rationalLayer_cache_current_le {d L n : ℕ}
    (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (j : Fin L) (b : LayerBiases (net j))
    (eps : ℚ) (pe : Bool) (a k0 len dmax : ℕ) (past : LayerCache (net j) n) (x : Fin d → ℚ)
    (h : Fin (net j).headCount)
    (heps : 0 < eps) (hR : ∀ l, 0 ≤ R l)
    (hkmax : ((net j).heads h).qkDim ≤ dmax) (hvmax : ((net j).heads h).valueDim ≤ dmax) :
    let W := (net j).heads h
    let fresh := projectKV W x
    let plan := headWritePlan pe (rowPrecision a k0 len (n+1)) dmax
      (modelEvalConstant net eps R) (modelFactors net eps R) j
    let stored := (rationalLayer net R j b eps pe a k0 len dmax past x).1 h (Fin.last n)
    dist (realVector stored.key) (realVector fresh.key) ≤ (plan.2 : ℝ)/2 ∧
      dist (realVector stored.value) (realVector fresh.value) ≤ (plan.2 : ℝ)/2 := by
  let W := (net j).heads h
  let fresh := projectKV W x
  let plan := headWritePlan pe (rowPrecision a k0 len (n+1)) dmax
    (modelEvalConstant net eps R) (modelFactors net eps R) j
  have hC := zero_lt_one.trans_le (modelEvalConstant_ge_one net eps R)
  have hM := modelFactors_pos net eps R heps.le hR
  have hKey := (roundedVector_dist_le plan.1 fresh.key).trans (plan_grid pe _ _ _ _ _ _ hkmax hC hM)
  have hVal := (roundedVector_dist_le plan.1 fresh.value).trans (plan_grid pe _ _ _ _ _ _ hvmax hC hM)
  simp only [rationalLayer, J3.certifiedProjectedOnline, J3.certifiedHeadStep, writeCache_current]
  exact ⟨hKey, hVal⟩

theorem rationalLayer_cache_preserves_radii {d L n : ℕ}
    (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (j : Fin L) (b : LayerBiases (net j))
    (eps : ℚ) (pe : Bool) (a k0 len dmax : ℕ) (past : LayerCache (net j) n) (x : Fin d → ℚ)
    (h : Fin (net j).headCount) (ha : 0 < a)
    (heps : 0 < eps) (hR : ∀ l, 0 ≤ R l) (hx : ‖realVector x‖ ≤ (R j : ℝ))
    (hkmax : ((net j).heads h).qkDim ≤ dmax) (hvmax : ((net j).heads h).valueDim ≤ dmax)
    (hK : ∀ i, ‖realVector (past h i).key‖ ≤ ((((net j).heads h).bounds (R j)).K : ℝ))
    (hV : ∀ i, ‖realVector (past h i).value‖ ≤ ((((net j).heads h).bounds (R j)).V : ℝ))
    (i : Fin (n+1)) :
    let W := (net j).heads h
    let stored := (rationalLayer net R j b eps pe a k0 len dmax past x).1 h i
    ‖realVector stored.key‖ ≤ ((W.bounds (R j)).K : ℝ) ∧
      ‖realVector stored.value‖ ≤ ((W.bounds (R j)).V : ℝ) := by
  let W := (net j).heads h
  let q := rowPrecision a k0 len (n+1)
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let plan := headWritePlan pe q dmax C M j
  have hq : 1 ≤ q := Nat.mul_pos ha (pow_pos (by omega) _)
  have hC := modelEvalConstant_ge_one net eps R
  have hM : (3 : ℚ) ≤ M j := (net j).factorM_ge_three eps (R j) heps.le (hR j)
  have hUnit : (plan.2 : ℝ) / 2 ≤ 1 := by
    have hqτ : plan.2 ≤ 1/6 := plan_le_one_sixth pe q dmax C M j hq hC hM
    have hh : (plan.2 : ℝ) ≤ ((1/6 : ℚ) : ℝ) := by exact_mod_cast hqτ
    push_cast at hh
    linarith only [hh]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · obtain ⟨hk, hv⟩ := rationalLayer_cache_current_le net R j b eps pe a k0 len dmax
      past x h heps hR hkmax hvmax
    change dist _ (realVector (rationalAffine W.WK W.bK x)) ≤ _ at hk
    change dist _ (realVector (rationalAffine W.WV W.bV x)) ≤ _ at hv
    rw [realVector_rationalAffine] at hk hv
    have hMargin : (plan.2 : ℝ) / 2 ≤ ((1 : ℚ) : ℝ) := by
      simpa only [Rat.cast_one] using hUnit
    exact ⟨stored_affine_norm_le W.WK W.bK (R j) 1 _ _ hx (hk.trans hMargin),
      stored_affine_norm_le W.WV W.bV (R j) 1 _ _ hx (hv.trans hMargin)⟩
  · simpa only [rationalLayer_cache_old] using And.intro (hK k) (hV k)


/-- The next hidden row fits the I.1 normalized radius after the actual
second J.4 write, including on the persistent output grid. -/
theorem rationalLayer_hidden_radius {d L n : ℕ} [NeZero d]
    (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (j : Fin L) (b : LayerBiases (net j))
    (eps : ℚ) (pe : Bool) (a k0 len dmax : ℕ) (past : LayerCache (net j) n) (x : Fin d → ℚ)
    (ha : 0 < a) (heps : 0 < eps) (hR : ∀ l, 0 ≤ R l) (hmax : d ≤ dmax) :
    ‖realVector (rationalLayer net R j b eps pe a k0 len dmax past x).2‖ ≤
      (normalizedRadius d : ℝ) := by
  let q := rowPrecision a k0 len (n+1)
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let plan := headWritePlan pe q dmax C M j
  have hq : 1 ≤ q := Nat.mul_pos ha (pow_pos (by omega) _)
  have hC := modelEvalConstant_ge_one net eps R
  have hM : (3 : ℚ) ≤ M j := (net j).factorM_ge_three eps (R j) heps.le (hR j)
  have hτ : (plan.2 : ℝ) ≤ 1 := by
    have hqτ : plan.2 ≤ 1/6 := plan_le_one_sixth pe q dmax C M j hq hC hM
    have hh : (plan.2 : ℝ) ≤ ((1/6 : ℚ) : ℝ) := by exact_mod_cast hqτ
    push_cast at hh
    linarith only [hh]
  suffices h : ∀ r : Fin d → ℚ,
      ‖realVector (rationalLayerTail (net j) b eps plan (decide (j.val+1=L)) r)‖ ≤
        (normalizedRadius d : ℝ) by
    unfold rationalLayer
    exact h _
  intro r
  let y := ffnResidual (net j) b (normalizeWithPlan plan false eps r)
  have he : 0 < (eps : ℝ) := by exact_mod_cast heps
  have hb := normalizeWithPlan_error pe a k0 len (n+1) dmax C M j (decide (j.val+1=L))
    eps y hmax heps (zero_lt_one.trans_le hC) (modelFactors_pos net eps R heps.le hR)
  exact stored_normalized_norm_le (fun k => (y k : ℝ)) eps he _ (hb.trans hτ)

#print axioms rationalLayer_hidden_radius
#print axioms rationalLayer_cache_old
#print axioms rationalLayer_cache_current_le
#print axioms rationalLayer_cache_preserves_radii
end CoconutDecember.I4
