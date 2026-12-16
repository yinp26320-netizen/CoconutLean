import J3HeadBudget
import RationalExp
import RationalHeadScores
import SoftmaxStability

/-! J.2–J.4 and I.5, I.10. The J.3 evaluator uses the executable rational
exponential and the rational upper-endpoint root approximation. -/

namespace CoconutDecember.J3
open I4 I10 J2 J5 PldrLlm
open scoped BigOperators

theorem rationalExp_weights_error {n : ℕ} (b : ℕ) (scores : Fin (n+1) → ℚ) (j : Fin (n+1)) :
    |(expWeights (rationalExp b) scores j : ℝ) - Real.exp (shiftScores scores j : ℝ)| ≤
      (rowUnit b : ℝ) := by
  have hx := shiftScores_nonpos scores j
  have h := rationalExp_error b (shiftScores scores j) hx
  unfold expWeights
  dsimp only
  by_cases hz : shiftScores scores j = 0
  · have hnon : (0 : ℝ) ≤ (rowUnit b : ℝ) := by
      exact_mod_cast (show (0 : ℚ) ≤ rowUnit b by unfold rowUnit; positivity)
    simpa [hz] using hnon
  · simpa only [if_neg hz, max_eq_right (rationalExp_nonneg b (shiftScores scores j))] using h

/-- Apply (I.5) to the whole score row, using the first quarter of (J.6). -/
theorem score_tolerance_to_head {n d : ℕ} [NeZero n] (s t : Fin n → ℝ)
    (values : Fin n → EuclideanSpace ℝ (Fin d)) (τ V : ℚ) (hτ : 0 < τ)
    (hV : ∀ j, ‖values j‖ ≤ (V : ℝ))
    (hs : ∀ j, |s j - t j| ≤ (scoreTolerance τ V : ℝ)) :
    dist (mixture (softmax s) values) (mixture (softmax t) values) ≤ (τ : ℝ) / 4 := by
  let δ := (scoreTolerance τ V : ℝ)
  have hτ' : 0 < (τ : ℝ) := by exact_mod_cast hτ
  have hM : 0 < max (1 : ℝ) V := zero_lt_one.trans_le (le_max_left _ _)
  have hδdef : δ = (τ : ℝ) / (8 * max 1 (V : ℝ)) := by
    dsimp [δ, scoreTolerance]
    push_cast
    rfl
  have hδ : 0 ≤ δ := by rw [hδdef]; positivity
  have hV0 : 0 ≤ (V : ℝ) :=
    (norm_nonneg _).trans (hV ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)
  have hw := softmax_l1_le s t δ hδ hs
  have hm := mixture_perturb_le (softmax t) (softmax s) values values 0 (V : ℝ)
    (fun j => (softmax_pos s j).le) (softmax_sum_one s) (fun j => by simp) hV
  simp only [zero_add] at hm
  have hscaled : (V : ℝ) * (2 * δ) ≤ (τ : ℝ) / 4 := by
    have hleft := mul_le_mul_of_nonneg_right (le_max_right 1 (V : ℝ)) hδ
    have hright : δ * (8 * max 1 (V : ℝ)) = (τ : ℝ) := by
      rw [hδdef, div_mul_cancel₀ _ (by positivity)]
    nlinarith only [hleft, hright]
  rw [dist_eq_norm]
  exact hm.trans ((mul_le_mul_of_nonneg_left hw hV0).trans hscaled)

/-- Executable J.3 head on the actual rational keys and values of the cache. -/
def certifiedHead {n k d : ℕ} (τ V : ℚ) (q : Fin k → ℚ)
    (cache : Fin (n+1) → KV k d) : Fin d → ℚ :=
  rationalHead rationalExp τ V (headRationalScores τ V q cache) (fun j => (cache j).value)

theorem certifiedHead_error {n k d : ℕ} (τ V : ℚ) (q : Fin k → ℚ)
    (cache : Fin (n+1) → KV k d) (hk : 0 < k) (hτ : 0 < τ)
    (hV : ∀ j, ‖realVector (cache j).value‖ ≤ (V : ℝ)) :
    dist (realVector (certifiedHead τ V q cache))
      (readHead (1 / Real.sqrt (k : ℝ)) (realVector q) cache) ≤ (τ : ℝ) := by
  apply rationalHead_total_error rationalExp τ V (headRationalScores τ V q cache)
    (fun j => (cache j).value) _ hτ hV
  · exact rationalExp_weights_error _ _
  · exact score_tolerance_to_head _ _ _ τ V hτ hV (headRationalScores_error τ V q cache hk hτ)

/-- Executable cache write followed by the certified numerical read. -/
def certifiedHeadStep {n k d : ℕ} (bits : ℕ) (τ V : ℚ) (q : Fin k → ℚ)
    (past : Fin n → KV k d) (fresh : KV k d) :
    (Fin (n+1) → KV k d) × (Fin d → ℚ) :=
  let stored := writeCache bits past fresh
  (stored, certifiedHead τ V q stored)

/-- Both formerly supplied approximation certificates are derived here.
The remaining assumptions concern the input norms and KV write budget. -/
theorem certifiedHeadStep_error {n k d : ℕ} (bits : ℕ) (τ V : ℚ) (Q : ℝ)
    (q : Fin k → ℚ) (past : Fin n → KV k d) (fresh : KV k d)
    (hk : 0 < k) (hτ : 0 < τ) (hQ : ‖realVector q‖ ≤ Q)
    (hVwrite : ∀ j, ‖realVector (writeCache bits past fresh j).value‖ ≤ (V : ℝ))
    (hVexact : ∀ j, ‖realVector (idealCache past fresh j).value‖ ≤ (V : ℝ))
    (hkWrite : dist (realVector (roundKV bits fresh).key) (realVector fresh.key) ≤ (τ : ℝ))
    (hvWrite : dist (realVector (roundKV bits fresh).value) (realVector fresh.value) ≤ (τ : ℝ)) :
    let σ := 1 / Real.sqrt (k : ℝ)
    dist (realVector (certifiedHeadStep bits τ V q past fresh).2)
      (readHead σ (realVector q) (idealCache past fresh)) ≤
      ((1 + 2 * (V : ℝ) * σ * Q) + 1) * (τ : ℝ) := by
  exact head_eval_error _ _ _ _ _
    (certifiedHead_error τ V q (writeCache bits past fresh) hk hτ hVwrite)
    (head_error_after_write bits _ Q V τ (realVector q) past fresh
      (by positivity) hQ hVexact hkWrite hvWrite)

/-- Actual J.5/J.6 row entry: use the current history length for the
absolute row, evaluate Q and K/V exactly over the rationals, write once,
and evaluate the head using the online layer budget. -/
def certifiedProjectedOnline {n d L : ℕ} (W : HeadWeights d) (R : ℚ) (x : Fin d → ℚ)
    (pe : Bool) (a k0 len dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (j : Fin L)
    (past : Fin n → KV W.qkDim W.valueDim) :
    (Fin (n+1) → KV W.qkDim W.valueDim) × (Fin W.valueDim → ℚ) :=
  let plan := headWritePlan pe (rowPrecision a k0 len (n+1)) dmax C M j
  certifiedHeadStep plan.1 plan.2 (W.bounds R).V (projectQuery W x) past (projectKV W x)

/-- The only external invariants here are the model's positive head width
and error factors, the dimension bound, and the current input and past
value radii. No finite-precision oracle is required. -/
theorem certifiedProjectedOnline_error {n d L : ℕ} (W : HeadWeights d)
    (R : ℚ) (x : Fin d → ℚ) (pe : Bool) (a k0 len dmax : ℕ) (C : ℚ)
    (M : Fin L → ℚ) (j : Fin L) (past : Fin n → KV W.qkDim W.valueDim)
    (hd : 0 < W.qkDim) (hkmax : W.qkDim ≤ dmax) (hvmax : W.valueDim ≤ dmax)
    (hC : 1 ≤ C) (hM : ∀ l, 1 ≤ M l) (hx : ‖realVector x‖ ≤ (R : ℝ))
    (hpast : ∀ j, ‖realVector (past j).value‖ ≤ ((W.bounds R).V : ℝ)) :
    let plan := headWritePlan pe (rowPrecision a k0 len (n+1)) dmax C M j
    dist (realVector (certifiedProjectedOnline W R x pe a k0 len dmax C M j past).2)
      (readHead W.scale (realVector (projectQuery W x)) (idealCache past (projectKV W x))) ≤
      (plan.2 : ℝ) + (W.bounds R).analyticG W.scale * ((plan.2 : ℝ) / 2) := by
  let q := rowPrecision a k0 len (n+1)
  let p := headWritePlan pe q dmax C M j
  let fresh := projectKV W x
  let stored := writeCache p.1 past fresh
  have hC' := zero_lt_one.trans_le hC
  have hM' l := zero_lt_one.trans_le (hM l)
  have hMj := hM' j
  have hτ : 0 < p.2 := by
    cases pe
    · change 0 < rowUnit q / C / M j
      unfold rowUnit
      positivity
    · change 0 < rowUnit q / 2 / C / M j
      unfold rowUnit
      positivity
  have hpow : (1 : ℚ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hη : rowUnit q ≤ 1 := by
    exact (one_div_le_one_div_of_le zero_lt_one hpow).trans_eq (by simp)
  have hη0 : 0 ≤ rowUnit q := by unfold rowUnit; positivity
  have hτ1 : p.2 ≤ 1 := by
    cases pe
    · exact (div_le_self (div_nonneg hη0 hC'.le) (hM j)).trans
        ((div_le_self hη0 hC).trans hη)
    · have he : 0 ≤ rowUnit q / 2 := by positivity
      exact (div_le_self (div_nonneg he hC'.le) (hM j)).trans
        ((div_le_self he hC).trans ((div_le_self hη0 (by norm_num)).trans hη))
  have hgrid : Real.sqrt (W.valueDim : ℝ) / (2 : ℝ)^p.1 ≤ (p.2 : ℝ)/2 := by
    cases pe
    · exact noPEStorageBits_halfBudget q _ dmax C M j hvmax hC' hM'
    · exact peStorageBits_halfBudget q _ dmax C M j hvmax hC' hM'
  have hδ : (p.2 : ℝ) / 2 ≤ 1 := by
    have h : (p.2 : ℝ) ≤ 1 := by exact_mod_cast hτ1
    linarith only [h]
  have hv : dist (realVector (roundKV p.1 fresh).value)
      (affineProjection W.WV W.bV (fun i => (x i : ℝ))) ≤ (1 : ℚ) := by
    rw [← realVector_rationalAffine]
    change dist (roundedVector p.1 fresh.value) (ratVector fresh.value) ≤ (1 : ℚ)
    simpa only [Rat.cast_one] using (roundedVector_dist_le p.1 fresh.value).trans (hgrid.trans hδ)
  have hwrites : ∀ a, ‖realVector (stored a).value‖ ≤ ((W.bounds R).V : ℝ) := by
    intro a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · change ‖realVector (stored (Fin.last n)).value‖ ≤ (affineRadius W.WV W.bV R 1 : ℝ)
      simpa only [stored, writeCache_current] using
        stored_affine_norm_le W.WV W.bV R 1 _ (realVector (roundKV p.1 fresh).value) hx hv
    · simpa only [stored, writeCache_old] using hpast i
  have h1 := certifiedHead_error p.2 (W.bounds R).V (projectQuery W x) stored hd hτ hwrites
  have h2 := projected_head_online_error W R x pe a k0 len dmax C M j past
    hd hkmax hvmax hC' hM' hx hpast
  exact (dist_triangle _ _ _).trans (add_le_add h1 h2)

-- Both keys are rational; the zero query yields equal weights. With two
-- stored values this executes the complete write and rational read.
private def testPast : Fin 1 → KV 1 1 := fun _ => ⟨![0], ![1]⟩
private def testFresh : KV 1 1 := ⟨![1/3], ![-1/3]⟩
#guard (certifiedHeadStep 2 1 1 (![0]) testPast testFresh).2 0 = 0
#guard (certifiedHeadStep 2 (1/8) 1 (![1]) testPast testFresh).2 0 = 1/8

#print axioms rationalExp_weights_error
#print axioms score_tolerance_to_head
#print axioms certifiedHead_error
#print axioms certifiedHeadStep_error
#print axioms certifiedProjectedOnline_error

end CoconutDecember.J3
