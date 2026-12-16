import PEB4StandardEOSHandoff
import PET1RationalEps

/-! The RUN interface for the compact geometric decoder in the standard
coordinatewise online evaluator. -/
namespace CoconutDecember.PET1StandardRun

open I4 I10 J3 J5
open PEJ5KVOnline PEJ5KVRow PEJ6OnlineTrajectoryError
open PEB4StandardEOSHandoff PEB4CompactRuleWiring PEFixedRuleKeys
open PERunTailStability PERunInductionStep

section Terminal

variable {d N : Nat} (net : Fin 5 → LayerWeights d) (R : Fin 5 → ℚ)
    (bias : (j : Fin 5) → LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : Nat)

/-- The actual last layer's work-grid write, with the last FFN still to run. -/
def terminalInput (past : RowCache net N) (x : Fin d → ℚ) : Fin d → ℚ :=
  normalizeWithPlan (headWritePlan pe (rowPrecision a k0 len (N+1)) dmax
    (modelEvalConstant net eps R) (modelFactors net eps R) 4) false eps
    (referencePrefix net R bias eps pe a k0 len dmax past x 4 (by decide)).hidden

theorem rationalLayer_zeroWO (j : Fin 5) (past : LayerCache (net j) N) (x : Fin d → ℚ)
    (hO : (net j).WO = 0) (hb : (bias j).bO = 0) :
    (rationalLayer net R j (bias j) eps pe a k0 len dmax past x).2 =
      rationalLayerTail (net j) (bias j) eps
        (headWritePlan pe (rowPrecision a k0 len (N+1)) dmax
          (modelEvalConstant net eps R) (modelFactors net eps R) j)
        (decide (j.val+1 = 5)) x := by
  have hz (v : Fin (∑ h, (net j).valueDims h) → ℚ) :
      rationalAffine (net j).WO (bias j).bO v = 0 := by
    ext i
    simp [rationalAffine, hO, hb, Matrix.mulVec, dotProduct]
  simp only [rationalLayer, hz, add_zero]

/-- The successful standard step uses this very work-grid input for its
final FFN and returns its last rounded normalization. -/
theorem step_hidden_terminal {prev : State net N} {next : State net (N+1)} {input : Input d}
    {x : Fin d → ℚ} (hg : OnBirthGrid prev) (hx : input.prepare prev.hidden = some x)
    (hstep : step R bias eps pe a k0 len dmax prev input = some next)
    (hO : (net 4).WO = 0) (hb : (bias 4).bO = 0) :
    let plan := headWritePlan pe (rowPrecision a k0 len (N+1)) dmax
      (modelEvalConstant net eps R) (modelFactors net eps R) 4
    let z := terminalInput net R bias eps pe a k0 len dmax prev.cache x
    next.hidden = some (normalizeWithPlan plan true eps (ffnResidual (net 4) (bias 4) z)) := by
  rw [step_eq_reference _ _ _ _ _ _ _ _ _ _ hg] at hstep
  simp only [referenceStep, hx, bind, Option.bind_some, pure, Option.some.injEq] at hstep
  rw [← hstep]
  change some (rationalLayer net R 4 (bias 4) eps pe a k0 len dmax (prev.cache 4)
    (referencePrefix net R bias eps pe a k0 len dmax prev.cache x 4 (by decide)).hidden).2 = _
  rw [rationalLayer_zeroWO net R bias eps pe a k0 len dmax 4 _ _ hO hb]
  rfl

/-- The same successful step's cache is the rational layerwise cache;
this exposes the current projection at its actual birth grid. -/
theorem step_current_projectedKV {prev : State net N} {next : State net (N+1)} {input : Input d}
    {x : Fin d → ℚ} (hg : OnBirthGrid prev) (hx : input.prepare prev.hidden = some x)
    (hstep : step R bias eps pe a k0 len dmax prev input = some next)
    (j : Fin 5) (h : Fin (net j).headCount) :
    let before := (referencePrefix net R bias eps pe a k0 len dmax prev.cache x j.val j.isLt.le).hidden
    next.cache j h (Fin.last N) =
      roundKV (currentBirth (net := net) R eps pe a k0 len dmax N j)
        (projectKV ((net j).heads h) before) := by
  rw [step_eq_reference _ _ _ _ _ _ _ _ _ _ hg] at hstep
  simp only [referenceStep, hx, bind, Option.bind_some, pure, Option.some.injEq] at hstep
  have hrow := runRow_eq_reference net R bias eps pe a k0 len dmax prev.cache prev.birth x hg
  have hcache := runRow_cache_spec net R bias eps pe a k0 len dmax prev.cache prev.birth x hg hrow j h
  rw [← hstep]
  exact (congrFun hcache (Fin.last N)).trans (writeCache_current _ _ _)

end Terminal

section Compact

open PEGeometricLoadQ PEGeometricNumeric

variable {q m N : Nat}

private abbrev hp (q m : Nat) : 5 ≤ width q m :=
  PEB4FiniteLayout.width_five q m (ruleCount q m)

private abbrev radical (q m : Nat) := PEB4FiniteLayout.root q m (ruleCount q m)

private abbrev control (program : PEFixedMachine.Program q m) :=
  PEB4CompactEOSDriver.initialControl program

private abbrev initSlot (q m : Nat) := PEB4CompactEOSDriver.initSlot q m

private abbrev gain (q m : Nat) := PEFixedBudgets.modelGain (width q m) m

private abbrev initTag (program : PEFixedMachine.Program q m) :=
  initTagQ (layout program) (control program).val (initSlot q m)

private abbrev rightBasis (program : PEFixedMachine.Program q m) := unitQ (layout program).rightStack

def activeIndex (program : PEFixedMachine.Program q m) :
    Fin (compactWeights program 0).headCount :=
  ⟨0, by change 0 < 2; decide⟩

theorem compact_tail_zeroWO (program : PEFixedMachine.Program q m) (j : Fin 4) :
    (compactWeights program j.succ).WO = 0 := by
  rw [compactWeights_tail]
  fin_cases j <;> rfl

/-- The zero-output blocks still run their two normalizations and FFNs. -/
def runStages (program : PEFixedMachine.Program q m) :
    List (LayerWeights (width q m + width q m) × Fin 5) :=
  [(compactWeights program 0, 0), (compactWeights program 1, 1), (compactWeights program 2, 2),
    (compactWeights program 3, 3)]

theorem runStages_eq (program : PEFixedMachine.Program q m) :
    runStages program = targetStages (hp q m) (radical q m) (gain q m) (m : ℚ)
      (initTag program) (rightBasis program) (wiring program).detect (wiring program).select
      ((wiring program).commit (initSlot q m)) 0 1 2 3 := rfl

private theorem firstWO_rational {p : Nat} (hp : 5 ≤ p) (r : Nat) (K m : ℚ) (t0 rs : Fin p → ℚ)
    (out : (h : Fin 2) → Fin (PEFirstLayerWeights.heads hp r h).valueDim → ℚ) :
    rationalAffine (PEFirstLayerWeights.weights hp r K m t0 rs).WO 0
      (concatHeads (PEFirstLayerWeights.weights hp r K m t0 rs).valueDims out) =
    pairQ (observedHalfQ hp (out 0 (digitLane (by omega : 3 ≤ p)))
      (out 0 (bosLane (by omega : 3 ≤ p)))) := by
  let W := PEFirstLayerWeights.weights hp r K m t0 rs
  let v := concatHeads W.valueDims out
  have h := firstWO_observations hp r K m t0 rs (fun j => realVector (out j))
  change affineProjection W.WO 0 (fun i => (v i : ℝ)) = _ at h
  rw [← realVector_rationalAffine] at h
  funext i
  apply (Rat.cast_inj (α := ℝ)).mp
  have hi := congrArg (fun x : RealVector (p+p) => x i) h
  change ((rationalAffine W.WO 0 v i : ℚ) : ℝ) = _
  rw [congrFun (pairQ_cast _) i, observedHalfQ_cast]
  exact hi

set_option maxHeartbeats 2500000 in
/-- The numerical last-FFN entrance uses the frozen standard cache and the
current standard row budgets, including those of the corrected load layer. -/
theorem compact_terminal_eq_generated (program : PEFixedMachine.Program q m)
    (R : Fin 5 → ℚ) (eps : ℚ) (a len dmax : Nat)
    (past : RowCache (compactWeights program) N) (x : Fin (width q m + width q m) → ℚ) (c : ℚ) :
    terminalInput (compactWeights program) R (fun j => LayerBiases.zero (compactWeights program j))
      eps true a 2 len dmax past (shifted x c) =
    generatedCleanupInput (hp q m) (radical q m) (R 0) eps x c a len dmax
      (fun _ => modelEvalConstant (compactWeights program) eps R)
      (fun _ => modelFactors (compactWeights program) eps R) 0 (past 0 (activeIndex program))
      (runStages program) 4 := by
  let net := compactWeights program
  let b (j : Fin 5) := LayerBiases.zero (net j)
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let plan := planAtRow a len (N+1) dmax C M
  let z := shifted x c
  let r := rationalFirstResidual (hp q m) (radical q m) (R 0) x c a len dmax (fun _ => C)
    (fun _ => M) 0 (past 0 (activeIndex program))
  let applyLayer (j : Fin 5) (u : Fin (width q m + width q m) → ℚ) :=
    (rationalLayer net R j (b j) eps true a 2 len dmax (past j) u).2
  have first : applyLayer 0 z = rationalLayerTail (net 0) (b 0) eps (plan 0) false r := by
    let W := PEFirstLayerWeights.weights (hp q m) (radical q m) (gain q m) (m : ℚ)
      (initTag program) (rightBasis program)
    let out (h : Fin 2) : Fin (PEFirstLayerWeights.heads (hp q m) (radical q m) h).valueDim → ℚ :=
      (certifiedProjectedOnline (W.heads h) (R 0) z true a 2 len dmax C M 0 (past 0 h)).2
    change rationalLayerTail W (LayerBiases.zero W) eps (plan 0) false
      (z + rationalAffine W.WO 0 (concatHeads W.valueDims out)) = _
    rw [firstWO_rational (hp q m) (radical q m) (gain q m) (m : ℚ)
      (initTag program) (rightBasis program) out]
    rfl
  have pureTail (j : Fin 4) (hj : j.val < 3) (u : Fin (width q m + width q m) → ℚ) :
      applyLayer j.succ u = rationalLayerTail (net j.succ) (b j.succ) eps (plan j.succ) false u := by
    unfold applyLayer
    rw [rationalLayer_zeroWO net R b eps true a 2 len dmax j.succ _ _
      (compact_tail_zeroWO program j) rfl]
    have h : decide (j.succ.val+1 = 5) = false := by simp; omega
    rw [h]
    rfl
  change normalizeWithPlan (plan 4) false eps (applyLayer 3 (applyLayer 2 (applyLayer 1
    (applyLayer 0 z)))) = _
  rw [first,
    show (3 : Fin 5) = (2 : Fin 4).succ from rfl, pureTail (2 : Fin 4) (by decide),
    show (2 : Fin 5) = (1 : Fin 4).succ from rfl, pureTail (1 : Fin 4) (by decide),
    show (1 : Fin 5) = (0 : Fin 4).succ from rfl, pureTail (0 : Fin 4) (by decide)]
  rfl

end Compact

section CleanupOutput

open A7 I4 I10 J5 PECleanup PEOnlineCleanup PEEOSMargins PERunFeedback
open PERunInductionStep PERunCachedWrite

theorem standardCleanup_ffn (l : Layout p) (K : ℚ) (z : Fin (p+p) → ℚ) :
    ffnResidual ((PEFixedBudgets.cleanupCircuit l).layer K) (LayerBiases.zero _) z =
      PECleanupQ.residualQ l K z := by
  let W := (PEFixedBudgets.cleanupCircuit l).layer K
  have hr := realVector_ffnResidual W (LayerBiases.zero W) z
  rw [PEFixedBudgets.cleanupLayer_residual] at hr
  funext k
  apply (Rat.cast_inj (α := ℝ)).mp
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin (p+p)) => WithLp.ofLp v k) hr).trans
    (congrFun (PECleanupQ.residualQ_cast l K z) k).symm

theorem standardCleanup_tail_eq (l : Layout p) (K eps : ℚ) (r : Fin (p+p) → ℚ)
    (a k0 n i dmax : Nat) (C : Nat → ℚ) (M : Nat → Fin L → ℚ) (j : Fin L) :
    let plan := headWritePlan true (rowPrecision a k0 n i) dmax (C i) (M i) j
    rationalLayerTail ((PEFixedBudgets.cleanupCircuit l).layer K) (LayerBiases.zero _)
        eps plan true r =
      cleanupPERow l K eps (normalizeWithPlan plan false eps r) a k0 n i dmax C M j := by
  dsimp only [rationalLayerTail]
  rw [standardCleanup_ffn]
  rfl

def CleanupOutput {p : Nat} (l : Layout p) (q : Fin p) (x : Fin (p+p) → ℚ) (bits : Nat) : Prop :=
  StoredFields l q (asReal x) ∧ SourceZero x ∧
    PEObservation.readout l x = (if q ∈ l.accepting then x (Fin.castAdd p l.carrier) else 0) ∧
    dist (WithLp.toLp 2 (comparison (asReal x)) : EuclideanSpace ℝ (Fin (p+p)))
      (realVector x) ≤ Real.sqrt (p+p : Nat) * (rowUnit bits : ℝ)

theorem standardCleanup_of_plateaus (l : Layout p) (q : Fin p) (K eps : ℚ)
    (r : Fin (p+p) → ℚ) (a k0 n i dmax : Nat)
    (C : Nat → ℚ) (M : Nat → Fin L → ℚ) (j : Fin L)
    (ha : ¬ kept l l.accept) (hc : ∀ k ∈ l.controls, ¬ kept l k ∧ k ≠ l.accept)
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val) :
    let bits := rowPrecision a k0 n i
    let plan := headWritePlan true bits dmax (C i) (M i) j
    let z := normalizeWithPlan plan false eps r
    let y := rationalLayerTail ((PEFixedBudgets.cleanupCircuit l).layer K)
      (LayerBiases.zero _) eps plan true r
    Plateaus l q (halfDiff (asReal z)) → CleanupOutput l q y bits := by
  dsimp only
  rw [standardCleanup_tail_eq]
  let bits := rowPrecision a k0 n i
  let z := normalizeWithPlan (headWritePlan true bits dmax (C i) (M i) j) false eps r
  let y := cleanupPERow l K eps z a k0 n i dmax C M j
  let s := rowGrid a k0 n i dmax C M
  intro hp
  change Plateaus l q (halfDiff (asReal z)) at hp
  obtain ⟨den, hcast⟩ := cleanupPERow_stored l K eps z a k0 n i dmax C M j
  change asReal y = stored l (K : ℝ) (asReal z) s den at hcast
  have hf : StoredFields l q (asReal y) := by
    rw [hcast]
    refine ⟨fun k hk => hp.stored_control K s den k (hc k hk).1 (hc k hk).2 hk, ?_, ?_⟩
    · exact stored_boolean l K (asReal z) s den l.accept _
        (accept_of_plateau l (halfDiff (asReal z)) q ha hp.positive hp.control)
    · intro k hk hka hkc
      have ho := hp.stored_other (K : ℝ) s den k hk hka hkc
      by_cases hrun : k = l.run <;> simpa [base, hrun] using ho
  refine ⟨hf, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨hpos,hneg⟩ := hp.leading_zero (K : ℝ) s den hlayout k hk
    have hpQ : (y (Fin.castAdd p k) : ℝ) = 0 := (congrFun hcast _).trans hpos
    have hnQ : (y (Fin.natAdd p k) : ℝ) = 0 := (congrFun hcast _).trans hneg
    exact ⟨by exact_mod_cast hpQ, by exact_mod_cast hnQ⟩
  · have he := hf.accept
    change (PEObservation.readout l y : ℝ) =
      if q ∈ l.accepting then (y (Fin.castAdd p l.carrier) : ℝ) else 0 at he
    change PEObservation.readout l y = _
    split_ifs at he ⊢ <;> exact_mod_cast he
  · apply PEFirstBlockError.euclidean_le_of_coordinate_le
    · rw [rowUnit, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
      positivity
    · exact cleanupPERow_comparison_error l K eps z a k0 n i dmax C M j

theorem standardCleanup_of_entry_dist (l : Layout p) (q : Fin p) (K eps : ℚ)
    (r : Fin (p+p) → ℚ) (a k0 n i dmax : Nat)
    (C : Nat → ℚ) (M : Nat → Fin L → ℚ) (j : Fin L)
    (ha : ¬ kept l l.accept) (hc : ∀ k ∈ l.controls, ¬ kept l k ∧ k ≠ l.accept)
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val)
    (ref : V p) (δ : ℝ) (href : Reference l q ref)
    (hδ : δ ≤ ref l.carrier / (32*((l.controls.card : ℝ)+1))) :
    let bits := rowPrecision a k0 n i
    let plan := headWritePlan true bits dmax (C i) (M i) j
    let z := normalizeWithPlan plan false eps r
    let y := rationalLayerTail ((PEFixedBudgets.cleanupCircuit l).layer K)
      (LayerBiases.zero _) eps plan true r
    dist (realVector z) (WithLp.toLp 2 (pair ref)) ≤ δ → CleanupOutput l q y bits := by
  dsimp only
  intro hdist
  apply standardCleanup_of_plateaus l q K eps r a k0 n i dmax C M j ha hc hlayout
  apply plateaus_of_physical_error l q _ ref δ href _ hδ
  intro k
  exact (PiLp.dist_apply_le _ _ k).trans hdist


end CleanupOutput

section ExactTransition

open I4 I10 A7 PERunTailStability

variable {p N : ℕ}

/-- The EOS initialization coefficient drops out on a clean generated row. Both
evaluations read the same old cache and have the same positive B.27 scale. -/
theorem generated_firstTail_load_independent [NeZero p] (hp : 5 ≤ p) (r : ℕ)
    (past : Fin N → KV p p) (v : Fin p → ℝ) (κ shift : ℝ) (eps K m₁ m₂ : ℚ)
    (tag right : Fin p → ℚ) (hclear : ∀ j : Fin p, j.val < 5 → v j = 0)
    (he : 0 < eps) (hK : 0 < K) (hκ : 0 < κ) :
    let z := PERunHeadStability.firstResidual hp r past (WithLp.toLp 2 (κ • pair v)) shift
    exactLayerTail (PEFirstLayerWeights.weights hp r K m₁ tag right) (LayerBiases.zero _) eps z =
      exactLayerTail (PEFirstLayerWeights.weights hp r K m₂ tag right) (LayerBiases.zero _) eps z := by
  obtain ⟨a, ha, houtA, hrecA⟩ := PERunRead.generated_read_frozen hp r past v κ shift eps K m₁
    tag right hclear he hK hκ
  obtain ⟨b, hb, houtB, hrecB⟩ := PERunRead.generated_read_frozen hp r past v κ shift eps K m₂
    tag right hclear he hK hκ
  have hab : a = b := inv_injective ((sq_eq_sq₀ (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le)).mp
    (hrecA.trans hrecB.symm))
  subst b
  exact houtA.trans houtB.symm

/-- The RUN reference entrance uses the actual decoder's read coefficient `mLoad`;
the tape alphabet `m` still determines the target transition and stack radius. -/
theorem exact_transition_cleanup_input_load {m s : ℕ} [NeZero p]
    (hp : 5 ≤ p) (r : ℕ) (hr : 0 < r) (hsq : p = r^2) (past : Fin N → KV p p)
    {l : PECleanup.Layout p} (w : PETargetEOS.Wiring l m s) (tbl : PERunStep.TransitionTable w)
    {init q : Fin p} (ok : PEEOSPhase.PhaseLayout l init) (hq : q ∈ l.controls)
    (left right : PERunStack.Stack m) (x y κ : ℝ) (c eps K mLoad : ℚ) (t0 rs : Fin p → ℚ)
    (hLayout : ∀ j, PECleanup.kept l j ∨ j = l.accept ∨ j ∈ l.controls ∨ j = l.run → 5 ≤ j.val)
    (hOld : ∀ j, PEGeometricNumeric.Good (by omega : 3 ≤ p) (past j).value)
    (hL : |x-PERunStack.encode left| ≤ PERunStep.stackRadius m)
    (hR : |y-PERunStack.encode right| ≤ PERunStep.stackRadius m)
    (he : 0 < eps) (hK : 0 < K) (hκ : 0 < κ) (hκ16 : κ⁻¹^2 ≤ 16)
    (hg : (eps:ℝ)*(2+16*(1+(eps:ℝ))) ≤ (K:ℝ)^2) :
    let v := PERunCommit.runState l q x y
    let next := PERunStep.targetLogical w init v
    let ws := targetLayers hp r K mLoad t0 rs w.detect w.select (w.commit init)
    let z := PERunHeadStability.firstResidual hp r past (WithLp.toLp 2 (κ • pair v)) (c : ℝ)
    ∃ γ : ℝ, 0 < γ ∧ γ⁻¹^2 ≤ halfMoment next + 3*(eps:ℝ) ∧
      exactCleanupInput eps ws z = WithLp.toLp 2 (γ • pair next) := by
  obtain ⟨γ, hγ, hm, hz⟩ := PERunTailStability.exact_transition_cleanup_input hp r hr hsq past w tbl
    ok hq left right x y κ c eps K t0 rs hLayout hOld hL hR he hK hκ hκ16 hg
  refine ⟨γ, hγ, hm, ?_⟩
  have eq := generated_firstTail_load_independent hp r past (PERunCommit.runState l q x y) κ c eps K
    mLoad (PETargetDetect.stackBase m) t0 rs (PERunStep.run_clear q x y hq hLayout) he hK hκ
  dsimp only [exactCleanupInput, targetLayers, PERunTailStability.exactPrefix] at hz ⊢
  rw [eq]
  exact hz


end ExactTransition

section Successor

open A7 PECleanup PEEOSPhase PEEOSMargins PEFirstFeedback PERunCachedWrite PERunFeedback PERunPrecision
open PERunStack PERunWeighted

variable {q m n N : Nat}

noncomputable def standardInputGain (program : PEFixedMachine.Program q m) (eps : ℚ) : ℝ :=
  (exactCleanupGain eps ((runStages program).map Prod.fst) : ℝ) *
    (1 + 2 * Real.sqrt (width q m + width q m : Nat) *
      PERunHeadStability.headGain (by have := hp q m; omega : 3 ≤ width q m) (radical q m) 1)

noncomputable def standardRoundGain (program : PEFixedMachine.Program q m) (eps : ℚ) : ℝ :=
  (exactCleanupGain eps ((runStages program).map Prod.fst) : ℝ) *
    (Real.sqrt (width q m + width q m : Nat) * 2 * (2 + 2*(radical q m : ℝ))) +
      (roundCleanupGain eps ((runStages program).map Prod.fst) : ℝ)

noncomputable def standardDelta (program : PEFixedMachine.Program q m) (eps : ℚ) (a n i : Nat) :=
  cleanupDelta (standardInputGain program eps) (standardRoundGain program eps) (width q m) a n i

noncomputable def standardEta (program : PEFixedMachine.Program q m) (eps : ℚ) (a n i : Nat) (C M : ℚ) :=
  cleanupEta (width q m) a n i C M (gain q m) eps (standardDelta program eps a n i)

/-- One precision coefficient gives the A.7 plateau and output margin
for every row's evaluated work-grid factors. -/
def StandardPrecise (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat) : Prop :=
  ∀ n i (C M : ℚ), 1 ≤ C → 1 ≤ M → ∀ γ : ℝ, 0 < γ → γ⁻¹^2 ≤ 1 + 3*(eps : ℝ) →
    standardDelta program eps a n i ≤ γ / (32 * (((layout program).controls.card : ℝ) + 1)) ∧
      standardEta program eps a n i C M ≤ 1/4

theorem standardPrecise_exists (program : PEFixedMachine.Program q m) (eps : ℚ) (he : 0 < eps) :
    ∃ a₀, ∀ a, a₀ ≤ a → StandardPrecise program eps a := by
  obtain ⟨a₀, ha₀⟩ := cleanup_eta_fixed (standardInputGain program eps) (standardRoundGain program eps)
    (width q m) (layout program).controls.card (gain q m) eps he
  exact ⟨a₀, fun a ha n i C M hC hM γ hγ hγ₂ => ha₀ a n i ha C M hC hM γ hγ hγ₂⟩

private theorem inverse_carrier_bound {κ : ℝ} (hκ : 1/4 ≤ κ) : κ⁻¹^2 ≤ 16 := by
  have hp : 0 < κ := lt_of_lt_of_le (by norm_num) hκ
  have h : κ⁻¹ ≤ 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 4+κ⁻¹ by positivity)]

private theorem accept_separate {p : Nat} {l : Layout p} {init : Fin p}
    (ok : PhaseLayout l init) : ¬ kept l l.accept := by
  rintro (h | h | h)
  · exact (by decide : (3 : Fin 6) ≠ 0) (ok.fixedDistinct h)
  · exact (by decide : (3 : Fin 6) ≠ 1) (ok.fixedDistinct h)
  · exact (by decide : (3 : Fin 6) ≠ 2) (ok.fixedDistinct h)

private theorem controls_separate {p : Nat} {l : Layout p} {init : Fin p}
    (ok : PhaseLayout l init) : ∀ j ∈ l.controls, ¬ kept l j ∧ j ≠ l.accept := by
  intro j hj
  refine ⟨?_, fun h => ok.controlSeparate j hj 3 h⟩
  rintro (h | h | h)
  · exact ok.controlSeparate j hj 0 h
  · exact ok.controlSeparate j hj 1 h
  · exact ok.controlSeparate j hj 2 h

private theorem reference_smul {p : Nat} {l : Layout p} {q : Fin p} {v : V p}
    (h : Reference l q v) (κ : ℝ) (hκ : 0 < κ) : Reference l q (κ • v) where
  active := h.active
  positive := mul_pos hκ h.positive
  control j hj := by
    simp only [Pi.smul_apply, smul_eq_mul, h.control j hj]
    split_ifs <;> simp
  other j hk ha hj := by
    simp only [Pi.smul_apply, smul_eq_mul, h.other j hk ha hj]
    ring

/-- The output of the standard row is the rational cleanup write on the
terminal input and the current standard write plan. -/
theorem standardStep_write (program : PEFixedMachine.Program q m) (R : Fin 5 → ℚ)
    (eps : ℚ) (a n dmax : Nat) {prev : State (compactWeights program) N}
    {next : State (compactWeights program) (N+1)} {input : Input (width q m + width q m)}
    {x : Fin (width q m + width q m) → ℚ} (hg : OnBirthGrid prev)
    (hx : input.prepare prev.hidden = some x)
    (hs : step R (fun j => LayerBiases.zero (compactWeights program j)) eps true a 2 n dmax
      prev input = some next) :
    let C := modelEvalConstant (compactWeights program) eps R
    let M := modelFactors (compactWeights program) eps R
    let z := terminalInput (compactWeights program) R
      (fun j => LayerBiases.zero (compactWeights program j)) eps true a 2 n dmax prev.cache x
    next.hidden = some (runWrite (layout program) (gain q m) eps z a n (N+1) dmax
      (fun _ => C) (fun _ => M) 4) := by
  have hh := step_hidden_terminal (compactWeights program) R
    (fun j => LayerBiases.zero (compactWeights program j)) eps true a 2 n dmax hg hx hs
    (compact_tail_zeroWO program (3 : Fin 4)) rfl
  let W := (PEFixedBudgets.cleanupCircuit (layout program)).layer (gain q m)
  let C := modelEvalConstant (compactWeights program) eps R
  let M := modelFactors (compactWeights program) eps R
  let plan := headWritePlan true (rowPrecision a 2 n (N+1)) dmax C M (4 : Fin 5)
  let z := terminalInput (compactWeights program) R
      (fun j => LayerBiases.zero (compactWeights program j)) eps true a 2 n dmax prev.cache x
  change next.hidden = some (normalizeWithPlan plan true eps (ffnResidual W (LayerBiases.zero W) z)) at hh
  rw [standardCleanup_ffn] at hh
  exact hh

/-- The active head appends the actual current input projection, retaining
all older entries in their original order. -/
theorem standardStep_activeCache (program : PEFixedMachine.Program q m) (R : Fin 5 → ℚ)
    (eps : ℚ) (a n dmax : Nat) {prev : State (compactWeights program) N}
    {next : State (compactWeights program) (N+1)} {input : Input (width q m + width q m)}
    (x : Fin (width q m + width q m) → ℚ) (c : ℚ) (hg : OnBirthGrid prev)
    (hx : input.prepare prev.hidden = some (PEGeometricNumeric.shifted x c))
    (hs : step R (fun j => LayerBiases.zero (compactWeights program j)) eps true a 2 n dmax
      prev input = some next) :
    next.cache 0 (activeIndex program) =
      (PEGeometricNumeric.firstHead (by have := hp q m; omega) (radical q m) (R 0) x c a n dmax
        (fun _ => modelEvalConstant (compactWeights program) eps R)
        (fun _ => modelFactors (compactWeights program) eps R) 0 (prev.cache 0 (activeIndex program))).1 := by
  have hbirth := step_current_projectedKV (compactWeights program) R
    (fun j => LayerBiases.zero (compactWeights program j)) eps true a 2 n dmax hg hx hs
    0 (activeIndex program)
  have hkeep := (step_cache_spec R (fun j => LayerBiases.zero (compactWeights program j)) eps
    true a 2 n dmax hg hs).1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hbirth.trans (writeCache_current _ _ _).symm
  · exact (hkeep 0 (activeIndex program) j).1.trans (writeCache_old _ _ _ _).symm

set_option maxHeartbeats 4000000 in
/-- An actual generated row implements the selected source transition and
charges the error of the comparison with the same numerical cache. -/
theorem standardRun_step (program : PEFixedMachine.Program q m) (R : Fin 5 → ℚ)
    (a n : Nat) (q₀ : {k : Fin (width q m) // k ∈ (layout program).controls})
    (left right : Stack m) (x : Fin (width q m + width q m) → ℚ) (c : ℚ)
    {prev : State (compactWeights program) N} {next : State (compactWeights program) (N+1)}
    (hg : OnBirthGrid prev) (hx : prev.hidden = some x) (hR : ∀ j, 0 ≤ R j)
    (hprecision : StandardPrecise program 1 a)
    (hs : Stored (PEB4CompactEOSDriver.modelAt program a) n N q₀.val x)
    (hcache : PERunCachedWrite.Valid (by have := hp q m; omega : 3 ≤ width q m)
      (prev.cache 0 (activeIndex program)))
    (hnearL : |ratio (layout program) x (layout program).leftStack - encode left| ≤ PERunStep.stackRadius m)
    (hnearR : |ratio (layout program) x (layout program).rightStack - encode right| ≤ PERunStep.stackRadius m)
    (hstep : step R (fun j => LayerBiases.zero (compactWeights program j)) 1 true a 2 n
      (width q m + width q m) prev (.feedback c) = some next) :
    let l := layout program
    let r := (PEB4CompactRuleWiring.table program).step q₀ left right
    let η := standardEta program 1 a n (N+1) (modelEvalConstant (compactWeights program) 1 R)
      (modelFactors (compactWeights program) 1 R 4)
    ∃ y, next.hidden = some y ∧ Stored (PEB4CompactEOSDriver.modelAt program a) n (N+1) r.1.val y ∧
      PERunCachedWrite.Valid (by have := hp q m; omega : 3 ≤ width q m)
        (next.cache 0 (activeIndex program)) ∧
      maxError r.2.1 r.2.2 (ratio l y l.leftStack) (ratio l y l.rightStack) ≤
        maxError left right (ratio l x l.leftStack) (ratio l x l.rightStack) +
          (PETargetDetect.stackBase m : ℝ)^(max left.length right.length+2) * (8*η) := by
  let l := layout program
  let w := wiring program
  let tbl := PEB4CompactRuleWiring.table program
  have hv := PEB4CompactEOSDriver.model_valid program
  let net := compactWeights program
  let b (j : Fin 5) := LayerBiases.zero (net j)
  let width₂ := width q m + width q m
  let C := modelEvalConstant net 1 R
  let M := modelFactors net 1 R
  let κ := positive (asReal x) l.carrier
  let u := ratio l x l.leftStack
  let v := ratio l x l.rightStack
  let clean := PERunCommit.runState l q₀.val u v
  let past : Fin N → KV (width q m) (width q m) := prev.cache 0 (activeIndex program)
  let rule := w.rules (tbl.branch q₀ (top left) (top right))
  let B : ℝ := PETargetDetect.stackBase m
  let left' := PETargetCommit.candidate B w.blank rule 1 u v false
  let right' := PETargetCommit.candidate B w.blank rule 1 u v true
  let refState := PERunCommit.runState l rule.nextControl left' right'
  let z := terminalInput net R b 1 true a 2 n width₂ prev.cache (PEGeometricNumeric.shifted x c)
  let y := runWrite l (gain q m) 1 z a n (N+1) width₂ (fun _ => C) (fun _ => M) 4
  let δ := standardDelta program 1 a n (N+1)
  have hwidth := hp q m
  have : NeZero (width q m) := ⟨by omega⟩
  have hC : 1 ≤ C := modelEvalConstant_ge_one net 1 R
  have hM (j : Fin 5) : 1 ≤ M j :=
    (by norm_num : (1 : ℚ) ≤ 3).trans ((net j).factorM_ge_three 1 (R j) (by norm_num) (hR j))
  have hκ : 0 < κ := lt_of_lt_of_le (by norm_num) hs.carrier
  have hcomp : comparison (asReal x) = κ • pair clean :=
    hs.fields.comparison_eq_runState hv.phase q₀.property hκ
  have hbranch : PERunStep.targetLogical w (initSlot q m) clean = refState :=
    (PERunStep.logical_run_near w tbl hv.phase q₀.property (encode left) (encode right) u v
      (top left) (top right) (encode_legal left) (encode_legal right) (encode_bounds left)
      (encode_bounds right) hnearL hnearR).1
  have hleft : |left'| ≤ 1 :=
    PERunStep.selected_candidate_abs_le_one w tbl q₀ left right u v false hnearL hnearR
  have hright : |right'| ≤ 1 :=
    PERunStep.selected_candidate_abs_le_one w tbl q₀ left right u v true hnearL hnearR
  have hmem : rule.nextControl ∈ l.controls := tbl.next_mem _
  have hmoment : halfMoment refState ≤ 1 :=
    PETargetTail.halfMoment_le_one _ (PERunStep.run_state_bounds hv.phase hmem _ _ hleft hright)
  have he : 0 < (1 : ℚ) := by norm_num
  have hstart := exact_transition_cleanup_input_load (hp q m) (radical q m) hv.radical hv.square past
    w tbl hv.phase q₀.property left right u v κ c 1 (gain q m) (m : ℚ) (initTag program)
    (rightBasis program) hv.reserved (fun j => (hcache j).1) hnearL hnearR
    he hv.gain hκ (inverse_carrier_bound hs.carrier) hv.gainBound
  have hstages := (congrArg (List.map Prod.fst) (runStages_eq program)).trans
    (targetStages_weights (hp q m) (radical q m) (gain q m) (m : ℚ) (initTag program)
      (rightBasis program) w.detect w.select (w.commit (initSlot q m)) (0 : Fin 5) 1 2 3)
  dsimp only at hstart
  rw [← hstages, hbranch, ← hcomp] at hstart
  obtain ⟨γ, hγ, hγinv, hexact⟩ := hstart
  have hnum := generatedCleanupInput_error (hp q m) (radical q m) (R 0) 1 x
    (WithLp.toLp 2 (comparison (asReal x))) c a n width₂ (fun _ => C) (fun _ => M)
    0 past (runStages program) 4 hv.radical hv.square he le_rfl hC hM (hR 0)
    (fun j => (hcache j).2) (hs.zeros.digit_eq (by omega)) (hs.zeros.bos_eq (by omega))
    (hs.zeros.comparison_halfDiff (PEGeometricNumeric.digitSlot (by omega))
      (by norm_num [PEGeometricNumeric.digitSlot]))
    (hs.zeros.comparison_halfDiff (PEGeometricNumeric.bosSlot (by omega))
      (by norm_num [PEGeometricNumeric.bosSlot]))
  dsimp only at hnum
  rw [hexact] at hnum
  have hz := compact_terminal_eq_generated program R 1 a n width₂ prev.cache x c
  change z = _ at hz
  rw [← hz] at hnum
  let ref : V (width q m) := γ • refState
  have hpair : pair ref = γ • pair refState := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [ref, pair, Fin.append_left, Pi.smul_apply]
    · simp only [ref, pair, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_neg]
  have hdist : dist (realVector z) (WithLp.toLp 2 (pair ref) : RealVector width₂) ≤ δ := by
    rw [hpair]
    exact entrance_error_le (standardInputGain program 1) (standardRoundGain program 1) _ _
      (width q m) a n (N+1) dist_nonneg
      (by
        have h := hs.paired
        change _ ≤ Real.sqrt (width q m + width q m : Nat) * rowErrorUnit a n N at h
        simpa only [Nat.add_sub_cancel, dist_comm] using h) hnum
  have hcoord (j : Fin width₂) : |(z j : ℝ) - pair ref j| ≤ δ := by
    have h := (PiLp.dist_apply_le (realVector z) (WithLp.toLp 2 (pair ref) : RealVector width₂) j).trans hdist
    simpa only [Real.dist_eq, realVector, PiLp.toLp_apply] using h
  obtain ⟨hH, hL, hR', _, hA⟩ := PERunCommit.runState_fields hv.phase hmem left' right'
  change refState l.carrier = 1 at hH
  change refState l.leftStack = left' at hL
  change refState l.rightStack = right' at hR'
  have hRefH : ref l.carrier = γ := by change γ * refState l.carrier = γ; rw [hH, mul_one]
  have href := reference_smul (PERunCommit.runState_reference hv.phase hmem left' right') γ hγ
  have hrefl : ref l.leftStack = ref l.carrier * left' := by
    rw [hRefH]
    change γ * refState l.leftStack = _
    rw [hL]
  have hrefr : ref l.rightStack = ref l.carrier * right' := by
    rw [hRefH]
    change γ * refState l.rightStack = _
    rw [hR']
  have hrefa : ref l.accept = if rule.nextControl ∈ l.accepting then ref l.carrier else 0 := by
    rw [hRefH]
    change γ * refState l.accept = _
    rw [show refState l.accept = PERunCommit.acceptValue l rule.nextControl from hA,
      PERunCommit.acceptValue]
    split_ifs <;> simp
  obtain ⟨hδ, hη⟩ := hprecision n (N+1) C (M 4) hC (hM 4) γ hγ
    (hγinv.trans (add_le_add hmoment le_rfl))
  change δ ≤ _ at hδ
  rw [← hRefH] at hδ
  obtain ⟨_, _, hκStar⟩ := PERunWriteScale.cleanupScale_margin refState l.carrier
    ((1 : ℚ) : ℝ) (gain q m) γ (by exact_mod_cast he) (by exact_mod_cast hv.gain)
    hγ hγinv hmoment hH hv.gainBound
  obtain ⟨hf, hzero⟩ := runWrite_fields l rule.nextControl (gain q m) 1 z a n (N+1) width₂
    (fun _ => C) (fun _ => M) 4 ref δ href (accept_separate hv.phase) (controls_separate hv.phase)
    hv.reserved hδ hcoord
  obtain ⟨hc, hl, hr⟩ := runWrite_ratios l rule.nextControl (gain q m) 1 z a n (N+1) width₂
    (fun _ => C) (fun _ => M) 4 ref δ left' right' le_rfl he (zero_lt_one.trans_le hC)
    (fun j => zero_lt_one.trans_le (hM j)) href (accept_separate hv.phase) hrefa hrefl hrefr
    hleft hright hδ hcoord hκStar hη
  have hprep : (Input.feedback c).prepare prev.hidden = some (PEGeometricNumeric.shifted x c) := by
    rw [hx]
    rfl
  have hy : next.hidden = some y := standardStep_write program R 1 a n width₂ hg hprep hstep
  have hactive := standardStep_activeCache program R 1 a n width₂ x c hg hprep hstep
  have hnewCache : PERunCachedWrite.Valid (by omega : 3 ≤ width q m)
      (next.cache 0 (activeIndex program)) := by
    have birth := firstHead_birth (by omega : 3 ≤ width q m) (radical q m) (R 0) x c a n width₂
      (fun _ => C) (fun _ => M) 0 past hs.zeros hcache
    rw [hactive]
    exact birth.valid
  refine ⟨y, hy, ⟨hf, hc, hzero, ?_⟩, hnewCache, ?_⟩
  · exact runWrite_comparison_error l (gain q m) 1 z a n (N+1) width₂ (fun _ => C) (fun _ => M) 4
  · exact selected_branch_max_injection w tbl q₀ left right u v (ratio l y l.leftStack)
      (ratio l y l.rightStack) (8 * standardEta program 1 a n (N+1) C (M 4))
      (max left.length right.length) (le_max_left _ _) (le_max_right _ _) hl hr

end Successor

end CoconutDecember.PET1StandardRun

namespace CoconutDecember.PET1StandardRun

section EOSHandoff

open I4 I10 J5 A7 PECleanup PEEOSPhase PEEOSMargins PEFirstFeedback
open PEB4CompactRuleWiring PEB4StandardEOSHandoff PEJ5KVOnline PEJ5KVSavedError
open PEJ6OnlineTrajectoryError PEJ6StandardOnlineTrajectory PEJ6QuadraticWindowGain
open PERunInductionStep PERunFeedback PERunCachedWrite

variable {q m n : Nat}

private theorem compact_first_token (program : PEFixedMachine.Program q m) (a : Nat)
    (word : Fin n → Bool) : ∃ tok, (compactStandardModel program a word).rows 0 = some tok := by
  have hm := compactMode_prompt program a word (0 : Fin (n+2))
  change standardMode (compactStandardModel program a word) 0 = _ at hm
  cases h : (compactStandardModel program a word).rows 0 with
  | none => simp only [standardMode, h] at hm; cases hm
  | some tok => exact ⟨tok, rfl⟩

theorem compact_run_hasHidden (program : PEFixedMachine.Program q m) (a : Nat)
    (word : Fin n → Bool) (t : Nat) :
    ∃ s x, runCompactStandard program a word (t+1) = some s ∧ s.hidden = some x := by
  let model := compactStandardModel program a word
  let p := compactStandardProgram program a word
  let inputs := fun k => numericInput (p.mode k) (p.offset k)
  obtain ⟨tok, h⟩ := compact_first_token program a word
  change model.rows 0 = some tok at h
  have hraw : inputs 0 = .raw (fun k => model.embedding tok k + p.offset 0) := by
    change numericInput (standardMode model 0) (p.offset 0) = _
    simp only [standardMode, h, numericInput]
  exact runOnline_has_hidden (compactWeights program) p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
    inputs hraw t

private def eosPlateauGuard (program : PEFixedMachine.Program q m) : Nat :=
  guardBits (16 * (((layout program).controls.card : ℚ)+1))

/-- Fixed extra bits for the actual EOS work-grid cleanup entrance. -/
def eosCleanupFloor (program : PEFixedMachine.Program q m) : Nat :=
  compactPrecisionFloor program + eosPlateauGuard program

theorem compactEOSError_plateau (program : PEFixedMachine.Program q m) (a : Nat)
    (word : Fin n → Bool) (ha : eosCleanupFloor program ≤ a) :
    compactEOSError program a word ≤ 1/(128 * (((layout program).controls.card : ℝ)+1)) := by
  let model := compactStandardModel program a word
  let baseline := standardBaseline model (compactBase m)
  let C := max 2 ⌈windowCoefficient (compactWeights program) model.eps baseline⌉₊
  let K := windowGain (compactWeights program) model.eps baseline (n+2)
  let s := eosPlateauGuard program
  change C + 6 + stackRadiusGuard m + s ≤ a at ha
  have hbound : compactEOSError program a word ≤ 1/(8*2^(s*(n+1))) :=
    quadratic_gain_eos_precision C K n a s (by omega)
      (windowGain_le_quadratic (compactWeights program) model.eps baseline (n+2))
  have hs : 16 * (((layout program).controls.card : ℝ)+1) ≤ (2 : ℝ)^s := by
    unfold s eosPlateauGuard
    exact_mod_cast guardBits_spec (16 * (((layout program).controls.card : ℚ)+1))
  have hpow : (2 : ℝ)^s ≤ (2 : ℝ)^(s*(n+1)) :=
    pow_le_pow_right₀ (by norm_num) (by rw [Nat.mul_succ]; omega)
  exact hbound.trans (one_div_le_one_div_of_le (by positivity) (by linarith [hs.trans hpow]))

end EOSHandoff

end CoconutDecember.PET1StandardRun

namespace CoconutDecember.PET1StandardRun

open I4 I10 J5 PEGeometricNumeric PEGeometricPrefix PEB4StandardEOSHandoff
open PEJ5KVOnline PEJ5KVRow PEJ5KVSavedError PEJ6OnlineTrajectoryError PEJ6StandardOnlineTrajectory
open PEB4CompactRuleWiring

variable {p n q m t : ℕ}

theorem roundedRaw_good_norm (hp : 3 ≤ p) (r bits : ℕ) (m c : ℚ) (token : PEBirthRange.Birth)
    (hm : 2 ≤ m) :
    let v := (roundKV bits (projectKV (weights hp r) (shifted (rawEmbedding hp m token) c))).value
    Good hp v ∧ ‖realVector v‖ ≤ 1 := by
  let v : Fin p → ℚ := (roundKV bits (projectKV (weights hp r) (shifted (rawEmbedding hp m token) c))).value
  have hv : Good hp v := roundKV_good hp bits _ (by
    unfold Good
    exact (rawValue_ideal hp r m c token).symm ▸
      (PEBirthRange.ideal_good (by exact_mod_cast hm) token))
  refine ⟨hv, ?_⟩
  let d := digitLane hp
  let b := bosLane hp
  obtain ⟨hd0,hb0,hs⟩ := hv
  change 0 ≤ (v d : ℝ) at hd0
  change 0 ≤ (v b : ℝ) at hb0
  change (v d : ℝ) + (v b : ℝ) ≤ 1 at hs
  have hdb : d ≠ b := by intro h; have h' := congrArg Fin.val h; simp [d,b,digitLane,bosLane] at h'
  have hcoord (i : Fin p) : |(v i : ℝ)| =
      (if i = d then (v d : ℝ) else 0) + (if i = b then (v b : ℝ) else 0) := by
    by_cases hi : i = d
    · subst i; simp [hdb, abs_of_nonneg hd0]
    · by_cases hj : i = b
      · subst i; simp [hdb.symm, abs_of_nonneg hb0]
      · have hz : v i = 0 := by
          change J1.roundDown bits ((projectKV (weights hp r) (shifted (rawEmbedding hp m token) c)).value i) = 0
          rw [projectValue_halfDiff, if_neg hi, if_neg hj, J1.roundDown_zero]
        simp [hi,hj,hz]
  apply (norm_cast_le_biasBound v).trans
  rw [biasBound, Rat.cast_sum]
  simp only [Rat.cast_abs, hcoord, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hs

private def active (program : PEFixedMachine.Program q m) : Fin (compactWeights program 0).headCount :=
  ⟨0, by change 0 < 2; decide⟩

/-- Every standard prompt slot contains its own bounded projected and rounded raw value. -/
theorem compactPrompt_value_range (program : PEFixedMachine.Program q m) (a : ℕ) (word : Fin n → Bool)
    (hm : 2 ≤ m) (ht : t ≤ n+2) {out : State (compactWeights program) t}
    (hrun : runCompactStandard program a word t = some out) (k : Fin t) :
    let hp : 3 ≤ width q m := Nat.le_trans (by decide : 3 ≤ 5) (PEB4FiniteLayout.width_five q m (PEFixedRuleKeys.ruleCount q m))
    let v := (out.cache 0 (active program) k).value
    Good hp v ∧ ‖realVector v‖ ≤ 1 := by
  let net := compactWeights program
  let P := compactStandardProgram program a word
  let inputs := fun i => numericInput (P.mode i) (P.offset i)
  let hp : 3 ≤ width q m := Nat.le_trans (by decide : 3 ≤ 5) (PEB4FiniteLayout.width_five q m (PEFixedRuleKeys.ruleCount q m))
  let radical := PEB4FiniteLayout.root q m (PEFixedRuleKeys.ruleCount q m)
  induction t with
  | zero => exact Fin.elim0 k
  | succ t ih =>
    change (runOnline net P.radii P.bias P.eps P.pe P.a P.k0 P.len P.dmax inputs t).bind
      (fun prev => step (P.radii t) P.bias P.eps P.pe P.a P.k0 P.len P.dmax prev (inputs t)) = some out at hrun
    cases hprev : runOnline net P.radii P.bias P.eps P.pe P.a P.k0 P.len P.dmax inputs t with
    | none => simp [hprev] at hrun
    | some prev =>
      rw [hprev, Option.bind_some] at hrun
      have hg := runOnline_onGrid net P.radii P.bias P.eps P.pe P.a P.k0 P.len P.dmax inputs t hprev
      have keep := (step_cache_spec (P.radii t) P.bias P.eps P.pe P.a P.k0 P.len P.dmax hg hrun).1
      refine Fin.lastCases ?_ (fun j => ?_) k
      · let idx : Fin (n+2) := ⟨t, by omega⟩
        let token := PEGeometricReference.prompt word idx
        let x := shifted (rawEmbedding hp (m : ℚ) token) (P.offset t)
        have hinput : (inputs t).prepare prev.hidden = some x := by
          change (numericInput (standardMode (compactStandardModel program a word) idx.val) (P.offset t)).prepare _ = _
          rw [compactMode_prompt]
          rfl
        rw [step_eq_reference _ _ _ _ _ _ _ _ _ _ hg] at hrun
        simp only [referenceStep, hinput, bind, Option.bind_some, pure, Option.some.injEq] at hrun
        subst out
        let row := referencePrefix net (P.radii t) P.bias P.eps P.pe P.a P.k0 P.len P.dmax prev.cache x 5 le_rfl
        have hrec := runRow_cache_spec net (P.radii t) P.bias P.eps P.pe P.a P.k0 P.len P.dmax prev.cache
          prev.birth x hg (runRow_eq_reference _ _ _ _ _ _ _ _ _ _ _ _ hg) (0 : Fin 5) (active program)
        change row.cache 0 (active program) = writeCache _ _ _ at hrec
        change Good hp (row.cache 0 (active program) (Fin.last t)).value ∧
          ‖realVector (row.cache 0 (active program) (Fin.last t)).value‖ ≤ 1
        rw [hrec, writeCache_current]
        exact roundedRaw_good_norm hp radical _ (m : ℚ) (P.offset t) token (by exact_mod_cast hm)
      · rw [(keep (0 : Fin 5) (active program) j).1]
        exact ih (by omega) hprev j


end CoconutDecember.PET1StandardRun

namespace CoconutDecember.PET1StandardRun

open I4 I10 J5 PEJ5KVRow PEJ5KVOnline PEJ6OnlineTrajectoryError

theorem referencePrefix_local_error {d L N : Nat} [NeZero d] {net : Fin L → LayerWeights d}
    (p : Program net) (num : State net N) (ideal : RealState net N) (x : Fin d → ℚ) (y : RealVector d)
    (hrad : RowRadii p N num ideal x y) (heps : 0 < p.eps) (hmax : d ≤ p.dmax)
    (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ p.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ p.dmax) (t : Nat) (ht : t ≤ L) :
    let R := p.radii N
    let A := fun j => (net j).factorA p.eps (R j)
    let ξ := layerCompareBudget p.pe (rowPrecision p.a p.k0 p.len (N+1)) (modelEvalConstant net p.eps R)
    dist (realVector (referencePrefix net R p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      num.cache x t ht).hidden) (exactPrefix net p.bias p.eps num.cache (realVector x) t ht) ≤
        (layerScale A t : ℝ) * (ξ : ℝ) := by
  let R := p.radii N
  let A := fun j => (net j).factorA p.eps (R j)
  let X (i : Fin (L+1)) := (referencePrefix net R p.bias p.eps p.pe p.a p.k0 p.len p.dmax
    num.cache x i.val (Nat.le_of_lt_succ i.isLt)).hidden
  let Y (i : Fin (L+1)) := exactPrefix net p.bias p.eps num.cache (realVector x) i.val (Nat.le_of_lt_succ i.isLt)
  let err (i : Fin (L+1)) := dist (realVector (X i)) (Y i)
  let ξ := layerCompareBudget p.pe (rowPrecision p.a p.k0 p.len (N+1)) (modelEvalConstant net p.eps R)
  have hR (j : Fin L) : 0 ≤ R j := by exact_mod_cast (norm_nonneg _).trans (hrad.localExact j)
  have hs (j : Fin L) : err j.succ ≤ (A j : ℝ) * err j.castSucc + (ξ : ℝ) := by
    have h := rationalLayer_step_hidden_error net R j (p.bias j) p.eps p.pe p.a p.k0 p.len p.dmax
      (num.cache j) (X j.castSucc) (Y j.castSucc) heps hR hmax (hwidth j) (hkmax j)
      (hvmax j) (hrad.numeric j) (hrad.localExact j) (hrad.key j) (hrad.value j)
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right
      ((net j).analyticA_le_factorA p.eps (R j) heps.le (hR j) (hwidth j)) dist_nonneg) le_rfl)
  exact hidden_error A err ξ (fun j => (net j).factorA_nonneg _ _ heps.le (hR j))
    (dist_self _) hs ⟨t, Nat.lt_succ_of_le ht⟩

theorem terminalInput_dist {d N : Nat} [NeZero d] {net : Fin 5 → LayerWeights d}
    (p : Program net) (num : State net N) (ideal : RealState net N) (x : Fin d → ℚ) (y : RealVector d)
    (hrad : RowRadii p N num ideal x y) (heps : 0 < p.eps) (hmax : d ≤ p.dmax)
    (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ p.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ p.dmax)
    {E T : ℝ} (hE : 0 ≤ E) (hET : E ≤ T) (hin : dist (realVector x) y ≤ T)
    (hcache : CacheClose E num.cache ideal.cache) :
    let R := p.radii N
    let bits := rowPrecision p.a p.k0 p.len (N+1)
    let C := modelEvalConstant net p.eps R
    let A := fun j => (net j).factorA p.eps (R j)
    let plan := headWritePlan p.pe bits p.dmax C (modelFactors net p.eps R) 4
    let z := terminalInput net R p.bias p.eps p.pe p.a p.k0 p.len p.dmax num.cache x
    let zref := exactNormalize p.eps (realPrefix net p.bias p.eps ideal.cache y 4 (by decide)).hidden
    dist (realVector z) zref ≤ (plan.2 : ℝ) + ((layerScale A 4 : ℝ) *
      (layerCompareBudget p.pe bits C : ℝ) + prefixGain net p.eps R 4 (by decide) * T) / Real.sqrt p.eps := by
  dsimp only
  let R := p.radii N
  let X := (referencePrefix net R p.bias p.eps p.pe p.a p.k0 p.len p.dmax num.cache x 4 (by decide)).hidden
  let Y := (realPrefix net p.bias p.eps ideal.cache y 4 (by decide)).hidden
  have hR (j : Fin 5) : 0 ≤ R j := by exact_mod_cast (norm_nonneg _).trans (hrad.localExact j)
  have hl := referencePrefix_local_error p num ideal x y hrad heps hmax hwidth hkmax hvmax 4 (by decide)
  have hr := exactPrefix_real_dist_le R p.bias p.eps num.cache ideal.cache (realVector x) y
    hE hET hin hcache heps hwidth hrad.localExact hrad.idealHidden hrad.key hrad.value hrad.idealValue 4 (by decide)
  have hτ := normalizeWithPlan_error p.pe p.a p.k0 p.len (N+1) p.dmax (modelEvalConstant net p.eps R)
    (modelFactors net p.eps R) 4 false p.eps X hmax heps
    (zero_lt_one.trans_le (modelEvalConstant_ge_one _ _ _)) (modelFactors_pos net p.eps R heps.le hR)
  have heps' : (0 : ℝ) < p.eps := by exact_mod_cast heps
  refine (dist_triangle _ (exactNormalize p.eps (realVector X)) _).trans (add_le_add hτ ?_)
  exact (exactNormalize_dist_le _ heps' (realVector X) Y).trans
    (div_le_div_of_nonneg_right ((dist_triangle _ _ _).trans (add_le_add hl hr)) (Real.sqrt_nonneg _))


end CoconutDecember.PET1StandardRun

namespace CoconutDecember.PET1StandardRun

open I4 I10 J5 PEJ5KVRow PEJ5KVOnline PEJ6OnlineTrajectoryError

private theorem unitEps_realFactor_ge_one {d : Nat} (W : LayerWeights d) (R : ℚ) :
    1 ≤ W.realFactorA 1 R := by
  unfold LayerWeights.realFactorA analyticA
  apply one_le_mul_of_one_le_of_one_le
  · have h : (1 : ℚ) ≤ twoNormGain 1 (matrixBound W.W1) (matrixBound W.W2) := by
      simp only [twoNormGain, residualGain, div_one, le_add_iff_nonneg_right]
      exact mul_nonneg (matrixBound_nonneg _) (matrixBound_nonneg _)
    exact_mod_cast h
  · exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast matrixBound_nonneg W.WO) (Real.sqrt_nonneg _))

theorem terminal_unit_constants {d : Nat} (net : Fin 5 → LayerWeights d) (R : Fin 5 → ℚ)
    (hR : ∀ j, 0 ≤ R j) (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (pe : Bool) (bits dmax : Nat) (K : ℝ) (hK : 0 ≤ K) (fit : GainFits net 1 R K) :
    let C := modelEvalConstant net 1 R
    let A := fun j => (net j).factorA 1 (R j)
    let ξ := layerCompareBudget pe bits C
    let plan := headWritePlan pe bits dmax C (modelFactors net 1 R) 4
    (plan.2 : ℝ) + (layerScale A 4 : ℝ) * (ξ : ℝ) ≤
      (if pe then (rowUnit bits : ℝ)/2 else (rowUnit bits : ℝ)) ∧
      prefixGain net 1 R 4 (by decide) ≤ K := by
  let A := fun j => (net j).factorA 1 (R j)
  let C := modelEvalConstant net 1 R
  let η : ℚ := if pe then rowUnit bits / 2 else rowUnit bits
  have hη : 0 ≤ η := by cases pe <;> dsimp [η, rowUnit] <;> positivity
  have hC₁ : 1 ≤ C := modelEvalConstant_ge_one _ _ _
  have hC : 0 < C := zero_lt_one.trans_le hC₁
  have hξ : 0 ≤ η/C := div_nonneg hη hC.le
  have hW := unitEps_realFactor_ge_one (net 4) (R 4)
  have hA : 1 ≤ A 4 := by
    have hh := hW.trans ((net 4).analyticA_le_factorA 1 (R 4) zero_le_one (hR 4) (hwidth 4))
    exact_mod_cast hh
  have hb : layerScale A 5 ≤ C := final_le_evalConstant _ _ _
  have hls : layerScale A 4 + 1 ≤ C := by
    by_cases hs : 0 ≤ layerScale A 4
    · have hr : layerScale A 5 = A 4 * layerScale A 4 + 1 := layerScale_next A (4 : Fin 5)
      rw [hr] at hb
      exact (add_le_add (le_mul_of_one_le_left hs hA) (le_rfl : (1 : ℚ) ≤ 1)).trans hb
    · linarith only [lt_of_not_ge hs, hC₁]
  constructor
  · have hm : 1 ≤ modelFactors net 1 R 4 :=
      (by norm_num : (1 : ℚ) ≤ 3).trans ((net 4).factorM_ge_three 1 _ zero_le_one (hR 4))
    have ht : (headWritePlan pe bits dmax C (modelFactors net 1 R) 4).2 ≤ η/C := by
      rw [headWritePlan_budget]
      exact div_le_self hξ hm
    have hq : (headWritePlan pe bits dmax C (modelFactors net 1 R) 4).2 + layerScale A 4*(η/C) ≤ η := calc
      _ ≤ (layerScale A 4+1)*(η/C) := by linarith only [ht]
      _ ≤ C*(η/C) := mul_le_mul_of_nonneg_right hls hξ
      _ = η := by field_simp
    have hh := (Rat.cast_le (K := ℝ)).mpr hq
    cases pe <;> simpa only [η, A, C, layerCompareBudget, Bool.false_eq_true, if_false, if_true,
      Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hh
  · let P := prefixGain net 1 R 4 (by decide)
    by_cases hP : 0 ≤ P
    · have hg := fit.hidden
      change (net 4).realFactorA 1 (R 4)*P + layerCacheGain (net 4) 1 (R 4) ≤ K at hg
      exact ((le_mul_of_one_le_left hP hW).trans (le_add_of_nonneg_right
        (layerCacheGain_nonneg (net 4) 1 _ zero_le_one (hR 4) (hwidth 4)))).trans hg
    · exact (le_of_not_ge hP).trans hK


theorem terminalInput_step_charge {d N : Nat} [NeZero d] {net : Fin 5 → LayerWeights d}
    (p : Program net) (num : State net N) (ideal : RealState net N) (x : Fin d → ℚ) (y : RealVector d)
    (hrad : RowRadii p N num ideal x y) (heps : p.eps = 1) (hmax : d ≤ p.dmax)
    (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ p.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ p.dmax)
    {E K : ℝ} (hE : 0 ≤ E) (hK : 0 ≤ K) (hclose : RecordClose E num ideal)
    (hfit : GainFits net p.eps (p.radii N) K)
    (hx : (numericInput (p.mode N) (p.offset N)).prepare num.hidden = some x)
    (hy : idealInput (p.mode N) (p.exactOffset N) ideal.hidden = some y) :
    let z := terminalInput net (p.radii N) p.bias p.eps p.pe p.a p.k0 p.len p.dmax num.cache x
    dist (realVector z) (exactNormalize p.eps (realPrefix net p.bias p.eps ideal.cache y 4 (by decide)).hidden)
      ≤ K*E + localCharge p K N := by
  obtain ⟨y', hy', hin⟩ := prepare_inputs_close (p.mode N) (p.offset N) (p.exactOffset N)
    E num.hidden ideal.hidden hE hclose.1 hx
  obtain rfl := Option.some.inj (hy'.symm.trans hy)
  let R := p.radii N
  let bits := rowPrecision p.a p.k0 p.len (N+1)
  let C := modelEvalConstant net p.eps R
  let A := fun j => (net j).factorA p.eps (R j)
  let T := E + positionError p N
  have hET : E ≤ T := le_add_of_nonneg_right (norm_nonneg _)
  have hR (j : Fin 5) : 0 ≤ R j := by exact_mod_cast (norm_nonneg _).trans (hrad.localExact j)
  have hpos : 0 < p.eps := heps ▸ zero_lt_one
  have hd := terminalInput_dist p num ideal x y' hrad hpos hmax hwidth hkmax hvmax hE hET hin hclose.2
  dsimp only at hd ⊢
  rw [show Real.sqrt (p.eps : ℝ) = 1 by rw [heps]; norm_num, div_one] at hd
  have hg := terminal_unit_constants net R hR hwidth p.pe bits p.dmax K hK (heps ▸ hfit)
  have hpart : ((headWritePlan p.pe bits p.dmax C (modelFactors net p.eps R) 4).2 : ℝ) +
      (layerScale A 4 : ℝ) * (layerCompareBudget p.pe bits C : ℝ) ≤ rowTolerance p N := by
    simpa only [C, A, heps, rowTolerance, bits] using hg.1
  have hprefix : prefixGain net p.eps R 4 (by decide) ≤ K := by simpa only [heps] using hg.2
  refine hd.trans ?_
  change _ + (_ + prefixGain net p.eps R 4 _ * T) ≤ _
  rw [← add_assoc]
  refine (add_le_add hpart (mul_le_mul_of_nonneg_right hprefix (hE.trans hET))).trans_eq ?_
  dsimp only [T, localCharge]
  ring


end CoconutDecember.PET1StandardRun

namespace CoconutDecember.PET1StandardRun

open PEB4StandardEOSHandoff PEB4CompactRuleWiring PEJ5KVOnline
open PEJ6OnlineTrajectoryError PEJ6StandardOnlineTrajectory
open PERunInductionStep PERunWeighted
open scoped BigOperators

variable {q m n : ℕ}

abbrev runConfig (P : PEFixedMachine.Program q m) (hm : 2 ≤ m) (word : Fin n → Bool) :=
  referenceAt (table P) (PEB4CompactEOSDriver.initialControl P) [] (PERunStack.inputStack hm word)

abbrev RunVec (q m : ℕ) := Fin (width q m + width q m) → ℚ
abbrev RunState (P : PEFixedMachine.Program q m) (n t : ℕ) := State (compactWeights P) (n+2+t)

noncomputable def runStackError (P : PEFixedMachine.Program q m) (hm : 2 ≤ m) (word : Fin n → Bool)
    (t : ℕ) (x : RunVec q m) : ℝ :=
  let cfg := runConfig P hm word t
  maxError cfg.2.1 cfg.2.2 (ratio (layout P) x (layout P).leftStack) (ratio (layout P) x (layout P).rightStack)

abbrev RunStored (P : PEFixedMachine.Program q m) (a : ℕ) (hm : 2 ≤ m) (word : Fin n → Bool)
    (t : ℕ) (x : RunVec q m) :=
  Stored (PEB4CompactEOSDriver.modelAt P a) n (n+2+t) (runConfig P hm word t).1.val x

noncomputable def runCharge (C : ℝ) (m a n t : ℕ) : ℝ :=
  C * ((PETargetDetect.stackBase m : ℝ)^(n+2*(t+1)+2) *
    (PERunPrecision.rowErrorUnit a n (n+2+t) + PERunPrecision.rowErrorUnit a n (n+2+t+1)))

theorem uniform_runCharge (m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ a₀ : ℕ, ∀ a n t, a₀ ≤ a →
      (∑ j ∈ Finset.range t, runCharge C m a n j) ≤ PERunStep.stackRadius m / 2 := by
  have hB : 1 ≤ (PETargetDetect.stackBase m : ℝ) := by
    unfold PETargetDetect.stackBase
    linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨a₀, h⟩ := PERunSum.run_weighted_sum_small (PETargetDetect.stackBase m) C
    (PERunStep.stackRadius m / 2) hB hC (half_pos (PERunStep.stackRadius_pos m))
  exact ⟨a₀, fun a n t ha => by simpa only [runCharge, Finset.mul_sum] using h a n (n+2) t ha le_rfl⟩

def feedbackAdvance (P : PEFixedMachine.Program q m) (a : ℕ) (word : Fin n → Bool)
    (t : ℕ) (s : RunState P n t) : Option (RunState P n (t+1)) :=
  let model := compactStandardModel P a word
  PEJ5KVOnline.step (standardRadius model (compactBase m) (n+2+t)) model.bias model.eps true
    model.a model.k0 model.len model.dmax s
    (.feedback (standardOffset model (compactBase m) (PEFixedBudgets.base_gt_one m) (n+2+t)))

theorem feedbackAdvance_run (P : PEFixedMachine.Program q m) (a : ℕ) (word : Fin n → Bool)
    {t : ℕ} {s : RunState P n t} (hr : runCompactStandard P a word (n+2+t) = some s) :
    runCompactStandard P a word (n+2+(t+1)) = feedbackAdvance P a word t s := by
  let p := compactStandardProgram P a word
  let inputs := fun k => numericInput (p.mode k) (p.offset k)
  change (runCompactStandard P a word (n+2+t)).bind (fun prev =>
    PEJ5KVOnline.step (p.radii (n+2+t)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax prev (inputs (n+2+t))) = _
  have hi : inputs (n+2+t) = .feedback (p.offset (n+2+t)) := by
    change numericInput (standardMode (compactStandardModel P a word) (n+2+t)) _ = _
    rw [compactMode_feedback P a word (by omega)]
    rfl
  rw [hr, Option.bind_some, hi]
  rfl

theorem compactPrefix_grid (P : PEFixedMachine.Program q m) (a : ℕ) (word : Fin n → Bool)
    {i : ℕ} {s : State (compactWeights P) i} (hr : runCompactStandard P a word i = some s) :
    OnBirthGrid s := by
  let p := compactStandardProgram P a word
  exact runOnline_onGrid (compactWeights P) p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
    (fun k => numericInput (p.mode k) (p.offset k)) i hr

theorem feedbackAdvance_cache (P : PEFixedMachine.Program q m) (a : ℕ) (word : Fin n → Bool)
    {t : ℕ} {s : RunState P n t} {next : RunState P n (t+1)}
    (hg : OnBirthGrid s) (hs : feedbackAdvance P a word t s = some next) :
    (∀ j h i, next.cache j h i.castSucc = s.cache j h i ∧ next.birth j h i.castSucc = s.birth j h i) ∧
      OnBirthGrid next := by
  let p := compactStandardProgram P a word
  have hx := step_cache_spec (p.radii (n+2+t)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax hg hs
  exact ⟨hx.1, hx.2.2⟩

/-- B.4 supplies the initial weighted half-budget. The physical cleanup seed only
has to establish its stored fields and its active cache values at the actual EOS. -/
theorem compact_run_seed (P : PEFixedMachine.Program q m) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) (ha : compactPrecisionFloor P ≤ a) (Good : (t : ℕ) → RunState P n t → Prop)
    (seed : ∀ (s : RunState P n 0) (x : RunVec q m), runCompactStandard P a word (n+2) = some s →
      s.hidden = some x → RunStored P a hm word 0 x ∧ Good 0 s) :
    ∃ (s : RunState P n 0) (x : RunVec q m), runCompactStandard P a word (n+2) = some s ∧
      s.hidden = some x ∧ RunStored P a hm word 0 x ∧ Good 0 s ∧
      runStackError P hm word 0 x ≤ PERunStep.stackRadius m / 2 := by
  obtain ⟨s, _, _, x, hs, _, _, _, hx, _, he, _⟩ := compactStandard_eos_handoff P a word hm ha
  have seed' := seed s x hs hx
  exact ⟨s, x, hs, hx, seed'.1, seed'.2, he⟩

/-- One transition consumes the complete frozen state, and the hypothesis only has a
local weighted increment. The K.2 sum pays for all later increments. -/
theorem standard_run_prefix (P : PEFixedMachine.Program q m) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) (C : ℝ) (Good : (t : ℕ) → RunState P n t → Prop)
    (budget : ∀ t, (∑ j ∈ Finset.range t, runCharge C m a n j) ≤ PERunStep.stackRadius m / 2)
    (base : ∃ (s : RunState P n 0) (x : RunVec q m), runCompactStandard P a word (n+2) = some s ∧
      s.hidden = some x ∧ RunStored P a hm word 0 x ∧ Good 0 s ∧
      runStackError P hm word 0 x ≤ PERunStep.stackRadius m / 2)
    (advance : ∀ t (s : RunState P n t) (x : RunVec q m), runCompactStandard P a word (n+2+t) = some s →
      s.hidden = some x → RunStored P a hm word t x → Good t s → OnBirthGrid s →
      runStackError P hm word t x ≤ PERunStep.stackRadius m →
      ∃ (next : RunState P n (t+1)) (y : RunVec q m), feedbackAdvance P a word t s = some next ∧
        next.hidden = some y ∧ RunStored P a hm word (t+1) y ∧ Good (t+1) next ∧
        runStackError P hm word (t+1) y ≤ runStackError P hm word t x + runCharge C m a n t) :
    ∀ t, ∃ (s : RunState P n t) (x : RunVec q m), runCompactStandard P a word (n+2+t) = some s ∧
      s.hidden = some x ∧ RunStored P a hm word t x ∧ Good t s ∧ OnBirthGrid s ∧
      runStackError P hm word t x ≤ PERunStep.stackRadius m / 2 + ∑ j ∈ Finset.range t, runCharge C m a n j := by
  intro t
  induction t with
  | zero =>
    obtain ⟨s, x, hr, hx, hstore, hg, he⟩ := base
    exact ⟨s, x, hr, hx, hstore, hg, compactPrefix_grid P a word hr, by simpa using he⟩
  | succ t ih =>
    obtain ⟨s, x, hr, hx, hstore, hg, hgrid, he⟩ := ih
    have hrad := budget t
    obtain ⟨v, y, hs, hy, hnext, hg', he'⟩ := advance t s x hr hx hstore hg hgrid (by linarith)
    refine ⟨v, y, (feedbackAdvance_run P a word hr).trans hs, hy, hnext, hg',
      (feedbackAdvance_cache P a word hgrid hs).2, ?_⟩
    rw [Finset.sum_range_succ]
    linarith

theorem runStored_threshold (P : PEFixedMachine.Program q m) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) {t : ℕ} {x : RunVec q m} (hs : RunStored P a hm word t x)
    (high : ℚ) (hpos : 0 < high) (hmax : high ≤ 1/4) :
    high ≤ PEObservation.readout (layout P) x ↔ (runConfig P hm word t).1.val ∈ (layout P).accepting := by
  apply PEObservation.reachesThreshold_iff _ _ _ high hpos
  · have hc := hs.carrier
    change (1/4 : ℝ) ≤ (x (Fin.castAdd _ (layout P).carrier) : ℝ) at hc
    apply hmax.trans
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hc
  · have ha := hs.fields.accept
    change (x (Fin.castAdd _ (layout P).accept) : ℝ) = if (runConfig P hm word t).1.val ∈ (layout P).accepting
      then (x (Fin.castAdd _ (layout P).carrier) : ℝ) else 0 at ha
    unfold PEObservation.readout
    split at ha <;> rename_i h <;> simp only [h, if_true, if_false] <;> exact_mod_cast ha

/-- Check the current complete hidden, then advance the same cached state once on a miss. -/
def scanStandard (P : PEFixedMachine.Program q m) (a : ℕ) (word : Fin n → Bool) (high : ℚ) :
    (fuel t : ℕ) → RunState P n t → Option ℕ
  | 0, t, s => s.hidden.bind fun x => if high ≤ PEObservation.readout (layout P) x then some t else none
  | k+1, t, s => s.hidden.bind fun x => if high ≤ PEObservation.readout (layout P) x then some t
      else (feedbackAdvance P a word t s).bind (scanStandard P a word high k (t+1))

def standardFirstAccepted (P : PEFixedMachine.Program q m) (a : ℕ) (word : Fin n → Bool)
    (H : ℕ) (high : ℚ) : Option ℕ :=
  (runCompactStandard P a word (n+2)).bind (scanStandard P a word high H 0)

theorem scanStandard_some (P : PEFixedMachine.Program q m) (a : ℕ) (hm : 2 ≤ m) (word : Fin n → Bool)
    (rows : ∀ t, ∃ (s : RunState P n t) (x : RunVec q m), runCompactStandard P a word (n+2+t) = some s ∧
      s.hidden = some x ∧ RunStored P a hm word t x)
    (high : ℚ) (hpos : 0 < high) (hmax : high ≤ 1/4) (fuel t hit : ℕ) (s : RunState P n t)
    (hr : runCompactStandard P a word (n+2+t) = some s) :
    let A := fun j => (runConfig P hm word j).1.val ∈ (layout P).accepting
    scanStandard P a word high fuel t s = some hit ↔
      t ≤ hit ∧ hit ≤ t+fuel ∧ A hit ∧ ∀ j, t ≤ j → j < hit → ¬ A j := by
  let A := fun j => (runConfig P hm word j).1.val ∈ (layout P).accepting
  change _ ↔ t ≤ hit ∧ hit ≤ t+fuel ∧ A hit ∧ ∀ j, t ≤ j → j < hit → ¬ A j
  induction fuel generalizing t with
  | zero =>
    obtain ⟨v, x, hv, hx, store⟩ := rows t
    have same := Option.some.inj (hv.symm.trans hr)
    subst v
    have test : high ≤ PEObservation.readout (layout P) x ↔ A t := runStored_threshold P a hm word store high hpos hmax
    simp only [scanStandard, hx, Option.bind_some, test, Nat.add_zero]
    by_cases h : A t
    · rw [if_pos h, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl, le_rfl, h, fun j hj hj' => by omega⟩
      · rintro ⟨lo, hi, _⟩
        omega
    · rw [if_neg h]
      constructor
      · intro e
        cases e
      · rintro ⟨lo, hi, ah, _⟩
        have eq : hit = t := by omega
        exact (h (eq ▸ ah)).elim
  | succ k ih =>
    obtain ⟨v, x, hv, hx, store⟩ := rows t
    have same := Option.some.inj (hv.symm.trans hr)
    subst v
    have test : high ≤ PEObservation.readout (layout P) x ↔ A t := runStored_threshold P a hm word store high hpos hmax
    simp only [scanStandard, hx, Option.bind_some, test]
    by_cases h : A t
    · rw [if_pos h, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl, by omega, h, fun j hj hj' => by omega⟩
      · rintro ⟨lo, _, _, before⟩
        by_contra ne
        exact before t le_rfl (by omega) h
    · obtain ⟨next, _, hn, _⟩ := rows (t+1)
      have hs := (feedbackAdvance_run P a word hr).symm.trans hn
      rw [if_neg h, hs, Option.bind_some, ih (t+1) next hn]
      constructor
      · rintro ⟨lo, hi, ah, before⟩
        refine ⟨by omega, by omega, ah, fun j hj hj' => ?_⟩
        by_cases eq : j = t
        · exact eq ▸ h
        · exact before j (by omega) hj'
      · rintro ⟨lo, hi, ah, before⟩
        have ne : hit ≠ t := fun e => h (e ▸ ah)
        exact ⟨by omega, by omega, ah, fun j hj => before j (by omega)⟩

theorem standardFirstAccepted_some (P : PEFixedMachine.Program q m) (a : ℕ) (hm : 2 ≤ m) (word : Fin n → Bool)
    (rows : ∀ t, ∃ (s : RunState P n t) (x : RunVec q m), runCompactStandard P a word (n+2+t) = some s ∧
      s.hidden = some x ∧ RunStored P a hm word t x)
    (high : ℚ) (hpos : 0 < high) (hmax : high ≤ 1/4) (H hit : ℕ) :
    let A := fun t => (runConfig P hm word t).1.val ∈ (layout P).accepting
    standardFirstAccepted P a word H high = some hit ↔ hit ≤ H ∧ A hit ∧ ∀ j < hit, ¬ A j := by
  obtain ⟨s, _, hs, _⟩ := rows 0
  change runCompactStandard P a word (n+2) = some s at hs
  simpa [standardFirstAccepted, hs] using scanStandard_some P a hm word rows high hpos hmax H 0 hit s hs

theorem standardFirstAccepted_none (P : PEFixedMachine.Program q m) (a : ℕ) (hm : 2 ≤ m) (word : Fin n → Bool)
    (rows : ∀ t, ∃ (s : RunState P n t) (x : RunVec q m), runCompactStandard P a word (n+2+t) = some s ∧
      s.hidden = some x ∧ RunStored P a hm word t x)
    (high : ℚ) (hpos : 0 < high) (hmax : high ≤ 1/4) (H : ℕ) :
    standardFirstAccepted P a word H high = none ↔
      ∀ j ≤ H, (runConfig P hm word j).1.val ∉ (layout P).accepting := by
  classical
  let A := fun j => (runConfig P hm word j).1.val ∈ (layout P).accepting
  have spec := standardFirstAccepted_some P a hm word rows high hpos hmax H
  constructor
  · intro h j hj ha
    have existsA : ∃ i, A i := ⟨j, ha⟩
    have first := (spec (Nat.find existsA)).2
      ⟨(Nat.find_min' existsA ha).trans hj, Nat.find_spec existsA, fun _ hj' => Nat.find_min existsA hj'⟩
    rw [h] at first
    contradiction
  · intro noneThrough
    cases he : standardFirstAccepted P a word H high with
    | none => rfl
    | some j =>
      obtain ⟨hj, hhit, _⟩ := (spec j).1 he
      exact (noneThrough j hj hhit).elim


end CoconutDecember.PET1StandardRun


namespace CoconutDecember.PET1StandardRun

open PEB4CompactRuleWiring PERunInductionStep PERunWeighted PERunStack

variable {q m n : ℕ}

noncomputable def compactCandidate (P : PEFixedMachine.Program q m) (hm : 2 ≤ m)
    (word : Fin n → Bool) (t : ℕ) (x : RunVec q m) (side : Bool) : ℝ :=
  let cfg := runConfig P hm word t
  let idx := (table P).branch cfg.1 (top cfg.2.1) (top cfg.2.2)
  PETargetCommit.candidate (PETargetDetect.stackBase m : ℝ) (wiring P).blank ((wiring P).rules idx) 1
    (ratio (layout P) x (layout P).leftStack) (ratio (layout P) x (layout P).rightStack) side

/-- The numerical layer only has to bound each ratio write relative to its selected
affine candidate. K.1 transports both previous errors with coefficient one. -/
theorem compact_write_charge (P : PEFixedMachine.Program q m) (hm : 2 ≤ m) (word : Fin n → Bool)
    (a t : ℕ) (C defect : ℝ) (x y : RunVec q m)
    (left : |ratio (layout P) y (layout P).leftStack - compactCandidate P hm word t x false| ≤ defect)
    (right : |ratio (layout P) y (layout P).rightStack - compactCandidate P hm word t x true| ≤ defect)
    (charge : defect ≤ C * (PERunPrecision.rowErrorUnit a n (n+2+t) +
      PERunPrecision.rowErrorUnit a n (n+2+t+1))) :
    runStackError P hm word (t+1) y ≤ runStackError P hm word t x + runCharge C m a n t := by
  let cfg := runConfig P hm word t
  have lens := reference_lengths_le (table P) (PEB4CompactEOSDriver.initialControl P) []
    (inputStack hm word) n (Nat.zero_le _) (by simp [inputStack]) t
  change cfg.2.1.length ≤ n + 2*t ∧ cfg.2.2.length ≤ n + 2*t at lens
  have h := selected_branch_max_injection (wiring P) (table P) cfg.1 cfg.2.1 cfg.2.2
    (ratio (layout P) x (layout P).leftStack) (ratio (layout P) x (layout P).rightStack)
    (ratio (layout P) y (layout P).leftStack) (ratio (layout P) y (layout P).rightStack)
    defect (n+2*(t+1)) (by omega) (by omega) left right
  change runStackError P hm word (t+1) y ≤ runStackError P hm word t x +
    (PETargetDetect.stackBase m : ℝ)^(n+2*(t+1)+2) * defect at h
  refine h.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left charge (pow_nonneg (PETargetDetect.stackBase_pos m).le _)
    _ = _ := by unfold runCharge; ring


theorem standardFirstAccepted_machine {Q Γ : Type*} [DecidableEq Γ] {k : ℕ}
    (M : PEFixedMachine.Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k) (a : ℕ)
    (word : Fin n → Bool) (high : ℚ) (hpos : 0 < high) (hmax : high ≤ 1/4) (H hit : ℕ) :
    let P := M.compileWith eQ eΓ
    (∀ t, ∃ (s : RunState P n t) (x : RunVec q (k+2)), PEB4StandardEOSHandoff.runCompactStandard P a word (n+2+t) = some s ∧
      s.hidden = some x ∧ RunStored P a (by omega) word t x) →
    (standardFirstAccepted P a word H high = some hit ↔ hit ≤ H ∧
      (M.run (M.start word) hit).state ∈ M.accepting ∧ ∀ j < hit, (M.run (M.start word) j).state ∉ M.accepting) := by
  dsimp only
  intro rows
  have href (j : ℕ) := PEB4CompactEOSDriver.reference_accepting_iff M eQ eΓ word j
  dsimp only at href
  simpa only [runConfig, href] using standardFirstAccepted_some (M.compileWith eQ eΓ) a
    (by omega) word rows high hpos hmax H hit


end CoconutDecember.PET1StandardRun

namespace CoconutDecember.PET1StandardRun.EOSSeed

open I4 I10 PldrLlm PEJ6OnlineTrajectoryError PEB4StandardEOSHandoff
open PEB4CompactRuleWiring PEFixedRuleKeys PEBirthRange
open A7 PECleanup PEEOSPhase PETargetGroup PETargetTail PETargetEOS PEEOSReferenceLoad PEGeometricNumeric
open scoped BigOperators

variable {q m n : Nat}
private abbrev halfWidth (q m : Nat) := width q m
private abbrev hp (q m : Nat) : 5 ≤ halfWidth q m :=
  PEB4FiniteLayout.width_five q m (ruleCount q m)
private abbrev radical (q m : Nat) := PEB4FiniteLayout.root q m (ruleCount q m)
private def primaryHead (program : PEFixedMachine.Program q m) :
    Fin (compactWeights program 0).headCount :=
  ⟨0, by change 0 < 2; decide⟩

section FirstLayer

open PEGeometricLoadQ

private theorem firstLayer_eos_readBlock {p : Nat} (hp : 5 ≤ p) (r : Nat)
    (hr : 0 < r) (hsquare : p = r^2) (l : Layout p) (q0 init : Fin p) (K m : ℚ)
    (B : ℝ) (word : Fin n → Bool)
    (past : RealLayerCache (PEFirstLayerWeights.weights hp r K m (initTagQ l q0 init)
      (unitQ l.rightStack)) (n+1))
    (hcache : past (show Fin _ from (0 : Fin 2)) = fun k : Fin (n+1) =>
      canonicalKV (by omega : 3 ≤ p) r m B k.val
      (PEGeometricReference.prompt word k.castSucc)) :
    let obs := PEGeometricReference.observations m B word
    realLayerHidden (PEFirstLayerWeights.weights hp r K m (initTagQ l q0 init) (unitQ l.rightStack))
      (LayerBiases.zero _) 1 past
      (WithLp.toLp 2 (PEGeometricReference.physicalInput (by omega : 3 ≤ p) m B (n+1) .eos)) =
    WithLp.toLp 2 (readBlock hp l q0 init 1 K m (PEGeometricReference.offset B (n+1)) obs.1 obs.2) := by
  let W := PEFirstLayerWeights.weights hp r K m (initTagQ l q0 init) (unitQ l.rightStack)
  let x := WithLp.toLp 2 (PEGeometricReference.physicalInput (by omega : 3 ≤ p) m B (n+1) .eos)
  let obs := PEGeometricReference.observations m B word
  let out (h : Fin 2) : RealVector (PEFirstLayerWeights.heads hp r h).valueDim :=
    realHead (PEFirstLayerWeights.heads hp r h) (past h) x
  have lane (i : Fin p) : out 0 i =
      if i = digitLane (by omega : 3 ≤ p) then obs.1 else
      if i = bosLane (by omega : 3 ≤ p) then obs.2 else 0 := by
    change realHead (PEGeometricNumeric.weights (by omega : 3 ≤ p) r) (past (0 : Fin 2)) x i = _
    rw [hcache]
    exact realHead_eos_lanes _ r hr hsquare m B word i
  have sep : digitLane (by omega : 3 ≤ p) ≠ bosLane (by omega : 3 ≤ p) := by
    intro h
    have hv := congrArg Fin.val h
    simp [digitLane, bosLane] at hv
  have hn : out 0 (digitLane (by omega : 3 ≤ p)) = obs.1 := by
    have h := lane (digitLane (by omega : 3 ≤ p))
    simp only [if_true] at h
    exact h
  have hb : out 0 (bosLane (by omega : 3 ≤ p)) = obs.2 := by
    have h := lane (bosLane (by omega : 3 ≤ p))
    simp only [if_neg (Ne.symm sep), if_true] at h
    exact h
  have hres : x + WithLp.toLp 2 (pair (PEBirthRange.observations (obsNSlot hp) (obsBSlot hp)
      obs.1 obs.2)) = WithLp.toLp 2
      (fun i => pair (eosHalf hp obs.1 obs.2) i + PEGeometricReference.offset B (n+1)) := by
    ext i
    let obsHalf := PEBirthRange.observations (obsNSlot hp) (obsBSlot hp) obs.1 obs.2
    have hh : PEGeometricReference.rawHalf (by omega : 3 ≤ p) m .eos + obsHalf =
        eosHalf hp obs.1 obs.2 := rfl
    change (pair (PEGeometricReference.rawHalf (by omega : 3 ≤ p) m .eos) i +
      PEGeometricReference.offset B (n+1)) + pair obsHalf i =
      pair (eosHalf hp obs.1 obs.2) i + PEGeometricReference.offset B (n+1)
    rw [← hh]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [pair, Fin.append_left, Fin.append_right, Pi.add_apply] <;> ring
  dsimp only
  change exactLayerTail W (LayerBiases.zero _) 1
    (x + affineProjection W.WO 0 (concatHeads W.valueDims (fun h => WithLp.ofLp (out h)))) = _
  rw [firstWO_observations hp r K m (initTagQ l q0 init) (unitQ l.rightStack) out, hn, hb, hres,
    exactLayerTail, PEFirstLayerWeights.exactFfnResidual_eq, initTagQ_cast, unitQ_cast]
  rfl

end FirstLayer

private theorem compactBase_real (m : Nat) : (compactBase m : ℝ) = PETargetDetect.stackBase m := by
  simp [compactBase, PEFixedBudgets.base, PETargetDetect.stackBase]

private theorem compact_ideal_firstLayer (program : PEFixedMachine.Program q m) (a : Nat)
    (word : Fin n → Bool) {prev : RealState (compactWeights program) (n+1)}
    (hprev : idealRun (compactStandardProgram program a word) (n+1) = some prev) :
    let obs := PEGeometricReference.observations m (PETargetDetect.stackBase m) word
    realLayerHidden (compactWeights program 0) (LayerBiases.zero _) 1 (prev.cache 0)
      (promptExactInput (q := q) (m := m) word (Fin.last (n+1))) =
      WithLp.toLp 2 (readBlock (hp q m) (layout program) (PEB4CompactEOSDriver.initialControl program).val
        (PEB4CompactEOSDriver.initSlot q m) 1 (PEFixedBudgets.modelGain (halfWidth q m) m)
        m (PEGeometricReference.offset (PETargetDetect.stackBase m) (n+1)) obs.1 obs.2) := by
  have hrad : 0 < radical q m := by unfold radical PEB4FiniteLayout.root; omega
  have hsq : halfWidth q m = radical q m ^ 2 := rfl
  have hc : prev.cache 0 (primaryHead program) = fun k =>
      canonicalKV (p := halfWidth q m) (by have := hp q m; omega)
        (radical q m) m (PETargetDetect.stackBase m)
        k.val (PEGeometricReference.prompt word k.castSucc) := by
    funext k
    have h := idealPrompt_active_cache program a word (by omega : n+1 ≤ n+2) hprev k
    change prev.cache 0 (primaryHead program) k =
      realProjectKV _ (WithLp.toLp 2 (PEGeometricReference.physicalInput _ m (compactBase m : ℝ)
        k.val (PEGeometricReference.prompt word k.castSucc))) at h
    rw [compactBase_real] at h
    exact h
  have hx : promptExactInput (q := q) (m := m) word (Fin.last (n+1)) = WithLp.toLp 2
      (PEGeometricReference.physicalInput (p := halfWidth q m) (by have := hp q m; omega) m
        (PETargetDetect.stackBase m) (n+1) .eos) := by
    unfold promptExactInput
    rw [PEGeometricEOSRun.last_is_eos, compactBase_real, Fin.val_last]
  dsimp only
  rw [hx]
  have hm' := firstLayer_eos_readBlock (hp q m) (radical q m) hrad hsq (layout program)
    (PEB4CompactEOSDriver.initialControl program).val (PEB4CompactEOSDriver.initSlot q m)
    (PEFixedBudgets.modelGain (halfWidth q m) m) (m : ℚ) (PETargetDetect.stackBase m) word (prev.cache 0)
    (by
      simp only [Rat.cast_natCast]
      exact hc)
  simp only [Rat.cast_natCast] at hm'
  exact hm'

private abbrev compactPhase (program : PEFixedMachine.Program q m) :
    PhaseLayout (layout program) (PEB4CompactEOSDriver.initSlot q m) :=
  PEB4FiniteLayout.phaseLayout (Equiv.refl (Fin q)) program.accepting

private theorem compact_tail_zeroWO (program : PEFixedMachine.Program q m) (j : Fin 4) :
    (compactWeights program j.succ).WO = 0 := by
  rw [compactWeights_tail]
  fin_cases j <;> rfl

/-- After the third target block, one normalization produces the paired RUN vector at the
entrance to the cleaning FFN. Its scale still carries the B.3 inverse-square bound. -/
private theorem readBlock_entrance {p m s : Nat} (hp : 5 ≤ p) {l : Layout p}
    (w : Wiring l m s) {init q : Fin p} (ok : PhaseLayout l init) (hq : q ∈ l.controls)
    (hm : 2 ≤ m) (input : Fin n → Bool) :
    let B : ℝ := PETargetDetect.stackBase m
    let K : ℚ := PEEOSScaleBudget.fixedGain p 1 (PETargetDetect.stackBase m)
    let obs := PEGeometricReference.observations m B input
    let read := readBlock hp l q init 1 K m (PEGeometricReference.offset B (n+1)) obs.1 obs.2
    let committed := layers w.detect w.select (w.commit init) K 1 (WithLp.toLp 2 read)
    let v := phaseState l q l.run (PEGeometricReference.stackEncoding B input)
    ∃ γ : ℝ, 0 < γ ∧ γ⁻¹^2 ≤ halfMoment v + 3 ∧
      exactNormalize 1 committed = WithLp.toLp 2 (γ • pair v) := by
  let B : ℚ := PETargetDetect.stackBase m
  let K : ℚ := PEEOSScaleBudget.fixedGain p 1 B
  let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) input
  let v := phaseState l q l.run S
  have : NeZero p := ⟨by omega⟩
  have hBR : (B : ℝ) = PETargetDetect.stackBase m := by simp [B, PETargetDetect.stackBase]
  have hB : (3 : ℚ) ≤ B := by
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    dsimp [B, PETargetDetect.stackBase]
    linarith
  have hBR3 : (3 : ℝ) ≤ PETargetDetect.stackBase m := hBR ▸ (by exact_mod_cast hB : (3 : ℝ) ≤ B)
  have hK : 0 < K := by dsimp only [K]; exact_mod_cast PEEOSScaleBudget.fixedGain_pos p 1 B
  obtain ⟨hInit, hRun⟩ := PERunEOSBase.eos_required_slots ok hq
  have hload := PEEOSScaleBudget.fixedGain_loading_condition p 1 B (by linarith)
  change _ ≤ (PEEOSScaleBudget.fixedGain p 1 B : ℝ)^2 * _ at hload
  rw [hBR] at hload
  obtain ⟨hread, hκ, hκ₂⟩ := PEEOSScaleBudget.prompt_reference_load_margin hp l q init input
    m (PETargetDetect.stackBase m) 1 K (by exact_mod_cast hm) hBR3 (by norm_num)
    (by exact_mod_cast hK) hInit (by simpa only [K, Rat.cast_natCast, Rat.cast_one] using hload)
  dsimp only
  rw [hread]
  obtain ⟨hg, hge⟩ := PEEOSScaleBudget.fixedGain_pure_conditions p 1 B (by norm_num)
  obtain ⟨hL,h₀,h₁,h₂,h₃⟩ := logical_eos w ok hq hm input hInit hRun
  obtain ⟨κ₃, hp₃, hb₃, hy₃⟩ := layers_on_pair w.detect w.select (w.commit init) K 1
    (phaseState l q init S) _ (by norm_num) hK hκ hκ₂ (halfMoment_le_one _ h₀)
    (halfMoment_le_one _ h₁) (halfMoment_le_one _ h₂) (halfMoment_le_one _ h₃)
    (by simpa only [K, Rat.cast_natCast] using hg) (by simpa only [K, Rat.cast_natCast] using hge)
  change (w.commit init).logical (w.select.logical (w.detect.logical (phaseState l q init S))) = v at hL
  rw [hL] at hy₃
  have hnormalized := congrArg (exactNormalize 1) hy₃
  let γ := scale 1 1 κ₃ (halfMoment v)
  have hv : 0 ≤ halfMoment v := by unfold halfMoment; positivity
  have hγ : 0 < γ := by unfold γ scale; positivity
  have hrec := invSq_scale 1 1 κ₃ (halfMoment v) (by norm_num) zero_lt_one hp₃ hv
  change γ⁻¹^2 = _ at hrec
  refine ⟨γ, hγ, ?_, hnormalized.trans (congrArg (WithLp.toLp 2) (paired_layerNorm v 1 1 κ₃))⟩
  rw [hrec]
  simp only [one_pow, div_one, one_mul]
  linarith only [hb₃]

set_option maxHeartbeats 3000000 in
theorem compact_ideal_terminal_seed (program : PEFixedMachine.Program q m) (a : Nat)
    (word : Fin n → Bool) (hm : 2 ≤ m) {prev : RealState (compactWeights program) (n+1)}
    (hprev : idealRun (compactStandardProgram program a word) (n+1) = some prev) :
    let P := compactStandardProgram program a word
    let x := promptExactInput (q := q) (m := m) word (Fin.last (n+1))
    let v := phaseState (layout program) (PEB4CompactEOSDriver.initialControl program).val (layout program).run
      (PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) word)
    ∃ γ : ℝ, 0 < γ ∧ γ⁻¹^2 ≤ halfMoment v + 3 ∧
      exactNormalize 1 (realPrefix (compactWeights program) P.bias P.eps prev.cache x 4 (by decide)).hidden =
        WithLp.toLp 2 (γ • pair v) := by
  let P := compactStandardProgram program a word
  let x := promptExactInput (q := q) (m := m) word (Fin.last (n+1))
  let y (j : Fin 5) (v : RealVector (halfWidth q m + halfWidth q m)) :=
    realLayerHidden (compactWeights program j) (LayerBiases.zero _) 1 (prev.cache j) v
  have heps : (P.eps : ℝ) = 1 := Rat.cast_one
  have hprefix : (realPrefix (compactWeights program) P.bias P.eps prev.cache x 4 (by decide)).hidden =
      y 3 (y 2 (y 1 (y 0 x))) := by
    dsimp only [realPrefix, y]
    rw [heps]
    rfl
  dsimp only
  rw [hprefix]
  have hy (j : Fin 4) (v : RealVector (halfWidth q m + halfWidth q m)) :
      y j.succ v = exactLayerTail (compactWeights program j.succ) (LayerBiases.zero _) 1 v :=
    realLayerHidden_zeroWO _ _ _ _ (compact_tail_zeroWO program j)
  rw [show (3 : Fin 5) = (2 : Fin 4).succ from rfl, hy,
    show (2 : Fin 5) = (1 : Fin 4).succ from rfl, hy,
    show (1 : Fin 5) = (0 : Fin 4).succ from rfl, hy]
  rw [show y 0 x = _ from compact_ideal_firstLayer program a word hprev]
  obtain ⟨γ, hγ, hrec, hout⟩ := readBlock_entrance (hp q m) (wiring program) (compactPhase program)
    (PEB4CompactEOSDriver.initialControl program).property hm word
  simp only [PETargetTail.layers, Rat.cast_one] at hout
  exact ⟨γ, hγ, hrec, hout⟩


end CoconutDecember.PET1StandardRun.EOSSeed

namespace CoconutDecember.PET1StandardRun

open I4 I10 J5 PEJ5KVRow PEJ5KVOnline PEJ6OnlineTrajectoryError
open PEJ6QuadraticWindowGain PEJ6StandardOnlineTrajectory

theorem standard_terminalInput_error {d vocab N : Nat} [NeZero d] {net : Fin 5 → LayerWeights d}
    (model : StandardModel net vocab) (B : ℚ) (hB : 1 < B)
    (first : ∃ tok, model.rows 0 = some tok) (ha : 0 < model.a) (hε : model.eps = 1)
    (hmax : d ≤ model.dmax) (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ model.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ model.dmax)
    (num : State net N) (ideal : RealState net N) (x : Fin d → ℚ) (y : RealVector d)
    (hn : runStandardOnline model B hB N = some num)
    (hi : idealRun (standardProgram model B hB) N = some ideal)
    (hx : (numericInput (standardMode model N) (standardOffset model B hB N)).prepare num.hidden = some x)
    (hy : idealInput (standardMode model N) (PEJ6CertifiedPositionWindow.exactWindow_offset B N)
      ideal.hidden = some y) :
    let p := standardProgram model B hB
    let J := N+1
    let K := windowGain net model.eps (standardBaseline model B) J
    let η := (rowUnit (rowPrecision model.a model.k0 model.len 1) : ℝ)
    let z := terminalInput net (p.radii N) p.bias p.eps p.pe p.a p.k0 p.len p.dmax num.cache x
    dist (realVector z) (exactNormalize p.eps (realPrefix net p.bias p.eps ideal.cache y 4 (by decide)).hidden)
      ≤ (J : ℝ)*(K : ℝ)^J * η := by
  let p := standardProgram model B hB
  let base := standardBaseline model B
  let K := windowGain net model.eps base (N+1)
  let K₀ := windowGain net model.eps base N
  let η := (rowUnit (rowPrecision model.a model.k0 model.len 1) : ℝ)
  let E := (N : ℝ)*(K₀ : ℝ)^N * η
  have hη : 0 ≤ η := by unfold η rowUnit; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hK : (1 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) (windowGain_ge_two net model.eps base (N+1)))
  have heps : 0 < model.eps := hε ▸ zero_lt_one
  have hrad := standard_ranges model B hB (by decide) ha heps hmax hkmax hvmax
    (N+1) N (Nat.lt_succ_self _) num ideal x y hn hi hx hy
  have hbase (j : Fin 5) : 0 ≤ base j := by
    unfold base standardBaseline
    split
    · exact add_nonneg ((by positivity : (0 : ℚ) ≤ (d : ℚ)+1).trans
        (normalizedRadius_le_noPERadius model.embedding j))
        (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB.le))
    · unfold normalizedRadius
      positivity
  have hR (j : Fin 5) : 0 ≤ p.radii N j := by exact_mod_cast (norm_nonneg _).trans (hrad.localExact j)
  have fit : GainFits net p.eps (p.radii N) (K : ℝ) :=
    gainFits_window net model.eps base (p.radii N) (N+1) heps.le hbase hR
      (fun _ => le_rfl) hwidth
  obtain ⟨num', ideal', hn', hi', hclose⟩ := runStandardOnline_trajectory_error model B hB N first
    (by decide) ha heps hmax hwidth hkmax hvmax N le_rfl
  obtain rfl := Option.some.inj (hn'.symm.trans hn)
  obtain rfl := Option.some.inj (hi'.symm.trans hi)
  have hterminal := terminalInput_step_charge p num' ideal' x y hrad hε hmax hwidth hkmax hvmax hE
    (zero_le_one.trans hK) hclose fit hx hy
  have hcharge : localCharge p K N ≤ η := (localCharge_le_rowUnit p K N
    (standard_position_halfBudget model B hB N)).trans (rowUnit_rowPrecision_le_initial _ _ _ _)
  have hle : (K₀ : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast windowGain_mono net model.eps base (Nat.le_succ N)
  have hN : (N : ℝ)*(K₀ : ℝ)^N*η ≤ (N : ℝ)*(K : ℝ)^N*η :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hle N) (Nat.cast_nonneg _)) hη
  have hstep : η ≤ (K : ℝ)^(N+1)*η :=
    le_mul_of_one_le_left hη (one_le_pow₀ hK)
  refine hterminal.trans ((add_le_add (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg K))
    (hcharge.trans hstep)).trans_eq ?_)
  change (K : ℝ) * ((N : ℝ)*(K : ℝ)^N*η) + (K : ℝ)^(N+1)*η = ((N+1 : Nat) : ℝ)*(K : ℝ)^(N+1)*η
  rw [Nat.cast_succ, pow_succ]
  ring

section EOSRunSeed

open A7 PECleanup PEEOSPhase PEEOSMargins PEFirstFeedback PERunFeedback
open PERunInductionStep PERunCachedWrite PEB4CompactRuleWiring PEB4StandardEOSHandoff
open PEJ5KVSavedError

variable {q m n : Nat}

private theorem half_le_of_inv_sq {γ : ℝ} (hγ : 0 < γ) (hinv : γ⁻¹^2 ≤ 4) : 1/2 ≤ γ := by
  have h : γ⁻¹ ≤ 2 := by
    have h' := Real.le_sqrt_of_sq_le hinv
    rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h'
    exact h'
  have hh := mul_le_mul_of_nonneg_right h hγ.le
  rw [inv_mul_cancel₀ hγ.ne'] at hh
  linarith

set_option maxHeartbeats 4500000 in
/-- The actual standard EOS write satisfies the exact RUN fields, including
both halves of the zero source slots and the storage pairing defect. -/
theorem compact_standard_eos_stored (program : PEFixedMachine.Program q m) (a : Nat)
    (word : Fin n → Bool) (hm : 2 ≤ m) (ha : eosCleanupFloor program ≤ a) :
    ∃ (eos : RunState program n 0) (x : RunVec q m),
      runCompactStandard program a word (n+2) = some eos ∧ eos.hidden = some x ∧
      RunStored program a hm word 0 x ∧
      PERunCachedWrite.Valid (by have := hp q m; omega : 3 ≤ width q m)
        (eos.cache 0 (activeIndex program)) ∧
      runStackError program hm word 0 x ≤ PERunStep.stackRadius m / 2 := by
  let model := compactStandardModel program a word
  let p := compactStandardProgram program a word
  let net := compactWeights program
  let inputs := fun k => numericInput (p.mode k) (p.offset k)
  let l := layout program
  let q₀ := PEB4CompactEOSDriver.initialControl program
  let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) word
  let v := phaseState l q₀.val l.run S
  let E := compactEOSError program a word
  have ha' : compactPrecisionFloor program ≤ a := (Nat.le_add_right _ _).trans ha
  have apos : 0 < a := by
    have hpos : 0 < compactPrecisionFloor program := by unfold compactPrecisionFloor; dsimp only; omega
    exact hpos.trans_le ha'
  obtain ⟨eos, _, _, x, heos, _, _, _, hx, hobs, he, _⟩ :=
    compactStandard_eos_handoff program a word hm ha'
  obtain ⟨prev, prepared, hprev, hprepared⟩ :=
    runOnline_birth_input_exists net p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax inputs
      (b := n+1) (Nat.lt_succ_self _) heos
  change runCompactStandard program a word (n+1) = some prev at hprev
  have hwidth := hp q m
  have : NeZero (width q m) := ⟨by omega⟩
  have : NeZero (width q m + width q m) := ⟨by omega⟩
  have hhd (j : Fin 5) (h : Fin ((net j).headCount)) : 0 < ((net j).heads h).qkDim := by
    rw [(compact_head_dimensions program j h).1]
    change 0 < width q m
    omega
  have hkd (j : Fin 5) (h : Fin ((net j).headCount)) : ((net j).heads h).qkDim ≤ model.dmax := by
    rw [(compact_head_dimensions program j h).1]
    exact Nat.le_add_right _ _
  have hvd (j : Fin 5) (h : Fin ((net j).headCount)) : ((net j).heads h).valueDim ≤ model.dmax := by
    rw [(compact_head_dimensions program j h).2]
    exact Nat.le_add_right _ _
  obtain ⟨_, ideal, _, hideal, _⟩ := runStandardOnline_trajectory_error model (compactBase m)
    (PEFixedBudgets.base_gt_one m) (n+1) (compact_first_token program a word)
    (by decide) apos (by norm_num [model, compactStandardModel]) le_rfl hhd hkd hvd (n+1) le_rfl
  let xi := promptExactInput (q := q) (m := m) word (Fin.last (n+1))
  have hxi : idealInput (p.mode (n+1)) (p.exactOffset (n+1)) ideal.hidden = some xi :=
    compact_idealInput_prompt program a word (Fin.last (n+1)) ideal.hidden
  obtain ⟨γ, hγ, hγrec, htarget⟩ := EOSSeed.compact_ideal_terminal_seed program a word hm hideal
  have hd := standard_terminalInput_error model (compactBase m) (PEFixedBudgets.base_gt_one m)
    (compact_first_token program a word) apos (by rfl) le_rfl hhd hkd hvd
    prev ideal prepared xi hprev hideal hprepared hxi
  let R := p.radii (n+1)
  let C := modelEvalConstant net p.eps R
  let M := modelFactors net p.eps R
  let z := terminalInput net R p.bias p.eps p.pe p.a p.k0 p.len p.dmax prev.cache prepared
  have hreal : (p.eps : ℝ) = 1 := Rat.cast_one
  change dist (realVector z) (exactNormalize (p.eps : ℝ)
    (realPrefix net p.bias p.eps ideal.cache xi 4 (by decide)).hidden) ≤ E at hd
  have htarget' : exactNormalize 1
      (realPrefix net p.bias p.eps ideal.cache xi 4 (by decide)).hidden = WithLp.toLp 2 (γ • pair v) := htarget
  simp only [hreal] at hd htarget'
  rw [htarget'] at hd
  let ref : V (width q m) := γ • v
  have hpair : pair ref = γ • pair v := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [ref, pair, Fin.append_left, Pi.smul_apply]
    · simp only [ref, pair, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_neg]
  have hcoord (j : Fin (width q m + width q m)) : |(z j : ℝ) - pair ref j| ≤ E := by
    rw [hpair]
    have h := (PiLp.dist_apply_le (realVector z) (WithLp.toLp 2 (γ • pair v) : RealVector _) j).trans hd
    simpa only [Real.dist_eq, realVector, PiLp.toLp_apply] using h
  have hv := PEB4CompactEOSDriver.model_valid program
  have hc : v l.carrier = 1 := (PEEOSPhase.runState_fields hv.phase q₀.property S).1
  have hmom : halfMoment v ≤ 1 := by
    have hv' : v = PERunCommit.runState l q₀.val 0 S := by simp only [v, PERunCommit.runState, zero_smul, add_zero]
    rw [hv']
    exact PETargetTail.halfMoment_le_one _ (PERunStep.run_state_bounds hv.phase q₀.property 0 S
      (by norm_num) (stackEncoding_abs_le_one hm word))
  change γ⁻¹^2 ≤ halfMoment v + 3 at hγrec
  have hγlo : 1/2 ≤ γ := half_le_of_inv_sq hγ (by linarith only [hγrec, hmom])
  have hcar : ref l.carrier = γ := by change γ * v l.carrier = γ; rw [hc, mul_one]
  have hδ : E ≤ ref l.carrier / (32 * ((l.controls.card : ℝ)+1)) := by
    refine (compactEOSError_plateau program a word ha).trans ?_
    rw [hcar]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    change 1 * (32 * ((l.controls.card : ℝ)+1)) ≤ γ * (128 * ((l.controls.card : ℝ)+1))
    nlinarith only [mul_nonneg (by linarith : 0 ≤ γ-1/4)
      (by positivity : 0 ≤ (l.controls.card : ℝ)+1)]
  have href := reference_smul (PEEOSPhase.runState_reference hv.phase q₀.property S) γ hγ
  obtain ⟨hf, hz⟩ := runWrite_fields l q₀.val (gain q m) 1 z a n (n+2) model.dmax
    (fun _ => C) (fun _ => M) 4 ref E href (accept_separate hv.phase) (controls_separate hv.phase)
    hv.reserved hδ hcoord
  have hstep : step R p.bias p.eps p.pe p.a p.k0 p.len p.dmax prev (inputs (n+1)) = some eos := by
    have hfull := heos
    change (runCompactStandard program a word (n+1)).bind
      (fun s => step R p.bias p.eps p.pe p.a p.k0 p.len p.dmax s (inputs (n+1))) = some eos at hfull
    rw [hprev, Option.bind_some] at hfull
    exact hfull
  have hy := standardStep_write program R 1 a n model.dmax
    (compactPrefix_grid program a word hprev) hprepared hstep
  have hxy := Option.some.inj (hx.symm.trans hy)
  have hcOut : (1/4 : ℝ) ≤ positive (asReal x) l.carrier := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hobs.carrier
    norm_num at hh
    exact hh
  refine ⟨eos, x, heos, hx, ⟨?_, hcOut, ?_, ?_⟩, ?_, he⟩
  · rw [hxy]
    exact hf
  · rw [hxy]
    exact hz
  · rw [hxy]
    exact runWrite_comparison_error l (gain q m) 1 z a n (n+2) model.dmax (fun _ => C) (fun _ => M) 4
  · exact compactPrompt_value_range program a word hm le_rfl heos

end EOSRunSeed

end CoconutDecember.PET1StandardRun

namespace CoconutDecember.PET1StandardRun.StandardGuard

open scoped BigOperators
open I4 J5 PEFixedMachine PEB4CompactRuleWiring PEB4CompactEOSDriver
open PERunInductionStep PERunTailStability PERunPrecision PERunWeighted

variable {q m : ℕ}

private def dimBound (q m : ℕ) : ℚ := ((width q m + width q m : ℕ) : ℚ) + 1

private theorem sqrt_dim_le (q m : ℕ) :
    Real.sqrt (width q m + width q m : ℕ) ≤ (dimBound q m : ℝ) := by
  rw [dimBound, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  let d : ℝ := ((width q m + width q m : ℕ) : ℝ)
  change Real.sqrt d ≤ d+1
  have hd : 0 ≤ d := by unfold d; positivity
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg d]⟩

private abbrev headWidth (q m : ℕ) : 3 ≤ width q m := by
  have := PEB4FiniteLayout.width_five q m (PEFixedRuleKeys.ruleCount q m)
  exact le_trans (by decide : 3 ≤ 5) this

private abbrev headRadical (q m : ℕ) := PEB4FiniteLayout.root q m (PEFixedRuleKeys.ruleCount q m)

private def headBound (_program : Program q m) : ℚ :=
  let W := PEGeometricNumeric.weights (headWidth q m) (headRadical q m)
  matrixBound W.WV + 2 * matrixBound W.WK

private theorem headBound_nonneg (program : Program q m) : 0 ≤ headBound program := by
  unfold headBound
  exact add_nonneg (matrixBound_nonneg _) (mul_nonneg (by norm_num) (matrixBound_nonneg _))

private def inputBound (program : Program q m) : ℚ :=
  |exactCleanupGain 1 ((runStages program).map Prod.fst)| *
    (1 + 2 * dimBound q m * headBound program)

private def roundBound (program : Program q m) : ℚ :=
  |exactCleanupGain 1 ((runStages program).map Prod.fst)| *
    (dimBound q m * 2 * (2 + 2 * (headRadical q m : ℚ))) +
    |roundCleanupGain 1 ((runStages program).map Prod.fst)|

private theorem inputBound_nonneg (program : Program q m) : 0 ≤ inputBound program := by
  have := headBound_nonneg program
  unfold inputBound dimBound
  positivity

private theorem roundBound_nonneg (program : Program q m) : 0 ≤ roundBound program := by
  unfold roundBound dimBound
  positivity

private theorem inputGain_le (program : Program q m) :
    (standardInputGain program 1) ≤ (inputBound program : ℝ) := by
  have hh : 0 ≤ (headBound program : ℝ) := by exact_mod_cast headBound_nonneg program
  have hg : PERunHeadStability.headGain (headWidth q m) (headRadical q m) 1 =
      (headBound program : ℝ) := by
    simp [PERunHeadStability.headGain, headBound]
  unfold standardInputGain inputBound
  simp only [Rat.cast_mul, Rat.cast_abs, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
  change _ * (1 + 2 * _ * PERunHeadStability.headGain (headWidth q m) (headRadical q m) 1) ≤ _
  rw [hg]
  have h := sqrt_dim_le q m
  exact mul_le_mul (le_abs_self _) (by gcongr) (by positivity) (abs_nonneg _)

private theorem roundGain_le (program : Program q m) :
    (standardRoundGain program 1) ≤ (roundBound program : ℝ) := by
  unfold standardRoundGain roundBound
  simp only [Rat.cast_mul, Rat.cast_abs, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast]
  have h := sqrt_dim_le q m
  have hd : 0 ≤ (dimBound q m : ℝ) := by unfold dimBound; positivity
  exact add_le_add (mul_le_mul (le_abs_self _) (by gcongr) (by positivity) (abs_nonneg _))
    (le_abs_self _)

def deltaBound (program : Program q m) : ℚ := inputBound program * dimBound q m + roundBound program

def etaBound (program : Program q m) : ℚ :=
  1 + dimBound q m * |(model program).gain| * deltaBound program

private theorem deltaBound_nonneg (program : Program q m) : 0 ≤ deltaBound program := by
  have := inputBound_nonneg program
  have := roundBound_nonneg program
  unfold deltaBound dimBound
  positivity

private theorem etaBound_nonneg (program : Program q m) : 0 ≤ etaBound program := by
  have := deltaBound_nonneg program
  unfold etaBound dimBound
  positivity

theorem cleanupEnvelope_le (program : Program q m) :
    cleanupEnvelope (standardInputGain program 1) (standardRoundGain program 1) (width q m) ≤
      (deltaBound program : ℝ) := by
  have hi : 0 ≤ (inputBound program : ℝ) := by exact_mod_cast inputBound_nonneg program
  have hr : 0 ≤ (roundBound program : ℝ) := by exact_mod_cast roundBound_nonneg program
  have hs := sqrt_dim_le q m
  push_cast at hs
  unfold cleanupEnvelope deltaBound
  push_cast
  exact add_le_add
    (mul_le_mul (max_le hi (inputGain_le program)) hs
      (Real.sqrt_nonneg _) hi)
    (max_le hr (roundGain_le program))

theorem outputEnvelope_le (program : Program q m) :
    outputEnvelope (standardInputGain program 1) (standardRoundGain program 1) (width q m)
      (model program).gain (model program).eps ≤ (etaBound program : ℝ) := by
  have hε : (model program).eps = 1 := rfl
  have h := cleanupEnvelope_le program
  have hs := sqrt_dim_le q m
  have hc := cleanupEnvelope_nonneg (standardInputGain program 1) (standardRoundGain program 1) (width q m)
  have hd : 0 ≤ (dimBound q m : ℝ) * |((model program).gain : ℝ)| := by
    unfold dimBound
    positivity
  unfold outputEnvelope etaBound
  rw [hε, Rat.cast_one, Real.sqrt_one, div_one]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_one, Rat.cast_abs]
  gcongr

def radiusQ (m : ℕ) : ℚ := PETargetDetect.buffer m / (2 * PETargetDetect.stackBase m)

theorem cast_radiusQ (m : ℕ) : (radiusQ m : ℝ) = PERunStep.stackRadius m := by
  unfold radiusQ PERunStep.stackRadius PETargetDetect.buffer PETargetDetect.stackCap
    PETargetDetect.stackBase
  push_cast
  rfl

theorem radiusQ_pos (m : ℕ) : 0 < radiusQ m := by
  have h : (0 : ℝ) < (radiusQ m : ℝ) := (cast_radiusQ m).symm ▸ PERunStep.stackRadius_pos m
  exact_mod_cast h

private def plateau (program : Program q m) : ℚ :=
  1 / (64 * (((layout program).controls.card : ℕ) : ℚ) + 64)

private theorem plateau_pos (program : Program q m) : 0 < plateau program := by
  unfold plateau
  positivity

private def runTolerance (m : ℕ) : ℚ := radiusQ m / 2

/-- Dyadic guards for the cleanup plateau, post-write error, and discounted RUN charges. -/
def runCoefficient (program : Program q m) : ℕ :=
  let B : ℚ := PETargetDetect.stackBase m
  max (guardBits (2 * deltaBound program / plateau program))
    (max (guardBits (8 * etaBound program))
      (guardBits (max (2*B^2) (32 * etaBound program * B^4 / runTolerance m))))

private theorem mul_dyadic_le {N tol : ℝ} {a : ℕ} (htol : 0 < tol)
    (h : N / tol ≤ (2 : ℝ)^a) : N * (1 / (2 : ℝ)^a) ≤ tol := by
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  simpa only [mul_comm tol] using (div_le_iff₀ htol).mp h

theorem run_precise (program : Program q m) (a : ℕ) (ha : runCoefficient program ≤ a) :
    StandardPrecise program 1 a := by
  have hδ : guardBits (2 * deltaBound program / plateau program) ≤ a :=
    (le_max_left _ _).trans ha
  have hη : guardBits (8 * etaBound program) ≤ a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have hδpow : 2 * (deltaBound program : ℝ) / (plateau program : ℝ) ≤ (2 : ℝ)^a := by
    exact_mod_cast (guardBits_le_iff _ _).mp hδ
  have hηpow : 8 * (etaBound program : ℝ) ≤ (2 : ℝ)^a := by
    exact_mod_cast (guardBits_le_iff _ _).mp hη
  have hδpos : 0 < (plateau program : ℝ) := by exact_mod_cast plateau_pos program
  have hδnonneg : 0 ≤ (deltaBound program : ℝ) := by exact_mod_cast deltaBound_nonneg program
  have hηnonneg : 0 ≤ (etaBound program : ℝ) := by exact_mod_cast etaBound_nonneg program
  intro n i C M hC hM γ hγ hγsq
  rw [Rat.cast_one] at hγsq
  have hinv : γ⁻¹ ≤ 2 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < γ⁻¹ + 2 by linarith)]
  have hscale : (1/2 : ℝ) ≤ γ := by
    have h := mul_le_mul_of_nonneg_right hinv hγ.le
    rw [inv_mul_cancel₀ hγ.ne'] at h
    linarith
  let S := rowErrorUnit a n (i-1) + rowErrorUnit a n i
  have hS0 : 0 ≤ S := add_nonneg (rowErrorUnit_nonneg ..) (rowErrorUnit_nonneg ..)
  have hS : S ≤ 2 * (1 / (2 : ℝ)^a) := by
    have h := add_le_add (rowErrorUnit_le a a n (i-1) le_rfl) (rowErrorUnit_le a a n i le_rfl)
    dsimp only [S]
    linarith only [h]
  have hmargin : (plateau program : ℝ) ≤ γ / (32 * (((layout program).controls.card : ℝ)+1)) := by
    calc
      _ = (1/2 : ℝ) / (32 * (((layout program).controls.card : ℝ)+1)) := by
        unfold plateau
        push_cast
        rw [div_div]
        congr 1
        ring
      _ ≤ _ := div_le_div_of_nonneg_right hscale (by positivity)
  have hbudget := mul_dyadic_le hδpos hδpow
  have hwrite : (2 * (etaBound program : ℝ)) * (1 / (2 : ℝ)^a) ≤ 1/4 := by
    apply mul_dyadic_le (by norm_num)
    linarith only [hηpow]
  change cleanupDelta (standardInputGain program 1) (standardRoundGain program 1) (width q m) a n i ≤ _ ∧
    cleanupEta (width q m) a n i C M (model program).gain (model program).eps
      (cleanupDelta (standardInputGain program 1) (standardRoundGain program 1) (width q m) a n i) ≤ 1/4
  constructor
  · calc
      _ ≤ cleanupEnvelope (standardInputGain program 1) (standardRoundGain program 1) (width q m) * S :=
        cleanup_delta_le ..
      _ ≤ (deltaBound program : ℝ) * S :=
        mul_le_mul_of_nonneg_right (cleanupEnvelope_le program) hS0
      _ ≤ (2 * (deltaBound program : ℝ)) * (1 / (2 : ℝ)^a) := by
        rw [mul_comm 2 (deltaBound program : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left hS hδnonneg
      _ ≤ _ := hbudget.trans hmargin
  · calc
      _ ≤ outputEnvelope (standardInputGain program 1) (standardRoundGain program 1) (width q m)
            (model program).gain (model program).eps * S :=
        cleanup_eta_le _ _ _ _ _ _ _ _ _ _ hC hM
      _ ≤ (etaBound program : ℝ) * S :=
        mul_le_mul_of_nonneg_right (outputEnvelope_le program) hS0
      _ ≤ (2 * (etaBound program : ℝ)) * (1 / (2 : ℝ)^a) := by
        rw [mul_comm 2 (etaBound program : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left hS hηnonneg
      _ ≤ _ := hwrite

theorem run_charge_sum (program : Program q m) (a n t : ℕ)
    (ha : runCoefficient program ≤ a) :
    (∑ j ∈ Finset.range t, runCharge (8*(etaBound program : ℝ)) m a n j) ≤
      PERunStep.stackRadius m / 2 := by
  let I := n+2
  have hI : n+2 ≤ I := le_rfl
  let B : ℝ := PETargetDetect.stackBase m
  let E : ℝ := etaBound program
  let u : ℝ := 1 / (2 : ℝ)^a
  let tol : ℝ := runTolerance m
  have htol : 0 < tol := by
    unfold tol runTolerance
    exact_mod_cast div_pos (radiusQ_pos m) (by norm_num : (0 : ℚ) < 2)
  have hB : 1 ≤ B := by
    unfold B PETargetDetect.stackBase
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hE : 0 ≤ E := by
    unfold E
    exact_mod_cast etaBound_nonneg program
  have hguard : guardBits (max (2*(PETargetDetect.stackBase m : ℚ)^2)
      (32*etaBound program*(PETargetDetect.stackBase m : ℚ)^4/runTolerance m)) ≤ a :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  have hBpow : 2*B^2 ≤ (2 : ℝ)^a := by
    have h := (le_max_left _ _).trans ((guardBits_le_iff _ _).mp hguard)
    unfold B
    simpa only [PETargetDetect.stackBase, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast, Rat.cast_pow] using (Rat.cast_le (K := ℝ)).mpr h
  have hEp : 32*E*B^4/tol ≤ (2 : ℝ)^a := by
    have h := (le_max_right _ _).trans ((guardBits_le_iff _ _).mp hguard)
    simp only [E, B, tol]
    simpa only [PETargetDetect.stackBase, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
      Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_pow] using (Rat.cast_le (K := ℝ)).mpr h
  have hdecay : B^2 * u ≤ 1/2 := by
    dsimp only [u]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith only [hBpow]
  have hu0 : 0 ≤ u := by unfold u; positivity
  have hu1 : u ≤ 1 := by
    unfold u
    exact (div_le_self zero_le_one (one_le_pow₀ (by norm_num))).trans_eq rfl
  have hu4 : u^4 ≤ u := by
    simpa only [pow_one] using pow_le_pow_of_le_one hu0 hu1 (show 1 ≤ (4 : ℕ) by decide)
  have hsum := weighted_dyadic_sum_le B hB a n I t hI hdecay
  have htolEq : tol = PERunStep.stackRadius m / 2 := by
    unfold tol runTolerance
    simp only [Rat.cast_div, Rat.cast_ofNat, cast_radiusQ]
  rw [← htolEq]
  calc
    _ = ∑ j ∈ Finset.range t, 8*E *
        (B^(n+2*j+4) * (rowErrorUnit a n (I+j) + rowErrorUnit a n (I+j+1))) := by
      have hExp (j : ℕ) : n+2*(j+1)+2 = n+2*j+4 := by omega
      simp only [runCharge, hExp, E, B, I]
    _ = 8*E * (∑ j ∈ Finset.range t,
        B^(n+2*j+4) * (rowErrorUnit a n (I+j) + rowErrorUnit a n (I+j+1))) :=
      (Finset.mul_sum ..).symm
    _ ≤ 8*E * (4*B^4*u^4) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (32*E*B^4)*u^4 := by ring
    _ ≤ (32*E*B^4)*u := mul_le_mul_of_nonneg_left hu4 (by positivity)
    _ ≤ tol := mul_dyadic_le htol hEp


theorem chargeCoefficient_nonneg (program : Program q m) : 0 ≤ 8*(etaBound program : ℝ) :=
  mul_nonneg (by norm_num) ((Rat.cast_nonneg (K := ℝ)).mpr (etaBound_nonneg program))
/-- Upper bound for the actual terminal ratio defect, in terms of the input and output row units. -/
theorem ratioCharge (program : Program q m) (a n t : ℕ) (C M : ℚ) (hC : 1 ≤ C) (hM : 1 ≤ M) :
    8*standardEta program 1 a n (n+2+t+1) C M ≤ 8*(etaBound program : ℝ) *
      (rowErrorUnit a n (n+2+t) + rowErrorUnit a n (n+2+t+1)) := by
  have h := cleanup_eta_le (standardInputGain program 1) (standardRoundGain program 1)
    (width q m) a n (n+2+t+1) C M (model program).gain 1 hC hM
  have hu := add_nonneg (rowErrorUnit_nonneg a n (n+2+t)) (rowErrorUnit_nonneg a n (n+2+t+1))
  calc
    _ ≤ 8 * ((etaBound program : ℝ) * (rowErrorUnit a n (n+2+t) + rowErrorUnit a n (n+2+t+1))) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (outputEnvelope_le program) hu)) (by norm_num)
    _ = _ := by ring

/-- One executable coefficient covers the compact EOS and all later observation horizons. -/
def coefficient (program : Program q m) : ℕ :=
  max 1 (max (PEB4StandardEOSHandoff.compactPrecisionFloor program) (runCoefficient program))

theorem coefficient_spec (program : Program q m) (a : ℕ) (ha : coefficient program ≤ a) :
    0 < a ∧ PEB4StandardEOSHandoff.compactPrecisionFloor program ≤ a ∧ StandardPrecise program 1 a ∧
      ∀ n t, (∑ j ∈ Finset.range t, runCharge (8*(etaBound program : ℝ)) m a n j) ≤ PERunStep.stackRadius m / 2 := by
  have h := (max_le_iff.mp ha)
  obtain ⟨eos, run⟩ := max_le_iff.mp h.2
  exact ⟨h.1, eos, run_precise program a run, fun n t => run_charge_sum program a n t run⟩


end CoconutDecember.PET1StandardRun.StandardGuard

namespace CoconutDecember.PET1StandardRun

open I4 J5 PEB4CompactRuleWiring PEB4StandardEOSHandoff PEJ6StandardOnlineTrajectory
open PEJ5KVOnline PEJ6QuadraticWindowGain PERunInductionStep PERunWeighted PERunStack PERunPrecision
open scoped BigOperators

variable {q m n : Nat}

private theorem standard_radius_nonneg {d L vocab : Nat} {net : Fin L → LayerWeights d}
    (model : StandardModel net vocab) (B : ℚ) (hB : 1 < B) (i : Nat) (j : Fin L) :
    0 ≤ standardRadius model B i j := by
  have hb : 0 ≤ standardBaseline model B j := by
    unfold standardBaseline
    split
    · exact add_nonneg ((by positivity : (0 : ℚ) ≤ (d : ℚ)+1).trans
        (normalizedRadius_le_noPERadius model.embedding j))
        (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB.le))
    · unfold normalizedRadius
      positivity
  unfold standardRadius windowRadius
  split
  · exact mul_nonneg hb (Nat.cast_nonneg _)
  · exact hb

/-- A computable coefficient for the compact model at epsilon one. -/
def standardPrecisionCoefficient (program : PEFixedMachine.Program q m) : Nat :=
  max (eosCleanupFloor program) (StandardGuard.coefficient program)

set_option maxHeartbeats 4000000 in
/-- Every observation of the same standard run realizes the corresponding
reference configuration and keeps the actual cache and birth grids. -/
theorem standardRun_all (program : PEFixedMachine.Program q m) (a : Nat)
    (ha : standardPrecisionCoefficient program ≤ a) (hm : 2 ≤ m) (word : Fin n → Bool) :
    ∀ t, ∃ (s : RunState program n t) (x : RunVec q m),
      runCompactStandard program a word (n+2+t) = some s ∧ s.hidden = some x ∧
      RunStored program a hm word t x ∧
      PERunCachedWrite.Valid (by have := hp q m; omega : 3 ≤ width q m) (s.cache 0 (activeIndex program)) ∧
      OnBirthGrid s ∧ runStackError program hm word t x ≤ PERunStep.stackRadius m := by
  let A := 8*(StandardGuard.etaBound program : ℝ)
  let good (t : Nat) (s : RunState program n t) :=
    PERunCachedWrite.Valid (by have := hp q m; omega : 3 ≤ width q m) (s.cache 0 (activeIndex program))
  have hFloor : eosCleanupFloor program ≤ a := (le_max_left _ _).trans ha
  obtain ⟨_, _, precise, budget⟩ :=
    StandardGuard.coefficient_spec program a ((le_max_right _ _).trans ha)
  let model := compactStandardModel program a word
  let l := layout program
  have bounded := standard_run_prefix program a hm word A good (budget n)
    (compact_standard_eos_stored program a word hm hFloor)
    (by
      intro t s x hs hx hstore hgood hg he
      let R := standardRadius model (compactBase m) (n+2+t)
      let c := standardOffset model (compactBase m) (PEFixedBudgets.base_gt_one m) (n+2+t)
      let cfg := runConfig program hm word t
      have rnon := standard_radius_nonneg model (compactBase m) (PEFixedBudgets.base_gt_one m) (n+2+t)
      obtain ⟨hl, hr⟩ := ratios_le_of_maxError_le cfg.2.1 cfg.2.2
        (ratio l x l.leftStack) (ratio l x l.rightStack) _ he
      obtain ⟨next, _, hnext, _⟩ := compact_run_hasHidden program a word (n+2+t)
      have hstep : feedbackAdvance program a word t s = some next :=
        (feedbackAdvance_run program a word hs).symm.trans hnext
      obtain ⟨y, hy, hnow, hgood', herr⟩ :=
        standardRun_step program R a n cfg.1 cfg.2.1 cfg.2.2 x c hg hx rnon precise hstore hgood hl hr hstep
      refine ⟨next, y, hstep, hy, hnow, hgood', herr.trans (add_le_add le_rfl ?_)⟩
      let C := modelEvalConstant (compactWeights program) 1 R
      let M := modelFactors (compactWeights program) 1 R 4
      let B := (PETargetDetect.stackBase m : ℝ)
      have hC : 1 ≤ C := modelEvalConstant_ge_one _ _ _
      have hM : 1 ≤ M := (by norm_num : (1 : ℚ) ≤ 3).trans
        ((compactWeights program 4).factorM_ge_three 1 (R 4) (by norm_num) (rnon 4))
      have charge := StandardGuard.ratioCharge program a n t C M hC hM
      obtain ⟨hL, hR⟩ := reference_lengths_le (table program) (PEB4CompactEOSDriver.initialControl program)
        [] (inputStack hm word) n (Nat.zero_le _) (by simp [inputStack]) t
      change cfg.2.1.length ≤ n+2*t at hL
      change cfg.2.2.length ≤ n+2*t at hR
      have hlen : max cfg.2.1.length cfg.2.2.length+2 ≤ n+2*(t+1)+2 := by
        have := max_le hL hR
        omega
      have hB : 1 ≤ B := by unfold B PETargetDetect.stackBase; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hA : 0 ≤ A := StandardGuard.chargeCoefficient_nonneg program
      let U := rowErrorUnit a n (n+2+t) + rowErrorUnit a n (n+2+t+1)
      have hU : 0 ≤ U := add_nonneg (rowErrorUnit_nonneg ..) (rowErrorUnit_nonneg ..)
      change B^(max cfg.2.1.length cfg.2.2.length+2) * (8*standardEta program 1 a n (n+2+t+1) C M) ≤ _
      calc
        _ ≤ B^(max cfg.2.1.length cfg.2.2.length+2) * (A*U) :=
          mul_le_mul_of_nonneg_left charge (by positivity)
        _ ≤ B^(n+2*(t+1)+2) * (A*U) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hlen) (mul_nonneg hA hU)
        _ = runCharge A m a n t := by unfold runCharge; dsimp only [U, B]; ring)
  intro t
  obtain ⟨s, x, hs, hx, inv, hg, grid, hbound⟩ := bounded t
  have hb := budget n t
  exact ⟨s, x, hs, hx, inv, hg, grid, by linarith⟩

theorem standardRun_firstAccept_iff {Q Γ : Type*} [DecidableEq Γ] {k : Nat}
    (M : PEFixedMachine.Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k) (a : Nat)
    (word : Fin n → Bool) (H hit : Nat)
    (ha : standardPrecisionCoefficient (M.compileWith eQ eΓ) ≤ a) :
    standardFirstAccepted (M.compileWith eQ eΓ) a word H (1/4) = some hit ↔
      hit ≤ H ∧ (M.run (M.start word) hit).state ∈ M.accepting ∧
        ∀ j < hit, (M.run (M.start word) j).state ∉ M.accepting := by
  apply standardFirstAccepted_machine M eQ eΓ a word (1/4) (by norm_num) le_rfl H hit
  intro t
  obtain ⟨s, x, hs, hx, h, _⟩ := standardRun_all (M.compileWith eQ eΓ) a ha (by omega) word t
  exact ⟨s, x, hs, hx, h⟩

end CoconutDecember.PET1StandardRun

namespace CoconutDecember.PET1StandardRun.RationalRun

open I4 I10 J3 J5 PEJ5KVOnline PEJ5KVRow PEGeometricLoadQ PEGeometricNumeric
open PEB4CompactRuleWiring PERunTailStability PERunFeedback
variable {q m N : Nat}

def epsActive (program : PEFixedMachine.Program q m) (eps : ℚ) :
    Fin (PET1RationalEps.weights program eps 0).headCount :=
  ⟨0, by change 0 < 2; decide⟩

theorem eps_tail_zeroWO (program : PEFixedMachine.Program q m) (eps : ℚ) (j : Fin 4) :
    (PET1RationalEps.weights program eps j.succ).WO = 0 := by
  fin_cases j <;> rfl

/-- All layers before cleanup, in the standard evaluator's order. -/
def generalStages (program : PEFixedMachine.Program q m) (eps : ℚ) :
    List (LayerWeights (width q m + width q m) × Fin 5) :=
  [(PET1RationalEps.weights program eps 0, 0), (PET1RationalEps.weights program eps 1, 1),
    (PET1RationalEps.weights program eps 2, 2), (PET1RationalEps.weights program eps 3, 3)]

theorem generalStages_eq (program : PEFixedMachine.Program q m) (eps : ℚ) :
    generalStages program eps = targetStages (hp q m) (radical q m) (PET1RationalEps.gain q m eps)
      (m : ℚ) (initTag program) (rightBasis program) (wiring program).detect (wiring program).select
      ((wiring program).commit (initSlot q m)) 0 1 2 3 := rfl

set_option maxHeartbeats 2500000 in
theorem eps_terminal_eq_generated (program : PEFixedMachine.Program q m)
    (R : Fin 5 → ℚ) (eps : ℚ) (a len dmax : Nat)
    (past : RowCache (PET1RationalEps.weights program eps) N) (x : Fin (width q m + width q m) → ℚ) (c : ℚ) :
    terminalInput (PET1RationalEps.weights program eps) R (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j))
      eps true a 2 len dmax past (shifted x c) =
    generatedCleanupInput (hp q m) (radical q m) (R 0) eps x c a len dmax
      (fun _ => modelEvalConstant (PET1RationalEps.weights program eps) eps R)
      (fun _ => modelFactors (PET1RationalEps.weights program eps) eps R) 0 (past 0 (epsActive program eps))
      (generalStages program eps) 4 := by
  let net := PET1RationalEps.weights program eps
  let b (j : Fin 5) := LayerBiases.zero (net j)
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let plan := planAtRow a len (N+1) dmax C M
  let z := shifted x c
  let r := rationalFirstResidual (hp q m) (radical q m) (R 0) x c a len dmax (fun _ => C)
    (fun _ => M) 0 (past 0 (epsActive program eps))
  let applyLayer (j : Fin 5) (u : Fin (width q m + width q m) → ℚ) :=
    (rationalLayer net R j (b j) eps true a 2 len dmax (past j) u).2
  have first : applyLayer 0 z = rationalLayerTail (net 0) (b 0) eps (plan 0) false r := by
    let W := PEFirstLayerWeights.weights (hp q m) (radical q m) (PET1RationalEps.gain q m eps) (m : ℚ)
      (initTag program) (rightBasis program)
    let out (h : Fin 2) : Fin (PEFirstLayerWeights.heads (hp q m) (radical q m) h).valueDim → ℚ :=
      (certifiedProjectedOnline (W.heads h) (R 0) z true a 2 len dmax C M 0 (past 0 h)).2
    change rationalLayerTail W (LayerBiases.zero W) eps (plan 0) false
      (z + rationalAffine W.WO 0 (concatHeads W.valueDims out)) = _
    rw [firstWO_rational (hp q m) (radical q m) (PET1RationalEps.gain q m eps) (m : ℚ)
      (initTag program) (rightBasis program) out]
    rfl
  have pureTail (j : Fin 4) (hj : j.val < 3) (u : Fin (width q m + width q m) → ℚ) :
      applyLayer j.succ u = rationalLayerTail (net j.succ) (b j.succ) eps (plan j.succ) false u := by
    unfold applyLayer
    rw [rationalLayer_zeroWO net R b eps true a 2 len dmax j.succ _ _
      (eps_tail_zeroWO program eps j) rfl]
    have h : decide (j.succ.val+1 = 5) = false := by simp; omega
    rw [h]
    rfl
  change normalizeWithPlan (plan 4) false eps (applyLayer 3 (applyLayer 2 (applyLayer 1
    (applyLayer 0 z)))) = _
  rw [first,
    show (3 : Fin 5) = (2 : Fin 4).succ from rfl, pureTail (2 : Fin 4) (by decide),
    show (2 : Fin 5) = (1 : Fin 4).succ from rfl, pureTail (1 : Fin 4) (by decide),
    show (1 : Fin 5) = (0 : Fin 4).succ from rfl, pureTail (0 : Fin 4) (by decide)]
  rfl


theorem eps_step_write (program : PEFixedMachine.Program q m) (R : Fin 5 → ℚ)
    (eps : ℚ) (a n dmax : Nat) {prev : State (PET1RationalEps.weights program eps) N}
    {next : State (PET1RationalEps.weights program eps) (N+1)} {input : Input (width q m + width q m)}
    {x : Fin (width q m + width q m) → ℚ} (hg : OnBirthGrid prev)
    (hx : input.prepare prev.hidden = some x)
    (hs : step R (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps true a 2 n dmax
      prev input = some next) :
    let C := modelEvalConstant (PET1RationalEps.weights program eps) eps R
    let M := modelFactors (PET1RationalEps.weights program eps) eps R
    let z := terminalInput (PET1RationalEps.weights program eps) R
      (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps true a 2 n dmax prev.cache x
    next.hidden = some (runWrite (layout program) (PET1RationalEps.gain q m eps) eps z a n (N+1) dmax
      (fun _ => C) (fun _ => M) 4) := by
  have hh := step_hidden_terminal (PET1RationalEps.weights program eps) R
    (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps true a 2 n dmax hg hx hs
    (eps_tail_zeroWO program eps (3 : Fin 4)) rfl
  let W := (PEFixedBudgets.cleanupCircuit (layout program)).layer (PET1RationalEps.gain q m eps)
  let C := modelEvalConstant (PET1RationalEps.weights program eps) eps R
  let M := modelFactors (PET1RationalEps.weights program eps) eps R
  let plan := headWritePlan true (rowPrecision a 2 n (N+1)) dmax C M (4 : Fin 5)
  let z := terminalInput (PET1RationalEps.weights program eps) R
      (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps true a 2 n dmax prev.cache x
  change next.hidden = some (normalizeWithPlan plan true eps (ffnResidual W (LayerBiases.zero W) z)) at hh
  rw [standardCleanup_ffn] at hh
  exact hh

/-- The active head appends the actual current input projection, retaining
all older entries in their original order. -/
theorem eps_step_activeCache (program : PEFixedMachine.Program q m) (R : Fin 5 → ℚ)
    (eps : ℚ) (a n dmax : Nat) {prev : State (PET1RationalEps.weights program eps) N}
    {next : State (PET1RationalEps.weights program eps) (N+1)} {input : Input (width q m + width q m)}
    (x : Fin (width q m + width q m) → ℚ) (c : ℚ) (hg : OnBirthGrid prev)
    (hx : input.prepare prev.hidden = some (PEGeometricNumeric.shifted x c))
    (hs : step R (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps true a 2 n dmax
      prev input = some next) :
    next.cache 0 (epsActive program eps) =
      (PEGeometricNumeric.firstHead (by have := hp q m; omega) (radical q m) (R 0) x c a n dmax
        (fun _ => modelEvalConstant (PET1RationalEps.weights program eps) eps R)
        (fun _ => modelFactors (PET1RationalEps.weights program eps) eps R) 0 (prev.cache 0 (epsActive program eps))).1 := by
  have hbirth := step_current_projectedKV (PET1RationalEps.weights program eps) R
    (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps true a 2 n dmax hg hx hs
    0 (epsActive program eps)
  have hkeep := (step_cache_spec R (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps
    true a 2 n dmax hg hs).1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hbirth.trans (writeCache_current _ _ _).symm
  · exact (hkeep 0 (epsActive program eps) j).1.trans (writeCache_old _ _ _ _).symm

end CoconutDecember.PET1StandardRun.RationalRun

namespace CoconutDecember.PET1StandardRun.RationalRun

open PEB4StandardEOSHandoff PEB4CompactRuleWiring PEJ5KVOnline
open PEJ6OnlineTrajectoryError PEJ6StandardOnlineTrajectory
open PERunInductionStep PERunWeighted
open scoped BigOperators

variable {q m n : ℕ}

abbrev RunState (P : PEFixedMachine.Program q m) (eps : ℚ) (n t : ℕ) :=
  State (PET1RationalEps.weights P eps) (n+2+t)

/-- Completed numerical hidden row, at its own absolute stored precision. -/
structure StoredRow {p : ℕ} (l : PECleanup.Layout p) (a n i : ℕ) (control : Fin p)
    (x : Fin (p+p) → ℚ) : Prop where
  fields : PERunFeedback.StoredFields l control (asReal x)
  carrier : 1/4 ≤ PEFirstFeedback.positive (asReal x) l.carrier
  zeros : PERunCachedWrite.SourceZero x
  paired : dist (WithLp.toLp 2 (PECleanup.comparison (asReal x)) : EuclideanSpace ℝ (Fin (p+p)))
    (I10.realVector x) ≤ Real.sqrt (p+p : ℕ) * PERunPrecision.rowErrorUnit a n i

abbrev RowStored (P : PEFixedMachine.Program q m) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) (t : ℕ) (x : RunVec q m) :=
  StoredRow (layout P) a n (n+2+t) (runConfig P hm word t).1.val x

def feedbackAdvance (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (word : Fin n → Bool)
    (t : ℕ) (s : RunState P eps n t) : Option (RunState P eps n (t+1)) :=
  let model := PET1RationalEps.standardModel P eps a word
  PEJ5KVOnline.step (standardRadius model (compactBase m) (n+2+t)) model.bias model.eps true
    model.a model.k0 model.len model.dmax s
    (.feedback (standardOffset model (compactBase m) (PEFixedBudgets.base_gt_one m) (n+2+t)))

theorem feedbackAdvance_run (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (word : Fin n → Bool)
    {t : ℕ} {s : RunState P eps n t} (hr : PET1RationalEps.run P eps a word (n+2+t) = some s) :
    PET1RationalEps.run P eps a word (n+2+(t+1)) = feedbackAdvance P eps a word t s := by
  let p := PET1RationalEps.standardEvaluator P eps a word
  let inputs := fun k => numericInput (p.mode k) (p.offset k)
  change (PET1RationalEps.run P eps a word (n+2+t)).bind (fun prev =>
    PEJ5KVOnline.step (p.radii (n+2+t)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax prev (inputs (n+2+t))) = _
  have hi : inputs (n+2+t) = .feedback (p.offset (n+2+t)) := by
    change numericInput (standardMode (PET1RationalEps.standardModel P eps a word) (n+2+t)) _ = _
    rw [PET1RationalEps.mode_feedback P eps a word (by omega)]
    rfl
  rw [hr, Option.bind_some, hi]
  rfl

theorem compactPrefix_grid (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (word : Fin n → Bool)
    {i : ℕ} {s : State (PET1RationalEps.weights P eps) i} (hr : PET1RationalEps.run P eps a word i = some s) :
    OnBirthGrid s := by
  let p := PET1RationalEps.standardEvaluator P eps a word
  exact runOnline_onGrid (PET1RationalEps.weights P eps) p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
    (fun k => numericInput (p.mode k) (p.offset k)) i hr

theorem feedbackAdvance_cache (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (word : Fin n → Bool)
    {t : ℕ} {s : RunState P eps n t} {next : RunState P eps n (t+1)}
    (hg : OnBirthGrid s) (hs : feedbackAdvance P eps a word t s = some next) :
    (∀ j h i, next.cache j h i.castSucc = s.cache j h i ∧ next.birth j h i.castSucc = s.birth j h i) ∧
      OnBirthGrid next := by
  let p := PET1RationalEps.standardEvaluator P eps a word
  have hx := step_cache_spec (p.radii (n+2+t)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax hg hs
  exact ⟨hx.1, hx.2.2⟩

/-- B.4 supplies the initial weighted half-budget. The physical cleanup seed only
has to establish its stored fields and its active cache values at the actual EOS. -/
theorem compact_run_seed (P : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) (ha : PET1RationalEps.precisionFloor P eps ≤ a) (Good : (t : ℕ) → RunState P eps n t → Prop)
    (seed : ∀ (s : RunState P eps n 0) (x : RunVec q m), PET1RationalEps.run P eps a word (n+2) = some s →
      s.hidden = some x → RowStored P a hm word 0 x ∧ Good 0 s) :
    ∃ (s : RunState P eps n 0) (x : RunVec q m), PET1RationalEps.run P eps a word (n+2) = some s ∧
      s.hidden = some x ∧ RowStored P a hm word 0 x ∧ Good 0 s ∧
      runStackError P hm word 0 x ≤ PERunStep.stackRadius m / 2 := by
  obtain ⟨s, _, _, x, hs, _, _, _, hx, _, he, _⟩ := PET1RationalEps.eos_run_margins P eps heps a word hm ha
  have seed' := seed s x hs hx
  exact ⟨s, x, hs, hx, seed'.1, seed'.2, he⟩

abbrev Initial (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) (Good : (t : ℕ) → RunState P eps n t → Prop) : Prop :=
  ∃ (s : RunState P eps n 0) (x : RunVec q m), PET1RationalEps.run P eps a word (n+2) = some s ∧
      s.hidden = some x ∧ RowStored P a hm word 0 x ∧ Good 0 s ∧
      runStackError P hm word 0 x ≤ PERunStep.stackRadius m / 2

abbrev Advance (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) (C : ℝ) (Good : (t : ℕ) → RunState P eps n t → Prop) : Prop :=
  ∀ t (s : RunState P eps n t) (x : RunVec q m), PET1RationalEps.run P eps a word (n+2+t) = some s →
      s.hidden = some x → RowStored P a hm word t x → Good t s → OnBirthGrid s →
      runStackError P hm word t x ≤ PERunStep.stackRadius m →
      ∃ (next : RunState P eps n (t+1)) (y : RunVec q m), feedbackAdvance P eps a word t s = some next ∧
        next.hidden = some y ∧ RowStored P a hm word (t+1) y ∧ Good (t+1) next ∧
        runStackError P hm word (t+1) y ≤ runStackError P hm word t x + runCharge C m a n t

/-- One transition consumes the complete frozen state, and the hypothesis only has a
local weighted increment. The K.2 sum pays for all later increments. -/
theorem standard_run_prefix (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) (C : ℝ) (Good : (t : ℕ) → RunState P eps n t → Prop)
    (budget : ∀ t, (∑ j ∈ Finset.range t, runCharge C m a n j) ≤ PERunStep.stackRadius m / 2)
    (base : Initial P eps a hm word Good)
    (advance : Advance P eps a hm word C Good) :
    ∀ t, ∃ (s : RunState P eps n t) (x : RunVec q m), PET1RationalEps.run P eps a word (n+2+t) = some s ∧
      s.hidden = some x ∧ RowStored P a hm word t x ∧ Good t s ∧ OnBirthGrid s ∧
      runStackError P hm word t x ≤ PERunStep.stackRadius m / 2 + ∑ j ∈ Finset.range t, runCharge C m a n j := by
  intro t
  induction t with
  | zero =>
    obtain ⟨s, x, hr, hx, hstore, hg, he⟩ := base
    exact ⟨s, x, hr, hx, hstore, hg, compactPrefix_grid P eps a word hr, by simpa using he⟩
  | succ t ih =>
    obtain ⟨s, x, hr, hx, hstore, hg, hgrid, he⟩ := ih
    have hrad := budget t
    obtain ⟨v, y, hs, hy, hnext, hg', he'⟩ := advance t s x hr hx hstore hg hgrid (by linarith)
    refine ⟨v, y, (feedbackAdvance_run P eps a word hr).trans hs, hy, hnext, hg',
      (feedbackAdvance_cache P eps a word hgrid hs).2, ?_⟩
    rw [Finset.sum_range_succ]
    linarith

theorem runStored_threshold (P : PEFixedMachine.Program q m) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) {t : ℕ} {x : RunVec q m} (hs : RowStored P a hm word t x)
    (high : ℚ) (hpos : 0 < high) (hmax : high ≤ 1/4) :
    high ≤ PEObservation.readout (layout P) x ↔ (runConfig P hm word t).1.val ∈ (layout P).accepting := by
  apply PEObservation.reachesThreshold_iff _ _ _ high hpos
  · have hc := hs.carrier
    change (1/4 : ℝ) ≤ (x (Fin.castAdd _ (layout P).carrier) : ℝ) at hc
    apply hmax.trans
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hc
  · have ha := hs.fields.accept
    change (x (Fin.castAdd _ (layout P).accept) : ℝ) = if (runConfig P hm word t).1.val ∈ (layout P).accepting
      then (x (Fin.castAdd _ (layout P).carrier) : ℝ) else 0 at ha
    unfold PEObservation.readout
    split at ha <;> rename_i h <;> simp only [h, if_true, if_false] <;> exact_mod_cast ha

/-- Check the current complete hidden, then advance the same cached state once on a miss. -/
def scanStandard (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (word : Fin n → Bool) (high : ℚ) :
    (fuel t : ℕ) → RunState P eps n t → Option ℕ
  | 0, t, s => s.hidden.bind fun x => if high ≤ PEObservation.readout (layout P) x then some t else none
  | k+1, t, s => s.hidden.bind fun x => if high ≤ PEObservation.readout (layout P) x then some t
      else (feedbackAdvance P eps a word t s).bind (scanStandard P eps a word high k (t+1))

def standardFirstAccepted (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (word : Fin n → Bool)
    (H : ℕ) (high : ℚ) : Option ℕ :=
  (PET1RationalEps.run P eps a word (n+2)).bind (scanStandard P eps a word high H 0)

theorem scanStandard_some (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (hm : 2 ≤ m) (word : Fin n → Bool)
    (rows : ∀ t, ∃ (s : RunState P eps n t) (x : RunVec q m), PET1RationalEps.run P eps a word (n+2+t) = some s ∧
      s.hidden = some x ∧ RowStored P a hm word t x)
    (high : ℚ) (hpos : 0 < high) (hmax : high ≤ 1/4) (fuel t hit : ℕ) (s : RunState P eps n t)
    (hr : PET1RationalEps.run P eps a word (n+2+t) = some s) :
    let A := fun j => (runConfig P hm word j).1.val ∈ (layout P).accepting
    scanStandard P eps a word high fuel t s = some hit ↔
      t ≤ hit ∧ hit ≤ t+fuel ∧ A hit ∧ ∀ j, t ≤ j → j < hit → ¬ A j := by
  let A := fun j => (runConfig P hm word j).1.val ∈ (layout P).accepting
  change _ ↔ t ≤ hit ∧ hit ≤ t+fuel ∧ A hit ∧ ∀ j, t ≤ j → j < hit → ¬ A j
  induction fuel generalizing t with
  | zero =>
    obtain ⟨v, x, hv, hx, store⟩ := rows t
    have same := Option.some.inj (hv.symm.trans hr)
    subst v
    have test : high ≤ PEObservation.readout (layout P) x ↔ A t := runStored_threshold P a hm word store high hpos hmax
    simp only [scanStandard, hx, Option.bind_some, test, Nat.add_zero]
    by_cases h : A t
    · rw [if_pos h, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl, le_rfl, h, fun j hj hj' => by omega⟩
      · rintro ⟨lo, hi, _⟩
        omega
    · rw [if_neg h]
      constructor
      · intro e
        cases e
      · rintro ⟨lo, hi, ah, _⟩
        have eq : hit = t := by omega
        exact (h (eq ▸ ah)).elim
  | succ k ih =>
    obtain ⟨v, x, hv, hx, store⟩ := rows t
    have same := Option.some.inj (hv.symm.trans hr)
    subst v
    have test : high ≤ PEObservation.readout (layout P) x ↔ A t := runStored_threshold P a hm word store high hpos hmax
    simp only [scanStandard, hx, Option.bind_some, test]
    by_cases h : A t
    · rw [if_pos h, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl, by omega, h, fun j hj hj' => by omega⟩
      · rintro ⟨lo, _, _, before⟩
        by_contra ne
        exact before t le_rfl (by omega) h
    · obtain ⟨next, _, hn, _⟩ := rows (t+1)
      have hs := (feedbackAdvance_run P eps a word hr).symm.trans hn
      rw [if_neg h, hs, Option.bind_some, ih (t+1) next hn]
      constructor
      · rintro ⟨lo, hi, ah, before⟩
        refine ⟨by omega, by omega, ah, fun j hj hj' => ?_⟩
        by_cases eq : j = t
        · exact eq ▸ h
        · exact before j (by omega) hj'
      · rintro ⟨lo, hi, ah, before⟩
        have ne : hit ≠ t := fun e => h (e ▸ ah)
        exact ⟨by omega, by omega, ah, fun j hj => before j (by omega)⟩

theorem standardFirstAccepted_some (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (hm : 2 ≤ m) (word : Fin n → Bool)
    (rows : ∀ t, ∃ (s : RunState P eps n t) (x : RunVec q m), PET1RationalEps.run P eps a word (n+2+t) = some s ∧
      s.hidden = some x ∧ RowStored P a hm word t x)
    (high : ℚ) (hpos : 0 < high) (hmax : high ≤ 1/4) (H hit : ℕ) :
    let A := fun t => (runConfig P hm word t).1.val ∈ (layout P).accepting
    standardFirstAccepted P eps a word H high = some hit ↔ hit ≤ H ∧ A hit ∧ ∀ j < hit, ¬ A j := by
  obtain ⟨s, _, hs, _⟩ := rows 0
  change PET1RationalEps.run P eps a word (n+2) = some s at hs
  simpa [standardFirstAccepted, hs] using scanStandard_some P eps a hm word rows high hpos hmax H 0 hit s hs

theorem standardFirstAccepted_none (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (hm : 2 ≤ m) (word : Fin n → Bool)
    (rows : ∀ t, ∃ (s : RunState P eps n t) (x : RunVec q m), PET1RationalEps.run P eps a word (n+2+t) = some s ∧
      s.hidden = some x ∧ RowStored P a hm word t x)
    (high : ℚ) (hpos : 0 < high) (hmax : high ≤ 1/4) (H : ℕ) :
    standardFirstAccepted P eps a word H high = none ↔
      ∀ j ≤ H, (runConfig P hm word j).1.val ∉ (layout P).accepting := by
  classical
  let A := fun j => (runConfig P hm word j).1.val ∈ (layout P).accepting
  have spec := standardFirstAccepted_some P eps a hm word rows high hpos hmax H
  constructor
  · intro h j hj ha
    have existsA : ∃ i, A i := ⟨j, ha⟩
    have first := (spec (Nat.find existsA)).2
      ⟨(Nat.find_min' existsA ha).trans hj, Nat.find_spec existsA, fun _ hj' => Nat.find_min existsA hj'⟩
    rw [h] at first
    contradiction
  · intro noneThrough
    cases he : standardFirstAccepted P eps a word H high with
    | none => rfl
    | some j =>
      obtain ⟨hj, hhit, _⟩ := (spec j).1 he
      exact (noneThrough j hj hhit).elim

theorem standardFirstAccepted_machine {Q Γ : Type*} [DecidableEq Γ] {k : ℕ}
    (M : PEFixedMachine.Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k) (eps : ℚ) (a : ℕ)
    (word : Fin n → Bool) (high : ℚ) (hpos : 0 < high) (hmax : high ≤ 1/4) (H hit : ℕ) :
    let P := M.compileWith eQ eΓ
    (∀ t, ∃ (s : RunState P eps n t) (x : RunVec q (k+2)), PET1RationalEps.run P eps a word (n+2+t) = some s ∧
      s.hidden = some x ∧ RowStored P a (by omega) word t x) →
    (standardFirstAccepted P eps a word H high = some hit ↔ hit ≤ H ∧
      (M.run (M.start word) hit).state ∈ M.accepting ∧ ∀ j < hit, (M.run (M.start word) j).state ∉ M.accepting) := by
  dsimp only
  intro rows
  have href (j : ℕ) := PEB4CompactEOSDriver.reference_accepting_iff M eQ eΓ word j
  dsimp only at href
  simpa only [runConfig, href] using standardFirstAccepted_some (M.compileWith eQ eΓ) eps a
    (by omega) word rows high hpos hmax H hit


theorem readout_zero_of_reject {p : ℕ} {l : PECleanup.Layout p} {a n i : ℕ} {control : Fin p}
    {x : Fin (p+p) → ℚ} (hs : StoredRow l a n i control x) (hn : control ∉ l.accepting) :
    PEObservation.readout l x = 0 := by
  have h := hs.fields.accept
  rw [if_neg hn] at h
  change (PEObservation.readout l x : ℝ) = 0 at h
  exact_mod_cast h

/-- All finite calls use the same coefficient. A bounded miss on the source
machine forces the actual completed readout to be zero at every queried time. -/
theorem machine_gap {Q Γ : Type*} [DecidableEq Γ] {k : ℕ}
    (M : PEFixedMachine.Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k) (eps : ℚ) (a : ℕ)
    (word : Fin n → Bool) (low high : ℚ) (hlo : 0 ≤ low) (hgap : low < high) (hmax : high ≤ 1/4) :
    let P := M.compileWith eQ eΓ
    (∀ t, ∃ (s : RunState P eps n t) (x : RunVec q (k+2)), PET1RationalEps.run P eps a word (n+2+t) = some s ∧
      s.hidden = some x ∧ RowStored P a (by omega) word t x) →
    ((∃ H hit, standardFirstAccepted P eps a word H high = some hit) ↔
      ∃ t, (M.run (M.start word) t).state ∈ M.accepting) ∧
    (∀ H, (∀ t ≤ H, (M.run (M.start word) t).state ∉ M.accepting) →
      standardFirstAccepted P eps a word H high = none ∧
      ∀ t ≤ H, ∀ (s : RunState P eps n t) (x : RunVec q (k+2)),
        PET1RationalEps.run P eps a word (n+2+t) = some s → s.hidden = some x →
        PEObservation.readout (layout P) x ≤ low) := by
  classical
  dsimp only
  intro rows
  let P := M.compileWith eQ eΓ
  let A := fun t => (M.run (M.start word) t).state ∈ M.accepting
  have hpos := hlo.trans_lt hgap
  have spec := fun H hit => standardFirstAccepted_machine M eQ eΓ eps a word high hpos hmax H hit rows
  have href (t : ℕ) := PEB4CompactEOSDriver.reference_accepting_iff M eQ eΓ word t
  constructor
  · constructor
    · rintro ⟨H, hit, h⟩
      exact ⟨hit, ((spec H hit).1 h).2.1⟩
    · intro h
      change ∃ t, A t at h
      refine ⟨Nat.find h, Nat.find h, (spec _ _).2 ⟨le_rfl, Nat.find_spec h, ?_⟩⟩
      exact fun _ hj => Nat.find_min h hj
  · intro H hmiss
    have hn (t : ℕ) (ht : t ≤ H) : (runConfig P (by omega) word t).1.val ∉ (layout P).accepting :=
      fun ha => hmiss t ht ((href t).mp ha)
    refine ⟨(standardFirstAccepted_none P eps a (by omega) word rows high hpos hmax H).2 hn, ?_⟩
    intro t ht s x hs hx
    obtain ⟨s', y, hs', hy, stored⟩ := rows t
    have he := Option.some.inj (hs'.symm.trans hs)
    subst s'
    have he := Option.some.inj (hy.symm.trans hx)
    subst y
    exact (readout_zero_of_reject stored (hn t ht)).le.trans hlo

theorem machine_gap_of_steps {Q Γ : Type*} [DecidableEq Γ] {k : ℕ}
    (M : PEFixedMachine.Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k) (eps : ℚ) (a : ℕ)
    (word : Fin n → Bool) (low high : ℚ) (hlo : 0 ≤ low) (hgap : low < high) (hmax : high ≤ 1/4) :
    let P := M.compileWith eQ eΓ
    ∀ (C : ℝ) (Good : (t : ℕ) → RunState P eps n t → Prop),
    (∀ t, (∑ j ∈ Finset.range t, runCharge C (k+2) a n j) ≤ PERunStep.stackRadius (k+2) / 2) →
    Initial P eps a (by omega) word Good → Advance P eps a (by omega) word C Good →
    ((∃ H hit, standardFirstAccepted P eps a word H high = some hit) ↔
      ∃ t, (M.run (M.start word) t).state ∈ M.accepting) ∧
    (∀ H, (∀ t ≤ H, (M.run (M.start word) t).state ∉ M.accepting) →
      standardFirstAccepted P eps a word H high = none ∧
      ∀ t ≤ H, ∀ (s : RunState P eps n t) (x : RunVec q (k+2)),
        PET1RationalEps.run P eps a word (n+2+t) = some s → s.hidden = some x →
        PEObservation.readout (layout P) x ≤ low) := by
  dsimp only
  intro C Good budget base advance
  apply machine_gap M eQ eΓ eps a word low high hlo hgap hmax
  intro t
  obtain ⟨s, x, hr, hx, stored, _⟩ := standard_run_prefix (M.compileWith eQ eΓ) eps a (by omega)
    word C Good budget base advance t
  exact ⟨s, x, hr, hx, stored⟩



end CoconutDecember.PET1StandardRun.RationalRun

namespace CoconutDecember.PET1StandardRun.GeneralEOSSeed

open I4 I10 J5 PldrLlm PEFixedMachine PEFixedRuleKeys PEJ5KVOnline PEJ5KVRow
open PEJ6OnlineTrajectoryError PEBirthRange PEB4CompactRuleWiring PEB4StandardEOSHandoff
open A7 PECleanup PEEOSPhase PETargetGroup PETargetTail PETargetEOS PEEOSReferenceLoad PEGeometricNumeric
open PET1RationalEps
open scoped BigOperators

variable {q m n : Nat}

private theorem width_ge (q m : Nat) : 5 ≤ halfWidth q m :=
  PEB4FiniteLayout.width_five q m (ruleCount q m)

private abbrev radical (q m : Nat) := PEB4FiniteLayout.root q m (ruleCount q m)

private def primaryHead (program : PEFixedMachine.Program q m) (eps : ℚ) :
    Fin (PET1RationalEps.weights program eps 0).headCount :=
  ⟨0, by change 0 < 2; decide⟩



open PEGeometricLoadQ

private theorem firstLayer_eos {p : Nat} (hp : 5 ≤ p) (r : Nat)
    (hr : 0 < r) (hsquare : p = r^2) (l : Layout p) (q0 init : Fin p) (eps K m : ℚ)
    (B : ℝ) (word : Fin n → Bool)
    (past : RealLayerCache (PEFirstLayerWeights.weights hp r K m (initTagQ l q0 init)
      (unitQ l.rightStack)) (n+1))
    (hcache : past (show Fin _ from (0 : Fin 2)) = fun k : Fin (n+1) =>
      canonicalKV (by omega : 3 ≤ p) r m B k.val
      (PEGeometricReference.prompt word k.castSucc)) :
    let obs := PEGeometricReference.observations m B word
    realLayerHidden (PEFirstLayerWeights.weights hp r K m (initTagQ l q0 init) (unitQ l.rightStack))
      (LayerBiases.zero _) eps past
      (WithLp.toLp 2 (PEGeometricReference.physicalInput (by omega : 3 ≤ p) m B (n+1) .eos)) =
    WithLp.toLp 2 (readBlock hp l q0 init eps K m (PEGeometricReference.offset B (n+1)) obs.1 obs.2) := by
  let W := PEFirstLayerWeights.weights hp r K m (initTagQ l q0 init) (unitQ l.rightStack)
  let x := WithLp.toLp 2 (PEGeometricReference.physicalInput (by omega : 3 ≤ p) m B (n+1) .eos)
  let obs := PEGeometricReference.observations m B word
  let out (h : Fin 2) : RealVector (PEFirstLayerWeights.heads hp r h).valueDim :=
    realHead (PEFirstLayerWeights.heads hp r h) (past h) x
  have lane (i : Fin p) : out 0 i =
      if i = digitLane (by omega : 3 ≤ p) then obs.1 else
      if i = bosLane (by omega : 3 ≤ p) then obs.2 else 0 := by
    change realHead (PEGeometricNumeric.weights (by omega : 3 ≤ p) r) (past (0 : Fin 2)) x i = _
    rw [hcache]
    exact realHead_eos_lanes _ r hr hsquare m B word i
  have sep : digitLane (by omega : 3 ≤ p) ≠ bosLane (by omega : 3 ≤ p) := by
    intro h
    have hv := congrArg Fin.val h
    simp [digitLane, bosLane] at hv
  have hn : out 0 (digitLane (by omega : 3 ≤ p)) = obs.1 := by
    have h := lane (digitLane (by omega : 3 ≤ p))
    simp only [if_true] at h
    exact h
  have hb : out 0 (bosLane (by omega : 3 ≤ p)) = obs.2 := by
    have h := lane (bosLane (by omega : 3 ≤ p))
    simp only [if_neg (Ne.symm sep), if_true] at h
    exact h
  have hres : x + WithLp.toLp 2 (pair (PEBirthRange.observations (obsNSlot hp) (obsBSlot hp)
      obs.1 obs.2)) = WithLp.toLp 2
      (fun i => pair (eosHalf hp obs.1 obs.2) i + PEGeometricReference.offset B (n+1)) := by
    ext i
    let obsHalf := PEBirthRange.observations (obsNSlot hp) (obsBSlot hp) obs.1 obs.2
    have hh : PEGeometricReference.rawHalf (by omega : 3 ≤ p) m .eos + obsHalf =
        eosHalf hp obs.1 obs.2 := rfl
    change (pair (PEGeometricReference.rawHalf (by omega : 3 ≤ p) m .eos) i +
      PEGeometricReference.offset B (n+1)) + pair obsHalf i =
      pair (eosHalf hp obs.1 obs.2) i + PEGeometricReference.offset B (n+1)
    rw [← hh]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [pair, Fin.append_left, Fin.append_right, Pi.add_apply] <;> ring
  dsimp only
  change exactLayerTail W (LayerBiases.zero _) eps
    (x + affineProjection W.WO 0 (concatHeads W.valueDims (fun h => WithLp.ofLp (out h)))) = _
  rw [firstWO_observations hp r K m (initTagQ l q0 init) (unitQ l.rightStack) out, hn, hb, hres,
    exactLayerTail, PEFirstLayerWeights.exactFfnResidual_eq, initTagQ_cast, unitQ_cast]
  rfl


private theorem compactBase_real (m : Nat) : (compactBase m : ℝ) = PETargetDetect.stackBase m := by
  simp [compactBase, PEFixedBudgets.base, PETargetDetect.stackBase]

private theorem ideal_firstLayer (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat)
    (word : Fin n → Bool) {prev : RealState (PET1RationalEps.weights program eps) (n+1)}
    (hprev : idealRun (standardEvaluator program eps a word) (n+1) = some prev) :
    let obs := PEGeometricReference.observations m (PETargetDetect.stackBase m) word
    realLayerHidden (PET1RationalEps.weights program eps 0) (LayerBiases.zero _) eps (prev.cache 0)
      (promptExactInput (q := q) (m := m) word (Fin.last (n+1))) =
      WithLp.toLp 2 (readBlock (width_ge q m) (layout program) (PEB4CompactEOSDriver.initialControl program).val
        (PEB4CompactEOSDriver.initSlot q m) eps (PET1RationalEps.gain q m eps)
        m (PEGeometricReference.offset (PETargetDetect.stackBase m) (n+1)) obs.1 obs.2) := by
  have hrad : 0 < radical q m := by unfold radical PEB4FiniteLayout.root; omega
  have hsq : halfWidth q m = radical q m ^ 2 := rfl
  have hc : prev.cache 0 (primaryHead program eps) = fun k =>
      canonicalKV (p := halfWidth q m) (Nat.le_trans (by decide : 3 ≤ 5) (width_ge q m))
        (radical q m) m (PETargetDetect.stackBase m)
        k.val (PEGeometricReference.prompt word k.castSucc) := by
    funext k
    have h := ideal_cache_prompt program eps a word (by omega : n+1 ≤ n+2) hprev k
    change prev.cache 0 (primaryHead program eps) k =
      realProjectKV _ (WithLp.toLp 2 (PEGeometricReference.physicalInput _ m (compactBase m : ℝ)
        k.val (PEGeometricReference.prompt word k.castSucc))) at h
    rw [compactBase_real] at h
    exact h
  have hx : promptExactInput (q := q) (m := m) word (Fin.last (n+1)) = WithLp.toLp 2
      (PEGeometricReference.physicalInput (Nat.le_trans (by decide : 3 ≤ 5) (width_ge q m)) m
        (PETargetDetect.stackBase m) (n+1) .eos) := by
    unfold promptExactInput
    rw [PEGeometricEOSRun.last_is_eos, compactBase_real, Fin.val_last]
  dsimp only
  rw [hx]
  have hm' := firstLayer_eos (width_ge q m) (radical q m) hrad hsq (layout program)
    (PEB4CompactEOSDriver.initialControl program).val (PEB4CompactEOSDriver.initSlot q m)
    eps (PET1RationalEps.gain q m eps) (m : ℚ) (PETargetDetect.stackBase m) word (prev.cache 0)
    (by
      simp only [Rat.cast_natCast]
      exact hc)
  simp only [Rat.cast_natCast] at hm'
  exact hm'

private abbrev compactPhase (program : PEFixedMachine.Program q m) :
    PhaseLayout (layout program) (PEB4CompactEOSDriver.initSlot q m) :=
  PEB4FiniteLayout.phaseLayout (Equiv.refl (Fin q)) program.accepting

private theorem tail_zeroWO (program : PEFixedMachine.Program q m) (eps : ℚ) (j : Fin 4) :
    (PET1RationalEps.weights program eps j.succ).WO = 0 := by
  fin_cases j <;> rfl


private theorem readBlock_entrance {p m s : Nat} (hp : 5 ≤ p) {l : Layout p}
    (w : Wiring l m s) {init q : Fin p} (ok : PhaseLayout l init) (hq : q ∈ l.controls)
    (hm : 2 ≤ m) (input : Fin n → Bool) (eps : ℚ) (heps : 0 < eps) :
    let B : ℝ := PETargetDetect.stackBase m
    let K : ℚ := PEEOSScaleBudget.fixedGain p eps (PETargetDetect.stackBase m)
    let obs := PEGeometricReference.observations m B input
    let read := readBlock hp l q init eps K m (PEGeometricReference.offset B (n+1)) obs.1 obs.2
    let committed := layers w.detect w.select (w.commit init) K eps (WithLp.toLp 2 read)
    let v := phaseState l q l.run (PEGeometricReference.stackEncoding B input)
    ∃ γ : ℝ, 0 < γ ∧ γ⁻¹^2 ≤ halfMoment v + 2 * (eps : ℝ) ∧ γ⁻¹^2 ≤ 1 + 2 * (eps : ℝ) ∧
      exactNormalize eps committed = WithLp.toLp 2 (γ • pair v) := by
  let B : ℚ := PETargetDetect.stackBase m
  let K : ℚ := PEEOSScaleBudget.fixedGain p eps B
  let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) input
  let v := phaseState l q l.run S
  have : NeZero p := ⟨by omega⟩
  have hBR : (B : ℝ) = PETargetDetect.stackBase m := by simp [B, PETargetDetect.stackBase]
  have hB : (3 : ℚ) ≤ B := by
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    dsimp [B, PETargetDetect.stackBase]
    linarith
  have hBR3 : (3 : ℝ) ≤ PETargetDetect.stackBase m := hBR ▸ (by exact_mod_cast hB : (3 : ℝ) ≤ B)
  have hK : 0 < K := by dsimp only [K]; exact_mod_cast PEEOSScaleBudget.fixedGain_pos p eps B
  obtain ⟨hInit, hRun⟩ := PERunEOSBase.eos_required_slots ok hq
  have hload := PEEOSScaleBudget.fixedGain_loading_condition p eps B (by linarith)
  change _ ≤ (PEEOSScaleBudget.fixedGain p eps B : ℝ)^2 * _ at hload
  rw [hBR] at hload
  obtain ⟨hread, hκ, hκ₂⟩ := PEEOSScaleBudget.prompt_reference_load_margin hp l q init input
    m (PETargetDetect.stackBase m) eps K (by exact_mod_cast hm) hBR3 (by exact_mod_cast heps)
    (by exact_mod_cast hK) hInit (by simpa only [K, Rat.cast_natCast] using hload)
  dsimp only
  rw [hread]
  obtain ⟨hg, hge⟩ := PEEOSScaleBudget.fixedGain_pure_conditions p eps B heps
  obtain ⟨hL,h₀,h₁,h₂,h₃⟩ := logical_eos w ok hq hm input hInit hRun
  obtain ⟨κ₃, hp₃, hb₃, hy₃⟩ := layers_on_pair w.detect w.select (w.commit init) K eps
    (phaseState l q init S) _ heps hK hκ hκ₂ (halfMoment_le_one _ h₀)
    (halfMoment_le_one _ h₁) (halfMoment_le_one _ h₂) (halfMoment_le_one _ h₃)
    (by simpa only [K, Rat.cast_natCast] using hg) (by simpa only [K, Rat.cast_natCast] using hge)
  change (w.commit init).logical (w.select.logical (w.detect.logical (phaseState l q init S))) = v at hL
  rw [hL] at hy₃
  have hnormalized := congrArg (exactNormalize eps) hy₃

  let γ := scale eps 1 κ₃ (halfMoment v)
  have hv : 0 ≤ halfMoment v := by unfold halfMoment; positivity
  have hv1 : halfMoment v ≤ 1 := by rw [← hL]; exact halfMoment_le_one _ h₃
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hγ : 0 < γ := by unfold γ scale; positivity
  have hrec := invSq_scale eps 1 κ₃ (halfMoment v) he zero_lt_one hp₃ hv
  change γ⁻¹^2 = _ at hrec
  simp only [one_pow, div_one] at hrec
  have hγb : γ⁻¹^2 ≤ halfMoment v + 2 * (eps : ℝ) := by
    rw [hrec, mul_comm 2]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hb₃ he.le) _
  refine ⟨γ, hγ, hγb, hγb.trans (add_le_add_left hv1 _), ?_⟩
  exact hnormalized.trans (congrArg (WithLp.toLp 2) (paired_layerNorm v eps 1 κ₃))

set_option maxHeartbeats 3000000 in
theorem ideal_terminal_seed (program : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps) (a : Nat)
    (word : Fin n → Bool) (hm : 2 ≤ m) {prev : RealState (PET1RationalEps.weights program eps) (n+1)}
    (hprev : idealRun (standardEvaluator program eps a word) (n+1) = some prev) :
    let P := standardEvaluator program eps a word
    let x := promptExactInput (q := q) (m := m) word (Fin.last (n+1))
    let v := phaseState (layout program) (PEB4CompactEOSDriver.initialControl program).val (layout program).run
      (PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) word)
    ∃ γ : ℝ, 0 < γ ∧ γ⁻¹^2 ≤ halfMoment v + 2 * (eps : ℝ) ∧ γ⁻¹^2 ≤ 1 + 2 * (eps : ℝ) ∧
      exactNormalize eps (realPrefix (PET1RationalEps.weights program eps) P.bias P.eps prev.cache x 4 (by decide)).hidden =
        WithLp.toLp 2 (γ • pair v) := by
  let P := standardEvaluator program eps a word
  let x := promptExactInput (q := q) (m := m) word (Fin.last (n+1))
  let y (j : Fin 5) (v : RealVector (halfWidth q m + halfWidth q m)) :=
    realLayerHidden (PET1RationalEps.weights program eps j) (LayerBiases.zero _) eps (prev.cache j) v

  have hprefix : (realPrefix (PET1RationalEps.weights program eps) P.bias P.eps prev.cache x 4 (by decide)).hidden =
      y 3 (y 2 (y 1 (y 0 x))) := by
    dsimp only [realPrefix, y]

    rfl
  dsimp only
  rw [hprefix]
  have hy (j : Fin 4) (v : RealVector (halfWidth q m + halfWidth q m)) :
      y j.succ v = exactLayerTail (PET1RationalEps.weights program eps j.succ) (LayerBiases.zero _) eps v :=
    realLayerHidden_zeroWO _ _ _ _ (tail_zeroWO program eps j)
  rw [show (3 : Fin 5) = (2 : Fin 4).succ from rfl, hy,
    show (2 : Fin 5) = (1 : Fin 4).succ from rfl, hy,
    show (1 : Fin 5) = (0 : Fin 4).succ from rfl, hy]
  rw [show y 0 x = _ from ideal_firstLayer program eps a word hprev]
  obtain ⟨γ, hγ, hrec, habs, hout⟩ := readBlock_entrance (width_ge q m) (wiring program) (compactPhase program)
    (PEB4CompactEOSDriver.initialControl program).property hm word eps heps
  simp only [PETargetTail.layers] at hout
  exact ⟨γ, hγ, hrec, habs, hout⟩



end CoconutDecember.PET1StandardRun.GeneralEOSSeed

namespace CoconutDecember.PET1StandardRun.GeneralCache

open I4 I10 J5 PEGeometricNumeric PEGeometricPrefix PEB4StandardEOSHandoff
open PEJ5KVOnline PEJ5KVRow PEJ5KVSavedError PEJ6OnlineTrajectoryError PEJ6StandardOnlineTrajectory
open PEB4CompactRuleWiring

variable {p n q m t : ℕ}

def generalActive (program : PEFixedMachine.Program q m) (eps : ℚ) : Fin (PET1RationalEps.weights program eps 0).headCount :=
  ⟨0, by change 0 < 2; decide⟩

/-- Every standard prompt slot contains its own bounded projected and rounded raw value. -/
theorem generalPrompt_value_range (program : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (word : Fin n → Bool)
    (hm : 2 ≤ m) (ht : t ≤ n+2) {out : State (PET1RationalEps.weights program eps) t}
    (hrun : PET1RationalEps.run program eps a word t = some out) (k : Fin t) :
    let hp : 3 ≤ width q m := Nat.le_trans (by decide : 3 ≤ 5) (PEB4FiniteLayout.width_five q m (PEFixedRuleKeys.ruleCount q m))
    let v := (out.cache 0 (generalActive program eps) k).value
    Good hp v ∧ ‖realVector v‖ ≤ 1 := by
  let net := PET1RationalEps.weights program eps
  let P := PET1RationalEps.standardEvaluator program eps a word
  let inputs := fun i => numericInput (P.mode i) (P.offset i)
  let hp : 3 ≤ width q m := Nat.le_trans (by decide : 3 ≤ 5) (PEB4FiniteLayout.width_five q m (PEFixedRuleKeys.ruleCount q m))
  let radical := PEB4FiniteLayout.root q m (PEFixedRuleKeys.ruleCount q m)
  induction t with
  | zero => exact Fin.elim0 k
  | succ t ih =>
    change (runOnline net P.radii P.bias P.eps P.pe P.a P.k0 P.len P.dmax inputs t).bind
      (fun prev => step (P.radii t) P.bias P.eps P.pe P.a P.k0 P.len P.dmax prev (inputs t)) = some out at hrun
    cases hprev : runOnline net P.radii P.bias P.eps P.pe P.a P.k0 P.len P.dmax inputs t with
    | none => simp [hprev] at hrun
    | some prev =>
      rw [hprev, Option.bind_some] at hrun
      have hg := runOnline_onGrid net P.radii P.bias P.eps P.pe P.a P.k0 P.len P.dmax inputs t hprev
      have keep := (step_cache_spec (P.radii t) P.bias P.eps P.pe P.a P.k0 P.len P.dmax hg hrun).1
      refine Fin.lastCases ?_ (fun j => ?_) k
      · let idx : Fin (n+2) := ⟨t, by omega⟩
        let token := PEGeometricReference.prompt word idx
        let x := shifted (rawEmbedding hp (m : ℚ) token) (P.offset t)
        have hinput : (inputs t).prepare prev.hidden = some x := by
          change (numericInput (standardMode (PET1RationalEps.standardModel program eps a word) idx.val) (P.offset t)).prepare _ = _
          rw [PET1RationalEps.mode_prompt]
          rfl
        rw [step_eq_reference _ _ _ _ _ _ _ _ _ _ hg] at hrun
        simp only [referenceStep, hinput, bind, Option.bind_some, pure, Option.some.injEq] at hrun
        subst out
        let row := referencePrefix net (P.radii t) P.bias P.eps P.pe P.a P.k0 P.len P.dmax prev.cache x 5 le_rfl
        have hrec := runRow_cache_spec net (P.radii t) P.bias P.eps P.pe P.a P.k0 P.len P.dmax prev.cache
          prev.birth x hg (runRow_eq_reference _ _ _ _ _ _ _ _ _ _ _ _ hg) (0 : Fin 5) (generalActive program eps)
        change row.cache 0 (generalActive program eps) = writeCache _ _ _ at hrec
        change Good hp (row.cache 0 (generalActive program eps) (Fin.last t)).value ∧
          ‖realVector (row.cache 0 (generalActive program eps) (Fin.last t)).value‖ ≤ 1
        rw [hrec, writeCache_current]
        exact roundedRaw_good_norm hp radical _ (m : ℚ) (P.offset t) token (by exact_mod_cast hm)
      · rw [(keep (0 : Fin 5) (generalActive program eps) j).1]
        exact ih (by omega) hprev j

/-- At any generated position the new active value comes from the whole stored preceding
hidden, shifted by the evaluator's position offset and written on the actual birth grid. -/
theorem generalGenerated_value_zero (program : PEFixedMachine.Program q m) (eps : ℚ)
    (a : ℕ) (word : Fin n → Bool) (ht : n+2 ≤ t)
    {prev : State (PET1RationalEps.weights program eps) t}
    {next : State (PET1RationalEps.weights program eps) (t+1)}
    {x : Fin (width q m + width q m) → ℚ}
    (hprev : PET1RationalEps.run program eps a word t = some prev)
    (hnext : PET1RationalEps.run program eps a word (t+1) = some next)
    (hx : prev.hidden = some x) (hz : PERunCachedWrite.SourceZero x) :
    (next.cache 0 (generalActive program eps) (Fin.last t)).value = 0 := by
  let net := PET1RationalEps.weights program eps
  let P := PET1RationalEps.standardEvaluator program eps a word
  let inputs := fun i => numericInput (P.mode i) (P.offset i)
  let hp : 3 ≤ width q m := Nat.le_trans (by decide : 3 ≤ 5)
    (PEB4FiniteLayout.width_five q m (PEFixedRuleKeys.ruleCount q m))
  let radical := PEB4FiniteLayout.root q m (PEFixedRuleKeys.ruleCount q m)
  change runOnline net P.radii P.bias P.eps P.pe P.a P.k0 P.len P.dmax inputs t = some prev at hprev
  change (runOnline net P.radii P.bias P.eps P.pe P.a P.k0 P.len P.dmax inputs t).bind
    (fun old => step (P.radii t) P.bias P.eps P.pe P.a P.k0 P.len P.dmax old (inputs t)) = some next at hnext
  rw [hprev, Option.bind_some] at hnext
  have hg := runOnline_onGrid net P.radii P.bias P.eps P.pe P.a P.k0 P.len P.dmax inputs t hprev
  let z := shifted x (P.offset t)
  have hinput : (inputs t).prepare prev.hidden = some z := by
    change (numericInput (standardMode (PET1RationalEps.standardModel program eps a word) t) _).prepare _ = _
    rw [PET1RationalEps.mode_feedback program eps a word ht]
    simp only [numericInput, Input.prepare, hx, Option.map_some]
    rfl
  rw [step_eq_reference _ _ _ _ _ _ _ _ _ _ hg] at hnext
  simp only [referenceStep, hinput, bind, Option.bind_some, pure, Option.some.injEq] at hnext
  subst next
  let row := referencePrefix net (P.radii t) P.bias P.eps P.pe P.a P.k0 P.len P.dmax prev.cache z 5 le_rfl
  have hrec := runRow_cache_spec net (P.radii t) P.bias P.eps P.pe P.a P.k0 P.len P.dmax prev.cache
    prev.birth z hg (runRow_eq_reference _ _ _ _ _ _ _ _ _ _ _ _ hg) (0 : Fin 5) (generalActive program eps)
  change row.cache 0 (generalActive program eps) = writeCache _ _ _ at hrec
  change (row.cache 0 (generalActive program eps) (Fin.last t)).value = 0
  rw [hrec, writeCache_current]
  funext k
  have hzero (bits : ℕ) (i : Fin (width q m)) :
      J1.roundDown bits ((projectKV (weights hp radical) (shifted x (P.offset t))).value i) = 0 := by
    rw [projectValue_halfDiff hp radical x (P.offset t) i]
    simp [PECleanupQ.halfDiffQ, hz.digit_eq hp, hz.bos_eq hp]
  exact hzero _ k


end CoconutDecember.PET1StandardRun.GeneralCache

namespace CoconutDecember.PET1StandardRun

open I4 I10 J5 PEJ5KVRow PEJ5KVOnline PEJ6OnlineTrajectoryError
open PEJ6QuadraticWindowGain PEJ6StandardOnlineTrajectory

/-- Recover the terminal block's first normalization from its full gain coefficient. -/
private theorem entry_norm_gain {d : Nat} (W : LayerWeights d) (eps R : ℚ) (heps : 0 < eps) :
    1 / Real.sqrt (eps : ℝ) ≤ (max 1 eps : ℚ) * W.realFactorA eps R := by
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hC : 0 ≤ (max 1 eps : ℚ) := zero_le_one.trans (le_max_left _ _)
  have hgain : (1 : ℚ)/eps ≤ twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) := by
    apply div_le_div_of_nonneg_right _ heps.le
    exact le_add_of_nonneg_right (mul_nonneg (matrixBound_nonneg _) (matrixBound_nonneg _))
  have htwo : 1/(eps : ℝ) ≤ (twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hgain
  have hA : 1/(eps : ℝ) ≤ W.realFactorA eps R := by
    unfold LayerWeights.realFactorA analyticA
    exact htwo.trans (le_mul_of_one_le_right ((by positivity : (0 : ℝ) ≤ 1/eps).trans htwo)
      (le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast matrixBound_nonneg W.WO) (Real.sqrt_nonneg _))))
  have hm : max 1 (1/(eps : ℝ)) ≤ ((max 1 eps : ℚ) : ℝ) / eps := by
    apply max_le
    · apply (le_div_iff₀ he).mpr
      simpa only [one_mul] using (Rat.cast_le (K := ℝ)).mpr (le_max_right 1 eps)
    · apply div_le_div_of_nonneg_right _ he.le
      exact_mod_cast (le_max_left 1 eps)
  exact (invSqrt_le_rational _ he).trans (hm.trans (by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hA (by exact_mod_cast hC)))

theorem terminal_posEps_constants {d : Nat} (net : Fin 5 → LayerWeights d) (R : Fin 5 → ℚ)
    (eps : ℚ) (heps : 0 < eps) (hR : ∀ j, 0 ≤ R j)
    (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (pe : Bool) (bits dmax : Nat) (K : ℝ) (hK : 0 ≤ K) (fit : GainFits net eps R K) :
    let F : ℝ := (max 1 eps : ℚ)
    let C := modelEvalConstant net eps R
    let A := fun j => (net j).factorA eps (R j)
    let ξ := layerCompareBudget pe bits C
    let plan := headWritePlan pe bits dmax C (modelFactors net eps R) 4
    (plan.2 : ℝ) + (layerScale A 4 : ℝ) * (ξ : ℝ) / Real.sqrt eps ≤
      F * (if pe then (rowUnit bits : ℝ)/2 else (rowUnit bits : ℝ)) ∧
      prefixGain net eps R 4 (by decide) / Real.sqrt eps ≤ F*K := by
  let A := fun j => (net j).factorA eps (R j)
  let C := modelEvalConstant net eps R
  let η : ℚ := if pe then rowUnit bits / 2 else rowUnit bits
  let ξ := η/C
  let F : ℝ := (max 1 eps : ℚ)
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hF₁ : 1 ≤ F := by dsimp only [F]; exact_mod_cast le_max_left 1 eps
  have hF : 0 ≤ F := zero_le_one.trans hF₁
  have hη : 0 ≤ η := by cases pe <;> dsimp [η, rowUnit] <;> positivity
  have hC₁ : 1 ≤ C := modelEvalConstant_ge_one _ _ _
  have hC : 0 < C := zero_lt_one.trans_le hC₁
  have hξ : 0 ≤ ξ := div_nonneg hη hC.le
  have hs (t : Nat) : 0 ≤ layerScale A t := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      simp only [layerScale]
      split
      · exact add_nonneg (mul_nonneg ((net _).factorA_nonneg _ _ heps.le (hR _)) ih) zero_le_one
      · simp
  have hW : 1 / Real.sqrt eps ≤ F * (net 4).realFactorA eps (R 4) := entry_norm_gain _ _ _ heps
  have hA : 1 / Real.sqrt eps ≤ F * (A 4 : ℝ) := hW.trans (mul_le_mul_of_nonneg_left
    ((net 4).analyticA_le_factorA eps (R 4) heps.le (hR 4) (hwidth 4)) hF)
  have hb : layerScale A 5 ≤ C := final_le_evalConstant _ _ _
  have hr : layerScale A 5 = A 4 * layerScale A 4 + 1 := layerScale_next A (4 : Fin 5)
  constructor
  · have hm : 1 ≤ modelFactors net eps R 4 :=
      (by norm_num : (1 : ℚ) ≤ 3).trans ((net 4).factorM_ge_three eps _ heps.le (hR 4))
    have ht : (headWritePlan pe bits dmax C (modelFactors net eps R) 4).2 ≤ ξ := by
      rw [headWritePlan_budget]
      exact div_le_self hξ hm
    have hq : (A 4 * layerScale A 4 + 1)*ξ ≤ η := by
      calc
        _ ≤ C*ξ := mul_le_mul_of_nonneg_right (hr ▸ hb) hξ
        _ = η := by dsimp only [ξ]; field_simp
    have htt := ((Rat.cast_le (K := ℝ)).mpr ht).trans (le_mul_of_one_le_left
      ((Rat.cast_nonneg (K := ℝ)).mpr hξ) hF₁)
    have hw := mul_le_mul_of_nonneg_left hA (mul_nonneg ((Rat.cast_nonneg (K := ℝ)).mpr (hs 4))
      ((Rat.cast_nonneg (K := ℝ)).mpr hξ))
    have hq' := mul_le_mul_of_nonneg_left ((Rat.cast_le (K := ℝ)).mpr hq) hF
    push_cast at hq'
    have hsum : ((headWritePlan pe bits dmax C (modelFactors net eps R) 4).2 : ℝ) +
        (layerScale A 4 : ℝ) * (ξ : ℝ)/Real.sqrt eps ≤ F*(η : ℝ) := by
      rw [div_eq_mul_one_div]
      linarith only [htt, hw, hq']
    cases pe <;> simpa only [ξ, η, A, C, F, layerCompareBudget, Bool.false_eq_true, if_false, if_true,
      Rat.cast_div, Rat.cast_ofNat] using hsum
  · let P := prefixGain net eps R 4 (by decide)
    by_cases hP : 0 ≤ P
    · have hg := fit.hidden
      change (net 4).realFactorA eps (R 4)*P + layerCacheGain (net 4) eps (R 4) ≤ K at hg
      have hsmall := (le_add_of_nonneg_right (layerCacheGain_nonneg (net 4) eps _
        heps.le (hR 4) (hwidth 4))).trans hg
      calc
        P / Real.sqrt eps = (1/Real.sqrt eps)*P := by ring
        _ ≤ (F*(net 4).realFactorA eps (R 4))*P := mul_le_mul_of_nonneg_right hW hP
        _ ≤ F*K := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsmall hF
    · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hP) (Real.sqrt_nonneg _)).trans (mul_nonneg hF hK)


theorem terminalInput_general_step {d N : Nat} [NeZero d] {net : Fin 5 → LayerWeights d}
    (p : Program net) (num : State net N) (ideal : RealState net N) (x : Fin d → ℚ) (y : RealVector d)
    (hrad : RowRadii p N num ideal x y) (heps : 0 < p.eps) (hmax : d ≤ p.dmax)
    (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ p.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ p.dmax)
    {E K : ℝ} (hE : 0 ≤ E) (hK : 0 ≤ K) (hclose : RecordClose E num ideal)
    (hfit : GainFits net p.eps (p.radii N) K)
    (hx : (numericInput (p.mode N) (p.offset N)).prepare num.hidden = some x)
    (hy : idealInput (p.mode N) (p.exactOffset N) ideal.hidden = some y) :
    let z := terminalInput net (p.radii N) p.bias p.eps p.pe p.a p.k0 p.len p.dmax num.cache x
    dist (realVector z) (exactNormalize p.eps (realPrefix net p.bias p.eps ideal.cache y 4 (by decide)).hidden)
      ≤ ((max 1 p.eps : ℚ) : ℝ) * (K*E + localCharge p K N) := by
  obtain ⟨y', hy', hin⟩ := prepare_inputs_close (p.mode N) (p.offset N) (p.exactOffset N)
    E num.hidden ideal.hidden hE hclose.1 hx
  obtain rfl := Option.some.inj (hy'.symm.trans hy)
  let R := p.radii N
  let bits := rowPrecision p.a p.k0 p.len (N+1)
  let C := modelEvalConstant net p.eps R
  let A := fun j => (net j).factorA p.eps (R j)
  let F : ℝ := (max 1 p.eps : ℚ)
  let T := E + positionError p N
  have hET : E ≤ T := le_add_of_nonneg_right (norm_nonneg _)
  have hR (j : Fin 5) : 0 ≤ R j := by exact_mod_cast (norm_nonneg _).trans (hrad.localExact j)
  have hd := terminalInput_dist p num ideal x y' hrad heps hmax hwidth hkmax hvmax hE hET hin hclose.2
  obtain ⟨hpart, hprefix⟩ := terminal_posEps_constants net R p.eps heps hR hwidth p.pe bits p.dmax K hK hfit
  dsimp only at hd ⊢
  let P := prefixGain net p.eps R 4 (by decide)
  have hs := mul_le_mul_of_nonneg_right hprefix (hE.trans hET)
  change P / Real.sqrt p.eps * T ≤ (F*K)*T at hs
  change _ + (_ : ℝ) / Real.sqrt p.eps ≤ F * rowTolerance p N at hpart
  refine hd.trans ?_
  change _ + (_ + P*T)/Real.sqrt p.eps ≤ _
  rw [add_div]
  rw [show P*T/Real.sqrt p.eps = P/Real.sqrt p.eps*T by ring, ← add_assoc]
  refine (add_le_add hpart hs).trans_eq ?_
  dsimp only [T, localCharge, F]
  ring


theorem standard_terminalInput_error_general {d vocab N : Nat} [NeZero d] {net : Fin 5 → LayerWeights d}
    (model : StandardModel net vocab) (B : ℚ) (hB : 1 < B)
    (first : ∃ tok, model.rows 0 = some tok) (ha : 0 < model.a) (heps : 0 < model.eps)
    (hmax : d ≤ model.dmax) (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ model.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ model.dmax)
    (num : State net N) (ideal : RealState net N) (x : Fin d → ℚ) (y : RealVector d)
    (hn : runStandardOnline model B hB N = some num)
    (hi : idealRun (standardProgram model B hB) N = some ideal)
    (hx : (numericInput (standardMode model N) (standardOffset model B hB N)).prepare num.hidden = some x)
    (hy : idealInput (standardMode model N) (PEJ6CertifiedPositionWindow.exactWindow_offset B N)
      ideal.hidden = some y) :
    let p := standardProgram model B hB
    let J := N+1
    let K := windowGain net model.eps (standardBaseline model B) J
    let η := (rowUnit (rowPrecision model.a model.k0 model.len 1) : ℝ)
    let z := terminalInput net (p.radii N) p.bias p.eps p.pe p.a p.k0 p.len p.dmax num.cache x
    dist (realVector z) (exactNormalize p.eps (realPrefix net p.bias p.eps ideal.cache y 4 (by decide)).hidden)
      ≤ ((max 1 model.eps : ℚ) : ℝ) * ((J : ℝ)*(K : ℝ)^J * η) := by
  let p := standardProgram model B hB
  let base := standardBaseline model B
  let K := windowGain net model.eps base (N+1)
  let K₀ := windowGain net model.eps base N
  let η := (rowUnit (rowPrecision model.a model.k0 model.len 1) : ℝ)
  let E := (N : ℝ)*(K₀ : ℝ)^N * η
  have hη : 0 ≤ η := by unfold η rowUnit; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hK : (1 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) (windowGain_ge_two net model.eps base (N+1)))

  have hrad := standard_ranges model B hB (by decide) ha heps hmax hkmax hvmax
    (N+1) N (Nat.lt_succ_self _) num ideal x y hn hi hx hy
  have hbase (j : Fin 5) : 0 ≤ base j := by
    unfold base standardBaseline
    split
    · exact add_nonneg ((by positivity : (0 : ℚ) ≤ (d : ℚ)+1).trans
        (normalizedRadius_le_noPERadius model.embedding j))
        (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB.le))
    · unfold normalizedRadius
      positivity
  have hR (j : Fin 5) : 0 ≤ p.radii N j := by exact_mod_cast (norm_nonneg _).trans (hrad.localExact j)
  have fit : GainFits net p.eps (p.radii N) (K : ℝ) :=
    gainFits_window net model.eps base (p.radii N) (N+1) heps.le hbase hR
      (fun _ => le_rfl) hwidth
  obtain ⟨num', ideal', hn', hi', hclose⟩ := runStandardOnline_trajectory_error model B hB N first
    (by decide) ha heps hmax hwidth hkmax hvmax N le_rfl
  obtain rfl := Option.some.inj (hn'.symm.trans hn)
  obtain rfl := Option.some.inj (hi'.symm.trans hi)
  have hterminal := terminalInput_general_step p num' ideal' x y hrad heps hmax hwidth hkmax hvmax hE
    (zero_le_one.trans hK) hclose fit hx hy
  have hcharge : localCharge p K N ≤ η := (localCharge_le_rowUnit p K N
    (standard_position_halfBudget model B hB N)).trans (rowUnit_rowPrecision_le_initial _ _ _ _)
  have hle : (K₀ : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast windowGain_mono net model.eps base (Nat.le_succ N)
  have hN : (N : ℝ)*(K₀ : ℝ)^N*η ≤ (N : ℝ)*(K : ℝ)^N*η :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hle N) (Nat.cast_nonneg _)) hη
  have hstep : η ≤ (K : ℝ)^(N+1)*η :=
    le_mul_of_one_le_left hη (one_le_pow₀ hK)
  refine hterminal.trans (mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast (zero_le_one.trans (le_max_left 1 model.eps))))
  refine (add_le_add (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg K))
    (hcharge.trans hstep)).trans_eq ?_
  change (K : ℝ) * ((N : ℝ)*(K : ℝ)^N*η) + (K : ℝ)^(N+1)*η = ((N+1 : Nat) : ℝ)*(K : ℝ)^(N+1)*η
  rw [Nat.cast_succ, pow_succ]
  ring


open PET1RationalEps in
theorem rationalEps_terminalInput_eos {q m n : Nat} (program : PEFixedMachine.Program q m)
    (eps : ℚ) (heps : 0 < eps) (a : Nat) (ha : 0 < a) (word : Fin n → Bool)
    (num : State (weights program eps) (n+1)) (ideal : RealState (weights program eps) (n+1))
    (x : Fin (halfWidth q m + halfWidth q m) → ℚ) (y : RealVector (halfWidth q m + halfWidth q m))
    (hn : run program eps a word (n+1) = some num)
    (hi : idealRun (standardEvaluator program eps a word) (n+1) = some ideal) :
    let p := standardEvaluator program eps a word
    (numericInput (p.mode (n+1)) (p.offset (n+1))).prepare num.hidden = some x →
    idealInput (p.mode (n+1)) (p.exactOffset (n+1)) ideal.hidden = some y →
    dist (realVector (terminalInput (weights program eps) (p.radii (n+1)) p.bias eps true a 2
      n p.dmax num.cache x))
      (exactNormalize eps (realPrefix (weights program eps) p.bias eps ideal.cache y 4 (by decide)).hidden)
      ≤ ((max 1 eps : ℚ) : ℝ)*referenceEOSError program eps a word := by
  let model := standardModel program eps a word
  have hwidth : 5 ≤ halfWidth q m := PEB4FiniteLayout.width_five q m (PEFixedRuleKeys.ruleCount q m)
  have : NeZero (halfWidth q m + halfWidth q m) := ⟨by omega⟩
  have first : ∃ tok, model.rows 0 = some tok := by
    cases hh : model.rows 0 with
    | some tok => exact ⟨tok, rfl⟩
    | none =>
      have h := mode_prompt program eps a word ⟨0, by omega⟩
      change standardMode model 0 = _ at h
      simp only [standardMode, hh] at h
      contradiction
  dsimp only
  intro hx hy
  exact standard_terminalInput_error_general model (PEB4StandardEOSHandoff.compactBase m)
    (PEFixedBudgets.base_gt_one m) first ha heps le_rfl
    (fun j h => by rw [(head_dimensions program eps j h).1]; omega)
    (fun j h => by rw [(head_dimensions program eps j h).1]; exact Nat.le_add_right _ _)
    (fun j h => by rw [(head_dimensions program eps j h).2]; exact Nat.le_add_right _ _)
    num ideal x y hn hi hx hy


/-- Extra bits for the plateaus at the actual first cleanup write. -/
def terminalPlateauGuard (eps : ℚ) (controls : Nat) : Nat :=
  guardBits (4 * max 1 eps * ((controls : ℚ)+1) * (1+3*eps))

theorem rationalEps_eosError_plateau {d L : Nat} (net : Fin L → LayerWeights d)
    (eps : ℚ) (heps : 0 < eps) (base : Fin L → ℚ) (controls n a : Nat) (γ : ℝ)
    (hγ : 0 < γ) (hinv : γ⁻¹^2 ≤ 1 + 3*(eps : ℝ))
    (ha : max 2 ⌈windowCoefficient net eps base⌉₊ + 6 + terminalPlateauGuard eps controls ≤ a) :
    ((max 1 eps : ℚ) : ℝ) * PET1RationalEps.eosError net eps base n a ≤
      γ / (32*((controls : ℝ)+1)) := by
  let F : ℝ := (max 1 eps : ℚ)
  let H : ℝ := 1 + 3*(eps : ℝ)
  let s := terminalPlateauGuard eps controls
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hF : 0 ≤ F := by dsimp only [F]; exact_mod_cast (zero_le_one.trans (le_max_left 1 eps))
  have hH₁ : 1 ≤ H := by dsimp only [H]; linarith
  have hH : 0 < H := zero_lt_one.trans_le hH₁
  have hγ' : 1/H ≤ γ := by
    have hinv' := (Real.le_sqrt_of_sq_le hinv).trans (Real.sqrt_le_self_iff.mpr (Or.inr hH₁))
    have hm := mul_le_mul_of_nonneg_right hinv' hγ.le
    rw [inv_mul_cancel₀ hγ.ne'] at hm
    exact (div_le_iff₀ hH).mpr (by simpa only [mul_comm] using hm)
  have hg : 4*F*((controls : ℝ)+1)*H ≤ (2 : ℝ)^s := by
    have hh := (Rat.cast_le (K := ℝ)).mpr (guardBits_spec
      (4*max 1 eps*((controls : ℚ)+1)*(1+3*eps)))
    simpa only [F,H,s,terminalPlateauGuard,Rat.cast_mul,Rat.cast_add,Rat.cast_pow,Rat.cast_ofNat,
      Rat.cast_natCast,Rat.cast_one] using hh
  have hs : s ≤ s*(n+1) := Nat.le_mul_of_pos_right s (Nat.succ_pos _)
  have hdyad := PEB4StandardEOSHandoff.quadratic_gain_eos_precision
    _ (windowGain net eps base (n+2)) n a s ha (windowGain_le_quadratic net eps base (n+2))
  have hu : PET1RationalEps.eosError net eps base n a ≤ 1/(8*2^s) := hdyad.trans
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs) (by norm_num)))
  apply (mul_le_mul_of_nonneg_left hu hF).trans
  refine le_trans ?_ (div_le_div_of_nonneg_right hγ' (by positivity : (0:ℝ) ≤ 32*((controls : ℝ)+1)))
  rw [mul_one_div, div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [hg]


end CoconutDecember.PET1StandardRun

namespace CoconutDecember.PET1StandardRun.RationalRun

open I4 I10 J5 A7 PECleanup PEEOSPhase PEEOSMargins PEFirstFeedback
open PERunTailStability PERunFeedback PERunCachedWrite PERunInductionStep PERunPrecision
open PERunWeighted PERunStack PEB4CompactRuleWiring PEJ5KVOnline PEJ6OnlineTrajectoryError

variable {q m n N : Nat}

noncomputable def generalInputGain (program : PEFixedMachine.Program q m) (eps : ℚ) : ℝ :=
  (exactCleanupGain eps ((generalStages program eps).map Prod.fst) : ℝ) *
    (1 + 2 * Real.sqrt (width q m + width q m : Nat) *
      PERunHeadStability.headGain (by have := hp q m; omega : 3 ≤ width q m) (radical q m) 1)

noncomputable def generalRoundGain (program : PEFixedMachine.Program q m) (eps : ℚ) : ℝ :=
  (exactCleanupGain eps ((generalStages program eps).map Prod.fst) : ℝ) *
    (Real.sqrt (width q m + width q m : Nat) * 2 * (2 + 2*(radical q m : ℝ))) +
      (roundCleanupGain eps ((generalStages program eps).map Prod.fst) : ℝ)

noncomputable def generalDelta (program : PEFixedMachine.Program q m) (eps : ℚ) (a n i : Nat) :=
  cleanupDelta (generalInputGain program eps) (generalRoundGain program eps) (width q m) a n i

noncomputable def generalEta (program : PEFixedMachine.Program q m) (eps : ℚ) (a n i : Nat) (C M : ℚ) :=
  cleanupEta (width q m) a n i C M (PET1RationalEps.gain q m eps) eps (generalDelta program eps a n i)

def GeneralPrecise (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat) : Prop :=
  ∀ n i (C M : ℚ), 1 ≤ C → 1 ≤ M → ∀ γ : ℝ, 0 < γ → γ⁻¹^2 ≤ 1 + 3*(eps : ℝ) →
    generalDelta program eps a n i ≤ γ / (32 * (((layout program).controls.card : ℝ) + 1)) ∧
      generalEta program eps a n i C M ≤ 1/4

set_option maxHeartbeats 4000000 in
/-- One arbitrary-epsilon RUN row uses the current rational input and the
same frozen cache, and injects the full previous-pairing and current-write error. -/
theorem eps_run_step (program : PEFixedMachine.Program q m) (eps : ℚ) (he : 0 < eps) (R : Fin 5 → ℚ)
    (a n : Nat) (q₀ : {k : Fin (width q m) // k ∈ (layout program).controls})
    (left right : Stack m) (x : Fin (width q m + width q m) → ℚ) (c : ℚ)
    {prev : State (PET1RationalEps.weights program eps) N} {next : State (PET1RationalEps.weights program eps) (N+1)}
    (hg : OnBirthGrid prev) (hx : prev.hidden = some x) (hR : ∀ j, 0 ≤ R j)
    (hprecision : GeneralPrecise program eps a)
    (hs : StoredRow (layout program) a n N q₀.val x)
    (hcache : PERunCachedWrite.Valid (by have := hp q m; omega : 3 ≤ width q m)
      (prev.cache 0 (epsActive program eps)))
    (hnearL : |ratio (layout program) x (layout program).leftStack - encode left| ≤ PERunStep.stackRadius m)
    (hnearR : |ratio (layout program) x (layout program).rightStack - encode right| ≤ PERunStep.stackRadius m)
    (hstep : step R (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps true a 2 n
      (width q m + width q m) prev (.feedback c) = some next) :
    let l := layout program
    let r := (PEB4CompactRuleWiring.table program).step q₀ left right
    let η := generalEta program eps a n (N+1) (modelEvalConstant (PET1RationalEps.weights program eps) eps R)
      (modelFactors (PET1RationalEps.weights program eps) eps R 4)
    ∃ y, next.hidden = some y ∧ StoredRow (layout program) a n (N+1) r.1.val y ∧
      PERunCachedWrite.Valid (by have := hp q m; omega : 3 ≤ width q m)
        (next.cache 0 (epsActive program eps)) ∧
      maxError r.2.1 r.2.2 (ratio l y l.leftStack) (ratio l y l.rightStack) ≤
        maxError left right (ratio l x l.leftStack) (ratio l x l.rightStack) +
          (PETargetDetect.stackBase m : ℝ)^(max left.length right.length+2) * (8*η) := by
  let l := layout program
  let w := wiring program
  let tbl := PEB4CompactRuleWiring.table program
  have hv := PEB4CompactEOSDriver.model_valid program
  let net := PET1RationalEps.weights program eps
  let b (j : Fin 5) := LayerBiases.zero (net j)
  let width₂ := width q m + width q m
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let κ := positive (asReal x) l.carrier
  let u := ratio l x l.leftStack
  let v := ratio l x l.rightStack
  let clean := PERunCommit.runState l q₀.val u v
  let past : Fin N → KV (width q m) (width q m) := prev.cache 0 (epsActive program eps)
  let rule := w.rules (tbl.branch q₀ (top left) (top right))
  let B : ℝ := PETargetDetect.stackBase m
  let left' := PETargetCommit.candidate B w.blank rule 1 u v false
  let right' := PETargetCommit.candidate B w.blank rule 1 u v true
  let refState := PERunCommit.runState l rule.nextControl left' right'
  let z := terminalInput net R b eps true a 2 n width₂ prev.cache (PEGeometricNumeric.shifted x c)
  let y := runWrite l (PET1RationalEps.gain q m eps) eps z a n (N+1) width₂ (fun _ => C) (fun _ => M) 4
  let δ := generalDelta program eps a n (N+1)
  have hwidth := hp q m
  have : NeZero (width q m) := ⟨by omega⟩
  have hC : 1 ≤ C := modelEvalConstant_ge_one net eps R
  have hM (j : Fin 5) : 1 ≤ M j :=
    (by norm_num : (1 : ℚ) ≤ 3).trans ((net j).factorM_ge_three eps (R j) he.le (hR j))
  have hκ : 0 < κ := lt_of_lt_of_le (by norm_num) hs.carrier
  have hcomp : comparison (asReal x) = κ • pair clean :=
    hs.fields.comparison_eq_runState hv.phase q₀.property hκ
  have hbranch : PERunStep.targetLogical w (initSlot q m) clean = refState :=
    (PERunStep.logical_run_near w tbl hv.phase q₀.property (encode left) (encode right) u v
      (top left) (top right) (encode_legal left) (encode_legal right) (encode_bounds left)
      (encode_bounds right) hnearL hnearR).1
  have hleft : |left'| ≤ 1 :=
    PERunStep.selected_candidate_abs_le_one w tbl q₀ left right u v false hnearL hnearR
  have hright : |right'| ≤ 1 :=
    PERunStep.selected_candidate_abs_le_one w tbl q₀ left right u v true hnearL hnearR
  have hmem : rule.nextControl ∈ l.controls := tbl.next_mem _
  have hmoment : halfMoment refState ≤ 1 :=
    PETargetTail.halfMoment_le_one _ (PERunStep.run_state_bounds hv.phase hmem _ _ hleft hright)
  have hK : 0 < PET1RationalEps.gain q m eps :=
    PET1RationalEps.Scale.fixedGainQ_pos (width q m) eps (PEFixedBudgets.base m)
  have hGain := PET1RationalEps.Scale.fixedGainQ_cleanup (width q m) eps (PEFixedBudgets.base m)
  have hstart := exact_transition_cleanup_input_load (hp q m) (radical q m) hv.radical hv.square past
    w tbl hv.phase q₀.property left right u v κ c eps (PET1RationalEps.gain q m eps) (m : ℚ) (initTag program)
    (rightBasis program) hv.reserved (fun j => (hcache j).1) hnearL hnearR
    he hK hκ (inverse_carrier_bound hs.carrier) hGain
  have hstages := (congrArg (List.map Prod.fst) (generalStages_eq program eps)).trans
    (targetStages_weights (hp q m) (radical q m) (PET1RationalEps.gain q m eps) (m : ℚ) (initTag program)
      (rightBasis program) w.detect w.select (w.commit (initSlot q m)) (0 : Fin 5) 1 2 3)
  dsimp only at hstart
  rw [← hstages, hbranch, ← hcomp] at hstart
  obtain ⟨γ, hγ, hγinv, hexact⟩ := hstart
  have hnum := generatedCleanupInput_error (hp q m) (radical q m) (R 0) eps x
    (WithLp.toLp 2 (comparison (asReal x))) c a n width₂ (fun _ => C) (fun _ => M)
    0 past (generalStages program eps) 4 hv.radical hv.square he le_rfl hC hM (hR 0)
    (fun j => (hcache j).2) (hs.zeros.digit_eq (by omega)) (hs.zeros.bos_eq (by omega))
    (hs.zeros.comparison_halfDiff (PEGeometricNumeric.digitSlot (by omega))
      (by norm_num [PEGeometricNumeric.digitSlot]))
    (hs.zeros.comparison_halfDiff (PEGeometricNumeric.bosSlot (by omega))
      (by norm_num [PEGeometricNumeric.bosSlot]))
  dsimp only at hnum
  rw [hexact] at hnum
  have hz := eps_terminal_eq_generated program R eps a n width₂ prev.cache x c
  change z = _ at hz
  rw [← hz] at hnum
  let ref : V (width q m) := γ • refState
  have hpair : pair ref = γ • pair refState := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [ref, pair, Fin.append_left, Pi.smul_apply]
    · simp only [ref, pair, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_neg]
  have hdist : dist (realVector z) (WithLp.toLp 2 (pair ref) : RealVector width₂) ≤ δ := by
    rw [hpair]
    exact entrance_error_le (generalInputGain program eps) (generalRoundGain program eps) _ _
      (width q m) a n (N+1) dist_nonneg
      (by
        have h := hs.paired
        change _ ≤ Real.sqrt (width q m + width q m : Nat) * rowErrorUnit a n N at h
        simpa only [Nat.add_sub_cancel, dist_comm] using h) hnum
  have hcoord (j : Fin width₂) : |(z j : ℝ) - pair ref j| ≤ δ := by
    have h := (PiLp.dist_apply_le (realVector z) (WithLp.toLp 2 (pair ref) : RealVector width₂) j).trans hdist
    simpa only [Real.dist_eq, realVector, PiLp.toLp_apply] using h
  obtain ⟨hH, hL, hR', _, hA⟩ := PERunCommit.runState_fields hv.phase hmem left' right'
  change refState l.carrier = 1 at hH
  change refState l.leftStack = left' at hL
  change refState l.rightStack = right' at hR'
  have hRefH : ref l.carrier = γ := by change γ * refState l.carrier = γ; rw [hH, mul_one]
  have href := reference_smul (PERunCommit.runState_reference hv.phase hmem left' right') γ hγ
  have hrefl : ref l.leftStack = ref l.carrier * left' := by
    rw [hRefH]
    change γ * refState l.leftStack = _
    rw [hL]
  have hrefr : ref l.rightStack = ref l.carrier * right' := by
    rw [hRefH]
    change γ * refState l.rightStack = _
    rw [hR']
  have hrefa : ref l.accept = if rule.nextControl ∈ l.accepting then ref l.carrier else 0 := by
    rw [hRefH]
    change γ * refState l.accept = _
    rw [show refState l.accept = PERunCommit.acceptValue l rule.nextControl from hA,
      PERunCommit.acceptValue]
    split_ifs <;> simp
  obtain ⟨hδ, hη⟩ := hprecision n (N+1) C (M 4) hC (hM 4) γ hγ
    (hγinv.trans (add_le_add hmoment le_rfl))
  change δ ≤ _ at hδ
  rw [← hRefH] at hδ
  obtain ⟨_, _, hκStar⟩ := PERunWriteScale.cleanupScale_margin refState l.carrier
    (eps : ℝ) (PET1RationalEps.gain q m eps) γ (by exact_mod_cast he) (by exact_mod_cast hK)
    hγ hγinv hmoment hH hGain
  obtain ⟨hf, hzero⟩ := runWrite_fields l rule.nextControl (PET1RationalEps.gain q m eps) eps z a n (N+1) width₂
    (fun _ => C) (fun _ => M) 4 ref δ href (accept_separate hv.phase) (controls_separate hv.phase)
    hv.reserved hδ hcoord
  obtain ⟨hc, hl, hr⟩ := runWrite_ratios l rule.nextControl (PET1RationalEps.gain q m eps) eps z a n (N+1) width₂
    (fun _ => C) (fun _ => M) 4 ref δ left' right' le_rfl he (zero_lt_one.trans_le hC)
    (fun j => zero_lt_one.trans_le (hM j)) href (accept_separate hv.phase) hrefa hrefl hrefr
    hleft hright hδ hcoord hκStar hη
  have hprep : (Input.feedback c).prepare prev.hidden = some (PEGeometricNumeric.shifted x c) := by
    rw [hx]
    rfl
  have hy : next.hidden = some y := eps_step_write program R eps a n width₂ hg hprep hstep
  have hactive := eps_step_activeCache program R eps a n width₂ x c hg hprep hstep
  have hnewCache : PERunCachedWrite.Valid (by omega : 3 ≤ width q m)
      (next.cache 0 (epsActive program eps)) := by
    have birth := firstHead_birth (by omega : 3 ≤ width q m) (radical q m) (R 0) x c a n width₂
      (fun _ => C) (fun _ => M) 0 past hs.zeros hcache
    rw [hactive]
    exact birth.valid
  refine ⟨y, hy, ⟨hf, hc, hzero, ?_⟩, hnewCache, ?_⟩
  · exact runWrite_comparison_error l (PET1RationalEps.gain q m eps) eps z a n (N+1) width₂ (fun _ => C) (fun _ => M) 4
  · exact selected_branch_max_injection w tbl q₀ left right u v (ratio l y l.leftStack)
      (ratio l y l.rightStack) (8 * generalEta program eps a n (N+1) C (M 4))
      (max left.length right.length) (le_max_left _ _) (le_max_right _ _) hl hr

end CoconutDecember.PET1StandardRun.RationalRun

namespace CoconutDecember.PET1StandardRun.RationalRun

open I4 I10 J5 A7 PECleanup PEEOSPhase PEEOSMargins PEFirstFeedback PERunFeedback
open PEB4StandardEOSHandoff PEB4CompactRuleWiring PERunInductionStep PEJ5KVOnline
open PEJ5KVSavedError PEJ6StandardOnlineTrajectory PEJ6OnlineTrajectoryError PEJ6QuadraticWindowGain

variable {q m n : Nat}

/-- Uniform precision for the actual EOS work-grid entrance at any positive rational stabilizer. -/
def rationalEOSFloor (program : PEFixedMachine.Program q m) (eps : ℚ) : Nat :=
  let net := PET1RationalEps.weights program eps
  let base := PET1RationalEps.budgetBaseline program eps
  max (PET1RationalEps.precisionFloor program eps)
    (max 2 ⌈windowCoefficient net eps base⌉₊ + 6 + terminalPlateauGuard eps (layout program).controls.card)

set_option maxHeartbeats 4500000 in
/-- The actual EOS cleanup establishes the exact field and pairing invariant
for the ordinary generated-row proof at arbitrary positive rational epsilon. -/
theorem eps_eos_stored (program : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps) (a : Nat)
    (word : Fin n → Bool) (hm : 2 ≤ m) (ha : rationalEOSFloor program eps ≤ a) :
    ∃ (eos : RunState program eps n 0) (x : RunVec q m),
      PET1RationalEps.run program eps a word (n+2) = some eos ∧ eos.hidden = some x ∧
      RowStored program a hm word 0 x ∧
      PERunCachedWrite.Valid (by have := hp q m; omega : 3 ≤ width q m)
        (eos.cache 0 (epsActive program eps)) ∧
      runStackError program hm word 0 x ≤ PERunStep.stackRadius m / 2 := by
  let model := PET1RationalEps.standardModel program eps a word
  let p := PET1RationalEps.standardEvaluator program eps a word
  let net := PET1RationalEps.weights program eps
  let inputs := fun k => numericInput (p.mode k) (p.offset k)
  let l := layout program
  let q₀ := PEB4CompactEOSDriver.initialControl program
  let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) word
  let v := phaseState l q₀.val l.run S
  let E := ((max 1 eps : ℚ) : ℝ) * PET1RationalEps.referenceEOSError program eps a word
  have ha' : PET1RationalEps.precisionFloor program eps ≤ a := (le_max_left _ _).trans ha
  have apos : 0 < a := (PET1RationalEps.precisionFloor_pos program eps).trans_le ha'
  obtain ⟨eos, _, _, x, heos, _, _, _, hx, hobs, he, _⟩ :=
    PET1RationalEps.eos_run_margins program eps heps a word hm ha'
  obtain ⟨prev, prepared, hprev, hprepared⟩ :=
    runOnline_birth_input_exists net p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax inputs
      (b := n+1) (Nat.lt_succ_self _) heos
  change PET1RationalEps.run program eps a word (n+1) = some prev at hprev
  have hwidth := hp q m
  have : NeZero (width q m) := ⟨by omega⟩
  have : NeZero (width q m + width q m) := ⟨by omega⟩
  have hhd (j : Fin 5) (h : Fin ((net j).headCount)) : 0 < ((net j).heads h).qkDim := by
    rw [(PET1RationalEps.head_dimensions program eps j h).1]
    change 0 < width q m
    omega
  have hkd (j : Fin 5) (h : Fin ((net j).headCount)) : ((net j).heads h).qkDim ≤ model.dmax := by
    rw [(PET1RationalEps.head_dimensions program eps j h).1]
    exact Nat.le_add_right _ _
  have hvd (j : Fin 5) (h : Fin ((net j).headCount)) : ((net j).heads h).valueDim ≤ model.dmax := by
    rw [(PET1RationalEps.head_dimensions program eps j h).2]
    exact Nat.le_add_right _ _
  obtain ⟨_, ideal, _, hideal, _⟩ := runStandardOnline_trajectory_error model (compactBase m)
    (PEFixedBudgets.base_gt_one m) (n+1) (compact_first_token program a word)
    (by decide) apos heps le_rfl hhd hkd hvd (n+1) le_rfl
  let xi := promptExactInput (q := q) (m := m) word (Fin.last (n+1))
  have hxi : idealInput (p.mode (n+1)) (p.exactOffset (n+1)) ideal.hidden = some xi :=
    PET1RationalEps.idealInput_prompt program eps a word (Fin.last (n+1)) ideal.hidden
  obtain ⟨γ, hγ, _, hγinv, htarget⟩ := GeneralEOSSeed.ideal_terminal_seed program eps heps a word hm hideal
  have hd := rationalEps_terminalInput_eos program eps heps a apos word prev ideal prepared xi
    hprev hideal hprepared hxi
  let R := p.radii (n+1)
  let C := modelEvalConstant net p.eps R
  let M := modelFactors net p.eps R
  let z := terminalInput net R p.bias p.eps p.pe p.a p.k0 p.len p.dmax prev.cache prepared
  change dist (realVector z) (exactNormalize eps
    (realPrefix net p.bias eps ideal.cache xi 4 (by decide)).hidden) ≤ E at hd
  have htarget' : exactNormalize eps
      (realPrefix net p.bias eps ideal.cache xi 4 (by decide)).hidden = WithLp.toLp 2 (γ • pair v) := htarget
  rw [htarget'] at hd
  let ref : V (width q m) := γ • v
  have hpair : pair ref = γ • pair v := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [ref, pair, Fin.append_left, Pi.smul_apply]
    · simp only [ref, pair, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_neg]
  have hcoord (j : Fin (width q m + width q m)) : |(z j : ℝ) - pair ref j| ≤ E := by
    rw [hpair]
    have h := (PiLp.dist_apply_le (realVector z) (WithLp.toLp 2 (γ • pair v) : RealVector _) j).trans hd
    simpa only [Real.dist_eq, realVector, PiLp.toLp_apply] using h
  have hv := PEB4CompactEOSDriver.model_valid program
  have hc : v l.carrier = 1 := (PEEOSPhase.runState_fields hv.phase q₀.property S).1
  have hcar : ref l.carrier = γ := by change γ * v l.carrier = γ; rw [hc, mul_one]
  have hδ : E ≤ ref l.carrier / (32 * ((l.controls.card : ℝ)+1)) := by
    rw [hcar]
    have hinv : γ⁻¹^2 ≤ 1 + 3*(eps : ℝ) := by
      have he : 0 < (eps : ℝ) := by exact_mod_cast heps
      linarith only [he, hγinv]
    exact rationalEps_eosError_plateau net eps heps (PET1RationalEps.budgetBaseline program eps)
      l.controls.card n a γ hγ hinv ((le_max_right _ _).trans ha)
  have href := reference_smul (PEEOSPhase.runState_reference hv.phase q₀.property S) γ hγ
  obtain ⟨hf, hz⟩ := runWrite_fields l q₀.val (PET1RationalEps.gain q m eps) eps z a n (n+2) model.dmax
    (fun _ => C) (fun _ => M) 4 ref E href (accept_separate hv.phase) (controls_separate hv.phase)
    hv.reserved hδ hcoord
  have hstep : step R p.bias p.eps p.pe p.a p.k0 p.len p.dmax prev (inputs (n+1)) = some eos := by
    have hfull := heos
    change (PET1RationalEps.run program eps a word (n+1)).bind
      (fun s => step R p.bias p.eps p.pe p.a p.k0 p.len p.dmax s (inputs (n+1))) = some eos at hfull
    rw [hprev, Option.bind_some] at hfull
    exact hfull
  have hy := eps_step_write program R eps a n model.dmax
    (compactPrefix_grid program eps a word hprev) hprepared hstep
  have hxy := Option.some.inj (hx.symm.trans hy)
  have hcOut : (1/4 : ℝ) ≤ positive (asReal x) l.carrier := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hobs.carrier
    norm_num at hh
    exact hh
  refine ⟨eos, x, heos, hx, ⟨?_, hcOut, ?_, ?_⟩, ?_, he⟩
  · rw [hxy]
    exact hf
  · rw [hxy]
    exact hz
  · rw [hxy]
    exact runWrite_comparison_error l (PET1RationalEps.gain q m eps) eps z a n (n+2) model.dmax (fun _ => C) (fun _ => M) 4
  · exact GeneralCache.generalPrompt_value_range program eps a word hm le_rfl heos

end CoconutDecember.PET1StandardRun.RationalRun

namespace CoconutDecember.PET1StandardRun.RationalRun.GeneralGuard

open scoped BigOperators
open I4 J5 PEFixedMachine PEB4CompactRuleWiring PEB4CompactEOSDriver
open PERunInductionStep PERunTailStability PERunPrecision PERunWeighted
variable {q m : ℕ}

private def dimBound (q m : ℕ) : ℚ := ((width q m + width q m : ℕ) : ℚ) + 1

private theorem sqrt_dim_le (q m : ℕ) :
    Real.sqrt (width q m + width q m : ℕ) ≤ (dimBound q m : ℝ) := by
  rw [dimBound, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  let d : ℝ := ((width q m + width q m : ℕ) : ℝ)
  change Real.sqrt d ≤ d+1
  have hd : 0 ≤ d := by unfold d; positivity
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg d]⟩

private abbrev headWidth (q m : ℕ) : 3 ≤ width q m := by
  have := PEB4FiniteLayout.width_five q m (PEFixedRuleKeys.ruleCount q m)
  exact le_trans (by decide : 3 ≤ 5) this

private abbrev headRadical (q m : ℕ) := PEB4FiniteLayout.root q m (PEFixedRuleKeys.ruleCount q m)

private def headBound (_program : Program q m) : ℚ :=
  let W := PEGeometricNumeric.weights (headWidth q m) (headRadical q m)
  matrixBound W.WV + 2 * matrixBound W.WK

private theorem headBound_nonneg (program : Program q m) : 0 ≤ headBound program := by
  unfold headBound
  exact add_nonneg (matrixBound_nonneg _) (mul_nonneg (by norm_num) (matrixBound_nonneg _))

private def inputBound (program : Program q m) (eps : ℚ) : ℚ :=
  |exactCleanupGain eps ((generalStages program eps).map Prod.fst)| *
    (1 + 2 * dimBound q m * headBound program)

private def roundBound (program : Program q m) (eps : ℚ) : ℚ :=
  |exactCleanupGain eps ((generalStages program eps).map Prod.fst)| *
    (dimBound q m * 2 * (2 + 2 * (headRadical q m : ℚ))) +
    |roundCleanupGain eps ((generalStages program eps).map Prod.fst)|

private theorem inputBound_nonneg (program : Program q m) (eps : ℚ) : 0 ≤ inputBound program eps := by
  have := headBound_nonneg program
  unfold inputBound dimBound
  positivity

private theorem roundBound_nonneg (program : Program q m) (eps : ℚ) : 0 ≤ roundBound program eps := by
  unfold roundBound dimBound
  positivity

private theorem inputGain_le (program : Program q m) (eps : ℚ) :
    (generalInputGain program eps) ≤ (inputBound program eps : ℝ) := by
  have hh : 0 ≤ (headBound program : ℝ) := by exact_mod_cast headBound_nonneg program
  have hg : PERunHeadStability.headGain (headWidth q m) (headRadical q m) 1 =
      (headBound program : ℝ) := by
    simp [PERunHeadStability.headGain, headBound]
  unfold generalInputGain inputBound
  simp only [Rat.cast_mul, Rat.cast_abs, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
  change _ * (1 + 2 * _ * PERunHeadStability.headGain (headWidth q m) (headRadical q m) 1) ≤ _
  rw [hg]
  have h := sqrt_dim_le q m
  exact mul_le_mul (le_abs_self _) (by gcongr) (by positivity) (abs_nonneg _)

private theorem roundGain_le (program : Program q m) (eps : ℚ) :
    (generalRoundGain program eps) ≤ (roundBound program eps : ℝ) := by
  unfold generalRoundGain roundBound
  simp only [Rat.cast_mul, Rat.cast_abs, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast]
  have h := sqrt_dim_le q m
  have hd : 0 ≤ (dimBound q m : ℝ) := by unfold dimBound; positivity
  exact add_le_add (mul_le_mul (le_abs_self _) (by gcongr) (by positivity) (abs_nonneg _))
    (le_abs_self _)

def deltaBound (program : Program q m) (eps : ℚ) : ℚ := inputBound program eps * dimBound q m + roundBound program eps

def etaBound (program : Program q m) (eps : ℚ) : ℚ :=
  1 + dimBound q m * |PET1RationalEps.gain q m eps| * normGain eps * deltaBound program eps

private theorem deltaBound_nonneg (program : Program q m) (eps : ℚ) : 0 ≤ deltaBound program eps := by
  have := inputBound_nonneg program eps
  have := roundBound_nonneg program eps
  unfold deltaBound dimBound
  positivity

private theorem etaBound_nonneg (program : Program q m) (eps : ℚ) : 0 ≤ etaBound program eps := by
  have := deltaBound_nonneg program eps
  have hn : 0 ≤ normGain eps := zero_le_one.trans (le_max_left _ _)
  unfold etaBound dimBound
  positivity

theorem cleanupEnvelope_le (program : Program q m) (eps : ℚ) :
    cleanupEnvelope (generalInputGain program eps) (generalRoundGain program eps) (width q m) ≤
      (deltaBound program eps : ℝ) := by
  have hi : 0 ≤ (inputBound program eps : ℝ) := by exact_mod_cast inputBound_nonneg program eps
  have hr : 0 ≤ (roundBound program eps : ℝ) := by exact_mod_cast roundBound_nonneg program eps
  have hs := sqrt_dim_le q m
  push_cast at hs
  unfold cleanupEnvelope deltaBound
  push_cast
  exact add_le_add
    (mul_le_mul (max_le hi (inputGain_le program eps)) hs
      (Real.sqrt_nonneg _) hi)
    (max_le hr (roundGain_le program eps))


theorem outputEnvelope_le (program : Program q m) (eps : ℚ) (he : 0 < eps) :
    outputEnvelope (generalInputGain program eps) (generalRoundGain program eps) (width q m)
      (PET1RationalEps.gain q m eps) eps ≤ (etaBound program eps : ℝ) := by
  have hs := sqrt_dim_le q m
  have hn : 1 / Real.sqrt (eps : ℝ) ≤ (normGain eps : ℝ) := by
    simpa only [normGain, Rat.cast_max, Rat.cast_one, Rat.cast_div] using
      I4.invSqrt_le_rational eps (by exact_mod_cast he)
  have hd : 0 ≤ (dimBound q m : ℝ) := by unfold dimBound; positivity
  have hnorm : 0 ≤ (normGain eps : ℝ) := (by positivity : 0 ≤ 1 / Real.sqrt (eps : ℝ)).trans hn
  unfold outputEnvelope etaBound
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_one, Rat.cast_abs]
  rw [div_eq_mul_one_div]
  exact add_le_add le_rfl (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_right hs (abs_nonneg _)) hn (by positivity) (mul_nonneg hd (abs_nonneg _)))
    (cleanupEnvelope_le program eps) (cleanupEnvelope_nonneg ..)
    (mul_nonneg (mul_nonneg hd (abs_nonneg _)) hnorm))

private def plateau (program : Program q m) (eps : ℚ) : ℚ :=
  1 / ((2+3*eps) * (32*(((layout program).controls.card : ℚ)+1)))

private theorem plateau_pos (program : Program q m) (eps : ℚ) (he : 0 < eps) :
    0 < plateau program eps := by unfold plateau; positivity

/-- A single rationally computed guard pays the local plateau, the write margin
and every K.2 weighted row charge for the chosen fixed rational stabilizer. -/
def runCoefficient (program : Program q m) (eps : ℚ) : ℕ :=
  max (guardBits (2 * deltaBound program eps / plateau program eps))
    (max (guardBits (8 * etaBound program eps))
      (PET1RationalEps.weightedPrecisionFloor (PETargetDetect.stackBase m)
        (8*etaBound program eps) (StandardGuard.radiusQ m / 2)))

theorem runCoefficient_pos (program : Program q m) (eps : ℚ) : 0 < runCoefficient program eps := by
  let B : ℚ := PETargetDetect.stackBase m
  have hB : 2 ≤ B := by unfold B PETargetDetect.stackBase; linarith [Nat.cast_nonneg (α := ℚ) m]
  have guard : PET1RationalEps.weightedPrecisionFloor B
      (8*etaBound program eps) (StandardGuard.radiusQ m / 2) ≤ runCoefficient program eps :=
    (le_max_right _ _).trans (le_max_right _ _)
  have bound := (le_max_left _ _).trans ((guardBits_le_iff _ _).mp guard)
  change 2*B^2 ≤ 2^(runCoefficient program eps) at bound
  by_contra! hzero
  rw [Nat.le_zero.mp hzero, pow_zero] at bound
  nlinarith only [bound, hB, sq_nonneg (B-2)]

theorem run_precise (program : Program q m) (eps : ℚ) (he : 0 < eps) (a : ℕ) (ha : runCoefficient program eps ≤ a) :
    GeneralPrecise program eps a := by
  have hδ : guardBits (2 * deltaBound program eps / plateau program eps) ≤ a :=
    (le_max_left _ _).trans ha
  have hη : guardBits (8 * etaBound program eps) ≤ a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have hδpow : 2 * (deltaBound program eps : ℝ) / (plateau program eps : ℝ) ≤ (2 : ℝ)^a := by
    exact_mod_cast (guardBits_le_iff _ _).mp hδ
  have hηpow : 8 * (etaBound program eps : ℝ) ≤ (2 : ℝ)^a := by
    exact_mod_cast (guardBits_le_iff _ _).mp hη
  have hδpos : 0 < (plateau program eps : ℝ) := by exact_mod_cast plateau_pos program eps he
  have hδnonneg : 0 ≤ (deltaBound program eps : ℝ) := by exact_mod_cast deltaBound_nonneg program eps
  have hηnonneg : 0 ≤ (etaBound program eps : ℝ) := by exact_mod_cast etaBound_nonneg program eps
  intro n i C M hC hM γ hγ hγsq
  have her : 0 < (eps : ℝ) := by exact_mod_cast he
  have hinv : γ⁻¹ ≤ 2+3*(eps : ℝ) := by nlinarith only [sq_nonneg (γ⁻¹-1/2), hγsq]
  have hscale : 1 / (2+3*(eps : ℝ)) ≤ γ := by
    have h := mul_le_mul_of_nonneg_right hinv hγ.le
    rw [inv_mul_cancel₀ hγ.ne'] at h
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h, mul_comm γ (2+3*(eps : ℝ))])
  let S := rowErrorUnit a n (i-1) + rowErrorUnit a n i
  have hS0 : 0 ≤ S := add_nonneg (rowErrorUnit_nonneg ..) (rowErrorUnit_nonneg ..)
  have hS : S ≤ 2 * (1 / (2 : ℝ)^a) := by
    have h := add_le_add (rowErrorUnit_le a a n (i-1) le_rfl) (rowErrorUnit_le a a n i le_rfl)
    dsimp only [S]
    linarith only [h]
  have hmargin : (plateau program eps : ℝ) ≤ γ / (32 * (((layout program).controls.card : ℝ)+1)) := by
    calc
      _ = (1/(2+3*(eps : ℝ))) / (32 * (((layout program).controls.card : ℝ)+1)) := by
        unfold plateau
        push_cast
        rw [div_div]
      _ ≤ _ := div_le_div_of_nonneg_right hscale (by positivity)
  have hbudget := PET1RationalEps.dyadic_mul_le_of_guard hδpos hδpow
  have hwrite : (2 * (etaBound program eps : ℝ)) * (1 / (2 : ℝ)^a) ≤ 1/4 := by
    apply PET1RationalEps.dyadic_mul_le_of_guard (by norm_num)
    linarith only [hηpow]
  change cleanupDelta (generalInputGain program eps) (generalRoundGain program eps) (width q m) a n i ≤ _ ∧
    cleanupEta (width q m) a n i C M (PET1RationalEps.gain q m eps) eps
      (cleanupDelta (generalInputGain program eps) (generalRoundGain program eps) (width q m) a n i) ≤ 1/4
  constructor
  · calc
      _ ≤ cleanupEnvelope (generalInputGain program eps) (generalRoundGain program eps) (width q m) * S :=
        cleanup_delta_le ..
      _ ≤ (deltaBound program eps : ℝ) * S :=
        mul_le_mul_of_nonneg_right (cleanupEnvelope_le program eps) hS0
      _ ≤ (2 * (deltaBound program eps : ℝ)) * (1 / (2 : ℝ)^a) := by
        rw [mul_comm 2 (deltaBound program eps : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left hS hδnonneg
      _ ≤ _ := hbudget.trans hmargin
  · calc
      _ ≤ outputEnvelope (generalInputGain program eps) (generalRoundGain program eps) (width q m)
            (PET1RationalEps.gain q m eps) eps * S :=
        cleanup_eta_le _ _ _ _ _ _ _ _ _ _ hC hM
      _ ≤ (etaBound program eps : ℝ) * S :=
        mul_le_mul_of_nonneg_right (outputEnvelope_le program eps he) hS0
      _ ≤ (2 * (etaBound program eps : ℝ)) * (1 / (2 : ℝ)^a) := by
        rw [mul_comm 2 (etaBound program eps : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left hS hηnonneg
      _ ≤ _ := hwrite


theorem run_charge_sum (program : Program q m) (eps : ℚ) (a n t : ℕ)
    (ha : runCoefficient program eps ≤ a) :
    (∑ j ∈ Finset.range t, runCharge (8*(etaBound program eps : ℝ)) m a n j) ≤
      PERunStep.stackRadius m / 2 := by
  have hB : 1 ≤ (PETargetDetect.stackBase m : ℚ) := by
    unfold PETargetDetect.stackBase
    linarith [Nat.cast_nonneg (α := ℚ) m]
  have hC : 0 ≤ 8*etaBound program eps := mul_nonneg (by norm_num) (etaBound_nonneg program eps)
  have htol : 0 < StandardGuard.radiusQ m / 2 := half_pos (StandardGuard.radiusQ_pos m)
  have hw := PET1RationalEps.weightedRowUnits_sum_le (PETargetDetect.stackBase m)
    (8*etaBound program eps) (StandardGuard.radiusQ m / 2) hB hC htol a n (n+2) t
    ((le_max_right _ _).trans ((le_max_right _ _).trans ha)) le_rfl
  have castB : ((PETargetDetect.stackBase m : ℚ) : ℝ) = PETargetDetect.stackBase m := by
    unfold PETargetDetect.stackBase
    push_cast
    rfl
  have hExp (j : ℕ) : n+2*(j+1)+2 = n+2*j+4 := by omega
  simpa only [runCharge, hExp, castB, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div,
    StandardGuard.cast_radiusQ, Finset.mul_sum] using hw

theorem ratioCharge (program : Program q m) (eps : ℚ) (he : 0 < eps) (a n t : ℕ) (C M : ℚ)
    (hC : 1 ≤ C) (hM : 1 ≤ M) :
    8*generalEta program eps a n (n+2+t+1) C M ≤ 8*(etaBound program eps : ℝ) *
      (rowErrorUnit a n (n+2+t) + rowErrorUnit a n (n+2+t+1)) := by
  have h := cleanup_eta_le (generalInputGain program eps) (generalRoundGain program eps)
    (width q m) a n (n+2+t+1) C M (PET1RationalEps.gain q m eps) eps hC hM
  have hu := add_nonneg (rowErrorUnit_nonneg a n (n+2+t)) (rowErrorUnit_nonneg a n (n+2+t+1))
  calc
    _ ≤ 8 * ((etaBound program eps : ℝ) * (rowErrorUnit a n (n+2+t) + rowErrorUnit a n (n+2+t+1))) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (outputEnvelope_le program eps he) hu)) (by norm_num)
    _ = _ := by ring

theorem coefficient_spec (program : Program q m) (eps : ℚ) (he : 0 < eps) (a : ℕ)
    (ha : runCoefficient program eps ≤ a) : GeneralPrecise program eps a ∧
      ∀ n t, (∑ j ∈ Finset.range t, runCharge (8*(etaBound program eps : ℝ)) m a n j) ≤ PERunStep.stackRadius m / 2 :=
  ⟨run_precise program eps he a ha, fun n t => run_charge_sum program eps a n t ha⟩


end CoconutDecember.PET1StandardRun.RationalRun.GeneralGuard

namespace CoconutDecember.PET1StandardRun.RationalRun

open I4 J5 PEB4CompactRuleWiring PEB4StandardEOSHandoff PEJ6StandardOnlineTrajectory
open PEJ5KVOnline PEJ6OnlineTrajectoryError PERunInductionStep PERunWeighted PERunStack PERunPrecision
open scoped BigOperators

variable {q m n : Nat}

/-- A single effective scale and one precision coefficient for the fixed
positive stabilizer and every finite observation of the run. -/
def rationalPrecisionCoefficient (program : PEFixedMachine.Program q m) (eps : ℚ) : Nat :=
  max (rationalEOSFloor program eps) (GeneralGuard.runCoefficient program eps)

private theorem eps_run_hasHidden (program : PEFixedMachine.Program q m) (eps : ℚ)
    (a : Nat) (word : Fin n → Bool) (t : Nat) :
    ∃ s x, PET1RationalEps.run program eps a word (t+1) = some s ∧ s.hidden = some x := by
  let model := PET1RationalEps.standardModel program eps a word
  let p := PET1RationalEps.standardEvaluator program eps a word
  let inputs := fun k => numericInput (p.mode k) (p.offset k)
  obtain ⟨tok, hw⟩ := compact_first_token program a word
  have h : model.rows 0 = some tok := hw
  have hraw : inputs 0 = .raw (fun k => model.embedding tok k + p.offset 0) := by
    change numericInput (standardMode model 0) (p.offset 0) = _
    simp only [standardMode, h, numericInput]
  exact runOnline_has_hidden (PET1RationalEps.weights program eps) p.radii p.bias p.eps p.pe p.a p.k0
    p.len p.dmax inputs hraw t

set_option maxHeartbeats 4000000 in
/-- Geometry, rounding, and K.2 are instantiated on each actual state of
the same standard run, with no observation horizon in the precision plan. -/
theorem rationalRun_all (program : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps) (a : Nat)
    (ha : rationalPrecisionCoefficient program eps ≤ a) (hm : 2 ≤ m) (word : Fin n → Bool) :
    ∀ t, ∃ (s : RunState program eps n t) (x : RunVec q m),
      PET1RationalEps.run program eps a word (n+2+t) = some s ∧ s.hidden = some x ∧
      RowStored program a hm word t x ∧
      PERunCachedWrite.Valid (by have := hp q m; omega : 3 ≤ width q m) (s.cache 0 (epsActive program eps)) ∧
      OnBirthGrid s ∧ runStackError program hm word t x ≤ PERunStep.stackRadius m := by
  let A := 8*(GeneralGuard.etaBound program eps : ℝ)
  let good (t : Nat) (s : RunState program eps n t) :=
    PERunCachedWrite.Valid (by have := hp q m; omega : 3 ≤ width q m) (s.cache 0 (epsActive program eps))
  have hFloor : rationalEOSFloor program eps ≤ a := (le_max_left _ _).trans ha
  obtain ⟨precise, budget⟩ :=
    GeneralGuard.coefficient_spec program eps heps a ((le_max_right _ _).trans ha)
  let model := PET1RationalEps.standardModel program eps a word
  let l := layout program
  have bounded := standard_run_prefix program eps a hm word A good (budget n)
    (eps_eos_stored program eps heps a word hm hFloor)
    (by
      intro t s x hs hx hstore hgood hg he
      let R := standardRadius model (compactBase m) (n+2+t)
      let c := standardOffset model (compactBase m) (PEFixedBudgets.base_gt_one m) (n+2+t)
      let cfg := runConfig program hm word t
      have rnon := standard_radius_nonneg model (compactBase m) (PEFixedBudgets.base_gt_one m) (n+2+t)
      obtain ⟨hl, hr⟩ := ratios_le_of_maxError_le cfg.2.1 cfg.2.2
        (ratio l x l.leftStack) (ratio l x l.rightStack) _ he
      obtain ⟨next, _, hnext, _⟩ := eps_run_hasHidden program eps a word (n+2+t)
      have hstep : feedbackAdvance program eps a word t s = some next :=
        (feedbackAdvance_run program eps a word hs).symm.trans hnext
      obtain ⟨y, hy, hnow, hgood', herr⟩ :=
        eps_run_step program eps heps R a n cfg.1 cfg.2.1 cfg.2.2 x c hg hx rnon precise hstore hgood hl hr hstep
      refine ⟨next, y, hstep, hy, hnow, hgood', herr.trans (add_le_add le_rfl ?_)⟩
      let C := modelEvalConstant (PET1RationalEps.weights program eps) eps R
      let M := modelFactors (PET1RationalEps.weights program eps) eps R 4
      let B := (PETargetDetect.stackBase m : ℝ)
      have hC : 1 ≤ C := modelEvalConstant_ge_one _ _ _
      have hM : 1 ≤ M := (by norm_num : (1 : ℚ) ≤ 3).trans
        ((PET1RationalEps.weights program eps 4).factorM_ge_three eps (R 4) heps.le (rnon 4))
      have charge := GeneralGuard.ratioCharge program eps heps a n t C M hC hM
      obtain ⟨hL, hR⟩ := reference_lengths_le (table program) (PEB4CompactEOSDriver.initialControl program)
        [] (inputStack hm word) n (Nat.zero_le _) (by simp [inputStack]) t
      change cfg.2.1.length ≤ n+2*t at hL
      change cfg.2.2.length ≤ n+2*t at hR
      have hlen : max cfg.2.1.length cfg.2.2.length+2 ≤ n+2*(t+1)+2 := by
        have := max_le hL hR
        omega
      have hB : 1 ≤ B := by unfold B PETargetDetect.stackBase; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hA : 0 ≤ A := mul_nonneg (by norm_num) (by exact_mod_cast GeneralGuard.etaBound_nonneg program eps)
      let U := rowErrorUnit a n (n+2+t) + rowErrorUnit a n (n+2+t+1)
      have hU : 0 ≤ U := add_nonneg (rowErrorUnit_nonneg ..) (rowErrorUnit_nonneg ..)
      change B^(max cfg.2.1.length cfg.2.2.length+2) * (8*generalEta program eps a n (n+2+t+1) C M) ≤ _
      calc
        _ ≤ B^(max cfg.2.1.length cfg.2.2.length+2) * (A*U) :=
          mul_le_mul_of_nonneg_left charge (by positivity)
        _ ≤ B^(n+2*(t+1)+2) * (A*U) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hlen) (mul_nonneg hA hU)
        _ = runCharge A m a n t := by unfold runCharge; dsimp only [U, B]; ring)
  intro t
  obtain ⟨s, x, hs, hx, inv, hg, grid, hbound⟩ := bounded t
  have hb := budget n t
  exact ⟨s, x, hs, hx, inv, hg, grid, by linarith⟩

theorem rationalRun_firstAccept_iff {Q Γ : Type*} [DecidableEq Γ] {k : Nat}
    (M : PEFixedMachine.Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k)
    (eps : ℚ) (heps : 0 < eps) (a : Nat) (word : Fin n → Bool) (H hit : Nat)
    (ha : rationalPrecisionCoefficient (M.compileWith eQ eΓ) eps ≤ a) :
    standardFirstAccepted (M.compileWith eQ eΓ) eps a word H (1/4) = some hit ↔
      hit ≤ H ∧ (M.run (M.start word) hit).state ∈ M.accepting ∧
        ∀ j < hit, (M.run (M.start word) j).state ∉ M.accepting := by
  apply standardFirstAccepted_machine M eQ eΓ eps a word (1/4) (by norm_num) le_rfl H hit
  intro t
  obtain ⟨s, x, hs, hx, h, _⟩ := rationalRun_all (M.compileWith eQ eΓ) eps heps a ha (by omega) word t
  exact ⟨s, x, hs, hx, h⟩

/-- The lower direction of Theorem 1 at an arbitrary positive rational
stabilizer. The decoder and precision coefficient work for every input and horizon. -/
theorem theorem1_standard_simulation {Q Γ : Type*} [DecidableEq Γ] {k : Nat}
    (M : PEFixedMachine.Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k)
    (eps : ℚ) (heps : 0 < eps) :
    let P := M.compileWith eQ eΓ
    let a := rationalPrecisionCoefficient P eps
    ∀ (n : Nat) (word : Fin n → Bool),
      (∀ t, ∃ (s : RunState P eps n t) (x : RunVec q (k+2)),
        PET1RationalEps.run P eps a word (n+2+t) = some s ∧ s.hidden = some x ∧
        RowStored P a (by omega) word t x ∧ OnBirthGrid s ∧
        runStackError P (by omega) word t x ≤ PERunStep.stackRadius (k+2)) ∧
      ((∃ H hit, standardFirstAccepted P eps a word H (1/4) = some hit) ↔
        ∃ t, (M.run (M.start word) t).state ∈ M.accepting) ∧
      ∀ H, (∀ t ≤ H, (M.run (M.start word) t).state ∉ M.accepting) →
        standardFirstAccepted P eps a word H (1/4) = none ∧
        ∀ t ≤ H, ∀ (s : RunState P eps n t) (x : RunVec q (k+2)),
          PET1RationalEps.run P eps a word (n+2+t) = some s → s.hidden = some x →
          PEObservation.readout (layout P) x ≤ 0 := by
  dsimp only
  intro n word
  let P := M.compileWith eQ eΓ
  let a := rationalPrecisionCoefficient P eps
  have rows := rationalRun_all P eps heps a le_rfl (by omega) word
  refine ⟨?_, machine_gap M eQ eΓ eps a word 0 (1/4) le_rfl (by norm_num) le_rfl ?_⟩
  · intro t
    obtain ⟨s, x, hs, hx, hi, _, grid, he⟩ := rows t
    exact ⟨s, x, hs, hx, hi, grid, he⟩
  · intro t
    obtain ⟨s, x, hs, hx, hi, _⟩ := rows t
    exact ⟨s, x, hs, hx, hi⟩

end CoconutDecember.PET1StandardRun.RationalRun

