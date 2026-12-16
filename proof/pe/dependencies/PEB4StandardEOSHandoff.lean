import PEJ6StandardOnlineTrajectory
import PEB4CompactEOSDriver

/-! The compact B.4 network running through the standard executable J.5–J.6
evaluator. EOS and its successor belong to the same online execution. -/

namespace CoconutDecember.PEB4StandardEOSHandoff

open I4 I10 J5 PldrLlm PEFixedMachine PEFixedRuleKeys PEJ5KVOnline
open PEJ6OnlineTrajectoryError PEJ6StandardOnlineTrajectory PEJ6CertifiedPositionWindow
open PEJ6QuadraticWindowGain PEBirthRange
open PEB4CompactRuleWiring
open A7 PECleanup PEEOSPhase PETargetGroup PETargetTail PETargetEOS PEEOSReferenceLoad PEGeometricNumeric
open scoped BigOperators InnerProductSpace

variable {q m n : Nat}

private abbrev halfWidth (q m : Nat) := width q m
private abbrev hp (q m : Nat) : 5 ≤ halfWidth q m :=
  PEB4FiniteLayout.width_five q m (ruleCount q m)
private abbrev radical (q m : Nat) := PEB4FiniteLayout.root q m (ruleCount q m)
private abbrev initTag (program : PEFixedMachine.Program q m) :=
  PEGeometricLoadQ.initTagQ (layout program) (PEB4CompactEOSDriver.initialControl program).val
    (PEB4CompactEOSDriver.initSlot q m)
private abbrev rightBasis (program : PEFixedMachine.Program q m) :=
  PEGeometricLoadQ.unitQ (layout program).rightStack

/-- The actual load uses the alphabet size. The four following layers
reuse the compact detector, selector, commit and cleanup matrices. -/
def compactWeights (program : PEFixedMachine.Program q m) : Fin 5 → LayerWeights (halfWidth q m + halfWidth q m) :=
  fun j => if j.val = 0 then
    (PEFirstLayerWeights.weights (hp q m) (radical q m) (PEFixedBudgets.modelGain (halfWidth q m) m)
      (m : ℚ) (initTag program) (rightBasis program))
    else PEFixedBudgets.weights (hp q m) (radical q m) (wiring program)
      (PEB4CompactEOSDriver.initSlot q m) (PEB4CompactEOSDriver.initialControl program).val j

theorem compactWeights_tail (program : PEFixedMachine.Program q m) (j : Fin 4) :
    compactWeights program j.succ =
      PEFixedBudgets.weights (hp q m) (radical q m) (wiring program)
        (PEB4CompactEOSDriver.initSlot q m) (PEB4CompactEOSDriver.initialControl program).val j.succ := by
  exact if_neg (Nat.succ_ne_zero j.val)

/-- The positive digit-gate column in the right-stack row exposes the
difference between the actual load and the budget-only coefficient. -/
theorem compact_load_coefficients (program : PEFixedMachine.Program q m) :
    PEFirstLayerWeights.loadDQ (m : ℚ) (initTag program) (rightBasis program)
        (layout program).rightStack (2 : Fin 4) = (m : ℚ) ∧
      PEFirstLayerWeights.loadDQ (PEFixedBudgets.base m) (initTag program) (rightBasis program)
        (layout program).rightStack (2 : Fin 4) = PEFixedBudgets.base m ∧
      (m : ℚ) < PEFixedBudgets.base m := by
  refine ⟨?_, ?_, ?_⟩
  · simp [PEFirstLayerWeights.loadDQ, PEGeometricLoadQ.unitQ, rightBasis]
  · simp [PEFirstLayerWeights.loadDQ, PEGeometricLoadQ.unitQ, rightBasis]
  · unfold PEFixedBudgets.base PETargetDetect.stackBase
    have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg _
    linarith

private def tokenBirth : Fin 4 → Birth := ![.bos, .zero, .one, .eos]

private def tokenIndex : Birth → Fin 4
  | .bos => 0
  | .zero => 1
  | .one => 2
  | .eos => 3
  | .generated => 0

theorem tokenBirth_prompt (word : Fin n → Bool) (i : Fin (n+2)) :
    tokenBirth (tokenIndex (PEGeometricReference.prompt word i)) = PEGeometricReference.prompt word i := by
  unfold PEGeometricReference.prompt
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [Fin.cases_succ]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.lastCases_last]
      rfl
    · simp only [Fin.lastCases_castSucc]
      cases word k <;> rfl

private def compactRows (word : Fin n → Bool) (i : Nat) : Option (Fin 4) :=
  if h : i < n+2 then some (tokenIndex (PEGeometricReference.prompt word ⟨i, h⟩)) else none

/-- The four raw embeddings, positive model parameters, and stream of
prompt tokens are fixed independently of the observation horizon. -/
def compactStandardModel (program : PEFixedMachine.Program q m) (a : Nat) (word : Fin n → Bool) :
    StandardModel (compactWeights program) 4 where
  embedding tok := PEGeometricPrefix.rawEmbedding (by have := hp q m; omega) (m : ℚ) (tokenBirth tok)
  rows := compactRows word
  bias j := LayerBiases.zero (compactWeights program j)
  eps := 1
  a := a
  k0 := 2
  len := n
  dmax := halfWidth q m + halfWidth q m

abbrev compactBase (m : Nat) : ℚ := PEFixedBudgets.base m

noncomputable def compactStandardProgram (program : PEFixedMachine.Program q m) (a : Nat) (word : Fin n → Bool) :
    PEJ6OnlineTrajectoryError.Program (compactWeights program) :=
  standardProgram (compactStandardModel program a word) (compactBase m) (PEFixedBudgets.base_gt_one m)

def runCompactStandard (program : PEFixedMachine.Program q m) (a : Nat) (word : Fin n → Bool) (t : Nat) :=
  runStandardOnline (compactStandardModel program a word) (compactBase m) (PEFixedBudgets.base_gt_one m) t

theorem compactMode_prompt (program : PEFixedMachine.Program q m) (a : Nat) (word : Fin n → Bool) (i : Fin (n+2)) :
    standardMode (compactStandardModel program a word) i.val =
      .raw (PEGeometricPrefix.rawEmbedding (by have := hp q m; omega) (m : ℚ)
        (PEGeometricReference.prompt word i)) := by
  simp only [standardMode, compactStandardModel, compactRows, dif_pos i.isLt, tokenBirth_prompt, Fin.eta]

theorem compactMode_feedback (program : PEFixedMachine.Program q m) (a : Nat) (word : Fin n → Bool) {i : Nat}
    (hi : n+2 ≤ i) : standardMode (compactStandardModel program a word) i = .feedback := by
  simp [standardMode, compactStandardModel, compactRows, not_lt_of_ge hi]

private theorem compact_first_raw (program : PEFixedMachine.Program q m) (a : Nat) (word : Fin n → Bool) :
    ∃ tok, (compactStandardModel program a word).rows 0 = some tok := by
  change ∃ tok, compactRows word 0 = some tok
  exact ⟨_, dif_pos (by omega)⟩

theorem compact_head_dimensions (program : PEFixedMachine.Program q m) (j : Fin 5)
    (h : Fin (compactWeights program j).headCount) :
    ((compactWeights program j).heads h).qkDim = halfWidth q m ∧
      ((compactWeights program j).heads h).valueDim = halfWidth q m := by
  fin_cases j
  · fin_cases h <;> exact ⟨rfl, rfl⟩
  all_goals exact ⟨rfl, rfl⟩

private theorem compact_run_has_hidden (program : PEFixedMachine.Program q m)
    (a : Nat) (word : Fin n → Bool) (t : Nat) :
    ∃ out y, runCompactStandard program a word (t+1) = some out ∧ out.hidden = some y := by
  let model := compactStandardModel program a word
  let p := compactStandardProgram program a word
  let inputs := fun k => numericInput (p.mode k) (p.offset k)
  obtain ⟨tok, ht⟩ := compact_first_raw program a word
  change model.rows 0 = some tok at ht
  have hraw : inputs 0 = .raw (fun k => model.embedding tok k + p.offset 0) := by
    change numericInput (standardMode model 0) (p.offset 0) = _
    simp only [standardMode, ht, numericInput]
  exact runOnline_has_hidden (compactWeights program) p.radii p.bias p.eps p.pe p.a p.k0
    p.len p.dmax inputs hraw t

/-- EOS and the first generated row are successful prefixes of the same
execution. The next call takes the actual whole EOS hidden as feedback and
keeps every earlier layer/head record on its birth grid. -/
theorem runCompactStandard_through_firstFeedback
    (program : PEFixedMachine.Program q m) (a : Nat) (word : Fin n → Bool) :
    let p := compactStandardProgram program a word
    ∃ (eos : State (compactWeights program) (n+2))
      (next : State (compactWeights program) (n+3)) (hidden : Fin (halfWidth q m + halfWidth q m) → ℚ),
      runCompactStandard program a word (n+2) = some eos ∧
      runCompactStandard program a word (n+3) = some next ∧
      eos.hidden = some hidden ∧
      PEJ5KVOnline.step (p.radii (n+2)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax eos
        (.feedback (p.offset (n+2))) = some next ∧
      (Input.feedback (p.offset (n+2))).prepare eos.hidden =
        some (fun c => hidden c + p.offset (n+2)) ∧
      (∀ j h (i : Fin (n+2)), next.cache j h i.castSucc = eos.cache j h i ∧
        next.birth j h i.castSucc = eos.birth j h i) ∧ OnBirthGrid next := by
  let p := compactStandardProgram program a word
  let inputs := fun k => numericInput (p.mode k) (p.offset k)
  obtain ⟨eos, hidden, heos, hhidden⟩ := compact_run_has_hidden program a word (n+1)
  obtain ⟨next, _, hnext, _⟩ := compact_run_has_hidden program a word (n+2)
  have he : runOnline (compactWeights program) p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      inputs (n+2) = some eos := heos
  have hn : runOnline (compactWeights program) p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      inputs (n+3) = some next := hnext
  have hs : PEJ5KVOnline.step (p.radii (n+2)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax eos
      (inputs (n+2)) = some next := by
    change (runOnline (compactWeights program) p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      inputs (n+2)).bind (fun old => PEJ5KVOnline.step (p.radii (n+2)) p.bias p.eps p.pe p.a p.k0
        p.len p.dmax old (inputs (n+2))) = some next at hn
    simpa only [he, Option.bind_some] using hn
  have hi : inputs (n+2) = .feedback (p.offset (n+2)) := by
    change numericInput (standardMode (compactStandardModel program a word) (n+2)) _ = _
    rw [compactMode_feedback program a word le_rfl]
    rfl
  rw [hi] at hs
  have hgrid := runOnline_onGrid (compactWeights program) p.radii p.bias p.eps p.pe p.a p.k0 p.len
    p.dmax inputs (n+2) he
  have spec := step_cache_spec (p.radii (n+2)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax hgrid hs
  exact ⟨eos, next, hidden, heos, hnext, hhidden, hs, by simp [Input.prepare, hhidden],
    spec.1, spec.2.2⟩

private def primaryHead (program : PEFixedMachine.Program q m) :
    Fin (compactWeights program 0).headCount :=
  ⟨0, by change 0 < 2; decide⟩

noncomputable def promptExactInput (word : Fin n → Bool) (i : Fin (n+2)) :
    RealVector (halfWidth q m + halfWidth q m) :=
  WithLp.toLp 2 (PEGeometricReference.physicalInput (by have := hp q m; omega)
    (m : ℝ) (compactBase m : ℝ) i.val (PEGeometricReference.prompt word i))

theorem compact_idealInput_prompt (program : PEFixedMachine.Program q m) (a : Nat)
    (word : Fin n → Bool) (i : Fin (n+2)) (old : Option (RealVector (halfWidth q m + halfWidth q m))) :
    let p := compactStandardProgram program a word
    idealInput (p.mode i.val) (p.exactOffset i.val) old = some (promptExactInput (q := q) (m := m) word i) := by
  change idealInput (standardMode (compactStandardModel program a word) i.val)
    (exactWindow_offset (compactBase m) i.val) old = _
  rw [compactMode_prompt]
  refine congrArg some ?_
  ext c
  change ((PEGeometricPrefix.rawEmbedding (by have := hp q m; omega) (m : ℚ)
      (PEGeometricReference.prompt word i) c : ℚ) : ℝ) + exactWindow_offset (compactBase m) i.val =
    PEGeometricReference.physicalInput (by have := hp q m; omega) (m : ℝ)
      (compactBase m : ℝ) i.val (PEGeometricReference.prompt word i) c
  rw [PEGeometricPrefix.rawEmbedding_cast]
  simp only [Rat.cast_natCast, PEGeometricReference.physicalInput, PEGeometricReference.offset,
    exactWindow_offset, neg_mul]

/-- These are the records appended in the independent ideal execution.
Every old prompt record still has its original position. -/
theorem idealPrompt_active_cache (program : PEFixedMachine.Program q m) (a : Nat)
    (word : Fin n → Bool) {t : Nat} (ht : t ≤ n+2)
    {out : RealState (compactWeights program) t}
    (hrun : idealRun (compactStandardProgram program a word) t = some out) (i : Fin t) :
    out.cache 0 (primaryHead program) i =
      realProjectKV (PEGeometricNumeric.weights (by have := hp q m; omega) (radical q m))
        (promptExactInput (q := q) (m := m) word (i.castLE ht)) := by
  let p := compactStandardProgram program a word
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    change ((idealRun p t).bind (idealStep p)) = some out at hrun
    cases hprev : idealRun p t with
    | none => simp [hprev] at hrun
    | some prev =>
      have hs : idealStep p prev = some out := by
        simpa only [hprev, Option.bind_some] using hrun
      let atPrompt := (Fin.last t).castLE ht
      have hprep := compact_idealInput_prompt program a word atPrompt prev.hidden
      unfold idealStep at hs
      change (idealInput (p.mode atPrompt.val) (p.exactOffset atPrompt.val) prev.hidden).bind
        (fun x => some _) = some out at hs
      rw [show idealInput (p.mode atPrompt.val) (p.exactOffset atPrompt.val) prev.hidden =
        some (promptExactInput (q := q) (m := m) word atPrompt) from hprep] at hs
      simp only [Option.bind_some, Option.some.injEq] at hs
      let fresh : RealKV ((compactWeights program 0).heads (primaryHead program)).qkDim
          ((compactWeights program 0).heads (primaryHead program)).valueDim :=
        realProjectKV (PEGeometricNumeric.weights (by have := hp q m; omega) (radical q m))
          (promptExactInput (q := q) (m := m) word atPrompt)
      have hc : out.cache 0 (primaryHead program) =
          Fin.snoc (prev.cache 0 (primaryHead program)) fresh := by
        rw [← hs]
        exact congrFun (realPrefix_cache (compactWeights program) p.bias p.eps prev.cache
          (promptExactInput (q := q) (m := m) word atPrompt) 5 le_rfl 0) (primaryHead program)
      rw [hc]
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
        exact ih (Nat.le_of_succ_le ht) hprev k

section HeadGeometry

variable {p n : ℕ}

/-- A chronological raw record from the true real key/value projection. -/
noncomputable def canonicalKV (hp : 3 ≤ p) (r : ℕ) (m B : ℝ) (j : ℕ) (t : Birth) : RealKV p p :=
  realProjectKV (weights hp r) (WithLp.toLp 2 (PEGeometricReference.physicalInput hp m B j t))

private theorem realQuery_eq (hp : 3 ≤ p) (r : ℕ) (z : Fin (p+p) → ℝ) :
    affineProjection (weights hp r).WQ (weights hp r).bQ z =
      WithLp.toLp 2 (PEGeometricReference.query hp (r : ℝ)) := by
  ext i
  change Fin p at i
  change (∑ k : Fin (p+p), ((0 : ℚ) : ℝ) * z k) + ((if i = digitLane hp then (r : ℚ) else 0 : ℚ) : ℝ) =
    (r : ℝ) * (if i = digitLane hp then 1 else 0)
  split_ifs <;> simp

private theorem realKey_eq (hp : 3 ≤ p) (r : ℕ) (m B : ℝ) (j : ℕ) (t : Birth) :
    (canonicalKV hp r m B j t).key = WithLp.toLp 2 (PEGeometricReference.key hp
      (PEGeometricReference.physicalInput hp m B j t)) := by
  let z := PEGeometricReference.physicalInput hp m B j t
  ext i
  change (∑ k, ((((weights hp r).WK i k) : ℚ) : ℝ) * z k) + ((weights hp r).bK i : ℝ) =
    rowMean z * (if i = digitLane hp then 1 else 0)
  by_cases h : i = digitLane hp
  · subst i
    simp [weights, rowMean, ← Finset.mul_sum, div_eq_inv_mul]
  · simp [weights, h]

private theorem halfCoeffReal (k : Fin p) (z : Fin (p+p) → ℝ) :
    (∑ j, (((if j = Fin.castAdd p k then 1/2 else 0) -
      (if j = Fin.natAdd p k then 1/2 else 0) : ℚ) : ℝ) * z j) = A7.halfDiff z k := by
  simp [Rat.cast_sub, apply_ite Rat.cast, sub_mul, Finset.sum_sub_distrib, ite_mul, A7.halfDiff]
  ring

private theorem realValue_eq (hp : 3 ≤ p) (r : ℕ) (m B : ℝ) (j : ℕ) (t : Birth) (i : Fin p) :
    (canonicalKV hp r m B j t).value i =
      if i = digitLane hp then (idealValues m t).1 else if i = bosLane hp then (idealValues m t).2 else 0 := by
  let z := PEGeometricReference.physicalInput hp m B j t
  have href := PEGeometricReference.reference_value hp m B j t
  by_cases hd : i = digitLane hp
  · subst i
    rw [if_pos rfl, ← href]
    change (∑ k, ((((weights hp r).WV (digitLane hp) k) : ℚ) : ℝ) * z k) + ((0 : ℚ) : ℝ) = _
    simp only [weights, Rat.cast_zero, add_zero]
    exact halfCoeffReal (digitSlot hp) z
  · rw [if_neg hd]
    by_cases hb : i = bosLane hp
    · rw [if_pos hb, ← href]
      change (∑ k, ((((weights hp r).WV i k) : ℚ) : ℝ) * z k) + ((0 : ℚ) : ℝ) = _
      simp only [weights, if_neg hd, if_pos hb, Rat.cast_zero, add_zero]
      exact halfCoeffReal (bosSlot hp) z
    · rw [if_neg hb]
      change (∑ k, ((((weights hp r).WV i k) : ℚ) : ℝ) * z k) + ((0 : ℚ) : ℝ) = _
      simp [weights, hd, hb]

/-- All lanes of the active head at EOS, including its newly projected EOS record. -/
theorem realHead_eos_lanes (hp : 3 ≤ p) (r : ℕ) (hr : 0 < r) (hsquare : p = r^2)
    (m B : ℝ) (w : Fin n → Bool) (i : Fin p) :
    realHead (weights hp r)
      (fun k : Fin (n+1) => canonicalKV hp r m B k.val (PEGeometricReference.prompt w k.castSucc))
      (WithLp.toLp 2 (PEGeometricReference.physicalInput hp m B (n+1) .eos)) i =
      if i = digitLane hp then (PEGeometricReference.observations m B w).1 else
      if i = bosLane hp then (PEGeometricReference.observations m B w).2 else 0 := by
  let W := weights hp r
  let data := fun k : Fin (n+2) => canonicalKV hp r m B k.val (PEGeometricReference.prompt w k)
  let z := PEGeometricReference.physicalInput hp m B (n+1) .eos
  have heos : PEGeometricReference.prompt w (Fin.last (n+1)) = .eos := by
    change PEGeometricReference.prompt w (Fin.last n).succ = _
    simp only [PEGeometricReference.prompt, Fin.cases_succ, Fin.lastCases_last]
  have hfresh : realProjectKV W (WithLp.toLp 2 z) = data (Fin.last (n+1)) := by
    dsimp only [data]
    rw [heos]
    rfl
  have hkeys : Fin.snoc (fun k : Fin (n+1) => (data k.castSucc).key)
      (realProjectKV W (WithLp.toLp 2 z)).key = fun k : Fin (n+2) => (data k).key := by
    rw [hfresh]
    exact Fin.snoc_init_self (fun k : Fin (n+2) => (data k).key)
  have hvals : Fin.snoc (fun k : Fin (n+1) => (data k.castSucc).value)
      (realProjectKV W (WithLp.toLp 2 z)).value = fun k : Fin (n+2) => (data k).value := by
    rw [hfresh]
    exact Fin.snoc_init_self (fun k : Fin (n+2) => (data k).value)
  have hscores : headScores W.scale (affineProjection W.WQ W.bQ z) (fun k => (data k).key) =
      fun k : Fin (n+2) => PEGeometricReference.offset B k.val := by
    rw [realQuery_eq]
    funext k
    simp only [headScores, data, realKey_eq]
    change (1 / Real.sqrt (p : ℝ)) * ⟪WithLp.toLp 2 (PEGeometricReference.query hp (r : ℝ)),
      WithLp.toLp 2 (PEGeometricReference.key hp (PEGeometricReference.physicalInput hp m B k.val
        (PEGeometricReference.prompt w k)))⟫_ℝ = _
    rw [EuclideanSpace.inner_toLp_toLp]
    have hscore := PEGeometricReference.reference_score hp (r : ℝ) m B (by exact_mod_cast hr)
      (by exact_mod_cast hsquare) k.val (PEGeometricReference.prompt w k)
    simpa only [dotProduct, Pi.star_apply, star_trivial, PEGeometricReference.score, div_eq_inv_mul,
      mul_one, mul_comm, one_mul] using hscore
  change (mixture (PldrLlm.softmax (headScores W.scale (affineProjection W.WQ W.bQ z)
    (Fin.snoc (fun k : Fin (n+1) => (data k.castSucc).key) (realProjectKV W (WithLp.toLp 2 z)).key)))
    (Fin.snoc (fun k : Fin (n+1) => (data k.castSucc).value) (realProjectKV W (WithLp.toLp 2 z)).value)) i = _
  erw [hkeys, hvals, hscores]
  unfold mixture
  change (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin p => ℝ) i) (∑ k, _) = _
  rw [map_sum]
  change (∑ k : Fin (n+2), PldrLlm.softmax (fun k : Fin (n+2) => PEGeometricReference.offset B k.val) k *
    (data k).value i) = _
  simp only [data, realValue_eq]
  by_cases hd : i = digitLane hp
  · simp only [if_pos hd]; rfl
  · by_cases hb : i = bosLane hp
    · simp only [if_neg hd, if_pos hb]; rfl
    · simp [hd, hb]

end HeadGeometry

theorem realLayerHidden_zeroWO {d n : Nat} (W : LayerWeights d) (eps : ℝ)
    (past : RealLayerCache W n) (x : RealVector d) (hO : W.WO = 0) :
    realLayerHidden W (LayerBiases.zero _) eps past x =
      exactLayerTail W (LayerBiases.zero _) eps x := by
  have hz (v : Fin (∑ h, W.valueDims h) → ℝ) :
      affineProjection W.WO ((LayerBiases.zero W).bO) v = 0 := by
    ext i
    simp [affineProjection, hO, LayerBiases.zero, Matrix.mulVec, dotProduct]
  simp only [realLayerHidden, hz, add_zero]

theorem exact_tail_after_loaded_init {p m s n : Nat} [NeZero p] {l : Layout p}
    (w : Wiring l m s) {init q : Fin p} (ok : PhaseLayout l init) (hq : q ∈ l.controls)
    (hm : 2 ≤ m) (input : Fin n → Bool)
    (hInit : Function.Injective (PEEOSScaleBudget.initSlots l q init))
    (hRun : Function.Injective (PEEOSScaleBudget.initSlots l q l.run))
    (K eps : ℚ) (hK : 0 < K) (heps : 0 < eps)
    (hg : 4*(eps : ℝ) ≤ (K : ℝ)^2) (hge : 4*(eps : ℝ)^2 ≤ (K : ℝ)^2)
    (κ : ℝ) (hκ : 0 < κ) (hκ₂ : κ⁻¹^2 ≤ 2) :
    let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) input
    let loaded := WithLp.toLp 2 (κ • pair (phaseState l q init S))
    let committed := layers w.detect w.select (w.commit init) K eps loaded
    ∃ gain : ℝ, 1/2 ≤ gain ∧
      exactLayerTail ((PEFixedBudgets.cleanupCircuit l).layer K) (LayerBiases.zero _) eps committed =
        WithLp.toLp 2 (gain • pair (phaseState l q l.run S)) := by
  dsimp only
  let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) input
  let v := phaseState l q l.run S
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨hL,h₀,h₁,h₂,h₃⟩ := logical_eos w ok hq hm input hInit hRun
  obtain ⟨κ₃, hp₃, hb₃, hy₃⟩ := layers_on_pair w.detect w.select (w.commit init) K eps
    (phaseState l q init S) κ heps hK hκ hκ₂
    (halfMoment_le_one _ h₀) (halfMoment_le_one _ h₁) (halfMoment_le_one _ h₂)
    (halfMoment_le_one _ h₃) hg hge
  change (w.commit init).logical (w.select.logical (w.detect.logical (phaseState l q init S))) = v at hL
  rw [hL] at hy₃
  rw [hy₃]
  have hv : halfMoment v ≤ 1 := by rw [← hL]; exact halfMoment_le_one _ h₃
  obtain ⟨gain, hOut, hpos, hrec⟩ := cleanup_after_init_commit ok hq S eps K κ₃ he hk hp₃
  rw [phaseCommit_init ok hq S] at hOut
  have hbound := (PEEOSScaleBudget.pureCompute_margin v v eps K κ₃ he hk hp₃ hv hv hg hge hb₃).2
  have hg₂ : gain⁻¹^2 ≤ 2 :=
    (hrec.trans (doublePostLN_A5 v v eps K κ₃ he hk hp₃).symm).trans_le hbound
  refine ⟨gain, ?_, ?_⟩
  · have hs : Real.sqrt 2 ≤ (2 : ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr (by norm_num))
    exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hs).trans
      (PEEOSScaleBudget.carrier_lower_of_inverseSquare gain hpos hg₂)
  · unfold exactLayerTail
    rw [PEFixedBudgets.cleanupLayer_residual]
    exact congrArg (WithLp.toLp 2) hOut

theorem exact_tail_from_readBlock {p m s n : Nat} (hp : 5 ≤ p) {l : Layout p}
    (w : Wiring l m s) {init q : Fin p} (ok : PhaseLayout l init) (hq : q ∈ l.controls)
    (hm : 2 ≤ m) (input : Fin n → Bool)
    (hInit : Function.Injective (PEEOSScaleBudget.initSlots l q init))
    (hRun : Function.Injective (PEEOSScaleBudget.initSlots l q l.run))
    (eps : ℚ) (heps : 0 < eps) :
    let B : ℝ := PETargetDetect.stackBase m
    let K : ℚ := PEEOSScaleBudget.fixedGain p eps (PETargetDetect.stackBase m)
    let obs := PEGeometricReference.observations m B input
    let read := readBlock hp l q init eps K m (PEGeometricReference.offset B (n+1)) obs.1 obs.2
    let committed := layers w.detect w.select (w.commit init) K eps (WithLp.toLp 2 read)
    let S := PEGeometricReference.stackEncoding B input
    ∃ gain : ℝ, 1/2 ≤ gain ∧
      exactLayerTail ((PEFixedBudgets.cleanupCircuit l).layer K) (LayerBiases.zero _) eps committed =
        WithLp.toLp 2 (gain • pair (phaseState l q l.run S)) := by
  have : NeZero p := ⟨by omega⟩
  let B : ℚ := PETargetDetect.stackBase m
  let K : ℚ := PEEOSScaleBudget.fixedGain p eps B
  have hBR : (B : ℝ) = PETargetDetect.stackBase m := by simp [B, PETargetDetect.stackBase]
  have hB : (3 : ℚ) ≤ B := by
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    dsimp [B, PETargetDetect.stackBase]
    linarith
  have hBR3 : (3 : ℝ) ≤ PETargetDetect.stackBase m := hBR ▸ (by exact_mod_cast hB : (3 : ℝ) ≤ B)
  have hK : 0 < K := by
    dsimp only [K]
    exact_mod_cast PEEOSScaleBudget.fixedGain_pos p eps B
  have hload := PEEOSScaleBudget.fixedGain_loading_condition p eps B (by linarith)
  change _ ≤ (PEEOSScaleBudget.fixedGain p eps B : ℝ)^2 * _ at hload
  rw [hBR] at hload
  obtain ⟨hread, hκ, hκ₂⟩ := PEEOSScaleBudget.prompt_reference_load_margin hp l q init input
    m (PETargetDetect.stackBase m) eps K (by exact_mod_cast hm) hBR3
    (by exact_mod_cast heps) (by exact_mod_cast hK) hInit (by simpa only [K, Rat.cast_natCast] using hload)
  dsimp only
  rw [hread]
  obtain ⟨hg, hge⟩ := PEEOSScaleBudget.fixedGain_pure_conditions p eps B heps
  exact exact_tail_after_loaded_init w ok hq hm input hInit hRun K eps hK heps
    (by simpa only [K, Rat.cast_natCast] using hg) (by simpa only [K, Rat.cast_natCast] using hge)
    _ hκ hκ₂

section FirstOutput

open PEFirstLayerWeights PEGeometricLoadQ

/-- The output projection writes the digit and BOS observations as a paired vector;
    the second head has zero output columns. -/
theorem firstWO_observations {p : ℕ} (hp : 5 ≤ p) (r : ℕ) (K m : ℚ) (t0 rs : Fin p → ℚ)
    (out : (a : Fin 2) → RealVector (PEFirstLayerWeights.heads hp r a).valueDim) :
    affineProjection (PEFirstLayerWeights.weights hp r K m t0 rs).WO 0 (concatHeads (PEFirstLayerWeights.weights hp r K m t0 rs).valueDims
      (fun a => WithLp.ofLp (out a))) = WithLp.toLp 2 (pair (PEBirthRange.observations (obsNSlot hp)
        (obsBSlot hp) (out 0 (PEGeometricNumeric.digitLane (by omega : 3 ≤ p)))
          (out 0 (PEGeometricNumeric.bosLane (by omega : 3 ≤ p))))) := by
  let hd := PEGeometricNumeric.digitLane (by omega : 3 ≤ p)
  let hb := PEGeometricNumeric.bosLane (by omega : 3 ≤ p)
  have hdb : hd ≠ hb := by intro h; have hv := congrArg Fin.val h; simp [hd,hb,
    PEGeometricNumeric.digitLane, PEGeometricNumeric.bosLane] at hv
  ext i
  let dims := fun a : Fin 2 => (PEFirstLayerWeights.heads hp r a).valueDim
  let f (z : Σ a, Fin (dims a)) := (headColumn hp r z.1 z.2 i : ℝ) * out z.1 z.2
  change (∑ k, f ((finSigmaFinEquiv (n := dims)).symm k)) + ((0 : ℚ) : ℝ) = _
  rw [Rat.cast_zero, add_zero, (finSigmaFinEquiv (n := dims)).symm.sum_comp f,
    Fintype.sum_sigma f, Fin.sum_univ_two]
  change (∑ k : Fin p, (outputColumn hp k i : ℝ) * out 0 k) +
    (∑ k : Fin p, ((0 : ℚ) : ℝ) * out 1 k) = _
  simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hcol (k : Fin p) : (outputColumn hp k i : ℝ) * out 0 k =
      (if k = hd then (pairQ (unitQ (obsNSlot hp)) i : ℝ) * out 0 hd else 0) +
      (if k = hb then (pairQ (unitQ (obsBSlot hp)) i : ℝ) * out 0 hb else 0) := by
    change ( ( (if k = hd then pairQ (unitQ (obsNSlot hp)) else if k = hb then
        pairQ (unitQ (obsBSlot hp)) else 0) i : ℚ) : ℝ) * out 0 k = _
    by_cases h : k = hd
    · subst k
      simp [hdb]
    · by_cases h' : k = hb
      · subst k
        simp [h]
      · simp [h,h']
  simp_rw [hcol]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [congrFun (pairQ_cast _) i, congrFun (pairQ_cast _) i, unitQ_cast, unitQ_cast]
  change pair (PECleanup.unit (obsNSlot hp)) i * out 0 hd +
    pair (PECleanup.unit (obsBSlot hp)) i * out 0 hb =
    pair (PEBirthRange.observations (obsNSlot hp) (obsBSlot hp) (out 0 hd) (out 0 hb)) i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [pair, Fin.append_left, Fin.append_right, PEBirthRange.observations, PECleanup.unit] <;>
    split_ifs <;> ring


end FirstOutput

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
      (PEGeometricReference.physicalInput (by have := hp q m; omega) m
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

set_option maxHeartbeats 3000000 in
/-- The independent ideal execution reaches the canonical initial RUN configuration. -/
theorem compact_ideal_eos_reference (program : PEFixedMachine.Program q m) (a : Nat)
    (word : Fin n → Bool) (hm : 2 ≤ m)
    {out : RealState (compactWeights program) (n+2)}
    (hrun : idealRun (compactStandardProgram program a word) (n+2) = some out) :
    ∃ gain : ℝ, 1/2 ≤ gain ∧
      out.hidden = some (WithLp.toLp 2 (gain • pair (phaseState (layout program)
        (PEB4CompactEOSDriver.initialControl program).val (layout program).run
        (PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) word)))) := by
  let p := compactStandardProgram program a word
  change (idealRun p (n+1)).bind (idealStep p) = some out at hrun
  cases hprev : idealRun p (n+1) with
  | none => simp [hprev] at hrun
  | some prev =>
    have hs : idealStep p prev = some out := by simpa only [hprev, Option.bind_some] using hrun
    let x := promptExactInput (q := q) (m := m) word (Fin.last (n+1))
    have hx : idealInput (p.mode (n+1)) (p.exactOffset (n+1)) prev.hidden = some x :=
      compact_idealInput_prompt program a word (Fin.last (n+1)) prev.hidden
    unfold idealStep at hs
    change (idealInput (p.mode (n+1)) (p.exactOffset (n+1)) prev.hidden).bind _ = _ at hs
    rw [hx] at hs
    simp only [Option.bind_some] at hs
    change some _ = some out at hs
    have hs' := Option.some.inj hs
    have hout : out.hidden = some ((realPrefix (compactWeights program) p.bias p.eps prev.cache x
        5 le_rfl).hidden) := by rw [← hs']; rfl
    rw [hout]
    let y (j : Fin 5) (v : RealVector (halfWidth q m + halfWidth q m)) :=
      realLayerHidden (compactWeights program j) (LayerBiases.zero _) 1 (prev.cache j) v
    have heps : (p.eps : ℝ) = 1 := by
      change ((1 : ℚ) : ℝ) = 1
      exact Rat.cast_one
    have hprefix : (realPrefix (compactWeights program) p.bias p.eps prev.cache x 5 le_rfl).hidden =
        y 4 (y 3 (y 2 (y 1 (y 0 x)))) := by
      dsimp only [realPrefix, y]
      rw [heps]
      rfl
    rw [hprefix]
    have hy (j : Fin 4) (v : RealVector (halfWidth q m + halfWidth q m)) :
        y j.succ v = exactLayerTail (compactWeights program j.succ) (LayerBiases.zero _) 1 v :=
      realLayerHidden_zeroWO _ _ _ _ (compact_tail_zeroWO program j)
    rw [show (4 : Fin 5) = (3 : Fin 4).succ from rfl, hy,
      show (3 : Fin 5) = (2 : Fin 4).succ from rfl, hy,
      show (2 : Fin 5) = (1 : Fin 4).succ from rfl, hy,
      show (1 : Fin 5) = (0 : Fin 4).succ from rfl, hy]
    rw [show y 0 x = _ from compact_ideal_firstLayer program a word hprev]
    let control := PEB4CompactEOSDriver.initialControl program
    obtain ⟨hInit, hRun⟩ := PERunEOSBase.eos_required_slots (compactPhase program) control.property
    obtain ⟨gain, hg, hf⟩ := exact_tail_from_readBlock (hp q m) (wiring program) (compactPhase program)
      control.property hm word hInit hRun 1 (by norm_num)
    simp only [PETargetTail.layers, Rat.cast_one] at hf
    refine ⟨gain, hg, ?_⟩
    rw [Option.some.injEq]
    exact hf

section Observables

open PEEOSMargins PEFirstFeedback PERunInductionStep

/-- Observable fields at EOS, at the same rational threshold in every discrete slot. -/
structure RobustEOS {p : Nat} (l : Layout p) (q : Fin p) (S E : ℝ) (x : Fin (p+p) → ℚ) : Prop where
  carrier : 1/4 ≤ x (Fin.castAdd p l.carrier)
  left : |ratio l x l.leftStack| ≤ 8*E
  right : |ratio l x l.rightStack - S| ≤ 8*E
  accept : 1/4 ≤ PEObservation.readout l x ↔ q ∈ l.accepting
  control : ∀ j ∈ l.controls, 1/4 ≤ x (Fin.castAdd p j) ↔ j = q
  run : 1/4 ≤ x (Fin.castAdd p l.run)

theorem robustEOS_of_dist {p : Nat} (l : Layout p) {init q : Fin p}
    (ok : PhaseLayout l init) (hq : q ∈ l.controls) (S gain E : ℝ)
    (hS : |S| ≤ 1) (hgain : 1/2 ≤ gain) (hE : E ≤ 1/8) (x : Fin (p+p) → ℚ)
    (hclose : dist (realVector x) (WithLp.toLp 2 (gain • pair (phaseState l q l.run S))) ≤ E) :
    RobustEOS l q S E x := by
  let v := phaseState l q l.run S
  have coord (j : Fin p) : |(x (Fin.castAdd p j) : ℝ) - gain * v j| ≤ E := by
    have hc := (PiLp.dist_apply_le (realVector x)
      (WithLp.toLp 2 (gain • pair v) : EuclideanSpace ℝ (Fin (p+p))) (Fin.castAdd p j)).trans hclose
    simpa only [Real.dist_eq, realVector, PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul,
      pair, Fin.append_left] using hc
  obtain ⟨hcar, hleft, hright, haccept⟩ := runState_fields ok hq S
  change v l.carrier = 1 at hcar
  change v l.leftStack = 0 at hleft
  change v l.rightStack = S at hright
  change v l.accept = _ at haccept
  obtain ⟨hc, hl, hr⟩ := output_handoff l (asReal x) gain 0 S E hgain (by linarith)
    (by norm_num) hS (by simpa only [positive, hcar, mul_one] using coord l.carrier)
    (by simpa only [positive, hleft] using coord l.leftStack)
    (by simpa only [positive, hright] using coord l.rightStack)
  have quarter : ((1/4 : ℚ) : ℝ) = 1/4 := by norm_num
  have threshold (j : Fin p) (P : Prop) [Decidable P] (h : v j = if P then 1 else 0) :
      1/4 ≤ x (Fin.castAdd p j) ↔ P := by
    have hb := coord j
    rw [h] at hb
    by_cases hp : P
    · rw [if_pos hp, mul_one] at hb
      have hh : (1/4 : ℝ) ≤ (x (Fin.castAdd p j) : ℝ) := by linarith [(abs_le.mp hb).1]
      exact ⟨fun _ => hp, fun _ => (Rat.cast_le (K := ℝ)).mp (by simpa only [quarter] using hh)⟩
    · rw [if_neg hp, mul_zero, sub_zero] at hb
      have hh : (x (Fin.castAdd p j) : ℝ) < 1/4 := by linarith [(abs_le.mp hb).2]
      have hn : x (Fin.castAdd p j) < 1/4 :=
        (Rat.cast_lt (K := ℝ)).mp (by simpa only [quarter] using hh)
      exact ⟨fun hx => (hn.not_ge hx).elim, fun hp' => (hp hp').elim⟩
  have ref := runState_reference ok hq S
  refine ⟨?_, ?_, hr, threshold l.accept _ haccept, ?_, ?_⟩
  · change (1/4 : ℝ) ≤ (x (Fin.castAdd p l.carrier) : ℝ) at hc
    exact (Rat.cast_le (K := ℝ)).mp (by simpa only [quarter] using hc)
  · simpa only [sub_zero, ratio] using hl
  · intro j hj
    have hj' := ref.control j hj
    change v j = if j = q then v l.carrier else 0 at hj'
    rw [hcar] at hj'
    exact threshold j _ hj'
  · have sep (i : Fin 6) (hi : (5 : Fin 6) ≠ i) : l.run ≠ fixedSlots l init i :=
      fun h => hi (ok.fixedDistinct (show fixedSlots l init 5 = _ from h))
    have hk : ¬kept l l.run := by
      rintro (h|h|h)
      · exact sep 0 (by decide) h
      · exact sep 1 (by decide) h
      · exact sep 2 (by decide) h
    have ha : l.run ≠ l.accept := sep 3 (by decide)
    have hn : l.run ∉ l.controls := fun hj => ok.controlSeparate _ hj 5 rfl
    have hrun := ref.other l.run hk ha hn
    change v l.run = base l l.run * v l.carrier at hrun
    have hv : v l.run = 1 := by simpa [base, hcar] using hrun
    exact (threshold l.run True (by simpa using hv)).2 trivial


theorem stackEncoding_abs_le_one {m n : ℕ} (hm : 2 ≤ m) (w : Fin n → Bool) :
    |PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) w| ≤ 1 := by
  have hB : 3 ≤ (PETargetDetect.stackBase m : ℝ) := by
    unfold PETargetDetect.stackBase
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨h₀, h₁⟩ := PEEOSScaleBudget.stackEncoding_bounds (PETargetDetect.stackBase m) hB w
  simpa only [abs_of_nonneg h₀] using h₁


end Observables

/-- The standard J.6 bound up to and including the EOS row. Its gain is
computed from the actual compact matrices. -/
noncomputable def compactEOSError (program : PEFixedMachine.Program q m) (a : Nat)
    (word : Fin n → Bool) : ℝ :=
  let model := compactStandardModel program a word
  ((n+2 : Nat) : ℝ) *
    (windowGain (compactWeights program) model.eps (standardBaseline model (compactBase m)) (n+2) : ℝ)^(n+2) *
    (rowUnit (rowPrecision model.a model.k0 model.len 1) : ℝ)

/-- One coefficient covers all EOS positions when the window gain is bounded
by a quadratic with the same leading constant at every length. -/
theorem quadratic_gain_eos_precision (C K n a s : Nat) (ha : C+6+s ≤ a)
    (hK : K ≤ C * ((n+2)+1)^2) :
    ((n+2 : Nat) : ℝ) * (K : ℝ)^(n+2) * (rowUnit (rowPrecision a 2 n 1) : ℝ) ≤
      1/(8*2^(s*(n+1))) := by
  let J := n+2
  let t := s*(n+1)
  change K ≤ C * (J+1)^2 at hK
  have hJ : J+1 ≤ 2^J := Nat.lt_two_pow_self
  have hC : C ≤ 2^C := Nat.le_of_lt Nat.lt_two_pow_self
  have hk : K ≤ 2^(C+J*2) := calc
    K ≤ C*(J+1)^2 := hK
    _ ≤ 2^C * (2^J)^2 := Nat.mul_le_mul hC (Nat.pow_le_pow_left hJ _)
    _ = 2^(C+J*2) := by rw [← pow_mul, pow_add]
  have hexp : t + 3 + J + (C+J*2)*J ≤ rowPrecision a 2 n 1 := calc
    t + 3 + J + (C+J*2)*J ≤ (C+6+s)*(J+1)^2 := by
      dsimp only [t, J]
      ring_nf
      omega
    _ ≤ a*(J+1)^2 := Nat.mul_le_mul_right _ ha
  have hn : (8*2^t)*J*K^J ≤ 2^(rowPrecision a 2 n 1) := calc
    (8*2^t)*J*K^J ≤ (8*2^t) * 2^J * (2^(C+J*2))^J :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self))
        (Nat.pow_le_pow_left hk J)
    _ = 2^(t+3) * 2^J * (2^(C+J*2))^J := by
      have hp : (2 : Nat)^(t+3) = 8*2^t := (pow_add 2 t 3).trans (Nat.mul_comm (2^t) 8)
      rw [hp]
    _ = 2^(t + 3 + J + (C+J*2)*J) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2^(rowPrecision a 2 n 1) := Nat.pow_le_pow_right (by decide) hexp
  have hr : (8*2^t) * (J : ℝ) * (K : ℝ)^J ≤ (2 : ℝ)^(rowPrecision a 2 n 1) := by exact_mod_cast hn
  change (J : ℝ) * (K : ℝ)^J * (rowUnit (rowPrecision a 2 n 1) : ℝ) ≤ 1/(8*2^t)
  simp only [rowUnit, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity : 0 < (8*2^t : ℝ))).mpr
  linarith only [hr]


open PERunInductionStep PERunWeighted PERunStack

theorem stackRadius_eq (m : Nat) :
    PERunStep.stackRadius m = 1 / (16 * (2*(m : ℝ)+1)) := by
  unfold PERunStep.stackRadius PETargetDetect.buffer PETargetDetect.stackCap PETargetDetect.stackBase
  rw [show 2*(m : ℝ)+2-1 = 2*(m : ℝ)+1 by ring]
  have hf : 1 - (m : ℝ)/(2*(m : ℝ)+1) = ((m : ℝ)+1)/(2*(m : ℝ)+1) := by
    field_simp
    ring
  rw [hf]
  field_simp
  ring

def stackRadiusGuard (m : Nat) : Nat := guardBits (32*(2*(m : ℚ)+1))

theorem stackRadiusGuard_spec (m : Nat) :
    (1 : ℝ) / 2^(stackRadiusGuard m) ≤ PERunStep.stackRadius m / 2 ∧
      (PETargetDetect.stackBase m : ℝ) ≤ 2^(stackRadiusGuard m) := by
  have hguard : 32*(2*(m : ℝ)+1) ≤ 2^(stackRadiusGuard m) := by
    unfold stackRadiusGuard
    have h := (Rat.cast_le (K := ℝ)).mpr (guardBits_spec (32*(2*(m : ℚ)+1)))
    simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat,
      Rat.cast_pow] using h
  constructor
  · rw [stackRadius_eq, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [hguard]
  · unfold PETargetDetect.stackBase
    linarith [Nat.cast_nonneg (α := ℝ) m]

theorem RobustEOS.weighted_stacks {p m n : Nat} {l : Layout p} {q : Fin p}
    (hm : 2 ≤ m) (word : Fin n → Bool) {x : Fin (p+p) → ℚ} {E : ℝ}
    (obs : RobustEOS l q (PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) word) E x)
    (hE : (PETargetDetect.stackBase m : ℝ)^n * E ≤ PERunStep.stackRadius m / 16) :
    maxError ([] : Stack m) (inputStack hm word) (ratio l x l.leftStack) (ratio l x l.rightStack) ≤
      PERunStep.stackRadius m / 2 := by
  let B : ℝ := PETargetDetect.stackBase m
  have hB : 1 ≤ B := by
    unfold B PETargetDetect.stackBase
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hE₀ : 0 ≤ E := by linarith [obs.left, abs_nonneg (ratio l x l.leftStack)]
  have hE' : E ≤ B^n * E := le_mul_of_one_le_left hE₀ (one_le_pow₀ hB)
  apply max_le
  · change B^([] : Stack m).length * |ratio l x l.leftStack - encode ([] : Stack m)| ≤ _
    simp only [List.length_nil, pow_zero, one_mul, encode, sub_zero]
    have h := hE'.trans hE
    linarith only [obs.left, h]
  · change B^(inputStack hm word).length * |ratio l x l.rightStack - encode (inputStack hm word)| ≤ _
    rw [encodeBits_eq_stackEncoding]
    have hlen : (inputStack hm word).length = n := by simp [inputStack]
    rw [hlen]
    have h := mul_le_mul_of_nonneg_left obs.right (pow_nonneg (zero_le_one.trans hB) n)
    change B^n * |ratio l x l.rightStack - _| ≤ B^n * (8*E) at h
    change B^n * E ≤ _ at hE
    linarith only [h, hE]

/-- The fixed network, embedding table and stack guard determine the precision floor. -/
def compactPrecisionFloor (program : PEFixedMachine.Program q m) : Nat :=
  let fixed := compactStandardModel program 0 (Fin.elim0 : Fin 0 → Bool)
  max 2 ⌈windowCoefficient (compactWeights program) fixed.eps
    (standardBaseline fixed (compactBase m))⌉₊ + 6 + stackRadiusGuard m

/-- The uniform EOS guard also absorbs the length weight of the input stack. -/
theorem compactEOSError_le (program : PEFixedMachine.Program q m) (a : Nat)
    (word : Fin n → Bool) (ha : compactPrecisionFloor program ≤ a) :
    let E := compactEOSError program a word
    E ≤ 1/8 ∧ 8*E*(PETargetDetect.stackBase m : ℝ)^n ≤ 1/(2 : ℝ)^stackRadiusGuard m := by
  let model := compactStandardModel program a word
  let baseline := standardBaseline model (compactBase m)
  let C := max 2 ⌈windowCoefficient (compactWeights program) model.eps baseline⌉₊
  let K := windowGain (compactWeights program) model.eps baseline (n+2)
  let s := stackRadiusGuard m
  let B := (PETargetDetect.stackBase m : ℝ)
  let E := compactEOSError program a word
  have hC : C + 6 + s = compactPrecisionFloor program := rfl
  have herr : E ≤ 1/(8*2^(s*(n+1))) :=
    quadratic_gain_eos_precision C K n a s (hC ▸ ha)
      (windowGain_le_quadratic (compactWeights program) model.eps baseline (n+2))
  have ht : (1 : ℝ) ≤ (2 : ℝ)^(s*(n+1)) := one_le_pow₀ (by norm_num)
  have hB : 0 ≤ B := (PETargetDetect.stackBase_pos m).le
  have hbase : B ≤ (2 : ℝ)^s := (stackRadiusGuard_spec m).2
  have hE : 0 ≤ E := by unfold E compactEOSError rowUnit; positivity
  have hw : (2 : ℝ)^s * B^n ≤ 2^(s*(n+1)) := calc
    (2 : ℝ)^s * B^n ≤ 2^s * (2^s)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hbase _) (by positivity)
    _ = 2^(s*(n+1)) := by rw [← pow_mul, ← pow_add, Nat.mul_succ, Nat.add_comm (s*n) s]
  have hmul : E * (8*2^(s*(n+1))) ≤ 1 := (le_div_iff₀ (by positivity)).mp herr
  refine ⟨herr.trans (one_div_le_one_div_of_le (by norm_num) (by linarith)), ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    8*E*B^n*2^s = E * (8*(2^s*B^n)) := by ring
    _ ≤ E * (8*2^(s*(n+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by norm_num)) hE
    _ ≤ 1 := hmul


set_option maxHeartbeats 3000000 in
/-- Robust EOS observables from the actual standard execution, with its
pointwise KV error and a first feedback call on the same stored hidden. -/
theorem compactStandard_eos_handoff (program : PEFixedMachine.Program q m) (a : Nat)
    (word : Fin n → Bool) (hm : 2 ≤ m) (ha : compactPrecisionFloor program ≤ a) :
    let p := compactStandardProgram program a word
    let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) word
    let control := PEB4CompactEOSDriver.initialControl program
    let E := compactEOSError program a word
    ∃ (eos : State (compactWeights program) (n+2)) (next : State (compactWeights program) (n+3))
      (ideal : RealState (compactWeights program) (n+2)) (x : Fin (halfWidth q m + halfWidth q m) → ℚ),
      runCompactStandard program a word (n+2) = some eos ∧
      runCompactStandard program a word (n+3) = some next ∧
      idealRun p (n+2) = some ideal ∧ RecordClose E eos ideal ∧
      eos.hidden = some x ∧ RobustEOS (layout program) control.val S E x ∧
      maxError ([] : Stack m) (inputStack hm word) (ratio (layout program) x (layout program).leftStack)
        (ratio (layout program) x (layout program).rightStack) ≤ PERunStep.stackRadius m / 2 ∧
      PEJ5KVOnline.step (p.radii (n+2)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax eos
        (.feedback (p.offset (n+2))) = some next ∧
      (Input.feedback (p.offset (n+2))).prepare eos.hidden = some (fun c => x c + p.offset (n+2)) ∧
      (∀ j h (i : Fin (n+2)), next.cache j h i.castSucc = eos.cache j h i ∧
        next.birth j h i.castSucc = eos.birth j h i) ∧ OnBirthGrid next := by
  let model := compactStandardModel program a word
  let E := compactEOSError program a word
  obtain ⟨small, hstack⟩ := compactEOSError_le program a word ha
  have hpos : 0 < compactPrecisionFloor program := by unfold compactPrecisionFloor; dsimp only; omega
  have apos : 0 < a := hpos.trans_le ha
  have hwidth := hp q m
  have : NeZero (halfWidth q m + halfWidth q m) := ⟨by omega⟩
  obtain ⟨eos, next, x, heos, hnext, hx, hstep, hprepare, hcache, hgrid⟩ :=
    runCompactStandard_through_firstFeedback program a word
  obtain ⟨num, ideal, hn, hi, hc⟩ :=
    runStandardOnline_trajectory_error model (compactBase m) (PEFixedBudgets.base_gt_one m)
      (n+2) (compact_first_raw program a word) (by decide) apos (by norm_num [model, compactStandardModel])
      le_rfl (fun j h => by rw [(compact_head_dimensions program j h).1]; omega)
      (fun j h => by rw [(compact_head_dimensions program j h).1]; exact Nat.le_add_right _ _)
      (fun j h => by rw [(compact_head_dimensions program j h).2]; exact Nat.le_add_right _ _)
      (n+2) le_rfl
  have hsame : num = eos := Option.some.inj (hn.symm.trans heos)
  subst num
  obtain ⟨gain, hg, hideal⟩ := compact_ideal_eos_reference program a word hm hi
  have err := hc.1
  rw [hx, hideal] at err
  have obs := robustEOS_of_dist _ (compactPhase program)
    (PEB4CompactEOSDriver.initialControl program).property _ gain E
    (stackEncoding_abs_le_one hm word) hg small x err
  have hr := hstack.trans (stackRadiusGuard_spec m).1
  have hweighted : (PETargetDetect.stackBase m : ℝ)^n * E ≤ PERunStep.stackRadius m / 16 := by
    change 8*E*(PETargetDetect.stackBase m : ℝ)^n ≤ _ at hr
    linarith only [hr]
  exact ⟨eos, next, ideal, x, heos, hnext, hi, hc, hx, obs, obs.weighted_stacks hm word hweighted,
    hstep, hprepare, hcache, hgrid⟩

end CoconutDecember.PEB4StandardEOSHandoff
