import PERunCachedWrite
import PERunPrecision
import PERunWriteScale
import PERunWeighted
import PERunTailStability

/-! Geometric PE RUN with the actual old cache on both sides of the comparison. -/
namespace CoconutDecember.PERunInductionStep

open A7 PECleanup PEEOSMargins PEFirstFeedback I4 I10 PERunTailStability
open PERunFeedback PERunPrecision PERunCachedWrite

variable {p L m s : ℕ} {l : Layout p} {init : Fin p}
  {w : PETargetEOS.Wiring l m s}

structure RowModel (w : PETargetEOS.Wiring l m s) (init : Fin p) (L : ℕ) where
  hp : 5 ≤ p
  plan : PEGeometricPrefix.Plan p L
  basePE : ℚ
  positionConstant : ℚ
  eps : ℚ
  gain : ℚ
  t0 : Fin p → ℚ
  rs : Fin p → ℚ
  detect : Fin L
  select : Fin L
  commit : Fin L
  last : Fin L

def RowModel.stages (model : RowModel w init L) :=
  targetStages model.hp model.plan.r model.gain (PETargetDetect.stackBase m)
    model.t0 model.rs w.detect w.select (w.commit init)
    model.plan.first model.detect model.select model.commit

def RowModel.head (model : RowModel w init L) (n : ℕ) {i : ℕ}
    (x : Fin (p+p) → ℚ) (past : Fin i → KV p p) :=
  nextHead model.plan n i model.basePE model.positionConstant x past

def RowModel.entrance (model : RowModel w init L) (n : ℕ) {i : ℕ}
    (x : Fin (p+p) → ℚ) (past : Fin i → KV p p) :=
  let a := model.plan
  generatedCleanupInput model.hp a.r (a.radius (i+1)) model.eps x
    (PEGeometricOnline.onlineOffset model.basePE model.positionConstant a.a n i)
    a.a n a.dmax a.C a.M a.first past model.stages model.last

def RowModel.write (model : RowModel w init L) (n : ℕ) {i : ℕ}
    (x : Fin (p+p) → ℚ) (past : Fin i → KV p p) :=
  let a := model.plan
  runWrite l model.gain model.eps (model.entrance n x past)
    a.a n (i+1) a.dmax a.C a.M model.last

noncomputable def RowModel.inputGain (model : RowModel w init L) : ℝ :=
  (exactCleanupGain model.eps (model.stages.map Prod.fst) : ℝ) *
    (1 + 2 * Real.sqrt (p+p : ℕ) *
      PERunHeadStability.headGain model.plan.hp model.plan.r 1)

noncomputable def RowModel.roundGain (model : RowModel w init L) : ℝ :=
  (exactCleanupGain model.eps (model.stages.map Prod.fst) : ℝ) *
    (Real.sqrt (p+p : ℕ) * 2 * (2+2*(model.plan.r : ℝ))) +
      (roundCleanupGain model.eps (model.stages.map Prod.fst) : ℝ)

noncomputable def RowModel.eta (model : RowModel w init L) (n i : ℕ) : ℝ :=
  let a := model.plan
  cleanupEta p a.a n i (a.C i) (a.M i model.last) model.gain model.eps
    (cleanupDelta model.inputGain model.roundGain p a.a n i)

structure RowModel.Valid (model : RowModel w init L) : Prop where
  phase : PEEOSPhase.PhaseLayout l init
  reserved : ∀ j, kept l j ∨ j = l.accept ∨ j ∈ l.controls ∨ j = l.run → 5 ≤ j.val
  radical : 0 < model.plan.r
  square : p = model.plan.r^2
  dim : p+p ≤ model.plan.dmax
  epsilon : 0 < model.eps
  gain : 0 < model.gain
  gainBound : (model.eps : ℝ)*(2+16*(1+(model.eps : ℝ))) ≤ (model.gain : ℝ)^2
  budget : ∀ i, 1 ≤ model.plan.C i
  layerBudget : ∀ i j, 1 ≤ model.plan.M i j
  radius : ∀ i, 0 ≤ model.plan.radius i

abbrev asReal (x : Fin (p+p) → ℚ) : V (p+p) := fun j => (x j : ℝ)

noncomputable def ratio (l : Layout p) (x : Fin (p+p) → ℚ) (j : Fin p) : ℝ :=
  positive (asReal x) j / positive (asReal x) l.carrier

/-- Pairing retains the actual positive half. Its distance witness uses
only the grid unit of the completed row. -/
structure Stored (model : RowModel w init L) (n i : ℕ) (q : Fin p)
    (x : Fin (p+p) → ℚ) : Prop where
  fields : StoredFields l q (asReal x)
  carrier : 1/4 ≤ positive (asReal x) l.carrier
  zeros : SourceZero x
  paired : dist (WithLp.toLp 2 (comparison (asReal x)) : EuclideanSpace ℝ (Fin (p+p)))
    (realVector x) ≤ Real.sqrt (p+p : ℕ) * rowErrorUnit model.plan.a n i

private theorem accept_separate (ok : PEEOSPhase.PhaseLayout l init) : ¬ kept l l.accept := by
  rintro (h | h | h)
  · exact (by decide : (3 : Fin 6) ≠ 0) (ok.fixedDistinct h)
  · exact (by decide : (3 : Fin 6) ≠ 1) (ok.fixedDistinct h)
  · exact (by decide : (3 : Fin 6) ≠ 2) (ok.fixedDistinct h)

private theorem controls_separate (ok : PEEOSPhase.PhaseLayout l init) :
    ∀ j ∈ l.controls, ¬ kept l j ∧ j ≠ l.accept := by
  intro j hj
  refine ⟨?_, ok.controlSeparate j hj 3⟩
  rintro (h | h | h)
  · exact ok.controlSeparate j hj 0 h
  · exact ok.controlSeparate j hj 1 h
  · exact ok.controlSeparate j hj 2 h

private theorem inverse_carrier_bound {κ : ℝ} (hκ : 1/4 ≤ κ) : κ⁻¹^2 ≤ 16 := by
  have hpos : 0 < κ := lt_of_lt_of_le (by norm_num) hκ
  have hinv : κ⁻¹ ≤ 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr hinv)
    (show 0 ≤ 4+κ⁻¹ by positivity)]

private theorem reference_smul {q : Fin p} {v : V p} (h : Reference l q v)
    (γ : ℝ) (hγ : 0 < γ) : Reference l q (γ • v) where
  active := h.active
  positive := mul_pos hγ h.positive
  control j hj := by
    simp only [Pi.smul_apply, smul_eq_mul, h.control j hj]
    split_ifs <;> simp
  other j hk ha hj := by
    simp only [Pi.smul_apply, smul_eq_mul, h.other j hk ha hj]
    ring

/-- A single precision floor applies at every input length and absolute row. -/
theorem RowModel.precision_floor (model : RowModel w init L) (heps : 0 < model.eps) :
    ∃ a₀, ∀ a n i, a₀ ≤ a → ∀ C M, 1 ≤ C → 1 ≤ M →
      ∀ γ : ℝ, 0 < γ → γ⁻¹^2 ≤ 1+3*(model.eps : ℝ) →
        cleanupDelta model.inputGain model.roundGain p a n i ≤
          γ / (32 * ((l.controls.card : ℝ)+1)) ∧
        cleanupEta p a n i C M model.gain model.eps
          (cleanupDelta model.inputGain model.roundGain p a n i) ≤ 1/4 :=
  cleanup_eta_fixed model.inputGain model.roundGain p l.controls.card model.gain model.eps heps

/-- A fixed sufficiently large schedule coefficient guarantees the two
uniform margins for all rows and all admissible exact scales. -/
def RowModel.Precise (model : RowModel w init L) : Prop :=
  ∀ n i (γ : ℝ), 0 < γ → γ⁻¹^2 ≤ 1+3*(model.eps : ℝ) →
    cleanupDelta model.inputGain model.roundGain p model.plan.a n i ≤
      γ / (32 * ((l.controls.card : ℝ)+1)) ∧ model.eta n i ≤ 1/4

structure RunResult (model : RowModel w init L) (tbl : PERunStep.TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (left right : PERunStack.Stack m)
    (n : ℕ) {i : ℕ} (x : Fin (p+p) → ℚ) (past : Fin i → KV p p) : Prop where
  stored : Stored model n (i+1) (tbl.step q left right).1.val (model.write n x past)
  current : HeadBirth model.plan.hp past (model.head n x past).1
  following : HeadBirth model.plan.hp (model.head n x past).1
    (model.head n (model.write n x past) (model.head n x past).1).1
  etaNonneg : 0 ≤ 8 * model.eta n (i+1)
  weighted :
    PERunWeighted.maxError (tbl.step q left right).2.1 (tbl.step q left right).2.2
      (ratio l (model.write n x past) l.leftStack) (ratio l (model.write n x past) l.rightStack) ≤
    PERunWeighted.maxError left right (ratio l x l.leftStack) (ratio l x l.rightStack) +
      (PETargetDetect.stackBase m : ℝ)^(max left.length right.length+2) * (8 * model.eta n (i+1))


/-- A single actual RUN row including the cleanup write, local K.1 error
injection, and distinct births at the current and following positions. -/
theorem run_step (model : RowModel w init L) (hv : model.Valid)
    (hprecision : model.Precise) (tbl : PERunStep.TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (left right : PERunStack.Stack m)
    (n : ℕ) {i : ℕ} (x : Fin (p+p) → ℚ) (past : Fin i → KV p p)
    (hs : Stored model n i q.val x) (hcache : PERunCachedWrite.Valid model.plan.hp past)
    (hnearL : |ratio l x l.leftStack - PERunStack.encode left| ≤ PERunStep.stackRadius m)
    (hnearR : |ratio l x l.rightStack - PERunStack.encode right| ≤ PERunStep.stackRadius m) :
    RunResult model tbl q left right n x past := by
  let a := model.plan
  let u := ratio l x l.leftStack
  let v := ratio l x l.rightStack
  let κ := positive (asReal x) l.carrier
  let c := PEGeometricOnline.onlineOffset model.basePE model.positionConstant a.a n i
  let active := tbl.branch q (PERunStack.top left) (PERunStack.top right)
  let rule := w.rules active
  let B : ℝ := PETargetDetect.stackBase m
  let left' := PETargetCommit.candidate B w.blank rule 1 u v false
  let right' := PETargetCommit.candidate B w.blank rule 1 u v true
  let next := PERunCommit.runState l rule.nextControl left' right'
  let clean := PERunCommit.runState l q.val u v
  let y := model.write n x past
  let z := model.entrance n x past
  let δ := cleanupDelta model.inputGain model.roundGain p a.a n (i+1)
  have : NeZero p := ⟨by have := model.hp; omega⟩
  have hκ : 0 < κ := lt_of_lt_of_le (by norm_num) hs.carrier
  have hcomp : comparison (asReal x) = κ • pair clean :=
    hs.fields.comparison_eq_runState hv.phase q.property hκ
  have hbranch : PERunStep.targetLogical w init clean = next :=
    (PERunStep.logical_run_near w tbl hv.phase q.property (PERunStack.encode left)
      (PERunStack.encode right) u v (PERunStack.top left) (PERunStack.top right)
      (PERunStack.encode_legal left) (PERunStack.encode_legal right)
      (PERunStack.encode_bounds left) (PERunStack.encode_bounds right) hnearL hnearR).1
  have hleft : |left'| ≤ 1 :=
    PERunStep.selected_candidate_abs_le_one w tbl q left right u v false hnearL hnearR
  have hright : |right'| ≤ 1 :=
    PERunStep.selected_candidate_abs_le_one w tbl q left right u v true hnearL hnearR
  have hmem : rule.nextControl ∈ l.controls := tbl.next_mem active
  have hmoment : halfMoment next ≤ 1 :=
    PETargetTail.halfMoment_le_one _ (PERunStep.run_state_bounds hv.phase hmem _ _ hleft hright)
  have hstart := exact_transition_cleanup_input model.hp a.r hv.radical hv.square past
    w tbl hv.phase q.property left right u v κ c model.eps model.gain model.t0 model.rs hv.reserved
    (fun j => (hcache j).1) hnearL hnearR hv.epsilon hv.gain hκ
    (inverse_carrier_bound hs.carrier) hv.gainBound
  dsimp only at hstart
  change ∃ γ : ℝ, 0 < γ ∧ γ⁻¹^2 ≤ halfMoment (PERunStep.targetLogical w init clean) +
      3*(model.eps:ℝ) ∧
    exactCleanupInput model.eps (model.stages.map Prod.fst)
      (PERunHeadStability.firstResidual model.hp a.r past (WithLp.toLp 2 (κ • pair clean))
        (c : ℝ)) = WithLp.toLp 2 (γ • pair (PERunStep.targetLogical w init clean)) at hstart
  rw [hbranch, ← hcomp] at hstart
  obtain ⟨γ, hγ, hγinv, hexact⟩ := hstart
  have hd := hs.zeros.digit_eq model.plan.hp
  have hb := hs.zeros.bos_eq model.plan.hp
  have hD := hs.zeros.comparison_halfDiff (PEGeometricNumeric.digitSlot model.plan.hp)
    (by norm_num [PEGeometricNumeric.digitSlot])
  have hB := hs.zeros.comparison_halfDiff (PEGeometricNumeric.bosSlot model.plan.hp)
    (by norm_num [PEGeometricNumeric.bosSlot])
  have hnum := generatedCleanupInput_error model.hp a.r (a.radius (i+1)) model.eps x
    (WithLp.toLp 2 (comparison (asReal x))) c a.a n a.dmax a.C a.M a.first past model.stages
    model.last hv.radical hv.square hv.epsilon hv.dim (hv.budget (i+1)) (hv.layerBudget (i+1))
    (hv.radius (i+1)) (fun j => (hcache j).2) hd hb hD hB
  dsimp only at hnum
  rw [hexact] at hnum
  let ref : V p := γ • next
  have hdist : dist (realVector z) (WithLp.toLp 2 (pair ref) : EuclideanSpace ℝ (Fin (p+p))) ≤ δ := by
    have hp : pair ref = γ • pair next := by
      funext j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [ref, pair, Fin.append_left, Pi.smul_apply]
      · simp only [ref, pair, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_neg]
    rw [hp]
    exact entrance_error_le model.inputGain model.roundGain _ _ p a.a n (i+1)
      dist_nonneg (by simpa only [Nat.add_sub_cancel, dist_comm] using hs.paired) hnum
  have hcoord (j : Fin (p+p)) : |(z j : ℝ) - pair ref j| ≤ δ := by
    have h := (PiLp.dist_apply_le (realVector z)
      (WithLp.toLp 2 (pair ref) : EuclideanSpace ℝ (Fin (p+p))) j).trans hdist
    simpa only [Real.dist_eq, realVector, PiLp.toLp_apply] using h
  obtain ⟨hH, hL, hR, _, hA⟩ := PERunCommit.runState_fields hv.phase hmem left' right'
  have hRefH : ref l.carrier = γ := by simp [ref, next, hH]
  have href := reference_smul (PERunCommit.runState_reference hv.phase hmem left' right') γ hγ
  have hrefl : ref l.leftStack = ref l.carrier * left' := by
    simp [ref, next, hL, hH]
  have hrefr : ref l.rightStack = ref l.carrier * right' := by
    simp [ref, next, hR, hH]
  have hrefa : ref l.accept = if rule.nextControl ∈ l.accepting then ref l.carrier else 0 := by
    rw [hRefH]
    change γ * next l.accept = _
    rw [show next l.accept = PERunCommit.acceptValue l rule.nextControl from hA,
      PERunCommit.acceptValue]
    split_ifs <;> simp
  obtain ⟨hδ, hη⟩ := hprecision n (i+1) γ hγ
    (hγinv.trans (add_le_add hmoment le_rfl))
  rw [← hRefH] at hδ
  have hGainR : 0 < (model.gain : ℝ) := by exact_mod_cast hv.gain
  have hEpsR : 0 < (model.eps : ℝ) := by exact_mod_cast hv.epsilon
  obtain ⟨_, _, hκStar⟩ := PERunWriteScale.cleanupScale_margin next l.carrier
    model.eps model.gain γ hEpsR hGainR hγ hγinv hmoment hH hv.gainBound
  obtain ⟨hfields, hzero⟩ := runWrite_fields l rule.nextControl model.gain model.eps z a.a n (i+1)
    a.dmax a.C a.M model.last ref δ href (accept_separate hv.phase) (controls_separate hv.phase)
    hv.reserved hδ hcoord
  obtain ⟨hNew, hWriteL, hWriteR⟩ := runWrite_ratios l rule.nextControl model.gain model.eps z a.a n (i+1)
    a.dmax a.C a.M model.last ref δ left' right' hv.dim hv.epsilon
    (zero_lt_one.trans_le (hv.budget (i+1))) (fun k => zero_lt_one.trans_le (hv.layerBudget (i+1) k))
    href (accept_separate hv.phase) hrefa hrefl hrefr hleft hright hδ hcoord hκStar hη
  have hNow : HeadBirth a.hp past (model.head n x past).1 :=
    nextHead_birth a n model.basePE model.positionConstant x past hs.zeros hcache
  have hNext : HeadBirth a.hp (model.head n x past).1
      (model.head n y (model.head n x past).1).1 :=
    nextHead_birth a n model.basePE model.positionConstant y (model.head n x past).1 hzero hNow.valid
  refine ⟨⟨hfields, hNew, hzero, ?_⟩, hNow, hNext, (abs_nonneg _).trans hWriteL, ?_⟩
  · exact runWrite_comparison_error l model.gain model.eps z a.a n (i+1) a.dmax a.C a.M model.last
  · exact PERunWeighted.selected_branch_max_injection w tbl q left right u v
      (ratio l y l.leftStack) (ratio l y l.rightStack) (8 * model.eta n (i+1))
      (max left.length right.length) (le_max_left _ _) (le_max_right _ _) hWriteL hWriteR

#print axioms RowModel.precision_floor
#print axioms run_step

def RowModel.withPrecision (model : RowModel w init L) (a : ℕ) : RowModel w init L :=
  { model with plan := { model.plan with a := a } }

theorem RowModel.withPrecision_valid (model : RowModel w init L) (hv : model.Valid) (a : ℕ) :
    (model.withPrecision a).Valid :=
  ⟨hv.phase, hv.reserved, hv.radical, hv.square, hv.dim, hv.epsilon, hv.gain,
    hv.gainBound, hv.budget, hv.layerBudget, hv.radius⟩

/-- One fixed precision floor works for every input length and absolute row. -/
theorem RowModel.fixed_precision (model : RowModel w init L) (hv : model.Valid) :
    ∃ a₀, ∀ a, a₀ ≤ a → (model.withPrecision a).Precise := by
  obtain ⟨a₀, h⟩ := model.precision_floor hv.epsilon
  exact ⟨a₀, fun a ha n i γ hγ hi =>
    h a n i ha (model.plan.C i) (model.plan.M i model.last)
      (hv.budget i) (hv.layerBudget i model.last) γ hγ hi⟩

#print axioms RowModel.withPrecision_valid
#print axioms RowModel.fixed_precision

end CoconutDecember.PERunInductionStep
