import PEB4EOSCleanEntry
import PERunFromEOS
import PEJ11RowOffset

/-! B.4, pp. 52–53, and (K.1), p. 137. On the first target row the
rational evaluator receives the stored EOS vector and the entire inclusive cache. -/
namespace CoconutDecember.PEB4FirstFeedback

open PECleanup PEFirstFeedback J5 I10
open PERunInductionStep PERunFeedback PERunTailStability PERunEOSBase
open PERunTrajectory PERunWeighted PERunCachedWrite PEGeometricNumeric

variable {p L m s n : ℕ} {l : Layout p} {init : Fin p}
  {w : PETargetEOS.Wiring l m s}

private theorem base_gt_one (model : RowModel w init L) {q : Fin p}
    (compat : EOSCompatible model q) : 1 < model.basePE := by
  rw [compat.base]
  unfold PETargetDetect.stackBase
  linarith [Nat.cast_nonneg (α := ℚ) m]

/-- Compute the positional offset at the first generated row's precision. -/
def firstOffset (model : RowModel w init L) {q : Fin p}
    (compat : EOSCompatible model q) (n : ℕ) : ℚ :=
  let B := model.basePE
  let C := model.positionConstant
  let a := model.plan.a
  (PEJ11RowOffset.rowOffset B C (rowPrecision a 2 n (n+3)) (n+3)).get (by
    rw [PEJ11RowOffset.rowOffset_eq_onlineOffset B C a n (n+2) (base_gt_one model compat)]
    rfl)

private theorem firstOffset_eq (model : RowModel w init L) {q : Fin p}
    (compat : EOSCompatible model q) (n : ℕ) :
    firstOffset model compat n =
      PEGeometricOnline.onlineOffset model.basePE model.positionConstant model.plan.a n (n+2) := by
  unfold firstOffset
  dsimp only
  rw [Option.get_eq_getD (fallback := (0 : ℚ)),
    PEJ11RowOffset.rowOffset_eq_onlineOffset _ _ _ _ (n+2) (base_gt_one model compat)]
  rfl

/-- The two observation rows, cache and attention reads at the first transition. -/
structure Result (p n : ℕ) where
  eosHidden : Fin (p+p) → ℚ
  hidden : Fin (p+p) → ℚ
  cache : Fin (n+3) → KV p p
  headRead : Fin p → ℚ

/-- Use the first head's returned cache and its two reads in the same
execution, after computing the current row's certified common offset. -/
def execFirstFeedback (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) : Result p n :=
  let eos := PEB4EOSCleanEntry.execHandoff model q input
  let a := model.plan
  let c := firstOffset model compat n
  let head := firstHead a.hp a.r (a.radius (n+3)) eos.2 c a.a n a.dmax a.C a.M a.first eos.1
  let residual := PEGeometricLoadQ.attentionResidualQ model.hp (shifted eos.2 c)
    (head.2 (digitLane a.hp)) (head.2 (bosLane a.hp))
  let entrance := rationalCleanupInput model.eps a.a n (n+3) a.dmax (a.C (n+3))
    (a.M (n+3)) model.stages model.last residual
  ⟨eos.2, runWrite l model.gain model.eps entrance a.a n (n+3) a.dmax a.C a.M model.last,
    head.1, head.2⟩

theorem execFirstFeedback_eq (model : RowModel w init L) (q : Fin p)
    (input : Fin n → Bool) (compat : EOSCompatible model q) :
    execFirstFeedback model q input compat =
      ⟨(PERunFromEOS.fromEOS model q input 0).1, (PERunFromEOS.fromEOS model q input 1).1,
        (PERunFromEOS.fromEOS model q input 1).2,
        (model.head n (eosValue model q input) (eosCache model input)).2⟩ := by
  rw [execFirstFeedback, firstOffset_eq, PEB4EOSCleanEntry.execHandoff_eq model q input compat]
  rfl

/-- The first generated key and value are written on this row's own
grid, using the complete EOS vector in the current projections. -/
theorem execFirstFeedback_grid (model : RowModel w init L) (q : Fin p)
    (input : Fin n → Bool) (compat : EOSCompatible model q) :
    let a := model.plan
    let eos := PEB4EOSCleanEntry.execHandoff model q input
    (execFirstFeedback model q input compat).cache (Fin.last (n+2)) =
      roundKV (PEOnlineCleanup.rowGrid a.a 2 n (n+3) a.dmax a.C a.M)
        (projectKV (weights a.hp a.r) (shifted eos.2 (firstOffset model compat n))) :=
  firstHead_current model.plan.hp model.plan.r (model.plan.radius (n+3)) _ _
    model.plan.a n model.plan.dmax model.plan.C model.plan.M model.plan.first _

/-- The completed EOS supplies the initial storage and decoding
invariants. The actual first target block selects the table successor
and charges one ordinary row of weighted error. -/
theorem execFirstFeedback_spec (model : RowModel w init L) (hv : model.Valid)
    (hprec : model.Precise) (tbl : PERunStep.TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (compat : EOSCompatible model q.val)
    (hm : 2 ≤ m) (input : Fin n → Bool) (tol : ℚ) (htol : 0 < tol)
    (htarget : tol ≤ PEEOSMargins.handoffTarget model.eps l.controls.card)
    (ha : PEB4EOSCleanEntry.requiredPrecision model q.val tol ≤ model.plan.a)
    (hseed : 8*(tol : ℝ)/(PETargetDetect.stackBase m : ℝ)^4 ≤ PERunStep.stackRadius m) :
    let eos := PEB4EOSCleanEntry.execHandoff model q.val input
    let out := execFirstFeedback model q.val input compat
    let right := PERunStack.inputStack hm input
    let next := tbl.step q [] right
    Stored model n (n+2) q.val out.eosHidden ∧
      HeadBirth model.plan.hp eos.1 out.cache ∧
      Good model.plan.hp out.headRead ∧
      Stored model n (n+3) next.1.val out.hidden ∧
      maxError next.2.1 next.2.2 (ratio l out.hidden l.leftStack) (ratio l out.hidden l.rightStack) ≤
        8*(tol : ℝ)/(PETargetDetect.stackBase m : ℝ)^4 +
          (PETargetDetect.stackBase m : ℝ)^(n+2) * (8 * model.eta n (n+3)) := by
  obtain ⟨hInit,hRun⟩ := eos_required_slots hv.phase q.property
  obtain ⟨hs, hcache, _, herror⟩ := eos_run_base model hv q.val q.property compat hm input tol
    htol htarget hInit hRun ha
  let x := eosValue model q.val input
  let past := eosCache model input
  let right := PERunStack.inputStack hm input
  obtain ⟨hleft, hright⟩ := ratios_le_of_maxError_le [] right (ratio l x l.leftStack)
    (ratio l x l.rightStack) (PERunStep.stackRadius m) (herror.trans hseed)
  have hstep := run_step model hv hprec tbl q [] right n x past hs hcache hleft hright
  let a := model.plan
  have hread := (firstHead_generated a.hp a.r (a.radius (n+3)) x
    (PEGeometricOnline.onlineOffset model.basePE model.positionConstant a.a n (n+2))
    a.a n a.dmax a.C a.M a.first past (hs.zeros.digit_eq a.hp) (hs.zeros.bos_eq a.hp)
    (fun k => (hcache k).1)).2.2
  dsimp only
  rw [execFirstFeedback_eq, PEB4EOSCleanEntry.execHandoff_eq model q.val input compat]
  refine ⟨hs, hstep.current, hread, hstep.stored, ?_⟩
  have hlen : right.length = n := by simp [right, PERunStack.inputStack]
  have hweighted := hstep.weighted.trans (add_le_add herror le_rfl)
  rw [List.length_nil, hlen, Nat.zero_max] at hweighted
  exact hweighted

/-- Absolute observation positions for the window containing EOS and
the first target output. -/
def observationRows (out : Result p n) (i : ℕ) : Fin (p+p) → ℚ :=
  if i = n+2 then out.eosHidden else if i = n+3 then out.hidden else fun _ => 0

private theorem stored_threshold (model : RowModel w init L) (n i : ℕ) (q : Fin p)
    (y : Fin (p+p) → ℚ) (hy : Stored model n i q y)
    (high : ℚ) (hpos : 0 < high) (hmax : high ≤ 1/4) :
    high ≤ PEObservation.readout l y ↔ q ∈ l.accepting := by
  have hc : (1/4 : ℚ) ≤ y (Fin.castAdd p l.carrier) := by
    apply (Rat.cast_le (K := ℝ)).1
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact hy.carrier
  have ha := hy.fields.accept
  change (y (Fin.castAdd p l.accept) : ℝ) =
    if q ∈ l.accepting then (y (Fin.castAdd p l.carrier) : ℝ) else 0 at ha
  apply PEObservation.reachesThreshold_iff l y q high hpos (hmax.trans hc)
  unfold PEObservation.readout
  split_ifs with h <;> simp only [h, if_true, if_false] at ha <;> exact_mod_cast ha

/-- A zero deadline observes the initial state at EOS. One target
transition adds its successor's acceptance observation at n+3. -/
theorem execFirstFeedback_observation (model : RowModel w init L) (hv : model.Valid)
    (hprec : model.Precise) (tbl : PERunStep.TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (compat : EOSCompatible model q.val)
    (hm : 2 ≤ m) (input : Fin n → Bool) (tol : ℚ) (htol : 0 < tol)
    (htarget : tol ≤ PEEOSMargins.handoffTarget model.eps l.controls.card)
    (ha : PEB4EOSCleanEntry.requiredPrecision model q.val tol ≤ model.plan.a)
    (hseed : 8*(tol : ℝ)/(PETargetDetect.stackBase m : ℝ)^4 ≤ PERunStep.stackRadius m)
    (high : ℚ) (hpos : 0 < high) (hmax : high ≤ 1/4) :
    let rows := observationRows (execFirstFeedback model q.val input compat)
    let next := tbl.step q [] (PERunStack.inputStack hm input)
    (PEObservation.acceptsThrough l rows n 0 high = true ↔ q.val ∈ l.accepting) ∧
    (PEObservation.acceptsThrough l rows n 1 high = true ↔
      q.val ∈ l.accepting ∨ next.1.val ∈ l.accepting) := by
  obtain ⟨h0, _, _, h1, _⟩ := execFirstFeedback_spec model hv hprec tbl q compat hm input
    tol htol htarget ha hseed
  let out := execFirstFeedback model q.val input compat
  let rows := observationRows out
  have heos : high ≤ PEObservation.readout l (rows (n+2)) ↔ q.val ∈ l.accepting := by
    simpa only [rows, observationRows, if_pos rfl, if_true] using
      stored_threshold model n (n+2) q.val out.eosHidden h0 high hpos hmax
  have hfirst : high ≤ PEObservation.readout l (rows (n+3)) ↔
      (tbl.step q [] (PERunStack.inputStack hm input)).1.val ∈ l.accepting := by
    have hne : n+3 ≠ n+2 := by omega
    simpa only [rows, observationRows, if_neg hne, if_pos rfl, if_true] using
      stored_threshold model n (n+3) _ out.hidden h1 high hpos hmax
  change (PEObservation.acceptsThrough l rows n 0 high = true ↔ _) ∧
    (PEObservation.acceptsThrough l rows n 1 high = true ↔ _)
  constructor
  · rw [PEObservation.acceptsThrough_zero, decide_eq_true_eq]
    exact heos
  · rw [PEObservation.acceptsThrough_iff]
    constructor
    · rintro ⟨t, ht, hread⟩
      have ht' : t = 0 ∨ t = 1 := by omega
      rcases ht' with rfl | rfl
      · exact Or.inl (heos.mp hread)
      · exact Or.inr (hfirst.mp hread)
    · rintro (h | h)
      · exact ⟨0, by decide, heos.mpr h⟩
      · exact ⟨1, by decide, hfirst.mpr h⟩

/-- At the upper admissible observation threshold and with an empty
prompt, the first transition reads two initially empty stacks. -/
theorem execFirstFeedback_empty_observation (model : RowModel w init L) (hv : model.Valid)
    (hprec : model.Precise) (tbl : PERunStep.TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (compat : EOSCompatible model q.val)
    (hm : 2 ≤ m) (tol : ℚ) (htol : 0 < tol)
    (htarget : tol ≤ PEEOSMargins.handoffTarget model.eps l.controls.card)
    (ha : PEB4EOSCleanEntry.requiredPrecision model q.val tol ≤ model.plan.a)
    (hseed : 8*(tol : ℝ)/(PETargetDetect.stackBase m : ℝ)^4 ≤ PERunStep.stackRadius m) :
    let rows := observationRows (execFirstFeedback model q.val (Fin.elim0 : Fin 0 → Bool) compat)
    (PEObservation.acceptsThrough l rows 0 0 (1/4) = true ↔ q.val ∈ l.accepting) ∧
    (PEObservation.acceptsThrough l rows 0 1 (1/4) = true ↔
      q.val ∈ l.accepting ∨ (tbl.step q [] []).1.val ∈ l.accepting) := by
  simpa only [PERunStack.inputStack, List.ofFn_zero] using
    execFirstFeedback_observation model hv hprec tbl q compat hm (Fin.elim0 : Fin 0 → Bool)
      tol htol htarget ha hseed (1/4) (by norm_num) le_rfl

#print axioms execFirstFeedback_eq
#print axioms execFirstFeedback_grid
#print axioms execFirstFeedback_spec
#print axioms execFirstFeedback_observation
#print axioms execFirstFeedback_empty_observation

end CoconutDecember.PEB4FirstFeedback
