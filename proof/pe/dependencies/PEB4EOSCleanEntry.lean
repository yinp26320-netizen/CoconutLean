import PEJ11ExecPrefill
import PERunEOSBase
import PEEOSMargins

/-! B.4, p.49. Feed the certified prompt's actual EOS block result through
the three target blocks and the final rational cleanup write. -/
namespace CoconutDecember.PEB4EOSCleanEntry

open A7 PECleanup PEEOSMargins PEEOSPhase I10 PETargetTail
open PERunEOSBase PERunInductionStep PERunFeedback PERunEOSPrecision PEFirstFeedback

variable {p L m s n : ℕ} {l : Layout p} {init : Fin p}
  {w : PETargetEOS.Wiring l m s}

private theorem base_gt_one (m : ℕ) : (1 : ℚ) < PETargetDetect.stackBase m := by
  unfold PETargetDetect.stackBase
  linarith [Nat.cast_nonneg (α := ℚ) m]

private def execBlock (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool) :=
  let B : ℚ := PETargetDetect.stackBase m
  let K := PEEOSScaleBudget.fixedGain p model.eps B
  PEJ11ExecPrefill.execEOS model.hp model.plan input B model.positionConstant
    (base_gt_one m) l q init model.eps K

private def cleanupFromBlock (model : RowModel w init L) (n : ℕ)
    (x : Fin (p+p) → ℚ) : Fin (p+p) → ℚ :=
  let B : ℚ := PETargetDetect.stackBase m
  let K := PEEOSScaleBudget.fixedGain p model.eps B
  let a := model.plan
  cleanupInputQ w.detect w.select (w.commit init) K model.eps a.a n a.dmax
    (a.C (n+2)) (a.M (n+2)) model.detect model.select model.commit model.last x

/-- The actual physical vector at the last FFN entrance. -/
def execCleanupInput (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool) :=
  cleanupFromBlock model n (execBlock model q input).2

/-- One certified prefill provides the inclusive cache and the first
block output for the final EOS cleanup. -/
def execHandoff (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool) :=
  let prefill := execBlock model q input
  let a := model.plan
  (prefill.1, runWrite l model.gain model.eps (cleanupFromBlock model n prefill.2)
    a.a n (n+2) a.dmax a.C a.M model.last)

theorem execCleanupInput_eq (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool) :
    execCleanupInput model q input =
      PETargetEOS.eosCleanupInput model.hp w model.plan input init q model.positionConstant
        model.eps model.detect model.select model.commit model.last := by
  rw [execCleanupInput, execBlock, PEJ11ExecPrefill.execEOS_eq]
  rfl

theorem execHandoff_eq (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) :
    execHandoff model q input = (eosCache model input, eosValue model q input) := by
  apply Prod.ext
  · change (execBlock model q input).1 = eosCache model input
    rw [execBlock, PEJ11ExecPrefill.execEOS_eq, PEGeometricOnline.eosOnline,
      PEGeometricEOSRun.eosFirstBlock_cache, eosCache, compat.base]
  · change runWrite l model.gain model.eps (execCleanupInput model q input)
      model.plan.a n (n+2) model.plan.dmax model.plan.C model.plan.M model.last = _
    rw [execCleanupInput_eq]
    rfl

private def entranceGain (model : RowModel w init L) (q : Fin p) : ℚ :=
  PETargetEOS.eosCleanupGain model.hp w model.plan init q model.eps

/-- A single coefficient for all input lengths. The tolerance is chosen
from the layout margin and the requested stack error. -/
def requiredPrecision (model : RowModel w init L) (q : Fin p) (tol : ℚ) : ℕ :=
  let E := entranceGain model q
  eosCoefficient (PETargetDetect.stackBase m)
    (max E (finalWriteGain p model.gain model.eps E)) tol

private noncomputable def entranceError (model : RowModel w init L) (q : Fin p) (n : ℕ) : ℝ :=
  (entranceGain model q : ℝ) * dyadicUnit model.plan.a n

private noncomputable def writeError (model : RowModel w init L) (q : Fin p) (n : ℕ) : ℝ :=
  let a := model.plan
  (J5.peBudget (J5.rowPrecision a.a 2 n (n+2)) (a.C (n+2)) (a.M (n+2) model.last) : ℝ) +
    Real.sqrt (p+p : ℕ) * (|(model.gain : ℝ)| * entranceError model q n) / Real.sqrt model.eps

private theorem precision_bounds (model : RowModel w init L) (hv : model.Valid)
    (q : Fin p) (n : ℕ) (tol : ℚ) (htol : 0 < tol)
    (ha : requiredPrecision model q tol ≤ model.plan.a) :
    entranceError model q n ≤ (tol : ℝ) ∧
      writeError model q n ≤ (tol : ℝ) / (PETargetDetect.stackBase m : ℝ)^(n+4) := by
  have h := eosCoefficient_margins_of_le (by have := model.hp; omega : 0 < p)
    (PETargetDetect.stackBase m) model.gain model.eps (entranceGain model q) tol
    model.plan.a n model.plan.dmax (model.plan.C (n+2)) (model.plan.M (n+2)) model.last
    (base_gt_one m).le hv.epsilon htol (hv.budget (n+2)) (hv.layerBudget (n+2)) ha
  have hB : ((PETargetDetect.stackBase m : ℚ) : ℝ) = (PETargetDetect.stackBase m : ℝ) := by
    push_cast [PETargetDetect.stackBase]
    rfl
  rw [hB] at h
  exact h

/-- Derive the plateaus from a bound at the last FFN entrance, using the
reference carrier margin supplied by the three target blocks. -/
theorem execCleanup_plateaus (model : RowModel w init L) (hv : model.Valid)
    (q : Fin p) (hq : q ∈ l.controls) (compat : EOSCompatible model q)
    (hm : 2 ≤ m) (input : Fin n → Bool) (tol : ℚ) (htol : 0 < tol)
    (htarget : tol ≤ handoffTarget model.eps l.controls.card)
    (ha : requiredPrecision model q tol ≤ model.plan.a) :
    Plateaus l q (halfDiff (asReal (execCleanupInput model q input))) := by
  obtain ⟨hInit,hRun⟩ := eos_required_slots hv.phase hq
  obtain ⟨γ, href, hlow, _, herr⟩ := PETargetEOS.eosCleanupInput_certified
    model.hp w model.plan input model.positionConstant model.eps
    model.detect model.select model.commit model.last hv.phase hq hm compat.alphabet
    compat.position hv.radical hv.square hv.epsilon hv.dim
    (hv.budget (n+2)) (hv.layerBudget (n+2)) (hv.radius (n+2)) hInit hRun
  have ht := handoffTarget_bounds model.eps l.controls.card _ hv.epsilon hlow
  apply plateaus_of_physical_error l q _ _ (entranceError model q n) href
  · rw [execCleanupInput_eq]
    exact herr
  · exact (precision_bounds model hv q n tol htol ha).1.trans
      ((by exact_mod_cast htarget : (tol : ℝ) ≤ handoffTarget model.eps l.controls.card).trans ht.2.2)

private theorem phase_fields (q : Fin p)
    (ok : PhaseLayout l init) {y : Fin (p+p) → ℚ} (fields : StoredFields l q (asReal y)) :
    y (Fin.castAdd p init) = 0 ∧ y (Fin.castAdd p l.run) = y (Fin.castAdd p l.carrier) := by
  have hSlot (i j : Fin 6) (h : i ≠ j) : fixedSlots l init i ≠ fixedSlots l init j :=
    fun e => h (ok.fixedDistinct e)
  have hiC : init ≠ l.carrier := hSlot 4 0 (by decide)
  have hiL : init ≠ l.leftStack := hSlot 4 1 (by decide)
  have hiR : init ≠ l.rightStack := hSlot 4 2 (by decide)
  have hiA : init ≠ l.accept := hSlot 4 3 (by decide)
  have hiRun : init ≠ l.run := hSlot 4 5 (by decide)
  have hrC : l.run ≠ l.carrier := hSlot 5 0 (by decide)
  have hrL : l.run ≠ l.leftStack := hSlot 5 1 (by decide)
  have hrR : l.run ≠ l.rightStack := hSlot 5 2 (by decide)
  have hrA : l.run ≠ l.accept := hSlot 5 3 (by decide)
  have hInit := fields.other init (by simp [kept, hiC, hiL, hiR]) hiA
    (fun h => ok.controlSeparate init h 4 rfl)
  have hRun := fields.other l.run (by simp [kept, hrC, hrL, hrR]) hrA
    (fun h => ok.controlSeparate l.run h 5 rfl)
  simp only [base, if_neg hiRun, if_true, zero_mul, one_mul, positive, asReal] at hInit hRun
  exact ⟨by exact_mod_cast hInit, by exact_mod_cast hRun⟩

/-- The executable handoff stores the initial RUN state and both stack
ratios. Observing this EOS row alone is sufficient to test initial
acceptance at any positive threshold no larger than one quarter. -/
theorem execHandoff_spec (model : RowModel w init L) (hv : model.Valid)
    (q : Fin p) (hq : q ∈ l.controls) (compat : EOSCompatible model q)
    (hm : 2 ≤ m) (input : Fin n → Bool) (tol : ℚ) (htol : 0 < tol)
    (htarget : tol ≤ handoffTarget model.eps l.controls.card)
    (ha : requiredPrecision model q tol ≤ model.plan.a) (η : ℝ) (hη : 8*(tol : ℝ) ≤ η) :
    let y := (execHandoff model q input).2
    let B : ℝ := PETargetDetect.stackBase m
    Stored model n (n+2) q y ∧
      y (Fin.castAdd p init) = 0 ∧ y (Fin.castAdd p l.run) = y (Fin.castAdd p l.carrier) ∧
      |ratio l y l.leftStack| ≤ η / B^n ∧
      |ratio l y l.rightStack - PEGeometricReference.stackEncoding B input| ≤ η / B^n ∧
      (PEObservation.readout l y = if q ∈ l.accepting then y (Fin.castAdd p l.carrier) else 0) ∧
      ∀ h₀ : ℚ, 0 < h₀ → h₀ ≤ 1/4 → (h₀ ≤ PEObservation.readout l y ↔ q ∈ l.accepting) := by
  dsimp only
  rw [execHandoff_eq model q input compat]
  obtain ⟨hInit,hRun⟩ := eos_required_slots hv.phase hq
  have hs := (eos_run_base model hv q hq compat hm input tol htol htarget hInit hRun ha).1
  obtain ⟨hInitZero,hRunSet⟩ := phase_fields q hv.phase hs.fields
  obtain ⟨hδ,hwrite⟩ := precision_bounds model hv q n tol htol ha
  let B : ℝ := PETargetDetect.stackBase m
  have hB : 1 ≤ B := by
    dsimp [B, PETargetDetect.stackBase]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have htol0 : (0 : ℝ) ≤ (tol : ℝ) := by exact_mod_cast htol.le
  have hη0 : 0 ≤ η := (mul_nonneg (by norm_num) htol0).trans hη
  have hquarter : writeError model q n ≤ 1/4 := by
    have htolQ : tol ≤ (1/4 : ℚ) := htarget.trans (min_le_left _ _)
    have htolR : (tol : ℝ) ≤ (1/4 : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 htolQ
    exact hwrite.trans ((div_le_self htol0 (one_le_pow₀ hB)).trans htolR)
  have hK : model.gain = PEEOSScaleBudget.fixedGain p model.eps
      (PETargetDetect.stackBase m : ℚ) := compat.gain.trans (by rw [compat.base])
  have hδ' : entranceError model q n ≤ (handoffTarget model.eps l.controls.card : ℝ) :=
    hδ.trans (by exact_mod_cast htarget)
  have hquarter' := hquarter
  unfold writeError at hquarter'
  rw [hK] at hquarter'
  obtain ⟨_, ⟨_, hleft, hright⟩, haccept, _⟩ := PETargetEOS.eos_handoff_certified
    model.hp w model.plan input model.positionConstant model.eps
    model.detect model.select model.commit model.last hv.phase hq hm compat.alphabet
    compat.position hv.radical hv.square hv.epsilon hv.dim (hv.budget (n+2))
    (hv.layerBudget (n+2)) (hv.radius (n+2)) hInit hRun hv.reserved hδ' hquarter'
  let y := eosValue model q input
  have haccept' : PEObservation.readout l y =
      if q ∈ l.accepting then y (Fin.castAdd p l.carrier) else 0 := by
    simpa only [y, eosValue, hK, runWrite, PEEOSHandoff.eosWrite] using haccept
  have hleft' : |ratio l y l.leftStack| ≤ 8 * writeError model q n := by
    simpa only [y, eosValue, hK, runWrite, PEEOSHandoff.eosWrite, ratio, asReal, positive,
      writeError, entranceError, entranceGain] using hleft
  have hright' : |ratio l y l.rightStack - PEGeometricReference.stackEncoding B input| ≤
      8 * writeError model q n := by
    simpa only [y, eosValue, hK, runWrite, PEEOSHandoff.eosWrite, ratio, asReal, positive,
      writeError, entranceError, entranceGain, B] using hright
  have hstack : 8 * writeError model q n ≤ η / B^n := calc
    _ ≤ 8 * ((tol : ℝ) / B^(n+4)) := mul_le_mul_of_nonneg_left hwrite (by norm_num)
    _ = 8 * (tol : ℝ) / B^(n+4) := (mul_div_assoc _ _ _).symm
    _ ≤ η / B^(n+4) := div_le_div_of_nonneg_right hη (by positivity)
    _ ≤ η / B^n := div_le_div_of_nonneg_left hη0 (pow_pos hB0 _) (pow_le_pow_right₀ hB (by omega))
  refine ⟨hs,hInitZero,hRunSet,hleft'.trans hstack,hright'.trans hstack,haccept',?_⟩
  intro h₀ hpos hhi
  have hcarrier : (1/4 : ℚ) ≤ y (Fin.castAdd p l.carrier) := by
    apply (Rat.cast_le (K := ℝ)).1
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact hs.carrier
  exact PEObservation.reachesThreshold_iff l y q h₀ hpos (hhi.trans hcarrier) haccept'

/-- An empty prompt initializes both ideal stack ratios at zero. The
actual numerical EOS still decides whether the initial control accepts. -/
theorem execHandoff_empty (model : RowModel w init L) (hv : model.Valid)
    (q : Fin p) (hq : q ∈ l.controls) (compat : EOSCompatible model q)
    (hm : 2 ≤ m) (tol : ℚ) (htol : 0 < tol)
    (htarget : tol ≤ handoffTarget model.eps l.controls.card)
    (ha : requiredPrecision model q tol ≤ model.plan.a) (η : ℝ) (hη : 8*(tol : ℝ) ≤ η) :
    let y := (execHandoff model q (Fin.elim0 : Fin 0 → Bool)).2
    |ratio l y l.leftStack| ≤ η ∧ |ratio l y l.rightStack| ≤ η ∧
      ∀ h₀ : ℚ, 0 < h₀ → h₀ ≤ 1/4 → (h₀ ≤ PEObservation.readout l y ↔ q ∈ l.accepting) := by
  obtain ⟨_, _, _, hl, hr, _, haccept⟩ := execHandoff_spec model hv q hq compat hm
    (Fin.elim0 : Fin 0 → Bool) tol htol htarget ha η hη
  exact ⟨by simpa using hl, by simpa [PEGeometricReference.stackEncoding] using hr, haccept⟩

#print axioms execCleanupInput_eq
#print axioms execHandoff_eq
#print axioms execCleanup_plateaus
#print axioms execHandoff_spec
#print axioms execHandoff_empty

end CoconutDecember.PEB4EOSCleanEntry
