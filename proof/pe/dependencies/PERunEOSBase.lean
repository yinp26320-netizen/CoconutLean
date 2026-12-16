import PERunInductionStep
import PERunEOSPrecision

/-! The actual numerical EOS write establishes the input invariant of the
same later RUN model, with a finite bit-word specification for its stack. -/
namespace CoconutDecember.PERunEOSBase

open A7 PECleanup PEFirstFeedback PEEOSMargins PEEOSPhase I10 PERunEOSPrecision
open PERunInductionStep PERunCachedWrite PERunFeedback

variable {p L m s n : ℕ} {l : Layout p} {init : Fin p}
  {w : PETargetEOS.Wiring l m s}

/-- EOS and generated positions use the same B.21 read block, stack
base, gain and positional coefficient. -/
structure EOSCompatible (model : RowModel w init L) (q : Fin p) : Prop where
  base : model.basePE = (PETargetDetect.stackBase m : ℚ)
  gain : model.gain = PEEOSScaleBudget.fixedGain p model.eps model.basePE
  alphabet : model.plan.m = (m : ℚ)
  position : 1 ≤ model.positionConstant
  tag : model.t0 = PEGeometricLoadQ.initTagQ l q init
  stack : model.rs = PEGeometricLoadQ.unitQ l.rightStack

theorem EOSCompatible.gain_pos {model : RowModel w init L} {q : Fin p}
    (h : EOSCompatible model q) : 0 < model.gain := by
  rw [h.gain]
  exact_mod_cast PEEOSScaleBudget.fixedGain_pos p model.eps model.basePE

theorem EOSCompatible.gainBound {model : RowModel w init L} {q : Fin p}
    (h : EOSCompatible model q) :
    (model.eps : ℝ)*(2+16*(1+(model.eps : ℝ))) ≤ (model.gain : ℝ)^2 := by
  have hs := PEEOSScaleBudget.fixedGain_B28 p model.eps model.basePE
  simp only [PEEOSScaleBudget.gainThresholdSq, max_le_iff] at hs
  rw [h.gain]
  exact_mod_cast hs.2.2.2

def eosValue (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool) :
    Fin (p+p) → ℚ :=
  let a := model.plan
  let z := PETargetEOS.eosCleanupInput model.hp w a input init q model.positionConstant
    model.eps model.detect model.select model.commit model.last
  runWrite l model.gain model.eps z a.a n (n+2) a.dmax a.C a.M model.last

def eosCache (model : RowModel w init L) (input : Fin n → Bool) : Fin (n+2) → KV p p :=
  PEGeometricPrefix.promptCache
    (PEGeometricOnline.withOnlineOffset model.plan model.basePE model.positionConstant n) input

private theorem eos_initSlots_injective {q : Fin p} (ok : PhaseLayout l init)
    (hq : q ∈ l.controls) (phase : Fin 6) (hPhase : phase = 4 ∨ phase = 5) :
    Function.Injective (PEEOSScaleBudget.initSlots l q (fixedSlots l init phase)) := by
  let f : Fin 5 → Fin 6 := ![0,1,phase,3,2]
  have hf : Function.Injective f := by
    rcases hPhase with h | h <;> subst phase <;> decide
  have hslot (i : Fin 5) :
      PEEOSScaleBudget.initSlots l q (fixedSlots l init phase) i =
        if i = 1 then q else fixedSlots l init (f i) := by
    fin_cases i <;> simp [PEEOSScaleBudget.initSlots, f, fixedSlots]
  intro i j h
  rw [hslot, hslot] at h
  by_cases hi : i = 1 <;> by_cases hj : j = 1
  · exact hi.trans hj.symm
  · exact (ok.controlSeparate q hq (f j) (by simpa only [hi, hj, if_true, if_false] using h)).elim
  · exact (ok.controlSeparate q hq (f i) (by
      simpa only [hi, hj, if_true, if_false] using h.symm)).elim
  · exact hf (ok.fixedDistinct (by simpa only [hi, hj, if_false] using h))

/-- The EOS block's two slot checks are consequences of the common phase
layout, with the phase coordinate instantiated to INIT or RUN. -/
theorem eos_required_slots {q : Fin p} (ok : PhaseLayout l init) (hq : q ∈ l.controls) :
    Function.Injective (PEEOSScaleBudget.initSlots l q init) ∧
      Function.Injective (PEEOSScaleBudget.initSlots l q l.run) :=
  ⟨eos_initSlots_injective ok hq 4 (Or.inl rfl),
    eos_initSlots_injective ok hq 5 (Or.inr rfl)⟩

private theorem eos_slot_distinct (ok : PhaseLayout l init) :
    ¬ kept l l.accept ∧ ∀ j ∈ l.controls, ¬ kept l j ∧ j ≠ l.accept := by
  refine ⟨?_, ?_⟩
  · rintro (h | h | h)
    · exact (by decide : (3 : Fin 6) ≠ 0) (ok.fixedDistinct h)
    · exact (by decide : (3 : Fin 6) ≠ 1) (ok.fixedDistinct h)
    · exact (by decide : (3 : Fin 6) ≠ 2) (ok.fixedDistinct h)
  · intro j hj
    refine ⟨?_, ok.controlSeparate j hj 3⟩
    rintro (h | h | h)
    · exact ok.controlSeparate j hj 0 h
    · exact ok.controlSeparate j hj 1 h
    · exact ok.controlSeparate j hj 2 h

/-- EOS itself already supplies Stored rather than a separate assumed
initial invariant. The first generated birth has zero V and preserves
the actual prompt records including EOS. -/
theorem eos_run_base (model : RowModel w init L) (hv : model.Valid)
    (q : Fin p) (hq : q ∈ l.controls) (compat : EOSCompatible model q)
    (hm : 2 ≤ m) (input : Fin n → Bool) (tol : ℚ) (htol : 0 < tol)
    (htarget : tol ≤ handoffTarget model.eps l.controls.card)
    (hInit : Function.Injective (PEEOSScaleBudget.initSlots l q init))
    (hRun : Function.Injective (PEEOSScaleBudget.initSlots l q l.run))
    (ha : let E := PETargetEOS.eosCleanupGain model.hp w model.plan init q model.eps
      PETargetTail.eosCoefficient (PETargetDetect.stackBase m)
        (max E (PETargetTail.finalWriteGain p model.gain model.eps E)) tol ≤ model.plan.a) :
    let x := eosValue model q input
    let past := eosCache model input
    Stored model n (n+2) q x ∧ PERunCachedWrite.Valid model.plan.hp past ∧
      HeadBirth model.plan.hp past (model.head n x past).1 ∧
      PERunWeighted.maxError ([] : PERunStack.Stack m) (PERunStack.inputStack hm input)
        (ratio l x l.leftStack) (ratio l x l.rightStack) ≤
        8*(tol:ℝ)/(PETargetDetect.stackBase m : ℝ)^4 := by
  have : NeZero p := ⟨by have := model.hp; omega⟩
  dsimp only
  let a := model.plan
  let B : ℚ := PETargetDetect.stackBase m
  let BR : ℝ := PETargetDetect.stackBase m
  let E := PETargetEOS.eosCleanupGain model.hp w a init q model.eps
  let δ := (E:ℝ) * PETargetTail.dyadicUnit a.a n
  let τ := (J5.peBudget (J5.rowPrecision a.a 2 n (n+2)) (a.C (n+2)) (a.M (n+2) model.last) : ℝ)
  let η := τ + Real.sqrt (p+p : ℕ) * (|(model.gain : ℝ)| * δ) / Real.sqrt model.eps
  let z := PETargetEOS.eosCleanupInput model.hp w a input init q model.positionConstant
    model.eps model.detect model.select model.commit model.last
  let x := eosValue model q input
  let past := eosCache model input
  let S := PEGeometricReference.stackEncoding BR input
  have hBQ : (3:ℚ) ≤ B := by
    unfold B PETargetDetect.stackBase
    have : (2:ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have hBR : (B:ℝ) = BR := by simp [B, BR, PETargetDetect.stackBase]
  have hB : (3:ℝ) ≤ BR := by rw [← hBR]; exact_mod_cast hBQ
  have hK : model.gain = PEEOSScaleBudget.fixedGain p model.eps B := by
    rw [compat.gain, compat.base]
  have hn := eosCoefficient_margins_of_le (Nat.pos_of_ne_zero (NeZero.ne p)) B model.gain model.eps E tol
    a.a n a.dmax (a.C (n+2)) (a.M (n+2)) model.last (by linarith only [hBQ])
    hv.epsilon htol (hv.budget (n+2)) (hv.layerBudget (n+2)) ha
  dsimp only at hn
  have hδ : δ ≤ (tol:ℝ) := hn.1
  have hη : η ≤ (tol:ℝ)/BR^(n+4) := by
    rw [← hBR]
    exact hn.2
  obtain ⟨γ, href, hlow, hout, herr⟩ :=
    PETargetEOS.eosCleanupInput_certified model.hp w a input model.positionConstant model.eps
      model.detect model.select model.commit model.last hv.phase hq hm compat.alphabet
      compat.position hv.radical hv.square hv.epsilon hv.dim (hv.budget (n+2))
      (hv.layerBudget (n+2)) (hv.radius (n+2)) hInit hRun
  let ref := γ • phaseState l q l.run S
  obtain ⟨hc, hl, hr, hacc⟩ := PEEOSPhase.runState_fields hv.phase hq S
  have ht := handoffTarget_bounds model.eps l.controls.card (ref l.carrier) hv.epsilon hlow
  have htr : (tol:ℝ) ≤ (handoffTarget model.eps l.controls.card : ℝ) := by exact_mod_cast htarget
  have hplatform : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ)+1)) :=
    hδ.trans (htr.trans ht.2.2)
  have hηquarter : η ≤ 1/4 := hη.trans
    ((div_le_self (by exact_mod_cast htol.le) (one_le_pow₀ (by linarith only [hB]))).trans
      (htr.trans ht.2.1))
  have hleft : ref l.leftStack = ref l.carrier * 0 := by
    simp only [ref, Pi.smul_apply, smul_eq_mul, hl, mul_zero]
  have hright : ref l.rightStack = ref l.carrier * S := by
    simp only [ref, Pi.smul_apply, smul_eq_mul, hr, hc, mul_one]
  have hAccept : ref l.accept = if q ∈ l.accepting then ref l.carrier else 0 := by
    simp only [ref, Pi.smul_apply, smul_eq_mul, hacc, hc, mul_one]
    split_ifs <;> simp
  obtain ⟨haSep, hctrlSep⟩ := eos_slot_distinct hv.phase
  obtain ⟨hfields, hzero⟩ := runWrite_fields l q model.gain model.eps z a.a n (n+2)
    a.dmax a.C a.M model.last ref δ href haSep hctrlSep hv.reserved hplatform herr
  have hout' : 1/2 ≤ scale model.eps 1 (model.gain:ℝ) (halfMoment ref) * ref l.carrier := by
    rw [hK]
    exact hout
  obtain ⟨hcarry, hleftRatio, hrightRatio⟩ := runWrite_ratios l q model.gain model.eps z a.a n (n+2)
    a.dmax a.C a.M model.last ref δ 0 S hv.dim hv.epsilon
    (zero_lt_one.trans_le (hv.budget _)) (fun j => zero_lt_one.trans_le (hv.layerBudget _ j))
    href haSep hAccept hleft hright (by norm_num)
    (by
      obtain ⟨h0,h1⟩ := PEEOSScaleBudget.stackEncoding_bounds BR hB input
      rw [abs_of_nonneg h0]
      exact h1)
    hplatform herr hout' hηquarter
  have hpaired := runWrite_comparison_error l model.gain model.eps z a.a n (n+2)
    a.dmax a.C a.M model.last
  have hmQ : 2 ≤ a.m := by rw [compat.alphabet]; exact_mod_cast hm
  have hcache : PERunCachedWrite.Valid model.plan.hp past :=
    promptCache_valid _ input hmQ
  have hbirth : HeadBirth model.plan.hp past (model.head n x past).1 :=
    nextHead_birth a n model.basePE model.positionConstant x past hzero hcache
  refine ⟨⟨hfields,hcarry,hzero,hpaired⟩, hcache, hbirth, ?_⟩
  apply max_le
  · change BR^([] : PERunStack.Stack m).length *
      |ratio l x l.leftStack - PERunStack.encode ([] : PERunStack.Stack m)| ≤ _
    exact initial_weighted_error BR tol _ n _ (by linarith only [hB])
      (by exact_mod_cast htol.le) (by simp)
      (show |ratio l x l.leftStack - PERunStack.encode ([] : PERunStack.Stack m)| ≤
          8*((tol:ℝ)/BR^(n+4)) from by
        rw [PERunStack.encode]
        exact hleftRatio.trans (mul_le_mul_of_nonneg_left hη (by norm_num)))
  · change BR^(PERunStack.inputStack hm input).length *
      |ratio l x l.rightStack - PERunStack.encode (PERunStack.inputStack hm input)| ≤ _
    apply initial_weighted_error BR tol _ n _ (by linarith only [hB]) (by exact_mod_cast htol.le)
    · simp [PERunStack.inputStack]
    · rw [PERunStack.encodeBits_eq_stackEncoding]
      exact hrightRatio.trans (mul_le_mul_of_nonneg_left hη (by norm_num))

#print axioms EOSCompatible.gain_pos
#print axioms EOSCompatible.gainBound
#print axioms eos_required_slots
#print axioms eos_run_base

end CoconutDecember.PERunEOSBase
