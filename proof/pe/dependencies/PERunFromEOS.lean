import PERunEOSBase
import PERunTrajectory
import PERunUniformSchedule

/-! Appendix K on the actual EOS-to-RUN trace of a supplied geometric PE
layout, table and row plan. The fixed coefficient precedes the input. -/
namespace CoconutDecember.PERunFromEOS

open scoped BigOperators
open PECleanup I10 PEObservation PERunInductionStep PERunEOSBase
open PERunUniformSchedule PERunTrajectory PERunWeighted

variable {p L m s n : ℕ} {l : Layout p} {init : Fin p}
  {w : PETargetEOS.Wiring l m s}

def fromEOS (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool) :=
  trajectory model n (n+2) (eosValue model q input) (eosCache model input)

/-- Absolute row indexing for the EOS-inclusive feedback window. -/
def feedbackRows (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (i : ℕ) : Fin (p+p) → ℚ :=
  if n+2 ≤ i then (fromEOS model q input (i-(n+2))).1 else fun _ => 0

@[simp] theorem feedbackRows_at (model : RowModel w init L) (q : Fin p)
    (input : Fin n → Bool) (t : ℕ) :
    feedbackRows model q input (n+2+t) = (fromEOS model q input t).1 := by
  rw [feedbackRows, if_pos (by omega), show n+2+t-(n+2) = t by omega]

structure Certified (model : RowModel w init L) (tbl : PERunStep.TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (hm : 2 ≤ m) (input : Fin n → Bool) : Prop where
  state : ∀ t,
    let cfg := referenceAt tbl q [] (PERunStack.inputStack hm input) t
    let out := fromEOS model q.val input t
    Stored model n (n+2+t) cfg.1.val out.1 ∧
      PERunCachedWrite.Valid model.plan.hp out.2 ∧
      maxError cfg.2.1 cfg.2.2 (ratio l out.1 l.leftStack) (ratio l out.1 l.rightStack)
        ≤ PERunStep.stackRadius m / 2
  births : ∀ t, PERunCachedWrite.HeadBirth model.plan.hp (fromEOS model q.val input t).2
    (fromEOS model q.val input (t+1)).2
  frozen : ∀ t (j : Fin (n+2)),
    (fromEOS model q.val input t).2 (j.castLE (Nat.le_add_right _ _)) = eosCache model input j
  accept : ∀ (H : ℕ) (low high : ℚ), 0 ≤ low → low < high → high ≤ 1/4 →
    (acceptsThrough l (feedbackRows model q.val input) n H high = true ↔
      ∃ t ≤ H, (referenceAt tbl q [] (PERunStack.inputStack hm input) t).1.val ∈ l.accepting) ∧
    ((∀ t ≤ H, (referenceAt tbl q [] (PERunStack.inputStack hm input) t).1.val ∉ l.accepting) →
      ∀ t ≤ H, readout l (feedbackRows model q.val input (n+2+t)) ≤ low)

/-- A single precision coefficient serves every input and finite horizon
of the supplied fixed layout. The EOS row is included at time zero. -/
theorem certified_from_eos (model : RowModel w init L) (hv : model.Valid)
    (tbl : PERunStep.TransitionTable w) (q : {q : Fin p // q ∈ l.controls})
    (compat : EOSCompatible model q.val) (hm : 2 ≤ m) :
    ∃ a₀, ∀ a, a₀ ≤ a → ∀ n (input : Fin n → Bool),
      Certified (model.withPrecision a) tbl q hm input := by
  let R := PERunStep.stackRadius m
  let cap := PEEOSMargins.handoffTarget model.eps l.controls.card
  let B : ℝ := PETargetDetect.stackBase m
  have hR : 0 < R := PERunStep.stackRadius_pos m
  have hB : 1 ≤ B := by
    unfold B PETargetDetect.stackBase
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have htCap := PEEOSMargins.handoffTarget_bounds model.eps l.controls.card
    (1/(2+2*(model.eps:ℝ))) hv.epsilon le_rfl
  have hCap : 0 < (cap:ℝ) := by exact_mod_cast htCap.1
  obtain ⟨tol, htolR, ht⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (cap:ℝ) (R/32) from lt_min hCap (by positivity))
  have htol : 0 < tol := by exact_mod_cast htolR
  have htolCap : tol ≤ cap := by
    exact_mod_cast ht.le.trans (min_le_left (cap:ℝ) (R/32))
  have hSeedBound : 8*(tol:ℝ)/B^4 ≤ R/4 := by
    calc
      _ ≤ 8*(tol:ℝ) := div_le_self (by positivity) (one_le_pow₀ hB)
      _ ≤ R/4 := by linarith only [ht.trans_le (min_le_right (cap:ℝ) (R/32))]
  obtain ⟨aRun, hr⟩ := run_uniform_schedule model hv (R/4) (by positivity)
  let E := PETargetEOS.eosCleanupGain model.hp w model.plan init q.val model.eps
  let aEOS := PETargetTail.eosCoefficient (PETargetDetect.stackBase m)
    (max E (PETargetTail.finalWriteGain p model.gain model.eps E)) tol
  refine ⟨max aEOS aRun, ?_⟩
  intro a ha n input
  let mdl := model.withPrecision a
  have hv' := model.withPrecision_valid hv a
  have hc : EOSCompatible mdl q.val :=
    ⟨compat.base, compat.gain, compat.alphabet, compat.position, compat.tag, compat.stack⟩
  obtain ⟨hprec, hsum⟩ := hr a ((le_max_right _ _).trans ha)
  obtain ⟨hInit, hRun⟩ := eos_required_slots hv.phase q.property
  have hfloor : aEOS ≤ mdl.plan.a := (le_max_left _ _).trans ha
  obtain ⟨hs, hh, _, hseed⟩ := eos_run_base mdl hv' q.val q.property hc hm input tol htol
    htolCap hInit hRun hfloor
  let right := PERunStack.inputStack hm input
  let x := eosValue mdl q.val input
  let past := eosCache mdl input
  have hlen : right.length ≤ n+2 := by simp [right, PERunStack.inputStack]
  have hbudgetHalf (t : ℕ) :
      R/4 + ∑ j ∈ Finset.range t, weightedCharge mdl n (n+2) j ≤ R/2 := by
    have h := hsum n (n+2) t le_rfl
    linarith only [h]
  have htrace := trajectory_runs mdl hv' hprec tbl q [] right n (n+2) x past hs hh
    (by simp) hlen (R/4) (weightedCharge mdl n (n+2)) (hseed.trans hSeedBound)
    (fun _ => le_rfl) (fun t => (hbudgetHalf t).trans (by linarith only [hR]))
  have hz (t : ℕ) : PERunCachedWrite.SourceZero (fromEOS mdl q.val input t).1 :=
    (htrace t).1.zeros
  have hvalid (t : ℕ) : PERunCachedWrite.Valid mdl.plan.hp (fromEOS mdl q.val input t).2 :=
    (htrace t).2.1
  refine ⟨fun t => ⟨(htrace t).1, hvalid t, (htrace t).2.2.trans (hbudgetHalf t)⟩,
    fun t => trajectory_birth mdl n (n+2) t x past (hz t) (hvalid t),
    trajectory_keeps_handoff_cached mdl n (n+2) x past hz hvalid, ?_⟩
  intro H low high hlo hgap hhi
  exact trajectory_deadline mdl tbl q [] right n H x past (feedbackRows mdl q.val input)
    low high hlo hgap hhi (fun t _ => feedbackRows_at mdl q.val input t) (fun t _ => (htrace t).1)

/-- Deadline zero observes the actual EOS row against the initial state. -/
theorem Certified.accept_at_eos {model : RowModel w init L} {tbl : PERunStep.TransitionTable w}
    {q : {q : Fin p // q ∈ l.controls}} {hm : 2 ≤ m} {input : Fin n → Bool}
    (hc : Certified model tbl q hm input) (h₀ : ℚ) (hpos : 0 < h₀) (hhi : h₀ ≤ 1/4) :
    acceptsThrough l (feedbackRows model q.val input) n 0 h₀ = true ↔ q.val ∈ l.accepting := by
  rw [(hc.accept 0 0 h₀ le_rfl hpos hhi).1]
  constructor
  · rintro ⟨t, ht, h⟩
    have ht₀ : t = 0 := by omega
    subst t
    exact h
  · exact fun h => ⟨0, le_rfl, h⟩

#print axioms feedbackRows_at
#print axioms certified_from_eos
#print axioms Certified.accept_at_eos

end CoconutDecember.PERunFromEOS
