import PERunInductionStep
import PERunSum

/-! A fixed geometric PE precision coefficient jointly closes the
one-row cleanup margins and the accumulated K.2 RUN charges. -/
namespace CoconutDecember.PERunUniformSchedule

open scoped BigOperators
open PECleanup PERunInductionStep PERunPrecision

variable {p L m s : ℕ} {l : Layout p} {init : Fin p}
  {w : PETargetEOS.Wiring l m s}

/-- Charge the actual RUN write error at the stack length bound for
transition `t`, starting at the completed absolute row `I`. -/
noncomputable def weightedCharge (model : RowModel w init L) (n I t : ℕ) : ℝ :=
  (PETargetDetect.stackBase m : ℝ)^(n+2*t+4) * (8*model.eta n (I+t+1))

private theorem stackBase_ge_one : (1 : ℝ) ≤ PETargetDetect.stackBase m := by
  unfold PETargetDetect.stackBase
  linarith only [Nat.cast_nonneg (α := ℝ) m]

/-- Dominate each actual weighted charge by the fixed coefficient and
the stored-grid units of the preceding and current rows. -/
theorem weightedCharge_le (model : RowModel w init L) (hv : model.Valid) (n I t : ℕ) :
    weightedCharge model n I t ≤ 8 * outputEnvelope model.inputGain model.roundGain p model.gain model.eps *
      ((PETargetDetect.stackBase m : ℝ)^(n+2*t+4) *
        (rowErrorUnit model.plan.a n (I+t) + rowErrorUnit model.plan.a n (I+t+1))) := by
  let i := I+t+1
  let B : ℝ := PETargetDetect.stackBase m
  let E := outputEnvelope model.inputGain model.roundGain p model.gain model.eps
  have hb : 0 ≤ B := zero_le_one.trans (stackBase_ge_one (m := m))
  have hs : 0 ≤ B^(n+2*t+4) := pow_nonneg hb _
  have h := cleanup_eta_le model.inputGain model.roundGain p model.plan.a n i
    (model.plan.C i) (model.plan.M i model.last) model.gain model.eps (hv.budget i)
    (hv.layerBudget i model.last)
  change model.eta n i ≤ E * (rowErrorUnit model.plan.a n (i-1) + rowErrorUnit model.plan.a n i) at h
  have hprev : i-1 = I+t := rfl
  rw [hprev] at h
  change B^(n+2*t+4) * (8*model.eta n i) ≤ _
  calc
    _ ≤ B^(n+2*t+4) * (8*(E * (rowErrorUnit model.plan.a n (I+t) + rowErrorUnit model.plan.a n i))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) hs
    _ = _ := by change _ = 8*E*(B^(n+2*t+4) * _); ring


/-- The total of actual RUN charges is uniformly small at all prompt
lengths, starting rows at or after EOS, and finite horizons. -/
theorem run_weighted_charge_sum_small (model : RowModel w init L) (hv : model.Valid)
    (tol : ℝ) (htol : 0 < tol) :
    ∃ a₀ : ℕ, ∀ a n I t : ℕ, a₀ ≤ a → n+2 ≤ I →
      (∑ j ∈ Finset.range t, weightedCharge (model.withPrecision a) n I j) ≤ tol := by
  let C₀ := 8 * outputEnvelope model.inputGain model.roundGain p model.gain model.eps
  let B : ℝ := PETargetDetect.stackBase m
  have hB : 1 ≤ B := stackBase_ge_one (m := m)
  have hC : 0 ≤ C₀ := mul_nonneg (by norm_num) (outputEnvelope_nonneg ..)
  obtain ⟨a₀, hsmall⟩ := PERunSum.run_weighted_sum_small B C₀ tol hB hC htol
  refine ⟨a₀, ?_⟩
  intro a n I t ha hI
  have hv' := model.withPrecision_valid hv a
  have hExp (j : ℕ) : n+2*(j+1)+2 = n+2*j+4 := by omega
  calc
    _ ≤ ∑ j ∈ Finset.range t, C₀ *
        (B^(n+2*j+4) * (rowErrorUnit a n (I+j) + rowErrorUnit a n (I+j+1))) := by
      exact Finset.sum_le_sum fun j _ => weightedCharge_le (model.withPrecision a) hv' n I j
    _ = C₀ * (∑ j ∈ Finset.range t,
        B^(n+2*j+4) * (rowErrorUnit a n (I+j) + rowErrorUnit a n (I+j+1))) :=
      (Finset.mul_sum ..).symm
    _ ≤ tol := by simpa only [hExp] using hsmall a n I t ha hI

/-- One precision floor gives both the physical cleanup margins and the
full K.2 weighted-error budget. The model and tolerance determine the
floor before choosing the prompt length or the number of RUN steps. -/
theorem run_uniform_schedule (model : RowModel w init L) (hv : model.Valid)
    (tol : ℝ) (htol : 0 < tol) :
    ∃ a₀ : ℕ, ∀ a, a₀ ≤ a → (model.withPrecision a).Precise ∧
      (∀ n I t : ℕ, n+2 ≤ I →
        (∑ j ∈ Finset.range t, weightedCharge (model.withPrecision a) n I j) ≤ tol) := by
  obtain ⟨aPrecise, hp⟩ := model.fixed_precision hv
  obtain ⟨aSum, hs⟩ := run_weighted_charge_sum_small model hv tol htol
  refine ⟨max aPrecise aSum, ?_⟩
  exact fun a ha => ⟨hp a ((le_max_left _ _).trans ha), fun n I t =>
    hs a n I t ((le_max_right _ _).trans ha)⟩

#print axioms weightedCharge_le
#print axioms run_weighted_charge_sum_small
#print axioms run_uniform_schedule

end CoconutDecember.PERunUniformSchedule
