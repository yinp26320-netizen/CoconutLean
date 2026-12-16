import Coconut.DyadicExpEnclosure
import Coconut.DyadicFingerprintEvaluation
import Coconut.SourcedReferenceLoader

/-!
The D.2 point computation at one supplies the exponential interval for D.3.
Store the evaluated lower weight endpoints in the existing F.3 records.
The node fields are supplied by the caller. This is the digital arithmetic
and record interface, with tape implementation and costs left to the caller.
-/

namespace Coconut.GeneratedMomentWeightRecord

open ComputedMomentAccumulator (Records coefficientTolerance nodeGap)
open DyadicFingerprintEvaluation (DyadicInterval)
open ParameterEvaluationPrecision (weightBits)
open DecodePrecisionSchedule (coefficientBits precision)

/-- Preserve both numerators on the actual D.2 grid. The fingerprint
evaluator intersects this interval with `[2,3]` before using it. -/
def expOne (r : ℕ) : DyadicInterval :=
  let ends := DyadicExpEnclosure.enclose 1 0 r
  ⟨ends.1, ends.2, r+8⟩

theorem expOne_spec (r : ℕ) :
    let out := expOne r
    out.bits = r+8 ∧
      (out.lower : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ (out.upper : ℝ) ∧
      out.upper - out.lower = 1 / (2 : ℚ)^(r+3) := by
  let ends := DyadicExpEnclosure.enclose 1 0 r
  let T := DyadicExpEnclosure.scale r
  have hL : ((expOne r).lower : ℝ) = (ends.1 : ℝ) / (T : ℝ) := by
    simp [expOne, ends, T, DyadicExpEnclosure.scale, DyadicInterval.lower]
  have hU : ((expOne r).upper : ℝ) = (ends.2 : ℝ) / (T : ℝ) := by
    simp [expOne, ends, T, DyadicExpEnclosure.scale, DyadicInterval.upper]
  have hdom : |((1 : ℤ) : ℝ) / (2 : ℝ)^0| ≤ 1 := by norm_num
  obtain ⟨hlo, hhi⟩ := DyadicExpEnclosure.enclose_spec 1 0 r hdom
  have hwidth := (DyadicExpEnclosure.enclose_width 1 0 r).1
  have hcast : ((expOne r).upper : ℝ) - ((expOne r).lower : ℝ) =
      1 / (2 : ℝ)^(r+3) := by
    rw [hU, hL]
    exact hwidth
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [hL]
    simpa [ends, T] using hlo
  · rw [hU]
    simpa [ends, T] using hhi
  · apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hcast

/-- Compute one shared exponential interval, then evaluate each actual
input row in order. The output has one entry for each `Fin N`. -/
def weightTable (p N : ℕ) (eps K : ℚ) :
    Vector DyadicMomentWeightEvaluation.WeightInterval N :=
  let e := expOne (weightBits p N)
  Vector.ofFn (DyadicFingerprintEvaluation.scheduledWeight p eps K e)

/-- Store the two fields from each same evaluated endpoint, without any
change of denominator or additional rounding. -/
def records {N : ℕ} (p : ℕ) (eps K : ℚ) (s : ℕ) (nodes : Fin N → ℤ) : Records N :=
  let table := weightTable p N eps K
  ⟨s, nodes, fun i => (table[i.val]'i.isLt).lowerNumerator, fun i => (table[i.val]'i.isLt).bits⟩

private theorem coefficientTolerance_cast (N : ℕ) :
    (coefficientTolerance N : ℝ) = precision (coefficientBits N) := by
  simp only [coefficientTolerance, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat,
    precision, zpow_neg, zpow_natCast, one_div]

/-- The actual F.3 record decodes to the lower endpoint certified by D.3,
with the lower guard, absolute error and coefficient budget used by F.3. -/
theorem weightRecord_spec {p N : ℕ} (hp : 0 < p) {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K) (s : ℕ) (nodes : Fin N → ℤ) (i : Fin N) :
    let rowRecords := records p eps K s nodes
    let q := MomentSignedRounding.dyadic (rowRecords.weightNumerators i) (rowRecords.weightBits i)
    let τ := precision (weightBits p N)
    rowRecords.weightBits i = weightBits p N+2 ∧
      (q : ℝ) ∈ Set.Icc (1/4 : ℝ) (1/2) ∧
      |(q : ℝ) - ReferenceMomentWeights.momentWeights p eps K N i| ≤ τ ∧
      τ ≤ (coefficientTolerance N : ℝ) /
        (192 * (N : ℝ) * ((2/nodeGap p N)^(N-1)+1)) := by
  obtain ⟨_, hlo, hhi, hwidth⟩ := expOne_spec (weightBits p N)
  obtain ⟨hb, hRange, hnonneg, herror, hbudget⟩ :=
    DyadicFingerprintEvaluation.scheduledWeight_spec hp heps hK _ hlo hhi hwidth.le i
  simp only [records, weightTable, Vector.getElem_ofFn]
  refine ⟨hb, hRange, ?_, ?_⟩
  · let out := DyadicFingerprintEvaluation.scheduledWeight p eps K (expOne (weightBits p N)) i
    change |(out.lower : ℝ) - ReferenceMomentWeights.momentWeights p eps K N i| ≤
      precision (weightBits p N)
    rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hnonneg))]
    linarith only [herror]
  · simpa only [coefficientTolerance_cast, nodeGap] using hbudget

/-- Assemble the existing loader contract with generated weights. The three
node premises are required only for more than one input position. -/
theorem evaluationBounds {p n : ℕ} (hp : 0 < p) {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K) (s : ℕ) (nodes : Fin (n+1) → ℤ)
    (x : Fin (n+1) → ℝ) (ζ : ℝ)
    (hNodeRange : 0 < n → ∀ i,
      (MomentSyntheticQuotient.approximateNode s nodes i : ℝ) ∈ Set.Icc 0 1)
    (hNodeError : 0 < n → ∀ i,
      |(MomentSyntheticQuotient.approximateNode s nodes i : ℝ) - x i| ≤ ζ)
    (hNodeBudget : 0 < n → ζ ≤ min (nodeGap p (n+1)/4)
      ((coefficientTolerance (n+1) : ℝ) /
        (640 * ((n+1 : ℕ) : ℝ)^2 * (4/nodeGap p (n+1))^(n+2)))) :
    SourcedReferenceLoader.EvaluationBounds p (records p eps K s nodes)
      x (ReferenceMomentWeights.momentWeights p eps K (n+1)) ζ
      (precision (weightBits p (n+1))) := by
  refine ⟨hNodeRange, hNodeError, hNodeBudget, ?_, ?_, ?_⟩
  · intro i
    exact (weightRecord_spec hp heps hK s nodes i).2.1.1
  · intro i
    exact (weightRecord_spec hp heps hK s nodes i).2.2.1
  · have h := (weightRecord_spec hp heps hK s nodes (0 : Fin (n+1))).2.2.2
    simpa using h

#print axioms expOne_spec
#print axioms weightRecord_spec
#print axioms evaluationBounds

#guard (expOne 0).bits == 8
#guard (expOne 0).upper - (expOne 0).lower == 1/8
#guard (records 1 1 1 3 (fun _ : Fin 1 => 5)).nodeBits == 3
#guard
  let out := records 1 1 1 3 (fun _ : Fin 1 => 5)
  (1/4 : ℚ) ≤ MomentSignedRounding.dyadic (out.weightNumerators 0) (out.weightBits 0)
#guard
  let out := records 1 1 1 2 (fun i : Fin 2 => (i.val : ℤ)-4)
  out.nodes 0 == -4 && out.nodes 1 == -3
#guard
  let out := records 1 1 1 0 (fun _ : Fin 2 => 0)
  out.weightBits 0 == weightBits 1 2+2 && out.weightBits 1 == weightBits 1 2+2
#guard
  let out := records 1 1 1 0 (fun _ : Fin 2 => 0)
  out.weightNumerators 1 < out.weightNumerators 0

example (x : Fin 1 → ℝ) :
    SourcedReferenceLoader.EvaluationBounds 1 (records 1 1 1 3 (fun _ : Fin 1 => 5)) x
      (ReferenceMomentWeights.momentWeights 1 1 1 1) 0 (precision (weightBits 1 1)) := by
  apply evaluationBounds (n := 0) (by decide) (by norm_num) (by norm_num)
  all_goals intro h; omega

end Coconut.GeneratedMomentWeightRecord
