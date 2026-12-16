import Coconut.DyadicNodeFromKey
import Coconut.GeneratedMomentWeightRecord
import Mathlib.Data.Int.Bitwise

/-! The common-denominator conversion of Appendix D.2.2 and its F.3 record. -/
namespace Coconut.CommonMomentNodeRecord

open Coconut.DyadicFingerprintEvaluation (DyadicInterval)
open Coconut.ParameterEvaluationPrecision (nodeBits weightBits)
open Coconut.DecodePrecisionSchedule (precision)

/-- Evaluate each input position once at its requested working precision. -/
private def evaluatedRows {N : ℕ} (lo hi : Fin N → ℚ) (workBits : Fin N → ℕ) :
    Vector DyadicInterval N :=
  Vector.ofFn fun i =>
    DyadicNodeFromKey.evaluate (lo i) (hi i) (ExponentialMomentNodes.queryGrid N) (workBits i)

/-- The largest fractional-bit count in the evaluated table. -/
private def commonBits {N : ℕ} (rows : Vector DyadicInterval N) : ℕ :=
  Finset.univ.sup fun i : Fin N => (rows[i.val]).bits

/-- Align the lower numerators by left shifts on the common grid. -/
def fromKeys {N : ℕ} (lo hi : Fin N → ℚ) (workBits : Fin N → ℕ) : ℕ × (Fin N → ℤ) :=
  let rows := evaluatedRows lo hi workBits
  let s := commonBits rows
  (s, fun i => (rows[i.val]).lowerNumerator <<< ((s - (rows[i.val]).bits : ℕ) : ℤ))

private theorem shift_decode (m : ℤ) {b s : ℕ} (h : b ≤ s) :
    ((m <<< ((s - b : ℕ) : ℤ) : ℤ) : ℚ) / (2 : ℚ)^s = (m : ℚ) / (2 : ℚ)^b := by
  rw [Int.shiftLeft_eq_mul_pow]
  push_cast
  conv_lhs => rhs; rw [← Nat.sub_add_cancel h, pow_add]
  field_simp

/-- The F.3 decoder reads exactly the lower endpoint returned by the
per-position evaluator. The shift does not round the node a second time. -/
theorem decode_eq {N : ℕ} (lo hi : Fin N → ℚ) (workBits : Fin N → ℕ) (i : Fin N) :
    let aligned := fromKeys lo hi workBits
    MomentSyntheticQuotient.approximateNode aligned.1 aligned.2 i =
      (DyadicNodeFromKey.evaluate (lo i) (hi i) (ExponentialMomentNodes.queryGrid N)
        (workBits i)).lower := by
  let rows := evaluatedRows lo hi workBits
  have hBits : (rows[i.val]).bits ≤ commonBits rows := by
    unfold commonBits
    exact Finset.le_sup (f := fun j : Fin N => (rows[j.val]).bits) (Finset.mem_univ i)
  have hRow : rows[i.val] = DyadicNodeFromKey.evaluate (lo i) (hi i)
      (ExponentialMomentNodes.queryGrid N) (workBits i) :=
    Vector.getElem_ofFn i.isLt
  change ((((rows[i.val]).lowerNumerator <<< ((commonBits rows - (rows[i.val]).bits : ℕ) : ℤ)) :
    ℤ) : ℚ) / (MomentSyntheticQuotient.scale (commonBits rows) : ℚ) = _
  rw [MomentSyntheticQuotient.scale, Int.cast_pow, Int.cast_ofNat, shift_decode _ hBits]
  change (rows[i.val]).lower = _
  rw [hRow]

/-- Populate the F.3 node fields and reuse the certified weight generator. -/
def records {N : ℕ} (p : ℕ) (eps K : ℚ) (lo hi : Fin N → ℚ) (workBits : Fin N → ℕ) :
    ComputedMomentAccumulator.Records N :=
  let aligned := fromKeys lo hi workBits
  GeneratedMomentWeightRecord.records p eps K aligned.1 aligned.2

/-- Each aligned node retains the range and one-sided error of its computed lower endpoint. -/
theorem decodedNode_spec {p N : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    (lo hi : Fin N → ℚ) (workBits : Fin N → ℕ) (ζ : ℝ) (i : Fin N)
    (hlo : (lo i : ℝ) ≤ BosBounds.positionKey p eps K (i.val+1))
    (hhi : BosBounds.positionKey p eps K (i.val+1) ≤ (hi i : ℝ))
    (hwidth : (hi i : ℝ) - (lo i : ℝ) ≤ ζ)
    (hprecision : 1 / (2 : ℝ)^workBits i ≤ ζ/16) :
    let aligned := fromKeys lo hi workBits
    let approx := (MomentSyntheticQuotient.approximateNode aligned.1 aligned.2 i : ℝ)
    let x := ExponentialMomentNodes.momentNodes p eps K N i
    approx ∈ Set.Icc (1/2 : ℝ) 1 ∧ 0 ≤ x - approx ∧ x - approx ≤ ζ := by
  dsimp only
  rw [decode_eq lo hi workBits i]
  obtain ⟨hLower, hBelow, hError⟩ := DyadicNodeFromKey.momentNode_spec
    L heps hK i (lo i) (hi i) (workBits i) ζ hlo hhi hwidth hprecision
  have hx := (ExponentialMomentNodes.momentNodes_spec (n := N) L heps hK).1 i
  exact ⟨⟨hLower, (sub_nonneg.mp hBelow).trans hx.2⟩, hBelow, hError⟩

/-- Actual common-grid nodes and generated weights satisfy the loader's complete
evaluation contract at the scheduled tolerances. -/
theorem evaluationBounds {p n : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    (lo hi : Fin (n+1) → ℚ) (workBits : Fin (n+1) → ℕ)
    (hlo : ∀ i, (lo i : ℝ) ≤ BosBounds.positionKey p eps K (i.val+1))
    (hhi : ∀ i, BosBounds.positionKey p eps K (i.val+1) ≤ (hi i : ℝ))
    (hwidth : ∀ i, (hi i : ℝ) - (lo i : ℝ) ≤ precision (nodeBits p (n+1)))
    (hprecision : ∀ i, 1 / (2 : ℝ)^workBits i ≤ precision (nodeBits p (n+1))/16) :
    SourcedReferenceLoader.EvaluationBounds p (records p eps K lo hi workBits)
      (ExponentialMomentNodes.momentNodes p eps K (n+1))
      (ReferenceMomentWeights.momentWeights p eps K (n+1))
      (precision (nodeBits p (n+1))) (precision (weightBits p (n+1))) := by
  let ζ := precision (nodeBits p (n+1))
  let aligned := fromKeys lo hi workBits
  let x := ExponentialMomentNodes.momentNodes p eps K (n+1)
  have hp : 0 < p := by have := L.room; omega
  have hRows (i : Fin (n+1)) := decodedNode_spec L heps hK lo hi workBits ζ i
    (hlo i) (hhi i) (hwidth i) (hprecision i)
  refine GeneratedMomentWeightRecord.evaluationBounds hp heps hK.1 aligned.1 aligned.2 x ζ ?_ ?_ ?_
  · intro _ i
    exact ⟨(by norm_num : (0 : ℝ) ≤ 1/2).trans (hRows i).1.1, (hRows i).1.2⟩
  · intro _ i
    rw [abs_sub_comm, abs_of_nonneg (hRows i).2.1]
    exact (hRows i).2.2
  · intro hn
    have hθ : (ComputedMomentAccumulator.coefficientTolerance (n+1) : ℝ) =
        precision (Coconut.DecodePrecisionSchedule.coefficientBits (n+1)) := by
      simp only [ComputedMomentAccumulator.coefficientTolerance, Rat.cast_inv,
        Rat.cast_pow, Rat.cast_ofNat, precision, zpow_neg, zpow_natCast, one_div]
    have h := (ParameterEvaluationPrecision.requests_fit hp (Nat.succ_pos n)).2.2.2.1
      (show 2 ≤ n+1 by omega)
    simpa only [ComputedMomentAccumulator.nodeGap, hθ] using h

#guard (let out := fromKeys (fun _ : Fin 1 => 1/8) (fun _ => 1/8) (fun _ => 8);
        (out.1, List.ofFn out.2)) == (16, [64503])
#guard
  (let lo := fun i : Fin 2 => if i.val == 0 then 0 else 1/13
   let hi := fun i : Fin 2 => if i.val == 0 then 0 else 1/9
   let bits := fun i : Fin 2 => if i.val == 0 then 5 else 10
   let out := records 4 1 8 lo hi bits
   (out.nodeBits, List.ofFn out.nodes)) == (18, [261632, 260087])
#guard
  (let lo := fun i : Fin 2 => if i.val == 0 then 0 else 3/32
   let hi := fun i : Fin 2 => if i.val == 0 then 0 else 7/64
   let out := fromKeys lo hi (fun _ => 10)
   (out.1, List.ofFn out.2)) == (18, [262128, 260341])
#guard
  (let lo := fun i : Fin 3 => (#v[(1/16 : ℚ), 1/13, 7/64])[i.val]
   let hi := fun i : Fin 3 => (#v[(3/32 : ℚ), 1/9, 1/8])[i.val]
   let bits := fun i : Fin 3 => (#v[6, 11, 8])[i.val]
   let out := fromKeys lo hi bits
   (out.1, List.ofFn out.2)) == (19, [515616, 522227, 522112])

end Coconut.CommonMomentNodeRecord
