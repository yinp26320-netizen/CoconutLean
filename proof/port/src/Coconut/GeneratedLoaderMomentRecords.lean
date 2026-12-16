import Coconut.CommonMomentNodeRecord
import Coconut.DyadicKeyFromFingerprint

/-! Generate the records used by the NoPE logical loader from input positions
(appendices D.3 and F.1–F.3). -/

namespace Coconut.GeneratedLoaderMomentRecords

open Coconut.DyadicFingerprintEvaluation (DyadicInterval)
open Coconut.ParameterEvaluationPrecision (nodeBits weightBits)
open Coconut.DecodePrecisionSchedule (precision)
open Coconut.ComputedMomentAccumulator (Records)

/-- Compute the certified key enclosure for the actual input row. -/
def keyInterval (p : ℕ) (eps K : ℚ) {N : ℕ} (i : Fin N) : DyadicInterval :=
  DyadicKeyFromFingerprint.fromPosition p eps K (i.val+1)
    (DyadicKeyFromFingerprint.targetBits p eps K (nodeBits p N))

private theorem keyInterval_spec {p N : ℕ} (hp : 0 < p) {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K) (i : Fin N) :
    let key := keyInterval p eps K i
    let k := BosBounds.positionKey p eps K (i.val+1)
    (key.lower : ℝ) ≤ k ∧ k ≤ (key.upper : ℝ) ∧
      (key.upper : ℝ) - (key.lower : ℝ) ≤ precision (nodeBits p N) := by
  have h := DyadicKeyFromFingerprint.fromPosition_spec hp heps hK i (nodeBits p N)
  refine ⟨h.2.1.1, h.2.1.2, ?_⟩
  simpa only [keyInterval, Rat.cast_sub, Rat.cast_div, Rat.cast_inv, Rat.cast_one, Rat.cast_pow,
    Rat.cast_ofNat, precision, zpow_neg, zpow_natCast, one_div] using
    (Rat.cast_le (K := ℝ)).mpr h.2.2

private theorem nodeWorkPrecision (b : ℕ) :
    1 / (2 : ℝ)^(b+4) ≤ precision b / 16 := by
  apply le_of_eq
  norm_num [precision, zpow_neg, zpow_natCast, pow_add, one_div, mul_inv_rev,
    div_eq_mul_inv, mul_comm]

/-- A singleton has a constant Lagrange basis. Use a unit node record and
compute its weight. Multiple inputs use the actual common-grid lower endpoints. -/
def records (p : ℕ) (eps K : ℚ) (n : ℕ) : Records (n+1) :=
  match n with
  | 0 => GeneratedMomentWeightRecord.records p eps K 0 (fun _ => 1)
  | n+1 => CommonMomentNodeRecord.records p eps K
      (fun i => (keyInterval p eps K i).lower)
      (fun i => (keyInterval p eps K i).upper)
      (fun _ => nodeBits p (n+2) + 4)

/-- The common grid retains the four working bits and the eight bits emitted
by the exponential evaluator. -/
theorem nodeBits_eq (p n : ℕ) (eps K : ℚ) :
    (records p eps K (n+1)).nodeBits = nodeBits p (n+2) + 12 := by
  change (Finset.univ.sup fun i : Fin (n+2) =>
    ((Vector.ofFn fun j : Fin (n+2) =>
      DyadicNodeFromKey.evaluate (keyInterval p eps K j).lower (keyInterval p eps K j).upper
        (ExponentialMomentNodes.queryGrid (n+2)) (nodeBits p (n+2) + 4))[i.val]).bits) = _
  simp only [Vector.getElem_ofFn]
  change (Finset.univ.sup fun _ : Fin (n+2) => nodeBits p (n+2) + 12) = _
  exact Finset.sup_const Finset.univ_nonempty _

/-- For each row of a multi-input record, decoding returns the actual
lower endpoint computed for that row's position. -/
theorem decodedNode_eq {p n : ℕ} (eps K : ℚ) (i : Fin (n+2)) :
    let out := records p eps K (n+1)
    let key := keyInterval p eps K i
    MomentSyntheticQuotient.approximateNode out.nodeBits out.nodes i =
      (DyadicNodeFromKey.evaluate key.lower key.upper (ExponentialMomentNodes.queryGrid (n+2))
        (nodeBits p (n+2) + 4)).lower :=
  CommonMomentNodeRecord.decode_eq _ _ _ i

/-- The record consumed at a multi-input row is a lower approximation
of the true node at the scheduled tolerance. -/
theorem decodedNode_spec {p n : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (i : Fin (n+2)) :
    let out := records p eps K (n+1)
    let approx := (MomentSyntheticQuotient.approximateNode out.nodeBits out.nodes i : ℝ)
    let x := ExponentialMomentNodes.momentNodes p eps K (n+2) i
    approx ∈ Set.Icc (1/2 : ℝ) 1 ∧ 0 ≤ x - approx ∧
      x - approx ≤ precision (nodeBits p (n+2)) := by
  have hp : 0 < p := by have := L.room; omega
  obtain ⟨hlo, hhi, hwidth⟩ := keyInterval_spec hp heps hK.1 i
  exact CommonMomentNodeRecord.decodedNode_spec L heps hK
    (fun j => (keyInterval p eps K j).lower) (fun j => (keyInterval p eps K j).upper)
    (fun _ => nodeBits p (n+2) + 4) (precision (nodeBits p (n+2))) i hlo hhi hwidth
    (nodeWorkPrecision (nodeBits p (n+2)))

/-- All six loader evaluation fields follow from the position program and
the existing parameter schedule. -/
theorem generatedEvaluationBounds {p n : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) :
    SourcedReferenceLoader.EvaluationBounds p (records p eps K n)
      (ExponentialMomentNodes.momentNodes p eps K (n+1))
      (ReferenceMomentWeights.momentWeights p eps K (n+1))
      (precision (nodeBits p (n+1))) (precision (weightBits p (n+1))) := by
  have hp : 0 < p := by have := L.room; omega
  cases n with
  | zero =>
      apply GeneratedMomentWeightRecord.evaluationBounds hp heps hK.1
      all_goals intro h; omega
  | succ n =>
      exact CommonMomentNodeRecord.evaluationBounds L heps hK
        (fun i => (keyInterval p eps K i).lower) (fun i => (keyInterval p eps K i).upper)
        (fun _ => nodeBits p (n+2) + 4)
        (fun i => (keyInterval_spec hp heps hK.1 i).1)
        (fun i => (keyInterval_spec hp heps hK.1 i).2.1)
        (fun i => (keyInterval_spec hp heps hK.1 i).2.2)
        (fun _ => nodeWorkPrecision (nodeBits p (n+2)))

/-- Run the existing logical loader with the generated records and the
actual round returns. The return/capture contract is the remaining input. -/
theorem sourcedLoader_spec {p q m n w t : ℕ} (hm : 2 ≤ m) (L : SeedSlots.Layout p)
    (eps K c θ : ℚ) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (seed : Phys p)
    (M : Machine.Program q m) (A : Finset (Fin q)) (q0 : Fin q) (bits : Fin (n+1) → Bool)
    {pass : Fin (n+1) → ℕ} {returned : Fin (n+1) → ℝ}
    (returns : SourcedReferenceLoader.ReturnBounds L eps K c θ heps seed bits pass returned)
    (work : Fin w → ℝ) (heads : Fin t → ℕ) (initFlag : ℝ) :
    let out := ReferenceMomentLoader.referenceLoader p M A q0
      (SourcedReferenceLoader.roundData (records p eps K n) returned) work heads initFlag
    let start : Machine.Config q m :=
      ⟨q0, [], (List.ofFn bits).map (RobustCodeStackDecode.symbol hm)⟩
    let next := Machine.step M start
    out.readBits = (List.ofFn bits).reverse ∧
    out.installed = ⟨Machine.encodeConfig start, .idle, DecodedMachineHandoff.accepted A q0,
      fun _ => 0, fun _ => 0, initFlag, 1⟩ ∧
    out.firstPass = (true, ⟨Machine.encodeConfig next, .idle, DecodedMachineHandoff.accepted A next.state,
      fun _ => 0, fun _ => 0, initFlag, 1⟩) :=
  SourcedReferenceLoader.sourcedLoader_spec hm L eps K c θ heps hK seed M A q0 bits
    (generatedEvaluationBounds (SeedSlots.nl L).base.reader.base heps hK)
    returns work heads initFlag

#guard
  let out := records 4 1 8 0
  out.nodeBits == 0 && out.nodes 0 == 1 && decide
    ((1/4 : ℚ) ≤ MomentSignedRounding.dyadic (out.weightNumerators 0) (out.weightBits 0))

#guard
  let out := records 4 1 8 2
  let first : Fin 3 := 0
  let last := Fin.last 2
  out.nodeBits == nodeBits 4 3 + 12 &&
    decide (out.nodes first < out.nodes last) &&
    decide (out.weightNumerators first < out.weightNumerators last)

end Coconut.GeneratedLoaderMomentRecords
