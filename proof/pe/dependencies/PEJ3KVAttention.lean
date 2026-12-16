import PEJ3KVTwoPass
import PEJ3OutputWeights

/-! Appendix J.3, equations (J.4)–(J.6). The rounded readout uses weights
decoded in source order from the two-pass run's actual output tape. It
pairs these weights with the value words of the original cache. -/

namespace CoconutDecember.PEJ3KVAttention

open I10 J3 PEJ3ScoreInput PEJ3ScoreBitInput
open PEJ3ScoreTape (Cell Cursor encodeRows)

structure Result (d : Nat) where
  bestIndex : Nat
  replay : PEJ3OutputWeights.Result
  readout : Fin d → ℚ

/-- Read the actual shift frames, then reuse their weight list in each
coordinate's exact accumulation and signed downward division. -/
def fromKV {n k d : Nat} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) : Option (Result d) := do
  let (_, passes) ← PEJ3KVTwoPass.fromKV q scale stored birth
  let S := commonGrid birth
  let D := scale.den * (PEJ3QueryGrid.denominator q * 2^S)
  let b := exponentialBits (n+1) τ V
  let replay ← PEJ3OutputWeights.replay b D (6*b+2) passes.second.output
  let outputGrid := List.replicate (J5.vectorBits d τ) ()
  let commonGridShift := List.replicate S ()
  return ⟨passes.first.bestIndex, replay, fun lane =>
    PEJ3BitAccumulation.readRows
      (PEJ3WeightWords.factorRows replay.weights (PEJ3BornWords.valueWord S birth stored lane))
      outputGrid commonGridShift⟩

theorem fromKV_eq_replayStored {n k d : Nat} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) :
    let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
    let grid := scoreGrid q scale stored birth
    let words := (PEJ3ScoreBitMax.fromKV q scale stored birth).shifted
    let cells := encodeRows words
    let b := exponentialBits (n+1) τ V
    let weights := PEJ3WeightWords.weightList b grid.denominator (6*b+2) grid.shifted
    fromKV τ V q scale stored birth =
      some ⟨(PEJ3MaxIndex.bestIndex A).val,
        ⟨weights, ⟨cells.reverse, [Cell.endRows]⟩, cells.length+1, cells.length⟩,
        replayStored τ V q scale stored birth⟩ := by
  let grid := scoreGrid q scale stored birth
  let words := (PEJ3ScoreBitMax.fromKV q scale stored birth).shifted
  let b := exponentialBits (n+1) τ V
  obtain ⟨passes, hpass, hfirst, _, _, _, _, _, htape, _⟩ :=
    PEJ3KVTwoPass.fromKV_spec q scale stored birth
  have hdecode : words.map decodeSigned = List.ofFn grid.shifted :=
    (PEJ3ScoreBitMax.fromKV_values q scale stored birth).2.2
  have hweights :
      words.map (fun w => PEJ3WeightWords.word b (decodeSigned w) grid.denominator (6*b+2)) =
        PEJ3WeightWords.weightList b grid.denominator (6*b+2) grid.shifted := by
    let convert := fun a => PEJ3WeightWords.word b a grid.denominator (6*b+2)
    change words.map (convert ∘ decodeSigned) = _
    rw [← List.map_map, hdecode, List.map_ofFn, PEJ3WeightWords.weightList_eq]
    rfl
  have hD : scale.den * (PEJ3QueryGrid.denominator q * 2^commonGrid birth) =
      grid.denominator := rfl
  dsimp only
  rw [fromKV, hpass]
  simp only [bind, Option.bind_some, htape, hD, PEJ3OutputWeights.replay_framed, hfirst]
  dsimp only [b, words] at hweights
  rw [hweights]
  rfl

/-- Write the current KV record at its prescribed birth precision, then
use the existing certified scale for the augmented cache. -/
def headStep {n k d : Nat} (bits : Nat) (τ V : ℚ) (q : Fin k → ℚ)
    (past : Fin n → KV k d) (fresh : KV k d) (oldBirth : Fin n → Nat) :
    Option ((Fin (n+1) → KV k d) × Result d) :=
  let stored := writeCache bits past fresh
  let scale := headScale k (scoreTolerance τ V) (dotBound q stored)
  (fromKV τ V q scale stored (PEJ3BornWords.writeBirths bits oldBirth)).map
    fun out => (stored, out)

theorem headStep_eq_certifiedHeadStep {n k d : Nat} (bits : Nat) (τ V : ℚ)
    (q : Fin k → ℚ) (past : Fin n → KV k d) (fresh : KV k d) (oldBirth : Fin n → Nat)
    (hold : ∀ j, PEJ3ScoreBits.OnKVGrid (oldBirth j) (past j)) :
    (headStep bits τ V q past fresh oldBirth).map (fun (stored, out) => (stored, out.readout)) =
      some (certifiedHeadStep bits τ V q past fresh) := by
  simp only [headStep, fromKV_eq_replayStored, Option.map_some]
  exact congrArg some (replayHeadStep_eq bits τ V q past fresh oldBirth hold)

/-- Transfer the existing single-head score, weight and rounding budget
and its current-row KV write error to the actual tape run. -/
theorem headStep_error {n k d : Nat} (bits : Nat) (τ V : ℚ) (Q : ℝ)
    (q : Fin k → ℚ) (past : Fin n → KV k d) (fresh : KV k d) (oldBirth : Fin n → Nat)
    (hold : ∀ j, PEJ3ScoreBits.OnKVGrid (oldBirth j) (past j))
    (hk : 0 < k) (hτ : 0 < τ) (hQ : ‖realVector q‖ ≤ Q)
    (hVwrite : ∀ j, ‖realVector (writeCache bits past fresh j).value‖ ≤ (V : ℝ))
    (hVexact : ∀ j, ‖realVector (idealCache past fresh j).value‖ ≤ (V : ℝ))
    (hkWrite : dist (realVector (roundKV bits fresh).key) (realVector fresh.key) ≤ (τ : ℝ))
    (hvWrite : dist (realVector (roundKV bits fresh).value) (realVector fresh.value) ≤ (τ : ℝ))
    {stored : Fin (n+1) → KV k d} {out : Result d}
    (hrun : headStep bits τ V q past fresh oldBirth = some (stored, out)) :
    let σ := 1 / Real.sqrt (k : ℝ)
    dist (realVector out.readout) (readHead σ (realVector q) (idealCache past fresh)) ≤
      ((1 + 2 * (V : ℝ) * σ * Q) + 1) * (τ : ℝ) := by
  have h := headStep_eq_certifiedHeadStep bits τ V q past fresh oldBirth hold
  rw [hrun, Option.map_some] at h
  have hread := congrArg Prod.snd (Option.some.inj h)
  change out.readout = (certifiedHeadStep bits τ V q past fresh).2 at hread
  dsimp only
  rw [hread]
  exact certifiedHeadStep_error bits τ V Q q past fresh hk hτ hQ hVwrite hVexact hkWrite hvWrite

section Checks

private def tiedPast : Fin 2 → KV 1 1 :=
  let first := writeCache 0 (Fin.elim0 : Fin 0 → KV 1 1) ⟨![1], ![-1]⟩
  writeCache 1 first ⟨![1], ![0]⟩

private def tied := headStep 2 (1/4) 1 ![1] tiedPast ⟨![1], ![0]⟩ ![0,1]

-- All three exact unit weights contribute. The negative mean -1/3
-- rounds downward on the 1/8 grid to -3/8.
#guard tied.map (fun (_, out) => (out.bestIndex, out.replay.weights.length, out.readout 0)) =
  some (2, 3, -3/8)
#guard tied.map (fun (stored, out) => (List.ofFn (fun j => (stored j).value 0), out.replay.cursor.right)) =
  some ([-1, 0, 0], [Cell.endRows])

-- The inclusive scan with no history has exactly the current record.
#guard (headStep 1 (1/4) 1 ![1] (Fin.elim0 : Fin 0 → KV 1 1)
    ⟨![0], ![-1/2]⟩ Fin.elim0).map (fun (_, out) =>
      (out.bestIndex, out.replay.weights.length, out.readout 0)) = some (0, 1, -1/2)

end Checks

#print axioms fromKV_eq_replayStored
#print axioms headStep_eq_certifiedHeadStep
#print axioms headStep_error

end CoconutDecember.PEJ3KVAttention
