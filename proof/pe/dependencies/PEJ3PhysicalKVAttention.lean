import PEJ3PhysicalTwoPass
import PEJ3PhysicalWeightStream

/-! A single J.3 head using the physical score passes and weight stream.
All lanes consume one shared list read back from the emitted weight tape. -/
namespace CoconutDecember.PEJ3PhysicalKVAttention

open I10 J3 PEJ3ScoreInput
open PEJ3ScoreTape (Cell Cursor encodeRows)
open PEJ3ScoreBitInput (SignedWord decodeSigned)
open PEJ3SourceLayoutCost (Initialization rewindToFront)
open PEJ3PhysicalWeightStream (frameWeights framedResult)
open PEJ3ScoreTapeReplay (startRows)

structure WeightRead where
  emitted : PEJ3PhysicalWeightStream.Result
  words : List (List Bool)
  cursor : Cursor
  rewindMoves : Nat
  readMoves : Nat
  deriving DecidableEq, Repr

/-- Evaluate the physical difference frames, then recover the weights
from the tape that this evaluation wrote. -/
def readWeights (b D M : Nat) (differences : Cursor) : Option WeightRead := do
  let emitted ← PEJ3PhysicalWeightStream.replay b D M differences
  let (front, back) := rewindToFront emitted.stream.output
  let (words, cursor, moves) ← PEJ3OutputWeights.readRows Prod.snd front
  return ⟨emitted, words, cursor, back, moves⟩

theorem readWeights_framed (b D M : Nat) (shifts : List SignedWord)
    (hneg : ∀ w ∈ shifts, decodeSigned w ≤ 0) :
    let emitted := framedResult b D M shifts
    let words := emitted.stream.weights
    let cells := frameWeights words
    readWeights b D M ⟨(encodeRows shifts ++ [Cell.endRows]).reverse, []⟩ =
      some ⟨emitted, words, ⟨cells.reverse, [Cell.endRows]⟩, cells.length+1, cells.length⟩ := by
  rw [readWeights, PEJ3PhysicalWeightStream.replay_framed b D M shifts hneg]
  simp only [bind, Option.bind]
  let emitted := framedResult b D M shifts
  let rows := emitted.stream.weights.map fun bits => (false, bits)
  have output : emitted.stream.output = ⟨(encodeRows rows ++ [Cell.endRows]).reverse, []⟩ := rfl
  change (do
    let (front, back) := rewindToFront emitted.stream.output
    let (values, cursor, moves) ← PEJ3OutputWeights.readRows Prod.snd front
    return WeightRead.mk emitted values cursor back moves) = _
  simp only [output, PEJ3OutputWeights.rewindOutput_spec, PEJ3OutputWeights.readRows_framed,
    bind, Option.bind, List.append_nil, List.length_append, List.length_singleton]
  simp [rows, emitted, frameWeights, List.map_map, Function.comp_def]

structure Result (d : Nat) where
  loaded : Nat × Initialization
  passes : PEJ3PhysicalTwoPass.Result
  weights : WeightRead
  readout : Fin d → ℚ

/-- Run the physical score evaluator once. Reuse the weights read from its
output for each coordinate, whose values use their own birth precision. -/
def fromKV {n k d : Nat} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) : Option (Result d) := do
  let (loaded, passes) ← PEJ3PhysicalTwoPass.fromKV q scale stored birth
  let sharedGrid := commonGrid birth
  let D := scale.den * (PEJ3QueryGrid.denominator q * 2^sharedGrid)
  let b := exponentialBits (n+1) τ V
  let weights ← readWeights b D (6*b+2) passes.difference.output
  let outputZeros := List.replicate (J5.vectorBits d τ) ()
  let birthZeros := List.replicate sharedGrid ()
  return ⟨loaded, passes, weights, fun lane =>
    PEJ3BitAccumulation.readRows
      (PEJ3WeightWords.factorRows weights.words (PEJ3BornWords.valueWord sharedGrid birth stored lane))
      outputZeros birthZeros⟩

private theorem shifted_nonpos {n : Nat} (A : Fin (n+1) → SignedWord) :
    ∀ w ∈ PEJ3PhysicalDiff.shiftedWords (List.ofFn A) (PEJ3ScoreBitMax.first A).best,
      decodeSigned w ≤ 0 := by
  intro w hw
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hw
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
  obtain ⟨hbest, hmax, _⟩ := PEJ3MaxIndex.bestIndex_spec A
  rw [PEJ3PhysicalDiff.rowWord_decodes, hbest]
  exact sub_nonpos.mpr (hmax i)

/-- The physical head recovers the reference weight words exactly, in
row order. The same recovered words feed each lane's existing accumulator
and signed downward division on the requested output grid. -/
theorem fromKV_eq_replayStored {n k d : Nat} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) :
    let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
    let grid := scoreGrid q scale stored birth
    let b := exponentialBits (n+1) τ V
    let words := PEJ3WeightWords.weightList b grid.denominator (6*b+2) grid.shifted
    let frames := PEJ3PhysicalDiff.shiftedWords (List.ofFn A) (PEJ3ScoreBitMax.first A).best
    ∃ result, fromKV τ V q scale stored birth = some result ∧
      result.passes.selection.bestIndex = (PEJ3MaxIndex.bestIndex A).val ∧
      result.weights.emitted = framedResult b grid.denominator (6*b+2) frames ∧
      result.weights.words = words ∧
      result.weights.cursor = ⟨(frameWeights words).reverse, [Cell.endRows]⟩ ∧
      result.weights.rewindMoves = (frameWeights words).length+1 ∧
      result.weights.readMoves = (frameWeights words).length ∧
      result.readout = replayStored τ V q scale stored birth := by
  let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
  let grid := scoreGrid q scale stored birth
  let b := exponentialBits (n+1) τ V
  let frames := PEJ3PhysicalDiff.shiftedWords (List.ofFn A) (PEJ3ScoreBitMax.first A).best
  let emitted := framedResult b grid.denominator (6*b+2) frames
  let words := PEJ3WeightWords.weightList b grid.denominator (6*b+2) grid.shifted
  obtain ⟨passes, hpass, hsource⟩ := PEJ3PhysicalTwoPass.fromKV_uses_source q scale stored birth
  obtain ⟨_, _, _, hframed⟩ := PEJ3PhysicalTwoPass.run_framed A
  rw [hframed] at hsource
  have index : passes.selection.bestIndex = (PEJ3MaxIndex.bestIndex A).val :=
    congrArg (fun out : PEJ3PhysicalTwoPass.Result => out.selection.bestIndex)
      (Option.some.inj hsource).symm
  have output : passes.difference.output = ⟨(encodeRows frames ++ [Cell.endRows]).reverse, []⟩ :=
    congrArg (fun out : PEJ3PhysicalTwoPass.Result => out.difference.output)
      (Option.some.inj hsource).symm
  have hwords : emitted.stream.weights = words := by
    change frames.map (fun w => PEJ3WeightWords.word b (decodeSigned w) grid.denominator (6*b+2)) =
      PEJ3WeightWords.weightList b grid.denominator (6*b+2) grid.shifted
    rw [PEJ3PhysicalWeightStream.referenceWeights_ofFn, PEJ3WeightWords.weightList_eq]
    have hbest := (PEJ3ScoreBitMax.fromKV_values q scale stored birth).2.1
    change decodeSigned (PEJ3ScoreBitMax.first A).best = PEJ3IntegerShift.maxScore grid.raw at hbest
    apply congrArg List.ofFn
    funext j
    rw [hbest, PEJ3EncodedRawScores.fromKVRawWord_value q scale stored birth j]
    rfl
  have reader :
      readWeights b grid.denominator (6*b+2) passes.difference.output =
        some ⟨emitted, words, ⟨(frameWeights words).reverse, [Cell.endRows]⟩,
          (frameWeights words).length+1, (frameWeights words).length⟩ := by
    rw [output]
    have h := readWeights_framed b grid.denominator (6*b+2) frames (shifted_nonpos A)
    change _ = some (WeightRead.mk emitted emitted.stream.weights
      ⟨(frameWeights emitted.stream.weights).reverse, [Cell.endRows]⟩
      ((frameWeights emitted.stream.weights).length+1) (frameWeights emitted.stream.weights).length) at h
    simpa only [hwords] using h
  have denominator : scale.den * (PEJ3QueryGrid.denominator q * 2^commonGrid birth) =
      grid.denominator := rfl
  refine ⟨⟨PEJ3KVInputTape.fromKV q scale stored birth, passes,
    ⟨emitted, words, ⟨(frameWeights words).reverse, [Cell.endRows]⟩,
      (frameWeights words).length+1, (frameWeights words).length⟩,
    replayStored τ V q scale stored birth⟩, ?_, index, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [b] at reader
  simp only [fromKV, hpass, bind, Option.bind, denominator, reader]
  rfl

/-- Write the fresh entry and use the existing certified rational scale
for this augmented cache. The given-scale evaluator then consumes it once. -/
def headStep {n k d : Nat} (bits : Nat) (τ V : ℚ) (q : Fin k → ℚ)
    (past : Fin n → KV k d) (fresh : KV k d) (oldBirth : Fin n → Nat) :
    Option ((Fin (n+1) → KV k d) × Result d) :=
  let stored := writeCache bits past fresh
  let scale := headScale k (scoreTolerance τ V) (dotBound q stored)
  (fromKV τ V q scale stored (PEJ3BornWords.writeBirths bits oldBirth)).map
    fun result => (stored, result)

theorem headStep_eq_certifiedHeadStep {n k d : Nat} (bits : Nat) (τ V : ℚ)
    (q : Fin k → ℚ) (past : Fin n → KV k d) (fresh : KV k d) (oldBirth : Fin n → Nat)
    (hold : ∀ j, PEJ3ScoreBits.OnKVGrid (oldBirth j) (past j)) :
    (headStep bits τ V q past fresh oldBirth).map (fun (stored, out) => (stored, out.readout)) =
      some (certifiedHeadStep bits τ V q past fresh) := by
  let stored := writeCache bits past fresh
  let scale := headScale k (scoreTolerance τ V) (dotBound q stored)
  obtain ⟨out, hrun, _, _, _, _, _, _, hout⟩ :=
    fromKV_eq_replayStored τ V q scale stored (PEJ3BornWords.writeBirths bits oldBirth)
  have hhead : replayHeadStep bits τ V q past fresh oldBirth =
      certifiedHeadStep bits τ V q past fresh :=
    replayHeadStep_eq bits τ V q past fresh oldBirth hold
  change ((fromKV τ V q scale stored (PEJ3BornWords.writeBirths bits oldBirth)).map
    (fun result => (stored, result))).map _ = _
  rw [hrun, Option.map_some, Option.map_some]
  change some (stored, out.readout) = _
  rw [hout]
  exact congrArg some hhead

/-- Expose the actual weight evaluator's scan and Horner meters. The
canonical table uses exactly the required order, so there are no skips. -/
theorem fromKV_weight_stream_cost {n k d : Nat} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) (out : Result d)
    (h : fromKV τ V q scale stored birth = some out) :
    let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
    let b := exponentialBits (n+1) τ V
    let D := (scoreGrid q scale stored birth).denominator
    let frames := PEJ3PhysicalDiff.shiftedWords (List.ofFn A) (PEJ3ScoreBitMax.first A).best
    let used := PEJ3PhysicalWeightStream.taylorRows b D frames
    let emitted := out.weights.emitted
    let counts := emitted.stream.counts
    emitted.rewindMoves = (encodeRows frames).length+1 ∧
      counts.readMoves = (encodeRows frames).length ∧
      counts.writeMoves = (frameWeights emitted.stream.weights).length+1 ∧
      counts.rows = n+1 ∧ counts.skips = 0 ∧ counts.steps = used*(6*b+2) ∧
      counts.seedReads = used := by
  obtain ⟨actual, hr, _, he, _, _, _, _, _⟩ := fromKV_eq_replayStored τ V q scale stored birth
  have same := Option.some.inj (h.symm.trans hr)
  subst out
  let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
  let b := exponentialBits (n+1) τ V
  let D := (scoreGrid q scale stored birth).denominator
  let frames := PEJ3PhysicalDiff.shiftedWords (List.ofFn A) (PEJ3ScoreBitMax.first A).best
  have nonpos := shifted_nonpos A
  have replay := PEJ3PhysicalWeightStream.replay_framed b D (6*b+2) frames nonpos
  have counts := PEJ3PhysicalWeightStream.replay_cost b D (6*b+2) frames nonpos (Nat.le_refl _) replay
  rw [he]
  simpa only [frames, PEJ3PhysicalDiff.shiftedWords, List.length_map,
    List.length_ofFn, Nat.sub_self, Nat.mul_zero] using counts

-- The difference reader treats a padded negative zero exactly like an
-- empty positive zero. Both written and recovered weights are units.
#guard (readWeights 1 1 8
    ⟨(encodeRows [(true, [false, false]), (false, [])] ++ [Cell.endRows]).reverse, []⟩).map
      (fun out => out.words.map PEJ3BitSubtract.value) =
  some [PEJ3TaylorBits.commonDen 1 8, PEJ3TaylorBits.commonDen 1 8]

private def tiedPast : Fin 2 → KV 1 1 :=
  let first := writeCache 0 (Fin.elim0 : Fin 0 → KV 1 1) ⟨![1], ![-1]⟩
  writeCache 1 first ⟨![1], ![0]⟩

private def tied := headStep 2 (1/4) 1 ![1] tiedPast ⟨![1], ![0]⟩ ![0,1]

-- All three weights are one; the zero-valued current row still contributes.
-- Rounding the negative mean -1/3 down on the 1/8 grid gives -3/8.
#guard tied.map (fun (_, out) => (out.passes.selection.bestIndex, out.weights.words.length,
    out.readout 0)) = some (2, 3, -3/8)
#guard tied.map (fun (stored, out) => (List.ofFn (fun j => (stored j).value 0),
    out.weights.cursor.right, out.weights.emitted.stream.counts.steps)) =
  some ([-1, 0, 0], [Cell.endRows], 0)
#guard (headStep 1 (1/4) 1 ![1] (Fin.elim0 : Fin 0 → KV 1 1)
    ⟨![0], ![-1/2]⟩ Fin.elim0).map (fun (_, out) =>
      (out.passes.selection.bestIndex, out.weights.words.length, out.readout 0)) =
  some (0, 1, -1/2)

private def variedPast : Fin 1 → KV 1 2 :=
  writeCache 1 (Fin.elim0 : Fin 0 → KV 1 2) ⟨![-1], ![-1/2, 1/2]⟩

private def variedFresh : KV 1 2 := ⟨![1], ![-1/4, 3/4]⟩

-- Unequal scores use a Taylor row and two coordinates with shared weights.
#guard (headStep 2 (1/4) 2 ![1] variedPast variedFresh ![1]).map
    (fun (_, out) => (List.ofFn out.readout, decide (out.weights.emitted.stream.counts.steps > 0))) =
  some (List.ofFn (certifiedHeadStep 2 (1/4) 2 ![1] variedPast variedFresh).2, true)

#print axioms fromKV
#print axioms readWeights_framed
#print axioms fromKV_eq_replayStored
#print axioms headStep_eq_certifiedHeadStep
#print axioms fromKV_weight_stream_cost

end CoconutDecember.PEJ3PhysicalKVAttention
