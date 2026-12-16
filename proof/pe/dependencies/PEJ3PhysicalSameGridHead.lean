import PEJ3PhysicalCutoffBuild
import PEJ3PhysicalKVAttention
import PEJ3BirthValueTape

/-! Execute one rounded attention head on a shared score grid. Its raw
coordinates initialize the two-pass source. Its denominator supplies the
cutoff and shared coefficient words. All value lanes consume one read
of the weights emitted by this head. The default value provider reads
the stored cache representation. The physical lane theorem accepts
separately supplied birth/value frames tied to that cache. The cost
statements count tape moves and Boolean scans after logical inputs have
been supplied. Host score arithmetic, word preparation outside the given
kernels, counters and arithmetic workspace motion have separate costs. -/
namespace CoconutDecember.PEJ3PhysicalSameGridHead

open I10 J3 PEJ3ScoreInput
open PEJ3ScoreTape (Cell Cursor encodeRows)
open PEJ3ScoreBitInput (SignedWord decodeSigned encodeSigned)
open PEJ3SourceLayoutCost (Initialization initializeSource)
open PEJ3WeightEncode (encode encode_value)
open PEJ3BitSubtract (value)

/-- Initialize the source from the grid's raw vector. The first output
sums the carry visits of the same row emissions. -/
def loadGrid {n : Nat} (grid : ScoreGrid n) : Nat × Initialization :=
  let rows := (List.ofFn fun j => PEJ3RawPayload.run (grid.raw j)).unzip
  (rows.2.sum, initializeSource rows.1)

theorem loadGrid_scoreGrid {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) :
    loadGrid (scoreGrid q scale stored birth) = PEJ3KVInputTape.fromKV q scale stored birth :=
  rfl

def runGrid {n : Nat} (grid : ScoreGrid n) :
    Option ((Nat × Initialization) × PEJ3PhysicalTwoPass.Result) := do
  let loaded := loadGrid grid
  let passes ← PEJ3PhysicalTwoPass.run n loaded.2.cursor
  return (loaded, passes)

theorem runGrid_scoreGrid {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) :
    runGrid (scoreGrid q scale stored birth) = PEJ3PhysicalTwoPass.fromKV q scale stored birth :=
  rfl

open PEJ3SourceLayoutCost (rewindToFront)
open PEJ3PhysicalTableBuild (build)
open PEJ3PhysicalCutoffBuild (cutoffBits cutoffBits_value)
open PEJ3PhysicalWeightStream (frameWeights)
open PEJ3PhysicalWeightReplay (framedReplay RowLog)

structure WeightRead where
  cutoff : SignedWord
  table : PEJ3PhysicalCoeffSeek.Initialization
  emitted : PEJ3PhysicalWeightReplay.Result
  words : List (List Bool)
  cursor : Cursor
  rewindMoves : Nat
  readMoves : Nat
  deriving DecidableEq, Repr

/-- Initialize one coefficient tape from the encoded denominator, then
read the actual emitted weight frames after rewinding the output head. -/
def readWeights (b D : Nat) (differences : Cursor) : Option WeightRead := do
  let d := encode D
  let M := 6*b+2
  let table := build d M
  let cutoff := cutoffBits d (encode b)
  let emitted ← PEJ3PhysicalWeightReplay.replay b M cutoff table.tape differences
  let (front, back) := rewindToFront emitted.stream.output
  let (words, cursor, moves) ← PEJ3OutputWeights.readRows Prod.snd front
  return ⟨cutoff, table, emitted, words, cursor, back, moves⟩

theorem readWeights_framed (b D : Nat) (shifts : List SignedWord)
    (hneg : ∀ w ∈ shifts, decodeSigned w ≤ 0) :
    let d := encode D
    let M := 6*b+2
    let cut := cutoffBits d (encode b)
    let table := build d M
    let emitted := framedReplay b M cut d shifts
    let words := shifts.map (fun w => PEJ3WeightWords.word b (decodeSigned w) D M)
    let cells := frameWeights words
    readWeights b D ⟨(encodeRows shifts ++ [Cell.endRows]).reverse, []⟩ =
      some ⟨cut, table, emitted, words, ⟨cells.reverse, [Cell.endRows]⟩,
        cells.length+1, cells.length⟩ := by
  let d := encode D
  let M := 6*b+2
  let cut := cutoffBits d (encode b)
  let table := build d M
  let emitted := framedReplay b M cut d shifts
  let words := shifts.map (fun w => PEJ3WeightWords.word b (decodeSigned w) D M)
  let rows : List SignedWord := words.map (fun bits => (false, bits))
  have hEmit := PEJ3PhysicalWeightReplay.replay_framed b M cut d shifts le_rfl hneg
  have hCut : decodeSigned cut = -(b : Int)*(value d : Int) := by
    rw [show cut = cutoffBits d (encode b) from rfl, cutoffBits_value, encode_value]
  have hWords : emitted.stream.weights = words := by
    have hd : value d = D := encode_value D
    simpa only [hd] using PEJ3PhysicalWeightReplay.replay_weights b M cut d shifts
      le_rfl hneg hCut hEmit
  have hOutput : emitted.stream.output = ⟨(encodeRows rows ++ [Cell.endRows]).reverse, []⟩ := by
    have h : emitted.stream.output =
        ⟨(frameWeights emitted.stream.weights ++ [Cell.endRows]).reverse, []⟩ := rfl
    rw [h, hWords]
    rfl
  have hRows : rows.map Prod.snd = words := by
    simp [rows, List.map_map, Function.comp_def]
  change PEJ3PhysicalWeightReplay.replay b M cut table.tape
    ⟨(encodeRows shifts ++ [Cell.endRows]).reverse, []⟩ = some emitted at hEmit
  change (do
    let result ← PEJ3PhysicalWeightReplay.replay b M cut table.tape
      ⟨(encodeRows shifts ++ [Cell.endRows]).reverse, []⟩
    let (front, back) := rewindToFront result.stream.output
    let (read, cursor, moves) ← PEJ3OutputWeights.readRows Prod.snd front
    return WeightRead.mk cut table result read cursor back moves) =
      some ⟨cut, table, emitted, words, ⟨(encodeRows rows).reverse, [Cell.endRows]⟩,
        (encodeRows rows).length+1, (encodeRows rows).length⟩
  simp only [hEmit, bind, Option.bind, hOutput, PEJ3OutputWeights.rewindOutput_spec,
    PEJ3OutputWeights.readRows_framed, hRows, List.append_nil, List.length_append,
    List.length_singleton, pure]

/-- Count the two actual output-tape passes and expose the existing exact
costs of the shared coefficient lookups and replay. -/
theorem readWeights_cost (b D : Nat) (shifts : List SignedWord)
    (hneg : ∀ w ∈ shifts, decodeSigned w ≤ 0) {result : WeightRead}
    (h : readWeights b D ⟨(encodeRows shifts ++ [Cell.endRows]).reverse, []⟩ = some result) :
    let M := 6*b+2
    let tally := (shifts.filter fun w => PEJ3WeightBitCost.weightBranchBits w result.cutoff == .taylor).length
    let cells := (encodeRows (PEJ3PhysicalCoeffSeek.coefficientWords D M)).length+1
    let logs := result.emitted.stream.logs
    result.rewindMoves = (frameWeights result.words).length+1 ∧
      result.readMoves = (frameWeights result.words).length ∧
      result.emitted.rewindMoves = (encodeRows shifts).length+1 ∧
      (logs.map RowLog.sourceMoves).sum = (encodeRows shifts).length ∧
      (logs.map RowLog.outputMoves).sum+1 = (frameWeights result.words).length+1 ∧
      result.emitted.capMoves.forward + (logs.map fun l => l.coeffMoves.forward).sum = (tally+1)*cells ∧
      result.emitted.capMoves.rewind + (logs.map fun l => l.coeffMoves.rewind).sum = (tally+1)*cells := by
  let d := encode D
  let M := 6*b+2
  let cut := cutoffBits d (encode b)
  let emitted := framedReplay b M cut d shifts
  let words := shifts.map (fun w => PEJ3WeightWords.word b (decodeSigned w) D M)
  have hEmit := PEJ3PhysicalWeightReplay.replay_framed b M cut d shifts le_rfl hneg
  have hCut : decodeSigned cut = -(b : Int)*(value d : Int) := by
    rw [show cut = cutoffBits d (encode b) from rfl, cutoffBits_value, encode_value]
  have hWords : emitted.stream.weights = words := by
    have hd : value d = D := encode_value D
    simpa only [hd] using PEJ3PhysicalWeightReplay.replay_weights b M cut d shifts
      le_rfl hneg hCut hEmit
  rw [readWeights_framed b D shifts hneg] at h
  cases h
  refine ⟨rfl, rfl, ?_⟩
  have hCost := PEJ3PhysicalWeightReplay.replay_cost b M cut d shifts le_rfl hneg hEmit
  change let tally := (shifts.filter fun w => PEJ3WeightBitCost.weightBranchBits w cut == .taylor).length
    let cells := (encodeRows (PEJ3PhysicalCoeffSeek.coefficientWords D M)).length+1
    let logs := emitted.stream.logs
    emitted.rewindMoves = (encodeRows shifts).length+1 ∧
      (logs.map RowLog.sourceMoves).sum = (encodeRows shifts).length ∧
      (logs.map RowLog.outputMoves).sum+1 = (frameWeights words).length+1 ∧
      emitted.capMoves.forward + (logs.map fun l => l.coeffMoves.forward).sum = (tally+1)*cells ∧
      emitted.capMoves.rewind + (logs.map fun l => l.coeffMoves.rewind).sum = (tally+1)*cells
  have hd : value d = D := encode_value D
  rw [show framedReplay b M cut d shifts = emitted from rfl, hWords, hd] at hCost
  exact hCost



structure Result (d : Nat) where
  denominator : Nat
  loaded : Nat × Initialization
  passes : PEJ3PhysicalTwoPass.Result
  weights : WeightRead
  readout : Fin d → ℚ

/-- Run the score passes and weight replay once. Each lane obtains its
values from the cache's own birth grids. -/
def fromKV {n k d : Nat} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) : Option (Result d) := do
  let grid := scoreGrid q scale stored birth
  let (loaded, passes) ← runGrid grid
  let b := exponentialBits (n+1) τ V
  let weights ← readWeights b grid.denominator passes.difference.output
  let gridZeros := List.replicate (J5.vectorBits d τ) ()
  let valueZeros := List.replicate grid.commonBirth ()
  return ⟨grid.denominator, loaded, passes, weights, fun lane =>
    PEJ3BitAccumulation.readRows
      (PEJ3WeightWords.factorRows weights.words
        (PEJ3BornWords.valueWord grid.commonBirth birth stored lane))
      gridZeros valueZeros⟩

private theorem shiftedWeights_eq {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) (b : Nat) :
    let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
    let grid := scoreGrid q scale stored birth
    let frames := PEJ3PhysicalDiff.shiftedWords (List.ofFn A) (PEJ3ScoreBitMax.first A).best
    frames.map (fun w => PEJ3WeightWords.word b (decodeSigned w) grid.denominator (6*b+2)) =
      PEJ3WeightWords.weightList b grid.denominator (6*b+2) grid.shifted := by
  let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
  let grid := scoreGrid q scale stored birth
  change (PEJ3PhysicalDiff.shiftedWords (List.ofFn A) (PEJ3ScoreBitMax.first A).best).map _ = _
  rw [PEJ3PhysicalWeightStream.referenceWeights_ofFn, PEJ3WeightWords.weightList_eq]
  have hbest := (PEJ3ScoreBitMax.fromKV_values q scale stored birth).2.1
  change decodeSigned (PEJ3ScoreBitMax.first A).best = PEJ3IntegerShift.maxScore grid.raw at hbest
  apply congrArg List.ofFn
  funext j
  rw [hbest, PEJ3EncodedRawScores.fromKVRawWord_value q scale stored birth j]
  rfl

/-- The physical readback from this execution supplies the reference
weight list exactly. The resulting coordinates use the same stored-cache
values and downward grid rounding as the established head. -/
theorem fromKV_eq_replayStored {n k d : Nat} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) :
    let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
    let grid := scoreGrid q scale stored birth
    let b := exponentialBits (n+1) τ V
    let D := grid.denominator
    let M := 6*b+2
    let words := PEJ3WeightWords.weightList b D M grid.shifted
    let frames := PEJ3PhysicalDiff.shiftedWords (List.ofFn A) (PEJ3ScoreBitMax.first A).best
    let cut := PEJ3PhysicalCutoffBuild.cutoffBits (encode D) (encode b)
    let cells := PEJ3PhysicalWeightStream.frameWeights words
    ∃ result, fromKV τ V q scale stored birth = some result ∧
      PEJ3PhysicalTwoPass.fromKV q scale stored birth = some (result.loaded, result.passes) ∧
      result.passes.selection.bestIndex = (PEJ3MaxIndex.bestIndex A).val ∧
      result.denominator = D ∧
      result.weights.cutoff = cut ∧
      result.weights.table = PEJ3PhysicalTableBuild.build (encode D) M ∧
      result.weights.emitted = PEJ3PhysicalWeightReplay.framedReplay b M cut (encode D) frames ∧
      result.weights.words = words ∧
      result.weights.cursor = ⟨cells.reverse, [Cell.endRows]⟩ ∧
      result.weights.rewindMoves = cells.length+1 ∧ result.weights.readMoves = cells.length ∧
      result.readout = replayStored τ V q scale stored birth := by
  let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
  let grid := scoreGrid q scale stored birth
  let b := exponentialBits (n+1) τ V
  let D := grid.denominator
  let M := 6*b+2
  let cut := PEJ3PhysicalCutoffBuild.cutoffBits (encode D) (encode b)
  let table := PEJ3PhysicalTableBuild.build (encode D) M
  let frames := PEJ3PhysicalDiff.shiftedWords (List.ofFn A) (PEJ3ScoreBitMax.first A).best
  let words := PEJ3WeightWords.weightList b D M grid.shifted
  let cells := PEJ3PhysicalWeightStream.frameWeights words
  let emitted := PEJ3PhysicalWeightReplay.framedReplay b M cut (encode D) frames
  let packed : WeightRead := ⟨cut, table, emitted, words, ⟨cells.reverse, [Cell.endRows]⟩,
    cells.length+1, cells.length⟩
  obtain ⟨passes, hpass, hsource⟩ := PEJ3PhysicalTwoPass.fromKV_uses_source q scale stored birth
  have ⟨houtput, hneg⟩ := PEJ3PhysicalWeightReplay.twoPass_output_framed q scale stored birth hpass
  have hIndex : passes.selection.bestIndex = (PEJ3MaxIndex.bestIndex A).val := by
    obtain ⟨_, _, _, hframed⟩ := PEJ3PhysicalTwoPass.run_framed A
    rw [hframed] at hsource
    exact congrArg (fun out : PEJ3PhysicalTwoPass.Result => out.selection.bestIndex)
      (Option.some.inj hsource).symm
  have hReader : readWeights b D passes.difference.output = some packed := by
    rw [houtput]
    have h := readWeights_framed b D frames hneg
    have hw : frames.map (fun w => PEJ3WeightWords.word b (decodeSigned w) D M) = words :=
      shiftedWeights_eq q scale stored birth b
    dsimp only at h
    rw [hw] at h
    exact h
  refine ⟨⟨D, PEJ3KVInputTape.fromKV q scale stored birth, passes, packed,
    replayStored τ V q scale stored birth⟩, ?_, hpass, hIndex,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hGrid : runGrid grid = some (PEJ3KVInputTape.fromKV q scale stored birth, passes) :=
    (runGrid_scoreGrid q scale stored birth).trans hpass
  unfold fromKV
  dsimp only
  rw [hGrid]
  simp only [bind, Option.bind]
  rw [hReader]
  rfl

theorem fromKV_eq_physicalKVAttention {n k d : Nat} (τ V : ℚ)
    (q : Fin k → ℚ) (scale : ℚ) (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) :
    (fromKV τ V q scale stored birth).map Result.readout =
      (PEJ3PhysicalKVAttention.fromKV τ V q scale stored birth).map
        PEJ3PhysicalKVAttention.Result.readout := by
  obtain ⟨out, hOut, _, _, _, _, _, _, _, _, _, _, hout⟩ :=
    fromKV_eq_replayStored τ V q scale stored birth
  obtain ⟨reference, hRef, _, _, _, _, _, _, href⟩ :=
    PEJ3PhysicalKVAttention.fromKV_eq_replayStored τ V q scale stored birth
  rw [hOut, hRef, Option.map_some, Option.map_some, hout, href]

/-- Write and round the current KV row under the certified rule, then run
attention on the inclusive cache. -/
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
  obtain ⟨out, hrun, _, _, _, _, _, _, _, _, _, _, hout⟩ :=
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
/-- One strictly positive shared weight gives positive total mass. -/
theorem sharedMass_pos {n : Nat} (weights : Fin n → List Bool)
    (h : ∃ j, 0 < PEJ3BitSubtract.value (weights j)) :
    0 < ((List.ofFn weights).map PEJ3BitSubtract.value).sum := by
  obtain ⟨j, hj⟩ := h
  exact List.sum_pos_iff_exists_pos_nat.mpr
    ⟨_, List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩, hj⟩

/-- Equal ordered weights and represented values give the same rounded
read. Different padding and different signs on zero are allowed. -/
theorem readRows_congr_valueAt (rows reference : List PEJ3BitLift.FactorRow)
    (g S : List Unit)
    (hSame : rows.map (fun row => (row.weight, row.valueAt S.length)) =
      reference.map (fun row => (row.weight, row.valueAt S.length)))
    (hMass : 0 < PEJ3BitAccumulation.massOf reference) :
    PEJ3BitAccumulation.readRows rows g S = PEJ3BitAccumulation.readRows reference g S := by
  have hm := congrArg
    (fun rs : List (List Bool × ℚ) => (rs.map fun row => PEJ3BitSubtract.value row.1).sum) hSame
  have hMassEq : PEJ3BitAccumulation.massOf rows = PEJ3BitAccumulation.massOf reference := by
    change (rows.map fun row => PEJ3BitSubtract.value row.weight).sum =
      (reference.map fun row => PEJ3BitSubtract.value row.weight).sum
    simpa only [List.map_map, Function.comp_def] using hm
  have hfloor (row : PEJ3BitLift.FactorRow) :
      ⌊row.valueAt S.length * (2 : ℚ)^S.length⌋ = row.valueCode := by
    rw [PEJ3BitLift.FactorRow.valueAt, div_mul_cancel₀ _ (by positivity), Int.floor_intCast]
  have hn := congrArg (fun rs : List (List Bool × ℚ) =>
    (rs.map fun row => (PEJ3BitSubtract.value row.1 : Int) * ⌊row.2 * (2 : ℚ)^S.length⌋).sum) hSame
  have hNumEq : PEJ3BitAccumulation.numeratorOf rows = PEJ3BitAccumulation.numeratorOf reference := by
    simpa only [List.map_map, Function.comp_def, PEJ3BitAccumulation.numeratorOf,
      PEJ3BitLift.FactorRow.weightValue, hfloor] using hn
  have hRowMass : 0 < PEJ3BitAccumulation.massOf rows := hMassEq.symm ▸ hMass
  rw [PEJ3BitAccumulation.readRows_spec rows g S hRowMass,
    PEJ3BitAccumulation.readRows_spec reference g S hMass, hMassEq, hNumEq]

/-- The physically normalized lane agrees with the original birth-grid
factors for the same shared weight words and frozen cache values. -/
theorem physicalLane_readout {n k v : Nat} (common : Nat) (birth : Fin n → Nat)
    (stored : Fin n → I10.KV k v) (lane : Fin v) (weights : Fin n → List Bool)
    (raw : Fin n → PEJ3BirthValueTape.SignedWord) (hb : ∀ j, birth j ≤ common)
    (hword : ∀ j, (stored j).value lane =
      (PEJ3BirthValueTape.decodeSigned (raw j) : ℚ) / (2 : ℚ)^birth j)
    (birthPast valuePast birthTail valueTail outputTail : List PEJ3ScoreTape.Cell)
    (g : List Unit) (hMass : 0 < ((List.ofFn weights).map PEJ3BitSubtract.value).sum) :
    let source := List.ofFn fun j => (birth j, raw j)
    let births : PEJ3ScoreTape.Cursor :=
      ⟨birthPast, PEJ3BirthValueTape.birthCells source ++ PEJ3ScoreTape.Cell.endRows :: birthTail⟩
    let values : PEJ3ScoreTape.Cursor :=
      ⟨valuePast, PEJ3BirthValueTape.valueCells source ++ PEJ3ScoreTape.Cell.endRows :: valueTail⟩
    let reference := List.ofFn fun j =>
      (PEJ3BornWords.valueWord common birth stored lane j).withWeight (weights j)
    ∃ out, PEJ3BirthValueTape.normalizeAndRead common (List.ofFn weights) births values outputTail =
        some out ∧
      PEJ3BitAccumulation.readRows out.rows g (List.replicate common ()) =
        PEJ3BitAccumulation.readRows reference g (List.replicate common ()) := by
  dsimp only
  obtain ⟨out, hout, hValues⟩ := PEJ3BirthValueTape.normalizeCachedLane_framed common birth stored
    lane weights raw hb hword birthPast valuePast birthTail valueTail outputTail
  refine ⟨out, hout, readRows_congr_valueAt _ _ _ _ ?_ ?_⟩
  · rw [List.length_replicate, hValues, List.map_ofFn]
    rfl
  · simpa only [PEJ3BitAccumulation.massOf, List.map_ofFn, Function.comp_def,
      PEJ3BitLift.FactorRow.weightValue, PEJ3WeightWords.ValueWord.withWeight] using hMass

#print axioms sharedMass_pos
#print axioms readRows_congr_valueAt
#print axioms physicalLane_readout
theorem factorRows_ofFn {n : Nat} (weights : Fin n → List Bool)
    (values : Fin n → PEJ3WeightWords.ValueWord) :
    PEJ3WeightWords.factorRows (List.ofFn weights) values =
      List.ofFn (fun j => (values j).withWeight (weights j)) := by
  unfold PEJ3WeightWords.factorRows
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

theorem shiftedMass_pos {n : Nat} (raw : Fin (n+1) → Int) (b D M : Nat) (hD : 0 < D) :
    0 < ((List.ofFn fun j =>
      PEJ3WeightWords.word b (PEJ3IntegerShift.shift raw j) D M).map PEJ3BitSubtract.value).sum := by
  obtain ⟨j, hj⟩ := PEJ3IntegerShift.shift_exists_zero raw
  apply sharedMass_pos
  refine ⟨j, ?_⟩
  rw [hj, PEJ3WeightWords.word_zero, PEJ3WeightEncode.encode_value]
  exact PEJ3TaylorBits.commonDen_pos hD M

#print axioms factorRows_ofFn
#print axioms shiftedMass_pos

/-- On supplied birth and value frames, consume the same words recovered
by this head. The lane may have padded zero or negative-zero values. -/
theorem fromKV_laneFromFrames {n k d : Nat} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat)
    (result : Result d) (hRun : fromKV τ V q scale stored birth = some result)
    (lane : Fin d) (raw : Fin (n+1) → SignedWord)
    (hRaw : ∀ j, (stored j).value lane =
      (PEJ3BirthValueTape.decodeSigned (raw j) : ℚ) / (2 : ℚ)^birth j)
    (birthPast valuePast birthTail valueTail outputTail : List Cell) :
    let common := (scoreGrid q scale stored birth).commonBirth
    let source := List.ofFn fun j => (birth j, raw j)
    let births : Cursor := ⟨birthPast, PEJ3BirthValueTape.birthCells source ++ Cell.endRows :: birthTail⟩
    let values : Cursor := ⟨valuePast, PEJ3BirthValueTape.valueCells source ++ Cell.endRows :: valueTail⟩
    ∃ out, PEJ3BirthValueTape.normalizeAndRead common result.weights.words births values outputTail =
        some out ∧
      PEJ3BitAccumulation.readRows out.rows
        (List.replicate (J5.vectorBits d τ) ()) (List.replicate common ()) = result.readout lane := by
  let grid := scoreGrid q scale stored birth
  let b := exponentialBits (n+1) τ V
  let M := 6*b+2
  let weight := fun j => PEJ3WeightWords.word b (grid.shifted j) grid.denominator M
  obtain ⟨actual, hActual, _, _, _, _, _, _, hWords, _, _, _, hReadout⟩ :=
    fromKV_eq_replayStored τ V q scale stored birth
  have hSame := Option.some.inj (hActual.symm.trans hRun)
  subst result
  have hList : actual.weights.words = List.ofFn weight := by
    rw [hWords, PEJ3WeightWords.weightList_eq]
  have hMass : 0 < ((List.ofFn weight).map value).sum :=
    shiftedMass_pos grid.raw b grid.denominator M (scoreGrid_den_pos q scale stored birth)
  have hb : ∀ j, birth j ≤ grid.commonBirth := birth_le_common birth
  obtain ⟨out, hOut, hValue⟩ := physicalLane_readout grid.commonBirth birth stored lane weight
    raw hb hRaw birthPast valuePast birthTail valueTail outputTail
    (List.replicate (J5.vectorBits d τ) ()) hMass
  dsimp only
  rw [hList, hReadout]
  refine ⟨out, hOut, hValue.trans ?_⟩
  change _ = PEJ3BitAccumulation.readRows
    (PEJ3WeightWords.factorRows (PEJ3WeightWords.weightList b grid.denominator M grid.shifted)
      (PEJ3BornWords.valueWord grid.commonBirth birth stored lane)) _ _
  rw [PEJ3WeightWords.weightList_eq, factorRows_ofFn]

/-- Transfer the score tape movement bound to the two passes performed by
this head. The logical score arithmetic is covered at its own entrance. -/
theorem fromKV_twoPassMoves_le {n k d : Nat} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat)
    (W : Nat) (hW : ∀ j, (PEJ3EncodedRawScores.fromKVRawWord q scale stored birth j).2.length ≤ W)
    (out : Result d) (hRun : fromKV τ V q scale stored birth = some out) :
    let L := (encodeRows (PEJ3EncodedRawScores.fromKVRawWords q scale stored birth)).length
    out.loaded.2.writes = L+1 ∧ out.loaded.2.rightMoves = L+1 ∧ out.loaded.2.leftMoves = L+1 ∧
      out.loaded.2.leftMoves + out.loaded.2.rightMoves + out.passes.totalMoves ≤
        2*(L+1) + (3*(W+3) + 9*n*(W+3) + (n+1)*(W+2) + ((n+1)*(18*W+14)+1)) := by
  obtain ⟨actual, hActual, hPass, _⟩ := fromKV_eq_replayStored τ V q scale stored birth
  have hSame := Option.some.inj (hActual.symm.trans hRun)
  subst out
  obtain ⟨passes, hPasses, hWrites, hRight, hLeft, hBound, _, _⟩ :=
    PEJ3PhysicalTwoPass.fromKV_cost q scale stored birth W hW
  have hPair := Option.some.inj (hPass.symm.trans hPasses)
  have hLoaded : actual.loaded = PEJ3KVInputTape.fromKV q scale stored birth :=
    congrArg Prod.fst hPair
  have hSamePass : actual.passes = passes := congrArg Prod.snd hPair
  rw [hLoaded, hSamePass]
  exact ⟨hWrites, hRight, hLeft, hBound⟩


open I10 J3 PEJ3ScoreInput
open PEJ3BitAccumulation (rowScans rowScanBound)
open PEJ3TaylorBits (denominatorBits)
open scoped BigOperators

theorem sharedAccumulationScans_le {n k d : Nat} (τ V : ℚ)
    (q : Fin k → ℚ) (scale : ℚ) (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat)
    (L U : Nat) (hDL : (scoreGrid q scale stored birth).denominator ≤ 2^L)
    (hU : ∀ lane : Fin d, ∀ j : Fin (n+1),
      let v := PEJ3BornWords.valueWord (scoreGrid q scale stored birth).commonBirth
        birth stored lane j
      v.magnitude.length + v.liftZeros.length ≤ U) :
    let grid := scoreGrid q scale stored birth
    let b := exponentialBits (n+1) τ V
    let M := 6*b+2
    let words := PEJ3WeightWords.weightList b grid.denominator M grid.shifted
    let g := J5.vectorBits d τ
    let S := grid.commonBirth
    let scans := fun lane =>
      rowScans (PEJ3WeightWords.factorRows words (PEJ3BornWords.valueWord S birth stored lane))
        (List.replicate g ()) (List.replicate S ())
    let budget := rowScanBound (n+1) (denominatorBits L M+1) U g S
    (∀ lane, scans lane ≤ budget) ∧ (∑ lane, scans lane) ≤ d * budget := by
  dsimp only
  let grid := scoreGrid q scale stored birth
  let b := exponentialBits (n+1) τ V
  let M := 6*b+2
  let g := J5.vectorBits d τ
  let S := grid.commonBirth
  let scores := fun j => (grid.raw j : ℚ) / (grid.denominator : ℚ)
  have hD : 0 < grid.denominator := scoreGrid_den_pos q scale stored birth
  have hs : ∀ j, shiftScores scores j = (grid.shifted j : ℚ)/(grid.denominator : ℚ) :=
    fun j => (PEJ3IntegerShift.shift_eq_shiftScores grid.raw grid.denominator hD j).symm
  have hLane (lane : Fin d) := PEJ3WeightWords.generatedRows_scans_le b scores grid.shifted
    (PEJ3BornWords.valueWord S birth stored lane)
    (List.replicate g ()) (List.replicate S ()) (M := M) hD hDL hs (hU lane)
  simp only [List.length_replicate] at hLane
  refine ⟨hLane, ?_⟩
  calc
    _ ≤ ∑ _lane : Fin d, rowScanBound (n+1) (denominatorBits L M+1) U g S :=
      Finset.sum_le_sum fun lane _ => hLane lane
    _ = _ := by simp [M, b, g, S, grid]

#print axioms sharedAccumulationScans_le


/-- All lanes consume the same recovered list. The monitor starts with the
factor rows and counts through the Boolean grid divider. -/
theorem fromKV_accumulationScans_le {n k d : Nat} (τ V : ℚ)
    (q : Fin k → ℚ) (scale : ℚ) (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat)
    (out : Result d) (h : fromKV τ V q scale stored birth = some out)
    (L U : Nat) (hDL : (scoreGrid q scale stored birth).denominator ≤ 2^L)
    (hU : ∀ lane : Fin d, ∀ j : Fin (n+1),
      let v := PEJ3BornWords.valueWord (scoreGrid q scale stored birth).commonBirth
        birth stored lane j
      v.magnitude.length + v.liftZeros.length ≤ U) :
    let grid := scoreGrid q scale stored birth
    let b := exponentialBits (n+1) τ V
    let M := 6*b+2
    let g := J5.vectorBits d τ
    let S := grid.commonBirth
    let scans := fun lane =>
      rowScans
        (PEJ3WeightWords.factorRows out.weights.words (PEJ3BornWords.valueWord S birth stored lane))
        (List.replicate g ()) (List.replicate S ())
    let budget := rowScanBound (n+1) (denominatorBits L M+1) U g S
    (∀ lane, scans lane ≤ budget) ∧ (∑ lane, scans lane) ≤ d * budget := by
  obtain ⟨actual, hActual, _, _, _, _, _, _, hWords, _, _, _, _⟩ :=
    fromKV_eq_replayStored τ V q scale stored birth
  have hOut := Option.some.inj (hActual.symm.trans h)
  dsimp only
  rw [← hOut, hWords]
  exact sharedAccumulationScans_le τ V q scale stored birth L U hDL hU

#print axioms fromKV_accumulationScans_le

/-- The cutoff and table meters count their Boolean kernels. The frame
bounds refer to the actual buffer initialized during the successful run. -/
theorem fromKV_weightPreparation_le {n k d : Nat} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat)
    (result : Result d) (hRun : fromKV τ V q scale stored birth = some result)
    (L : Nat) (hDL : (scoreGrid q scale stored birth).denominator ≤ 2^L) :
    let D := (scoreGrid q scale stored birth).denominator
    let b := exponentialBits (n+1) τ V
    let M := 6*b+2
    let dbits := encode D
    let bbits := encode b
    let W := dbits.length+2*bbits.length
    let S := L+1+2*(Nat.clog 2 (M+1)+1)
    let B := PEJ3TaylorBits.denominatorBits L M+1
    let frameLimit := (M+1)*(B+2)+2
    PEJ3PhysicalCutoffBuild.cutoffScans dbits bbits ≤
      3*bbits.length + (bbits.filter id).length*W + W + 1 ∧
    PEJ3PhysicalTableBuild.generateScans dbits M [true] ≤
      M*(PEJ3WeightBitCost.tableBudget L M+B+2*S) ∧
    result.weights.table.writes ≤ frameLimit ∧
    result.weights.table.writeMoves ≤ frameLimit ∧
    result.weights.table.rewindMoves ≤ frameLimit := by
  obtain ⟨actual, hActual, _, _, _, _, hTable, _⟩ :=
    fromKV_eq_replayStored τ V q scale stored birth
  have hSame := Option.some.inj (hActual.symm.trans hRun)
  subst result
  let D := (scoreGrid q scale stored birth).denominator
  let b := exponentialBits (n+1) τ V
  let M := 6*b+2
  dsimp only
  rw [hTable]
  have hD : 0 < value (encode D) := by
    rw [encode_value]
    exact scoreGrid_den_pos q scale stored birth
  have hBits : value (encode D) ≤ 2^L := by simpa only [encode_value] using hDL
  exact ⟨(PEJ3PhysicalCutoffBuild.cutoffBits_cost (encode D) (encode b)).2.2.2,
    PEJ3PhysicalTableBuild.build_cost (M := M) (PEJ3WeightEncode.encode_canonical D) hD hBits⟩

#print axioms loadGrid_scoreGrid
#print axioms runGrid_scoreGrid
#print axioms readWeights_framed
#print axioms readWeights_cost
#print axioms fromKV_eq_replayStored
#print axioms fromKV_eq_physicalKVAttention
#print axioms headStep_eq_certifiedHeadStep
#print axioms fromKV_laneFromFrames
#print axioms fromKV_twoPassMoves_le
#print axioms fromKV_weightPreparation_le

section Checks

private def mixedCache : Fin 3 → KV 1 1 :=
  let first := writeCache 1 (Fin.elim0 : Fin 0 → KV 1 1) ⟨![-1/2], ![-1/2]⟩
  let second := writeCache 2 first ⟨![0], ![3/4]⟩
  writeCache 3 second ⟨![1/2], ![-1/4]⟩

private def mixedBirthday : Fin 3 → Nat := ![1,2,3]

private def mixed := fromKV (1/4) 1 ![1/3] (2/5) mixedCache mixedBirthday

#guard mixed.map (fun out =>
      (out.denominator, out.loaded.1,
        decodeSigned out.weights.cutoff, (PEJ3PhysicalTwoPass.readOutput out.passes).map Prod.fst)) =
  some (120, 4, -(exponentialBits 3 (1/4) 1 : Int)*120, some [-16,-8,0])
#guard mixed.map (fun out => out.readout 0) =
  some (replayStored (1/4) 1 ![1/3] (2/5) mixedCache mixedBirthday 0)
#guard mixed.map (fun out =>
    (decide (out.weights.words = out.weights.emitted.stream.weights),
      out.weights.cursor.right, out.weights.words.length)) =
  some (true, [Cell.endRows], 3)

private def tiedPast : Fin 2 → KV 1 1 :=
  let first := writeCache 0 (Fin.elim0 : Fin 0 → KV 1 1) ⟨![1], ![-1]⟩
  writeCache 1 first ⟨![1], ![0]⟩

#guard (headStep 2 (1/4) 1 ![1] tiedPast ⟨![1], ![0]⟩ ![0,1]).map
    (fun (stored, out) => (out.passes.selection.bestIndex, out.weights.words.length, out.readout 0,
      List.ofFn (fun i => (stored i).value 0))) = some (2, 3, -3/8, [-1,0,0])

#guard (readWeights 1 3
    ⟨(encodeRows [(true, [false, false]), (false, []), encodeSigned (-3), encodeSigned (-4)] ++
      [Cell.endRows]).reverse, []⟩).map
    (fun out => (out.words.map value, out.emitted.stream.logs.map RowLog.branch)) =
  some ([PEJ3TaylorBits.commonDen 3 8, PEJ3TaylorBits.commonDen 3 8,
    value (PEJ3WeightWords.word 1 (-3) 3 8), 0], [.unitWeight,.unitWeight,.taylor,.cutoff])

#guard (do
  let out ← mixed
  let source : List PEJ3BirthValueTape.BirthWord :=
    [(1, encodeSigned (-1)), (2, encodeSigned 3), (3, encodeSigned (-2))]
  let (births, values) := (⟨[], PEJ3BirthValueTape.birthCells source ++ [Cell.endRows]⟩,
    ⟨[], PEJ3BirthValueTape.valueCells source ++ [Cell.endRows]⟩)
  let lane ← PEJ3BirthValueTape.normalizeAndRead 3 out.weights.words births values []
  pure (decide (PEJ3BitAccumulation.readRows lane.rows
    (List.replicate (J5.vectorBits 1 (1/4)) ()) (List.replicate 3 ()) = out.readout 0))) = some true

end Checks
end CoconutDecember.PEJ3PhysicalSameGridHead
