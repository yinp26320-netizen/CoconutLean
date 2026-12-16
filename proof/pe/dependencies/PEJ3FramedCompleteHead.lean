import PEJ3KeyDotToFirstPass
import PEJ3PhysicalSameGridHead

/-! Continue the J.3 physical head from the returned first-pass state.
The actual difference tape, shared weight frames and frozen cache
supply the established rounded numerical head. -/

namespace CoconutDecember.PEJ3FramedCompleteHead

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3WeightEncode (encode)
open PEJ3SourceLayoutCost (rewindToFront)
open PEJ3ScoreDenominatorFrame (Prepared prepare)
open PEJ3PhysicalSameGridHead (WeightRead)
open PEJ3PhysicalCutoffBuild (cutoffBits cutoffBits_eq cutoffScans)
open PEJ3PhysicalTableBuild (build)

/-- Start the second score pass from the actual source and winning
candidate supplied by the completed first pass. -/
def continuePass (n : Nat) (selection : PEJ3PhysicalFirstPass.Result) :
    Option PEJ3PhysicalTwoPass.Result := do
  let (sourceAgain, back) := rewindToFront selection.source
  let difference ← PEJ3PhysicalDiff.fromCursors (n+1) sourceAgain selection.candidate
  return ⟨selection, back, difference⟩

theorem continuePass_eq (n : Nat) (source : Cursor) (selection : PEJ3PhysicalFirstPass.Result)
    (h : PEJ3PhysicalFirstPass.run n source = some selection) :
    continuePass n selection = PEJ3PhysicalTwoPass.run n source := by
  simp only [PEJ3PhysicalTwoPass.run, h, bind, Option.bind]
  rfl

/-- The fixed row precision supplies a preframed encoded word. The
prepared report records the reads of both frames and the cutoff meter. -/
def prepareWeightFrames (den : Cursor) (b : Nat) : Option Prepared :=
  prepare den ⟨[], encodeWord (false, encode b)⟩ (6*b+2)

theorem prepareWeightFrames_framed (b D : Nat) (dPast dRest : List Cell) :
    let d := encode D
    let p := encode b
    let df := encodeWord (false, d)
    let pf := encodeWord (false, p)
    prepareWeightFrames ⟨dPast, df ++ dRest⟩ b =
      some ⟨⟨⟨d, p, ⟨df.reverse ++ dPast, dRest⟩, ⟨pf.reverse, []⟩,
        d.length+2, p.length+2⟩, cutoffBits d p, cutoffScans d p⟩, build d (6*b+2)⟩ := by
  have h := PEJ3PhysicalCutoffBuild.cutoffFromFrames_framed (encode D) (encode b) dPast dRest [] []
  simp only [List.append_nil] at h
  simp only [prepareWeightFrames, prepare, h, bind, Option.bind, pure, cutoffBits_eq]

theorem prepareWeightFrames_moves (b D : Nat) (dPast dRest : List Cell) {p : Prepared}
    (h : prepareWeightFrames ⟨dPast, encodeWord (false, encode D) ++ dRest⟩ b = some p) :
    p.cutoff.inputs.denominatorMoves = (encode D).length+2 ∧
    p.cutoff.inputs.precisionMoves = (encode b).length+2 ∧
    p.cutoff.scans = cutoffScans (encode D) (encode b) := by
  rw [prepareWeightFrames_framed] at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

structure ActualWeightRead where
  prepared : Prepared
  weights : WeightRead
  deriving DecidableEq, Repr

private def readPreparedWeights (b : Nat) (prepared : Prepared) (finished : Cursor) :
    Option WeightRead := do
  let emitted ← PEJ3PhysicalWeightReplay.replay b (6*b+2)
    prepared.cutoff.word prepared.coefficients.tape finished
  let (front, back) := rewindToFront emitted.stream.output
  let (words, cursor, moves) ← PEJ3OutputWeights.readRows Prod.snd front
  return ⟨prepared.cutoff.word, prepared.coefficients, emitted, words, cursor, back, moves⟩

/-- Read the denominator and precision frames through the preparation
stage. Preserve the actual preparation receipt. Recover the ordered
weights from the tape that the prepared replay emits. -/
def readActualWeights (den : Cursor) (b : Nat) (finished : Cursor) : Option ActualWeightRead :=
  (prepareWeightFrames den b).bind (fun prepared =>
    (readPreparedWeights b prepared finished).map (ActualWeightRead.mk prepared))

theorem readActualWeights_receipt (den : Cursor) (b : Nat) (finished : Cursor)
    {out : ActualWeightRead} (h : readActualWeights den b finished = some out) :
    prepareWeightFrames den b = some out.prepared := by
  cases hp : prepareWeightFrames den b with
  | none => simp [readActualWeights, hp] at h
  | some p =>
    simp only [readActualWeights, hp, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl

theorem readActualWeights_fromFrames (b D : Nat) (dPast dRest : List Cell) (finished : Cursor) :
    (readActualWeights ⟨dPast, encodeWord (false, encode D) ++ dRest⟩ b finished).map
      ActualWeightRead.weights = PEJ3PhysicalSameGridHead.readWeights b D finished := by
  rw [readActualWeights, prepareWeightFrames_framed, Option.bind_some, Option.map_map]
  change (PEJ3PhysicalSameGridHead.readWeights b D finished).map id = _
  exact Option.map_id_apply

theorem readActualWeights_framed (b D : Nat) (dRest : List Cell) (finished : Cursor) :
    (readActualWeights ⟨[], encodeWord (false, encode D) ++ dRest⟩ b finished).map
      ActualWeightRead.weights = PEJ3PhysicalSameGridHead.readWeights b D finished :=
  readActualWeights_fromFrames b D [] dRest finished

theorem readActualWeights_moves (b D : Nat) (dPast dRest : List Cell) (finished : Cursor)
    {out : ActualWeightRead}
    (h : readActualWeights ⟨dPast, encodeWord (false, encode D) ++ dRest⟩ b finished = some out) :
    out.prepared.cutoff.inputs.denominatorMoves = (encode D).length+2 ∧
    out.prepared.cutoff.inputs.precisionMoves = (encode b).length+2 ∧
    out.prepared.cutoff.scans = cutoffScans (encode D) (encode b) :=
  prepareWeightFrames_moves b D dPast dRest (readActualWeights_receipt _ _ _ h)

structure LaneResult where
  projection : PEJ3CacheValueProjection.Projection
  normalized : PEJ3BirthValueTape.ReadResult
  readout : ℚ
  booleanScans : Nat

def LaneResult.cellReads (out : LaneResult) : Nat :=
  out.projection.cellReads + out.normalized.cellReads

def LaneResult.cellWrites (out : LaneResult) : Nat :=
  out.projection.cellWrites + out.normalized.cellWrites

def LaneResult.headMoves (out : LaneResult) : Nat :=
  out.projection.headMoves + out.normalized.headMoves

private def finishLane (projected : PEJ3CacheValueProjection.Projection)
    (normalized : PEJ3BirthValueTape.ReadResult) (gridZeros valueZeros : List Unit) : LaneResult :=
  ⟨projected, normalized, PEJ3BitAccumulation.readRows normalized.rows gridZeros valueZeros,
    PEJ3BitAccumulation.rowScans normalized.rows gridZeros valueZeros⟩

/-- Project this value lane from the actual cache tape, normalize its
birth grids and consume the shared weight words. Boolean scans meter the
existing accumulator and divider separately from the tape moves. -/
def runLane (olderCount keyDim : Nat) {d : Nat} (lane : Fin d) (cacheFront : Cursor)
    (weights : List (List Bool)) (common : Nat) (gridZeros : List Unit) : Option LaneResult := do
  let projected ← PEJ3CacheValueProjection.projectValueLane keyDim lane olderCount cacheFront [] []
  let normalized ← PEJ3BirthValueTape.normalizeAndRead common weights
    projected.birthInput projected.valueInput []
  return finishLane projected normalized gridZeros (List.replicate common ())

theorem runLane_framed {k d : Nat} (lane : Fin d)
    (older : List (PEJ3CacheValueProjection.CacheRow k d))
    (current : PEJ3CacheValueProjection.CacheRow k d)
    (weights : List (List Bool)) (common : Nat) (gridZeros : List Unit) (past tail : List Cell)
    (hWeights : weights.length = older.length + 1)
    (hBirth : ∀ row ∈ older ++ [current], row.birth ≤ common) :
    let rows := older ++ [current]
    let input := PEJ3CacheValueProjection.cacheCells rows
    ∃ out, runLane older.length k lane ⟨past, input ++ Cell.endRows :: tail⟩
        weights common gridZeros = some out ∧
      out.projection.scanned.source = ⟨input.reverse ++ past, Cell.endRows :: tail⟩ ∧
      out.normalized.rows = weights.zipWith PEJ3BirthValueTape.toFactorRow
        (PEJ3BirthValueTape.paddedWords common (PEJ3CacheValueProjection.laneWords lane rows)) := by
  dsimp only
  obtain ⟨projection, normalized, hp, hn, hrows⟩ :=
    PEJ3CacheValueProjection.normalizeProjectedLane_framed lane older current common weights
      hWeights hBirth past tail [] [] []
  obtain ⟨p, hproject, hSource, _⟩ :=
    PEJ3CacheValueProjection.projectValueLane_framed lane older current past tail [] []
  have hSame := Option.some.inj (hproject.symm.trans hp)
  subst p
  refine ⟨finishLane projection normalized gridZeros (List.replicate common ()), ?_, hSource, hrows⟩
  simp only [runLane, hp, hn, bind, Option.bind]
  rfl

/-- The decoded values agree with the frozen rational cache at their own
birth precisions. The lane uses the actual inclusive cache and the same
weights, including the last value appended at the current position. -/
theorem runLane_matches {n k d : Nat} (lane : Fin d)
    (rows : Fin (n+1) → PEJ3CacheValueProjection.CacheRow k d)
    (birth : Fin (n+1) → Nat) (stored : Fin (n+1) → I10.KV k d)
    (weights : Fin (n+1) → List Bool) (common : Nat) (gridZeros : List Unit) (past tail : List Cell)
    (hRep : ∀ j, PEJ3CacheBirthWrite.Represents (rows j) (birth j) (stored j))
    (hBirth : ∀ j, birth j ≤ common)
    (hMass : 0 < ((List.ofFn weights).map PEJ3BitSubtract.value).sum) :
    let input := PEJ3CacheValueProjection.cacheCells (List.ofFn rows)
    let reference := List.ofFn (fun j =>
      (PEJ3BornWords.valueWord common birth stored lane j).withWeight (weights j))
    ∃ out, runLane n k lane ⟨past, input ++ Cell.endRows :: tail⟩
        (List.ofFn weights) common gridZeros = some out ∧
      out.projection.scanned.source = ⟨input.reverse ++ past, Cell.endRows :: tail⟩ ∧
      out.readout = PEJ3BitAccumulation.readRows reference gridZeros (List.replicate common ()) := by
  let older := List.ofFn (fun j : Fin n => rows j.castSucc)
  let current := rows (Fin.last n)
  let raw := fun j => (rows j).values lane
  let source := List.ofFn fun j => (birth j, raw j)
  have hConcat : older ++ [current] = List.ofFn rows := (List.ofFn_succ_last (f := rows)).symm
  have hWords : PEJ3CacheValueProjection.laneWords lane (List.ofFn rows) = source := by
    rw [PEJ3CacheValueProjection.laneWords, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    exact Prod.ext (hRep j).1 rfl
  have hWord j : (stored j).value lane =
      (PEJ3BirthValueTape.decodeSigned (raw j) : ℚ) / (2 : ℚ)^birth j :=
    ((hRep j).2.2 lane).symm
  obtain ⟨projection, hproject, hsource, hbirths, hvalues, _⟩ :=
    PEJ3CacheValueProjection.projectValueLane_framed lane older current past tail [] []
  rw [hConcat] at hproject hsource hbirths hvalues
  rw [hWords] at hbirths hvalues
  have hCount : older.length = n := List.length_ofFn
  rw [hCount] at hproject
  simp only [List.drop_nil, List.append_nil] at hbirths hvalues
  obtain ⟨normalized, hnormalized, hreadout⟩ :=
    PEJ3PhysicalSameGridHead.physicalLane_readout common birth stored lane weights raw hBirth hWord
      [] [] [] [] [] gridZeros hMass
  change PEJ3BirthValueTape.normalizeAndRead common (List.ofFn weights)
    ⟨[], PEJ3BirthValueTape.birthCells source ++ [Cell.endRows]⟩
    ⟨[], PEJ3BirthValueTape.valueCells source ++ [Cell.endRows]⟩ [] = some normalized at hnormalized
  rw [← hbirths, ← hvalues] at hnormalized
  dsimp only
  refine ⟨finishLane projection normalized gridZeros (List.replicate common ()), ?_, hsource, hreadout⟩
  simp only [runLane, hproject, hnormalized, bind, Option.bind]
  rfl

open PEJ3ScoreTape (Cell Cursor)
open PEJ3SourceLayoutCost (rewindToFront)

/-- Replay each requested lane from the front of the cache. Each lane
consumes the cursor returned by the previous lane, and the counter charges
every rewind. With no lanes, the supplied cursor is returned immediately. -/
def runLanes {α : Type*} {d : Nat}
    (step : Fin d → Cursor → Option (α × Cursor)) :
    (count : Nat) → (Fin count → Fin d) → Cursor →
      Option ((Fin count → α) × Cursor × Nat)
  | 0, _, cursor => some (Fin.elim0, cursor, 0)
  | count+1, lanes, cursor => do
    let (front, rewindMoves) := rewindToFront cursor
    let (value, after) ← step (lanes 0) front
    let (values, finished, furtherMoves) ← runLanes step count (fun i => lanes i.succ) after
    return (Fin.cases value values, finished, rewindMoves + furtherMoves)

/-- Every successful lane restores the same cache end. Replaying a framed
cache reads the requested values in order and rewinds one cell per frame
cell for each lane, leaving the tail intact. -/
theorem runLanes_framed {α : Type*} {d : Nat}
    (step : Fin d → Cursor → Option (α × Cursor)) (values : Fin d → α)
    (cells tail : List Cell)
    (hstep : ∀ i, step i ⟨[], cells ++ tail⟩ = some (values i, ⟨cells.reverse, tail⟩))
    (count : Nat) (lanes : Fin count → Fin d) :
    runLanes step count lanes ⟨cells.reverse, tail⟩ =
      some ((fun i => values (lanes i)), ⟨cells.reverse, tail⟩, count * cells.length) := by
  induction count with
  | zero =>
    have hvalue : (Fin.elim0 : Fin 0 → α) = fun i => values (lanes i) := by
      funext i
      exact i.elim0
    simp [runLanes, hvalue]
  | succ count ih =>
    have hfront : rewindToFront ⟨cells.reverse, tail⟩ =
        (⟨[], cells ++ tail⟩, cells.length) := by
      simp [PEJ3SourceLayoutCost.rewindToFront_spec]
    have hvalues : Fin.cases (values (lanes 0)) (fun i => values (lanes i.succ)) =
        fun i => values (lanes i) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp only [runLanes, hfront, hstep, ih, bind, Option.bind, pure, hvalues,
      Nat.succ_mul, Nat.add_comm]

open I10 J3 PEJ3ScoreInput

/-- A successful pass on the proved score source emits exactly the
ordered reference weights through the existing physical weight replay.
A maximum row supplies positive mass independently of its value lanes. -/
theorem readWeights_for_pass {n k d : Nat} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat)
    (pass : PEJ3PhysicalTwoPass.Result)
    (hPass : PEJ3PhysicalTwoPass.run n (PEJ3KVInputTape.fromKV q scale stored birth).2.cursor =
      some pass) :
    let grid := scoreGrid q scale stored birth
    let b := exponentialBits (n+1) τ V
    ∃ weights, PEJ3PhysicalSameGridHead.readWeights b grid.denominator pass.difference.output =
        some weights ∧
      weights.words = PEJ3WeightWords.weightList b grid.denominator (6*b+2) grid.shifted ∧
      0 < (weights.words.map PEJ3BitSubtract.value).sum := by
  let grid := scoreGrid q scale stored birth
  let b := exponentialBits (n+1) τ V
  let loaded := PEJ3KVInputTape.fromKV q scale stored birth
  have hRefPass : PEJ3PhysicalTwoPass.fromKV q scale stored birth = some (loaded, pass) := by
    unfold PEJ3PhysicalTwoPass.fromKV
    dsimp only
    rw [hPass]
    rfl
  have hGrid : PEJ3PhysicalSameGridHead.runGrid grid = some (loaded, pass) :=
    (PEJ3PhysicalSameGridHead.runGrid_scoreGrid q scale stored birth).trans hRefPass
  obtain ⟨ref, hRun, _, _, _, _, _, _, hWords, _, _, _, _⟩ :=
    PEJ3PhysicalSameGridHead.fromKV_eq_replayStored τ V q scale stored birth
  have hReader :
      (PEJ3PhysicalSameGridHead.fromKV τ V q scale stored birth).map
          PEJ3PhysicalSameGridHead.Result.weights =
        PEJ3PhysicalSameGridHead.readWeights b grid.denominator pass.difference.output := by
    unfold PEJ3PhysicalSameGridHead.fromKV
    dsimp only
    rw [hGrid]
    simp only [bind, Option.bind_some, Option.map_bind, Function.comp_def, pure, Option.map_some]
    have hBind (x : Option PEJ3PhysicalSameGridHead.WeightRead) : x.bind some = x := by
      cases x <;> rfl
    exact hBind _
  rw [hRun, Option.map_some] at hReader
  refine ⟨ref.weights, hReader.symm, hWords, ?_⟩
  rw [hWords, PEJ3WeightWords.weightList_eq]
  exact PEJ3PhysicalSameGridHead.shiftedMass_pos grid.raw b grid.denominator (6*b+2)
    (scoreGrid_den_pos q scale stored birth)

/-- Ordered reference factors on the shared grid replay the same rounded
coordinate as the established J.3 head. -/
theorem readRows_reference {n k d : Nat} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) (lane : Fin d) :
    let grid := scoreGrid q scale stored birth
    let b := exponentialBits (n+1) τ V
    let weight := fun j => PEJ3WeightWords.word b (grid.shifted j) grid.denominator (6*b+2)
    let factors := List.ofFn fun j =>
      (PEJ3BornWords.valueWord grid.commonBirth birth stored lane j).withWeight (weight j)
    PEJ3BitAccumulation.readRows factors
      (List.replicate (J5.vectorBits d τ) ()) (List.replicate grid.commonBirth ()) =
      replayStored τ V q scale stored birth lane := by
  let grid := scoreGrid q scale stored birth
  let b := exponentialBits (n+1) τ V
  let weight := fun j => PEJ3WeightWords.word b (grid.shifted j) grid.denominator (6*b+2)
  let values := PEJ3BornWords.valueWord grid.commonBirth birth stored lane
  change PEJ3BitAccumulation.readRows (List.ofFn fun j => (values j).withWeight (weight j)) _ _ =
    PEJ3BitAccumulation.readRows
      (PEJ3WeightWords.factorRows (PEJ3WeightWords.weightList b grid.denominator (6*b+2) grid.shifted)
        values) _ _
  rw [PEJ3WeightWords.weightList_eq, PEJ3PhysicalSameGridHead.factorRows_ofFn]

open PEJ3ScoreTape (Cell Cursor encodeRows encodeWord)
open PEJ3SourceLayoutCost (rewindToFront)
open PEJ3ScoreBitInput (SignedWord decodeSigned)
open PEJ3CacheValueProjection (CacheRow cacheCells)
open I10

/-- The inherited tape traffic charges bound the pass reads and writes.
List-based arithmetic retains its separate Boolean-scan meter. -/
structure Work where
  chargedReads : Nat
  chargedWrites : Nat
  headMoves : Nat
  booleanScans : Nat
  deriving DecidableEq, Repr

private def passReads (n : Nat) (p : PEJ3PhysicalTwoPass.Result) : Nat :=
  p.selection.cost.totalMoves + 2*p.selection.cost.compareReadsPerHead +
    2*p.difference.moves.total + 8*(n+1) + 2

private def passWrites (p : PEJ3PhysicalTwoPass.Result) : Nat :=
  p.selection.cost.candidateWrites + p.difference.moves.total

theorem passTraffic_le {n : Nat} (A : Fin (n+1) → SignedWord)
    (p : PEJ3PhysicalTwoPass.Result)
    (h : PEJ3PhysicalTwoPass.run n (PEJ3ScoreTapeReplay.startRows (List.ofFn A)) = some p) :
    (PEJ3PhysicalTwoPass.tapeTraffic (List.ofFn A) p).reads ≤ passReads n p ∧
      (PEJ3PhysicalTwoPass.tapeTraffic (List.ofFn A) p).writes ≤ passWrites p := by
  let width := Finset.univ.sup (fun j => (A j).2.length)
  have hw : ∀ j, (A j).2.length ≤ width := fun j =>
    Finset.le_sup (f := fun i : Fin (n+1) => (A i).2.length) (Finset.mem_univ j)
  exact (PEJ3PhysicalTwoPass.run_cost A width hw p h).2.2.2.2

private def weightWork (b : Nat) (r : ActualWeightRead) : Work :=
  let prep := r.prepared
  let cut := prep.cutoff
  let table := prep.coefficients
  let w := r.weights
  let replay := w.emitted
  let logs := replay.stream.logs
  let seeks := replay.capMoves.forward + replay.capMoves.rewind +
    (logs.map fun log => log.coeffMoves.forward + log.coeffMoves.rewind).sum
  let inputCells := (logs.map (·.sourceMoves)).sum
  let outputCells := (logs.map (·.outputMoves)).sum + 1
  let prepareReads := cut.inputs.denominatorMoves + cut.inputs.precisionMoves
  ⟨prepareReads + (inputCells+logs.length+1) + (seeks+logs.length+1) +
      (w.readMoves+w.words.length+1),
    table.writes + outputCells,
    prepareReads + table.writeMoves + table.rewindMoves + replay.rewindMoves +
      seeks + inputCells + outputCells + w.rewindMoves + w.readMoves,
    cut.scans + PEJ3PhysicalTableBuild.generateScans cut.inputs.denominator (6*b+2) [true] +
      (logs.map fun log => log.guardScans + log.branchScans + log.hornerScans + log.clipScans).sum⟩

private def completeWork {d : Nat} (n b : Nat) (first : PEJ3KeyDotToFirstPass.Result)
    (passes : PEJ3PhysicalTwoPass.Result) (weights : ActualWeightRead)
    (lanes : Fin d → LaneResult) (cacheBack : Nat) : Work :=
  let w := weightWork b weights
  ⟨first.work.reads + passReads n passes + w.chargedReads +
      (List.ofFn fun i => (lanes i).cellReads).sum,
    first.work.writes + passWrites passes + w.chargedWrites +
      (List.ofFn fun i => (lanes i).cellWrites).sum,
    first.work.headMoves + passes.totalMoves + w.headMoves + cacheBack +
      (List.ofFn fun i => (lanes i).headMoves).sum,
    first.work.booleanScans + w.booleanScans + (List.ofFn fun i => (lanes i).booleanScans).sum⟩

structure Result (d : Nat) where
  first : PEJ3KeyDotToFirstPass.Result
  passes : PEJ3PhysicalTwoPass.Result
  weightRead : ActualWeightRead
  lanes : Fin d → LaneResult
  cacheAfter : Cursor
  cacheRewindMoves : Nat
  work : Work

def Result.readout {d : Nat} (result : Result d) (lane : Fin d) : ℚ :=
  (result.lanes lane).readout

private def laneStep {d : Nat} (n k : Nat) (words : List (List Bool))
    (common : Nat) (g : List Unit) (i : Fin d) (front : Cursor) :
    Option (LaneResult × Cursor) := do
  let result ← runLane n k i front words common g
  return (result, result.projection.scanned.source)

/-- Continue from the original first-pass result. Carries each returned
cursor forward, including the cache end returned by each value lane. -/
def continueHead (n k d : Nat) (τ V : ℚ) (first : PEJ3KeyDotToFirstPass.Result) :
    Option (Result d) := do
  let passes ← continuePass n first.firstPass
  let b := J3.exponentialBits (n+1) τ V
  let weights ← readActualWeights first.denominator.denominator b passes.difference.output
  let grid := List.replicate (J5.vectorBits d τ) ()
  let step := laneStep n k weights.weights.words first.denominator.commonBirth grid
  let (lanes, endCache, moves) ← runLanes step d id first.cacheAfter
  return ⟨first, passes, weights, lanes, endCache, moves, completeWork n b first passes weights lanes moves⟩

/-- The supplied cache head starts at the origin of its visible prefix. -/
def run (n k d : Nat) (τ V : ℚ) (cache nums factors scaleNum : Cursor) :
    Option (Result d) := do
  let first ← PEJ3KeyDotToFirstPass.run n k d cache nums factors scaleNum
  continueHead n k d τ V first

def runFromCacheEnd (n k d : Nat) (τ V : ℚ) (cache nums factors scaleNum : Cursor) :
    Option (Nat × Result d) := do
  let (back, first) ← PEJ3KeyDotToFirstPass.runFromCacheEnd n k d cache nums factors scaleNum
  let result ← continueHead n k d τ V first
  return (back, result)

/-- Continue the checked first-pass state to the existing rounded head
reference. The reference runs are used only in the proof. -/
theorem continue_framed {n k d : Nat} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat)
    (rows : Fin (n+1) → CacheRow k d) (tail : List Cell)
    (hRep : ∀ j, PEJ3CacheBirthWrite.Represents (rows j) (birth j) (stored j))
    (first : PEJ3KeyDotToFirstPass.Result)
    (hCache : first.cacheAfter = ⟨(cacheCells (List.ofFn rows)).reverse, Cell.endRows :: tail⟩)
    (hCommon : first.denominator.commonBirth = (PEJ3ScoreInput.scoreGrid q scale stored birth).commonBirth)
    (hD : first.denominator.denominator =
      ⟨[], encodeWord (false, PEJ3WeightEncode.encode
        (PEJ3ScoreInput.scoreGrid q scale stored birth).denominator)⟩)
    (hRaw : first.rawSource = (PEJ3KVInputTape.fromKV q scale stored birth).2)
    (hFirst : PEJ3PhysicalFirstPass.run n first.rawSource.cursor = some first.firstPass) :
    let grid := PEJ3ScoreInput.scoreGrid q scale stored birth
    let b := J3.exponentialBits (n+1) τ V
    ∃ out, continueHead n k d τ V first = some out ∧ out.first = first ∧
      PEJ3PhysicalTwoPass.run n first.rawSource.cursor = some out.passes ∧
      out.weightRead.weights.words = PEJ3WeightWords.weightList b grid.denominator (6*b+2) grid.shifted ∧
      0 < (out.weightRead.weights.words.map PEJ3BitSubtract.value).sum ∧
      out.cacheAfter = first.cacheAfter ∧
      out.cacheRewindMoves = d * (cacheCells (List.ofFn rows)).length ∧
      out.readout = PEJ3ScoreInput.replayStored τ V q scale stored birth := by
  dsimp only
  let grid := PEJ3ScoreInput.scoreGrid q scale stored birth
  let b := J3.exponentialBits (n+1) τ V
  let records := cacheCells (List.ofFn rows)
  let suffix := Cell.endRows :: tail
  let endCache : Cursor := ⟨records.reverse, suffix⟩
  let front : Cursor := ⟨[], records ++ suffix⟩
  obtain ⟨passes, _, hSource⟩ := PEJ3PhysicalTwoPass.fromKV_uses_source q scale stored birth
  have hPass : PEJ3PhysicalTwoPass.run n (PEJ3KVInputTape.fromKV q scale stored birth).2.cursor =
      some passes := by
    simpa only [PEJ3KVInputTape.fromKV_spec, PEJ3EncodedRawScores.fromKVRawWords] using hSource
  have hPassAt : PEJ3PhysicalTwoPass.run n first.rawSource.cursor = some passes := by
    rw [hRaw, hPass]
  have hContinue : continuePass n first.firstPass = some passes :=
    (continuePass_eq n first.rawSource.cursor first.firstPass hFirst).trans hPassAt
  obtain ⟨refWeights, hRefRead, hRefWords, hRefMass⟩ :=
    readWeights_for_pass τ V q scale stored birth passes hPass
  have hWeightMap :
      (readActualWeights first.denominator.denominator b passes.difference.output).map
        ActualWeightRead.weights = some refWeights := by
    rw [hD]
    have hRead : PEJ3PhysicalSameGridHead.readWeights b grid.denominator passes.difference.output =
        some refWeights := hRefRead
    simpa only [List.append_nil, hRead] using
      readActualWeights_framed b grid.denominator [] passes.difference.output
  obtain ⟨weights, hWeights, hWeightsEq⟩ : ∃ r,
      readActualWeights first.denominator.denominator b passes.difference.output = some r ∧
      r.weights = refWeights := by
    cases hr : readActualWeights first.denominator.denominator b passes.difference.output with
    | none => simp [hr] at hWeightMap
    | some r =>
      exact ⟨r, rfl, Option.some.inj (by simpa only [hr, Option.map_some] using hWeightMap)⟩
  have hWords := (congrArg PEJ3PhysicalSameGridHead.WeightRead.words hWeightsEq).trans hRefWords
  have hMass : 0 < (weights.weights.words.map PEJ3BitSubtract.value).sum := by
    rw [hWeightsEq]
    exact hRefMass
  let gridZeros := List.replicate (J5.vectorBits d τ) ()
  let words := fun j => PEJ3WeightWords.word b (grid.shifted j) grid.denominator (6*b+2)
  have hList : weights.weights.words = List.ofFn words := by
    rw [hWords, PEJ3WeightWords.weightList_eq]
  let step : Fin d → Cursor → Option (LaneResult × Cursor) :=
    laneStep n k weights.weights.words first.denominator.commonBirth gridZeros
  have hLaneExists : ∀ i, ∃ lane, step i front = some (lane, endCache) ∧
      lane.readout = PEJ3ScoreInput.replayStored τ V q scale stored birth i := by
    intro i
    have hPos : 0 < ((List.ofFn words).map PEJ3BitSubtract.value).sum := hList ▸ hMass
    obtain ⟨lane, hLane, hEnd, hReadout⟩ :=
      runLane_matches i rows birth stored words grid.commonBirth gridZeros [] tail hRep
        (PEJ3ScoreInput.birth_le_common birth) hPos
    refine ⟨lane, ?_, hReadout.trans (readRows_reference τ V q scale stored birth i)⟩
    have hLaneApplied : runLane n k i
        ⟨[], cacheCells (List.ofFn rows) ++ Cell.endRows :: tail⟩ (List.ofFn words)
        (PEJ3ScoreInput.scoreGrid q scale stored birth).commonBirth gridZeros = some lane := hLane
    simp only [step, laneStep, hCommon, hList, front, records, suffix, hLaneApplied,
      bind, Option.bind, pure, hEnd, List.append_nil, endCache]
  choose lanes hLane hReadout using hLaneExists
  have hLanes : runLanes step d id first.cacheAfter =
      some (lanes, endCache, d*records.length) := by
    rw [hCache]
    exact runLanes_framed step lanes records suffix hLane d id
  let out : Result d := ⟨first, passes, weights, lanes, endCache, d*records.length,
    completeWork n b first passes weights lanes (d*records.length)⟩
  refine ⟨out, ?_, rfl, hPassAt, hWords, hMass, hCache.symm, rfl, funext hReadout⟩
  have hLanesApplied : runLanes
      (laneStep n k weights.weights.words first.denominator.commonBirth
        (List.replicate (J5.vectorBits d τ) ())) d id
      first.cacheAfter = some (lanes, endCache, d*records.length) := hLanes
  have hWeightApplied : readActualWeights first.denominator.denominator
      (J3.exponentialBits (n+1) τ V) passes.difference.output = some weights := hWeights
  simp only [continueHead, hContinue, hWeightApplied, hLanesApplied, bind, Option.bind, pure]; rfl

/-- The framed arithmetic entry produces an output at the existing J.3
rounding grid, with cache and weights from this same execution. -/
theorem run_framed {n k d : Nat} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat)
    (rows : Fin (n+1) → CacheRow k d) (num : Fin k → SignedWord)
    (queryDen : Fin k → List Bool) (scaleNum : SignedWord) (scaleDen : List Bool)
    (hRep : ∀ j, PEJ3CacheBirthWrite.Represents (rows j) (birth j) (stored j))
    (hNum : ∀ i, decodeSigned (num i) = (q i).num)
    (hQueryDen : ∀ i, PEJ3BitSubtract.value (queryDen i) = (q i).den)
    (hScaleNum : decodeSigned scaleNum = scale.num)
    (hScaleDen : PEJ3BitSubtract.value scaleDen = scale.den)
    (cacheTail numPast numTail factorPast factorTail scalePast scaleTail : List Cell) :
    let records := cacheCells (List.ofFn rows)
    let factors := encodeRows (PEJ3ScoreDenominatorFrame.denominatorWords scaleDen (List.ofFn queryDen))
    let grid := PEJ3ScoreInput.scoreGrid q scale stored birth
    let b := J3.exponentialBits (n+1) τ V
    ∃ out, run n k d τ V ⟨[], records ++ Cell.endRows :: cacheTail⟩
        ⟨numPast, encodeRows (List.ofFn num) ++ numTail⟩
        ⟨factorPast, factors ++ factorTail⟩ ⟨scalePast, encodeWord scaleNum ++ scaleTail⟩ = some out ∧
      out.cacheAfter = ⟨records.reverse, Cell.endRows :: cacheTail⟩ ∧
      out.cacheRewindMoves = d * records.length ∧
      out.weightRead.weights.words = PEJ3WeightWords.weightList b grid.denominator (6*b+2) grid.shifted ∧
      0 < (out.weightRead.weights.words.map PEJ3BitSubtract.value).sum ∧
      out.readout = PEJ3ScoreInput.replayStored τ V q scale stored birth := by
  dsimp only
  obtain ⟨first, hRun, hCache, _, hCommon, hD, hRaw, _, hFirst, _⟩ :=
    PEJ3KeyDotToFirstPass.run_framed q scale stored birth rows num queryDen scaleNum scaleDen
      hRep hNum hQueryDen hScaleNum hScaleDen [] cacheTail numPast numTail
      factorPast factorTail scalePast scaleTail
  simp only [List.append_nil] at hCache
  obtain ⟨out, hContinue, _, _, hWords, hMass, hEnd, hMoves, hReadout⟩ :=
    continue_framed τ V q scale stored birth rows cacheTail hRep first hCache hCommon hD hRaw hFirst
  refine ⟨out, ?_, hEnd.trans hCache, hMoves, hWords, hMass, hReadout⟩
  simp only [run, hRun, hContinue, bind, Option.bind]

/-- Use the established certified head step when the framed inputs are the
actual rounded cache and actual rational scaling of that step. -/
theorem readout_eq_certifiedHeadStep {n k d : Nat} (bits : Nat) (τ V : ℚ)
    (q : Fin k → ℚ) (past : Fin n → KV k d) (fresh : KV k d) (oldBirth : Fin n → Nat)
    (hold : ∀ j, PEJ3ScoreBits.OnKVGrid (oldBirth j) (past j)) (out : Result d)
    (hReadout : out.readout = (PEJ3ScoreInput.replayHeadStep bits τ V q past fresh oldBirth).2) :
    (I10.writeCache bits past fresh, out.readout) = J3.certifiedHeadStep bits τ V q past fresh := by
  rw [hReadout]
  exact PEJ3ScoreInput.replayHeadStep_eq bits τ V q past fresh oldBirth hold

/-- Reuse the cache cursor returned by the existing birth-record append,
with the entry rewind returned separately from the head work. -/
theorem runFromCacheEnd_framed {k d : Nat} (τ V : ℚ)
    (older : List (CacheRow k d)) (current : CacheRow k d)
    (tail : List Cell) (nums factors scaleNum : Cursor) :
    let cells := cacheCells (older ++ [current])
    let suffix := Cell.endRows :: tail
    runFromCacheEnd older.length k d τ V ⟨cells.reverse, suffix⟩ nums factors scaleNum =
      (run older.length k d τ V ⟨[], cells ++ suffix⟩ nums factors scaleNum).map (cells.length, ·) := by
  dsimp only
  rw [runFromCacheEnd, PEJ3KeyDotToFirstPass.runFromCacheEnd_framed]
  unfold run
  cases hRun : PEJ3KeyDotToFirstPass.run older.length k d
      ⟨[], cacheCells (older ++ [current]) ++ Cell.endRows :: tail⟩ nums factors scaleNum with
  | none => rfl
  | some first =>
    cases hContinue : continueHead older.length k d τ V first <;>
      simp [hContinue]

theorem appendAtEnd_completeHead {k d : Nat} (τ V : ℚ)
    (older : List (CacheRow k d)) (current : CacheRow k d)
    (tail : List Cell) (nums factors scaleNum : Cursor) :
    let cells := cacheCells (older ++ [current])
    let suffix := Cell.endRows :: tail.drop (PEJ3CacheValueProjection.encodeRecord current).length
    (do
      let appended ← PEJ3CacheBirthWrite.appendAtEnd current
        ⟨(cacheCells older).reverse, Cell.endRows :: tail⟩
      runFromCacheEnd older.length k d τ V appended.tape nums factors scaleNum) =
      (run older.length k d τ V ⟨[], cells ++ suffix⟩ nums factors scaleNum).map (cells.length, ·) := by
  have h := PEJ3CacheBirthWrite.appendAtEnd_framed current (cacheCells older).reverse tail
  simp only [← List.reverse_append, ← PEJ3CacheBirthWrite.cacheCells_append_row] at h
  simp only [h, bind, Option.bind, runFromCacheEnd_framed]

private def guardOld : CacheRow 0 2 :=
  ⟨1, Fin.elim0, ![(true, [true, true]), (false, [true, true])]⟩

private def guardCurrent : CacheRow 0 2 :=
  ⟨2, Fin.elim0, ![(true, [false]), (false, [true])]⟩

private def guardRecords := cacheCells [guardOld, guardCurrent]
private def guardFactors : Cursor := ⟨[], encodeWord (false, [true])⟩
private def guardScale : Cursor := ⟨[], encodeWord (false, [true])⟩
private def guardHead := run 1 0 2 16 1 ⟨[], guardRecords ++ [.endRows, .origin]⟩
  ⟨[], []⟩ guardFactors guardScale

-- Tied zero scores on mixed birth grids. The last value is zero on
-- lane 0 but contributes a full weight. That lane rounds -3/4 to -1.
#guard (guardHead.map fun out => decide (out.passes.selection.bestIndex = 1 ∧
  out.weightRead.weights.words = List.replicate 2 [false, false, false, false, false, true] ∧
  out.readout 0 = -1 ∧ out.readout 1 = 0)) = some true

#guard (guardHead.map fun out => decide (out.cacheAfter = ⟨guardRecords.reverse, [.endRows, .origin]⟩ ∧
  out.cacheRewindMoves = 2*guardRecords.length ∧
  (out.lanes 0).projection.scanned.source = out.cacheAfter ∧
  (out.lanes 1).projection.scanned.source = out.cacheAfter)) = some true

#guard (do
  let row : CacheRow 0 0 := ⟨0, Fin.elim0, Fin.elim0⟩
  let cached : Cursor := ⟨[], cacheCells [row] ++ [.endRows]⟩
  let out ← run 0 0 0 8 1 cached ⟨[], []⟩ guardFactors guardScale
  return decide (out.cacheRewindMoves = 0 ∧
    out.passes.selection.bestIndex = 0 ∧ out.passes.difference.rows.right = [Cell.endRows])) = some true

#guard (run 1 0 2 16 1 ⟨[], guardRecords⟩ ⟨[], []⟩ guardFactors guardScale).isNone

#print axioms continuePass_eq
#print axioms prepareWeightFrames_framed
#print axioms prepareWeightFrames_moves
#print axioms readActualWeights_receipt
#print axioms readActualWeights_framed
#print axioms readActualWeights_moves
#print axioms runLane_framed
#print axioms runLane_matches
#print axioms runLanes_framed
#print axioms readWeights_for_pass
#print axioms readRows_reference
#print axioms passTraffic_le
#print axioms continue_framed
#print axioms run_framed
#print axioms readout_eq_certifiedHeadStep
#print axioms runFromCacheEnd_framed
#print axioms appendAtEnd_completeHead

end CoconutDecember.PEJ3FramedCompleteHead
