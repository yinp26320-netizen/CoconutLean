import PEJ3BirthValueTape
import PEJ3FrameCopy

/-! J.3/J.5: project a coordinate and its birth precision out of the actual
frozen record tape. Each row contains a unary birth entry followed by the
fixed number of key and value frames. Frame widths are read from the tape. -/
namespace CoconutDecember.PEJ3CacheValueProjection

open PEJ3ScoreTape PEJ3TapeWrite
open PEJ3FrameCopy (copyFrame copyFrame_spec)
open PEJ3SourceLayoutCost (rewindToFront rewindToFront_spec)
open PEJ3BirthValueTape (SignedWord BirthWord encodeBirth birthCells valueCells)

structure CacheRow (keyDim valueDim : ℕ) where
  birth : ℕ
  keys : Fin keyDim → SignedWord
  values : Fin valueDim → SignedWord

def encodeRecord {keyDim valueDim : ℕ} (row : CacheRow keyDim valueDim) : List Cell :=
  encodeBirth row.birth ++ encodeRows (List.ofFn row.keys) ++ encodeRows (List.ofFn row.values)

def cacheCells {keyDim valueDim : ℕ} (rows : List (CacheRow keyDim valueDim)) : List Cell :=
  rows.flatMap encodeRecord

def laneWords {keyDim valueDim : ℕ} (lane : Fin valueDim)
    (rows : List (CacheRow keyDim valueDim)) : List BirthWord :=
  rows.map fun row => (row.birth, row.values lane)

private def copyBirthFrom (past : List Cell) (target : Cursor) :
    List Cell → Option (Cursor × Cursor × ℕ)
  | .stop :: rest => some (⟨.stop :: past, rest⟩, writeRight .stop target, 1)
  | .bit true :: rest => do
    let (source, target, moves) ←
      copyBirthFrom (.bit true :: past) (writeRight (.bit true) target) rest
    return (source, target, moves + 1)
  | _ => none

/-- Copy a unary entry to a separate tape, keeping both heads adjacent.
The terminating stop contributes one read, one write and two moves. -/
def copyBirthEntry (source target : Cursor) : Option (Cursor × Cursor × ℕ) :=
  copyBirthFrom source.left target source.right

private theorem copyBirthFrom_framed (birth : ℕ) (past tail targetPast targetTail : List Cell) :
    copyBirthFrom past ⟨targetPast, targetTail⟩ (encodeBirth birth ++ tail) =
      some (⟨(encodeBirth birth).reverse ++ past, tail⟩,
        ⟨(encodeBirth birth).reverse ++ targetPast, targetTail.drop (birth + 1)⟩, birth + 1) := by
  induction birth generalizing past targetPast targetTail with
  | zero =>
    simp [encodeBirth, copyBirthFrom, writeRight_spec]
  | succ birth ih =>
    change copyBirthFrom past ⟨targetPast, targetTail⟩
        (.bit true :: (encodeBirth birth ++ tail)) = _
    simp only [copyBirthFrom, writeRight_spec, ih, bind, Option.bind]
    simp [encodeBirth, List.replicate_succ,
      List.reverse_cons, List.append_assoc, Nat.add_comm]

theorem copyBirthEntry_framed (birth : ℕ) (past tail targetPast targetTail : List Cell) :
    copyBirthEntry ⟨past, encodeBirth birth ++ tail⟩ ⟨targetPast, targetTail⟩ =
      some (⟨(encodeBirth birth).reverse ++ past, tail⟩,
        ⟨(encodeBirth birth).reverse ++ targetPast, targetTail.drop (birth + 1)⟩, birth + 1) :=
  copyBirthFrom_framed birth past tail targetPast targetTail

/-- Skip exactly the stated number of complete sign/magnitude frames.
Each advance follows the actual stop found by the existing frame reader. -/
def skipFrames : ℕ → Cursor → Option (Cursor × ℕ)
  | 0, source => some (source, 0)
  | remaining + 1, source => do
    let (_, source, moves) ← readWord source
    let (source, restMoves) ← skipFrames remaining source
    return (source, moves + restMoves)

theorem skipFrames_framed (words : List SignedWord) (past tail : List Cell) :
    skipFrames words.length ⟨past, encodeRows words ++ tail⟩ =
      some (⟨(encodeRows words).reverse ++ past, tail⟩, (encodeRows words).length) := by
  induction words generalizing past with
  | nil => rfl
  | cons word words ih =>
    simp only [List.length_cons, encodeRows_cons, List.append_assoc, skipFrames, readWord_frame,
      bind, Option.bind, ih]
    simp [List.reverse_append, List.append_assoc]

structure ScanResult where
  source : Cursor
  births : Cursor
  values : Cursor
  sourceMoves : ℕ
  birthWrites : ℕ
  valueWrites : ℕ
  deriving DecidableEq, Repr

def scanRecord (keyDim : ℕ) {valueDim : ℕ} (lane : Fin valueDim) (source births values : Cursor) :
    Option ScanResult := do
  let (source, births, birthMoves) ← copyBirthEntry source births
  let (source, prefixMoves) ← skipFrames (keyDim + lane.val) source
  let (source, values, wordMoves) ← copyFrame source values
  let (source, suffixMoves) ← skipFrames (valueDim - (lane.val + 1)) source
  return ⟨source, births, values, birthMoves + prefixMoves + wordMoves + suffixMoves,
    birthMoves, wordMoves⟩

private theorem encodeRecord_split {keyDim valueDim : ℕ} (row : CacheRow keyDim valueDim)
    (lane : Fin valueDim) :
    let words := List.ofFn row.values
    let before := List.ofFn row.keys ++ words.take lane.val
    let after := words.drop (lane.val + 1)
    encodeRecord row =
      encodeBirth row.birth ++ encodeRows before ++ encodeWord (row.values lane) ++ encodeRows after := by
  dsimp only
  have hc : (List.ofFn row.values)[lane.val]? = some (row.values lane) := by
    rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  have hs := List.drop_eq_getElem?_toList_append (l := List.ofFn row.values) (i := lane.val)
  rw [hc] at hs
  have hsplit : List.ofFn row.values =
      (List.ofFn row.values).take lane.val ++ row.values lane :: (List.ofFn row.values).drop (lane.val + 1) := by
    conv_lhs => rw [← List.take_append_drop lane.val (List.ofFn row.values), hs]
    rfl
  conv_lhs => rw [encodeRecord, hsplit]
  simp [encodeRows, List.flatMap_append, List.append_assoc]

theorem scanRecord_framed {keyDim valueDim : ℕ} (row : CacheRow keyDim valueDim)
    (lane : Fin valueDim) (past tail birthPast birthTail valuePast valueTail : List Cell) :
    let inFrame := encodeRecord row
    let birthFrame := encodeBirth row.birth
    let valueFrame := encodeWord (row.values lane)
    scanRecord keyDim lane ⟨past, inFrame ++ tail⟩ ⟨birthPast, birthTail⟩ ⟨valuePast, valueTail⟩ =
      some ⟨⟨inFrame.reverse ++ past, tail⟩,
        ⟨birthFrame.reverse ++ birthPast, birthTail.drop birthFrame.length⟩,
        ⟨valueFrame.reverse ++ valuePast, valueTail.drop valueFrame.length⟩,
        inFrame.length, birthFrame.length, valueFrame.length⟩ := by
  let leftFrames := List.ofFn row.keys ++ (List.ofFn row.values).take lane.val
  let rightFrames := (List.ofFn row.values).drop (lane.val + 1)
  have hsplit : encodeRecord row =
      encodeBirth row.birth ++ encodeRows leftFrames ++ encodeWord (row.values lane) ++ encodeRows rightFrames :=
    encodeRecord_split row lane
  have hp : leftFrames.length = keyDim + lane.val := by
    simp [leftFrames]
  have hs : rightFrames.length = valueDim - (lane.val + 1) := by simp [rightFrames]
  dsimp only
  simp only [hsplit, List.append_assoc, scanRecord, copyBirthEntry_framed,
    ← hp, ← hs, skipFrames_framed, copyFrame_spec, bind, Option.bind]
  simp [encodeBirth, List.reverse_append, List.append_assoc, Nat.add_assoc]
  omega


def scanRecords (keyDim : ℕ) {valueDim : ℕ} (lane : Fin valueDim) :
    ℕ → Cursor → Cursor → Cursor → Option ScanResult
  | 0, source, births, values =>
    match source.right with
    | .endRows :: _ => some ⟨source, writeRight .endRows births, writeRight .endRows values, 0, 1, 1⟩
    | _ => none
  | count + 1, source, births, values => do
    let row ← scanRecord keyDim lane source births values
    let rest ← scanRecords keyDim lane count row.source row.births row.values
    return { rest with
      sourceMoves := row.sourceMoves + rest.sourceMoves
      birthWrites := row.birthWrites + rest.birthWrites
      valueWrites := row.valueWrites + rest.valueWrites }

theorem scanRecords_framed {keyDim valueDim : ℕ} (lane : Fin valueDim)
    (rows : List (CacheRow keyDim valueDim)) (past tail birthPast birthTail valuePast valueTail : List Cell) :
    let projected := laneWords lane rows
    let births := birthCells projected ++ [Cell.endRows]
    let values := valueCells projected ++ [Cell.endRows]
    scanRecords keyDim lane rows.length ⟨past, cacheCells rows ++ Cell.endRows :: tail⟩
      ⟨birthPast, birthTail⟩ ⟨valuePast, valueTail⟩ =
      some ⟨⟨(cacheCells rows).reverse ++ past, Cell.endRows :: tail⟩,
        ⟨births.reverse ++ birthPast, birthTail.drop births.length⟩,
        ⟨values.reverse ++ valuePast, valueTail.drop values.length⟩,
        (cacheCells rows).length, births.length, values.length⟩ := by
  induction rows generalizing past birthPast birthTail valuePast valueTail with
  | nil =>
    simp [laneWords, cacheCells, birthCells, valueCells, encodeRows, scanRecords, writeRight_spec]
  | cons row rows ih =>
    simp only [laneWords, cacheCells, birthCells, valueCells] at ih
    simp only [laneWords, cacheCells, birthCells, valueCells, List.length_cons, List.map_cons,
      List.flatMap_cons, Function.comp_apply, encodeRows_cons, List.append_assoc,
      scanRecords, scanRecord_framed, bind, Option.bind]
    rw [ih]
    simp [List.reverse_append, List.append_assoc, List.drop_drop]

structure Projection where
  scanned : ScanResult
  birthInput : Cursor
  valueInput : Cursor
  birthRewindMoves : ℕ
  valueRewindMoves : ℕ
  deriving DecidableEq, Repr

/-- The final source marker is inspected without moving the source head.
Rewind operations move the destination heads without decoding any fields. -/
def Projection.cellReads (out : Projection) : ℕ := out.scanned.sourceMoves + 1

def Projection.cellWrites (out : Projection) : ℕ :=
  out.scanned.birthWrites + out.scanned.valueWrites

def Projection.headMoves (out : Projection) : ℕ :=
  out.scanned.sourceMoves + out.cellWrites + out.birthRewindMoves + out.valueRewindMoves

/-- Read the complete prefix for this position, including the current row.
Start both independent destinations at their respective left edges. -/
def projectValueLane (keyDim : ℕ) {valueDim : ℕ} (lane : Fin valueDim)
    (olderCount : ℕ) (source : Cursor) (birthTail valueTail : List Cell) : Option Projection := do
  let out ← scanRecords keyDim lane (olderCount + 1) source ⟨[], birthTail⟩ ⟨[], valueTail⟩
  let (birthInput, birthMoves) := rewindToFront out.births
  let (valueInput, valueMoves) := rewindToFront out.values
  return ⟨out, birthInput, valueInput, birthMoves, valueMoves⟩

/-- The two read-ready cursors are the outputs of the same scan. Arbitrary
unwritten destination suffixes and the input's physical tail are preserved. -/
theorem projectValueLane_framed {keyDim valueDim : ℕ} (lane : Fin valueDim)
    (older : List (CacheRow keyDim valueDim)) (current : CacheRow keyDim valueDim)
    (past tail birthTail valueTail : List Cell) :
    let rows := older ++ [current]
    let input := cacheCells rows
    let projected := laneWords lane rows
    let births := birthCells projected ++ [Cell.endRows]
    let values := valueCells projected ++ [Cell.endRows]
    ∃ out, projectValueLane keyDim lane older.length ⟨past, input ++ Cell.endRows :: tail⟩
        birthTail valueTail = some out ∧
      out.scanned.source = ⟨input.reverse ++ past, Cell.endRows :: tail⟩ ∧
      out.birthInput = ⟨[], births ++ birthTail.drop births.length⟩ ∧
      out.valueInput = ⟨[], values ++ valueTail.drop values.length⟩ ∧
      out.cellReads = input.length + 1 ∧
      out.scanned.birthWrites = births.length ∧ out.scanned.valueWrites = values.length ∧
      out.birthRewindMoves = births.length ∧ out.valueRewindMoves = values.length ∧
      out.cellWrites = births.length + values.length ∧
      out.headMoves = input.length + 2 * (births.length + values.length) := by
  dsimp only
  have hscan := scanRecords_framed lane (older ++ [current]) past tail [] birthTail [] valueTail
  simp only [List.length_append, List.length_singleton, List.append_nil] at hscan
  simp only [projectValueLane, hscan, bind, Option.bind, rewindToFront_spec,
    List.reverse_reverse, List.length_reverse]
  refine ⟨_, rfl, ?_⟩
  simp [Projection.cellReads, Projection.cellWrites, Projection.headMoves]
  omega

/-- The committed current row supplies the last raw value and the last
birth item in the same projected order. -/
theorem laneWords_append_current {keyDim valueDim : ℕ} (lane : Fin valueDim)
    (older : List (CacheRow keyDim valueDim)) (current : CacheRow keyDim valueDim) :
    laneWords lane (older ++ [current]) = laneWords lane older ++ [(current.birth, current.values lane)] := by
  simp [laneWords]

/-- Run the existing normalization on the two actual read-ready outputs.
It receives the original sign and magnitude for this lane of every row,
in particular the inclusive current row, and the caller's shared weights. -/
theorem normalizeProjectedLane_framed {keyDim valueDim : ℕ} (lane : Fin valueDim)
    (older : List (CacheRow keyDim valueDim)) (current : CacheRow keyDim valueDim)
    (common : ℕ) (weights : List (List Bool)) (hw : weights.length = older.length + 1)
    (hbirth : ∀ row ∈ older ++ [current], row.birth ≤ common)
    (past tail birthTail valueTail normalizedTail : List Cell) :
    let rows := older ++ [current]
    let projected := laneWords lane rows
    ∃ out normalized,
      projectValueLane keyDim lane older.length ⟨past, cacheCells rows ++ Cell.endRows :: tail⟩
        birthTail valueTail = some out ∧
      PEJ3BirthValueTape.normalizeAndRead common weights out.birthInput out.valueInput normalizedTail =
        some normalized ∧
      normalized.rows = weights.zipWith PEJ3BirthValueTape.toFactorRow
        (PEJ3BirthValueTape.paddedWords common projected) := by
  dsimp only
  let projected := laneWords lane (older ++ [current])
  obtain ⟨out, hproject, _, hb, hv, _⟩ :=
    projectValueLane_framed lane older current past tail birthTail valueTail
  have hl : weights.length = projected.length := by simp [projected, laneWords, hw]
  have hp : ∀ word ∈ projected, word.1 ≤ common := by
    intro word hm
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hm
    exact hbirth row hr
  obtain ⟨_, _, hread⟩ := PEJ3BirthValueTape.normalizeAndRead_framed common weights projected hl hp
    [] [] (birthTail.drop (birthCells projected ++ [Cell.endRows]).length)
    (valueTail.drop (valueCells projected ++ [Cell.endRows]).length) normalizedTail
  simp only [List.append_assoc, List.singleton_append] at hb hv
  rw [← hb, ← hv] at hread
  exact ⟨out, _, hproject, hread, rfl⟩


private def sampleOlder : CacheRow 1 2 :=
  ⟨1, ![(false, [true])], ![(true, [false, false]), (true, [true, true])]⟩

private def sampleCurrent : CacheRow 1 2 :=
  ⟨3, ![(true, [])], ![(false, []), (false, [true, false, true])]⟩

private def sampleSource : Cursor :=
  ⟨[.stop], cacheCells [sampleOlder, sampleCurrent] ++ [.endRows, .origin]⟩

-- The first lane preserves both raw zero signs and their different widths.
-- The source's next cell and both stale destination tails remain in place.
#guard ((projectValueLane 1 (0 : Fin 2) 1 sampleSource
  (List.replicate 7 Cell.origin ++ [Cell.sign false])
  (List.replicate 7 Cell.origin ++ [Cell.sign true])).map fun out =>
  decide (out.birthInput.right =
    [Cell.bit true, .stop, .bit true, .bit true, .bit true, .stop, .endRows, .sign false]) &&
  decide (out.valueInput.right =
    [Cell.sign true, .bit false, .bit false, .stop, .sign false, .stop, .endRows, .sign true]) &&
  decide (out.scanned.source.right = [Cell.endRows, .origin]) &&
  out.cellReads == 27 && out.cellWrites == 14 && out.headMoves == 54) = some true

-- The final lane skips the first value in each record and uses the new
-- current value in the very same execution of the existing normalizer.
#guard ((projectValueLane 1 (1 : Fin 2) 1 sampleSource [] []).bind fun projected =>
  (PEJ3BirthValueTape.normalizeAndRead 3 [[true], [true, true]]
    projected.birthInput projected.valueInput []).map fun out =>
      out.rows.map fun row => (row.weightValue, row.valueAt 3)) =
  some [(1, (-3 : ℚ) / 2), (3, (5 : ℚ) / 8)]

#guard ((projectValueLane 0 (0 : Fin 1) 0 ⟨[], [.stop, .sign true, .stop, .endRows]⟩ []
  []).map fun out => (out.cellReads, out.cellWrites, out.headMoves)) = some (4, 5, 13)

-- Birth grammar, the skipped key, and the skipped suffix must all be valid.
#guard (projectValueLane 1 (0 : Fin 2) 0 ⟨[], [.bit false, .stop, .endRows]⟩ [] []).isNone
#guard (projectValueLane 1 (0 : Fin 2) 0 ⟨[], [.stop, .bit true, .endRows]⟩ [] []).isNone
#guard (projectValueLane 1 (0 : Fin 2) 0
  ⟨[], [.stop, .sign false, .stop, .sign true, .stop, .endRows]⟩ [] []).isNone

-- The position is inclusive and the source prefix requires a terminator.
#guard (projectValueLane 1 (1 : Fin 2) 1 ⟨[], cacheCells [sampleOlder, sampleCurrent]⟩ [] []).isNone
#guard (projectValueLane 1 (1 : Fin 2) 0 sampleSource [] []).isNone

#print axioms copyBirthEntry_framed
#print axioms skipFrames_framed
#print axioms scanRecord_framed
#print axioms scanRecords_framed
#print axioms projectValueLane_framed
#print axioms laneWords_append_current
#print axioms normalizeProjectedLane_framed

end CoconutDecember.PEJ3CacheValueProjection
