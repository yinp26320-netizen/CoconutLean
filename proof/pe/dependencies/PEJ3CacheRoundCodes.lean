import PEJ3CacheBirthWrite
import PEJ3WeightBitCost

/-! J.3/J.5: the current key and value numerators at their birth grid.
Read the rational projection frames, run the signed bit divider, and
append the resulting canonical words to the actual held cache tape. -/
namespace CoconutDecember.PEJ3CacheRoundCodes

open PEJ3ScoreTape
open PEJ3BitSubtract (value)
open PEJ3BitDivision (signedWord divideGrid divideGrid_value gridScans)
open PEJ3SignedFloor (FloorRun nonzeroScan nonzeroScan_spec)
open PEJ3GridOperands (prepareVisits)
open PEJ3WeightBitCost (trimBits trimBitsMeter trimBitsScans trimBits_spec)
open PEJ3BirthValueTape (SignedWord decodeSigned)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3CacheBirthWrite (AppendResult appendAtEnd appendAtEnd_framed cacheCells_append_row Represents
  represents_roundKV_of_codes represents_writeCache)

structure RationalWord where
  numerator : SignedWord
  denominator : List Bool

def RationalWord.getValue (word : RationalWord) : ℚ :=
  (decodeSigned word.numerator : ℚ) / (value word.denominator : ℚ)

def encodeRational (word : RationalWord) : List Cell :=
  encodeWord word.numerator ++ encodeWord (false, word.denominator)

def CanonicalSigned (word : SignedWord) : Prop :=
  PEJ3BinaryWidths.Canonical word.2 ∧ (word.2 = [] → word.1 = false)

structure BitWork where
  denominatorScans : ℕ
  divisionScans : ℕ
  trimScans : ℕ
  deriving DecidableEq, Repr

def BitWork.add (first rest : BitWork) : BitWork :=
  ⟨first.denominatorScans + rest.denominatorScans, first.divisionScans + rest.divisionScans,
    first.trimScans + rest.trimScans⟩

/-- The grid markers are supplied once for the current row. The signed
divider supplies both the actual quotient bits and the Boolean meter. -/
def roundData (grid : List Unit) (word : RationalWord) : SignedWord × BitWork :=
  let quotient := divideGrid word.numerator.1 word.numerator.2 word.denominator grid []
  let (bits, trims) := trimBitsMeter quotient.magnitude
  ((quotient.negative && !bits.isEmpty, bits),
    ⟨word.denominator.length,
      prepareVisits word.numerator.2 word.denominator grid [] + quotient.scans, trims⟩)

private theorem canonicalized_value (negative : Bool) (bits : List Bool) :
    decodeSigned (negative && !(trimBits bits).isEmpty, trimBits bits) =
      signedWord negative bits := by
  have hv := (trimBits_spec bits).1
  cases h : trimBits bits with
  | nil =>
    have hz : value bits = 0 := by simpa only [h, value] using hv.symm
    simp [decodeSigned, signedWord, value, hz]
  | cons bit rest =>
    have hv' : value (bit :: rest) = value bits := by simpa only [h] using hv
    cases negative <;> simp [decodeSigned, signedWord, hv']

theorem roundData_correct (grid : List Unit) (input : RationalWord)
    (hden : 0 < value input.denominator) :
    decodeSigned (roundData grid input).1 = PEJ3BornWords.birthNum grid.length input.getValue ∧
      CanonicalSigned (roundData grid input).1 := by
  let quotient := divideGrid input.numerator.1 input.numerator.2 input.denominator grid []
  change decodeSigned (quotient.negative && !(trimBits quotient.magnitude).isEmpty,
    trimBits quotient.magnitude) = _ ∧
    CanonicalSigned (quotient.negative && !(trimBits quotient.magnitude).isEmpty,
      trimBits quotient.magnitude)
  constructor
  · rw [canonicalized_value]
    change quotient.value = _
    simpa [quotient, RationalWord.getValue, PEJ3BornWords.birthNum, decodeSigned, mul_div_assoc] using
      divideGrid_value input.numerator.1 input.numerator.2 input.denominator grid [] hden
  · refine ⟨(trimBits_spec quotient.magnitude).2.1, ?_⟩
    intro h
    change trimBits quotient.magnitude = [] at h
    simp [h]

theorem roundData_work (grid : List Unit) (input : RationalWord) :
    (roundData grid input).2 =
      ⟨input.denominator.length,
        gridScans input.numerator.1 input.numerator.2 input.denominator grid [],
        (divideGrid input.numerator.1 input.numerator.2 input.denominator grid []).magnitude.length⟩ := by
  simpa only [roundData, gridScans, trimBitsScans] using
    congrArg (BitWork.mk input.denominator.length
      (gridScans input.numerator.1 input.numerator.2 input.denominator grid []))
      (trimBits_spec
        (divideGrid input.numerator.1 input.numerator.2 input.denominator grid []).magnitude).2.2.2

structure Reading where
  word : SignedWord
  source : Cursor
  moves : ℕ
  work : BitWork
  deriving DecidableEq, Repr

/-- The numerator and denominator are read as two adjacent framed
words. The denominator must have a nonnegative sign and a nonzero bit. -/
def roundWord (grid : List Unit) (source : Cursor) : Option Reading := do
  let (num, next, numMoves) ← readWord source
  let (den, after, denMoves) ← readWord next
  match den.1, (nonzeroScan den.2).1 with
  | false, true =>
    let (word, work) := roundData grid ⟨num, den.2⟩
    return ⟨word, after, numMoves + denMoves, work⟩
  | _, _ => none

theorem roundWord_framed (grid : List Unit) (word : RationalWord)
    (hden : 0 < value word.denominator) (past tail : List Cell) :
    let frame := encodeRational word
    let rounded := roundData grid word
    roundWord grid ⟨past, frame ++ tail⟩ =
      some ⟨rounded.1, ⟨frame.reverse ++ past, tail⟩, frame.length, rounded.2⟩ := by
  have hpos := (nonzeroScan_spec word.denominator).1.mpr hden
  simp [roundWord, encodeRational, List.append_assoc, readWord_frame, hpos,
    List.reverse_append]


def wordCells {n : ℕ} (words : Fin n → RationalWord) : List Cell :=
  (List.ofFn words).flatMap encodeRational

def wordsWork {n : ℕ} (grid : List Unit) (words : Fin n → RationalWord) : BitWork :=
  (List.ofFn words).foldr (fun word rest => (roundData grid word).2.add rest) ⟨0, 0, 0⟩

structure LaneReading (n : ℕ) where
  words : Fin n → SignedWord
  source : Cursor
  moves : ℕ
  work : BitWork

/-- Recursion follows the supplied dimension and advances the actual
cursor, retaining precisely the words it generated in their lane order. -/
def roundLanes (grid : List Unit) : (n : ℕ) → Cursor → Option (LaneReading n)
  | 0, source => some ⟨Fin.elim0, source, 0, ⟨0, 0, 0⟩⟩
  | n + 1, source => do
    let next ← roundWord grid source
    let later ← roundLanes grid n next.source
    return ⟨Fin.cons next.word later.words, later.source, next.moves + later.moves,
      next.work.add later.work⟩

theorem roundLanes_framed (grid : List Unit) {n : ℕ} (words : Fin n → RationalWord)
    (hden : ∀ i, 0 < value (words i).denominator) (past tail : List Cell) :
    let frames := wordCells words
    roundLanes grid n ⟨past, frames ++ tail⟩ =
      some ⟨fun i => (roundData grid (words i)).1,
        ⟨frames.reverse ++ past, tail⟩, frames.length, wordsWork grid words⟩ := by
  induction n generalizing past with
  | zero =>
    have hempty : (Fin.elim0 : Fin 0 → SignedWord) = fun i => (roundData grid (words i)).1 :=
      funext fun i => Fin.elim0 i
    simp [roundLanes, wordCells, wordsWork, hempty]
  | succ n ih =>
    let rest : Fin n → RationalWord := fun i => words i.succ
    have hf : wordCells words = encodeRational (words 0) ++ wordCells rest := by
      simp [wordCells, List.ofFn_succ, rest]
    have hw : wordsWork grid words =
        (roundData grid (words 0)).2.add (wordsWork grid rest) := by
      simp [wordsWork, List.ofFn_succ, rest]
    have hc : Fin.cons (α := fun _ => SignedWord) (roundData grid (words 0)).1
        (fun i => (roundData grid (rest i)).1) = fun i => (roundData grid (words i)).1 := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    simp only [hf, List.append_assoc, roundLanes, roundWord_framed _ _ (hden 0),
      bind, Option.bind]
    rw [ih rest (fun i => hden i.succ)]
    simp [hc, hw, List.reverse_append, List.append_assoc]

structure RowReading (keyDim valueDim : ℕ) where
  row : CacheRow keyDim valueDim
  source : Cursor
  moves : ℕ
  work : BitWork

/-- Check the source's row terminator without moving past it. -/
def RowReading.cellReads {keyDim valueDim : ℕ} (out : RowReading keyDim valueDim) : ℕ :=
  out.moves + 1

def roundRow (grid : List Unit) (keyDim valueDim : ℕ) (source : Cursor) :
    Option (RowReading keyDim valueDim) := do
  let k ← roundLanes grid keyDim source
  let v ← roundLanes grid valueDim k.source
  match v.source.right with
  | .endRows :: _ =>
    return ⟨⟨grid.length, k.words, v.words⟩, v.source, k.moves + v.moves, k.work.add v.work⟩
  | _ => none

def roundedRow {keyDim valueDim : ℕ} (grid : List Unit)
    (keys : Fin keyDim → RationalWord) (values : Fin valueDim → RationalWord) : CacheRow keyDim valueDim :=
  ⟨grid.length, fun i => (roundData grid (keys i)).1, fun i => (roundData grid (values i)).1⟩

theorem roundRow_framed {keyDim valueDim : ℕ} (grid : List Unit)
    (keys : Fin keyDim → RationalWord) (values : Fin valueDim → RationalWord)
    (hk : ∀ i, 0 < value (keys i).denominator) (hv : ∀ i, 0 < value (values i).denominator)
    (past tail : List Cell) :
    let frames := wordCells keys ++ wordCells values
    roundRow grid keyDim valueDim ⟨past, frames ++ Cell.endRows :: tail⟩ =
      some ⟨roundedRow grid keys values, ⟨frames.reverse ++ past, Cell.endRows :: tail⟩,
        frames.length, (wordsWork grid keys).add (wordsWork grid values)⟩ := by
  simp [roundRow, roundedRow, List.append_assoc, List.reverse_append, roundLanes_framed _ _ hk,
    roundLanes_framed _ _ hv]

structure RoundAppend (keyDim valueDim : ℕ) where
  readback : RowReading keyDim valueDim
  appended : AppendResult

/-- Append the actual row just produced from the supplied rational
frames. Both cursors remain available to the caller. -/
def roundAndAppend (grid : List Unit) (keyDim valueDim : ℕ) (source cache : Cursor) :
    Option (RoundAppend keyDim valueDim) := do
  let readback ← roundRow grid keyDim valueDim source
  let appended ← appendAtEnd readback.row cache
  return ⟨readback, appended⟩

theorem roundAndAppend_writeCache {n keyDim valueDim : ℕ} (grid : List Unit)
    (keys : Fin keyDim → RationalWord) (values : Fin valueDim → RationalWord)
    (hk : ∀ i, 0 < value (keys i).denominator) (hv : ∀ i, 0 < value (values i).denominator)
    (older : Fin n → CacheRow keyDim valueDim) (birth : Fin n → ℕ)
    (past : Fin n → I10.KV keyDim valueDim) (fresh : I10.KV keyDim valueDim)
    (hkey : ∀ i, (keys i).getValue = fresh.key i) (hvalue : ∀ i, (values i).getValue = fresh.value i)
    (hold : ∀ j, Represents (older j) (birth j) (past j))
    (sourcePast sourceTail cacheTail : List Cell) :
    let row := roundedRow grid keys values
    let frames := wordCells keys ++ wordCells values
    let stored := I10.writeCache grid.length past fresh
    ∃ out, roundAndAppend grid keyDim valueDim ⟨sourcePast, frames ++ Cell.endRows :: sourceTail⟩
        ⟨(cacheCells (List.ofFn older)).reverse, Cell.endRows :: cacheTail⟩ = some out ∧
      out.readback.row = row ∧
      out.readback.source = ⟨frames.reverse ++ sourcePast, Cell.endRows :: sourceTail⟩ ∧
      out.readback.cellReads = frames.length + 1 ∧
      out.readback.work = (wordsWork grid keys).add (wordsWork grid values) ∧
      out.appended.tape = ⟨(cacheCells (List.ofFn older ++ [row])).reverse,
        Cell.endRows :: cacheTail.drop (encodeRecord row).length⟩ ∧
      out.appended.writes = (encodeRecord row).length + 1 ∧
      (∀ i, CanonicalSigned (out.readback.row.keys i)) ∧
      (∀ i, CanonicalSigned (out.readback.row.values i)) ∧
      ∀ j, Represents
        ((Fin.snoc (α := fun _ => CacheRow keyDim valueDim) older out.readback.row) j)
        (PEJ3BornWords.writeBirths grid.length birth j) (stored j) := by
  dsimp only
  have hnew : Represents (roundedRow grid keys values) grid.length (I10.roundKV grid.length fresh) :=
    represents_roundKV_of_codes _ _ _ rfl
      (fun i => (roundData_correct grid (keys i) (hk i)).1.trans
        (congrArg (PEJ3BornWords.birthNum grid.length) (hkey i)))
      (fun i => (roundData_correct grid (values i) (hv i)).1.trans
        (congrArg (PEJ3BornWords.birthNum grid.length) (hvalue i)))
  have ha := appendAtEnd_framed (roundedRow grid keys values) (cacheCells (List.ofFn older)).reverse cacheTail
  simp only [← List.reverse_append, ← cacheCells_append_row] at ha
  simp only [roundAndAppend, roundRow_framed grid keys values hk hv, bind, Option.bind, ha]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact fun i => (roundData_correct grid (keys i) (hk i)).2
  · exact fun i => (roundData_correct grid (values i) (hv i)).2
  · exact represents_writeCache older _ birth grid.length past fresh hold hnew


private def testWord (bits : ℕ) (numerator : SignedWord) (denominator : List Bool) :
    Option SignedWord :=
  (roundWord (List.replicate bits ()) ⟨[], encodeRational ⟨numerator, denominator⟩ ++ [.endRows]⟩).map
    Reading.word

-- Non-grid signs differ at the same grid, and zero has one canonical word.
#guard testWord 1 (false, [true]) [true, true] = some (false, [])
#guard testWord 1 (true, [true]) [true, true] = some (true, [true])
#guard testWord 1 (true, [true, true]) [false, true] = some (true, [true, true])
#guard testWord 0 (true, [true, true]) [false, true] = some (true, [false, true])
#guard testWord 3 (true, [false, false]) [true] = some (false, [])
#guard (testWord 1 (false, [true]) [false, false]).isNone
#guard (roundWord [()] ⟨[], encodeWord (false, [true]) ++ encodeWord (true, [true])⟩).isNone

private def testKeys : Fin 1 → RationalWord := ![⟨(true, [true]), [true, true]⟩]
private def testValues : Fin 2 → RationalWord :=
  ![⟨(false, [true]), [true, true]⟩, ⟨(true, [true, true]), [false, true]⟩]

private def testSource : Cursor :=
  ⟨[.origin], wordCells testKeys ++ wordCells testValues ++ [.endRows, .origin]⟩

private def testCache : Cursor :=
  ⟨[], .endRows :: (List.replicate 11 Cell.origin ++ [Cell.sign false])⟩

private def actualRow : Option (RoundAppend 1 2) :=
  roundAndAppend [()] 1 2 testSource testCache

private def testStored : Fin 1 → I10.KV 1 2 :=
  I10.writeCache 1 (Fin.elim0 : Fin 0 → I10.KV 1 2) ⟨![-1/3], ![1/3, -3/2]⟩

private def testReadback (lane : Fin 2) : Option (List ℚ) := do
  let out ← actualRow
  let front := (PEJ3SourceLayoutCost.rewindToFront out.appended.tape).1
  let projected ← PEJ3CacheValueProjection.projectValueLane 1 lane 0 front [] []
  let normalized ← PEJ3BirthValueTape.normalizeAndRead 1 [[true]]
    projected.birthInput projected.valueInput []
  return normalized.rows.map fun row => row.valueAt 1

-- The two framed rational inputs for each coordinate were read once.
-- The row the divider produced is on the actual cache and the stale tail survives.
#guard (actualRow.map fun out =>
  out.readback.cellReads == 23 && out.readback.moves == 22 &&
  out.readback.work.denominatorScans == 6 && out.appended.writes == 12 &&
  decide (out.readback.source.right = [Cell.endRows, Cell.origin]) &&
  decide (out.appended.tape.right = [Cell.endRows, Cell.sign false]) &&
  decide (out.appended.tape.left.reverse = encodeRecord out.readback.row) &&
  decide ((PEJ3CacheBirthWrite.decodeAt 1 (out.readback.row.keys 0)) = (testStored 0).key 0)) =
  some true

#guard testReadback (0 : Fin 2) = some [((testStored 0).value 0)]
#guard testReadback (1 : Fin 2) = some [((testStored 0).value 1)]
#guard (roundAndAppend [()] 1 2 ⟨[], wordCells testKeys ++ wordCells testValues⟩ testCache).isNone

#print axioms roundData_correct
#print axioms roundData_work
#print axioms roundWord_framed
#print axioms roundLanes_framed
#print axioms roundRow_framed
#print axioms roundAndAppend_writeCache

end CoconutDecember.PEJ3CacheRoundCodes
