import PEJ3BornWords
import PEJ3BitAccumulation
import PEJ3SourceLayoutCost
import PEJ3TapeWrite

/-! J.3/J.5: read signed values at their own birth precisions and put their
magnitudes on a common dyadic grid before passing them to the bit accumulator. -/
namespace CoconutDecember.PEJ3BirthValueTape

open PEJ3ScoreTape PEJ3TapeWrite PEJ3BitLift
open PEJ3SourceLayoutCost (rewindToFront rewindToFront_spec)

abbrev SignedWord := Bool × List Bool
abbrev BirthWord := ℕ × SignedWord

/-- One unary precision entry on a separate tape, followed by the row stop.
The precision tape and the signed-value tape have the same row order. -/
def encodeBirth (birth : ℕ) : List Cell :=
  List.replicate birth (.bit true) ++ [.stop]

/-- Decrement the remaining padding once per actual birth marker. Reading
the stop returns the padding count, the advanced head, and the moves used.
An entry exceeding the common precision fails instead of truncating. -/
def readBirth : ℕ → Cursor → Option (ℕ × Cursor × ℕ)
  | remaining, ⟨past, .stop :: rest⟩ => some (remaining, ⟨.stop :: past, rest⟩, 1)
  | remaining + 1, ⟨past, .bit true :: rest⟩ => do
    let (gap, next, moves) ← readBirth remaining ⟨.bit true :: past, rest⟩
    return (gap, next, moves + 1)
  | _, _ => none

theorem readBirth_framed {common birth : ℕ} (h : birth ≤ common) (past rest : List Cell) :
    readBirth common ⟨past, encodeBirth birth ++ rest⟩ =
      some (common - birth, ⟨(encodeBirth birth).reverse ++ past, rest⟩, birth + 1) := by
  induction birth generalizing common past with
  | zero => simp [encodeBirth, readBirth]
  | succ birth ih =>
    cases common with
    | zero => omega
    | succ common =>
      have hb : birth ≤ common := Nat.le_of_succ_le_succ h
      change readBirth (common + 1) ⟨past, .bit true :: (encodeBirth birth ++ rest)⟩ = _
      rw [readBirth, ih hb (.bit true :: past)]
      simp [encodeBirth, List.replicate_succ, List.reverse_cons, List.append_assoc]

/-- The magnitude is little-endian. The new zeros are the low bits;
the sign and every original bit are retained, including signed zero. -/
def padWord (gap : ℕ) (word : SignedWord) : SignedWord :=
  (word.1, List.replicate gap false ++ word.2)

def birthCells (rows : List BirthWord) : List Cell :=
  rows.flatMap (encodeBirth ∘ Prod.fst)

def valueCells (rows : List BirthWord) : List Cell :=
  encodeRows (rows.map Prod.snd)

def paddedWords (common : ℕ) (rows : List BirthWord) : List SignedWord :=
  rows.map fun row => padWord (common - row.1) row.2

structure Work where
  birthMoves : ℕ
  valueMoves : ℕ
  outputMoves : ℕ
  zeroWrites : ℕ
  deriving DecidableEq, Repr

/-- The terminal check reads both end markers without moving their heads. -/
def Work.cellReads (work : Work) : ℕ := work.birthMoves + work.valueMoves + 2

/-- Each destination write moves that head one cell to the right. -/
def Work.cellWrites (work : Work) : ℕ := work.outputMoves

def Work.headMoves (work : Work) : ℕ :=
  work.birthMoves + work.valueMoves + work.outputMoves

def Work.addRow (birthMoves valueMoves outputMoves gap : ℕ) (after : Work) : Work :=
  ⟨birthMoves + after.birthMoves, valueMoves + after.valueMoves,
    outputMoves + after.outputMoves, gap + after.zeroWrites⟩

def expectedWork (common : ℕ) : List BirthWord → Work
  | [] => ⟨0, 0, 1, 0⟩
  | (birth, word) :: rows =>
    let gap := common - birth
    let width := word.2.length
    (expectedWork common rows).addRow (birth + 1) (width + 2) (gap + width + 2) gap

structure Result where
  birthTape : Cursor
  valueTape : Cursor
  output : Cursor
  work : Work
  deriving DecidableEq, Repr

/-- Read both aligned sources in order. For each row read the value frame
with the existing cursor, then write the padded frame on the destination.
The inclusive row count specifies how many matching frames to accept. -/
def normalizeRows (common : ℕ) : ℕ → Cursor → Cursor → Cursor → Option Result
  | 0, births, values, output =>
    match births.right, values.right with
    | .endRows :: _, .endRows :: _ =>
      some ⟨births, values, writeRight .endRows output, ⟨0, 0, 1, 0⟩⟩
    | _, _ => none
  | count + 1, births, values, output => do
    let (gap, births, birthMoves) ← readBirth common births
    let (word, values, valueMoves) ← readWord values
    let (output, outputMoves) := writeCells (encodeWord (padWord gap word)) output
    let after ← normalizeRows common count births values output
    return { after with work := after.work.addRow birthMoves valueMoves outputMoves gap }

theorem normalizeRows_framed (common : ℕ) (rows : List BirthWord)
    (h : ∀ row ∈ rows, row.1 ≤ common)
    (birthPast valuePast outputPast birthTail valueTail outputTail : List Cell) :
    let written := encodeRows (paddedWords common rows) ++ [Cell.endRows]
    normalizeRows common rows.length
      ⟨birthPast, birthCells rows ++ Cell.endRows :: birthTail⟩
      ⟨valuePast, valueCells rows ++ Cell.endRows :: valueTail⟩
      ⟨outputPast, outputTail⟩ =
      some ⟨⟨(birthCells rows).reverse ++ birthPast, Cell.endRows :: birthTail⟩,
        ⟨(valueCells rows).reverse ++ valuePast, Cell.endRows :: valueTail⟩,
        ⟨written.reverse ++ outputPast, outputTail.drop written.length⟩,
        expectedWork common rows⟩ := by
  induction rows generalizing birthPast valuePast outputPast outputTail with
  | nil =>
    simp [birthCells, valueCells, paddedWords, encodeRows, normalizeRows,
      expectedWork, writeRight_spec]
  | cons row rows ih =>
    obtain ⟨birth, word⟩ := row
    have hb : birth ≤ common := h (birth, word) (List.mem_cons_self ..)
    have hr : ∀ row ∈ rows, row.1 ≤ common := fun r hm => h r (List.mem_cons_of_mem _ hm)
    simp only [List.length_cons, birthCells, valueCells, paddedWords, List.map_cons,
      List.flatMap_cons, Function.comp_apply, encodeRows_cons, List.append_assoc,
      normalizeRows, readBirth_framed hb, readWord_frame, bind, Option.bind,
      writeCells_spec]
    simp only [birthCells, valueCells, paddedWords] at ih
    rw [ih hr]
    simp [expectedWork, padWord, List.reverse_append, List.append_assoc, List.drop_drop,
      Nat.add_comm]


/-- The counters correspond to the actual source frame widths and the
actual destination width including the newly written end marker. -/
theorem expectedWork_exact (common : ℕ) (rows : List BirthWord) :
    expectedWork common rows =
      ⟨(birthCells rows).length, (valueCells rows).length,
        (encodeRows (paddedWords common rows)).length + 1,
        (rows.map fun row => common - row.1).sum⟩ := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨birth, word⟩ := row
    simp [expectedWork, ih, Work.addRow, encodeBirth, birthCells, valueCells, paddedWords,
      padWord, Nat.add_assoc]
    omega

/-- A read-back value is already on the common grid. Keep the corresponding
raw weight and use the empty marker list to avoid another shift. -/
def toFactorRow (weight : List Bool) (word : SignedWord) : FactorRow :=
  ⟨weight, word.1, word.2, []⟩

def readFactorRows : List (List Bool) → Cursor → Option (List FactorRow × Cursor × ℕ)
  | [], input =>
    match input.right with
    | .endRows :: _ => some ([], input, 0)
    | _ => none
  | weight :: weights, input => do
    let (word, next, moves) ← readWord input
    let (rows, after, otherMoves) ← readFactorRows weights next
    return (toFactorRow weight word :: rows, after, moves + otherMoves)

theorem readFactorRows_framed (weights : List (List Bool)) (words : List SignedWord)
    (h : weights.length = words.length) (past tail : List Cell) :
    readFactorRows weights ⟨past, encodeRows words ++ Cell.endRows :: tail⟩ =
      some (weights.zipWith toFactorRow words,
        ⟨(encodeRows words).reverse ++ past, Cell.endRows :: tail⟩, (encodeRows words).length) := by
  induction weights generalizing words past with
  | nil =>
    cases words with
    | nil => rfl
    | cons word words => simp at h
  | cons weight weights ih =>
    cases words with
    | nil => simp at h
    | cons word words =>
      have ht : weights.length = words.length := Nat.succ.inj h
      simp only [encodeRows_cons, List.append_assoc, readFactorRows, readWord_frame, bind,
        Option.bind, ih words ht]
      simp [List.reverse_append, List.append_assoc]

structure ReadResult where
  normalization : Result
  rows : List FactorRow
  readHead : Cursor
  rewindMoves : ℕ
  readMoves : ℕ

/-- The read-back adds one terminal read to the moving reads. Rewinding
moves the output head without decoding the cells. -/
def ReadResult.cellReads (out : ReadResult) : ℕ :=
  out.normalization.work.cellReads + out.readMoves + 1

def ReadResult.cellWrites (out : ReadResult) : ℕ := out.normalization.work.cellWrites

def ReadResult.headMoves (out : ReadResult) : ℕ :=
  out.normalization.work.headMoves + out.rewindMoves + out.readMoves

/-- Write to a separate destination whose head initially starts at the
left edge, rewind that same tape, then pair the read-back frames with
the shared weights. A mismatch in row count cannot silently drop a row. -/
def normalizeAndRead (common : ℕ) (weights : List (List Bool)) (births values : Cursor)
    (outputTail : List Cell) : Option ReadResult := do
  let normalized ← normalizeRows common weights.length births values ⟨[], outputTail⟩
  let (front, rewindMoves) := rewindToFront normalized.output
  let (rows, after, readMoves) ← readFactorRows weights front
  return ⟨normalized, rows, after, rewindMoves, readMoves⟩

theorem normalizeAndRead_framed (common : ℕ) (weights : List (List Bool))
    (source : List BirthWord) (hl : weights.length = source.length)
    (h : ∀ row ∈ source, row.1 ≤ common)
    (birthPast valuePast birthTail valueTail outputTail : List Cell) :
    let births : Cursor := ⟨birthPast, birthCells source ++ Cell.endRows :: birthTail⟩
    let values : Cursor := ⟨valuePast, valueCells source ++ Cell.endRows :: valueTail⟩
    let frames := encodeRows (paddedWords common source)
    let written := frames ++ [Cell.endRows]
    ∃ normalized, normalizeRows common weights.length births values ⟨[], outputTail⟩ =
        some normalized ∧
      normalizeAndRead common weights births values outputTail =
        some ⟨normalized, weights.zipWith toFactorRow (paddedWords common source),
          ⟨frames.reverse, Cell.endRows :: outputTail.drop written.length⟩,
          written.length, frames.length⟩ := by
  dsimp only
  rw [hl]
  obtain hn := normalizeRows_framed common source h birthPast valuePast [] birthTail valueTail
    outputTail
  dsimp only at hn
  simp only [List.append_nil] at hn
  refine ⟨_, hn, ?_⟩
  have hw : weights.length = (paddedWords common source).length := by
    simpa [paddedWords] using hl
  simp only [normalizeAndRead, hl, hn, bind, Option.bind, rewindToFront_spec, List.reverse_reverse,
    List.length_reverse, List.append_assoc, List.singleton_append, readFactorRows_framed _ _ hw,
    List.append_nil]
  rfl

private theorem value_pad (gap : ℕ) (bits : List Bool) :
    PEJ3BitSubtract.value (List.replicate gap false ++ bits) =
      PEJ3BitSubtract.value bits * 2 ^ gap := by
  induction gap with
  | zero => simp
  | succ gap ih =>
    simp only [List.replicate_succ, List.cons_append, PEJ3BitSubtract.value,
      PEJ3BitSubtract.digit, zero_add, ih, pow_succ]
    ac_rfl

def decodeSigned (word : SignedWord) : ℤ :=
  PEJ3BitDivision.signedWord word.1 word.2

theorem padWord_signed (gap : ℕ) (word : SignedWord) :
    decodeSigned (padWord gap word) = decodeSigned word * (2 : ℤ) ^ gap := by
  simp only [decodeSigned, padWord, PEJ3BitDivision.signedWord, value_pad]
  push_cast
  cases word.1 <;> simp

theorem factorRow_valueAt (common birth : ℕ) (h : birth ≤ common)
    (weight : List Bool) (word : SignedWord) :
    (toFactorRow weight (padWord (common - birth) word)).valueAt common =
      (decodeSigned word : ℚ) / (2 : ℚ) ^ birth := by
  let row := toFactorRow weight (padWord (common - birth) word)
  have hc := row.valueAt_eq_birth (birth := common) (common := common) (le_refl _)
    (by simp [row, toFactorRow])
  rw [hc]
  change (decodeSigned (padWord (common - birth) word) : ℚ) / (2 : ℚ) ^ common = _
  rw [padWord_signed]
  exact (PEJ3ReadBits.liftValue_repr birth common (decodeSigned word) h).symm

/-- The only link to the rational cache is the representation condition
on the input word. The reference value word may have a different width
or a different sign for zero, so equality is at its decoded value. -/
theorem factorRow_valueAt_eq_valueWord {n k v : ℕ} (common : ℕ) (birth : Fin n → ℕ)
    (cache : Fin n → I10.KV k v) (lane : Fin v) (j : Fin n) (weight : List Bool)
    (word : SignedWord) (hb : birth j ≤ common)
    (hword : (cache j).value lane = (decodeSigned word : ℚ) / (2 : ℚ) ^ birth j) :
    (toFactorRow weight (padWord (common - birth j) word)).valueAt common =
      (PEJ3BornWords.valueWord common birth cache lane j).valueAt common := by
  rw [factorRow_valueAt _ _ hb, ← hword]
  exact (PEJ3BornWords.wordOf_valueAt hb ⟨decodeSigned word, hword⟩).symm


/-- Feed the actual read-back, in cache order, to the existing accumulator
interface. The last source can be the just-written KV row. The premise
ties each supplied raw value word to the corresponding frozen value. -/
theorem normalizeCachedLane_framed {n k v : ℕ} (common : ℕ) (birth : Fin n → ℕ)
    (cache : Fin n → I10.KV k v) (lane : Fin v) (weight : Fin n → List Bool)
    (raw : Fin n → SignedWord) (hb : ∀ j, birth j ≤ common)
    (hword : ∀ j, (cache j).value lane = (decodeSigned (raw j) : ℚ) / (2 : ℚ) ^ birth j)
    (birthPast valuePast birthTail valueTail outputTail : List Cell) :
    let source := List.ofFn fun j => (birth j, raw j)
    let births : Cursor := ⟨birthPast, birthCells source ++ Cell.endRows :: birthTail⟩
    let values : Cursor := ⟨valuePast, valueCells source ++ Cell.endRows :: valueTail⟩
    ∃ out, normalizeAndRead common (List.ofFn weight) births values outputTail = some out ∧
      out.rows.map (fun row => (row.weight, row.valueAt common)) =
        List.ofFn (fun j => (weight j, (PEJ3BornWords.valueWord common birth cache lane j).valueAt common)) := by
  dsimp only
  let source := List.ofFn fun j => (birth j, raw j)
  have hn : (List.ofFn weight).length = source.length := by simp [source]
  have hsource : ∀ row ∈ source, row.1 ≤ common := by
    intro row hm
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
    exact hb j
  obtain ⟨_, _, hread⟩ := normalizeAndRead_framed common (List.ofFn weight) source hn
    hsource birthPast valuePast birthTail valueTail outputTail
  refine ⟨_, hread, ?_⟩
  apply List.ext_getElem
  · simp [source, paddedWords]
  · intro i hi _
    have hin : i < n := by simpa [source, paddedWords] using hi
    simp only [source, paddedWords, List.map_ofFn, List.getElem_map, List.getElem_zipWith,
      List.getElem_ofFn, Function.comp_apply]
    exact Prod.ext rfl (factorRow_valueAt_eq_valueWord common birth cache lane
      ⟨i, hin⟩ (weight ⟨i, hin⟩) (raw ⟨i, hin⟩) (hb ⟨i, hin⟩) (hword ⟨i, hin⟩))

private def fixture (common : ℕ) (source : List BirthWord) (weights : List (List Bool))
    (outputTail : List Cell := []) : Option ReadResult :=
  normalizeAndRead common weights ⟨[], birthCells source ++ [.endRows]⟩
    ⟨[], valueCells source ++ [.endRows]⟩ outputTail

private def exampleRows : List BirthWord :=
  [(1, true, [true]), (4, true, [false, false]), (2, false, []), (2, false, [true])]

private def exampleWeights : List (List Bool) := [[true], [true, true], [], [true]]

-- The last row represents the just-written value. The other zero
-- representation retains its raw sign and its weight of three.
#guard ((fixture 4 exampleRows exampleWeights).map fun out =>
  out.rows.map fun row => (row.negative, row.valueMagnitude, row.weight, row.liftZeros)) =
  some [(true, [false, false, false, true], [true], []),
    (true, [false, false], [true, true], []),
    (false, [false, false], [], []),
    (false, [false, false, true], [true], [])]

#guard ((fixture 4 exampleRows exampleWeights).map fun out =>
  (PEJ3BitAccumulation.massOf out.rows,
    PEJ3BitAccumulation.readRows out.rows (List.replicate 4 ()) (List.replicate 4 ()))) =
  some (5, (-1 : ℚ) / 16)

#guard ((fixture 4 exampleRows exampleWeights (List.replicate 20 Cell.origin ++ [Cell.sign true])).map
  fun out => decide (out.normalization.work = Work.mk 13 12 20 7) &&
    out.rewindMoves == 20 && out.readMoves == 19 &&
    out.cellReads == 47 && out.cellWrites == 20 && out.headMoves == 84 &&
    decide (out.readHead.right = [Cell.endRows, Cell.sign true])) = some true

#guard (fixture 4 [(5, false, [true])] [[true]]).isNone
#guard (fixture 4 exampleRows (exampleWeights.drop 1)).isNone
#guard ((fixture 0 [] []).map fun out => (out.rows.length, out.cellReads, out.cellWrites,
  out.headMoves)) = some (0, 3, 1, 2)

#print axioms readBirth_framed
#print axioms normalizeRows_framed
#print axioms expectedWork_exact
#print axioms readFactorRows_framed
#print axioms normalizeAndRead_framed
#print axioms padWord_signed
#print axioms factorRow_valueAt
#print axioms factorRow_valueAt_eq_valueWord
#print axioms normalizeCachedLane_framed

end CoconutDecember.PEJ3BirthValueTape
