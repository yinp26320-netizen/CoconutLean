import PEJ3WeightBitCost
import PEJ3SourceInit

/-! Store the shared J.2 coefficient table once as variable-width signed
frames. The cursor operations cross individual cells and leave the table
untouched after initialization. Frame counts are supplied by the caller. -/

namespace CoconutDecember.PEJ3PhysicalCoeffSeek

open PEJ3ScoreTape
open PEJ3ScoreBitInput (SignedWord encodeSigned decodeSigned)
open PEJ3SourceInit (readSourcePrefix)
open PEJ3SourceLayoutCost (rewindToFront)
open PEJ3TapeWrite (writeCells)

/-- Materialize the existing integer table as signed, little-endian words. -/
def coefficientWords (D M : Nat) : List PEJ3ScoreBitInput.SignedWord :=
  (PEJ3WeightHornerMeter.table D M).map PEJ3ScoreBitInput.encodeSigned

theorem coefficientWords_length (D M : Nat) : (coefficientWords D M).length = M+1 := by
  rw [coefficientWords, List.length_map, PEJ3WeightHornerMeter.table_length]

theorem coefficientWords_decode (D M : Nat) :
    (coefficientWords D M).map PEJ3ScoreBitInput.decodeSigned =
      PEJ3WeightHornerMeter.table D M := by
  simp [coefficientWords, List.map_map, Function.comp_def]

theorem coefficientWords_entry (D M i : Nat) (hi : i ≤ M) :
    (coefficientWords D M)[i]? =
      some (PEJ3ScoreBitInput.encodeSigned (PEJ3Horner.seed D M i)) := by
  rw [coefficientWords, List.getElem?_map, PEJ3WeightHornerMeter.table_entry D M i hi]
  rfl

theorem coefficientWords_word_width {D M L : Nat} (hD : 0 < D) (hd : D ≤ 2^L)
    {word : PEJ3ScoreBitInput.SignedWord} (hmem : word ∈ coefficientWords D M) :
    word.2.length ≤ PEJ3TaylorBits.denominatorBits L M+1 := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hmem
  exact PEJ3ScoreBitInput.encodeSigned_length_le z _
    (PEJ3WeightHornerMeter.table_word_width hD hd hz)

/-- Each coefficient frame has a sign, magnitude and stop. -/
theorem encodeRows_length_le (words : List PEJ3ScoreBitInput.SignedWord) (W : Nat)
    (hwidth : ∀ word ∈ words, word.2.length ≤ W) :
    (PEJ3ScoreTape.encodeRows words).length ≤ words.length*(W+2) :=
  PEJ3ScoreTapeReplay.frame_width_bound words W hwidth

theorem coefficientWords_frames_le {D M L : Nat} (hD : 0 < D) (hd : D ≤ 2^L) :
    (PEJ3ScoreTape.encodeRows (coefficientWords D M)).length ≤
      (M+1)*(PEJ3TaylorBits.denominatorBits L M+3) := by
  have h := encodeRows_length_le (coefficientWords D M) (PEJ3TaylorBits.denominatorBits L M+1)
    (fun _ hmem => coefficientWords_word_width hD hd hmem)
  rw [coefficientWords_length] at h
  exact h

#print axioms coefficientWords_length
#print axioms coefficientWords_decode
#print axioms coefficientWords_entry
#print axioms coefficientWords_word_width
#print axioms encodeRows_length_le
#print axioms coefficientWords_frames_le

def tableCursor (words : List SignedWord) (past rest : List Cell) : Cursor :=
  ⟨past, Cell.origin :: (encodeRows words ++ Cell.endRows :: rest)⟩

structure Initialization where
  tape : Cursor
  writes : Nat
  writeMoves : Nat
  rewindMoves : Nat
  deriving DecidableEq, Repr

/-- Write the marker and each frame to a blank tape, then rewind to its
first cell. Generation and encoding of the supplied words precede this. -/
def initializeWords (words : List SignedWord) : Initialization :=
  let cells := Cell.origin :: (encodeRows words ++ [Cell.endRows])
  let (written, moved) := writeCells cells ⟨[], []⟩
  let (front, back) := rewindToFront written
  ⟨front, moved, moved, back⟩

theorem initializeWords_framed (words : List SignedWord) :
    let S := (encodeRows words).length
    initializeWords words = ⟨tableCursor words [] [], S+2, S+2, S+2⟩ := by
  simp [initializeWords, tableCursor, PEJ3TapeWrite.writeCells_spec,
    PEJ3SourceLayoutCost.rewindToFront_spec, Nat.add_assoc]

private def skipMagnitude (past : List Cell) : List Cell → Option (Cursor × Nat)
  | .stop :: rest => some (⟨.stop :: past, rest⟩, 1)
  | .bit bit :: rest =>
    (skipMagnitude (.bit bit :: past) rest).map fun (after, moves) => (after, moves+1)
  | _ => none

/-- Cross the sign and the whole magnitude frame, including its stop.
Reject malformed input at the first unexpected cell. -/
def skipFrame (source : Cursor) : Option (Cursor × Nat) :=
  match source.right with
  | .sign negative :: rest =>
    (skipMagnitude (.sign negative :: source.left) rest).map
      fun (after, moves) => (after, moves+1)
  | _ => none

private theorem skipMagnitude_framed (bits : List Bool) (past rest : List Cell) :
    skipMagnitude past (bits.map Cell.bit ++ .stop :: rest) =
      some (⟨.stop :: ((bits.map Cell.bit).reverse ++ past), rest⟩, bits.length+1) := by
  induction bits generalizing past with
  | nil => rfl
  | cons b bits ih =>
    simp only [List.map_cons, List.cons_append, skipMagnitude, ih, Option.map_some,
      List.reverse_cons, List.append_assoc, List.nil_append, List.length_cons]

theorem skipFrame_framed (word : SignedWord) (past rest : List Cell) :
    skipFrame ⟨past, encodeWord word ++ rest⟩ =
      some (⟨(encodeWord word).reverse ++ past, rest⟩, word.2.length+2) := by
  obtain ⟨negative, bits⟩ := word
  simp only [skipFrame, encodeWord, List.cons_append, List.append_assoc,
    skipMagnitude_framed, Option.map_some, List.reverse_cons, List.reverse_append]
  rfl

/-- Seek across a supplied number of frames. The meter counts adjacent
head moves. The frame-index control is separate from these moves. -/
def skipFrames : Nat → Cursor → Option (Cursor × Nat)
  | 0, source => some (source, 0)
  | n+1, source =>
    match skipFrame source with
    | none => none
    | some (after, moves) =>
      (skipFrames n after).map fun (last, further) => (last, moves+further)

theorem skipFrames_framed (prefixWords : List SignedWord) (past rest : List Cell) :
    skipFrames prefixWords.length ⟨past, encodeRows prefixWords ++ rest⟩ =
      some (⟨(encodeRows prefixWords).reverse ++ past, rest⟩, (encodeRows prefixWords).length) := by
  induction prefixWords generalizing past with
  | nil => rfl
  | cons w words ih =>
    simp only [List.length_cons, encodeRows_cons, List.append_assoc, skipFrames, skipFrame_framed,
      ih, Option.map_some, List.reverse_append, List.length_append, encodeWord_length]

#print axioms skipFrame_framed
#print axioms skipFrames_framed

structure Moves where
  enter : Nat
  skip : Nat
  read : Nat
  rewind : Nat
  deriving DecidableEq, Repr

def Moves.forward (moves : Moves) : Nat := moves.enter + moves.skip + moves.read

structure Result where
  tape : Cursor
  seed : SignedWord
  coefficients : List SignedWord
  moves : Moves
  deriving DecidableEq, Repr

/-- The tape starts on the origin. Skip the first M−m frames and read
exactly m+1, stopping on the terminator before returning to the origin.
The index operations themselves use the supplied row sizes. -/
def seekRead (M m : Nat) (source : Cursor) : Option Result :=
  if m ≤ M then do
    let entered ← PEJ3ScratchStage.advanceOrigin source
    let (start, skipped) ← skipFrames (M-m) entered
    let (words, endCursor, read) ← readSourcePrefix (m+1) start
    if endCursor.right.head? = some Cell.endRows then
      match words with
      | [] => none
      | seed :: coefficients => do
        let (front, back) ← PEJ3MaxTape.rewind endCursor
        return ⟨front, seed, coefficients, ⟨1, skipped, read, back⟩⟩
    else none
  else none

private theorem encodeRows_append (left right : List SignedWord) :
    encodeRows (left ++ right) = encodeRows left ++ encodeRows right := by
  simp [encodeRows]

/-- The existing counted reader can leave an arbitrary right suffix
after the last consumed frame. -/
private theorem readPrefix_framed (words : List SignedWord) (past rest : List Cell) :
    readSourcePrefix words.length ⟨past, encodeRows words ++ rest⟩ =
      some (words, ⟨(encodeRows words).reverse ++ past, rest⟩, (encodeRows words).length) := by
  induction words generalizing past with
  | nil => rfl
  | cons word words ih =>
    simp only [List.length_cons, encodeRows_cons, List.append_assoc, readSourcePrefix,
      readWord_frame, List.reverse_append, List.length_append, encodeWord_length]
    simp [ih, Nat.add_comm]

/-- Locate the seed using only the cursor, and restore the entire tape,
including either surrounding context. Movement is measured in crossed
cells rather than in number of coefficients. -/
theorem seekRead_framed (skippedWords : List SignedWord) (seed : SignedWord)
    (coefficients : List SignedWord) (past rest : List Cell) :
    let whole := skippedWords ++ seed :: coefficients
    seekRead (skippedWords.length + coefficients.length) coefficients.length (tableCursor whole past rest) =
      some ⟨tableCursor whole past rest, seed, coefficients,
        ⟨1, (encodeRows skippedWords).length, (encodeRows (seed :: coefficients)).length,
          (encodeRows whole).length+1⟩⟩ := by
  dsimp only
  have hSkip : skippedWords.length + coefficients.length - coefficients.length =
      skippedWords.length := by omega
  have hLe : coefficients.length ≤ skippedWords.length + coefficients.length := by omega
  have hRows : encodeRows (skippedWords ++ seed :: coefficients) =
      encodeRows skippedWords ++ encodeRows (seed :: coefficients) := encodeRows_append _ _
  have hRewind := PEJ3MaxTape.rewind_frame (encodeRows (skippedWords ++ seed :: coefficients))
    past (Cell.endRows :: rest) (origin_not_mem_encodeRows _)
  have hRewind' : PEJ3MaxTape.rewind
      ⟨(encodeRows (seed :: coefficients)).reverse ++ ((encodeRows skippedWords).reverse
        ++ Cell.origin :: past), Cell.endRows :: rest⟩ =
      some (⟨past, Cell.origin :: (encodeRows skippedWords ++ (encodeRows (seed :: coefficients)
        ++ Cell.endRows :: rest))⟩, (encodeRows skippedWords ++ encodeRows (seed :: coefficients)).length+1) := by
    simpa only [hRows, List.reverse_append, List.append_assoc] using hRewind
  have hRead := readPrefix_framed (seed :: coefficients)
    ((encodeRows skippedWords).reverse ++ Cell.origin :: past) (Cell.endRows :: rest)
  change readSourcePrefix (coefficients.length+1) _ = _ at hRead
  rw [seekRead, if_pos hLe, hSkip]
  simp only [tableCursor, hRows, List.append_assoc, PEJ3ScratchStage.advanceOrigin_at,
    bind, Option.bind, skipFrames_framed, hRead, List.head?_cons, if_true, hRewind']
  rfl

/-- Decoding the retained word suffix recovers the actual list seek. -/
theorem coefficientSuffix_decode (D M m : Nat) :
    ((coefficientWords D M).drop (M-m)).map decodeSigned =
      (PEJ3WeightHornerMeter.seek (M-m) (PEJ3WeightHornerMeter.table D M)).1 := by
  unfold coefficientWords
  rw [PEJ3WeightHornerMeter.seek_value, ← List.map_drop, List.map_map]
  simp [Function.comp_def]

theorem coefficientSuffix_length (D M m : Nat) (hm : m ≤ M) :
    ((coefficientWords D M).drop (M-m)).length = m+1 := by
  simp only [coefficientWords, List.length_drop, List.length_map, PEJ3WeightHornerMeter.table_length]
  omega

theorem coefficientSuffix_retainedBits (D M m : Nat) :
    let cs := (coefficientWords D M).drop (M-m)
    (cs.headD (encodeSigned 0), cs.tail) = PEJ3WeightBitCost.retainedBits D M m := by
  dsimp only [coefficientWords, PEJ3WeightBitCost.retainedBits]
  rw [PEJ3WeightHornerMeter.seek_value, ← List.map_drop]
  cases (PEJ3WeightHornerMeter.table D M).drop (M-m) <;> rfl

/-- The sought suffix has one seed followed by the (m) coefficients
visited by the actual Horner evaluator. -/
theorem coefficientSuffix_scanFrom (a : Int) (D M m : Nat) (hm : m ≤ M) :
    let cs := (coefficientWords D M).drop (M-m)
    (PEJ3WeightHornerMeter.scanFrom a (decodeSigned (cs.headD (encodeSigned 0)))
      (cs.tail.map decodeSigned)).1 =
      (PEJ3WeightHornerMeter.fromTable a (M-m) (PEJ3WeightHornerMeter.table D M)).1 := by
  let cs := (coefficientWords D M).drop (M-m)
  change (PEJ3WeightHornerMeter.scanFrom a (decodeSigned (cs.headD (encodeSigned 0)))
      (cs.tail.map decodeSigned)).1 = _
  have hLength : cs.length = m+1 := coefficientSuffix_length D M m hm
  have hDecode : cs.map decodeSigned = _ := coefficientSuffix_decode D M m
  unfold PEJ3WeightHornerMeter.fromTable
  dsimp only
  rw [← hDecode]
  cases hcs : cs with
  | nil => simp [hcs] at hLength
  | cons seed tail => rfl

theorem coefficientSuffix_scanBits (score : SignedWord) (D M m : Nat) (hm : m ≤ M) :
    let cs := (coefficientWords D M).drop (M-m)
    decodeSigned (PEJ3WeightBitCost.scanBits score (cs.headD (encodeSigned 0)) cs.tail) =
      (PEJ3WeightHornerMeter.fromTable (decodeSigned score) (M-m)
        (PEJ3WeightHornerMeter.table D M)).1 := by
  dsimp only
  rw [PEJ3WeightBitCost.scanBits_decode]
  exact coefficientSuffix_scanFrom (decodeSigned score) D M m hm

#print axioms coefficientSuffix_decode
#print axioms coefficientSuffix_length
#print axioms coefficientSuffix_retainedBits
#print axioms coefficientSuffix_scanFrom
#print axioms coefficientSuffix_scanBits

/-- Prepare one table from the existing coefficient generator and keep
the initialized cursor for all subsequent rows. -/
def initializeTable (D M : Nat) : Initialization := initializeWords (coefficientWords D M)

theorem initializeTable_framed (D M : Nat) :
    let words := coefficientWords D M
    let S := (encodeRows words).length
    initializeTable D M = ⟨tableCursor words [] [], S+2, S+2, S+2⟩ :=
  initializeWords_framed (coefficientWords D M)

theorem table_frame_bound {D M L : Nat} (hD : 0 < D) (hd : D ≤ 2^L) :
    let init := initializeTable D M
    let budget := (M+1)*(PEJ3TaylorBits.denominatorBits L M+3)+2
    init.writes ≤ budget ∧ init.writeMoves ≤ budget ∧ init.rewindMoves ≤ budget := by
  dsimp only
  rw [initializeTable_framed]
  have h := Nat.add_le_add_right (coefficientWords_frames_le (M := M) hD hd) 2
  exact ⟨h, h, h⟩

/-- Specification of a lookup, named to record its exact crossed
segment lengths. Its list split is used only in proofs. -/
def framedResult (D M m : Nat) (past rest : List Cell) : Result :=
  let words := coefficientWords D M
  let skipped := words.take (M-m)
  let retained := words.drop (M-m)
  ⟨tableCursor words past rest, retained.headD (encodeSigned 0), retained.tail,
    ⟨1, (encodeRows skipped).length, (encodeRows retained).length, (encodeRows words).length+1⟩⟩

theorem seekRead_table (D M m : Nat) (hm : m ≤ M) (past rest : List Cell) :
    seekRead M m (tableCursor (coefficientWords D M) past rest) =
      some (framedResult D M m past rest) := by
  let words := coefficientWords D M
  let skipped := words.take (M-m)
  let retained := words.drop (M-m)
  have hTake : skipped.length = M-m := by
    dsimp only [skipped]
    rw [List.length_take, coefficientWords_length, Nat.min_eq_left (by omega)]
  have hRetained : retained.length = m+1 := coefficientSuffix_length D M m hm
  have hSplit : skipped ++ retained = words := List.take_append_drop _ _
  cases he : retained with
  | nil => simp [he] at hRetained
  | cons seed tail =>
    have hTail : tail.length = m := by simpa [he] using hRetained
    have hWhole : skipped ++ seed :: tail = words := by rwa [he] at hSplit
    have hM : skipped.length + tail.length = M := by omega
    have hRun := seekRead_framed skipped seed tail past rest
    rw [hM, hTail, hWhole] at hRun
    change _ = some (⟨tableCursor words past rest, retained.headD (encodeSigned 0), retained.tail,
      ⟨1, (encodeRows skipped).length, (encodeRows retained).length, (encodeRows words).length+1⟩⟩ : Result)
    rw [he]
    exact hRun

theorem seekRead_initialized (D M m : Nat) (hm : m ≤ M) :
    seekRead M m (initializeTable D M).tape = some (framedResult D M m [] []) := by
  rw [initializeTable_framed, seekRead_table D M m hm]

/-- The actual returned blocks match the canonical list representation,
and the returned tape is exactly the original shared tape. -/
theorem seekRead_matches (D M m : Nat) (hm : m ≤ M)
    {result : Result} (h : seekRead M m (initializeTable D M).tape = some result) :
    result.tape = (initializeTable D M).tape ∧
      (result.seed, result.coefficients) = PEJ3WeightBitCost.retainedBits D M m ∧
      (result.seed :: result.coefficients).map decodeSigned =
        (PEJ3WeightHornerMeter.seek (M-m) (PEJ3WeightHornerMeter.table D M)).1 ∧
      result.coefficients.length = m := by
  rw [seekRead_initialized D M m hm] at h
  cases h
  refine ⟨?_, coefficientSuffix_retainedBits D M m, ?_, ?_⟩
  · rw [initializeTable_framed]
    rfl
  · let suffix := (coefficientWords D M).drop (M-m)
    have hlen : suffix.length = m+1 := coefficientSuffix_length D M m hm
    have hdecode := coefficientSuffix_decode D M m
    change (suffix.headD (encodeSigned 0) :: suffix.tail).map decodeSigned = _
    cases he : suffix with
    | nil => simp [he] at hlen
    | cons seed tail =>
      change suffix.map decodeSigned = _ at hdecode
      rwa [he] at hdecode
  · change (((coefficientWords D M).drop (M-m)).tail).length = m
    rw [List.length_tail, coefficientSuffix_length D M m hm]
    rfl

/-- Feed the read-back seed and coefficients to the existing packed
Horner loop or the Boolean loop. Both agree with the reference order. -/
theorem seekRead_horner (D M m : Nat) (hm : m ≤ M) (score : SignedWord)
    {result : Result} (h : seekRead M m (initializeTable D M).tape = some result) :
    let a := decodeSigned score
    (PEJ3WeightHornerMeter.scanFrom a (decodeSigned result.seed)
        (result.coefficients.map decodeSigned)).1 =
      (PEJ3WeightHornerMeter.fromTable a (M-m) (PEJ3WeightHornerMeter.table D M)).1 ∧
    decodeSigned (PEJ3WeightBitCost.scanBits score result.seed result.coefficients) =
      (PEJ3WeightHornerMeter.fromTable a (M-m) (PEJ3WeightHornerMeter.table D M)).1 := by
  rw [seekRead_initialized D M m hm] at h
  cases h
  exact ⟨coefficientSuffix_scanFrom (decodeSigned score) D M m hm, coefficientSuffix_scanBits score D M m hm⟩

private theorem split_frame_lengths (words : List SignedWord) (n : Nat) :
    (encodeRows (words.take n)).length + (encodeRows (words.drop n)).length =
      (encodeRows words).length := by
  rw [← List.length_append, ← encodeRows_append, List.take_append_drop]

theorem seekRead_counts (D M m : Nat) (hm : m ≤ M)
    {result : Result} (h : seekRead M m (initializeTable D M).tape = some result) :
    let words := coefficientWords D M
    let S := (encodeRows words).length
    result.moves.enter = 1 ∧
      result.moves.skip = (encodeRows (words.take (M-m))).length ∧
      result.moves.read = (encodeRows (words.drop (M-m))).length ∧
      result.moves.forward = S+1 ∧ result.moves.rewind = S+1 := by
  rw [seekRead_initialized D M m hm] at h
  cases h
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  have h := split_frame_lengths (coefficientWords D M) (M-m)
  dsimp only [framedResult, Moves.forward]
  omega

/-- The prefix and retained suffix have different index counts. Both
bounds charge the full sign, bits and stop of every crossed frame. -/
theorem seekRead_bounds {D M m L : Nat} (hm : m ≤ M) (hD : 0 < D) (hd : D ≤ 2^L)
    {result : Result} (h : seekRead M m (initializeTable D M).tape = some result) :
    let W := PEJ3TaylorBits.denominatorBits L M+3
    result.moves.skip ≤ (M-m)*W ∧ result.moves.read ≤ (m+1)*W ∧
      result.moves.forward ≤ (M+1)*W+1 ∧ result.moves.rewind ≤ (M+1)*W+1 := by
  obtain ⟨_, hSkip, hRead, hFwd, hRewind⟩ := seekRead_counts D M m hm h
  dsimp only at hSkip hRead hFwd hRewind ⊢
  rw [hSkip, hRead, hFwd, hRewind]
  let words := coefficientWords D M
  let width := PEJ3TaylorBits.denominatorBits L M+1
  have hword (word : SignedWord) (hw : word ∈ words) : word.2.length ≤ width :=
    coefficientWords_word_width hD hd hw
  have hSkipBound := encodeRows_length_le (words.take (M-m)) width
    (fun word hw => hword word (List.mem_of_mem_take hw))
  have hReadBound := encodeRows_length_le (words.drop (M-m)) width
    (fun word hw => hword word (List.mem_of_mem_drop hw))
  have hTake : (words.take (M-m)).length = M-m := by
    rw [List.length_take, show words.length = M+1 from coefficientWords_length _ _]
    exact Nat.min_eq_left (by omega)
  rw [hTake] at hSkipBound
  have hDrop : (words.drop (M-m)).length = m+1 := coefficientSuffix_length D M m hm
  rw [hDrop] at hReadBound
  have hBoth := Nat.add_le_add_right (coefficientWords_frames_le (M := M) hD hd) 1
  exact ⟨hSkipBound, hReadBound, hBoth, hBoth⟩

/-- Give the second row the cursor actually returned by the first. -/
def seekTwice (M first second : Nat) (source : Cursor) : Option (Result × Result) := do
  let a ← seekRead M first source
  let b ← seekRead M second a.tape
  return (a, b)

theorem reuse_cost (D M first second : Nat) (hFirst : first ≤ M) (hSecond : second ≤ M) :
    let init := initializeTable D M
    let S := (encodeRows (coefficientWords D M)).length
    ∃ a b, seekTwice M first second init.tape = some (a,b) ∧
      a.tape = init.tape ∧ b.tape = init.tape ∧
      (a.seed, a.coefficients) = PEJ3WeightBitCost.retainedBits D M first ∧
      (b.seed, b.coefficients) = PEJ3WeightBitCost.retainedBits D M second ∧
      a.moves.forward + b.moves.forward = 2*(S+1) ∧
      a.moves.rewind + b.moves.rewind = 2*(S+1) := by
  dsimp only
  have ha := seekRead_initialized D M first hFirst
  have hb := seekRead_initialized D M second hSecond
  obtain ⟨hat, hav, _, _⟩ := seekRead_matches D M first hFirst ha
  obtain ⟨hbt, hbv, _, _⟩ := seekRead_matches D M second hSecond hb
  obtain ⟨_, _, _, haf, har⟩ := seekRead_counts D M first hFirst ha
  obtain ⟨_, _, _, hbf, hbr⟩ := seekRead_counts D M second hSecond hb
  refine ⟨_, _, ?_, hat, hbt, hav, hbv, ?_, ?_⟩
  · simp [seekTwice, ha, hat, hb, bind, Option.bind]
  · rw [haf, hbf, Nat.two_mul]
  · rw [har, hbr, Nat.two_mul]

#print axioms initializeWords_framed
#print axioms readPrefix_framed
#print axioms seekRead_framed
#print axioms initializeTable_framed
#print axioms table_frame_bound
#print axioms seekRead_table
#print axioms seekRead_initialized
#print axioms seekRead_matches
#print axioms seekRead_horner
#print axioms seekRead_counts
#print axioms seekRead_bounds
#print axioms reuse_cost

section Checks

private def fixture : List SignedWord :=
  [(false, []), (true, [true, false, false]), (true, []), (false, [true, true])]

private def fixtureTape := tableCursor fixture [Cell.origin, Cell.bit true] [Cell.origin, Cell.stop]

#guard (initializeWords fixture).writes = 15
#guard (seekRead 3 1 fixtureTape) =
  some ⟨fixtureTape, (true, []), [(false, [true, true])], ⟨1, 7, 6, 14⟩⟩
#guard (seekRead 3 2 (initializeTable 3 3).tape).map
    (fun r => ((r.seed :: r.coefficients).map decodeSigned, r.moves)) =
  some ([9, 54, 162], ⟨1, 3, 24, 28⟩)
#guard (seekRead 3 2 (initializeTable 3 3).tape).map
    (fun r => decodeSigned (PEJ3WeightBitCost.scanBits (encodeSigned (-2)) r.seed r.coefficients)) =
  some 90
#guard (seekTwice 3 0 3 (initializeTable 3 3).tape).map (fun (a,b) =>
    (decodeSigned a.seed, a.coefficients.length, decodeSigned b.seed, b.coefficients.length,
      a.moves.forward + b.moves.forward, a.moves.rewind + b.moves.rewind)) =
  some (162, 0, 1, 3, 56, 56)
#guard (seekRead 2 2 (initializeTable 0 2).tape).map
    (fun r => ((r.seed :: r.coefficients).map decodeSigned, r.moves.read)) =
  some ([1, 0, 0], 7)
#guard (seekRead 2 1 ⟨[], [.origin, .sign false, .bit false, .endRows]⟩).isNone
#guard (seekRead 3 4 fixtureTape).isNone
#guard (seekRead 2 1 fixtureTape).isNone

end Checks

end CoconutDecember.PEJ3PhysicalCoeffSeek
