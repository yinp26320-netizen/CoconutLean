import PEJ3ScoreWorkTape
import PEJ3SourceInit
import PEJ3SourceLayoutCost
import PEJ3WeightWords

/-! Replay the second J.3 score pass from its emitted tape. The J.6
instantiation uses a supplied rational query and head scale and keeps
each inclusive KV record on its supplied birth grid. -/
namespace CoconutDecember.PEJ3OutputWeights

open PEJ3ScoreTape
open PEJ3ScoreBitInput (SignedWord decodeSigned)
open PEJ3SourceLayoutCost (rewindToFront)
open I10 J3 PEJ3ScoreInput

/-- Read and convert adjacent signed frames, leaving the source head on
the terminator. The count records only right head movements. -/
def readRows {α : Type} (convert : SignedWord → α) (source : Cursor) :
    Option (List α × Cursor × ℕ) :=
  if source.right.head? = some Cell.endRows then
    some ([], source, 0)
  else
    match _h : readWord source with
    | none => none
    | some (word, next, moves) => do
      let converted := convert word
      let (words, after, tailMoves) ← readRows convert next
      return (converted :: words, after, moves + tailMoves)
termination_by source.right.length
decreasing_by exact readWord_decreases _h

theorem readRows_framed {α : Type} (convert : SignedWord → α)
    (words : List SignedWord) (past : List Cell) :
    readRows convert ⟨past, encodeRows words ++ [Cell.endRows]⟩ =
      some (words.map convert, ⟨(encodeRows words).reverse ++ past, [Cell.endRows]⟩,
        (encodeRows words).length) := by
  induction words generalizing past with
  | nil =>
    rw [readRows]
    rfl
  | cons word words ih =>
    simp only [encodeRows_cons, List.append_assoc]
    rw [readRows]
    have hEnd : (encodeWord word ++ (encodeRows words ++ [Cell.endRows])).head? ≠
        some Cell.endRows := by simp [encodeWord]
    simp only [if_neg hEnd]
    have hFrame := readWord_frame past (encodeRows words ++ [Cell.endRows]) word
    split
    · rename_i hNone
      rw [hFrame] at hNone
      contradiction
    · rename_i word' next moves hSome
      rw [hFrame] at hSome
      simp only [Option.some.injEq, Prod.mk.injEq] at hSome
      rcases hSome with ⟨rfl, rfl, rfl⟩
      rw [ih]
      simp only [List.map_cons, List.reverse_append, List.append_assoc,
        List.length_append, encodeWord_length]
      rfl

/-- On complete framed streams the delimiter-driven reader agrees with the
source-initialization interface, which takes a supplied frame count. -/
theorem readRows_eq_sourcePrefix {α : Type} (convert : SignedWord → α)
    (words : List SignedWord) (past : List Cell) :
    let source : Cursor := ⟨past, encodeRows words ++ [Cell.endRows]⟩
    readRows convert source =
      (PEJ3SourceInit.readSourcePrefix words.length source).map
        (fun (rows, after, moves) => (rows.map convert, after, moves)) := by
  have h := PEJ3SourceInit.readSourcePrefix_initialized words [] past
  simp only [List.append_nil] at h
  change readRows convert ⟨past, encodeRows words ++ [Cell.endRows]⟩ = _
  rw [readRows_framed, h, encodeRows_length]
  rfl

/-- The writer starts at the left boundary of the finite cursor. The
shared rewind crosses each emitted cell, including the terminator. -/
theorem rewindOutput_spec (cells : List Cell) :
    rewindToFront ⟨cells.reverse, []⟩ = (⟨[], cells⟩, cells.length) := by
  simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
    PEJ3SourceLayoutCost.rewindToFront_spec cells.reverse []

structure Result where
  weights : List (List Bool)
  cursor : Cursor
  rewindMoves : ℕ
  readMoves : ℕ
  deriving DecidableEq, Repr

/-- Rewind the actual result tape and convert each word recovered by the
score reader. Keep the same coefficient table and shared denominator as
`weightList`. Only movements of the result head enter these counters. -/
def replay (b D M : ℕ) (tape : Cursor) : Option Result :=
  let (front, leftMoves) := rewindToFront tape
  let coefficients := PEJ3WeightHornerMeter.table D M
  let W := PEJ3WeightWords.tableDenominator coefficients
  let toWeight := fun w : SignedWord =>
    PEJ3WeightEncode.encode
      (PEJ3WeightWords.numeratorFromTable b (decodeSigned w) D M W coefficients)
  (readRows toWeight front).map fun (weights, after, rightMoves) =>
    ⟨weights, after, leftMoves, rightMoves⟩

theorem replay_framed (b D M : ℕ) (words : List SignedWord) :
    replay b D M ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ =
      some ⟨words.map (fun w => PEJ3WeightWords.word b (decodeSigned w) D M),
        ⟨(encodeRows words).reverse, [Cell.endRows]⟩,
        (encodeRows words).length + 1, (encodeRows words).length⟩ := by
  simp only [replay, rewindOutput_spec, readRows_framed, Option.map_some,
    List.length_append, List.length_singleton, List.append_nil]
  rfl

/-- Run the inclusive score pass and give the weight stage its actual
output cursor. Compute only the common denominator needed by the replay. -/
def fromKV {n k d : ℕ} (b M : ℕ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → ℕ) : Option Result :=
  match PEJ3ScoreWorkTape.fromKV q scale stored birth with
  | none => none
  | some output =>
    let D := scale.den * (PEJ3QueryGrid.denominator q * 2^commonGrid birth)
    replay b D M output.output

/-- Exact equality of encoded weight lists for the same D, b and M.
The integer score-word identity suffices for this theorem. The numerical
J.2 interpretation below also uses the birth grids and Taylor bound. -/
theorem fromKV_weights_eq {n k d : ℕ} (b M : ℕ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → ℕ) :
    let grid := scoreGrid q scale stored birth
    let words := (PEJ3ScoreBitMax.fromKV q scale stored birth).shifted
    ∃ out, fromKV b M q scale stored birth = some out ∧
      out.weights = PEJ3WeightWords.weightList b grid.denominator M grid.shifted ∧
      out.cursor = ⟨(encodeRows words).reverse, [Cell.endRows]⟩ ∧
      out.rewindMoves = (encodeRows words).length + 1 ∧
      out.readMoves = (encodeRows words).length := by
  let grid := scoreGrid q scale stored birth
  let words := (PEJ3ScoreBitMax.fromKV q scale stored birth).shifted
  obtain ⟨previous, hprevious, _, htape, _, _, _⟩ :=
    PEJ3ScoreWorkTape.fromKV_framed q scale stored birth
  have hdec : words.map decodeSigned = List.ofFn grid.shifted :=
    (PEJ3ScoreBitMax.fromKV_values q scale stored birth).2.2
  let toWeight := fun a : ℤ => PEJ3WeightWords.word b a grid.denominator M
  have hwords :
      words.map (toWeight ∘ decodeSigned) =
        PEJ3WeightWords.weightList b grid.denominator M grid.shifted := by
    rw [← List.map_map, hdec, List.map_ofFn, PEJ3WeightWords.weightList_eq]
    rfl
  refine ⟨⟨PEJ3WeightWords.weightList b grid.denominator M grid.shifted,
    ⟨(encodeRows words).reverse, [Cell.endRows]⟩, (encodeRows words).length + 1,
    (encodeRows words).length⟩, ?_, rfl, rfl, rfl, rfl⟩
  unfold fromKV
  rw [hprevious]
  change replay b grid.denominator M previous.output = _
  rw [htape, replay_framed]
  exact congrArg (fun weights => some (Result.mk weights
    ⟨(encodeRows words).reverse, [Cell.endRows]⟩
    ((encodeRows words).length + 1) (encodeRows words).length)) hwords

/-- Interpret a J.2 word list over its shared exact denominator. -/
theorem weightList_values {n : ℕ} (b D M : ℕ) (a : Fin (n+1) → ℤ)
    (scores : Fin (n+1) → ℚ) (hD : 0 < D) (hM : 6*b+2 ≤ M)
    (ha : ∀ j, I10.shiftScores scores j = (a j : ℚ)/(D:ℚ)) :
    (PEJ3WeightWords.weightList b D M a).map
      (fun w => (PEJ3BitSubtract.value w : ℚ)/(PEJ3TaylorBits.commonDen D M : ℚ)) =
      List.ofFn (I10.expWeights (J2.rationalExp b) scores) := by
  rw [PEJ3WeightWords.weightList_eq, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  exact (PEJ3WeightWords.word_weight b scores (a j) hD hM j (ha j)).symm

theorem mapped_actual_weights {n k d : ℕ} (b M : ℕ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, PEJ3ScoreBits.OnKVGrid (birth j) (stored j)) (hM : 6*b+2 ≤ M)
    {ws : List (List Bool)}
    (hwords : let grid := scoreGrid q scale stored birth
      ws = PEJ3WeightWords.weightList b grid.denominator M grid.shifted) :
    let D := (scoreGrid q scale stored birth).denominator
    ws.map (fun w => (PEJ3BitSubtract.value w : ℚ)/(PEJ3TaylorBits.commonDen D M : ℚ)) =
      List.ofFn (I10.expWeights (J2.rationalExp b)
        (fun j => scale * J3.rationalDot q (stored j).key)) := by
  let grid := scoreGrid q scale stored birth
  dsimp only at hwords ⊢
  rw [hwords]
  exact weightList_values b grid.denominator M grid.shifted _
    (scoreGrid_den_pos q scale stored birth) hM
    (fun j => (scoreGrid_shifted_div q scale stored birth hgrid j).symm)

/-- Decode weights obtained from the actual output tape. The score-grid
denominator is positive by `scoreGrid_den_pos`. The existing head uses
`M = 6*b+2`, which satisfies the degree bound. -/
theorem fromKV_weight_ratios {n k d : ℕ} (b M : ℕ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, PEJ3ScoreBits.OnKVGrid (birth j) (stored j)) (hM : 6*b+2 ≤ M) :
    let D := (scoreGrid q scale stored birth).denominator
    ∃ out, fromKV b M q scale stored birth = some out ∧
      out.weights.map (fun w => (PEJ3BitSubtract.value w : ℚ) /
        (PEJ3TaylorBits.commonDen D M : ℚ)) =
        List.ofFn (I10.expWeights (J2.rationalExp b)
          (fun j => scale * J3.rationalDot q (stored j).key)) := by
  obtain ⟨out, hrun, hweights, _, _, _⟩ := fromKV_weights_eq b M q scale stored birth
  exact ⟨out, hrun, mapped_actual_weights b M q scale stored birth hgrid hM hweights⟩

#print axioms readRows_framed
#print axioms readRows_eq_sourcePrefix
#print axioms rewindOutput_spec
#print axioms replay_framed
#print axioms fromKV_weights_eq
#print axioms weightList_values
#print axioms mapped_actual_weights
#print axioms fromKV_weight_ratios


end CoconutDecember.PEJ3OutputWeights

namespace CoconutDecember.PEJ3OutputWeightsDiagnostics

open I10 J3
open PEJ3ScoreTape (Cell Cursor encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3OutputWeights (Result replay fromKV)

private def prepared (words : List SignedWord) : Cursor :=
  ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩

private def observed (result : Option Result) : Option (List ℕ × ℕ × ℕ) :=
  result.map fun out => (out.weights.map PEJ3BitSubtract.value, out.rewindMoves, out.readMoves)

private def atEnd (words : List SignedWord) (result : Option Result) : Bool :=
  match result with
  | none => false
  | some out => decide (out.cursor = ⟨(encodeRows words).reverse, [Cell.endRows]⟩)

#guard observed (replay 1 2 8 (prepared [])) = some ([], 1, 0)
#guard atEnd [] (replay 1 2 8 (prepared []))

-- A shift of -1 is evaluated at the cutoff boundary.
private def boundary : List SignedWord := [(true, [false, true])]
#guard observed (replay 1 2 8 (prepared boundary)) = some ([3797248], 5, 4)
#guard atEnd boundary (replay 1 2 8 (prepared boundary))

-- The three frames have different widths. Their values exercise the
-- strict cutoff, the exact unit weight of padded negative zero, and Taylor.
private def literalRows : List SignedWord :=
  [(true, [false, false, true]), (true, [false, false]), (true, [true])]
#guard observed (replay 1 2 8 (prepared literalRows)) = some ([0, 10321920, 6260561], 13, 12)
#guard atEnd literalRows (replay 1 2 8 (prepared literalRows))
#guard (replay 1 2 8 ⟨[Cell.endRows, Cell.sign true], []⟩).isNone

-- A compact inclusive cache writes each row on its own birth grid.
-- The first two scores tie, including a zero V row.
private def query : Fin 1 → ℚ := ![1/2]
private def scoreScale : ℚ := 1
private def first : KV 1 1 := ⟨![1/2], ![-1/2]⟩
private def zero : KV 1 1 := ⟨![1/2], ![0]⟩
private def current : KV 1 1 := ⟨![-3/16], ![5/16]⟩
private def firstCache := writeCache 1 (Fin.elim0 : Fin 0 → KV 1 1) first
private def oldCache := writeCache 2 firstCache zero
private def mixedCache := writeCache 3 oldCache current
private def births : Fin 3 → ℕ := ![1, 2, 3]
private def mixedScores := PEJ3ScoreInput.scoreGrid query scoreScale mixedCache births
private def expectedShift : Fin 3 → ℤ := ![0, 0, -6]
private def mixedWeights := fromKV 1 8 query scoreScale mixedCache births
private def commonWeightDen := PEJ3TaylorBits.commonDen 16 8

#guard mixedScores.denominator = 16 ∧ List.ofFn mixedScores.shifted = [0, 0, -6] ∧
  (mixedCache 1).value 0 = 0 ∧ (mixedCache 2).key 0 = -1/4 ∧ (mixedCache 2).value 0 = 1/4
#guard
  match mixedWeights with
  | none => false
  | some out =>
    decide (out.weights = PEJ3WeightWords.weightList 1 16 8 expectedShift ∧
      out.rewindMoves = 16 ∧ out.readMoves = 15 ∧ out.cursor.right = [Cell.endRows])
#guard
  match mixedWeights with
  | none => false
  | some out =>
    let scores := fun j => scoreScale * rationalDot query (mixedCache j).key
    let rationals := out.weights.map fun w => (PEJ3BitSubtract.value w : ℚ) / (commonWeightDen : ℚ)
    decide (rationals = List.ofFn (expWeights (J2.rationalExp 1) scores) ∧
      rationals = [1, 1, 51657987097/75161927680])
#guard
  match PEJ3ScoreWorkTape.fromKV query scoreScale mixedCache births with
  | none => false
  | some out => decide (observed (replay 1 16 8 out.output) = observed mixedWeights)

private def singletonCache := writeCache 3 (Fin.elim0 : Fin 0 → KV 1 1) current
private def singletonBirth : Fin 1 → ℕ := fun _ => 3
private def singletonScores := PEJ3ScoreInput.scoreGrid query scoreScale singletonCache singletonBirth

#guard singletonScores.raw 0 = -2 ∧ singletonScores.shifted 0 = 0
#guard observed (fromKV 1 8 query scoreScale singletonCache singletonBirth) =
  some ([commonWeightDen], 5, 4)

end CoconutDecember.PEJ3OutputWeightsDiagnostics
