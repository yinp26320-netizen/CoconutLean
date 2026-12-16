import PEJ3SignedUnderflow
import PEJ3OppositeAdd
import PEJ3ScoreWorkTape
import PEJ3OutputWeights

/-! The second score pass runs the two signed subtraction branches directly
on framed source and destination tapes. Each call restores the maximum head
and the scratch heads, so the next row can reuse them. -/

namespace CoconutDecember.PEJ3PhysicalDiff

open PEJ3ScoreTape
open PEJ3ScoreBitInput (SignedWord decodeSigned)
open PEJ3SourceLayoutCost (rewindToFront rewindToFront_spec)
open PEJ3ScratchStage (advanceOrigin advanceOrigin_at)
open PEJ3BorrowAlign (padTo padTo_length)

structure Moves where
  rows : Nat
  maximum : Nat
  rowWork : Nat
  maxWork : Nat
  output : Nat
  deriving DecidableEq, Repr

def Moves.then (first rest : Moves) : Moves :=
  ⟨first.rows + rest.rows, first.maximum + rest.maximum,
    first.rowWork + rest.rowWork, first.maxWork + rest.maxWork, first.output + rest.output⟩

def Moves.total (moves : Moves) : Nat :=
  moves.rows + moves.maximum + moves.rowWork + moves.maxWork + moves.output

structure Result where
  rows : Cursor
  maximum : Cursor
  rowWork : Cursor
  maxWork : Cursor
  output : Cursor
  moves : Moves
  deriving DecidableEq, Repr

private def nextRow (cursor : Cursor) : Option Cursor :=
  match cursor.right with
  | .stop :: rest => some ⟨.stop :: cursor.left, rest⟩
  | _ => none

private def finish (rows maximum rowWork maxWork output : Cursor)
    (rowMoves maxMoves rowWorkMoves maxWorkMoves outputMoves : Nat) : Option Result := do
  let next ← nextRow rows
  let (restored, back) ← PEJ3MaxTape.rewind maximum
  return ⟨next, restored, rowWork, maxWork, output,
    ⟨rowMoves + 1, 1 + maxMoves + back, rowWorkMoves, maxWorkMoves, outputMoves⟩⟩

/-- Start on a row sign and the maximum's origin. Inspect both actual signs
and let the selected program write the result directly to the output tape. -/
def run (rows maximum rowWork maxWork output : Cursor) : Option Result :=
  match advanceOrigin maximum with
  | none => none
  | some maxSign =>
    match rows.right, maxSign.right with
    | .sign rowNeg :: _, .sign maxNeg :: _ =>
      if rowNeg = maxNeg then do
        let result ← PEJ3SignedUnderflow.run rows maxSign rowWork maxWork output
        let (rowScratch, rowBack) := rewindToFront result.leftScratch
        let (maxScratch, maxBack) := rewindToFront result.rightScratch
        finish result.leftInput result.rightInput rowScratch maxScratch result.output
          result.leftSource.moves result.rightSource.moves (result.leftWork.moves + rowBack)
          (result.rightWork.moves + maxBack) result.destination.moves
      else do
        let result ← PEJ3OppositeAdd.run rows maxSign output
        finish result.left result.right rowWork maxWork result.dst result.leftMoves result.rightMoves
          0 0 result.writes
    | _, _ => none

/-- These words specify the emitted frames. In particular the same-sign
branch retains the padded width and an opposite-sign zero may be signed. -/
def rowWord (row best : SignedWord) : SignedWord :=
  if row.1 = best.1 then PEJ3SignedUnderflow.sameSignWord row.1 row.2 best.2
  else PEJ3SignedSubtract.sub row.1 row.2 best.1 best.2

def scratchFrame (row best : SignedWord) (old : List Cell) : List Cell :=
  if row.1 = best.1 then
    let width := max row.2.length best.2.length
    (padTo width row.2).map Cell.bit ++ Cell.stop :: old.drop (width + 1)
  else old

/-- Same-sign work counts include rewinding the two scratch heads. The
opposite-sign branch streams directly and leaves both scratch tapes alone. -/
def rowMoves (row best : SignedWord) : Moves :=
  let width := max row.2.length best.2.length
  let same := row.1 = best.1
  let retry := (rowWord row best).1
  let work := if same then (if retry then 5*width+2 else 3*width+2) + width else 0
  let output := if same then
      if retry then 3*width+4 else width+2
    else (encodeWord (rowWord row best)).length
  ⟨row.2.length+2, 2*(best.2.length+2), work, work, output⟩

private def beforeStop (word : SignedWord) : List Cell :=
  Cell.sign word.1 :: word.2.map Cell.bit

private theorem rewindMaximum (word : SignedWord) (past rest : List Cell) :
    PEJ3MaxTape.rewind ⟨(beforeStop word).reverse ++ Cell.origin :: past, .stop :: rest⟩ =
      some (⟨past, .origin :: (encodeWord word ++ rest)⟩, word.2.length+2) := by
  have h : Cell.origin ∉ beforeStop word := by simp [beforeStop]
  simpa [beforeStop, encodeWord, List.append_assoc, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm] using PEJ3MaxTape.rewind_frame (beforeStop word) past (.stop :: rest) h

private theorem finish_framed (row best : SignedWord) (past rest maxPast maxRest : List Cell)
    (rowWork maxWork output : Cursor) (rowWorkMoves maxWorkMoves outputMoves : Nat) :
    finish ⟨(row.2.map Cell.bit).reverse ++ .sign row.1 :: past, .stop :: rest⟩
        ⟨(best.2.map Cell.bit).reverse ++ .sign best.1 :: .origin :: maxPast, .stop :: maxRest⟩
        rowWork maxWork output (row.2.length+1) (best.2.length+1)
        rowWorkMoves maxWorkMoves outputMoves =
      some ⟨⟨(encodeWord row).reverse ++ past, rest⟩,
        ⟨maxPast, .origin :: (encodeWord best ++ maxRest)⟩, rowWork, maxWork, output,
        ⟨row.2.length+2, 2*(best.2.length+2), rowWorkMoves, maxWorkMoves, outputMoves⟩⟩ := by
  have hRow : (row.2.map Cell.bit).reverse ++ .sign row.1 :: past =
      (beforeStop row).reverse ++ past := by simp [beforeStop, List.append_assoc]
  have hMax : (best.2.map Cell.bit).reverse ++ .sign best.1 :: .origin :: maxPast =
      (beforeStop best).reverse ++ .origin :: maxPast := by simp [beforeStop, List.append_assoc]
  rw [hRow, hMax]
  simp only [finish, nextRow, rewindMaximum, bind, Option.bind]
  have hFrame : encodeWord row = beforeStop row ++ [Cell.stop] := by
    simp [beforeStop, encodeWord]
  rw [hFrame, List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append]
  have hm : 1 + (best.2.length + 1) + (best.2.length + 2) =
      2 * (best.2.length + 2) := by omega
  rw [hm]
  rfl

theorem rowWord_decodes (row best : SignedWord) :
    decodeSigned (rowWord row best) = decodeSigned row - decodeSigned best := by
  rcases row with ⟨x, xs⟩
  rcases best with ⟨y, ys⟩
  by_cases h : x = y
  · subst y
    simp only [rowWord]
    exact (PEJ3SignedUnderflow.signedWord_spec x xs ys).2.1
  · simp only [rowWord, if_neg h]
    exact (PEJ3SignedSubtract.sub_spec x xs y ys).1

/-- Exact row endpoints and adjacent movements. The destination head
advances beyond the emitted stop cell even if the branch revisits cells. -/
theorem run_framed (row best : SignedWord)
    (past rest maxPast maxRest rowWorkRest maxWorkRest outPast outRest : List Cell) :
    run ⟨past, encodeWord row ++ rest⟩ ⟨maxPast, .origin :: (encodeWord best ++ maxRest)⟩
        ⟨[], rowWorkRest⟩ ⟨[], maxWorkRest⟩ ⟨outPast, outRest⟩ =
      some ⟨⟨(encodeWord row).reverse ++ past, rest⟩,
        ⟨maxPast, .origin :: (encodeWord best ++ maxRest)⟩,
        ⟨[], scratchFrame row best rowWorkRest⟩, ⟨[], scratchFrame best row maxWorkRest⟩,
        ⟨(encodeWord (rowWord row best)).reverse ++ outPast,
          outRest.drop (encodeWord (rowWord row best)).length⟩, rowMoves row best⟩ := by
  rcases row with ⟨x, xs⟩
  rcases best with ⟨y, ys⟩
  by_cases h : x = y
  · subst y
    have hRun := PEJ3SignedUnderflow.run_framed x xs ys
      past rest (.origin :: maxPast) maxRest rowWorkRest maxWorkRest outPast outRest
    simp only [run, advanceOrigin_at, encodeWord, List.cons_append]
    simp only [if_true]
    simp only [encodeWord, List.cons_append] at hRun
    rw [hRun]
    have hWidth := (PEJ3SignedUnderflow.signedWord_spec x xs ys).1
    change (PEJ3SignedUnderflow.sameSignWord x xs ys).2.length =
      max xs.length ys.length at hWidth
    have hx := padTo_length (max xs.length ys.length) xs (Nat.le_max_left _ _)
    have hy := padTo_length (max xs.length ys.length) ys (Nat.le_max_right _ _)
    simp only [bind, Option.bind, PEJ3SignedUnderflow.framedResult, PEJ3BorrowAlign.atStop,
      List.append_nil, rewindToFront_spec, List.reverse_reverse, List.length_reverse,
      List.length_map, hx, hy]
    rw [finish_framed (x, xs) (x, ys)]
    have hMax : max ys.length xs.length = max xs.length ys.length := Nat.max_comm _ _
    cases hRetry : (PEJ3SignedUnderflow.sameSignWord x xs ys).1 <;>
      simp [rowWord, scratchFrame, rowMoves, hRetry, hWidth, hMax, encodeWord,
        List.cons_append, Nat.add_assoc]
  · have hRun := PEJ3OppositeAdd.run_framed x y xs ys h past rest (.origin :: maxPast)
      maxRest outPast outRest
    simp only [run, advanceOrigin_at, encodeWord, List.cons_append]
    rw [if_neg h]
    simp only [encodeWord, List.cons_append] at hRun
    rw [hRun]
    simp only [bind, Option.bind]
    have hCount : (encodeWord (PEJ3SignedSubtract.sub x xs y ys)).length =
        max xs.length ys.length + PEJ3BitSubtract.digit (PEJ3BitAdd.addWithCarry xs ys false).2 + 2 := by
      rw [encodeWord_length]
      simp only [PEJ3SignedSubtract.sub, if_neg h, PEJ3BitAdd.add]
      exact congrArg (· + 2) (PEJ3BitAdd.addWithCarry_spec xs ys false).2.1
    rw [← hCount]
    rw [finish_framed (x, xs) (y, ys)]
    have h' : y ≠ x := Ne.symm h
    simp [rowWord, scratchFrame, rowMoves, h, h', encodeWord, List.cons_append]

/-- N is the row count already known by the caller. Check the terminal
cell after N operations. The recursion carries the returned physical heads. -/
def scan (n : Nat) (rows maximum rowWork maxWork output : Cursor) : Option Result :=
  match n with
  | 0 =>
    if rows.right.head? = some Cell.endRows then
      some ⟨rows, maximum, rowWork, maxWork, PEJ3TapeWrite.writeRight .endRows output,
        ⟨0, 0, 0, 0, 1⟩⟩
    else none
  | n + 1 => do
    let next ← run rows maximum rowWork maxWork output
    let tail ← scan n next.rows next.maximum next.rowWork next.maxWork next.output
    return { tail with moves := next.moves.then tail.moves }

def shiftedWords (words : List SignedWord) (best : SignedWord) : List SignedWord :=
  words.map (fun row => rowWord row best)

def scanMoves (words : List SignedWord) (best : SignedWord) : Moves :=
  words.foldr (fun row tail => (rowMoves row best).then tail) ⟨0, 0, 0, 0, 1⟩

/-- Starting on framed rows and a reusable maximum, the physical row
read reaches its terminator and the output is the framed differences. -/
theorem scan_framed (words : List SignedWord) (best : SignedWord)
    (past maxPast maxRest rowWorkRest maxWorkRest outPast : List Cell) :
    ∃ rowSuffix maxSuffix,
      scan words.length ⟨past, encodeRows words ++ [Cell.endRows]⟩
        ⟨maxPast, .origin :: (encodeWord best ++ maxRest)⟩
        ⟨[], rowWorkRest⟩ ⟨[], maxWorkRest⟩ ⟨outPast, []⟩ =
        some ⟨⟨(encodeRows words).reverse ++ past, [Cell.endRows]⟩,
          ⟨maxPast, .origin :: (encodeWord best ++ maxRest)⟩,
          ⟨[], rowSuffix⟩, ⟨[], maxSuffix⟩,
          ⟨(encodeRows (shiftedWords words best) ++ [Cell.endRows]).reverse ++ outPast, []⟩,
          scanMoves words best⟩ := by
  induction words generalizing past rowWorkRest maxWorkRest outPast with
  | nil =>
    refine ⟨rowWorkRest, maxWorkRest, ?_⟩
    simp [scan, encodeRows, shiftedWords, scanMoves, PEJ3TapeWrite.writeRight]
  | cons row words ih =>
    obtain ⟨rowSuffix, maxSuffix, ht⟩ :=
      ih ((encodeWord row).reverse ++ past) (scratchFrame row best rowWorkRest)
        (scratchFrame best row maxWorkRest) ((encodeWord (rowWord row best)).reverse ++ outPast)
    refine ⟨rowSuffix, maxSuffix, ?_⟩
    simp only [List.length_cons, encodeRows_cons, List.append_assoc, scan]
    rw [run_framed]
    simp only [List.drop_nil]
    change (do
      let tail ← scan words.length ⟨(encodeWord row).reverse ++ past, encodeRows words ++ [Cell.endRows]⟩
        ⟨maxPast, .origin :: (encodeWord best ++ maxRest)⟩
        ⟨[], scratchFrame row best rowWorkRest⟩ ⟨[], scratchFrame best row maxWorkRest⟩
        ⟨(encodeWord (rowWord row best)).reverse ++ outPast, []⟩
      pure { tail with moves := (rowMoves row best).then tail.moves }) = _
    rw [ht]
    simp only [shiftedWords, List.map_cons, encodeRows_cons, List.reverse_append, List.append_assoc,
      scanMoves, List.foldr_cons]
    rfl

theorem scan_decodes (words : List SignedWord) (best : SignedWord) :
    (shiftedWords words best).map decodeSigned =
      words.map (fun row => decodeSigned row - decodeSigned best) := by
  rw [shiftedWords, List.map_map]
  apply List.map_congr_left
  intro row _
  exact rowWord_decodes row best

/-- Padded widths can differ from the packed replay, with equal signed
decoded differences for every row. -/
theorem scan_agrees (words : List SignedWord) (best : SignedWord) :
    (shiftedWords words best).map decodeSigned =
      (PEJ3ScoreBitShift.subRows words best).map decodeSigned := by
  rw [scan_decodes, PEJ3ScoreBitShift.subRows_values]

#print axioms scan_framed
#print axioms scan_decodes
#print axioms scan_agrees

theorem rowMoves_total_le (row best : SignedWord) :
    (rowMoves row best).total ≤ 18*(max row.2.length best.2.length)+14 := by
  let W := max row.2.length best.2.length
  have hr : row.2.length ≤ W := Nat.le_max_left _ _
  have hb : best.2.length ≤ W := Nat.le_max_right _ _
  by_cases hsame : row.1 = best.1
  · cases hre : (rowWord row best).1 <;>
      simp [rowMoves, Moves.total, hsame, hre, ← show W = max row.2.length best.2.length from rfl] <;>
      omega
  · have hw : (rowWord row best).2.length ≤ W+1 := by
      simpa [rowWord, hsame, W] using
        (PEJ3SignedSubtract.sub_spec row.1 row.2 best.1 best.2).2.1
    simp [rowMoves, Moves.total, hsame, encodeWord_length,
      ← show W = max row.2.length best.2.length from rfl]
    omega

theorem Moves.total_then (first rest : Moves) :
    (first.then rest).total = first.total + rest.total := by
  dsimp [Moves.then, Moves.total]
  omega

/-- The final endRows write contributes one output move. -/
theorem scanMoves_total (words : List SignedWord) (best : SignedWord) :
    (scanMoves words best).total = (words.map fun row => (rowMoves row best).total).sum+1 := by
  induction words with
  | nil => rfl
  | cons row tail ih =>
      change ((rowMoves row best).then (scanMoves tail best)).total =
        (rowMoves row best).total + (tail.map fun row => (rowMoves row best).total).sum + 1
      rw [Moves.total_then, ih]
      omega

theorem scanMoves_sources (words : List SignedWord) (best : SignedWord) :
    (scanMoves words best).rows = (encodeRows words).length ∧
      (scanMoves words best).maximum = words.length*(2*(best.2.length+2)) := by
  induction words with
  | nil => simp [scanMoves, encodeRows]
  | cons row tail ih =>
      change ((rowMoves row best).then (scanMoves tail best)).rows = _ ∧
        ((rowMoves row best).then (scanMoves tail best)).maximum = _
      simp [Moves.then, rowMoves, ih.1, ih.2, Nat.succ_mul, Nat.add_comm]

theorem scanMoves_total_by_widths (words : List SignedWord) (best : SignedWord) :
    (scanMoves words best).total ≤
      18*(words.map fun row => max row.2.length best.2.length).sum + 14*words.length + 1 := by
  rw [scanMoves_total]
  apply Nat.add_le_add_right
  induction words with
  | nil => simp
  | cons row tail ih =>
      have hrow := rowMoves_total_le row best
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem scanMoves_total_le (words : List SignedWord) (best : SignedWord) (W : ℕ)
    (hrows : ∀ row ∈ words, row.2.length ≤ W) (hbest : best.2.length ≤ W) :
    (scanMoves words best).total ≤ words.length*(18*W+14)+1 := by
  rw [scanMoves_total]
  apply Nat.add_le_add_right
  calc
    _ ≤ (words.map fun _ => 18*W+14).sum := by
      apply List.sum_le_sum
      intro row hrow
      have hW : max row.2.length best.2.length ≤ W := by
        have := hrows row hrow
        omega
      exact (rowMoves_total_le row best).trans (by omega)
    _ = _ := by simp

#print axioms rowMoves_total_le
#print axioms Moves.total_then
#print axioms scanMoves_total
#print axioms scanMoves_sources
#print axioms scanMoves_total_by_widths
#print axioms scanMoves_total_le

/-- The second-pass entry uses the row and maximum cursors supplied by
the caller. Two reusable arithmetic scratch tapes begin at their left edges. -/
def fromCursors (n : Nat) (rows maximum : Cursor) : Option Result :=
  scan n rows maximum ⟨[], []⟩ ⟨[], []⟩ PEJ3ScoreWorkTape.startOutput

/-- Compare the two second-pass entrances on the same original frames.
The physical output is read with the existing score reader. -/
theorem scan_replaces_workTape (words : List SignedWord) (best : SignedWord) :
    ∃ physical reference,
      fromCursors words.length (PEJ3ScoreTapeReplay.startRows words) (PEJ3MaxTape.initial best) =
        some physical ∧ PEJ3ScoreWorkTape.run words best = some reference ∧
      physical.rows = reference.rows ∧ physical.maximum = reference.maximum ∧
      (PEJ3OutputWeights.readRows decodeSigned (rewindToFront physical.output).1).map Prod.fst =
        some (reference.shifted.map decodeSigned) := by
  obtain ⟨_, _, hPhysical⟩ := scan_framed words best [] [] [] [] [] []
  obtain ⟨_, _, hReference⟩ := PEJ3ScoreWorkTape.run_framed words best
  simp only [List.append_nil] at hPhysical
  refine ⟨_, _, hPhysical, hReference, rfl, rfl, ?_⟩
  simp only [PEJ3OutputWeights.rewindOutput_spec, PEJ3OutputWeights.readRows_framed,
    Option.map_some, scan_agrees]

/-- The emitted tape also feeds the existing weight replay directly.
The coefficients and exponential recipe are the same for both streams. -/
theorem scan_replays_weights (words : List SignedWord) (best : SignedWord) (b D M : Nat) :
    ∃ physical replay,
      fromCursors words.length (PEJ3ScoreTapeReplay.startRows words) (PEJ3MaxTape.initial best) =
        some physical ∧ PEJ3OutputWeights.replay b D M physical.output = some replay ∧
      replay.weights = (PEJ3ScoreBitShift.subRows words best).map
        (fun w => PEJ3WeightWords.word b (decodeSigned w) D M) := by
  obtain ⟨_, _, hPhysical⟩ := scan_framed words best [] [] [] [] [] []
  simp only [List.append_nil] at hPhysical
  refine ⟨_, _, hPhysical, PEJ3OutputWeights.replay_framed b D M _, ?_⟩
  change (shiftedWords words best).map _ = _
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map fun z => PEJ3WeightWords.word b z D M) (scan_agrees words best)

/-- Each successful scan from well-framed cursors reports the branchwise
sum of the five adjacent-move counters, including the final endRows write
A common width bound W gives the stated total. -/
theorem scan_moves (words : List SignedWord) (best : SignedWord) (W : Nat)
    (hrows : ∀ row ∈ words, row.2.length ≤ W) (hbest : best.2.length ≤ W)
    (past maxPast maxRest rowWorkRest maxWorkRest outPast : List Cell) {result : Result}
    (h : scan words.length ⟨past, encodeRows words ++ [Cell.endRows]⟩
          ⟨maxPast, .origin :: (encodeWord best ++ maxRest)⟩
          ⟨[], rowWorkRest⟩ ⟨[], maxWorkRest⟩ ⟨outPast, []⟩ = some result) :
    result.moves = scanMoves words best ∧ result.moves.total ≤ words.length * (18*W+14) + 1 := by
  obtain ⟨_, _, hScan⟩ := scan_framed words best past maxPast maxRest rowWorkRest maxWorkRest outPast
  rw [hScan] at h
  cases h
  exact ⟨rfl, scanMoves_total_le words best W hrows hbest⟩

#print axioms rewindMaximum
#print axioms finish_framed
#print axioms rowWord_decodes
#print axioms run_framed
#print axioms scan_replaces_workTape
#print axioms scan_replays_weights
#print axioms scan_moves

private def mixedRows : List SignedWord :=
  [(false, [true]), (true, [false, false]), (false, [true, false, true]), (false, [true, true])]

private def paddedBest : SignedWord := (false, [true, true, false])

private def mix := fromCursors mixedRows.length
  (PEJ3ScoreTapeReplay.startRows mixedRows) (PEJ3MaxTape.initial paddedBest)

#guard (mix.map Result.moves) = some ⟨16, 40, 48, 48, 29⟩
#guard (mix.map Result.maximum) = some (PEJ3MaxTape.initial paddedBest)
#guard (mix.bind fun out =>
  (PEJ3OutputWeights.readRows decodeSigned (rewindToFront out.output).1).map Prod.fst) =
    some [-2, -3, 2, 0]
#guard (fromCursors 1 (PEJ3ScoreTapeReplay.startRows [(true, [false, false])])
    (PEJ3MaxTape.initial (false, []))).map Result.output =
      some ⟨[.endRows, .stop, .bit false, .bit false, .sign true], []⟩
#guard (fromCursors 0 (PEJ3ScoreTapeReplay.startRows []) (PEJ3MaxTape.initial paddedBest)).map
    Result.moves = some ⟨0, 0, 0, 0, 1⟩
#guard fromCursors 1 (PEJ3ScoreTapeReplay.startRows []) (PEJ3MaxTape.initial paddedBest) = none

end CoconutDecember.PEJ3PhysicalDiff
