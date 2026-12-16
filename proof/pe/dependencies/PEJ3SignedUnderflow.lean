import PEJ3BorrowAlign
import PEJ3SignedSubtract

/-! A signed magnitude subtraction pass for equal input signs. Two source
heads start on their sign cells. Two distinct scratch heads start at the
left ends of their tapes. The separate output head starts at a writable
frame position. High zero bits are retained up to the longest magnitude. -/
namespace CoconutDecember.PEJ3SignedUnderflow

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3TapeWrite (writeRight writeRight_spec)
open PEJ3BorrowAlign (atStop magnitudeFrame padTo padTo_length padTo_value)
open PEJ3BitSubtract (digit value subtract subtractBits subtract_spec subtract_underflow subtract_success)
open PEJ3SignedSubtract (decode)

private def rewindSignFrom : List Cell → Cell → List Cell → Option (Cursor × ℕ)
  | past, Cell.sign negative, rest => some (⟨past, Cell.sign negative :: rest⟩, 0)
  | previous :: past, Cell.bit b, rest =>
    (rewindSignFrom past previous (Cell.bit b :: rest)).map
      fun (after, moves) => (after, moves + 1)
  | _, _, _ => none

/-- The head starts just after the written magnitude. Move once to the
left before inspecting a cell, then stop in place on the sign. -/
def rewindToSign (cursor : Cursor) : Option (Cursor × ℕ) :=
  match cursor.left with
  | [] => none
  | previous :: past =>
    (rewindSignFrom past previous cursor.right).map
      fun (after, moves) => (after, moves + 1)

private theorem rewindSignFrom_bits (bits : List Bool) (negative b : Bool) (past rest : List Cell) :
    rewindSignFrom (bits.map Cell.bit ++ Cell.sign negative :: past) (Cell.bit b) rest =
      some (⟨past, Cell.sign negative :: ((bits.map Cell.bit).reverse ++ Cell.bit b :: rest)⟩,
        bits.length+1) := by
  induction bits generalizing b rest with
  | nil => simp [rewindSignFrom]
  | cons a bits ih =>
    simp only [List.map_cons, List.cons_append, rewindSignFrom, ih, Option.map_some,
      List.reverse_cons, List.append_assoc, List.nil_append, List.length_cons]

private theorem rewindToSign_prefix (bits : List Bool) (negative : Bool) (past rest : List Cell) :
    rewindToSign ⟨bits.map Cell.bit ++ Cell.sign negative :: past, rest⟩ =
      some (⟨past, Cell.sign negative :: ((bits.map Cell.bit).reverse ++ rest)⟩,
        bits.length+1) := by
  cases bits with
  | nil => simp [rewindToSign, rewindSignFrom]
  | cons b bits =>
    simp only [List.map_cons, List.cons_append, rewindToSign, rewindSignFrom_bits,
      Option.map_some, List.reverse_cons, List.append_assoc, List.nil_append, List.length_cons]

theorem rewindToSign_framed (bits : List Bool) (negative : Bool) (past rest : List Cell) :
    rewindToSign ⟨(bits.map Cell.bit).reverse ++ (Cell.sign negative :: past), rest⟩ =
      some (⟨past, Cell.sign negative :: (bits.map Cell.bit ++ rest)⟩, bits.length+1) := by
  simpa only [List.map_reverse, List.reverse_reverse, List.length_reverse] using
    rewindToSign_prefix bits.reverse negative past rest

structure Redone where
  leftScratch : Cursor
  rightScratch : Cursor
  output : Cursor
  leftRewind : ℕ
  rightRewind : ℕ
  outputRewind : ℕ
  counts : PEJ3BorrowTape.Counts
  deriving DecidableEq, Repr

/-- Rewind both scratches and the trial result, update its sign, and
replay the same borrow pass with the scratch heads swapped. The two
returned scratch cursors keep their original tape identities. -/
def redo (first : PEJ3BorrowTape.Result) : Option Redone :=
  let (left, leftMoves) := PEJ3SourceLayoutCost.rewindToFront first.leftInput
  let (right, rightMoves) := PEJ3SourceLayoutCost.rewindToFront first.rightInput
  match rewindToSign first.output with
  | none => none
  | some (signCursor, outputMoves) =>
    let rewritten := PEJ3TapeWrite.writeRight (.sign true) signCursor
    (PEJ3BorrowTape.run right left rewritten false).map fun next =>
      ⟨next.rightInput, next.leftInput, next.output, leftMoves, rightMoves, outputMoves,
        next.counts⟩

/-- Retry on the actual trial buffer. The second pass overwrites its full
magnitude, so the original output suffix still starts at the head. -/
theorem redo_framed (xs ys trial : List Bool) (hwidth : xs.length = ys.length)
    (hTrial : trial.length = xs.length) (xRest yRest outPast outRest : List Cell)
    (borrow : Bool) (counts : PEJ3BorrowTape.Counts) :
    let expected := (subtractBits ys xs false).1
    redo ⟨PEJ3BorrowAlign.atStop xs [] xRest, PEJ3BorrowAlign.atStop ys [] yRest,
      ⟨(trial.map Cell.bit).reverse ++ Cell.sign false :: outPast, outRest⟩, borrow, counts⟩ =
      some ⟨PEJ3BorrowAlign.atStop xs [] xRest, PEJ3BorrowAlign.atStop ys [] yRest,
        ⟨(expected.map Cell.bit).reverse ++ Cell.sign true :: outPast, outRest⟩,
        xs.length, xs.length, xs.length+1, ⟨xs.length+1, xs.length+1, xs.length⟩⟩ := by
  have hDrop : (trial.map Cell.bit ++ outRest).drop xs.length = outRest := by
    rw [← hTrial, ← List.length_map (f := Cell.bit)]
    exact List.drop_left
  simp only [redo, PEJ3BorrowAlign.atStop, List.append_nil,
    PEJ3SourceLayoutCost.rewindToFront_spec, List.reverse_reverse, List.length_reverse,
    List.length_map, rewindToSign_framed, PEJ3TapeWrite.writeRight_spec, List.drop_one,
    List.tail_cons]
  rw [PEJ3BorrowTape.run_framed ys xs hwidth.symm]
  simp only [Option.map_some, hDrop, ← hwidth, hTrial, List.append_nil]

/-- Give the subtraction the same width in both directions. The first
borrow selects the reverse subtraction exactly when the difference
is negative. -/
def orderedWord (xs ys : List Bool) : Bool × List Bool :=
  let W := max xs.length ys.length
  let left := padTo W xs
  let right := padTo W ys
  let first := subtractBits left right false
  if first.2 then (true, (subtractBits right left false).1)
  else (false, first.1)

private theorem noBorrow_value (xs ys : List Bool) (hw : xs.length = ys.length)
    (hno : (subtractBits xs ys false).2 = false) :
    (value (subtractBits xs ys false).1 : ℤ) = (value xs : ℤ) - (value ys : ℤ) := by
  have hge : value ys ≤ value xs := by
    apply Nat.le_of_not_lt
    intro hlt
    have hb := (subtract_underflow xs ys false hw).2 (by simpa only [digit, Nat.add_zero] using hlt)
    simp only [subtract, hno, Bool.false_eq_true] at hb
  have hv := subtract_success xs ys false hw hno
  simp only [subtract, digit, Nat.add_zero] at hv
  rw [hv, Int.ofNat_sub hge]

theorem orderedWord_spec (xs ys : List Bool) :
    let out := orderedWord xs ys
    out.2.length = max xs.length ys.length ∧
      decode out.1 out.2 = (value xs : ℤ) - (value ys : ℤ) ∧
      (out.1 = true ↔ value xs < value ys) := by
  let W := max xs.length ys.length
  let left := padTo W xs
  let right := padTo W ys
  have hL : left.length = W := padTo_length W xs (le_max_left _ _)
  have hR : right.length = W := padTo_length W ys (le_max_right _ _)
  have hw := hL.trans hR.symm
  have hvL : value left = value xs := padTo_value W xs
  have hvR : value right = value ys := padTo_value W ys
  have hc : (subtractBits left right false).2 = true ↔ value xs < value ys := by
    simpa only [subtract, digit, Nat.add_zero, left, right, padTo_value] using
      subtract_underflow left right false hw
  have hl := (subtract_spec left right false hw).1.trans hL
  have hr := (subtract_spec right left false hw.symm).1.trans hR
  change let out := if (subtractBits left right false).2 then
        (true, (subtractBits right left false).1) else (false, (subtractBits left right false).1)
    out.2.length = W ∧ decode out.1 out.2 = (value xs:ℤ)-(value ys:ℤ) ∧
      (out.1 = true ↔ value xs < value ys)
  cases h : (subtractBits left right false).2
  · have hval := noBorrow_value left right hw h
    rw [hvL, hvR] at hval
    simp only [Bool.false_eq_true, if_false, decode]
    exact ⟨hl, hval, by simpa only [h, Bool.false_eq_true] using hc⟩
  · have hlt := hc.1 h
    have hrev : (subtractBits right left false).2 = false := by
      cases hb : (subtractBits right left false).2
      · rfl
      · have := (subtract_underflow right left false hw.symm).1 hb
        simp only [left, right, digit, Nat.add_zero, padTo_value] at this
        omega
    have hval := noBorrow_value right left hw.symm hrev
    rw [hvL, hvR] at hval
    simp only [if_true, decode]
    exact ⟨hr, by omega, by simpa only [h] using hc⟩

/-- For equal sign fields, a negative input sign reverses the magnitude
order. The output sign is determined by the signed difference. -/
theorem signedWord_spec (sign : Bool) (xs ys : List Bool) :
    let out := if sign then orderedWord ys xs else orderedWord xs ys
    out.2.length = max xs.length ys.length ∧
      decode out.1 out.2 = decode sign xs - decode sign ys ∧
      (out.1 = true ↔ decode sign xs - decode sign ys < 0) := by
  cases sign
  · obtain ⟨hlen, hval, hsign⟩ := orderedWord_spec xs ys
    change (orderedWord xs ys).2.length = max xs.length ys.length ∧
      decode (orderedWord xs ys).1 (orderedWord xs ys).2 = (value xs : ℤ) - (value ys : ℤ) ∧
      ((orderedWord xs ys).1 = true ↔ (value xs : ℤ) - (value ys : ℤ) < 0)
    exact ⟨hlen, hval, hsign.trans (by omega)⟩
  · obtain ⟨hlen, hval, hsign⟩ := orderedWord_spec ys xs
    change (orderedWord ys xs).2.length = max xs.length ys.length ∧
      decode (orderedWord ys xs).1 (orderedWord ys xs).2 = -(value xs : ℤ) - -(value ys : ℤ) ∧
      ((orderedWord ys xs).1 = true ↔ -(value xs : ℤ) - -(value ys : ℤ) < 0)
    exact ⟨hlen.trans (Nat.max_comm _ _), hval.trans (by omega), hsign.trans (by omega)⟩

theorem signedWord_same_sign_agrees (sign : Bool) (xs ys : List Bool) :
    let out := if sign then orderedWord ys xs else orderedWord xs ys
    let previous := PEJ3SignedSubtract.sub sign xs sign ys
    decode out.1 out.2 = decode previous.1 previous.2 :=
  (signedWord_spec sign xs ys).2.1.trans
    (PEJ3SignedSubtract.sub_spec sign xs sign ys).1.symm

theorem signedWord_zero_nonnegative (sign : Bool) (xs ys : List Bool)
    (h : decode sign xs = decode sign ys) :
    let out := if sign then orderedWord ys xs else orderedWord xs ys
    out.1 = false := by
  let out := if sign then orderedWord ys xs else orderedWord xs ys
  have hs := (signedWord_spec sign xs ys).2.2
  have hnon : ¬ out.1 = true := by
    intro ht
    have hlt := hs.1 ht
    rw [h, sub_self] at hlt
    exact (lt_irrefl _ hlt)
  cases hb : out.1
  · exact hb
  · exact (hnon hb).elim

/-- Logical cell visits, writes, and adjacent moves. Each cell crossed
during a rewind is charged one read. -/
structure TapeUse where
  reads : ℕ
  writes : ℕ
  moves : ℕ
  deriving DecidableEq, Repr

structure Result where
  leftInput : Cursor
  rightInput : Cursor
  leftScratch : Cursor
  rightScratch : Cursor
  output : Cursor
  reversed : Bool
  leftSource : TapeUse
  rightSource : TapeUse
  leftWork : TapeUse
  rightWork : TapeUse
  destination : TapeUse
  deriving DecidableEq, Repr

/-- The caller has already inspected and advanced past both signs.
Try the ordered magnitude difference with a provisional positive sign,
and use the actual final borrow to decide whether to replace it. -/
private def ordered (x y xWork yWork output : Cursor) : Option Result :=
  match PEJ3BorrowAlign.run x y xWork yWork (writeRight (.sign false) output) false with
  | none => none
  | some first =>
    let a := first.aligned
    let t := first.subtracted
    -- The alignment scan inspects both current source cells for every
    -- padded column and once at termination, even if one head is parked.
    let leftSource : TapeUse := ⟨t.counts.leftReads+1, 0, a.leftMoves+1⟩
    let rightSource : TapeUse := ⟨t.counts.rightReads+1, 0, a.rightMoves+1⟩
    let leftWork : TapeUse := ⟨a.leftRewind+t.counts.leftReads, a.writes, first.leftScratchMoves⟩
    let rightWork : TapeUse := ⟨a.rightRewind+t.counts.rightReads, a.writes, first.rightScratchMoves⟩
    let dest : TapeUse := ⟨0, t.counts.writes+2, t.counts.outputMoves+2⟩
    if t.borrow then
      (redo t).map fun r => ⟨a.leftInput, a.rightInput, r.leftScratch, r.rightScratch,
        writeRight .stop r.output, true, leftSource, rightSource,
        ⟨leftWork.reads+r.leftRewind+r.counts.rightReads, leftWork.writes,
          leftWork.moves+r.leftRewind+r.counts.rightMoves⟩,
        ⟨rightWork.reads+r.rightRewind+r.counts.leftReads, rightWork.writes,
          rightWork.moves+r.rightRewind+r.counts.leftMoves⟩,
        ⟨r.outputRewind, dest.writes+r.counts.writes+1,
          dest.moves+r.outputRewind+r.counts.outputMoves+1⟩⟩
    else some ⟨a.leftInput, a.rightInput, t.leftInput, t.rightInput,
      writeRight .stop t.output, false, leftSource, rightSource, leftWork, rightWork, dest⟩

private def swapRoles (r : Result) : Result :=
  ⟨r.rightInput, r.leftInput, r.rightScratch, r.leftScratch, r.output, r.reversed,
    r.rightSource, r.leftSource, r.rightWork, r.leftWork, r.destination⟩

/-- Enter at the two original sign cells. Equal negative signs reverse
the initial magnitude order. A retry can subsequently reverse that order
again, without changing which tape belongs to the original operand. -/
def run (x y xWork yWork output : Cursor) : Option Result :=
  match x.right, y.right with
  | .sign xNeg :: xs, .sign yNeg :: ys =>
    if xNeg = yNeg then
      let left : Cursor := ⟨.sign xNeg :: x.left, xs⟩
      let right : Cursor := ⟨.sign yNeg :: y.left, ys⟩
      if xNeg then (ordered right left yWork xWork output).map swapRoles
      else ordered left right xWork yWork output
    else none
  | _, _ => none

/-- List and cost specification of the five heads after a completed frame.
The two source prefixes already include the cells preceding the magnitude. -/
def framedResult (xs ys : List Bool) (word : Bool × List Bool)
    (xPast xRest yPast yRest xWorkRest yWorkRest outPast outRest : List Cell) : Result :=
  let W := max xs.length ys.length
  let sx := padTo W xs
  let sy := padTo W ys
  let workUse : TapeUse :=
    if word.1 then ⟨4*W+3, W+1, 5*W+2⟩ else ⟨2*W+2, W+1, 3*W+2⟩
  let destUse : TapeUse :=
    if word.1 then ⟨W+1, 2*W+3, 3*W+4⟩ else ⟨0, W+2, W+2⟩
  ⟨atStop xs xPast xRest, atStop ys yPast yRest,
    atStop sx [] (xWorkRest.drop (W+1)), atStop sy [] (yWorkRest.drop (W+1)),
    ⟨(encodeWord word).reverse ++ outPast, outRest.drop (W+2)⟩, word.1,
    ⟨W+2, 0, xs.length+1⟩, ⟨W+2, 0, ys.length+1⟩,
    workUse, workUse, destUse⟩

private theorem ordered_framed (xs ys : List Bool)
    (xp xt yp yt xw yw op ot : List Cell) :
    ordered ⟨xp,magnitudeFrame xs xt⟩ ⟨yp,magnitudeFrame ys yt⟩
        ⟨[],xw⟩ ⟨[],yw⟩ ⟨op,ot⟩ =
      some (framedResult xs ys (orderedWord xs ys) xp xt yp yt xw yw op ot) := by
  let W := max xs.length ys.length
  let px := padTo W xs
  let py := padTo W ys
  let trial := subtractBits px py false
  have hx : px.length = W := padTo_length W xs (Nat.le_max_left _ _)
  have hy : py.length = W := padTo_length W ys (Nat.le_max_right _ _)
  have hTrial : trial.1.length = W :=
    (PEJ3BitSubtract.subtract_spec px py false (hx.trans hy.symm)).1.trans hx
  obtain ⟨a, ha, hr⟩ := PEJ3BorrowAlign.run_framed xs ys false xp xt yp yt xw yw
    (.sign false :: op) (ot.drop 1)
  rw [PEJ3BorrowAlign.align_framed xs ys] at ha
  cases ha
  rw [ordered, writeRight_spec, hr]
  have hDrops : (ot.drop 1).drop W = ot.drop (W+1) := by
    rw [List.drop_drop, Nat.add_comm 1]
  have hDrops' : (ot.drop (W+1)).drop 1 = ot.drop (W+2) := by
    rw [List.drop_drop, Nat.add_assoc]
  dsimp only [W, px, py, trial] at hx hy hTrial hDrops hDrops'
  rw [hDrops]
  dsimp only
  by_cases hb : (subtractBits (padTo (max xs.length ys.length) xs)
      (padTo (max xs.length ys.length) ys) false).2 = true
  · rw [if_pos hb]
    have hRedo := redo_framed px py trial.1
      (show px.length = py.length from hx.trans hy.symm)
      (show trial.1.length = px.length from hTrial.trans hx.symm)
      (xw.drop (W+1)) (yw.drop (W+1)) op (ot.drop (W+1)) trial.2
      ⟨W+1,W+1,W⟩
    dsimp only [W, px, py, trial] at hRedo
    rw [hRedo]
    simp [framedResult, orderedWord, hb, writeRight_spec, hDrops', encodeWord,
      List.reverse_append, List.append_assoc, PEJ3BorrowAlign.Result.leftScratchMoves,
      PEJ3BorrowAlign.Result.rightScratchMoves, PEJ3BorrowTape.Counts.leftMoves,
      PEJ3BorrowTape.Counts.rightMoves, PEJ3BorrowTape.Counts.outputMoves, hx]
    repeat' constructor <;> omega
  · rw [if_neg hb]
    simp [framedResult, orderedWord, hb, writeRight_spec, hDrops', encodeWord,
      List.reverse_append, List.append_assoc, PEJ3BorrowAlign.Result.leftScratchMoves,
      PEJ3BorrowAlign.Result.rightScratchMoves, PEJ3BorrowTape.Counts.leftMoves,
      PEJ3BorrowTape.Counts.rightMoves, PEJ3BorrowTape.Counts.outputMoves]
    repeat' constructor <;> omega

/-- The reference word for equal input signs. -/
def sameSignWord (negative : Bool) (xs ys : List Bool) : Bool × List Bool :=
  if negative then orderedWord ys xs else orderedWord xs ys

theorem run_framed (negative : Bool) (xs ys : List Bool)
    (xp xt yp yt xw yw op ot : List Cell) :
    run ⟨xp, encodeWord (negative,xs) ++ xt⟩ ⟨yp, encodeWord (negative,ys) ++ yt⟩
        ⟨[],xw⟩ ⟨[],yw⟩ ⟨op,ot⟩ =
      some (framedResult xs ys (sameSignWord negative xs ys)
        (.sign negative :: xp) xt (.sign negative :: yp) yt xw yw op ot) := by
  cases negative
  · simpa [run, encodeWord, magnitudeFrame, sameSignWord, List.append_assoc] using
      ordered_framed xs ys (.sign false :: xp) xt (.sign false :: yp) yt xw yw op ot
  · have h := congrArg (Option.map swapRoles)
      (ordered_framed ys xs (.sign true :: yp) yt (.sign true :: xp) xt yw xw op ot)
    simpa [run, encodeWord, magnitudeFrame, sameSignWord, swapRoles, framedResult,
      List.append_assoc, Nat.max_comm] using h
/-- The completed tape contains the signed difference at full padded width.
The sign is negative exactly for a strictly negative difference. -/
theorem run_same_sign (negative : Bool) (xs ys : List Bool)
    (xp xt yp yt xw yw op ot : List Cell) {result : Result}
    (hRun : run ⟨xp, encodeWord (negative,xs) ++ xt⟩ ⟨yp, encodeWord (negative,ys) ++ yt⟩
        ⟨[],xw⟩ ⟨[],yw⟩ ⟨op,ot⟩ = some result) :
    let W := max xs.length ys.length
    ∃ word : Bool × List Bool,
      result.output = ⟨(encodeWord word).reverse ++ op, ot.drop (W+2)⟩ ∧
      word.2.length = W ∧ result.reversed = word.1 ∧
      decode word.1 word.2 = decode negative xs - decode negative ys ∧
      (word.1 = true ↔ decode negative xs - decode negative ys < 0) ∧
      (decode negative xs = decode negative ys → word.1 = false) ∧
      decode word.1 word.2 =
        decode (PEJ3SignedSubtract.sub negative xs negative ys).1
          (PEJ3SignedSubtract.sub negative xs negative ys).2 := by
  rw [run_framed] at hRun
  cases hRun
  obtain ⟨hWidth, hValue, hSign⟩ := signedWord_spec negative xs ys
  exact ⟨sameSignWord negative xs ys, rfl, hWidth, rfl, hValue, hSign,
    signedWord_zero_nonnegative negative xs ys, signedWord_same_sign_agrees negative xs ys⟩

/-- Bounds on logical reads, writes and adjacent movements. W is the
padded magnitude width. The five head moves sum to at most 15W+10. -/
theorem run_cost (negative : Bool) (xs ys : List Bool)
    (xp xt yp yt xw yw op ot : List Cell) {result : Result}
    (hRun : run ⟨xp, encodeWord (negative,xs) ++ xt⟩ ⟨yp, encodeWord (negative,ys) ++ yt⟩
        ⟨[],xw⟩ ⟨[],yw⟩ ⟨op,ot⟩ = some result) :
    let W := max xs.length ys.length
    result.leftSource = ⟨W+2, 0, xs.length+1⟩ ∧
    result.rightSource = ⟨W+2, 0, ys.length+1⟩ ∧
    result.leftWork.reads ≤ 4*W+3 ∧ result.rightWork.reads ≤ 4*W+3 ∧
    result.leftWork.writes = W+1 ∧ result.rightWork.writes = W+1 ∧
    result.leftWork.moves ≤ 5*W+2 ∧ result.rightWork.moves ≤ 5*W+2 ∧
    result.destination.reads ≤ W+1 ∧ result.destination.writes ≤ 2*W+3 ∧
    result.destination.moves ≤ 3*W+4 ∧
    result.leftSource.moves + result.rightSource.moves + result.leftWork.moves +
      result.rightWork.moves + result.destination.moves ≤ 15*W+10 := by
  rw [run_framed] at hRun
  cases hRun
  have hx := Nat.le_max_left xs.length ys.length
  have hy := Nat.le_max_right xs.length ys.length
  cases h : (sameSignWord negative xs ys).1 <;>
    simp only [framedResult, h, Bool.false_eq_true, if_false, if_true, eq_self, true_and] <;>
    repeat' constructor <;> omega

#print axioms rewindToSign_framed
#print axioms redo_framed
#print axioms orderedWord_spec
#print axioms signedWord_spec
#print axioms signedWord_same_sign_agrees
#print axioms signedWord_zero_nonnegative
#print axioms run_framed
#print axioms run_same_sign
#print axioms run_cost

end CoconutDecember.PEJ3SignedUnderflow

namespace CoconutDecember.PEJ3SignedUnderflowDiagnostics

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3SignedUnderflow (TapeUse Result run)

private def blank : Cursor := ⟨[], []⟩

private def signedFrame (negative : Bool) (bits : List Bool) (past tail : List Cell) : Cursor :=
  ⟨past, encodeWord (negative, bits) ++ tail⟩

private def stopped (bits : List Bool) (past tail : List Cell) : Cursor :=
  ⟨(bits.map Cell.bit).reverse ++ past, Cell.stop :: tail⟩

private def matchesUse (actual : TapeUse) (reads writes moves : ℕ) : Bool :=
  decide (actual.reads = reads ∧ actual.writes = writes ∧ actual.moves = moves)

private def matchesCounts (out : Result) (leftWidth rightWidth width : ℕ) (retry : Bool) : Bool :=
  let workReads := if retry then 4*width+3 else 2*width+2
  let workMoves := if retry then 5*width+2 else 3*width+2
  decide (out.reversed = retry) &&
    matchesUse out.leftSource (width+2) 0 (leftWidth+1) &&
    matchesUse out.rightSource (width+2) 0 (rightWidth+1) &&
    matchesUse out.leftWork workReads (width+1) workMoves &&
    matchesUse out.rightWork workReads (width+1) workMoves &&
    (if retry then matchesUse out.destination (width+1) (2*width+3) (3*width+4)
      else matchesUse out.destination 0 (width+2) (width+2))

private def sameSign (negative : Bool) (xs ys resultBits : List Bool) (retry : Bool) : Bool :=
  match run (signedFrame negative xs [] []) (signedFrame negative ys [] []) blank blank blank with
  | none => false
  | some out =>
    matchesCounts out xs.length ys.length resultBits.length retry &&
      decide (out.output = ⟨(encodeWord (retry, resultBits)).reverse, []⟩)

private def eight : List Bool := [false, false, false, true]
private def one : List Bool := [true]
private def seven : List Bool := [true, true, true, false]

-- The negative input case tries the original right magnitude first.
#guard sameSign false eight one seven false
#guard sameSign false one eight seven true
#guard sameSign true one eight seven false
#guard sameSign true eight one seven true

-- Equal magnitudes emit positive zero, preserving the wider frame.
#guard sameSign true [] (List.replicate 12 false) (List.replicate 12 false) false
#guard sameSign true [] [] [] false

-- With one minus thirty-two, the retry rewrites the sign and propagates
-- the replacement borrow through five low cells. Each cursor retains
-- its surrounding cells, including the scratch suffixes.
#guard
  let xs := [true]
  let ys := [false, false, false, false, false, true]
  let paddedX := [true, false, false, false, false, false]
  let resultBits := [true, true, true, true, true, false]
  let xPast := [Cell.origin]
  let yPast := [Cell.sign true, Cell.origin]
  let xTail := [Cell.endRows, Cell.bit false]
  let yTail := [Cell.sign true]
  let xScratchTail := [Cell.origin, Cell.sign true]
  let yScratchTail := [Cell.endRows, Cell.bit true]
  let outPast := [Cell.bit true, Cell.origin]
  let outTail := [Cell.endRows, Cell.sign true]
  let xWork : Cursor := ⟨[], List.replicate 7 (Cell.bit true) ++ xScratchTail⟩
  let yWork : Cursor := ⟨[], List.replicate 7 (Cell.bit false) ++ yScratchTail⟩
  let dst := signedFrame false ys outPast outTail
  match run (signedFrame false xs xPast xTail) (signedFrame false ys yPast yTail) xWork yWork dst with
  | none => false
  | some out =>
    matchesCounts out 1 6 6 true &&
      decide (out.leftInput = stopped xs (Cell.sign false :: xPast) xTail ∧
        out.rightInput = stopped ys (Cell.sign false :: yPast) yTail) &&
      decide (out.leftScratch = stopped paddedX [] xScratchTail ∧
        out.rightScratch = stopped ys [] yScratchTail) &&
      decide (out.output = ⟨(encodeWord (true, resultBits)).reverse ++ outPast, outTail⟩)

#guard (run (signedFrame false one [] []) (signedFrame true eight [] []) blank blank blank).isNone
#guard (run (signedFrame true [] [] []) (signedFrame false [false] [] []) blank blank blank).isNone

end CoconutDecember.PEJ3SignedUnderflowDiagnostics
