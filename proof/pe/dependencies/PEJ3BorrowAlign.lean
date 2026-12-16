import PEJ3BorrowTape
import PEJ3SourceLayoutCost
import PEJ3BinaryWidths

/-! Align little-endian magnitude frames on separate scratch tapes and
pass their rewound heads to the equal-width J.3 borrow pass. Source
heads start at the first magnitude or stop cell, and both scratch heads
start at the left end of their finite tapes. -/
namespace CoconutDecember.PEJ3BorrowAlign

open PEJ3ScoreTape (Cell Cursor)
open PEJ3TapeWrite (writeRight writeRight_spec)
open PEJ3BitSubtract (digit subtractBits value)

structure Written where
  leftInput : Cursor
  rightInput : Cursor
  leftWritten : Cursor
  rightWritten : Cursor
  leftMoves : ℕ
  rightMoves : ℕ
  writes : ℕ
  deriving DecidableEq, Repr

def padTo (width : ℕ) (bits : List Bool) : List Bool :=
  bits ++ List.replicate (width-bits.length) false

/-- Walk the two adjacent magnitudes, holding a source at its stop while
the other still has a bit. Each work head writes one cell per column,
including the common stop. -/
def scan : (x y xWork yWork : Cursor) → Option Written
  | x@⟨_, Cell.stop :: _⟩, y@⟨_, Cell.stop :: _⟩, xWork, yWork =>
    some ⟨x, y, writeRight Cell.stop xWork, writeRight Cell.stop yWork, 0, 0, 1⟩
  | ⟨xPast, Cell.bit a :: xRest⟩, ⟨yPast, Cell.bit b :: yRest⟩, xWork, yWork => do
    let out ← scan ⟨Cell.bit a :: xPast, xRest⟩ ⟨Cell.bit b :: yPast, yRest⟩
      (writeRight (Cell.bit a) xWork) (writeRight (Cell.bit b) yWork)
    return { out with
      leftMoves := out.leftMoves + 1
      rightMoves := out.rightMoves + 1
      writes := out.writes + 1 }
  | ⟨xPast, Cell.bit a :: xRest⟩, ⟨yPast, Cell.stop :: yRest⟩, xWork, yWork => do
    let out ← scan ⟨Cell.bit a :: xPast, xRest⟩ ⟨yPast, Cell.stop :: yRest⟩
      (writeRight (Cell.bit a) xWork) (writeRight (Cell.bit false) yWork)
    return { out with leftMoves := out.leftMoves + 1, writes := out.writes + 1 }
  | ⟨xPast, Cell.stop :: xRest⟩, ⟨yPast, Cell.bit b :: yRest⟩, xWork, yWork => do
    let out ← scan ⟨xPast, Cell.stop :: xRest⟩ ⟨Cell.bit b :: yPast, yRest⟩
      (writeRight (Cell.bit false) xWork) (writeRight (Cell.bit b) yWork)
    return { out with rightMoves := out.rightMoves + 1, writes := out.writes + 1 }
  | _, _, _, _ => none
termination_by x y _ _ => x.right.length + y.right.length
decreasing_by all_goals simp_wf <;> omega

private theorem padTo_succ_cons (width : ℕ) (b : Bool) (bits : List Bool) :
    padTo (width+1) (b :: bits) = b :: padTo width bits := by
  simp [padTo]

private theorem padTo_succ_nil (width : ℕ) :
    padTo (width+1) [] = false :: padTo width [] := by
  simp [padTo, List.replicate_succ]

/-- The source heads end at their stops. Each scratch head writes the
common padded width plus one, preserving any suffix beyond those cells. -/
theorem scan_framed (xs ys : List Bool)
    (xPast xRest yPast yRest xWorkPast xWorkRest yWorkPast yWorkRest : List Cell) :
    let W := max xs.length ys.length
    scan ⟨xPast, xs.map Cell.bit ++ Cell.stop :: xRest⟩
      ⟨yPast, ys.map Cell.bit ++ Cell.stop :: yRest⟩
      ⟨xWorkPast, xWorkRest⟩ ⟨yWorkPast, yWorkRest⟩ =
      some ⟨⟨(xs.map Cell.bit).reverse ++ xPast, Cell.stop :: xRest⟩,
        ⟨(ys.map Cell.bit).reverse ++ yPast, Cell.stop :: yRest⟩,
        ⟨((padTo W xs).map Cell.bit ++ [Cell.stop]).reverse ++ xWorkPast,
          xWorkRest.drop (W+1)⟩,
        ⟨((padTo W ys).map Cell.bit ++ [Cell.stop]).reverse ++ yWorkPast,
          yWorkRest.drop (W+1)⟩,
        xs.length, ys.length, W+1⟩ := by
  induction xs generalizing ys xPast yPast xWorkPast xWorkRest yWorkPast yWorkRest with
  | nil =>
    induction ys generalizing yPast xWorkPast xWorkRest yWorkPast yWorkRest with
    | nil =>
      simp only [List.map_nil, List.nil_append]
      rw [scan]
      simp [padTo, writeRight_spec]
    | cons b ys ih =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append, List.length_nil,
        Nat.zero_max, List.length_cons]
      have ht := ih (Cell.bit b :: yPast) (Cell.bit false :: xWorkPast) (xWorkRest.drop 1)
        (Cell.bit b :: yWorkPast) (yWorkRest.drop 1)
      simp only [List.map_nil, List.nil_append] at ht
      rw [scan, writeRight_spec, writeRight_spec, ht]
      simp [padTo_succ_nil, padTo_succ_cons, List.reverse_append, List.append_assoc]
  | cons a xs ih =>
    cases ys with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append, List.length_nil,
        Nat.max_zero, List.length_cons]
      have ht := ih [] (Cell.bit a :: xPast) yPast
        (Cell.bit a :: xWorkPast) (xWorkRest.drop 1) (Cell.bit false :: yWorkPast) (yWorkRest.drop 1)
      simp only [List.map_nil, List.nil_append] at ht
      rw [scan, writeRight_spec, writeRight_spec, ht]
      simp [padTo_succ_nil, padTo_succ_cons, List.reverse_append, List.append_assoc]
    | cons b ys =>
      simp only [List.map_cons, List.cons_append, List.length_cons, Nat.succ_max_succ]
      rw [scan, writeRight_spec, writeRight_spec, ih]
      simp [padTo_succ_cons, List.reverse_append, List.append_assoc]

theorem padTo_length (width : ℕ) (bits : List Bool) (h : bits.length ≤ width) :
    (padTo width bits).length = width := by
  simp only [padTo, List.length_append, List.length_replicate]
  omega

theorem padTo_value (width : ℕ) (bits : List Bool) : value (padTo width bits) = value bits := by
  have hz (n : ℕ) : value (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, value, digit, ih]
  rw [padTo, PEJ3BinaryWidths.value_append, hz, Nat.mul_zero, Nat.add_zero]

/-- Recover the nonnegative residue from the borrow balance and range. -/
theorem value_eq_mod_of_balance (a b residue W : ℕ) (incoming borrowed : Bool)
    (hbalance : a + 2^W * digit borrowed = b + digit incoming + residue)
    (hrange : residue < 2^W) :
    residue = (a + 2^W - (b + digit incoming)) % (2^W) := by
  cases borrowed
  · rw [show digit false = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hbalance
    have h : a + 2^W - (b + digit incoming) = 2^W + residue := by omega
    rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt hrange]
  · rw [show digit true = 1 from rfl, Nat.mul_one] at hbalance
    have h : a + 2^W - (b + digit incoming) = residue := by omega
    rw [h, Nat.mod_eq_of_lt hrange]

#print axioms scan_framed
#print axioms padTo_length
#print axioms padTo_value
#print axioms value_eq_mod_of_balance

structure Aligned where
  leftInput : Cursor
  rightInput : Cursor
  leftScratch : Cursor
  rightScratch : Cursor
  leftMoves : ℕ
  rightMoves : ℕ
  writes : ℕ
  leftRewind : ℕ
  rightRewind : ℕ
  deriving DecidableEq, Repr

/-- Fit the original magnitude frames in two independent scratch tapes.
The scratch heads start at the left boundary, where they will return
after writing the padded magnitudes and their stops. -/
def align (x y xWork yWork : Cursor) : Option Aligned :=
  if xWork.left.isEmpty && yWork.left.isEmpty then
    (scan x y xWork yWork).map fun out =>
      let (leftScratch, leftRewind) := PEJ3SourceLayoutCost.rewindToFront out.leftWritten
      let (rightScratch, rightRewind) := PEJ3SourceLayoutCost.rewindToFront out.rightWritten
      ⟨out.leftInput, out.rightInput, leftScratch, rightScratch, out.leftMoves, out.rightMoves,
        out.writes, leftRewind, rightRewind⟩
  else none

def magnitudeFrame (bits : List Bool) (rest : List Cell) : List Cell :=
  bits.map Cell.bit ++ Cell.stop :: rest

def atStop (bits : List Bool) (past rest : List Cell) : Cursor :=
  ⟨(bits.map Cell.bit).reverse ++ past, Cell.stop :: rest⟩

/-- Each input head reaches its own stop. Both scratch tapes hold a
width-W frame, and their untouched right suffixes are preserved. -/
theorem align_framed (xs ys : List Bool)
    (xPast xRest yPast yRest xWorkRest yWorkRest : List Cell) :
    let W := max xs.length ys.length
    align ⟨xPast, magnitudeFrame xs xRest⟩ ⟨yPast, magnitudeFrame ys yRest⟩
        ⟨[], xWorkRest⟩ ⟨[], yWorkRest⟩ =
      some ⟨atStop xs xPast xRest, atStop ys yPast yRest,
        ⟨[], magnitudeFrame (padTo W xs) (xWorkRest.drop (W+1))⟩,
        ⟨[], magnitudeFrame (padTo W ys) (yWorkRest.drop (W+1))⟩,
        xs.length, ys.length, W+1, W+1, W+1⟩ := by
  have hx := padTo_length (max xs.length ys.length) xs (Nat.le_max_left _ _)
  have hy := padTo_length (max xs.length ys.length) ys (Nat.le_max_right _ _)
  dsimp only
  simp only [align, List.isEmpty_nil, Bool.and_self, if_true, magnitudeFrame, atStop,
    scan_framed, List.append_nil, Option.map_some, PEJ3SourceLayoutCost.rewindToFront_spec,
    List.reverse_reverse, List.length_reverse, List.length_append, List.length_map,
    List.length_singleton, List.append_assoc, List.singleton_append, hx, hy]

structure Result where
  aligned : Aligned
  subtracted : PEJ3BorrowTape.Result
  deriving DecidableEq, Repr

def Result.leftScratchMoves (result : Result) : ℕ :=
  result.aligned.writes + result.aligned.leftRewind + result.subtracted.counts.leftMoves

def Result.rightScratchMoves (result : Result) : ℕ :=
  result.aligned.writes + result.aligned.rightRewind + result.subtracted.counts.rightMoves

/-- The subtractor receives the two actual scratch heads after rewind. -/
def run (x y xWork yWork output : Cursor) (borrow : Bool) : Option Result :=
  match align x y xWork yWork with
  | none => none
  | some aligned =>
    (PEJ3BorrowTape.run aligned.leftScratch aligned.rightScratch output borrow).map fun result =>
      ⟨aligned, result⟩

/-- Exact bit output, borrow, and tape cursors for unequal or equal framed
widths. The copied scratch frames are the operands of the borrow pass. -/
theorem run_framed (xs ys : List Bool) (borrow : Bool)
    (xPast xRest yPast yRest xWorkRest yWorkRest outPast outRest : List Cell) :
    let W := max xs.length ys.length
    let left := padTo W xs
    let right := padTo W ys
    let leftRest := xWorkRest.drop (W+1)
    let rightRest := yWorkRest.drop (W+1)
    let expected := subtractBits left right borrow
    ∃ staged,
      align ⟨xPast, magnitudeFrame xs xRest⟩ ⟨yPast, magnitudeFrame ys yRest⟩
        ⟨[], xWorkRest⟩ ⟨[], yWorkRest⟩ = some staged ∧
      run ⟨xPast, magnitudeFrame xs xRest⟩ ⟨yPast, magnitudeFrame ys yRest⟩
        ⟨[], xWorkRest⟩ ⟨[], yWorkRest⟩ ⟨outPast, outRest⟩ borrow =
      some ⟨staged, ⟨atStop left [] leftRest, atStop right [] rightRest,
        ⟨(expected.1.map Cell.bit).reverse ++ outPast, outRest.drop W⟩,
        expected.2, ⟨W+1, W+1, W⟩⟩⟩ := by
  have hx := padTo_length (max xs.length ys.length) xs (Nat.le_max_left _ _)
  have hy := padTo_length (max xs.length ys.length) ys (Nat.le_max_right _ _)
  have ha := align_framed xs ys xPast xRest yPast yRest xWorkRest yWorkRest
  dsimp only at ha ⊢
  refine ⟨_, ha, ?_⟩
  rw [run, ha]
  have hSub := PEJ3BorrowTape.run_framed
    (padTo (max xs.length ys.length) xs) (padTo (max xs.length ys.length) ys)
    (hx.trans hy.symm) borrow [] (xWorkRest.drop (max xs.length ys.length+1))
    [] (yWorkRest.drop (max xs.length ys.length+1)) outPast outRest
  dsimp only at hSub
  simp only [magnitudeFrame, hSub, Option.map_some, atStop, hx]

/-- The end-to-end move count charges both scratch writes, both rewinds,
and the borrow pass. Non-moving stop checks are not head movements. -/
theorem run_head_moves (xs ys : List Bool) (borrow : Bool)
    (xPast xRest yPast yRest xWorkRest yWorkRest outPast outRest : List Cell) {result : Result}
    (hRun : run ⟨xPast, magnitudeFrame xs xRest⟩ ⟨yPast, magnitudeFrame ys yRest⟩
        ⟨[], xWorkRest⟩ ⟨[], yWorkRest⟩ ⟨outPast, outRest⟩ borrow = some result) :
    let W := max xs.length ys.length
    result.aligned.leftMoves = xs.length ∧ result.aligned.rightMoves = ys.length ∧
    result.leftScratchMoves = 3*W+2 ∧ result.rightScratchMoves = 3*W+2 ∧
    result.subtracted.counts.outputMoves = W ∧
    result.aligned.leftMoves + result.aligned.rightMoves + result.leftScratchMoves +
      result.rightScratchMoves + result.subtracted.counts.outputMoves ≤ 9*W+4 := by
  obtain ⟨staged, ha, hr⟩ :=
    run_framed xs ys borrow xPast xRest yPast yRest xWorkRest yWorkRest outPast outRest
  rw [align_framed xs ys] at ha
  cases ha
  rw [hRun] at hr
  cases hr
  have hx := Nat.le_max_left xs.length ys.length
  have hy := Nat.le_max_right xs.length ys.length
  simp only [Result.leftScratchMoves, Result.rightScratchMoves, PEJ3BorrowTape.Counts.leftMoves,
    PEJ3BorrowTape.Counts.rightMoves, PEJ3BorrowTape.Counts.outputMoves, eq_self, true_and]
  constructor
  · omega
  constructor <;> omega

/-- Read the bits written immediately to the left of a finished output
head. This decoder is for stating the arithmetic postcondition. -/
def outputBits (width : ℕ) (tape : Cursor) : List Bool :=
  (tape.left.take width).reverse.filterMap fun
    | .bit b => some b
    | _ => none

private theorem outputBits_written (bits : List Bool) (past rest : List Cell) :
    outputBits bits.length ⟨(bits.map Cell.bit).reverse ++ past, rest⟩ = bits := by
  have hLen : (bits.map Cell.bit).reverse.length = bits.length := by simp
  have hTake : ((bits.map Cell.bit).reverse ++ past).take bits.length =
      (bits.map Cell.bit).reverse := by
    rw [← hLen]
    exact List.take_left
  simp only [outputBits, hTake, List.reverse_reverse, List.filterMap_map]
  induction bits with
  | nil => rfl
  | cons b bits ih => simp

/-- Arithmetic for the actual emitted cells. The Boolean result is
unsigned underflow after subtracting the original right magnitude and
the incoming borrow. The written value is in the width-W residue range. -/
theorem run_arithmetic (xs ys : List Bool) (borrow : Bool)
    (xPast xRest yPast yRest xWorkRest yWorkRest outPast outRest : List Cell) {result : Result}
    (hRun : run ⟨xPast, magnitudeFrame xs xRest⟩ ⟨yPast, magnitudeFrame ys yRest⟩
        ⟨[], xWorkRest⟩ ⟨[], yWorkRest⟩ ⟨outPast, outRest⟩ borrow = some result) :
    let W := max xs.length ys.length
    let bits := outputBits W result.subtracted.output
    bits.length = W ∧ value bits < 2^W ∧
      value xs + 2^W * digit result.subtracted.borrow = value ys + digit borrow + value bits ∧
      (result.subtracted.borrow = true ↔ value xs < value ys + digit borrow) ∧
      value bits = (value xs + 2^W - (value ys + digit borrow)) % 2^W := by
  let W := max xs.length ys.length
  let left := padTo W xs
  let right := padTo W ys
  have hx : left.length = W := padTo_length W xs (Nat.le_max_left _ _)
  have hy : right.length = W := padTo_length W ys (Nat.le_max_right _ _)
  obtain ⟨staged, _, hr⟩ :=
    run_framed xs ys borrow xPast xRest yPast yRest xWorkRest yWorkRest outPast outRest
  rw [hRun] at hr
  cases hr
  have hb := PEJ3BorrowTape.run_framed left right (hx.trans hy.symm) borrow
    [] (xWorkRest.drop (W+1)) [] (yWorkRest.drop (W+1)) outPast outRest
  obtain ⟨hLen, hBalance, hBorrow⟩ := PEJ3BorrowTape.run_arithmetic left right
    (hx.trans hy.symm) borrow [] (xWorkRest.drop (W+1)) [] (yWorkRest.drop (W+1))
    outPast outRest hb
  have hWidth : (subtractBits left right borrow).1.length = W := hLen.trans hx
  have hBits := outputBits_written (subtractBits left right borrow).1 outPast (outRest.drop W)
  rw [hWidth] at hBits
  have hRange : value (subtractBits left right borrow).1 < 2^W := by
    simpa only [hWidth] using PEJ3BitSubtract.value_lt_pow (subtractBits left right borrow).1
  dsimp only
  change (outputBits W _).length = W ∧ _
  rw [hBits]
  have hValX : value left = value xs := padTo_value W xs
  have hValY : value right = value ys := padTo_value W ys
  have hBalance' : value xs + 2^W * digit (subtractBits left right borrow).2 =
      value ys + digit borrow + value (subtractBits left right borrow).1 := by
    simpa only [hx, hValX, hValY] using hBalance
  have hBorrow' : (subtractBits left right borrow).2 = true ↔ value xs < value ys + digit borrow := by
    simpa only [hValX, hValY] using hBorrow
  exact ⟨hWidth, hRange, hBalance', hBorrow',
    value_eq_mod_of_balance _ _ _ W borrow _ hBalance' hRange⟩

#print axioms align_framed
#print axioms run_framed
#print axioms run_head_moves
#print axioms run_arithmetic

end CoconutDecember.PEJ3BorrowAlign

namespace CoconutDecember.PEJ3BorrowAlignDiagnostics

open PEJ3ScoreTape (Cell Cursor)
open PEJ3BorrowAlign (Result run)

private def blank : Cursor := ⟨[], []⟩

private def framed (bits : List Bool) (past suffix : List Cell) : Cursor :=
  ⟨past, bits.map Cell.bit ++ Cell.stop :: suffix⟩

private def stopped (bits : List Bool) (past suffix : List Cell) : Cursor :=
  ⟨(bits.map Cell.bit).reverse ++ past, Cell.stop :: suffix⟩

private def countsMatch (out : Result) (leftWidth rightWidth width : ℕ) : Bool :=
  let a := out.aligned
  let c := out.subtracted.counts
  decide (a.leftMoves = leftWidth ∧ a.rightMoves = rightWidth) &&
    decide (a.writes = width+1 ∧ a.leftRewind = width+1 ∧ a.rightRewind = width+1) &&
    decide (c.leftReads = width+1 ∧ c.rightReads = width+1 ∧ c.writes = width) &&
    decide (c.leftMoves = width ∧ c.rightMoves = width ∧ c.outputMoves = width) &&
    decide (out.leftScratchMoves = 3*width+2 ∧ out.rightScratchMoves = 3*width+2)

private def plain (xs ys resultBits : List Bool) (incoming expectedBorrow : Bool) : Bool :=
  match run (framed xs [] []) (framed ys [] []) blank blank blank incoming with
  | none => false
  | some out =>
    countsMatch out xs.length ys.length resultBits.length &&
      decide (out.subtracted.output = ⟨(resultBits.map Cell.bit).reverse, []⟩ ∧
        out.subtracted.borrow = expectedBorrow)

#guard
  match run (framed [] [] [Cell.endRows]) (framed [] [] [Cell.origin])
      ⟨[], [Cell.bit true, Cell.endRows]⟩ ⟨[], [Cell.bit false, Cell.sign true]⟩
      ⟨[Cell.origin], [Cell.stop]⟩ true with
  | none => false
  | some out =>
    countsMatch out 0 0 0 &&
      decide (out.aligned.leftInput = framed [] [] [Cell.endRows] ∧
        out.aligned.rightInput = framed [] [] [Cell.origin]) &&
      decide (out.aligned.leftScratch = framed [] [] [Cell.endRows] ∧
        out.aligned.rightScratch = framed [] [] [Cell.sign true]) &&
      decide (out.subtracted.output = ⟨[Cell.origin], [Cell.stop]⟩ ∧ out.subtracted.borrow)

-- The exhausted source sits on its stop while the other source moves.
#guard plain [] [false, false, true] [true, true, false] true true
#guard plain [false, false, true] [] [true, true, false] true false

-- Equal values retain the longer original width, including its high zeros.
#guard plain [true, false, false, false] [true, false] [false, false, false, false] false false
#guard plain [true] [false, true] [true, true] false true

-- The short source for one is padded in scratch, while its original stop
-- and suffix remain in place. The result of eight minus one replaces the
-- four writable cells of an existing output frame.
#guard
  let xs := [false, false, false, true]
  let ys := [true]
  let yPad := [true, false, false, false]
  let leftPast := [Cell.sign false, Cell.origin]
  let rightPast := [Cell.sign true]
  let leftRest := [Cell.bit false, Cell.endRows]
  let rightRest := [Cell.origin]
  let xScratchRest := [Cell.origin, Cell.sign true]
  let yScratchRest := [Cell.endRows, Cell.bit true]
  let outputRest := [Cell.endRows, Cell.sign false]
  let xWork : Cursor := ⟨[], List.replicate 5 (Cell.bit true) ++ xScratchRest⟩
  let yWork : Cursor := ⟨[], List.replicate 5 (Cell.bit false) ++ yScratchRest⟩
  let dst := framed [false, false, false, true] [Cell.origin] outputRest
  match run (framed xs leftPast leftRest) (framed ys rightPast rightRest) xWork yWork dst false with
  | none => false
  | some out =>
    countsMatch out 4 1 4 &&
      decide (out.aligned.leftInput = stopped xs leftPast leftRest ∧
        out.aligned.rightInput = stopped ys rightPast rightRest) &&
      decide (out.aligned.leftScratch = framed xs [] xScratchRest ∧
        out.aligned.rightScratch = framed yPad [] yScratchRest) &&
      decide (out.subtracted.leftInput = stopped xs [] xScratchRest ∧
        out.subtracted.rightInput = stopped yPad [] yScratchRest) &&
      decide (out.subtracted.output = stopped [true, true, true, false] [Cell.origin] outputRest ∧
        out.subtracted.borrow = false)

#guard (run ⟨[], [Cell.sign true, Cell.stop]⟩ (framed [] [] []) blank blank blank false).isNone
#guard (run (framed [true] [] []) ⟨[], [Cell.bit false]⟩ blank blank blank false).isNone

end CoconutDecember.PEJ3BorrowAlignDiagnostics
