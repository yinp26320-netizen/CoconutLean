import PEJ3BitSubtract
import PEJ3TapeWrite

/-! One borrow pass on two equal-width little-endian magnitude frames.
Each input head starts at the first magnitude cell, or its stop if empty.
The borrow is a Boolean control state. The result head starts at the
first writable magnitude cell. The input stops are inspected in place
and the result stop, if reserved by the caller, stays in place too. -/
namespace CoconutDecember.PEJ3BorrowTape

open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (digit subtract subtractBits value)

structure Counts where
  leftReads : ℕ
  rightReads : ℕ
  writes : ℕ
  deriving DecidableEq, Repr

-- Every successful nonterminal transition moves all three heads once.
def Counts.leftMoves (counts : Counts) : ℕ := counts.writes
def Counts.rightMoves (counts : Counts) : ℕ := counts.writes
def Counts.outputMoves (counts : Counts) : ℕ := counts.writes

structure Result where
  leftInput : Cursor
  rightInput : Cursor
  output : Cursor
  borrow : Bool
  counts : Counts
  deriving DecidableEq, Repr

/-- Reuse the single-digit transition of the reference subtractor. -/
private def subtractCell (x y borrow : Bool) : Bool × Bool :=
  let one := subtractBits [x] [y] borrow
  (one.1.headD false, one.2)

private theorem subtractBits_cons (x y borrow : Bool) (xs ys : List Bool) :
    subtractBits (x :: xs) (y :: ys) borrow =
      let digitResult := subtractCell x y borrow
      let tail := subtractBits xs ys digitResult.2
      (digitResult.1 :: tail.1, tail.2) := rfl

private def scan :
    (xCells yCells xPast yPast : List Cell) → Cursor → Bool → Option Result
  | .bit x :: xs, .bit y :: ys, xPast, yPast, output, borrow =>
    let digitResult := subtractCell x y borrow
    let nextOutput := PEJ3TapeWrite.writeRight (.bit digitResult.1) output
    (scan xs ys (.bit x :: xPast) (.bit y :: yPast) nextOutput digitResult.2).map
      fun result => { result with counts :=
        ⟨result.counts.leftReads + 1, result.counts.rightReads + 1, result.counts.writes + 1⟩ }
  | .stop :: xs, .stop :: ys, xPast, yPast, output, borrow =>
    some ⟨⟨xPast, .stop :: xs⟩, ⟨yPast, .stop :: ys⟩, output, borrow, ⟨1, 1, 0⟩⟩
  | _, _, _, _, _, _ => none

/-- Read the two current input cells. For a pair of bits, emit one bit
and move each head right once. A simultaneous stop returns the borrow
without moving a head. Other cell pairs fail. -/
def run (x y output : Cursor) (borrow : Bool) : Option Result :=
  scan x.right y.right x.left y.left output borrow

/-- Exact output tape, final borrow, and counts for complete matched
frames. Reconstructing each input from its final cursor gives its
original cells. The destination overwrites exactly the result width. -/
theorem run_framed (xs ys : List Bool) (hwidth : xs.length = ys.length) (borrow : Bool)
    (xPast xRest yPast yRest outPast outRest : List Cell) :
    let expected := subtractBits xs ys borrow
    run ⟨xPast, xs.map Cell.bit ++ Cell.stop :: xRest⟩
        ⟨yPast, ys.map Cell.bit ++ Cell.stop :: yRest⟩ ⟨outPast, outRest⟩ borrow =
      some ⟨⟨(xs.map Cell.bit).reverse ++ xPast, Cell.stop :: xRest⟩,
        ⟨(ys.map Cell.bit).reverse ++ yPast, Cell.stop :: yRest⟩,
        ⟨(expected.1.map Cell.bit).reverse ++ outPast, outRest.drop xs.length⟩,
        expected.2, ⟨xs.length + 1, xs.length + 1, xs.length⟩⟩ := by
  induction xs generalizing ys borrow xPast yPast outPast outRest with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at hwidth
  | cons x xs ih =>
    cases ys with
    | nil => simp at hwidth
    | cons y ys =>
      have hTail : xs.length = ys.length := by simpa using hwidth
      have h := ih ys hTail (subtractCell x y borrow).2 (Cell.bit x :: xPast)
        (Cell.bit y :: yPast) (Cell.bit (subtractCell x y borrow).1 :: outPast)
        (outRest.drop 1)
      simp only [run] at h
      simp only [run, List.map_cons, List.cons_append, scan, subtractBits_cons,
        PEJ3TapeWrite.writeRight_spec, h, Option.map_some, List.reverse_cons,
        List.append_assoc, List.nil_append, List.drop_drop, List.length_cons,
        Nat.add_comm 1]

/-- Each input reads its magnitude and one stop. Each result bit writes
one cell and advances the three heads by one cell each. -/
theorem run_counts (xs ys : List Bool) (hwidth : xs.length = ys.length) (borrow : Bool)
    (xPast xRest yPast yRest : List Cell) (out : Cursor) {observed : Result}
    (hRun : run ⟨xPast, xs.map Cell.bit ++ Cell.stop :: xRest⟩
        ⟨yPast, ys.map Cell.bit ++ Cell.stop :: yRest⟩ out borrow = some observed) :
    observed.counts.leftReads = xs.length + 1 ∧
      observed.counts.rightReads = xs.length + 1 ∧
      observed.counts.writes = xs.length ∧
      observed.counts.leftMoves = xs.length ∧
      observed.counts.rightMoves = xs.length ∧
      observed.counts.outputMoves = xs.length := by
  obtain ⟨outPast, outRest⟩ := out
  rw [run_framed xs ys hwidth] at hRun
  cases hRun
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- With a preallocated result frame of the same width, its stop and
everything to its right are preserved and the result head stops there. -/
theorem run_output_stop (xs ys : List Bool) (hwidth : xs.length = ys.length) (borrow : Bool)
    (xPast xRest yPast yRest outPast oldBits outRest : List Cell)
    (hBuffer : oldBits.length = xs.length) :
    let expected := subtractBits xs ys borrow
    run ⟨xPast, xs.map Cell.bit ++ Cell.stop :: xRest⟩
        ⟨yPast, ys.map Cell.bit ++ Cell.stop :: yRest⟩
        ⟨outPast, oldBits ++ Cell.stop :: outRest⟩ borrow =
      some ⟨⟨(xs.map Cell.bit).reverse ++ xPast, Cell.stop :: xRest⟩,
        ⟨(ys.map Cell.bit).reverse ++ yPast, Cell.stop :: yRest⟩,
        ⟨(expected.1.map Cell.bit).reverse ++ outPast, Cell.stop :: outRest⟩,
        expected.2, ⟨xs.length + 1, xs.length + 1, xs.length⟩⟩ := by
  dsimp only
  rw [run_framed xs ys hwidth]
  have hDrop : (oldBits ++ Cell.stop :: outRest).drop xs.length =
      Cell.stop :: outRest := by
    rw [← hBuffer]
    exact List.drop_left
  rw [hDrop]

/-- The last control state detects unsigned underflow including the
initial borrow. The result has the reference width and balance law. -/
theorem run_arithmetic (xs ys : List Bool) (hwidth : xs.length = ys.length) (borrow : Bool)
    (xPast xRest yPast yRest outPast outRest : List Cell) {observed : Result}
    (hRun : run ⟨xPast, xs.map Cell.bit ++ Cell.stop :: xRest⟩
        ⟨yPast, ys.map Cell.bit ++ Cell.stop :: yRest⟩ ⟨outPast, outRest⟩ borrow =
      some observed) :
    let bits := (subtractBits xs ys borrow).1
    bits.length = xs.length ∧
      value xs + 2 ^ xs.length * digit observed.borrow = value ys + digit borrow + value bits ∧
      (observed.borrow = true ↔ value xs < value ys + digit borrow) := by
  rw [run_framed xs ys hwidth] at hRun
  cases hRun
  exact ⟨(PEJ3BitSubtract.subtract_spec xs ys borrow hwidth).1,
    (PEJ3BitSubtract.subtract_spec xs ys borrow hwidth).2.2,
    PEJ3BitSubtract.subtract_underflow xs ys borrow hwidth⟩

#print axioms run_framed
#print axioms run_counts
#print axioms run_output_stop
#print axioms run_arithmetic

end CoconutDecember.PEJ3BorrowTape

namespace CoconutDecember.PEJ3BorrowTapeDiagnostics

open PEJ3ScoreTape (Cell Cursor)
open PEJ3BorrowTape (Result run)

private def operand (bits : List Bool) (past suffix : List Cell) : Cursor :=
  ⟨past, bits.map Cell.bit ++ Cell.stop :: suffix⟩

private def stopped (bits : List Bool) (past suffix : List Cell) : Cursor :=
  ⟨(bits.map Cell.bit).reverse ++ past, Cell.stop :: suffix⟩

#guard
  let x := operand [] [Cell.sign true] [Cell.endRows]
  let y := operand [] [Cell.origin] [Cell.bit true]
  let dst : Cursor := ⟨[Cell.sign false], [Cell.endRows]⟩
  let expected : Result := ⟨x, y, dst, true, ⟨1, 1, 0⟩⟩
  decide (run x y dst true = some expected)

-- Subtracting one from eight borrows through three low cells. The
-- destination overwrites four existing cells and leaves its suffix in place.
#guard
  let xs := [false, false, false, true]
  let ys := [true, false, false, false]
  let leftPrefix := [Cell.sign false, Cell.origin]
  let rightPrefix := [Cell.sign true]
  let leftSuffix := [Cell.bit false, Cell.endRows]
  let rightSuffix := [Cell.origin]
  let dst : Cursor := ⟨[Cell.origin], [Cell.bit false, Cell.bit false, Cell.bit false,
    Cell.bit true, Cell.stop, Cell.endRows, Cell.sign true]⟩
  let resultCursor : Cursor := ⟨[Cell.bit false, Cell.bit true, Cell.bit true, Cell.bit true,
    Cell.origin], [Cell.stop, Cell.endRows, Cell.sign true]⟩
  let expected : Result := ⟨stopped xs leftPrefix leftSuffix, stopped ys rightPrefix rightSuffix,
    resultCursor, false, ⟨5, 5, 4⟩⟩
  decide (run (operand xs leftPrefix leftSuffix) (operand ys rightPrefix rightSuffix) dst false =
    some expected)

private def digitsOnly (xs ys : List Bool) (borrow : Bool) :
    Option (List Cell × Bool × ℕ × ℕ × ℕ) :=
  (run (operand xs [] []) (operand ys [] []) ⟨[], []⟩ borrow).map fun out =>
    (out.output.left.reverse, out.borrow, out.counts.leftReads,
      out.counts.rightReads, out.counts.writes)

#guard digitsOnly [false, false, false] [true, false, false] false =
  some ([Cell.bit true, Cell.bit true, Cell.bit true], true, 4, 4, 3)
#guard digitsOnly [false, false] [false, false] false =
  some ([Cell.bit false, Cell.bit false], false, 3, 3, 2)
#guard digitsOnly [false, true, true] [false, true, false] true =
  some ([Cell.bit true, Cell.bit true, Cell.bit false], false, 4, 4, 3)

#guard
  match run (operand [false, true] [] []) (operand [true, false] [] []) ⟨[], []⟩ false with
  | none => false
  | some out => decide (out.counts.leftMoves = 2 ∧ out.counts.rightMoves = 2 ∧
      out.counts.outputMoves = 2)

#guard (run (operand [true] [] []) (operand [] [] []) ⟨[], []⟩ false).isNone
#guard (run ⟨[], [Cell.sign true, Cell.stop]⟩ (operand [true] [] []) ⟨[], []⟩ false).isNone

end CoconutDecember.PEJ3BorrowTapeDiagnostics
