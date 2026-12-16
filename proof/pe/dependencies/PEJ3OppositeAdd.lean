import PEJ3SignedSubtract
import PEJ3TapeWrite

/-! The opposite-sign branch of J.3 score subtraction on three adjacent
tape heads. The written signed frame can feed the existing score readers. -/
namespace CoconutDecember.PEJ3OppositeAdd

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3TapeWrite (writeRight writeCells writeCells_spec)
open PEJ3BitAdd (add addWithCarry)
open PEJ3BitSubtract (digit)
open PEJ3SignedSubtract (sub decode)

private def fullAdd (x y carry : Bool) : Bool × Bool :=
  let one := addWithCarry [x] [y] carry
  (one.1.headD false, one.2)

private theorem add_cons (x y carry : Bool) (xs ys : List Bool) :
    let step := fullAdd x y carry
    let rest := addWithCarry xs ys step.2
    addWithCarry (x :: xs) (y :: ys) carry = (step.1 :: rest.1, rest.2) := rfl

private theorem add_left (x carry : Bool) (xs : List Bool) :
    let step := fullAdd x false carry
    let rest := addWithCarry xs [] step.2
    addWithCarry (x :: xs) [] carry = (step.1 :: rest.1, rest.2) := by
  cases xs <;> rfl

private theorem add_right (y carry : Bool) (ys : List Bool) :
    let step := fullAdd y false carry
    let rest := addWithCarry [] ys step.2
    addWithCarry [] (y :: ys) carry = (step.1 :: rest.1, rest.2) := rfl

private theorem add_empty (carry : Bool) :
    (addWithCarry [] [] carry).1 = if carry then [true] else [] := rfl

private structure MagnitudeResult where
  left : Cursor
  right : Cursor
  dst : Cursor
  bits : List Bool
  leftMoves : Nat
  rightMoves : Nat
  writes : Nat

private def magFrame (bits : List Bool) : List Cell :=
  bits.map Cell.bit ++ [Cell.stop]

/-- At a short input's stop, keep its head there and supply a zero bit.
At the two stops, write the final carry only if set, then a stop. -/
private def scan : (x y dst : Cursor) → Bool → Option MagnitudeResult
  | x@⟨_, .stop :: _⟩, y@⟨_, .stop :: _⟩, dst, carry =>
    if carry then
      some ⟨x, y, writeRight .stop (writeRight (.bit true) dst), [true], 0, 0, 2⟩
    else some ⟨x, y, writeRight .stop dst, [], 0, 0, 1⟩
  | ⟨xp, .bit a :: xr⟩, ⟨yp, .bit b :: yr⟩, dst, carry => do
    let step := fullAdd a b carry
    let out ← scan ⟨.bit a :: xp, xr⟩ ⟨.bit b :: yp, yr⟩
      (writeRight (.bit step.1) dst) step.2
    return { out with
      bits := step.1 :: out.bits
      leftMoves := out.leftMoves + 1
      rightMoves := out.rightMoves + 1
      writes := out.writes + 1 }
  | ⟨xp, .bit a :: xr⟩, ⟨yp, .stop :: yr⟩, dst, carry => do
    let step := fullAdd a false carry
    let out ← scan ⟨.bit a :: xp, xr⟩ ⟨yp, .stop :: yr⟩
      (writeRight (.bit step.1) dst) step.2
    return { out with
      bits := step.1 :: out.bits
      leftMoves := out.leftMoves + 1
      writes := out.writes + 1 }
  | ⟨xp, .stop :: xr⟩, ⟨yp, .bit b :: yr⟩, dst, carry => do
    let step := fullAdd b false carry
    let out ← scan ⟨xp, .stop :: xr⟩ ⟨.bit b :: yp, yr⟩
      (writeRight (.bit step.1) dst) step.2
    return { out with
      bits := step.1 :: out.bits
      rightMoves := out.rightMoves + 1
      writes := out.writes + 1 }
  | _, _, _, _ => none
termination_by x y _ _ => x.right.length + y.right.length
decreasing_by all_goals simp_wf <;> omega

private theorem scan_framed (xs ys : List Bool) (xp xr yp yr : List Cell)
    (dst : Cursor) (carry : Bool) :
    let bits := (addWithCarry xs ys carry).1
    let written := writeCells (magFrame bits) dst
    scan ⟨xp, xs.map Cell.bit ++ Cell.stop :: xr⟩
        ⟨yp, ys.map Cell.bit ++ Cell.stop :: yr⟩ dst carry =
      some ⟨⟨(xs.map Cell.bit).reverse ++ xp, Cell.stop :: xr⟩,
        ⟨(ys.map Cell.bit).reverse ++ yp, Cell.stop :: yr⟩,
        written.1, bits, xs.length, ys.length, written.2⟩ := by
  induction xs generalizing ys xp yp dst carry with
  | nil =>
    induction ys generalizing yp dst carry with
    | nil => cases carry <;> simp [scan, magFrame, add_empty, writeCells]
    | cons b ys ih =>
      have next := ih (Cell.bit b :: yp) (writeRight (.bit (fullAdd b false carry).1) dst)
        (fullAdd b false carry).2
      simp only [List.map_nil, List.nil_append] at next
      simp [scan, add_right, magFrame, writeCells, next, List.append_assoc]
  | cons a xs ih =>
    cases ys with
    | nil =>
      have next := ih [] (Cell.bit a :: xp) yp (writeRight (.bit (fullAdd a false carry).1) dst)
        (fullAdd a false carry).2
      simp only [List.map_nil, List.nil_append] at next
      simp [scan, add_left, magFrame, writeCells, next, List.append_assoc]
    | cons b ys =>
      simp [scan, add_cons, magFrame, writeCells,
        ih ys (Cell.bit a :: xp) (Cell.bit b :: yp) (writeRight (.bit (fullAdd a b carry).1) dst)
          (fullAdd a b carry).2, List.append_assoc]

structure Result where
  left : Cursor
  right : Cursor
  dst : Cursor
  word : Bool × List Bool
  leftMoves : Nat
  rightMoves : Nat
  writes : Nat
  deriving DecidableEq, Repr

/-- Consume the two signs, then write the left sign and stream the sum
of the magnitudes. Each destination write accompanies one right move. -/
def run (lhs rhs dst : Cursor) : Option Result :=
  match lhs.right, rhs.right with
  | .sign x :: xr, .sign y :: yr =>
    if x = y then none else do
      let out ← scan ⟨.sign x :: lhs.left, xr⟩ ⟨.sign y :: rhs.left, yr⟩
        (writeRight (.sign x) dst) false
      return ⟨out.left, out.right, out.dst, (x, out.bits), out.leftMoves + 1,
        out.rightMoves + 1, out.writes + 1⟩
  | _, _ => none

/-- The destination contains precisely the reference signed result in the
written interval. The input heads stop on their original stop cells. -/
theorem run_framed (x y : Bool) (xs ys : List Bool) (h : x ≠ y)
    (xp xr yp yr dp dr : List Cell) :
    let word := sub x xs y ys
    let cells := encodeWord word
    let count := max xs.length ys.length + digit (addWithCarry xs ys false).2 + 2
    run ⟨xp, encodeWord (x, xs) ++ xr⟩ ⟨yp, encodeWord (y, ys) ++ yr⟩ ⟨dp, dr⟩ =
      some ⟨⟨(xs.map Cell.bit).reverse ++ Cell.sign x :: xp, Cell.stop :: xr⟩,
        ⟨(ys.map Cell.bit).reverse ++ Cell.sign y :: yp, Cell.stop :: yr⟩,
        ⟨cells.reverse ++ dp, dr.drop count⟩, word, xs.length + 1, ys.length + 1, count⟩ := by
  have frame := scan_framed xs ys (.sign x :: xp) xr (.sign y :: yp) yr
    (writeRight (.sign x) ⟨dp, dr⟩) false
  have width := (PEJ3BitAdd.addWithCarry_spec xs ys false).2.1
  have written :
      let tail := writeCells (magFrame (addWithCarry xs ys false).1)
        (writeRight (.sign x) ⟨dp, dr⟩)
      let cells := encodeWord (x, (addWithCarry xs ys false).1)
      (tail.1, tail.2 + 1) = (⟨cells.reverse ++ dp, dr.drop cells.length⟩, cells.length) := by
    simpa only [encodeWord, magFrame, writeCells] using
      writeCells_spec (encodeWord (x, (addWithCarry xs ys false).1)) dp dr
  have hdst := congrArg Prod.fst written
  have hcount := congrArg Prod.snd written
  dsimp only at hdst hcount
  simp only [sub, if_neg h, add, encodeWord, List.cons_append, List.append_assoc,
    List.nil_append, run, frame]
  simp [hdst, hcount, encodeWord, width, Nat.add_assoc]

theorem run_value (x y : Bool) (xs ys : List Bool) (h : x ≠ y)
    (xp xr yp yr dp dr : List Cell) (result : Result)
    (hr : run ⟨xp, encodeWord (x, xs) ++ xr⟩ ⟨yp, encodeWord (y, ys) ++ yr⟩
      ⟨dp, dr⟩ = some result) :
    decode result.word.1 result.word.2 = decode x xs - decode y ys := by
  rw [run_framed x y xs ys h] at hr
  cases hr
  exact (PEJ3SignedSubtract.sub_spec x xs y ys).1

-- The carry from 7 - (-1) extends the destination to four magnitude bits.
-- This also checks the unchanged cells on either side of the written frame.
#guard run ⟨[.origin], encodeWord (false, [true, true, true]) ++ [.endRows]⟩
    ⟨[], encodeWord (true, [true])⟩ ⟨[.origin], List.replicate 6 Cell.stop ++ [.endRows]⟩ =
  some ⟨⟨[.bit true, .bit true, .bit true, .sign false, .origin], [.stop, .endRows]⟩,
    ⟨[.bit true, .sign true], [.stop]⟩,
    ⟨[.stop, .bit true, .bit false, .bit false, .bit false, .sign false, .origin], [.endRows]⟩,
    (false, [false, false, false, true]), 4, 2, 6⟩

private def observed (x y : Bool × List Bool) :=
  (run ⟨[], encodeWord x⟩ ⟨[], encodeWord y⟩ ⟨[], []⟩).map fun out =>
    (out.word, out.leftMoves, out.rightMoves, out.writes)

#guard observed (true, []) (false, []) = some ((true, []), 1, 1, 2)
#guard observed (true, [false, false]) (false, [false]) =
  some ((true, [false, false]), 3, 2, 4)
#guard observed (true, [false, true]) (false, [true, false]) =
  some ((true, [true, true]), 3, 3, 4)
#guard observed (false, [true]) (true, [true, true]) =
  some ((false, [false, false, true]), 2, 3, 5)
#guard (observed (true, [true]) (true, [false])).isNone

#print axioms run
#print axioms run_framed
#print axioms run_value

end CoconutDecember.PEJ3OppositeAdd
