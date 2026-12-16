import PEJ3SignedCompare
import PEJ3ScoreTape

/-! Compare two signed score frames in place, beginning at their signs.
The least significant bits arrive first, so a later difference supersedes
an earlier one. A shorter tape remains at its stop and supplies zeros. -/
namespace CoconutDecember.PEJ3TapeCompare

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3BitSubtract (digit value)
open PEJ3SignedSubtract (decode)

private structure State where
  leftLe : Bool
  rightLe : Bool
  nonzero : Bool

private def initial : State := ⟨true, true, false⟩

private def advance (s : State) (x y : Bool) : State :=
  ⟨if x = y then s.leftLe else y, if x = y then s.rightLe else x,
    x || y || s.nonzero⟩

private structure Scanned where
  left : Cursor
  right : Cursor
  state : State
  leftMoves : Nat
  rightMoves : Nat
  readsPerHead : Nat

private def scan : (lhs rhs : Cursor) → State → Option Scanned
  | lhs@⟨_, .stop :: _⟩, rhs@⟨_, .stop :: _⟩, state =>
    some ⟨lhs, rhs, state, 0, 0, 1⟩
  | ⟨xp, .bit x :: xr⟩, ⟨yp, .bit y :: yr⟩, state => do
    let out ← scan ⟨.bit x :: xp, xr⟩ ⟨.bit y :: yp, yr⟩ (advance state x y)
    return { out with
      leftMoves := out.leftMoves + 1
      rightMoves := out.rightMoves + 1
      readsPerHead := out.readsPerHead + 1 }
  | ⟨xp, .bit x :: xr⟩, ⟨yp, .stop :: yr⟩, state => do
    let out ← scan ⟨.bit x :: xp, xr⟩ ⟨yp, .stop :: yr⟩ (advance state x false)
    return { out with
      leftMoves := out.leftMoves + 1
      readsPerHead := out.readsPerHead + 1 }
  | ⟨xp, .stop :: xr⟩, ⟨yp, .bit y :: yr⟩, state => do
    let out ← scan ⟨xp, .stop :: xr⟩ ⟨.bit y :: yp, yr⟩ (advance state false y)
    return { out with
      rightMoves := out.rightMoves + 1
      readsPerHead := out.readsPerHead + 1 }
  | _, _, _ => none
termination_by lhs rhs _ => lhs.right.length + rhs.right.length
decreasing_by all_goals simp_wf <;> omega

/-- The suffix determines the order unless it is equal, in which case the
previous comparison survives. The zero flag includes both prefixes. -/
private def Meaning (before after : State) (x y : Nat) : Prop :=
  (after.leftLe = true ↔ x < y ∨ x = y ∧ before.leftLe = true) ∧
  (after.rightLe = true ↔ y < x ∨ y = x ∧ before.rightLe = true) ∧
  (after.nonzero = true ↔ 0 < x ∨ 0 < y ∨ before.nonzero = true)

private theorem advance_meaning (before after : State) (x y : Bool) (a b : Nat)
    (h : Meaning (advance before x y) after a b) :
    Meaning before after (digit x + 2*a) (digit y + 2*b) := by
  obtain ⟨hle, hge, hnz⟩ := h
  have ha : 0 < 1 + 2*a := by omega
  have hb : 0 < 1 + 2*b := by omega
  have heq (u v : Nat) : 2*u = 2*v ↔ u = v := by omega
  have heven (u v : Nat) : 2*u ≠ 1+2*v := by omega
  have hodd (u v : Nat) : 1+2*u ≠ 2*v := by omega
  cases x <;> cases y <;>
    simp [Meaning, hle, hge, hnz, advance, digit, ha, hb, heq, heven, hodd] <;> omega

private theorem scan_framed (xs ys : List Bool) (xp xr yp yr : List Cell) (s : State) :
    ∃ out, scan ⟨xp, xs.map Cell.bit ++ .stop :: xr⟩
        ⟨yp, ys.map Cell.bit ++ .stop :: yr⟩ s =
      some ⟨⟨(xs.map Cell.bit).reverse ++ xp, .stop :: xr⟩,
        ⟨(ys.map Cell.bit).reverse ++ yp, .stop :: yr⟩,
        out, xs.length, ys.length, max xs.length ys.length + 1⟩ ∧
      Meaning s out (value xs) (value ys) := by
  induction xs generalizing ys xp yp s with
  | nil =>
    induction ys generalizing yp s with
    | nil => exact ⟨s, by simp [scan], by simp [Meaning, value]⟩
    | cons b ys ih =>
      obtain ⟨out, hscan, hstate⟩ := ih (.bit b :: yp) (advance s false b)
      simp only [List.map_nil, List.nil_append] at hscan
      refine ⟨out, by simp [scan, hscan, List.append_assoc], ?_⟩
      simpa only [value, digit, Nat.mul_zero, Nat.add_zero] using
        advance_meaning s out false b 0 (value ys) hstate
  | cons a xs ih =>
    cases ys with
    | nil =>
      obtain ⟨out, hscan, hstate⟩ := ih [] (.bit a :: xp) yp (advance s a false)
      simp only [List.map_nil, List.nil_append] at hscan
      refine ⟨out, by simp [scan, hscan, List.append_assoc], ?_⟩
      simpa only [value, digit, Nat.mul_zero, Nat.add_zero] using
        advance_meaning s out a false (value xs) 0 hstate
    | cons b ys =>
      obtain ⟨out, hscan, hstate⟩ := ih ys (.bit a :: xp) (.bit b :: yp) (advance s a b)
      exact ⟨out, by simp [scan, hscan, List.append_assoc, Nat.succ_max_succ],
        advance_meaning s out a b (value xs) (value ys) hstate⟩

private def select (xNeg yNeg : Bool) (s : State) : Bool :=
  if xNeg then if yNeg then s.rightLe else true
  else if yNeg then !s.nonzero else s.leftLe

private theorem select_eq (x y : Bool) (xs ys : List Bool) (s : State)
    (h : Meaning initial s (value xs) (value ys)) :
    select x y s = PEJ3SignedCompare.le (x, xs) (y, ys) := by
  obtain ⟨hle, hge, hnz⟩ := h
  simp only [initial, and_true, Bool.false_eq_true, or_false,
    ← Nat.le_iff_lt_or_eq] at hle hge hnz
  apply Bool.eq_iff_iff.mpr
  rw [PEJ3SignedCompare.le_iff]
  cases x <;> cases y
  · simpa [select, decode] using hle
  · cases hs : s.nonzero <;> simp [hs] at hnz <;> simp [select, decode, hs] <;> omega
  · simp [select, decode]
  · simpa [select, decode] using hge

structure Result where
  le : Bool
  left : Cursor
  right : Cursor
  leftMoves : Nat
  rightMoves : Nat
  readsPerHead : Nat
  deriving DecidableEq, Repr

/-- Both current cells are inspected in each round, including the pair
of stops at termination. A stop is inspected in place without a move. -/
def run (lhs rhs : Cursor) : Option Result :=
  match lhs.right, rhs.right with
  | .sign x :: xr, .sign y :: yr => do
    let out ← scan ⟨.sign x :: lhs.left, xr⟩ ⟨.sign y :: rhs.left, yr⟩ initial
    return ⟨select x y out.state, out.left, out.right, out.leftMoves + 1,
      out.rightMoves + 1, out.readsPerHead + 1⟩
  | _, _ => none

/-- This decision replaces the existing list comparison with the same
Boolean, including on ties. The two tapes retain their original cells. -/
theorem run_framed (x y : Bool) (xs ys : List Bool) (xp xr yp yr : List Cell) :
    run ⟨xp, encodeWord (x, xs) ++ xr⟩ ⟨yp, encodeWord (y, ys) ++ yr⟩ =
      some ⟨PEJ3SignedCompare.le (x, xs) (y, ys),
        ⟨(xs.map Cell.bit).reverse ++ .sign x :: xp, .stop :: xr⟩,
        ⟨(ys.map Cell.bit).reverse ++ .sign y :: yp, .stop :: yr⟩,
        xs.length + 1, ys.length + 1, max xs.length ys.length + 2⟩ := by
  obtain ⟨out, hscan, hstate⟩ :=
    scan_framed xs ys (.sign x :: xp) xr (.sign y :: yp) yr initial
  simp [run, encodeWord, List.append_assoc, hscan, select_eq x y xs ys out hstate, Nat.add_assoc]

theorem run_le_iff (x y : Bool) (xs ys : List Bool) (xp xr yp yr : List Cell)
    (out : Result)
    (h : run ⟨xp, encodeWord (x, xs) ++ xr⟩ ⟨yp, encodeWord (y, ys) ++ yr⟩ = some out) :
    out.le = true ↔ decode x xs ≤ decode y ys := by
  rw [run_framed] at h
  cases h
  exact PEJ3SignedCompare.le_iff (x, xs) (y, ys)

private def observed (x y : Bool × List Bool) :=
  (run ⟨[], encodeWord x⟩ ⟨[], encodeWord y⟩).map fun out =>
    (out.le, out.leftMoves, out.rightMoves, out.readsPerHead)

#guard observed (true, []) (false, [false, false]) = some (true, 1, 3, 4)
#guard observed (false, []) (true, [false, false]) = some (true, 1, 3, 4)
#guard observed (false, [true]) (false, [false, true]) = some (true, 2, 3, 4)
#guard observed (true, [true]) (true, [false, true]) = some (false, 2, 3, 4)
#guard observed (false, [true, false, false]) (false, [true]) = some (true, 4, 2, 5)
#guard run ⟨[.origin], encodeWord (false, [true]) ++ [.endRows]⟩
    ⟨[.bit false], encodeWord (true, []) ++ [.sign true, .stop]⟩ =
  some ⟨false, ⟨[.bit true, .sign false, .origin], [.stop, .endRows]⟩,
    ⟨[.sign true, .bit false], [.stop, .sign true, .stop]⟩, 2, 1, 3⟩

#print axioms run
#print axioms run_framed
#print axioms run_le_iff

end CoconutDecember.PEJ3TapeCompare
