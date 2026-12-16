import Coconut.NoPECoefficientSignedDivision

/-! A bounded-alphabet head transition model for a prepared three-track F.3
division frame. A zipper represents the head; empty sides expose sentinels.
The role of the second remainder bank is selected by the returned quotient bit.
Host program calls, publication and frame setup are not included. -/
namespace Coconut.NoPECoefficientDivisionSweep

structure Cell where
  active : Bool
  divisor : Bool
  spare : Bool
deriving DecidableEq, Repr

abbrev Flags := Bool × Bool -- shift carry, borrow

def bit : Bool → ℕ | false => 0 | true => 1

def number (field : Cell → Bool) : List Cell → ℕ
  | [] => 0
  | x :: xs => bit (field x) + 2 * number field xs

theorem number_lt (field : Cell → Bool) (xs : List Cell) :
    number field xs < 2^xs.length := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    simp only [number, List.length_cons, pow_succ]
    cases h : field x <;> simp only [bit] <;> omega

def borrow (u d b : Bool) : Bool := (!u && (d || b)) || (d && b)
def low (u d b : Bool) : Bool := xor (xor u d) b

theorem borrow_bit (u d b : Bool) :
    bit u + 2 * bit (borrow u d b) = bit d + bit b + bit (low u d b) := by
  cases u <;> cases d <;> cases b <;> decide

def writeCell (f : Flags) (x : Cell) : Cell :=
  ⟨f.1, x.divisor, low f.1 x.divisor f.2⟩

def advance (f : Flags) (x : Cell) : Flags :=
  (x.active, borrow f.1 x.divisor f.2)

structure Result where
  cells : List Cell
  flags : Flags
deriving Repr

def sweep (f : Flags) : List Cell → Result
  | [] => ⟨[], f⟩
  | x :: xs =>
    let t := sweep (advance f x) xs
    ⟨writeCell f x :: t.cells, t.flags⟩

theorem sweep_len (f : Flags) (xs : List Cell) : (sweep f xs).cells.length = xs.length := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp [sweep, ih]

theorem sweep_divisor (f : Flags) (xs : List Cell) :
    (sweep f xs).cells.map Cell.divisor = xs.map Cell.divisor := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp [sweep, writeCell, ih]

theorem sweep_shift (f : Flags) (xs : List Cell) :
    let out := sweep f xs
    number Cell.active out.cells + 2^xs.length * bit out.flags.1 =
      2 * number Cell.active xs + bit f.1 := by
  induction xs generalizing f with
  | nil => simp [sweep, number]
  | cons x xs ih =>
    have ht := ih (advance f x)
    dsimp only [advance] at ht
    simp only [sweep, number, writeCell, List.length_cons, advance]
    rw [pow_succ, Nat.mul_right_comm]
    omega

theorem sweep_subtract (f : Flags) (xs : List Cell) :
    let out := sweep f xs
    number Cell.active out.cells + 2^xs.length * bit out.flags.2 =
      number Cell.divisor xs + bit f.2 + number Cell.spare out.cells := by
  induction xs generalizing f with
  | nil => simp [sweep, number]
  | cons x xs ih =>
    have ht := ih (advance f x)
    dsimp only [advance] at ht
    have hb := borrow_bit f.1 x.divisor f.2
    simp only [sweep, number, writeCell, List.length_cons, advance]
    rw [pow_succ, Nat.mul_right_comm]
    omega

inductive Mode
  | forward (f : Flags)
  | rewind (borrow : Bool)
  | done (borrow : Bool)
deriving Repr, DecidableEq

structure Frame where
  mode : Mode
  left : List Cell
  right : List Cell
deriving Repr, DecidableEq

/-- On a data cell, one local write-and-move, or one left move without a
write. A sentinel switches direction or stops. No width is in the control. -/
def tick (s : Frame) : Frame :=
  match s.mode with
  | .forward f =>
    match s.right with
    | x :: xs => ⟨.forward (advance f x), writeCell f x :: s.left, xs⟩
    | [] => ⟨.rewind f.2, s.left, []⟩
  | .rewind b =>
    match s.left with
    | x :: xs => ⟨.rewind b, xs, x :: s.right⟩
    | [] => ⟨.done b, [], s.right⟩
  | .done _ => s

def ticks : ℕ → Frame → Frame
  | 0, s => s
  | n+1, s => ticks n (tick s)

theorem ticks_add (i j : ℕ) (s : Frame) :
    ticks (i+j) s = ticks j (ticks i s) := by
  induction i generalizing s with
  | zero => simp [ticks]
  | succ i ih => rw [Nat.succ_add, ticks, ticks, ih]

theorem forward_run (f : Flags) (l xs : List Cell) :
    let out := sweep f xs
    ticks xs.length ⟨.forward f, l, xs⟩ = ⟨.forward out.flags, out.cells.reverse ++ l, []⟩ := by
  induction xs generalizing f l with
  | nil => simp [ticks, sweep]
  | cons x xs ih => simp [ticks, tick, sweep, ih, List.reverse_cons, List.append_assoc]

theorem rewind_run (b : Bool) (l xs : List Cell) :
    ticks l.length ⟨.rewind b, l, xs⟩ = ⟨.rewind b, [], l.reverse ++ xs⟩ := by
  induction l generalizing xs with
  | nil => simp [ticks]
  | cons x l ih => simp [ticks, tick, ih, List.reverse_cons, List.append_assoc]

/-- Exact local endpoint with restored head at the low end. Two sentinel
transitions delimit the rightward write pass and the leftward rewind. -/
theorem frame_run (a : Bool) (xs : List Cell) :
    let out := sweep (a, false) xs
    ticks (xs.length+1+xs.length+1) ⟨.forward (a, false), [], xs⟩ =
      ⟨.done out.flags.2, [], out.cells⟩ := by
  dsimp only
  rw [ticks_add (xs.length+1+xs.length) 1, ticks_add (xs.length+1) xs.length,
    ticks_add xs.length 1, forward_run]
  simp only [List.append_nil]
  let out := sweep (a, false) xs
  have hh := rewind_run out.flags.2 out.cells.reverse []
  have hh' : ticks xs.length ⟨.rewind out.flags.2, out.cells.reverse, []⟩ =
      ⟨.rewind out.flags.2, [], out.cells⟩ := by
    simpa only [out, List.length_reverse, sweep_len, List.reverse_reverse, List.append_nil] using hh
  change ticks 1 (ticks xs.length ⟨.rewind out.flags.2, out.cells.reverse, []⟩) = _
  rw [hh']
  rfl

def chosen (out : Result) : ℕ :=
  number (if out.flags.2 then Cell.active else Cell.spare) out.cells

/-- This prepared frame computes exactly one previous F.3 digit step. The
input contract is a legal remainder and the padded double fits in the frame. -/
theorem prepared_refines (a : Bool) (xs : List Cell) (q t : ℕ)
    (pad : 2 * number Cell.active xs + bit a < 2^xs.length) :
    let out := sweep (a, false) xs
    let s : NoPECoefficientSignedDivision.State := ⟨q, number Cell.active xs, t⟩
    let result := NoPECoefficientSignedDivision.step (number Cell.divisor xs) (bit a) s
    chosen out = result.remainder ∧
      2*q + bit (!out.flags.2) = result.quotient := by
  have hs := sweep_shift (a,false) xs
  have ht := sweep_subtract (a,false) xs
  have hT := number_lt Cell.spare (sweep (a,false) xs).cells
  rw [sweep_len] at hT
  dsimp only at hs ht ⊢
  have z : bit false = 0 := rfl
  have o : bit true = 1 := rfl
  have hp : 0 < (2 : ℕ)^xs.length := Nat.two_pow_pos _
  cases hc : (sweep (a,false) xs).flags.1 <;> rw [hc] at hs <;>
    simp only [z, o, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hs
  · cases hb : (sweep (a,false) xs).flags.2
    · rw [hb] at ht
      simp only [z, Nat.mul_zero, Nat.add_zero] at ht
      have hn : number Cell.divisor xs ≤ 2*number Cell.active xs+bit a := by omega
      simp only [chosen, hb, Bool.false_eq_true, if_false, Bool.not_false, o,
        NoPECoefficientSignedDivision.step, if_pos hn]
      exact ⟨by omega, trivial⟩
    · rw [hb] at ht
      simp only [z, o, Nat.mul_one, Nat.add_zero] at ht
      have hn : ¬ number Cell.divisor xs ≤ 2*number Cell.active xs+bit a := by omega
      simp only [chosen, hb, if_true, Bool.not_true, z,
        NoPECoefficientSignedDivision.step, if_neg hn, Nat.add_zero, and_true]
      exact hs
  · omega

/-- The ready frame stays packed; the caller keeps the bank bit, not a
physical copy of the whole chosen track. The divisor is unchanged. -/
theorem frame_refines (a : Bool) (xs : List Cell) (q t w : ℕ)
    (hr : number Cell.active xs < number Cell.divisor xs)
    (hw : xs.length = w+1) (hd : number Cell.divisor xs < 2^w) :
    let final := ticks (2*xs.length+2) ⟨.forward (a, false), [], xs⟩
    let result := NoPECoefficientSignedDivision.step (number Cell.divisor xs) (bit a)
      ⟨q, number Cell.active xs, t⟩
    ∃ b, final.mode = .done b ∧ final.left = [] ∧
      final.right.map Cell.divisor = xs.map Cell.divisor ∧
      number (if b then Cell.active else Cell.spare) final.right = result.remainder ∧
      2*q + bit (!b) = result.quotient := by
  have hbit : bit a < 2 := by cases a <;> decide
  have hpad := (NoPECoefficientSignedDivision.step_registerWidth
    (s := ⟨q, number Cell.active xs, t⟩) (bit := bit a) hd hr hbit).1
  rw [← hw] at hpad
  have ha := prepared_refines a xs q t hpad
  have hlen : 2 * xs.length + 2 = xs.length+1+xs.length+1 := by omega
  dsimp only
  rw [hlen, frame_run]
  exact ⟨(sweep (a,false) xs).flags.2, rfl, rfl, sweep_divisor (a,false) xs, ha.1, ha.2⟩

private def three (a b c d e f : Bool) : List Cell :=
  [⟨a,d,true⟩, ⟨b,e,false⟩, ⟨c,f,true⟩]

-- r=1, d=2, a=1: switch to spare, retaining 1.
#guard (ticks 8 ⟨.forward (true,false), [], three true false false false true false⟩).mode == .done false
#guard chosen (sweep (true,false) (three true false false false true false)) == 1
-- r=1, d=3, a=0: retain the shifted active track with 2.
#guard (ticks 8 ⟨.forward (false,false), [], three true false false true true false⟩).mode == .done true
#guard chosen (sweep (false,false) (three true false false true true false)) == 2
-- r=2, d=3, a=1: 2r+a=5 uses the padded third bit.
#guard chosen (sweep (true,false) (three false true false true true false)) == 2
-- r=1, d=3, a=1: exact division at this digit, result remainder zero.
#guard chosen (sweep (true,false) (three true false false true true false)) == 0
#guard (ticks 8 ⟨.forward (true,false), [], three false true false true true false⟩).left.isEmpty

end Coconut.NoPECoefficientDivisionSweep
