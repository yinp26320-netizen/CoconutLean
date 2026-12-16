import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic

/-! A little-endian Boolean subtraction pass for restoring division.
The borrow is both a one-bit carry and the unsigned comparison result. -/

namespace CoconutDecember.PEJ3BitSubtract

def digit : Bool → ℕ
  | false => 0
  | true => 1

def value : List Bool → ℕ
  | [] => 0
  | bit :: rest => digit bit + 2 * value rest

private def cell (x y borrow : Bool) : Bool × Bool :=
  (Bool.xor (Bool.xor x y) borrow, (!x && (y || borrow)) || (y && borrow))

private theorem cell_balance (x y borrow : Bool) :
    digit x + 2 * digit (cell x y borrow).2 =
      digit y + digit borrow + digit (cell x y borrow).1 := by
  cases x <;> cases y <;> cases borrow <;> decide

/-- One control step reads a pair of Boolean cells, computes the next borrow,
and writes one result cell. The recursion only inspects the two list heads. -/
def subtractBits : List Bool → List Bool → Bool → List Bool × Bool
  | x :: xs, y :: ys, borrow =>
    let p := cell x y borrow
    let r := subtractBits xs ys p.2
    (p.1 :: r.1, r.2)
  | _, _, borrow => ([], borrow)

/-- Number of these simultaneous cell visits. This follows the same
structural recursion and is separate from the Boolean data path. -/
def subtractCellCount : List Bool → List Bool → ℕ
  | _ :: xs, _ :: ys => subtractCellCount xs ys + 1
  | _, _ => 0

/-- The Boolean result together with the separately defined visit count. -/
def subtract (xs ys : List Bool) (borrow : Bool) : List Bool × Bool × ℕ :=
  let r := subtractBits xs ys borrow
  (r.1, r.2, subtractCellCount xs ys)

theorem value_lt_pow (xs : List Bool) : value xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have h : digit x < 2 := by cases x <;> decide
    simp only [value, List.length_cons, Nat.pow_succ]
    omega

theorem subtract_spec (xs ys : List Bool) (borrow : Bool) (h : xs.length = ys.length) :
    let r := subtract xs ys borrow
    r.1.length = xs.length ∧ r.2.2 = xs.length ∧
      value xs + 2 ^ xs.length * digit r.2.1 = value ys + digit borrow + value r.1 := by
  induction xs generalizing ys borrow with
  | nil =>
    cases ys with
    | nil => cases borrow <;> decide
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using h
      obtain ⟨hl, hc, hv⟩ := ih ys (cell x y borrow).2 ht
      simp only [subtract, subtractBits, subtractCellCount, List.length_cons, value] at *
      refine ⟨congrArg Nat.succ hl, congrArg Nat.succ hc, ?_⟩
      have hb := cell_balance x y borrow
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ xs.length) 2, Nat.mul_assoc]
      omega

theorem subtract_underflow (xs ys : List Bool) (borrow : Bool) (h : xs.length = ys.length) :
    (subtract xs ys borrow).2.1 = true ↔ value xs < value ys + digit borrow := by
  obtain ⟨hl, _, hv⟩ := subtract_spec xs ys borrow h
  have hb := value_lt_pow (subtract xs ys borrow).1
  rw [hl] at hb
  cases e : (subtract xs ys borrow).2.1 <;> simp only [e, digit, Bool.false_eq_true,
    false_iff, true_iff, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hv ⊢ <;> omega

theorem subtract_success (xs ys : List Bool) (borrow : Bool) (h : xs.length = ys.length)
    (hBorrow : (subtract xs ys borrow).2.1 = false) :
    value (subtract xs ys borrow).1 = value xs - (value ys + digit borrow) := by
  have hv := (subtract_spec xs ys borrow h).2.2
  rw [hBorrow] at hv
  simp only [digit, Nat.mul_zero, Nat.add_zero] at hv
  change value xs = value ys + digit borrow + value (subtract xs ys borrow).1 at hv
  omega

#print axioms value_lt_pow
#print axioms subtract_spec
#print axioms subtract_underflow
#print axioms subtract_success

end CoconutDecember.PEJ3BitSubtract
