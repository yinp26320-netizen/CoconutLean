import PEJ3BitSubtract

/-! A Boolean ripple addition pass on little-endian words of arbitrary
length. Exhaustion of one input supplies zero to the full adder. The
meter counts one local visit per output cell, including a final carry. -/

namespace CoconutDecember.PEJ3BitAdd

open PEJ3BitSubtract

private def cell (x y carry : Bool) : Bool × Bool :=
  (Bool.xor (Bool.xor x y) carry, (x && y) || ((x || y) && carry))

private theorem cell_balance (x y carry : Bool) :
    digit (cell x y carry).1 + 2 * digit (cell x y carry).2 =
      digit x + digit y + digit carry := by
  cases x <;> cases y <;> cases carry <;> decide

private def carryTail : List Bool → Bool → List Bool × Bool
  | [], c => (if c then [true] else [], c)
  | x :: xs, c =>
    let p := cell x false c
    let r := carryTail xs p.2
    (p.1 :: r.1, r.2)

private def carryTailScans : List Bool → Bool → ℕ
  | [], c => if c then 1 else 0
  | x :: xs, c => carryTailScans xs (cell x false c).2 + 1

/-- One pair of available heads is consumed in each step. Once either
input ends, the remaining cells are added to the current carry. -/
def addWithCarry : List Bool → List Bool → Bool → List Bool × Bool
  | x :: xs, y :: ys, c =>
    let p := cell x y c
    let r := addWithCarry xs ys p.2
    (p.1 :: r.1, r.2)
  | [], ys, c => carryTail ys c
  | x :: xs, [], c => carryTail (x :: xs) c

private def scansWithCarry : List Bool → List Bool → Bool → ℕ
  | x :: xs, y :: ys, c => scansWithCarry xs ys (cell x y c).2 + 1
  | [], ys, c => carryTailScans ys c
  | x :: xs, [], c => carryTailScans (x :: xs) c

def add (xs ys : List Bool) : List Bool := (addWithCarry xs ys false).1

def addScans (xs ys : List Bool) : ℕ := scansWithCarry xs ys false

private theorem carryTail_spec (xs : List Bool) (carry : Bool) :
    let r := carryTail xs carry
    value r.1 = value xs + digit carry ∧
      r.1.length = xs.length + digit r.2 ∧ carryTailScans xs carry = r.1.length := by
  induction xs generalizing carry with
  | nil => cases carry <;> decide
  | cons x xs ih =>
    obtain ⟨hv, hl, hs⟩ := ih (cell x false carry).2
    have hp : digit (cell x false carry).1 + 2 * digit (cell x false carry).2 =
        digit x + digit carry := by
      simpa only [show digit false = 0 by rfl, Nat.add_zero] using cell_balance x false carry
    simp only [carryTail, carryTailScans, value, List.length_cons]
    exact ⟨by rw [hv]; omega, by omega, by omega⟩

theorem addWithCarry_spec (xs ys : List Bool) (carry : Bool) :
    let r := addWithCarry xs ys carry
    value r.1 = value xs + value ys + digit carry ∧
      r.1.length = max xs.length ys.length + digit r.2 ∧
      scansWithCarry xs ys carry = r.1.length := by
  induction xs generalizing ys carry with
  | nil => simpa only [addWithCarry, scansWithCarry, List.length_nil, Nat.zero_max,
      value, Nat.zero_add] using carryTail_spec ys carry
  | cons x xs ih =>
    cases ys with
    | nil => simpa only [addWithCarry, scansWithCarry, List.length_nil, Nat.max_zero,
        Nat.add_zero, value] using carryTail_spec (x :: xs) carry
    | cons y ys =>
      obtain ⟨hv, hl, hs⟩ := ih ys (cell x y carry).2
      have hp := cell_balance x y carry
      simp only [addWithCarry, scansWithCarry, value, List.length_cons]
      have hmax : max (xs.length+1) (ys.length+1) = max xs.length ys.length + 1 := by omega
      rw [hmax]
      exact ⟨by rw [hv]; omega, by omega, by omega⟩

theorem add_value (xs ys : List Bool) : value (add xs ys) = value xs + value ys := by
  simpa only [add, digit, Nat.add_zero] using (addWithCarry_spec xs ys false).1

theorem add_length_le (xs ys : List Bool) : (add xs ys).length ≤ max xs.length ys.length + 1 := by
  have h := (addWithCarry_spec xs ys false).2.1
  have hb : digit (addWithCarry xs ys false).2 ≤ 1 := by cases (addWithCarry xs ys false).2 <;> decide
  unfold add
  omega

theorem add_length_ge (xs ys : List Bool) : max xs.length ys.length ≤ (add xs ys).length := by
  unfold add
  rw [(addWithCarry_spec xs ys false).2.1]
  omega

theorem add_scans (xs ys : List Bool) : addScans xs ys = (add xs ys).length :=
  (addWithCarry_spec xs ys false).2.2

theorem add_scans_exact (xs ys : List Bool) :
    addScans xs ys = max xs.length ys.length + digit (addWithCarry xs ys false).2 :=
  (add_scans xs ys).trans (addWithCarry_spec xs ys false).2.1

theorem add_spec (xs ys : List Bool) : value (add xs ys) = value xs + value ys ∧
    (add xs ys).length ≤ max xs.length ys.length + 1 ∧ addScans xs ys = (add xs ys).length :=
  ⟨add_value xs ys, add_length_le xs ys, add_scans xs ys⟩

#print axioms addWithCarry_spec
#print axioms add_spec
#print axioms add_length_ge
#print axioms add_scans_exact

end CoconutDecember.PEJ3BitAdd
