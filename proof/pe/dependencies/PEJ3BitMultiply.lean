import PEJ3BitAdd

/-! Exact shift-and-add multiplication on little-endian words.
The data path uses only bits and list constructors. The scan counter
is metatheory and charges the local work around each optional addition. -/
namespace CoconutDecember.PEJ3BitMultiply

open PEJ3BitSubtract PEJ3BitAdd

/-- Interpret the multiplier from its most significant end by recursive
descent. A low zero is a Boolean cons, and a one adds the multiplicand. -/
def mul (x : List Bool) : List Bool → List Bool
  | [] => []
  | b :: ys =>
    let shifted := false :: mul x ys
    if b then add x shifted else shifted

/-- Per multiplier cell, count the input visit, low-zero write, and branch.
On a one cell, additionally count the full ripple-add scan. -/
def mulScans (x : List Bool) : List Bool → ℕ
  | [] => 0
  | b :: ys =>
    mulScans x ys + 3 + if b then addScans x (false :: mul x ys) else 0

theorem mul_value (x y : List Bool) :
    value (mul x y) = value x * value y := by
  induction y with
  | nil => simp [mul, value]
  | cons b ys ih =>
    cases b
    · simp only [mul, Bool.false_eq_true, if_false, value, digit, Nat.zero_add, ih]
      exact Nat.mul_left_comm _ _ _
    · simp only [mul, if_true, add_value, value, digit, Nat.zero_add, ih, Nat.mul_add,
        Nat.mul_one]
      rw [Nat.mul_left_comm 2 (value x)]

theorem mul_length_le (x y : List Bool) :
    (mul x y).length ≤ x.length + 2*y.length := by
  induction y with
  | nil => simp [mul]
  | cons b ys ih =>
    cases b
    · simp only [mul, Bool.false_eq_true, if_false, List.length_cons]
      omega
    · simp only [mul, if_true, List.length_cons]
      have h := add_length_le x (false :: mul x ys)
      simp only [List.length_cons] at h
      omega

/-- The count includes every multiplier-cell operation and the
carry-dependent output visit of each selected ripple addition. -/
theorem mul_scans_le (x y : List Bool) :
    mulScans x y ≤ y.length * (x.length + 2*y.length + 4) := by
  induction y with
  | nil => simp [mulScans]
  | cons b ys ih =>
    have hlen := mul_length_le x ys
    have hAdd : addScans x (false :: mul x ys) ≤ x.length + 2*ys.length + 2 := by
      rw [add_scans]
      have h := add_length_le x (false :: mul x ys)
      simp only [List.length_cons] at h
      omega
    have hStep : (if b then addScans x (false :: mul x ys) else 0) ≤
        x.length + 2*ys.length + 2 := by
      cases b <;> simp [hAdd]
    have hGrow : ys.length * (x.length + 2*ys.length + 4) ≤
        ys.length * (x.length + 2*(ys.length+1) + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [mulScans, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem mul_spec (x y : List Bool) :
    value (mul x y) = value x * value y ∧
      (mul x y).length ≤ x.length + 2*y.length ∧
      mulScans x y ≤ y.length * (x.length + 2*y.length + 4) :=
  ⟨mul_value x y, mul_length_le x y, mul_scans_le x y⟩

#print axioms mul_value
#print axioms mul_length_le
#print axioms mul_scans_le
#print axioms mul_spec

end CoconutDecember.PEJ3BitMultiply
