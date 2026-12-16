import PEJ3SignedSubtract

/-! Compare signed little-endian words in a forward pass. A disagreement
in a higher bit supersedes the order of the prefix already scanned.
The state also records whether either magnitude contains a one. -/
namespace CoconutDecember.PEJ3SignedCompare

open PEJ3BitSubtract (digit value)
open PEJ3SignedSubtract (decode)

private structure State where
  lhsLe : Bool
  rhsLe : Bool
  lhsNonzero : Bool
  rhsNonzero : Bool

private def initial : State := ⟨true, true, false, false⟩

private def advance (s : State) (x y : Bool) : State :=
  ⟨if x = y then s.lhsLe else y, if x = y then s.rhsLe else x,
    s.lhsNonzero || x, s.rhsNonzero || y⟩

/-- An exhausted word supplies virtual zero bits. The longer word
continues to contribute its actual high bits, even if they are zero. -/
private def scanRest (left : Bool) : State → List Bool → State
  | s, [] => s
  | s, bit :: bits =>
    scanRest left (if left then advance s bit false else advance s false bit) bits

private def scan : State → List Bool → List Bool → State
  | s, [], ys => scanRest false s ys
  | s, x :: xs, [] => scanRest true s (x :: xs)
  | s, x :: xs, y :: ys => scan (advance s x y) xs ys

private def Meaning (old current : State) (x y : ℕ) : Prop :=
  (current.lhsLe = true ↔ x < y ∨ x = y ∧ old.lhsLe = true) ∧
  (current.rhsLe = true ↔ y < x ∨ y = x ∧ old.rhsLe = true) ∧
  (current.lhsNonzero = true ↔ 0 < x ∨ old.lhsNonzero = true) ∧
  (current.rhsNonzero = true ↔ 0 < y ∨ old.rhsNonzero = true)

private theorem advance_meaning (s out : State) (x y : Bool) (a b : ℕ)
    (h : Meaning (advance s x y) out a b) :
    Meaning s out (digit x + 2*a) (digit y + 2*b) := by
  rcases h with ⟨hle, hge, hxnz, hynz⟩
  have ha : 0 < 1 + 2*a := Nat.add_pos_left (by decide) _
  have hb : 0 < 1 + 2*b := Nat.add_pos_left (by decide) _
  have heq (u v : ℕ) : 2*u = 2*v ↔ u = v := by omega
  have heven (u v : ℕ) : 2*u ≠ 1+2*v := by omega
  have hodd (u v : ℕ) : 1+2*u ≠ 2*v := by omega
  cases x <;> cases y <;>
    simp [Meaning, hle, hge, hxnz, hynz, advance, digit, ha, hb, heq, heven, hodd] <;> omega

private theorem scan_rest_meaning (left : Bool) (s : State) (xs : List Bool) :
    Meaning s (scanRest left s xs) (if left then value xs else 0)
      (if left then 0 else value xs) := by
  induction xs generalizing s with
  | nil => simp [scanRest, value, Meaning]
  | cons bit bits ih =>
    cases left
    · simpa only [scanRest, Bool.false_eq_true, if_false, value, digit, Nat.mul_zero,
        Nat.add_zero] using
        advance_meaning s _ false bit 0 (value bits) (ih (advance s false bit))
    · simpa only [scanRest, if_true, value, digit, Nat.mul_zero, Nat.add_zero] using
        advance_meaning s _ bit false (value bits) 0 (ih (advance s bit false))

private theorem scan_meaning (s : State) (xs ys : List Bool) :
    Meaning s (scan s xs ys) (value xs) (value ys) := by
  induction xs generalizing s ys with
  | nil => exact scan_rest_meaning false s ys
  | cons x xs ih =>
    cases ys with
    | nil => exact scan_rest_meaning true s (x :: xs)
    | cons y ys =>
      simpa only [scan, value] using
        advance_meaning s _ x y (value xs) (value ys) (ih (advance s x y) ys)

private theorem scan_spec (xs ys : List Bool) :
    let result := scan initial xs ys
    (result.lhsLe = true ↔ value xs ≤ value ys) ∧
    (result.rhsLe = true ↔ value ys ≤ value xs) ∧
    (result.lhsNonzero = true ↔ 0 < value xs) ∧
    (result.rhsNonzero = true ↔ 0 < value ys) := by
  simpa only [Meaning, initial, true_and, and_true, false_or, or_false, Bool.false_eq_true,
    eq_self, ← Nat.le_iff_lt_or_eq] using scan_meaning initial xs ys

private def select (leftNegative rightNegative : Bool) (result : State) : Bool :=
  if leftNegative then !rightNegative || result.rhsLe
  else !rightNegative && result.lhsLe

/-- A magnitude with no one bits is treated as zero regardless of its
stored sign. One final sign dispatch reads the forward-pass state. -/
def le (x y : Bool × List Bool) : Bool :=
  let result := scan initial x.2 y.2
  select (x.1 && result.lhsNonzero) (y.1 && result.rhsNonzero) result

private theorem decode_effective (negative nonzero : Bool) (bits : List Bool)
    (h : nonzero = true ↔ 0 < value bits) :
    decode (negative && nonzero) bits = decode negative bits := by
  cases negative <;> cases nonzero <;> simp_all [decode]

theorem le_iff (x y : Bool × List Bool) :
    le x y = true ↔ decode x.1 x.2 ≤ decode y.1 y.2 := by
  obtain ⟨hle, hge, hx, hy⟩ := scan_spec x.2 y.2
  let result := scan initial x.2 y.2
  let nx := x.1 && result.lhsNonzero
  let ny := y.1 && result.rhsNonzero
  have hxDecode : decode nx x.2 = decode x.1 x.2 := decode_effective _ _ _ hx
  have hyDecode : decode ny y.2 = decode y.1 y.2 := decode_effective _ _ _ hy
  have hyPos (h : ny = true) : 0 < value y.2 := hy.mp (Bool.and_eq_true_iff.mp h).2
  change select nx ny result = true ↔ _
  rw [← hxDecode, ← hyDecode]
  cases hxSign : nx <;> cases hySign : ny
  · simpa [select, decode] using hle
  · have h := hyPos hySign
    simp [select, decode]
    omega
  · simp [select, decode]
  · simpa [select, decode] using hge

private def scanVisits : List Bool → List Bool → ℕ
  | [], ys => ys.length
  | x :: xs, [] => (x :: xs).length
  | _ :: xs, _ :: ys => scanVisits xs ys + 1

/-- Charge one joint transition per available bit position and one
terminal sign decision. Each transition uses a fixed Boolean state. -/
def scans (x y : Bool × List Bool) : ℕ := scanVisits x.2 y.2 + 1

theorem scans_eq (x y : Bool × List Bool) :
    scans x y = max x.2.length y.2.length + 1 := by
  have h (xs ys : List Bool) : scanVisits xs ys = max xs.length ys.length := by
    induction xs generalizing ys with
    | nil => simp [scanVisits]
    | cons x xs ih =>
      cases ys with
      | nil => simp [scanVisits]
      | cons y ys => simp [scanVisits, ih, Nat.succ_max_succ]
  simp only [scans, h]

theorem scans_le (x y : Bool × List Bool) :
    scans x y ≤ max x.2.length y.2.length + 1 := by rw [scans_eq]

#print axioms le_iff
#print axioms scans_eq
#print axioms scans_le

end CoconutDecember.PEJ3SignedCompare
