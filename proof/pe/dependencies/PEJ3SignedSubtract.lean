import PEJ3BitAdd

/-! Signed-magnitude subtraction on little-endian Boolean words. A joint
pass pads unequal magnitudes with high zeros before the same-sign case
uses a borrow pass. The counter is a separate model of logical cell
visits and sign decisions. -/
namespace CoconutDecember.PEJ3SignedSubtract

open PEJ3BitSubtract (digit value subtract subtractBits subtractCellCount subtract_spec
  subtract_underflow subtract_success)
open PEJ3BitAdd (add addScans add_spec)

/-- Read the signed magnitude using the same convention as the final
division. Either sign on a zero magnitude reads as zero. -/
def decode (negative : Bool) (bits : List Bool) : ℤ :=
  if negative then -(value bits : ℤ) else (value bits : ℤ)

private def zeros (xs : List Bool) : List Bool := xs.map fun _ => false

private def align : List Bool → List Bool → List Bool × List Bool
  | [], ys => (zeros ys, ys)
  | x :: xs, [] => (x :: xs, zeros (x :: xs))
  | x :: xs, y :: ys =>
    let tails := align xs ys
    (x :: tails.1, y :: tails.2)

/-- Each joint visit reads available heads and emits a pair of padded
cells. Once one list ends, only its missing cells need to be emitted. -/
private def alignScans : List Bool → List Bool → ℕ
  | [], ys => ys.length
  | x :: xs, [] => (x :: xs).length
  | _ :: xs, _ :: ys => alignScans xs ys + 1

private theorem zeros_value (xs : List Bool) : value (zeros xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [zeros, List.map_cons, value, digit, Nat.zero_add] using
      (congrArg (fun y : ℕ => 2*y) ih)

private theorem zeros_length (xs : List Bool) : (zeros xs).length = xs.length := by
  simp [zeros]

private theorem align_spec (xs ys : List Bool) :
    let padded := align xs ys
    padded.1.length = max xs.length ys.length ∧
    padded.2.length = max xs.length ys.length ∧
    value padded.1 = value xs ∧ value padded.2 = value ys ∧
    alignScans xs ys = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [align, alignScans, zeros_value, zeros_length, value]
  | cons x xs ih =>
    cases ys with
    | nil => simp [align, alignScans, zeros_value, zeros_length, value]
    | cons y ys =>
      obtain ⟨hxLen, hyLen, hx, hy, hcost⟩ := ih ys
      simp [align, alignScans, List.length_cons, value, hxLen, hyLen, hx, hy, hcost,
        Nat.succ_max_succ]

private def diff (xs ys : List Bool) : Bool × List Bool :=
  let padded := align xs ys
  let test := subtractBits padded.1 padded.2 false
  if test.2 then (true, (subtractBits padded.2 padded.1 false).1) else (false, test.1)

private def diffScans (xs ys : List Bool) : ℕ :=
  let padded := align xs ys
  alignScans xs ys + subtractCellCount padded.1 padded.2 +
    (if (subtractBits padded.1 padded.2 false).2 then
      subtractCellCount padded.2 padded.1 else 0) + 1

private theorem borrows_iff (xs ys : List Bool) (hlen : xs.length = ys.length) :
    (subtractBits xs ys false).2 = true ↔ value xs < value ys := by
  simpa only [subtract, digit, Nat.add_zero] using subtract_underflow xs ys false hlen

private theorem nonborrow_value (xs ys : List Bool) (hlen : xs.length = ys.length)
    (h : value ys ≤ value xs) :
    (value (subtractBits xs ys false).1 : ℤ) = (value xs : ℤ) - (value ys : ℤ) := by
  have hb : (subtractBits xs ys false).2 = false := by
    cases e : (subtractBits xs ys false).2
    · rfl
    · exact False.elim ((Nat.not_lt_of_ge h) ((borrows_iff xs ys hlen).mp e))
  have hv : value (subtractBits xs ys false).1 = value xs - value ys := by
    simpa only [subtract, digit, Nat.add_zero] using subtract_success xs ys false hlen hb
  rw [hv, Int.ofNat_sub h]

private theorem diff_spec (xs ys : List Bool) :
    let out := diff xs ys
    decode out.1 out.2 = (value xs : ℤ) - (value ys : ℤ) ∧
    out.2.length = max xs.length ys.length ∧
    diffScans xs ys ≤ 3 * max xs.length ys.length + 1 := by
  obtain ⟨hxLen, hyLen, hx, hy, hcost⟩ := align_spec xs ys
  set padded := align xs ys with hp
  have hlen : padded.1.length = padded.2.length := hxLen.trans hyLen.symm
  have hxy := subtract_spec padded.1 padded.2 false hlen
  have hyx := subtract_spec padded.2 padded.1 false hlen.symm
  have hxyScans : subtractCellCount padded.1 padded.2 = padded.1.length := hxy.2.1
  have hyxScans : subtractCellCount padded.2 padded.1 = padded.2.length := hyx.2.1
  dsimp only
  simp only [diff, diffScans, ← hp]
  cases h : (subtractBits padded.1 padded.2 false).2 with
  | false =>
    have hle : value padded.2 ≤ value padded.1 := by
      apply Nat.le_of_not_lt
      intro ht
      have hb := (borrows_iff padded.1 padded.2 hlen).mpr ht
      rw [h] at hb
      contradiction
    have hv := nonborrow_value padded.1 padded.2 hlen hle
    rw [hx, hy] at hv
    simp only [Bool.false_eq_true, if_false, decode]
    exact ⟨hv, hxy.1.trans hxLen, by rw [hcost, hxyScans, hxLen]; omega⟩
  | true =>
    have hlt := (borrows_iff padded.1 padded.2 hlen).mp h
    have hv := nonborrow_value padded.2 padded.1 hlen.symm (Nat.le_of_lt hlt)
    rw [hx, hy] at hv
    simp only [if_true, decode]
    exact ⟨by omega, hyx.1.trans hyLen, by rw [hcost, hxyScans, hyxScans, hxLen, hyLen]; omega⟩

/-- Opposite signs add magnitudes. Equal signs subtract magnitudes in
the order selected by the first sign. Both input signs may encode zero. -/
def sub (xNeg : Bool) (xs : List Bool) (yNeg : Bool) (ys : List Bool) : Bool × List Bool :=
  if xNeg = yNeg then
    if xNeg then diff ys xs else diff xs ys
  else (xNeg, add xs ys)

/-- Charge one sign dispatch, the chosen arithmetic pass or passes,
and the borrow selection when the signs agree. -/
def scans (xNeg : Bool) (xs : List Bool) (yNeg : Bool) (ys : List Bool) : ℕ :=
  1 + if xNeg = yNeg then
    if xNeg then diffScans ys xs else diffScans xs ys
  else addScans xs ys

theorem sub_spec (xNeg : Bool) (xs : List Bool) (yNeg : Bool) (ys : List Bool) :
    let out := sub xNeg xs yNeg ys
    decode out.1 out.2 = decode xNeg xs - decode yNeg ys ∧
    out.2.length ≤ max xs.length ys.length + 1 ∧
    scans xNeg xs yNeg ys ≤ 3 * max xs.length ys.length + 2 := by
  obtain ⟨hd, hdl, hdc⟩ := diff_spec xs ys
  obtain ⟨hr, hrl, hrc⟩ := diff_spec ys xs
  obtain ⟨ha, hal, hac⟩ := add_spec xs ys
  dsimp only at *
  cases xNeg <;> cases yNeg
  · simp only [sub, scans, if_true, Bool.false_eq_true, if_false]
    exact ⟨hd, by omega, by omega⟩
  · simp only [sub, scans, Bool.false_eq_true, if_false, decode, if_true,
      ha, Int.natCast_add]
    exact ⟨by omega, hal, by omega⟩
  · simp only [sub, scans, Bool.true_eq_false, if_false, decode,
      Bool.false_eq_true, if_true, ha, Int.natCast_add]
    exact ⟨by omega, hal, by omega⟩
  · simp only [sub, scans, if_true, Nat.max_comm xs.length ys.length]
    constructor
    · rw [hr]
      simp only [decode, if_true]
      omega
    · rw [Nat.max_comm] at hrl hrc
      exact ⟨by omega, by omega⟩

#print axioms sub_spec

end CoconutDecember.PEJ3SignedSubtract
