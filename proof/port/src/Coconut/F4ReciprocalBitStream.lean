import Lean

/-! F.4 digital reciprocal generation. Read the saved length and precision
records, compute the paper's precision parameters, run the fixed-width
Boolean divider, and pop its actual quotient digits for the Horner port. -/

namespace Coconut.F4ReciprocalBitStream

def valueLE : List Bool → Nat
  | [] => 0
  | bit :: bits => (if bit then 1 else 0) + 2 * valueLE bits

/-- One natural-number doubling and comparison. The true branch performs
one subtraction. The caller then prepends exactly one output digit. -/
def restoreStep (den rem : Nat) : Bool × Nat :=
  let twice := 2 * rem
  if den ≤ twice then (true, twice-den) else (false, twice)

def restore : Nat → Nat → Nat → List Bool → Nat × List Bool
  | 0, _, rem, acc => (rem, acc)
  | fuel+1, den, rem, acc =>
    let step := restoreStep den rem
    restore fuel den step.2 (step.1 :: acc)

def restoring (den u : Nat) : Nat × List Bool := restore u den 1 []

/-- The decision and the remainder of one transition. -/
theorem restoreStep_spec (den rem : Nat) (hr : rem < den) :
    let step := restoreStep den rem
    step.1 = decide (den ≤ 2*rem) ∧ step.2 < den ∧
      2*rem = (if step.1 then den else 0) + step.2 := by
  by_cases h : den ≤ 2*rem
  · simp [restoreStep, h]
    omega
  · simp [restoreStep, h]
    omega

private theorem restoreStep_balance (den rem : Nat) (acc : List Bool) (hr : rem < den) :
    let step := restoreStep den rem
    den * valueLE (step.1 :: acc) + step.2 = 2*(den*valueLE acc+rem) := by
  let step := restoreStep den rem
  have hrem : 2*rem = (if step.1 then den else 0) + step.2 := (restoreStep_spec den rem hr).2.2
  have hcontrib : den * (if step.1 then 1 else 0) = if step.1 then den else 0 := by
    cases step.1 <;> simp
  have hdouble : den * (2 * valueLE acc) = 2 * (den * valueLE acc) :=
    Nat.mul_left_comm _ _ _
  change den * valueLE (step.1 :: acc) + step.2 = _
  rw [valueLE, Nat.mul_add, hcontrib, hdouble, Nat.mul_add]
  omega

/-- After the requested number of digit emissions, the remainder stays
below the denominator and the quotient/remainder pair represents the
original accumulated numerator doubled once per emitted digit. -/
theorem restore_invariant (fuel den rem : Nat) (acc : List Bool) (hr : rem < den) :
    let out := restore fuel den rem acc
    out.2.length = acc.length+fuel ∧ out.1 < den ∧
      den * valueLE out.2 + out.1 = 2^fuel*(den*valueLE acc+rem) := by
  induction fuel generalizing rem acc with
  | zero => simp [restore, hr]
  | succ fuel ih =>
    let step := restoreStep den rem
    have hr' : step.2 < den := (restoreStep_spec den rem hr).2.1
    obtain ⟨hlen, hbound, hval⟩ := ih step.2 (step.1 :: acc) hr'
    dsimp only at hlen hbound hval ⊢
    change (restore fuel den step.2 (step.1 :: acc)).2.length = _ ∧ _ ∧ _
    refine ⟨?_, hbound, ?_⟩
    · rw [hlen, List.length_cons]
      omega
    · change den * valueLE (restore fuel den step.2 (step.1 :: acc)).2 +
        (restore fuel den step.2 (step.1 :: acc)).1 = _
      rw [hval, restoreStep_balance den rem acc hr, Nat.pow_succ, Nat.mul_assoc]

/-- The finite emitted word and final remainder match exact division of
2^u. The exponentiation and division occur only in this specification. -/
theorem division_value (den u : Nat) (hden : 1 < den) :
    let out := restoring den u
    out.2.length = u ∧ valueLE out.2 = 2^u/den ∧ out.1 = 2^u%den := by
  let out := restoring den u
  obtain ⟨hlen, hrem, hvalue⟩ := restore_invariant u den 1 [] hden
  have hLen : out.2.length = u := by simpa only [out, restoring, List.length_nil, Nat.zero_add] using hlen
  have hBound : out.1 < den := hrem
  have hv : den * valueLE out.2 + out.1 = 2^u := by
    simpa only [out, restoring, valueLE, Nat.mul_zero, Nat.zero_add, Nat.mul_one] using hvalue
  refine ⟨hLen, ?_, ?_⟩
  · change valueLE out.2 = 2^u/den
    rw [← hv, Nat.mul_add_div (by omega : 0 < den), Nat.div_eq_of_lt hBound, Nat.add_zero]
  · change out.1 = 2^u%den
    rw [← hv, Nat.mul_comm den (valueLE out.2), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hBound]

#print axioms restoreStep_spec
#print axioms restore_invariant
#print axioms division_value

private def cell (x y borrow : Bool) : Bool × Bool :=
  ((!x && (y || borrow)) || (y && borrow), Bool.xor (Bool.xor x y) borrow)

private theorem cell_balance (x y borrow : Bool) :
    (if x then 1 else 0) + 2 * (if (cell x y borrow).1 then 1 else 0) =
      (if y then 1 else 0) + (if borrow then 1 else 0) + (if (cell x y borrow).2 then 1 else 0) := by
  cases x <;> cases y <;> cases borrow <;> decide

private def subtractFrom : List Bool → List Bool → Bool → Bool × List Bool
  | x :: xs, y :: ys, borrow =>
    let next := cell x y borrow
    let rest := subtractFrom xs ys next.1
    (rest.1, next.2 :: rest.2)
  | _, _, borrow => (borrow, [])

/-- One simultaneous Boolean pass. The borrow is first in the result;
the returned word is little-endian. The arithmetic spec uses equal widths. -/
def subtract (xs ys : List Bool) : Bool × List Bool :=
  subtractFrom xs ys false

theorem valueLE_lt_pow (xs : List Bool) : valueLE xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx : (if x then 1 else 0) < 2 := by cases x <;> decide
    simp only [valueLE, List.length_cons, Nat.pow_succ]
    omega

private theorem subtractFrom_spec (xs ys : List Bool) (borrow : Bool)
    (h : xs.length = ys.length) :
    let r := subtractFrom xs ys borrow
    r.2.length = xs.length ∧
      valueLE xs + 2^xs.length * (if r.1 then 1 else 0) =
        valueLE ys + (if borrow then 1 else 0) + valueLE r.2 := by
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
      obtain ⟨hlen, hval⟩ := ih ys (cell x y borrow).1 ht
      simp only [subtractFrom, List.length_cons, valueLE] at *
      refine ⟨congrArg Nat.succ hlen, ?_⟩
      have hcell := cell_balance x y borrow
      rw [Nat.pow_succ, Nat.mul_comm (2^xs.length) 2, Nat.mul_assoc]
      by_cases flag : (subtractFrom xs ys (cell x y borrow).1).1 = true <;>
        simp [flag] at hval ⊢ <;> omega

theorem subtract_spec (xs ys : List Bool) (h : xs.length = ys.length) :
    let r := subtract xs ys
    r.2.length = xs.length ∧
      valueLE xs + 2^xs.length * (if r.1 then 1 else 0) = valueLE ys + valueLE r.2 := by
  obtain ⟨hlen, hval⟩ := subtractFrom_spec xs ys false h
  refine ⟨hlen, ?_⟩
  unfold subtract
  cases flag : (subtractFrom xs ys false).1 <;> simp [flag] at hval ⊢ <;> exact hval

theorem subtract_borrow_iff (xs ys : List Bool) (h : xs.length = ys.length) :
    (subtract xs ys).1 = true ↔ valueLE xs < valueLE ys := by
  obtain ⟨hlen, hval⟩ := subtract_spec xs ys h
  have hb := valueLE_lt_pow (subtract xs ys).2
  rw [hlen] at hb
  cases e : (subtract xs ys).1 <;>
    simp only [e, Bool.false_eq_true, false_iff, true_iff, if_false, if_true,
      Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hval ⊢ <;> omega

theorem subtract_no_borrow (xs ys : List Bool) (h : xs.length = ys.length)
    (hb : (subtract xs ys).1 = false) :
    valueLE (subtract xs ys).2 = valueLE xs - valueLE ys := by
  have hval := (subtract_spec xs ys h).2
  rw [hb] at hval
  simp only [Bool.false_eq_true, if_false, Nat.mul_zero, Nat.add_zero] at hval
  omega

theorem subtract_residue (xs ys : List Bool) (h : xs.length = ys.length) :
    valueLE (subtract xs ys).2 =
      (valueLE xs + 2^xs.length - valueLE ys) % 2^xs.length := by
  obtain ⟨hlen, hval⟩ := subtract_spec xs ys h
  have hbound := valueLE_lt_pow (subtract xs ys).2
  rw [hlen] at hbound
  cases e : (subtract xs ys).1
  · have hsum : valueLE xs + 2^xs.length - valueLE ys =
        valueLE (subtract xs ys).2 + 2^xs.length := by
      simp only [e, Bool.false_eq_true, if_false, Nat.mul_zero, Nat.add_zero] at hval
      omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hbound]
  · have hsum : valueLE xs + 2^xs.length - valueLE ys =
        valueLE (subtract xs ys).2 := by
      simp only [e, if_true, Nat.mul_one] at hval
      omega
    rw [hsum, Nat.mod_eq_of_lt hbound]

#guard subtract [false, false, true] [true, true, false] = (false, [true, false, false])
#guard subtract [true, true, false] [false, false, true] = (true, [true, true, true])

#print axioms valueLE_lt_pow
#print axioms subtract_spec
#print axioms subtract_borrow_iff
#print axioms subtract_no_borrow
#print axioms subtract_residue

private theorem valueLE_append (xs ys : List Bool) :
    valueLE (xs ++ ys) = valueLE xs + 2^xs.length * valueLE ys := by
  induction xs with
  | nil => simp [valueLE]
  | cons x xs ih =>
    simp only [List.cons_append, valueLE, List.length_cons]
    rw [ih, Nat.mul_add, Nat.pow_succ, Nat.mul_comm (2^xs.length) 2, Nat.mul_assoc]
    omega

private theorem valueLE_take_of_lt_pow (n : Nat) (xs : List Bool)
    (hlen : n ≤ xs.length) (hval : valueLE xs < 2^n) :
    valueLE (xs.take n) = valueLE xs := by
  have htake : (xs.take n).length = n := by
    rw [List.length_take, Nat.min_eq_left hlen]
  have hsum : valueLE (xs.take n) + 2^n * valueLE (xs.drop n) = valueLE xs := by
    have happ := valueLE_append (xs.take n) (xs.drop n)
    rw [List.take_append_drop, htake] at happ
    exact happ.symm
  have hz : valueLE (xs.drop n) = 0 := by
    by_cases h : valueLE (xs.drop n) = 0
    · exact h
    · have hpos : 1 ≤ valueLE (xs.drop n) := by omega
      have hprod := Nat.mul_le_mul_left (2^n) hpos
      rw [Nat.mul_one] at hprod
      omega
  rw [hz, Nat.mul_zero, Nat.add_zero] at hsum
  exact hsum

/-- One restoring division step using one Boolean subtract pass. The
extra top cell prevents a lost carry when doubling the remainder. -/
def bitRestoreStep (den rem : List Bool) : Bool × List Bool :=
  let shifted := false :: rem
  let trial := subtract shifted (den ++ [false])
  (!trial.1, (if trial.1 then shifted else trial.2).take den.length)

theorem bitRestoreStep_spec (den rem : List Bool) (hlen : rem.length = den.length)
    (hrem : valueLE rem < valueLE den) :
    let step := bitRestoreStep den rem
    let sem := restoreStep (valueLE den) (valueLE rem)
    step.2.length = den.length ∧ step.1 = sem.1 ∧ valueLE step.2 = sem.2 := by
  let shifted := false :: rem
  let denExt := den ++ [false]
  let trial := subtract shifted denExt
  let merged := if trial.1 then shifted else trial.2
  let sem := restoreStep (valueLE den) (valueLE rem)
  have heq : shifted.length = denExt.length := by
    simp [shifted, denExt, hlen]
  have hshort : den.length ≤ shifted.length := by simp [shifted, hlen]
  have hshift : valueLE shifted = 2*valueLE rem := by simp [shifted, valueLE]
  have hpad : valueLE denExt = valueLE den := by simp [denExt, valueLE_append, valueLE]
  have htest : trial.1 = true ↔ 2 * valueLE rem < valueLE den := by
    have h := subtract_borrow_iff shifted denExt heq
    rw [hshift, hpad] at h
    exact h
  have hmLen : den.length ≤ merged.length := by
    by_cases b : trial.1
    · simp only [merged, if_pos b]
      exact hshort
    · simp only [merged, if_neg b]
      exact (subtract_spec shifted denExt heq).1 ▸ hshort
  have hsem : (!trial.1) = sem.1 ∧ valueLE merged = sem.2 := by
    cases e : trial.1
    · have hge : valueLE den ≤ 2 * valueLE rem := by
        have hnot : ¬ 2 * valueLE rem < valueLE den := by
          intro h
          exact Bool.noConfusion (e.symm.trans (htest.mpr h))
        omega
      have hsub := subtract_no_borrow shifted denExt heq e
      rw [hshift, hpad] at hsub
      simp [sem, restoreStep, merged, e, hge, show valueLE trial.2 = _ from hsub]
    · have hlt := htest.mp e
      simp [sem, restoreStep, merged, e, show ¬valueLE den ≤ 2*valueLE rem by omega, hshift]
  have hb : valueLE merged < 2^den.length := by
    rw [hsem.2]
    exact Nat.lt_trans (restoreStep_spec (valueLE den) (valueLE rem) hrem).2.1 (valueLE_lt_pow den)
  change (merged.take den.length).length = den.length ∧ (!trial.1) = sem.1 ∧
    valueLE (merged.take den.length) = sem.2
  exact ⟨by simp [List.length_take, Nat.min_eq_left hmLen], hsem.1,
    (valueLE_take_of_lt_pow den.length merged hmLen hb).trans hsem.2⟩

/-- Emit one digit per remaining iteration, keeping a fixed-width
Boolean remainder. Prepending the new digit yields little-endian order. -/
def bitRestore : Nat → List Bool → List Bool → List Bool → List Bool × List Bool
  | 0, _, rem, acc => (rem, acc)
  | fuel+1, den, rem, acc =>
    let step := bitRestoreStep den rem
    bitRestore fuel den step.2 (step.1 :: acc)

theorem bitRestore_refine (fuel : Nat) (den rem acc : List Bool)
    (hlen : rem.length = den.length) (hrem : valueLE rem < valueLE den) :
    let out := bitRestore fuel den rem acc
    out.1.length = den.length ∧
      (valueLE out.1, out.2) = restore fuel (valueLE den) (valueLE rem) acc := by
  induction fuel generalizing rem acc with
  | zero => exact ⟨hlen, rfl⟩
  | succ fuel ih =>
    let step := bitRestoreStep den rem
    let sem := restoreStep (valueLE den) (valueLE rem)
    obtain ⟨hwidth, hbit, hval⟩ := bitRestoreStep_spec den rem hlen hrem
    have hremainder : valueLE step.2 < valueLE den := by
      rw [hval]
      exact (restoreStep_spec (valueLE den) (valueLE rem) hrem).2.1
    obtain ⟨hfixed, hstep⟩ := ih step.2 (step.1 :: acc) hwidth hremainder
    refine ⟨hfixed, hstep.trans ?_⟩
    change restore fuel (valueLE den) (valueLE step.2) (step.1 :: acc) =
      restore fuel (valueLE den) sem.2 (sem.1 :: acc)
    rw [hval, hbit]

private theorem valueLE_replicate_false (n : Nat) :
    valueLE (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, valueLE, ih]

def restoringBits (den : List Bool) (u : Nat) : List Bool × List Bool :=
  bitRestore u den (true :: List.replicate (den.length-1) false) []

theorem divisionBits_value (den : List Bool) (u : Nat) (hden : 1 < valueLE den) :
    let out := restoringBits den u
    out.1.length = den.length ∧ out.2.length = u ∧
      valueLE out.2 = 2^u / valueLE den ∧ valueLE out.1 = 2^u % valueLE den := by
  let initial : List Bool := true :: List.replicate (den.length-1) false
  have hpos : 0 < den.length := by
    cases den with
    | nil => simp [valueLE] at hden
    | cons _ _ => simp
  have hlen : initial.length = den.length := by
    simp only [initial, List.length_cons, List.length_replicate]
    omega
  have hone : valueLE initial = 1 := by
    simp [initial, valueLE, valueLE_replicate_false]
  have hrem : valueLE initial < valueLE den := hone.symm ▸ hden
  obtain ⟨hfixed, href⟩ := bitRestore_refine u den initial [] hlen hrem
  rw [hone] at href
  have hout : (valueLE (restoringBits den u).1, (restoringBits den u).2) =
      restoring (valueLE den) u := href
  have hword := congrArg Prod.snd hout
  obtain ⟨hquotLen, hquot, hremVal⟩ := division_value (valueLE den) u hden
  exact ⟨hfixed, (congrArg List.length hword).trans hquotLen,
    (congrArg valueLE hword).trans hquot, (congrArg Prod.fst hout).trans hremVal⟩

#guard bitRestoreStep [true, true] [false, true] = (true, [true, false])
#guard bitRestoreStep [true, true] [true, false] = (false, [false, true])

#guard restoringBits [true, true] 5 = ([false, true], [false, true, false, true, false])

#print axioms bitRestoreStep_spec
#print axioms bitRestore_refine
#print axioms divisionBits_value

/-- The empty stack requests exit. Otherwise expose one actual digit
and its successor stack. -/
def pop : List Bool → Option (Bool × List Bool)
  | [] => none
  | bit :: rest => some (bit, rest)

def popPrefix : Nat → List Bool → List Bool × List Bool
  | 0, stack => ([], stack)
  | fuel + 1, stack =>
    match pop stack with
    | none => ([], [])
    | some (bit, rest) =>
      let out := popPrefix fuel rest
      (bit :: out.1, out.2)

theorem popPrefix_spec (fuel : Nat) (stack : List Bool) :
    popPrefix fuel stack = (stack.take fuel, stack.drop fuel) := by
  induction fuel generalizing stack with
  | zero => rfl
  | succ fuel ih => cases stack <;> simp [popPrefix, pop, ih]

private theorem pop_eq_head_tail (stack : List Bool) :
    pop stack = stack[0]?.map (fun bit => (bit, stack.drop 1)) := by
  cases stack <;> rfl

/-- High zero digits occupy ordinary stack cells, so exit depends on
the length of the stack rather than its integer value. -/
theorem pop_exit_iff (j : Nat) (stack : List Bool) :
    pop (popPrefix j stack).2 = none ↔ stack.length ≤ j := by
  rw [popPrefix_spec]
  have h (xs : List Bool) : pop xs = none ↔ xs = [] := by
    cases xs <;> simp [pop]
  rw [h, List.drop_eq_nil_iff]

theorem valueLE_testBit (stack : List Bool) (j : Nat) :
    (valueLE stack).testBit j = stack[j]?.getD false := by
  induction stack generalizing j with
  | nil => simp [valueLE]
  | cons bit tail ih =>
    cases j with
    | zero => cases bit <;> simp [valueLE, Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ]
      have h : valueLE (bit :: tail) / 2 = valueLE tail := by
        cases bit <;> simp only [valueLE, Bool.false_eq_true, if_false, if_true] <;> omega
      rw [h, ih]
      rfl

theorem popPrefix_digit (stack : List Bool) (j : Nat) (hj : j < stack.length) :
    pop (popPrefix j stack).2 =
      some ((valueLE stack).testBit j, stack.drop (j+1)) := by
  rw [popPrefix_spec, pop_eq_head_tail]
  simp only [List.getElem?_drop, Nat.add_zero, List.drop_drop]
  rw [valueLE_testBit, List.getElem?_eq_getElem hj]
  rfl

#print axioms popPrefix_spec
#print axioms pop_exit_iff
#print axioms valueLE_testBit
#print axioms popPrefix_digit

/-- The saved digit tapes use the C.5 four-glyph alphabet:
0 and 1 are payload bits, 2 is plus, and 3 is the record stop. -/
abbrev Glyph := Fin 4

def recordBit (b : Bool) : Glyph := if b then 1 else 0

/-- Framing for specifying the already saved MSB-first integer records. -/
def frame (bits : List Bool) : List Glyph := 2 :: (bits.map recordBit ++ [3])

structure ReadResult where
  bitsLE : List Bool
  tail : List Glyph
  reads : Nat
  deriving DecidableEq, Repr

private def readDigits (bitsLE : List Bool) (reads : Nat) : List Glyph → Option ReadResult
  | [] => none
  | glyph :: tail =>
    if glyph.val < 2 then
      readDigits (decide (glyph.val = 1) :: bitsLE) (reads+1) tail
    else if glyph = 3 then some ⟨bitsLE, tail, reads+1⟩
    else none

/-- Consume the start marker, the actual digits and the first stop. -/
def readRecord : List Glyph → Option ReadResult
  | start :: tail => if start = 2 then readDigits [] 1 tail else none
  | [] => none

private theorem readDigits_framed (bits : List Bool) (tail : List Glyph)
    (bitsLE : List Bool) (reads : Nat) :
    readDigits bitsLE reads (bits.map recordBit ++ 3 :: tail) =
      some ⟨bits.reverse ++ bitsLE, tail, reads + bits.length + 1⟩ := by
  induction bits generalizing bitsLE reads with
  | nil => simp [readDigits, show ¬ (3 : Glyph).val < 2 by decide]
  | cons b bits ih =>
    cases b <;>
      simp [readDigits, recordBit, List.reverse_cons, List.append_assoc, ih] <;> omega

theorem readRecord_framed (bits : List Bool) (tail : List Glyph) :
    readRecord (frame bits ++ tail) = some ⟨bits.reverse, tail, bits.length+2⟩ := by
  simp [readRecord, frame, List.append_assoc, readDigits_framed]
  omega

#print axioms readRecord_framed

/-- Binary ceiling logarithm. Both small values have precision zero. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else (n-1).log2 + 1

/-- This characterizes the exact ceiling, including the power-of-two case. -/
theorem ceilLog2_le_iff (n j : Nat) : ceilLog2 n ≤ j ↔ n ≤ 2^j := by
  unfold ceilLog2
  split
  · have hp : 0 < (2 : Nat)^j := Nat.two_pow_pos j
    omega
  · have h : 0 < n-1 := by omega
    have hlog := Nat.log2_lt (n := n-1) (k := j) (by omega : n-1 ≠ 0)
    omega

def precision (bAnchor t0 : Nat) : Nat := bAnchor + ceilLog2 (t0+2)

def digitBudget (n bAnchor t0 : Nat) : Nat :=
  t0 + 2 * precision bAnchor t0 + ceilLog2 n + 6

#print axioms ceilLog2_le_iff

private theorem four_pow_mod_six (k : Nat) : (4 : Nat)^(k+1) % 6 = 4 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- The first reciprocal digit for three is one at every positive even precision. -/
theorem three_quotient_odd_of_pos_even (u : Nat) (hpos : 0 < u) (heven : u % 2 = 0) :
    ((2 : Nat)^u / 3) % 2 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, u = 2 * (k+1) := ⟨u / 2 - 1, by omega⟩
  have h4 : 2^u % 6 = 4 := by
    rw [hk, Nat.pow_mul]
    exact four_pow_mod_six k
  omega

#print axioms three_quotient_odd_of_pos_even

structure Records where
  length : List Glyph
  anchor : List Glyph
  iteration : List Glyph
  deriving DecidableEq, Repr

structure Stream where
  precision : Nat
  budget : Nat
  bits : List Bool
  remainder : List Bool
  inputReads : Nat
  unread : Records
  deriving DecidableEq, Repr

inductive Entry
  | directA
  | reciprocal (out : Stream)
  deriving DecidableEq, Repr

/-- The three record heads are independent. Only the digit count and
record interpretation use natural-number control. The restoring divider
takes the actual saved length bits, with no reconstructed divisor. -/
def run (input : Records) : Option Entry := do
  let n ← readRecord input.length
  let b ← readRecord input.anchor
  let t ← readRecord input.iteration
  let size := valueLE n.bitsLE
  if size = 1 then
    return .directA
  else if 1 < size then
    let anchor := valueLE b.bitsLE
    let iteration := valueLE t.bitsLE
    let budget := digitBudget size anchor iteration
    let (remainder, bits) := restoringBits n.bitsLE budget
    return .reciprocal ⟨precision anchor iteration, budget, bits, remainder,
      n.reads+b.reads+t.reads, ⟨n.tail, b.tail, t.tail⟩⟩
  else none

def framedRecords (n b t : List Bool) (tail : Records) : Records :=
  ⟨frame n ++ tail.length, frame b ++ tail.anchor, frame t ++ tail.iteration⟩

theorem run_directA (n b t : List Bool) (tail : Records)
    (hn : valueLE n.reverse = 1) :
    run (framedRecords n b t tail) = some .directA := by
  simp [run, framedRecords, readRecord_framed, hn]

/-- From the recovered binary records alone, the executed divider
produces the fixed-width quotient and exact remainder. All three record
suffixes are preserved and the read count includes sign and stop. -/
theorem run_framed (n b t : List Bool) (tail : Records) (hn : 1 < valueLE n.reverse) :
    let size := valueLE n.reverse
    let anchor := valueLE b.reverse
    let iteration := valueLE t.reverse
    let u := digitBudget size anchor iteration
    ∃ out, run (framedRecords n b t tail) = some (.reciprocal out) ∧
      out.precision = precision anchor iteration ∧ out.budget = u ∧
      out.bits.length = u ∧ out.remainder.length = n.length ∧
      valueLE out.bits = 2^u / size ∧ valueLE out.remainder = 2^u % size ∧
      out.inputReads = n.length + b.length + t.length + 6 ∧ out.unread = tail := by
  dsimp only
  let u := digitBudget (valueLE n.reverse) (valueLE b.reverse) (valueLE t.reverse)
  let div := restoringBits n.reverse u
  obtain ⟨hrlen, hblen, hq, hr⟩ := divisionBits_value n.reverse u hn
  rw [List.length_reverse] at hrlen
  have hneq : valueLE n.reverse ≠ 1 := by omega
  let out : Stream := ⟨precision (valueLE b.reverse) (valueLE t.reverse),
    u, div.2, div.1, n.length+b.length+t.length+6, tail⟩
  refine ⟨out, ?_, rfl, rfl, hblen, hrlen, hq, hr, rfl, rfl⟩
  simp [run, framedRecords, readRecord_framed, hneq, hn, out, div, u]
  omega

/-- The j-th successful pop supplies bit j of the quotient, starting at
zero. A pop at or beyond the budget requests exit. -/
theorem run_pop_trace (n b t : List Bool) (tail : Records) (hn : 1 < valueLE n.reverse) :
    let size := valueLE n.reverse
    let u := digitBudget size (valueLE b.reverse) (valueLE t.reverse)
    ∃ out, run (framedRecords n b t tail) = some (.reciprocal out) ∧
      (∀ j < u, pop (popPrefix j out.bits).2 =
        some ((2^u / size : Nat).testBit j, out.bits.drop (j+1))) ∧
      (∀ j, pop (popPrefix j out.bits).2 = none ↔ u ≤ j) ∧
      popPrefix u out.bits = (out.bits, []) := by
  dsimp only
  obtain ⟨out, hRun, _, _, hLen, _, hQ, _, _, _⟩ := run_framed n b t tail hn
  refine ⟨out, hRun, ?_, ?_, ?_⟩
  · intro j hj
    rw [← hQ]
    exact popPrefix_digit _ _ (hLen.symm ▸ hj)
  · intro j
    rw [pop_exit_iff, hLen]
  · rw [← hLen, popPrefix_spec, List.take_length, List.drop_length]

/-- A semantic digit-port assignment for repeated Horner calls. Instantiate
the port with the consumer's digit slot, and the scalar type with its
coordinate type. The stack and the written vector are returned together. -/
def popToPort {α : Type} [OfNat α 0] [OfNat α 1] {p : Nat}
    (port : Fin p) (v : Fin p → α) (bits : List Bool) :
    Option (Bool × (Fin p → α) × List Bool) :=
  (pop bits).map fun (bit, rest) =>
    (bit, fun i => if i = port then (if bit then 1 else 0) else v i, rest)

theorem popToPort_spec {α : Type} [OfNat α 0] [OfNat α 1] {p : Nat}
    (port : Fin p) (v : Fin p → α) (bit : Bool) (rest : List Bool) :
    ∃ w, popToPort port v (bit :: rest) = some (bit, w, rest) ∧
      w port = (if bit then 1 else 0) ∧ (∀ i ≠ port, w i = v i) := by
  refine ⟨fun i => if i = port then (if bit then 1 else 0) else v i, rfl, ?_, ?_⟩
  · simp
  · intro i hi
    simp [hi]

theorem popToPort_exit {α : Type} [OfNat α 0] [OfNat α 1] {p : Nat}
    (port : Fin p) (v : Fin p → α) : popToPort port v [] = none := rfl

theorem run_three_even_first (n b t : List Bool) (tail : Records)
    (hn : valueLE n.reverse = 3)
    (heven : digitBudget 3 (valueLE b.reverse) (valueLE t.reverse) % 2 = 0) :
    ∃ out, run (framedRecords n b t tail) = some (.reciprocal out) ∧
      pop out.bits = some (true, out.bits.drop 1) := by
  have hgt : 1 < valueLE n.reverse := by omega
  obtain ⟨out, hRun, hPop, _, _⟩ := run_pop_trace n b t tail hgt
  rw [hn] at hPop
  let u := digitBudget 3 (valueLE b.reverse) (valueLE t.reverse)
  have hpos : 0 < u := by unfold u digitBudget; omega
  have h := hPop 0 hpos
  rw [Nat.testBit_zero, three_quotient_odd_of_pos_even u hpos heven] at h
  exact ⟨out, hRun, h⟩

#print axioms run_directA
#print axioms run_framed
#print axioms run_pop_trace
#print axioms popToPort_spec
#print axioms popToPort_exit
#print axioms run_three_even_first

/-- The paired subtraction traverses one extra guard position. The
selected remainder is reduced to the original denominator width. -/
theorem bitRestoreStep_buffers (den rem : List Bool)
    (hwidth : rem.length = den.length) (hrem : valueLE rem < valueLE den) :
    let shifted := false :: rem
    let extended := den ++ [false]
    shifted.length = den.length+1 ∧ extended.length = den.length+1 ∧
      (subtract shifted extended).2.length = den.length+1 ∧
      (bitRestoreStep den rem).2.length = den.length := by
  dsimp only
  have hpair : (false :: rem).length = (den ++ [false]).length := by simp [hwidth]
  have hdiff := (subtract_spec (false :: rem) (den ++ [false]) hpair).1
  exact ⟨by simp [hwidth], by simp, hdiff.trans (by simp [hwidth]),
    (bitRestoreStep_spec den rem hwidth hrem).1⟩

/-- Each division round pushes one digit, including zero digits. -/
theorem bitRestore_push_count (fuel : Nat) (den rem acc : List Bool) :
    (bitRestore fuel den rem acc).2.length = acc.length + fuel := by
  induction fuel generalizing rem acc with
  | zero => rfl
  | succ fuel ih =>
    simp only [bitRestore, ih, List.length_cons]
    omega

#print axioms bitRestoreStep_buffers
#print axioms bitRestore_push_count

private def noTail : Records := ⟨[], [], []⟩

-- Every bit counts, including the zero above the last one for n = 4.
#guard (run (framedRecords [true, false] [false] [false] noTail)).map (fun e =>
  match e with
  | .directA => false
  | .reciprocal out =>
    decide (out.precision = 1 ∧ out.budget = 9 ∧
      out.bits = List.replicate 8 false ++ [true] ∧ valueLE out.remainder = 0)) = some true

#guard (run (framedRecords [true, true] [false] [false] noTail)).map (fun e =>
  match e with
  | .directA => false
  | .reciprocal out =>
    decide (out.budget = 10 ∧ valueLE out.bits = 341 ∧ valueLE out.remainder = 1 ∧
      pop out.bits = some (true, out.bits.drop 1) ∧ pop (popPrefix 10 out.bits).2 = none)) = some true

#guard (run (framedRecords [true, false, false] [false] [false] noTail)).map (fun e =>
  match e with
  | .directA => false
  | .reciprocal out =>
    decide (out.budget = 10 ∧ out.bits = List.replicate 8 false ++ [true, false] ∧
      valueLE out.remainder = 0)) = some true

#guard run (framedRecords [true] [true, false] [true] noTail) = some .directA
#guard (run (framedRecords [false] [false] [false] noTail)).isNone
#guard (run ⟨[2, 1], frame [false], frame [false]⟩).isNone

end Coconut.F4ReciprocalBitStream
