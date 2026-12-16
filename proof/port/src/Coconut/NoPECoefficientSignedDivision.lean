import Coconut.NoPECoefficientAccumulatorWidth

/-! Binary division for the signed row floors in F.3. The input digit list
is stored little-endian; transitions consume the most significant
digit first. The clock counts digit transitions, not physical tape moves. -/
namespace Coconut.NoPECoefficientSignedDivision

structure State where
  quotient : ℕ
  remainder : ℕ
  ticks : ℕ
deriving Repr

def step (d bit : ℕ) (s : State) : State :=
  if d ≤ 2 * s.remainder + bit then ⟨2*s.quotient+1, 2 * s.remainder + bit - d, s.ticks+1⟩
  else ⟨2*s.quotient, 2 * s.remainder + bit, s.ticks+1⟩

def value : List ℕ → ℕ
  | [] => 0
  | bit :: tail => bit + 2 * value tail

def digits (a : ℕ) : List ℕ :=
  if h : a = 0 then [] else a % 2 :: digits (a / 2)
termination_by a
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem value_digits (a : ℕ) : value (digits a) = a := by
  rw [digits]
  split
  · simp_all [value]
  · rename_i h
    rw [value, value_digits (a / 2), Nat.add_comm, Nat.div_add_mod]
termination_by a
decreasing_by apply Nat.div_lt_self <;> omega

theorem digits_bit (a bit : ℕ) (h : bit ∈ digits a) : bit < 2 := by
  rw [digits] at h
  split at h
  · simp at h
  · rename_i hn
    rcases List.mem_cons.mp h with he | ht
    · rw [he]; exact Nat.mod_lt _ (by decide)
    · exact digits_bit (a / 2) bit ht
termination_by a
decreasing_by apply Nat.div_lt_self <;> omega

def run (d : ℕ) : List ℕ → State
  | [] => ⟨0, 0, 0⟩
  | bit :: tail => step d bit (run d tail)

theorem step_window {d bit : ℕ} {s : State}
    (hr : s.remainder < d) (hb : bit < 2) :
    2 * s.remainder + bit < 2 * d ∧ (step d bit s).remainder < d := by
  constructor
  · omega
  · unfold step
    split <;> dsimp <;> omega

theorem run_invariant (d : ℕ) (hd : 0 < d) (xs : List ℕ)
    (hb : ∀ bit ∈ xs, bit < 2) :
    let out := run d xs
    value xs = d * out.quotient + out.remainder ∧
      out.remainder < d ∧ out.ticks = xs.length := by
  induction xs with
  | nil => simp [run, value, hd]
  | cons bit tail ih =>
    have hbit := hb bit (by simp)
    have htail := ih (fun j hj => hb j (by simp [hj]))
    rcases htail with ⟨hval, hr, ht⟩
    simp only [run, value, List.length_cons]
    refine ⟨?_, (step_window hr hbit).2, ?_⟩
    · rw [hval]
      dsimp only [step]
      split
      · rename_i h
        dsimp
        have hk : d * (2 * (run d tail).quotient + 1) =
            2 * (d * (run d tail).quotient) + d := by ring
        rw [hk]
        omega
      · dsimp
        have hk : d * (2 * (run d tail).quotient) =
            2 * (d * (run d tail).quotient) := by ring
        rw [hk]
        omega
    · unfold step
      split <;> simpa only using congrArg (· + 1) ht

def correctSign (negative : Bool) (s : State) : ℤ :=
  if negative then -((s.quotient : ℤ) + if s.remainder = 0 then 0 else 1)
  else (s.quotient : ℤ)

private theorem correctSign_spec {a : ℤ} {d : ℕ} {s : State} (hd : 0 < d)
    (hv : a.natAbs = d*s.quotient+s.remainder) (hr : s.remainder < d) :
    correctSign (decide (a < 0)) s = a.fdiv (d : ℤ) := by
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hvZ : (a.natAbs : ℤ) = (d : ℤ)*(s.quotient : ℤ)+(s.remainder : ℤ) := by
    exact_mod_cast hv
  have hrZ : (s.remainder : ℤ) < (d : ℤ) := by exact_mod_cast hr
  rw [Int.fdiv_eq_ediv_of_nonneg _ hdZ.le]
  by_cases ha : a < 0
  · have habs : (a.natAbs : ℤ) = -a := by
      simpa only [Int.natAbs_neg] using Int.natAbs_of_nonneg (a := -a) (by omega)
    rw [habs] at hvZ
    simp only [correctSign, ha, decide_true, if_true]
    by_cases hz : s.remainder = 0
    · simp only [hz, if_true, add_zero]
      exact ((Int.ediv_emod_unique hdZ).mpr
        (show (0 : ℤ) + (d : ℤ) * (-(s.quotient : ℤ)) = a ∧ 0 ≤ 0 ∧ 0 < (d : ℤ) from
          ⟨by simpa [hz, mul_neg] using congrArg Neg.neg hvZ.symm, by omega, hdZ⟩)).1.symm
    · simp only [hz, if_false]
      apply ((Int.ediv_emod_unique hdZ).mpr
        (show (d : ℤ) - (s.remainder : ℤ) + (d : ℤ) * (-((s.quotient : ℤ) + 1)) = a ∧
          0 ≤ (d : ℤ) - (s.remainder : ℤ) ∧ (d : ℤ) - (s.remainder : ℤ) < (d : ℤ) from
          ⟨by rw [mul_neg, mul_add, mul_one]; omega, by omega, by omega⟩)).1.symm
  · rw [Int.natAbs_of_nonneg (by omega)] at hvZ
    simp only [correctSign, ha, decide_false, Bool.false_eq_true, if_false]
    exact ((Int.ediv_emod_unique hdZ).mpr
      (show (s.remainder : ℤ) + (d : ℤ)*(s.quotient : ℤ) = a ∧
        0 ≤ (s.remainder : ℤ) ∧ (s.remainder : ℤ) < (d : ℤ) from
        ⟨by omega, by omega, hrZ⟩)).1.symm

/-- Operand signs choose the quotient sign; the divisor scan uses its magnitude. -/
def divideDigits (a b : ℤ) (xs : List ℕ) : ℤ × ℕ :=
  let s := run b.natAbs xs
  (correctSign (decide ((if b < 0 then -a else a) < 0)) s, s.ticks)

theorem divideDigits_spec (a b : ℤ) (hb : b ≠ 0) (xs : List ℕ)
    (hbits : ∀ bit ∈ xs, bit < 2) (hvalue : value xs = a.natAbs) :
    divideDigits a b xs = (a.fdiv b, xs.length) := by
  have hda : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  obtain ⟨hv, hr, ht⟩ := run_invariant b.natAbs hda xs hbits
  change value xs = _ at hv
  rw [hvalue] at hv
  simp only [divideDigits]
  by_cases hn : b < 0
  · rw [if_pos hn, correctSign_spec (a := -a) hda (by simpa only [Int.natAbs_neg] using hv) hr, ht]
    congr 1
    rw [← Int.natAbs_neg b, Int.natAbs_of_nonneg (a := -b) (by omega), Int.neg_fdiv_neg]
  · rw [if_neg hn, correctSign_spec (a := a) hda hv hr, ht, Int.natAbs_of_nonneg (by omega)]

def binaryFloor (a b : ℤ) : ℤ × ℕ := divideDigits a b (digits a.natAbs)

theorem binaryFloor_spec (a b : ℤ) (hb : b ≠ 0) :
    binaryFloor a b = (a.fdiv b, (digits a.natAbs).length) := by
  apply divideDigits_spec a b hb
  · intro bit hbit
    exact digits_bit a.natAbs bit hbit
  · exact value_digits a.natAbs

theorem roundTerm_refines (n ell : ℕ) (q d : ℤ) (num bits : ℕ)
    (hd : d ≠ 0) (hnum : 0 < num) :
    let a := (2 : ℤ)^(ell + bits) * (n : ℤ) * q
    let b := d * (num : ℤ)
    binaryFloor a b = (MomentSignedRounding.roundTerm n ell q d num bits,
      (digits a.natAbs).length) := by
  apply binaryFloor_spec
  exact mul_ne_zero hd (by exact_mod_cast hnum.ne')

/-- Feed the same denominator and coefficient produced by the executed F.3
table into the digit loop. No independently supplied synthetic coefficient. -/
theorem executedRow_refines {m : ℕ} (s ell r : ℕ) (nodes : Fin (m+1) → ℤ)
    (distinct : Function.Injective nodes) (num bits : Fin (m+1) → ℕ)
    (j : Fin (m+1)) (hnum : 0 < num j) :
    let table := IntegerProductTable.read (IntegerProductTable.execute s (Array.ofFn nodes)).2.1
    let q := MomentSyntheticQuotient.quotientCoeff table s (nodes j) (m+1) r
    let d := MomentSyntheticQuotient.denominator nodes j
    let a := (2 : ℤ)^(ell + bits j) * ((m+1 : ℕ) : ℤ) * q
    binaryFloor a (d * (num j : ℤ)) =
      (NoPECoefficientAccumulatorWidth.executedTerm s ell r nodes num bits j,
        (digits a.natAbs).length) := by
  apply roundTerm_refines
  · exact (MomentSyntheticQuotient.denominator_spec s nodes distinct j).2
  · exact hnum

/-- Fixed-width pre-subtraction register suffices even when the doubling bit
overflows the width used to store the divisor itself. -/
theorem step_registerWidth {d bit width : ℕ} {s : State}
    (hc : d < 2^width) (hr : s.remainder < d) (hb : bit < 2) :
    2 * s.remainder + bit < 2^(width+1) ∧
      (step d bit s).remainder < 2^width := by
  obtain ⟨hu, hn⟩ := step_window hr hb
  rw [pow_succ]
  constructor <;> omega

theorem digits_length_le {a width : ℕ} (h : a < 2^width) :
    (digits a).length ≤ width := by
  induction width generalizing a with
  | zero =>
    have ha : a = 0 := by simpa using (show a < 1 from h)
    simp [ha, digits]
  | succ width ih =>
    rw [digits]
    split
    · simp
    · simp only [List.length_cons]
      apply Nat.succ_le_succ
      apply ih
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using h)

/-- Instantiate the digit clock from the previously verified original row
operand width. This does not charge operand construction or tape-head moves. -/
theorem executedRow_digitClock {m s ell r w bNum : ℕ} (nodes : Fin (m+1) → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s)
    (distinct : Function.Injective nodes) (num bits : Fin (m+1) → ℕ)
    (j : Fin (m+1)) (hr : r < m+1) (hnum : 0 < num j) (cap : num j < 2^bNum)
    (countWidth : m+1 < 2^w) :
    let table := IntegerProductTable.read (IntegerProductTable.execute s (Array.ofFn nodes)).2.1
    let q := MomentSyntheticQuotient.quotientCoeff table s (nodes j) (m+1) r
    let d := MomentSyntheticQuotient.denominator nodes j
    let a := (2 : ℤ)^(ell + bits j) * ((m+1 : ℕ) : ℤ) * q
    (binaryFloor a (d * (num j : ℤ))).2 ≤ ell + bits j + w + (m*(s+1)+1) := by
  dsimp only
  rw [executedRow_refines s ell r nodes distinct num bits j hnum]
  apply digits_length_le
  exact (NoPECoefficientDenominatorWidth.executedRowFloorOperands nodes grid distinct j r
    (num j) hr hnum cap countWidth).1

def executedDigitRow {m : ℕ} (s ell r : ℕ) (nodes : Fin (m+1) → ℤ)
    (num bits : Fin (m+1) → ℕ) (j : Fin (m+1)) : ℤ × ℕ :=
  let table := IntegerProductTable.read (IntegerProductTable.execute s (Array.ofFn nodes)).2.1
  let q := MomentSyntheticQuotient.quotientCoeff table s (nodes j) (m+1) r
  let d := MomentSyntheticQuotient.denominator nodes j
  binaryFloor ((2 : ℤ)^(ell + bits j) * ((m+1 : ℕ) : ℤ) * q) (d * (num j : ℤ))

/-- Replacing every row floor by the digit program preserves the counted F.3
coefficient. The separate final power-of-two quantizer is unchanged. -/
theorem coefficient_refines {m : ℕ} (s ell r : ℕ) (nodes : Fin (m+1) → ℤ)
    (distinct : Function.Injective nodes) (num bits : Fin (m+1) → ℕ)
    (hnum : ∀ j, 0 < num j) :
    MomentSignedRounding.finish (m+1) ell (MomentSignedRounding.accumulate
      fun j => (executedDigitRow s ell r nodes num bits j).1) =
      (MomentCoefficientMacroCost.runCounted s ell r nodes num bits).1 := by
  have hx : (fun j => (executedDigitRow s ell r nodes num bits j).1) =
      NoPECoefficientAccumulatorWidth.executedTerm s ell r nodes num bits := by
    funext j
    exact congrArg Prod.fst (executedRow_refines s ell r nodes distinct num bits j (hnum j))
  rw [hx, MomentCoefficientMacroCost.runCounted_value]
  rfl

open scoped BigOperators in
theorem coefficient_digitClock {m s ell r u w bNum : ℕ} (nodes : Fin (m+1) → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s)
    (distinct : Function.Injective nodes) (num bits : Fin (m+1) → ℕ) (hr : r < m+1)
    (hnum : ∀ j, 0 < num j) (cap : ∀ j, num j < 2^bNum)
    (countWidth : m+1 < 2^w) (bitCap : ∀ j, bits j ≤ u) :
    (∑ j, (executedDigitRow s ell r nodes num bits j).2) ≤
      (m+1) * (ell + u + w + (m*(s+1)+1)) := by
  calc
    _ ≤ ∑ _j : Fin (m+1), (ell + u + w + (m*(s+1)+1)) := by
      apply Finset.sum_le_sum
      intro j _
      have h := executedRow_digitClock (ell := ell) nodes grid distinct num bits j hr (hnum j)
        (cap j) countWidth
      change (executedDigitRow s ell r nodes num bits j).2 ≤ _ at h
      have hb := bitCap j
      omega
    _ = _ := by simp

#guard binaryFloor 5 4 == (1, 3)
#guard binaryFloor (-5) 4 == (-2, 3)
#guard binaryFloor 5 (-4) == (-2, 3)
#guard binaryFloor (-5) (-4) == (1, 3)
#guard binaryFloor (-4) 4 == (-1, 3)
#guard binaryFloor 0 (-4) == (0, 0)
#guard divideDigits (-1) 4 [1, 0, 0] == (-1, 3)

end Coconut.NoPECoefficientSignedDivision
