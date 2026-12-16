import Coconut.NoPECoefficientDenominatorWidth

/-! Logical F.3 signed-floor and weighted-sum bit bounds for the existing
integer computation. These are not tape-time or whole-loader guarantees. -/
namespace Coconut.NoPECoefficientAccumulatorWidth

open Coconut.NoPECoefficientDenominatorWidth
open scoped BigOperators

/-- Even with a negative divisor, flooring does not enlarge the magnitude
of an integer numerator. No extra magnitude bit is needed for this step. -/
theorem roundedRowWidth {m s ell k b bNum : ℕ} (nodes : Fin (m+1) → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s)
    (distinct : Function.Injective nodes) (j : Fin (m+1))
    (r num : ℕ) (hr : r < m+1) (hnum : 0 < num) (cap : num < 2^bNum)
    (countWidth : m+1 < 2^b) :
    let table := IntegerProductTable.read (IntegerProductTable.execute s (Array.ofFn nodes)).2.1
    let q := MomentSyntheticQuotient.quotientCoeff table s (nodes j) (m+1) r
    let d := MomentSyntheticQuotient.denominator nodes j
    (MomentSignedRounding.roundTerm (m+1) ell q d num k).natAbs <
      2^(ell+k+b+(m*(s+1)+1)) := by
  dsimp only [MomentSignedRounding.roundTerm]
  exact (Int.natAbs_fdiv_le_natAbs _ _).trans_lt
    (executedRowFloorOperands nodes grid distinct j r num hr hnum cap countWidth).1

/-- The exact row expression consumed by the existing coefficient sum. -/
def executedTerm {m : ℕ} (s ell r : ℕ) (nodes : Fin (m+1) → ℤ)
    (num bits : Fin (m+1) → ℕ) (j : Fin (m+1)) : ℤ :=
  let table := IntegerProductTable.read (IntegerProductTable.execute s (Array.ofFn nodes)).2.1
  let q := MomentSyntheticQuotient.quotientCoeff table s (nodes j) (m+1) r
  let d := MomentSyntheticQuotient.denominator nodes j
  MomentSignedRounding.roundTerm (m+1) ell q d (num j) (bits j)

theorem weightedTermWidth {n P : ℕ} {row : Fin n → ℤ}
    (hb : ∀ j, (row j).natAbs < 2^P) (j : Fin n) :
    ((4 : ℤ)^j.val * row j).natAbs < 2^(2*n+P) := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  change 4^j.val * (row j).natAbs < _
  calc
    _ < 4^j.val * 2^P := Nat.mul_lt_mul_of_pos_left (hb j) (by positivity)
    _ ≤ 4^n * 2^P := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) j.isLt.le)
    _ = _ := by rw [pow_add, pow_mul]; rfl

/-- Any partial sum of the row fold, including untouched/zero rows.
A finite subset also covers any prefix of a reordered enumeration. -/
theorem weightedSumWidth {n b P : ℕ} (row : Fin n → ℤ)
    (cap : n < 2^b) (hb : ∀ j, (row j).natAbs < 2^P)
    (visited : Finset (Fin n)) :
    (∑ j ∈ visited, (4 : ℤ)^j.val * row j).natAbs < 2^(2*n+P+b) := by
  have h : (∑ j ∈ visited, (4 : ℤ)^j.val * row j).natAbs ≤
      ∑ j ∈ visited, ((4 : ℤ)^j.val * row j).natAbs := by
    have hh := Finset.abs_sum_le_sum_abs
      (f := fun j : Fin n => (4 : ℤ)^j.val * row j) visited
    simp only [Int.abs_eq_natAbs] at hh
    exact_mod_cast hh
  have hcard : visited.card ≤ n := by simpa using Finset.card_le_univ visited
  rw [pow_add]
  calc
    _ ≤ ∑ j ∈ visited, ((4 : ℤ)^j.val * row j).natAbs := h
    _ ≤ ∑ _j ∈ visited, 2^(2*n+P) :=
      Finset.sum_le_sum fun j _ => (weightedTermWidth hb j).le
    _ = visited.card * 2^(2*n+P) := by simp
    _ ≤ n * 2^(2*n+P) := Nat.mul_le_mul_right _ hcard
    _ < 2^b * 2^(2*n+P) := Nat.mul_lt_mul_of_pos_right cap (Nat.two_pow_pos _)
    _ = _ := Nat.mul_comm ..

theorem executedAccumulatorWidth {m s ell r u b bNum : ℕ} (nodes : Fin (m+1) → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s)
    (distinct : Function.Injective nodes) (num bits : Fin (m+1) → ℕ)
    (hr : r < m+1) (hnum : ∀ j, 0 < num j) (cap : ∀ j, num j < 2^bNum)
    (bitCap : ∀ j, bits j ≤ u) (countWidth : m+1 < 2^b)
    (visited : Finset (Fin (m+1))) :
    (∑ j ∈ visited, (4 : ℤ)^j.val * executedTerm s ell r nodes num bits j).natAbs <
      2^(2*(m+1)+(ell+u+b+(m*(s+1)+1))+b) := by
  apply weightedSumWidth _ countWidth _ visited
  intro j
  apply (roundedRowWidth nodes grid distinct j r (num j) hr (hnum j) (cap j) countWidth).trans_le
  exact Nat.pow_le_pow_right (by decide) (by have := bitCap j; omega)

/-- Final floor: dividing the accumulated signed integer by 4^n cannot
increase its magnitude.  The denominator is positive even at n=0. -/
theorem finalFloorWidth {n cap : ℕ} (total : ℤ) (ht : total.natAbs < 2^cap) :
    (total.fdiv ((4 : ℤ)^n)).natAbs < 2^cap ∧ ((4 : ℤ)^n).natAbs < 2^(2*n+1) := by
  constructor
  · exact (Int.natAbs_fdiv_le_natAbs _ _).trans_lt ht
  · rw [Int.natAbs_pow]
    change 4^n < 2^(2*n+1)
    rw [pow_succ, pow_mul]
    change 4^n < 4^n*2
    have hh : 0 < (4 : ℕ)^n := by positivity
    omega

/-- Link the terminal integer directly to the counted F.3 coefficient run,
rather than to a separate reference with supplied intermediate rows. -/
theorem countedFinalFloorWidth {m s ell r u b bNum : ℕ} (nodes : Fin (m+1) → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s)
    (distinct : Function.Injective nodes) (num bits : Fin (m+1) → ℕ)
    (hr : r < m+1) (hnum : ∀ j, 0 < num j) (cap : ∀ j, num j < 2^bNum)
    (bitCap : ∀ j, bits j ≤ u) (countWidth : m+1 < 2^b) :
    let total := MomentSignedRounding.accumulate (executedTerm s ell r nodes num bits)
    let q := total.fdiv ((4 : ℤ)^(m+1))
    q.natAbs < 2^(2*(m+1)+(ell+u+b+(m*(s+1)+1))+b) ∧
      (MomentCoefficientMacroCost.runCounted s ell r nodes num bits).1 =
        (q : ℚ) / (2 : ℚ)^ell := by
  constructor
  · apply (Int.natAbs_fdiv_le_natAbs _ _).trans_lt
    exact executedAccumulatorWidth nodes grid distinct num bits hr hnum cap bitCap countWidth
      Finset.univ
  · rw [MomentCoefficientMacroCost.runCounted_value]
    rfl

end Coconut.NoPECoefficientAccumulatorWidth
