import Coconut.MomentCoefficientMacroCost

/-! F.3 denominator bounds for the existing signed coefficient evaluator.
These bounds cover factor reads, partial products, and the final signed divisor;
they do not count physical digit moves. -/
namespace Coconut.NoPECoefficientDenominatorWidth

open scoped BigOperators

theorem diffMagnitude {n s : ℕ} (nodes : Fin n → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s) (i j : Fin n) :
    (nodes j - nodes i).natAbs ≤ 2^s := by
  have h : |nodes j - nodes i| ≤ (2 : ℤ)^s :=
    abs_le.mpr ⟨by linarith [(grid i).2, (grid j).1],
      by linarith [(grid j).2, (grid i).1]⟩
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

private theorem prodListMagnitude {s : ℕ} (xs : List ℤ)
    (bound : ∀ a ∈ xs, a.natAbs ≤ 2^s) :
    xs.prod.natAbs ≤ 2^(s * xs.length) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := bound a (List.mem_cons_self ..)
    have hx := ih (fun z hz => bound z (List.mem_cons_of_mem _ hz))
    simp only [List.prod_cons, Int.natAbs_mul, List.length_cons, Nat.mul_succ, pow_add]
    simpa [Nat.mul_comm] using (Nat.mul_le_mul ha hx)

/-- Any interval of a denominator scan has a bound by the number of
visited positions, including a visit to the node which is skipped. -/
theorem scanMagnitude {n s : ℕ} (nodes : Fin n → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s) (j : Fin n)
    (visits : List (Fin n)) :
    (((visits.filter (· != j)).map fun i => nodes j - nodes i).prod).natAbs ≤
      2^(s * visits.length) := by
  let xs := visits.filter (· != j)
  have h := prodListMagnitude (s := s) (xs.map fun i => nodes j - nodes i) (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact diffMagnitude nodes grid i j)
  simp only [List.length_map] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (List.length_filter_le ..)))

theorem denominatorMagnitude {n s : ℕ} (nodes : Fin n → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s) (j : Fin n) :
    (MomentSyntheticQuotient.denominator nodes j).natAbs ≤ 2^(s*(n-1)) := by
  classical
  let f : Fin n → ℤ := fun i => nodes j - nodes i
  let a : Finset (Fin n) := Finset.univ.erase j
  have h : (∏ i ∈ a, |f i|) ≤ ∏ _i ∈ a, (2 : ℤ)^s := by
    apply Finset.prod_le_prod
    · intro i _
      exact abs_nonneg _
    · intro i _
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (diffMagnitude nodes grid i j)
  rw [← Finset.abs_prod, Int.abs_eq_natAbs, Finset.prod_const, ← pow_mul] at h
  have ha : a.card = n-1 := by simp [a]
  rw [ha] at h
  have hcast : ((MomentSyntheticQuotient.denominator nodes j).natAbs : ℤ) ≤
      (2 : ℤ)^(s*(n-1)) := h
  exact_mod_cast hcast

theorem denominatorNonzero {n : ℕ} (nodes : Fin n → ℤ)
    (distinct : Function.Injective nodes) (j : Fin n) :
    MomentSyntheticQuotient.denominator nodes j ≠ 0 := by
  classical
  unfold MomentSyntheticQuotient.denominator
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro i hi
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hi).1 (distinct h).symm)

/-- The actual signed-floor divisor in F.3; the negative case does
not increase the magnitude bound or require a positivity premise. -/
theorem signedDivisorWidth {n s b : ℕ} (nodes : Fin n → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s)
    (distinct : Function.Injective nodes) (j : Fin n)
    (num : ℕ) (hnum : 0 < num) (cap : num < 2^b) :
    let d := MomentSyntheticQuotient.denominator nodes j * (num : ℤ)
    d ≠ 0 ∧ d.natAbs < 2^(s*(n-1)+b) := by
  dsimp only
  constructor
  · exact mul_ne_zero (denominatorNonzero nodes distinct j) (by exact_mod_cast hnum.ne')
  · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
    calc
      _ ≤ 2^(s*(n-1))*num := Nat.mul_le_mul_right _ (denominatorMagnitude nodes grid j)
      _ < _ := Nat.mul_lt_mul_of_pos_left cap (Nat.two_pow_pos _)

open Polynomial

private theorem productCoeffEnvelope {n s : ℕ} (nodes : Fin n → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s)
    (indices : Finset (Fin n)) (r : ℕ) :
    |(∏ i ∈ indices, MomentSyntheticQuotient.factor s (nodes i)).coeff r| ≤
      (2 * (2 : ℤ)^s)^indices.card := by
  classical
  induction indices using Finset.induction_on generalizing r with
  | empty =>
      cases r <;> simp [Polynomial.coeff_one]
  | @insert i a hi ih =>
      let P : ℤ[X] := ∏ j ∈ a, MomentSyntheticQuotient.factor s (nodes j)
      have hA : 0 ≤ (2 : ℤ)^s := by positivity
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      change |(MomentSyntheticQuotient.factor s (nodes i) * P).coeff r| ≤ _
      cases r with
      | zero =>
          simp only [MomentSyntheticQuotient.factor, sub_mul, mul_assoc, coeff_sub,
            coeff_C_mul, coeff_X_mul_zero, mul_zero, zero_sub, abs_neg]
          exact (IntegerProductTable.update_abs_bounds a.card hA
            (grid i).1 (grid i).2 (ih 0) (ih 0)).2.1
      | succ r =>
          simp only [MomentSyntheticQuotient.factor, sub_mul, mul_assoc, coeff_sub,
            coeff_C_mul, coeff_X_mul, MomentSyntheticQuotient.scale]
          exact (IntegerProductTable.update_abs_bounds a.card hA
            (grid i).1 (grid i).2 (ih r) (ih (r+1))).2.2

/-- Every requested quotient digit from the documented product table satisfies
the omitted-product coefficient envelope. The original synthetic recurrence
is used; this is not a bound on a substitute quotient algorithm. -/
theorem quotientMagnitude {m s : ℕ} (nodes : Fin (m+1) → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s)
    (j : Fin (m+1)) (table : ℕ → ℤ)
    (spec : ∀ i ≤ m+1, table i = (MomentSyntheticQuotient.fullProduct s nodes).coeff i)
    (r : ℕ) (hr : r < m+1) :
    |MomentSyntheticQuotient.quotientCoeff table s (nodes j) (m+1) r| ≤
      (2 * (2 : ℤ)^s)^m := by
  rw [MomentSyntheticQuotient.quotientCoeff_spec s nodes j table spec r hr]
  unfold MomentSyntheticQuotient.omittedProduct
  simpa using productCoeffEnvelope nodes grid (Finset.univ.erase j) r

/-- The multiply and the add before the exact binary shift of a synthetic
step. Inputs are the table of that request and the actual scan depth. -/
theorem quotientStepWidth {m s : ℕ} (nodes : Fin (m+1) → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s)
    (j : Fin (m+1)) (table : ℕ → ℤ)
    (spec : ∀ i ≤ m+1, table i = (MomentSyntheticQuotient.fullProduct s nodes).coeff i)
    (k : ℕ) (hk : k < m+1) :
    let a := nodes j * MomentSyntheticQuotient.fromTop table s (nodes j) (m+1) k
    a.natAbs < 2^((m+1)*(s+1)+1) ∧
      (table (m+1-k) + a).natAbs < 2^((m+1)*(s+1)+2) := by
  let A := (2 : ℤ)^s
  let q := MomentSyntheticQuotient.fromTop table s (nodes j) (m+1) k
  have hA : 0 ≤ A := by positivity
  have hq : |q| ≤ (2*A)^m := by
    by_cases hz : k = 0
    · simp [q, hz, MomentSyntheticQuotient.fromTop]
      positivity
    · have h1 : m+1 - (m+1-k) = k := by omega
      have h2 : m+1-k < m+1 := by omega
      have h := quotientMagnitude nodes grid j table spec (m+1-k) h2
      simpa [MomentSyntheticQuotient.quotientCoeff, h1, q, A] using h
  have ha : |nodes j*q| ≤ (2*A)^(m+1) :=
    (IntegerProductTable.update_abs_bounds m hA
      (grid j).1 (grid j).2 hq hq).2.1
  have ht : |table (m+1-k)| ≤ (2*A)^(m+1) := by
    rw [spec _ (by omega), MomentSyntheticQuotient.fullProduct]
    simpa [A] using productCoeffEnvelope nodes grid Finset.univ (m+1-k)
  have h1 := IntegerProductTable.natAbs_lt_two_pow_width s (m+1) ha
  have h2 := IntegerProductTable.natAbs_lt_two_pow_width s (m+1) ht
  have h3 : (table (m+1-k) + nodes j*q).natAbs ≤
      (table (m+1-k)).natAbs + (nodes j*q).natAbs := by
    have h := abs_add_le (table (m+1-k)) (nodes j*q)
    simp only [Int.abs_eq_natAbs, ← Int.natCast_add] at h
    exact_mod_cast h
  refine ⟨h1, ?_⟩
  change (table (m+1-k) + nodes j*q).natAbs < _
  rw [show (m+1)*(s+1)+2 = ((m+1)*(s+1)+1)+1 by omega, pow_succ]
  omega

/-- Both operands passed to the signed floor in the existing F.3 row
calculator. The exponent bits come from the caller's dyadic records.
No lower bound on the size of a nonzero signed denominator is assumed. -/
theorem rowFloorOperands {m s ell k b bNum : ℕ} (nodes : Fin (m+1) → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s)
    (distinct : Function.Injective nodes) (j : Fin (m+1))
    (table : ℕ → ℤ)
    (spec : ∀ i ≤ m+1, table i = (MomentSyntheticQuotient.fullProduct s nodes).coeff i)
    (r num : ℕ) (hr : r < m+1) (hnum : 0 < num) (cap : num < 2^bNum)
    (countWidth : m+1 < 2^b) :
    let q := MomentSyntheticQuotient.quotientCoeff table s (nodes j) (m+1) r
    let a := (2 : ℤ)^(ell+k) * ((m+1 : ℕ) : ℤ) * q
    let d := MomentSyntheticQuotient.denominator nodes j * (num : ℤ)
    a.natAbs < 2^(ell+k+b+(m*(s+1)+1)) ∧ d ≠ 0 ∧ d.natAbs < 2^(s*m+bNum) := by
  dsimp only
  let q := MomentSyntheticQuotient.quotientCoeff table s (nodes j) (m+1) r
  have hq : q.natAbs < 2^(m*(s+1)+1) :=
    IntegerProductTable.natAbs_lt_two_pow_width s m
      (quotientMagnitude nodes grid j table spec r hr)
  constructor
  · change ((2 : ℤ)^(ell+k) * ((m+1 : ℕ) : ℤ) * q).natAbs < _
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    change 2^(ell+k)*(m+1)*q.natAbs < _
    have hsmall : (m+1)*q.natAbs < 2^b * 2^(m*(s+1)+1) := by
      exact (Nat.mul_le_mul_left _ hq.le).trans_lt
        (Nat.mul_lt_mul_of_pos_right countWidth (Nat.two_pow_pos _))
    calc
      _ = 2^(ell+k)*((m+1)*q.natAbs) := by ring
      _ < 2^(ell+k)*(2^b * 2^(m*(s+1)+1)) :=
        Nat.mul_lt_mul_of_pos_left hsmall (Nat.two_pow_pos _)
      _ = _ := by simp only [pow_add]; ring
  · simpa using signedDivisorWidth nodes grid distinct j num hnum cap

/-- Discharge the product-table premise from the exact computation that
`MomentCoefficientMacroCost.runCounted` actually calls. -/
theorem executedTable_spec {m s : ℕ} (nodes : Fin (m+1) → ℤ) (i : ℕ) :
    IntegerProductTable.read (IntegerProductTable.execute s (Array.ofFn nodes)).2.1 i =
      (MomentSyntheticQuotient.fullProduct s nodes).coeff i := by
  rw [IntegerProductTable.productTable_coeff_fin, MomentSyntheticQuotient.fullProduct]
  simp [IntegerProductTable.factor, MomentSyntheticQuotient.factor, MomentSyntheticQuotient.scale]
  congr 1
  refine Fintype.prod_equiv (finCongr (Array.size_ofFn (f := nodes))) _ _ ?_
  intro x
  rfl

/-- Same executed table, so the caller supplies no coefficient values. -/
theorem executedRowFloorOperands {m s ell k b bNum : ℕ} (nodes : Fin (m+1) → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s)
    (distinct : Function.Injective nodes) (j : Fin (m+1))
    (r num : ℕ) (hr : r < m+1) (hnum : 0 < num) (cap : num < 2^bNum)
    (countWidth : m+1 < 2^b) :
    let table := IntegerProductTable.read (IntegerProductTable.execute s (Array.ofFn nodes)).2.1
    let q := MomentSyntheticQuotient.quotientCoeff table s (nodes j) (m+1) r
    let a := (2 : ℤ)^(ell+k) * ((m+1 : ℕ) : ℤ) * q
    let d := MomentSyntheticQuotient.denominator nodes j * (num : ℤ)
    a.natAbs < 2^(ell+k+b+(m*(s+1)+1)) ∧ d ≠ 0 ∧ d.natAbs < 2^(s*m+bNum) :=
  rowFloorOperands nodes grid distinct j _ (fun i _ => executedTable_spec nodes i)
    r num hr hnum cap countWidth

end Coconut.NoPECoefficientDenominatorWidth
