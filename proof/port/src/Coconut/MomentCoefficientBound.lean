import Coconut.MomentReconstruction
import Coconut.DecodePrecisionSchedule

/-! Appendix F.1, (F.3). A truncated coefficient sum suffices because
the Lagrange basis coefficients are read at exponents 0 through n−1. -/
namespace Coconut.MomentCoefficientBound

open Finset Polynomial MomentReconstruction
open scoped BigOperators

private noncomputable def mass (n : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑ r ∈ range n, |P.coeff r|

private theorem mass_nonneg (n : ℕ) (P : Polynomial ℝ) : 0 ≤ mass n P :=
  sum_nonneg fun r _ => abs_nonneg (P.coeff r)

private theorem mass_one_le (n : ℕ) : mass n 1 ≤ 1 := by
  cases n with
  | zero => simp [mass]
  | succ n => simp [mass, sum_range_succ', coeff_one]

private theorem mass_mul_X_le (n : ℕ) (P : Polynomial ℝ) :
    mass n (P * X) ≤ mass n P := by
  cases n with
  | zero => simp [mass]
  | succ n =>
    unfold mass
    rw [sum_range_succ', coeff_mul_X_zero, abs_zero, add_zero, sum_range_succ]
    simp only [coeff_mul_X]
    exact le_add_of_nonneg_right (abs_nonneg _)

private theorem mass_linear_le (n : ℕ) (P : Polynomial ℝ) (y : ℝ) :
    mass n (P * (X - C y)) ≤ (1 + |y|) * mass n P := by
  calc
    _ ≤ mass n (P * X) + |y| * mass n P := by
      unfold mass
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro r _
      rw [mul_sub, coeff_sub, coeff_mul_C, mul_comm |y|, ← abs_mul]
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le ((P * X).coeff r) (-(P.coeff r * y))
    _ ≤ mass n P + |y| * mass n P := add_le_add_left (mass_mul_X_le n P) _
    _ = _ := by ring

private theorem mass_basisDivisor_mul_le (n : ℕ) (P : Polynomial ℝ) (x y δ : ℝ)
    (hy : |y| ≤ 1) (hδ : 0 < δ) (hsep : δ ≤ |x-y|) :
    mass n (Lagrange.basisDivisor x y * P) ≤ (2/δ) * mass n P := by
  rw [Lagrange.basisDivisor, mul_assoc, mul_comm (X - C y) P]
  calc
    _ = |(x-y)⁻¹| * mass n (P * (X - C y)) := by
      simp only [mass, coeff_C_mul, abs_mul, mul_sum]
    _ ≤ |(x-y)⁻¹| * ((1+|y|) * mass n P) :=
      mul_le_mul_of_nonneg_left (mass_linear_le n P y) (abs_nonneg _)
    _ = ((1+|y|) / |x-y|) * mass n P := by rw [abs_inv, div_eq_mul_inv]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
      exact (div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)).trans
        (div_le_div_of_nonneg_left (by norm_num) hδ hsep)

private theorem mass_product_le {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (δ : ℝ)
    (hδ : 0 < δ) (s : Finset (Fin n)) (hx : ∀ k ∈ s, |x k| ≤ 1)
    (hsep : ∀ k ∈ s, δ ≤ |x i - x k|) :
    mass n (∏ k ∈ s, Lagrange.basisDivisor (x i) (x k)) ≤ (2/δ)^s.card := by
  induction s using Finset.induction_on with
  | empty => simpa using mass_one_le n
  | @insert k s hk ih =>
    have htail := ih (fun l hl => hx l (mem_insert_of_mem hl))
      (fun l hl => hsep l (mem_insert_of_mem hl))
    rw [prod_insert hk, card_insert_of_notMem hk, pow_succ, mul_comm ((2/δ)^s.card)]
    exact (mass_basisDivisor_mul_le n _ (x i) (x k) δ
      (hx k (mem_insert_self _ _)) hδ (hsep k (mem_insert_self _ _))).trans
      (mul_le_mul_of_nonneg_left htail (div_nonneg (by norm_num) hδ.le))

/-- Coefficient absolute values of the actual interpolation basis sum to
at most one factor allowance per other node, including an empty product. -/
theorem lagrangeCoeff_mass_le {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (δ : ℝ)
    (hδ : 0 < δ) (hx : ∀ k, x k ∈ Set.Icc (1/2 : ℝ) 1)
    (hsep : ∀ j k, j ≠ k → δ ≤ |x j - x k|) :
    (∑ r ∈ range n, |lagrangeCoeff x i r|) ≤ (2/δ)^(n-1) := by
  have h := mass_product_le x i δ hδ (univ.erase i)
    (fun k _ => by rw [abs_of_nonneg (by linarith [(hx k).1])]; exact (hx k).2)
    (fun k hk => hsep i k (Ne.symm (mem_erase.mp hk).1))
  simpa [lagrangeCoeff, Lagrange.basis, mass, card_erase_of_mem (mem_univ i)] using h

theorem isolateCoeff_mass_le {n : ℕ} (x ω : Fin n → ℝ) (i : Fin n) (δ : ℝ)
    (hδ : 0 < δ) (hx : ∀ k, x k ∈ Set.Icc (1/2 : ℝ) 1)
    (hsep : ∀ j k, j ≠ k → δ ≤ |x j - x k|)
    (hω : ∀ j, (1/3 : ℝ) ≤ ω j) :
    (∑ r ∈ range n, |isolateCoeff x ω i r|) ≤ 3 * (n : ℝ) * (2/δ)^(n-1) := by
  have hω' : 0 < ω i := by linarith [hω i]
  have hscale : (n : ℝ) / ω i ≤ 3 * n := by
    apply (div_le_iff₀ hω').mpr
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
      (show 0 ≤ 3 * ω i - 1 by linarith [hω i])]
  calc
    _ = ((n : ℝ) / ω i) * ∑ r ∈ range n, |lagrangeCoeff x i r| := by
      simp only [isolateCoeff, abs_div, abs_mul, Nat.abs_cast, abs_of_pos hω', mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    _ ≤ _ := mul_le_mul hscale (lagrangeCoeff_mass_le x i δ hδ hx hsep)
      (sum_nonneg fun r _ => abs_nonneg _) (by positivity)

private theorem codeWeight_nonneg {n : ℕ} (i : Fin n) : 0 ≤ (codeWeight i : ℝ) := by
  unfold codeWeight
  positivity

/-- The exact position weight sum is the same geometric sum used at decoder entry. -/
theorem codeWeight_sum {n : ℕ} :
    (∑ i : Fin n, (codeWeight i : ℝ)) = (1 - (1/4 : ℝ)^n) / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp (i : Fin n) : n + 1 - i.val = (n - i.val) + 1 := by
      have := i.isLt
      omega
    rw [Fin.sum_univ_castSucc]
    simp only [codeWeight, Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel_left, hp,
      pow_succ, pow_zero, one_mul]
    rw [← Finset.sum_mul]
    change (∑ i : Fin n, (codeWeight i : ℝ)) * (1/4) + 1/4 = _
    rw [ih]
    ring

private theorem codeWeight_sum_le_one (n : ℕ) :
    (∑ i : Fin n, (codeWeight i : ℝ)) ≤ 1 := by
  rw [codeWeight_sum]
  linarith [pow_nonneg (by norm_num : 0 ≤ (1/4 : ℝ)) n]

/-- The actual moment coefficient mass fits the budget C_V of (F.3). -/
theorem codeCoeff_mass_le {n : ℕ} (x ω : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hx : ∀ k, x k ∈ Set.Icc (1/2 : ℝ) 1)
    (hsep : ∀ j k, j ≠ k → δ ≤ |x j - x k|)
    (hω : ∀ j, (1/3 : ℝ) ≤ ω j) :
    (∑ r ∈ range n, |codeCoeff x ω r|) ≤ 3 * (n : ℝ) * (2/δ)^(n-1) := by
  let budget := 3 * (n : ℝ) * (2/δ)^(n-1)
  have hb : 0 ≤ budget := by dsimp [budget]; positivity
  calc
    _ ≤ ∑ r ∈ range n, ∑ i : Fin n, |codeWeight i * isolateCoeff x ω i r| := by
      exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, codeWeight i * ∑ r ∈ range n, |isolateCoeff x ω i r| := by
      rw [sum_comm]
      simp only [abs_mul, abs_of_nonneg (codeWeight_nonneg _), mul_sum]
    _ ≤ ∑ i : Fin n, codeWeight i * budget :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (isolateCoeff_mass_le x ω i δ hδ hx hsep hω) (codeWeight_nonneg i)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hb (codeWeight_sum_le_one n)

/-- G.3's natural-number coefficient bound is the same scalar used in F.5. -/
theorem codeCoeff_mass_le_schedule {p n : ℕ} (hp : 0 < p) (x ω : Fin n → ℝ)
    (hx : ∀ k, x k ∈ Set.Icc (1/2 : ℝ) 1)
    (hsep : ∀ j k, j ≠ k → 1/(640*(p:ℝ)*((n:ℝ)+2)^5) ≤ |x j - x k|)
    (hω : ∀ j, (1/3 : ℝ) ≤ ω j) :
    (∑ r ∈ range n, |codeCoeff x ω r|) ≤ (DecodePrecisionSchedule.coefficientBound p n : ℝ) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have h := codeCoeff_mass_le x ω (1/(640*(p:ℝ)*((n:ℝ)+2)^5))
    (by positivity) hx hsep hω
  have hb : (2 : ℝ)/(1/(640*(p:ℝ)*((n:ℝ)+2)^5)) =
      1280*(p:ℝ)*((n:ℝ)+2)^5 := by
    rw [div_div_eq_mul_div, div_one]
    ring
  rw [hb] at h
  simpa only [DecodePrecisionSchedule.coefficientBound, DecodePrecisionSchedule.vandermondeBound,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using h

-- For one node the basis is an empty product and has mass exactly 1.
example (x : Fin 1 → ℝ) : (∑ r ∈ range 1, |lagrangeCoeff x 0 r|) = 1 := by
  simp [lagrangeCoeff, Lagrange.basis_singleton]

private noncomputable def twoNodes (i : Fin 2) : ℝ :=
  if i = 0 then 1 else 1/2

-- Two nodes at separation 1/2, with the minimum allowed reading weights.
example : (∑ r ∈ range 2, |codeCoeff twoNodes (fun _ => 1/3) r|) ≤ 24 := by
  have hx (i : Fin 2) : twoNodes i ∈ Set.Icc (1/2 : ℝ) 1 := by
    fin_cases i <;> norm_num [twoNodes, Set.mem_Icc]
  have hs (i j : Fin 2) (h : i ≠ j) : (1/2 : ℝ) ≤ |twoNodes i - twoNodes j| := by
    fin_cases i <;> fin_cases j <;> norm_num [twoNodes, abs_of_nonneg, abs_of_nonpos] at *
  have h := codeCoeff_mass_le twoNodes (fun _ => 1/3) (1/2) (by norm_num) hx hs
    (fun _ => le_rfl)
  norm_num at h
  exact h

#print axioms lagrangeCoeff_mass_le
#print axioms isolateCoeff_mass_le
#print axioms codeWeight_sum
#print axioms codeCoeff_mass_le
#print axioms codeCoeff_mass_le_schedule

end Coconut.MomentCoefficientBound
