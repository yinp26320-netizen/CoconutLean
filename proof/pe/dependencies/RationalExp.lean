import RowBudget
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.BigOperators

/-! Appendix J.2, p. 128. Exact rational comparison, summation of R Taylor
terms, and clipping to [0,1]. The module certifies accuracy, without a
machine model for the temporary bit lengths in (J.3). -/
namespace CoconutDecember.J2

def termCount (b : ℕ) : ℕ := 6 * b + 3

def taylor (R : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range R, x^j / j.factorial

def rationalExp (b : ℕ) (x : ℚ) : ℚ :=
  if x = 0 then 1 else if x < -(b : ℚ) then 0 else max 0 (min 1 (taylor (termCount b) x))

@[simp] theorem rationalExp_zero (b : ℕ) : rationalExp b 0 = 1 := by simp [rationalExp]

theorem rationalExp_nonneg (b : ℕ) (x : ℚ) : 0 ≤ rationalExp b x := by
  unfold rationalExp
  split
  · norm_num
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem rationalExp_le_one (b : ℕ) (x : ℚ) : rationalExp b x ≤ 1 := by
  unfold rationalExp
  split
  · exact le_rfl
  split
  · norm_num
  · exact max_le zero_le_one (min_le_left _ _)

private theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 2) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- A single positive term in exp(R) gives the same factorial scale as
the integral estimate in (J.2), without computing logarithms. -/
theorem factorial_term_bound (b R : ℕ) (hR : 6 * b ≤ R) :
    (b : ℝ)^R / R.factorial ≤ (1 / 2 : ℝ)^R := by
  have hbR : (6 : ℝ) * b ≤ R := by exact_mod_cast hR
  have h : ((6 : ℝ) * b)^R / R.factorial ≤ (3 : ℝ)^R := by
    calc
      _ ≤ (R : ℝ)^R / R.factorial :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbR R) (by positivity)
      _ ≤ Real.exp R := Real.pow_div_factorial_le_exp (R : ℝ) (by positivity) R
      _ = (Real.exp 1)^R := by simpa only [mul_one] using Real.exp_nat_mul 1 R
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp_one_le_three R
  calc
    _ = (1 / 6 : ℝ)^R * (((6 : ℝ) * b)^R / R.factorial) := by
      rw [← mul_div_assoc, ← mul_pow]
      norm_num [← mul_assoc]
    _ ≤ (1 / 6 : ℝ)^R * (3 : ℝ)^R := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

private theorem exp_tail (x : ℝ) (R : ℕ) (h : |x| / (R.succ : ℝ) ≤ 1 / 2) :
    |Real.exp x - ∑ j ∈ Finset.range R, x^j / j.factorial| ≤ |x|^R / R.factorial * 2 := by
  have hc : ‖(x : ℂ)‖ / (R.succ : ℝ) ≤ 1 / 2 := by simpa using h
  convert! Complex.exp_bound' (x := (x : ℂ)) (n := R) hc using 1 <;> norm_cast

/-- For negative arguments the first omitted terms have opposite signs.
Bound the tail starting two terms later to recover the absolute first
omitted term as the sharp remainder bound used on p. 128. -/
theorem negative_exp_tail (x : ℝ) (R : ℕ) (hx : x ≤ 0)
    (hr : 2 * |x| ≤ R) :
    |Real.exp x - ∑ j ∈ Finset.range R, x^j / j.factorial| ≤ |x|^R / R.factorial := by
  let t (n : ℕ) : ℝ := x^n / n.factorial
  let P (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, t j
  have hP (n : ℕ) : P (n+1) = P n + t n := Finset.sum_range_succ _ _
  have ht (n : ℕ) : t (n+1) = t n * (x / (n+1 : ℝ)) := by
    simp only [t, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have ha (n : ℕ) : |t n| = |x|^n / n.factorial := by simp [t, abs_div, abs_pow]
  have hR1 : 0 < (R : ℝ) + 1 := by positivity
  have hsmall : 0 ≤ 1 + x / ((R : ℝ)+1) := by
    have hh : -1 ≤ x / ((R : ℝ)+1) := (le_div_iff₀ hR1).2 (by linarith [neg_le_abs x, abs_nonneg x])
    linarith
  have htcombine : |t R + t (R + 1)| + |t (R + 1)| = |t R| := by
    rw [ht R, ← mul_one_add, abs_mul, abs_of_nonneg hsmall, abs_mul, abs_div x _,
      abs_of_pos hR1, abs_of_nonpos hx]
    ring
  have hcut : |Real.exp x - P (R+2)| ≤ |t (R+1)| := by
    have hp : |x| / (((R+2).succ : ℕ) : ℝ) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity)).2
      push_cast
      linarith
    apply (exp_tail x (R+2) hp).trans
    rw [← ha, ht (R+1), abs_mul, abs_div x _]
    push_cast
    rw [abs_of_pos (by positivity : 0 < (R : ℝ) + 1 + 1)]
    have hh : |x| / ((R : ℝ) + 1 + 1) * 2 ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
    rw [mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (abs_nonneg (t (R+1)))
  have hi : Real.exp x - P R = (Real.exp x - P (R+2)) + (t R + t (R+1)) := by
    rw [hP (R+1), hP R]
    ring
  change |Real.exp x - P R| ≤ _
  rw [hi, ← ha]
  exact (abs_add_le ..).trans (by linarith only [hcut, htcombine])

/-- The full geometric estimate in (J.2), before weakening to 2⁻ᵇ. -/
theorem taylor_error_full (b : ℕ) (x : ℚ) (hx : -(b : ℚ) ≤ x) (hx0 : x ≤ 0) :
    |(taylor (termCount b) x : ℝ) - Real.exp (x : ℝ)| ≤ (1 / 2 : ℝ)^(termCount b) := by
  let R := termCount b
  have hR : 6 * b ≤ R := by simp [R, termCount]
  have hx' : -(b : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx0' : (x : ℝ) ≤ 0 := by exact_mod_cast hx0
  have hab : |(x : ℝ)| ≤ b := by rw [abs_of_nonpos hx0']; linarith
  have hr : 2 * |(x : ℝ)| ≤ R := by
    have hi : 6 * (b : ℝ) ≤ R := by exact_mod_cast hR
    linarith [Nat.cast_nonneg b (α := ℝ)]
  rw [abs_sub_comm]
  simp only [taylor, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
  calc
    _ ≤ |(x : ℝ)|^R / R.factorial := negative_exp_tail _ _ hx0' hr
    _ ≤ (b : ℝ)^R / R.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hab _) (by positivity)
    _ ≤ _ := factorial_term_bound b R hR

theorem taylor_error (b : ℕ) (x : ℚ) (hx : -(b : ℚ) ≤ x) (hx0 : x ≤ 0) :
    |(taylor (termCount b) x : ℝ) - Real.exp (x : ℝ)| ≤ (J5.rowUnit b : ℝ) := by
  apply (taylor_error_full b x hx hx0).trans
  simp only [J5.rowUnit, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, ← one_div_pow]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold termCount; omega : b ≤ termCount b)

private theorem cutoff_error (b : ℕ) {x : ℝ} (hx : x ≤ -(b : ℝ)) :
    Real.exp x ≤ 1 / (2 : ℝ)^b := by
  have h2 : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ Real.exp (-(b : ℝ)) := Real.exp_le_exp.mpr hx
    _ = 1 / (Real.exp 1)^b := by
      rw [Real.exp_neg, ← Real.exp_nat_mul, mul_one, one_div]
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) h2 b)

private theorem clip_error (a y : ℝ) (hy : 0 ≤ y) (h1 : y ≤ 1) :
    |max 0 (min 1 a) - y| ≤ |a - y| := by
  rcases le_total a 0 with ha | ha
  · rw [min_eq_right (by linarith), max_eq_left ha, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  rcases le_total a 1 with h | h
  · rw [min_eq_right h, max_eq_right ha]
  · rw [min_eq_left h, max_eq_right zero_le_one, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith

theorem rationalExp_error (b : ℕ) (x : ℚ) (hx : x ≤ 0) :
    |(rationalExp b x : ℝ) - Real.exp (x : ℝ)| ≤ (J5.rowUnit b : ℝ) := by
  have hx' : (x : ℝ) ≤ 0 := by exact_mod_cast hx
  unfold rationalExp
  split
  · rename_i hz
    simp [hz, J5.rowUnit]
  split
  · rename_i hc
    have hc' : (x : ℝ) ≤ -(b : ℝ) := by exact_mod_cast hc.le
    simpa [J5.rowUnit, abs_of_nonneg (Real.exp_pos _).le] using cutoff_error b hc'
  · rename_i hc
    push_cast
    exact (clip_error _ _ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hx')).trans
      (taylor_error b x (le_of_not_gt hc) hx)

#print axioms factorial_term_bound
#print axioms negative_exp_tail
#print axioms taylor_error_full
#print axioms taylor_error
#print axioms rationalExp_zero
#print axioms rationalExp_nonneg
#print axioms rationalExp_le_one
#print axioms rationalExp_error

end CoconutDecember.J2
