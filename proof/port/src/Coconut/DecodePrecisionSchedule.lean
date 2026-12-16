import Coconut.BaseFourCodeInit
import Coconut.CaptureAnchorPrecision

/-! # Decoding precision schedule

Section G.3 (p. 109) computes three exponents by integer comparison.
The resulting dyadic precisions and scale are the scalar parameters of Lemma F.5.
-/

namespace Coconut.DecodePrecisionSchedule

def vandermondeBound (p n : ℕ) : ℕ :=
  (1280 * p * (n + 2)^5)^(n - 1)

def coefficientBound (p n : ℕ) : ℕ := 3 * n * vandermondeBound p n

def toleranceDenominator (n : ℕ) : ℕ := 64 * 4^n

def queryThreshold (p n : ℕ) : ℕ :=
  8 * (coefficientBound p n + 1) * toleranceDenominator n

def coefficientThreshold (n : ℕ) : ℕ := 4 * n * toleranceDenominator n

def scaleThreshold (p n : ℕ) : ℕ := 4 * n * (coefficientBound p n + 1)

def queryBits (p n : ℕ) : ℕ := Nat.clog 2 (queryThreshold p n)

def coefficientBits (n : ℕ) : ℕ := Nat.clog 2 (coefficientThreshold n)

def accumulatorBits (p n : ℕ) : ℕ := Nat.clog 2 (scaleThreshold p n)

/-- The integer code denominator represents the tolerance already used by the decoder. -/
theorem codeTolerance_eq_reciprocal (n : ℕ) :
    BaseFourCodeInit.codeTolerance n = 1 / (toleranceDenominator n : ℝ) := by
  simp only [BaseFourCodeInit.codeTolerance, toleranceDenominator, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, div_div]
  rw [mul_comm ((4 : ℝ)^n) 64]

/-- The common query and ratio precision, or the coefficient precision, for a bit count. -/
noncomputable def precision (bits : ℕ) : ℝ := (2 : ℝ)^(-(bits : ℤ))

private theorem precision_le_reciprocal_iff {threshold bits : ℕ} (h : 0 < threshold) :
    precision bits ≤ 1 / (threshold : ℝ) ↔ Nat.clog 2 threshold ≤ bits := by
  rw [precision, zpow_neg, zpow_natCast, ← one_div, one_div_le_one_div (pow_pos (by norm_num) _) (by exact_mod_cast h)]
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  exact_mod_cast (Iff.rfl : threshold ≤ 2^bits ↔ threshold ≤ 2^bits)

/-- A candidate exponent meets its real-valued budget exactly when it is at least the
chosen exponent. This characterizes the largest allowed dyadic precisions and the
smallest allowed dyadic accumulator scale. -/
theorem exponents_spec (p n j : ℕ) (hn : 0 < n) :
    let C := (coefficientBound p n : ℝ)
    let δ := BaseFourCodeInit.codeTolerance n
    (precision j ≤ δ / (8 * (C + 1)) ↔ queryBits p n ≤ j) ∧
    (precision j ≤ δ / (4 * (n : ℝ)) ↔ coefficientBits n ≤ j) ∧
    (4 * (n : ℝ) * (C + 1) ≤ (2 : ℝ)^j ↔ accumulatorBits p n ≤ j) := by
  have hden : 0 < toleranceDenominator n :=
    Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hquery : 0 < queryThreshold p n :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hden
  have hcoef : 0 < coefficientThreshold n :=
    Nat.mul_pos (Nat.mul_pos (by decide) hn) hden
  dsimp only
  rw [codeTolerance_eq_reciprocal, div_div, div_div]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [queryBits, queryThreshold, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one, mul_comm (toleranceDenominator n : ℝ)] using
      (precision_le_reciprocal_iff (bits := j) hquery)
  · simpa only [coefficientBits, coefficientThreshold, Nat.cast_mul, Nat.cast_ofNat,
      mul_comm (toleranceDenominator n : ℝ)] using
      (precision_le_reciprocal_iff (bits := j) hcoef)
  · rw [accumulatorBits, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact_mod_cast (Iff.rfl : scaleThreshold p n ≤ 2^j ↔ scaleThreshold p n ≤ 2^j)

/-- Scalar inputs to the F.5 accumulator and error bounds, with the same dyadic
precision used for both the query and the ratio. -/
theorem f5_budget (p n : ℕ) (hn : 0 < n) :
    let C := (coefficientBound p n : ℝ)
    let δ := BaseFourCodeInit.codeTolerance n
    let ξ := precision (queryBits p n)
    let ν := precision (queryBits p n)
    let θ := precision (coefficientBits n)
    let E := (2 : ℝ)^(accumulatorBits p n)
    0 < δ ∧ 0 ≤ ν ∧ ξ = ν ∧ ν ≤ δ / (8 * (C + 1)) ∧
    0 ≤ θ ∧ θ ≤ δ / (4 * (n : ℝ)) ∧ 4 * (n : ℝ) * (C + 1) ≤ E := by
  have hpos (j : ℕ) : 0 ≤ precision j :=
    (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
  exact ⟨(BaseFourCodeInit.codeTolerance_pos_le n hn).1, hpos _, rfl,
    (exponents_spec p n (queryBits p n) hn).1.mpr le_rfl,
    hpos _, (exponents_spec p n (coefficientBits n) hn).2.1.mpr le_rfl,
    (exponents_spec p n (accumulatorBits p n) hn).2.2.mpr le_rfl⟩

/-- A one-symbol input makes all three integer thresholds exact powers of two. -/
theorem single_input_exponents (p : ℕ) :
    queryBits p 1 = 13 ∧ coefficientBits 1 = 10 ∧ accumulatorBits p 1 = 4 := by
  have base : coefficientBound p 1 = 3 := by simp [coefficientBound, vandermondeBound]
  unfold queryBits coefficientBits accumulatorBits queryThreshold scaleThreshold
  rw [base]
  decide +kernel

end Coconut.DecodePrecisionSchedule
