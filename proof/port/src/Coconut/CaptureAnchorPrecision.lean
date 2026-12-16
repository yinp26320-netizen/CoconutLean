import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic

/-! # Anchor precision for a bounded capture position

Section G.3 (p. 110) chooses the bit count before the capture. Lemma C.3,
equation (C.1), supplies a lower bound for the logical reading at its actual
position. Lemma F.4 (p. 100) uses the resulting dyadic lower bound.
-/

namespace Coconut.CaptureAnchorPrecision

def anchorDenominator (p j : ℕ) : ℕ := 48 * p^3 * j^2

def anchorBits (p V : ℕ) : ℕ := Nat.clog 2 (anchorDenominator p V)

/-- A bit bound computed from the two input sizes. -/
theorem anchorBits_le (p V : ℕ) :
    anchorBits p V ≤ 6 + 3 * Nat.clog 2 p + 2 * Nat.clog 2 V := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have hp := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) p) 3
  have hV := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) V) 2
  calc
    anchorDenominator p V ≤ (2^6 * (2^(Nat.clog 2 p))^3) * (2^(Nat.clog 2 V))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide : 48 ≤ 2^6) hp) hV
    _ = 2^(6 + 3 * Nat.clog 2 p + 2 * Nat.clog 2 V) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.mul_comm 3 (Nat.clog 2 p),
        Nat.mul_comm 2 (Nat.clog 2 V), Nat.pow_mul, Nat.pow_mul]

/-- The bit bound is attained when both inputs are powers of two: the factor 48
lies strictly above 32 and at most 64. -/
theorem anchorBits_pow_two (a v : ℕ) :
    anchorBits (2^a) (2^v) = 6 + 3*a + 2*v := by
  have hhi := anchorBits_le (2^a) (2^v)
  simp only [Nat.clog_pow 2 _ (by decide)] at hhi
  have hden : anchorDenominator (2^a) (2^v) = 48 * 2^(3*a + 2*v) := by
    unfold anchorDenominator
    rw [Nat.pow_add, Nat.mul_comm 3 a, Nat.mul_comm 2 v, Nat.pow_mul, Nat.pow_mul]
    ac_rfl
  have hlo : 2^(5 + (3*a + 2*v)) < anchorDenominator (2^a) (2^v) := by
    rw [hden, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by decide : 2^5 < 48) (Nat.two_pow_pos _)
  have hbits : 5 + (3*a + 2*v) < anchorBits (2^a) (2^v) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hlo
  omega

/-- Rounding the denominator up to a power of two gives a lower reciprocal.
The reciprocal stays exact precisely for power-of-two denominators. -/
theorem dyadic_rounding_spec {K : ℕ} (hK : 0 < K) :
    (2 : ℝ)^(-(Nat.clog 2 K : ℤ)) ≤ 1 / (K : ℝ) ∧
    ((2 : ℝ)^(-(Nat.clog 2 K : ℤ)) = 1 / (K : ℝ) ↔ ∃ k : ℕ, K = 2^k) := by
  rw [zpow_neg, zpow_natCast, ← one_div]
  constructor
  · apply one_div_le_one_div_of_le (by exact_mod_cast hK)
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) K
  · constructor
    · intro heq
      have hc : (2 : ℝ)^(Nat.clog 2 K) = (K : ℝ) :=
        inv_injective (by simpa only [one_div] using heq)
      exact ⟨Nat.clog 2 K, by exact_mod_cast hc.symm⟩
    · rintro ⟨k, rfl⟩
      rw [Nat.clog_pow 2 k (by decide)]
      simp

/-- Convert the actual position's logical reading bound into the dyadic
entry condition for a call made with the budget V. -/
theorem dyadic_le_capture {p i V : ℕ} (hp : 0 < p) (hi : 0 < i) (hiV : i ≤ V)
    {B : ℝ} (hB : 1 / (48 * (p : ℝ)^3 * (i : ℝ)^2) ≤ B) :
    (2 : ℝ)^(-(anchorBits p V : ℤ)) ≤ B := by
  have hpos : 0 < anchorDenominator p i :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 48) (Nat.pow_pos hp)) (Nat.pow_pos hi)
  have hden : anchorDenominator p i ≤ anchorDenominator p V :=
    Nat.mul_le_mul_left (48 * p^3) (Nat.pow_le_pow_left hiV 2)
  calc
    (2 : ℝ)^(-(anchorBits p V : ℤ)) ≤ 1 / (anchorDenominator p V : ℝ) :=
      (dyadic_rounding_spec (lt_of_lt_of_le hpos hden)).1
    _ ≤ 1 / (anchorDenominator p i : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hpos) (by exact_mod_cast hden)
    _ ≤ B := by simpa [anchorDenominator] using hB

-- Real-valued calls at the first and last allowed positions, with a non-power-of-two budget.
example : (2 : ℝ)^(-(anchorBits 3 5 : ℤ)) ≤ 1 / (48 * (3 : ℝ)^3 * (1 : ℝ)^2) :=
  dyadic_le_capture (p := 3) (i := 1) (V := 5) (by decide) (by decide) (by decide) (by simp)

example : (2 : ℝ)^(-(anchorBits 3 5 : ℤ)) ≤ 1 / (48 * (3 : ℝ)^3 * (5 : ℝ)^2) :=
  dyadic_le_capture (p := 3) (i := 5) (V := 5) (by decide) (by decide) (by decide) (by simp)

end Coconut.CaptureAnchorPrecision
