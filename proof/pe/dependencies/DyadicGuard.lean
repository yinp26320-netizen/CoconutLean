import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! §J.1 p. 128 and §J.5 p. 131. All precision choices use rational and
integer arithmetic. The real square root occurs only in the correctness
statement for the Euclidean write budget. -/
namespace CoconutDecember.J5

/-- Least nonnegative exponent whose binary power dominates T. -/
def guardBits (T : ℚ) : ℕ := Nat.clog 2 ⌈T⌉₊

theorem guardBits_le_iff (T : ℚ) (k : ℕ) :
    guardBits T ≤ k ↔ T ≤ (2 : ℚ)^k := by
  rw [guardBits, Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.ceil_le]
  norm_cast

theorem guardBits_spec (T : ℚ) : T ≤ (2 : ℚ)^(guardBits T) :=
  (guardBits_le_iff T _).1 le_rfl

/-- Least precision for a strictly positive dyadic error budget. -/
def dyadicBits (tol : ℚ) : ℕ := guardBits (1/tol)

theorem dyadicBits_le_iff (tol : ℚ) (s : ℕ) (htol : 0 < tol) :
    dyadicBits tol ≤ s ↔ 1 / (2 : ℚ)^s ≤ tol := by
  rw [dyadicBits, guardBits_le_iff, div_le_iff₀ htol,
    div_le_iff₀ (by positivity : (0 : ℚ) < 2^s), mul_comm tol]

theorem dyadicBits_spec (tol : ℚ) (htol : 0 < tol) :
    1 / (2 : ℚ)^(dyadicBits tol) ≤ tol :=
  (dyadicBits_le_iff tol _ htol).1 le_rfl

/-- Least precision s for the vector write budget √d · 2⁻ˢ ≤ τ/2.
The constructor computes with the rational squared threshold 4d/τ². -/
def vectorBits (d : ℕ) (τ : ℚ) : ℕ :=
  (guardBits (4 * d / τ^2) + 1) / 2

theorem vectorBits_le_iff (d : ℕ) (τ : ℚ) (s : ℕ) (hτ : 0 < τ) :
    vectorBits d τ ≤ s ↔ Real.sqrt (d : ℝ) / 2^s ≤ (τ : ℝ) / 2 := by
  have hceil : vectorBits d τ ≤ s ↔ guardBits (4 * d / τ^2) ≤ 2*s := by
    unfold vectorBits
    omega
  have hpow : (2 : ℚ)^(2*s) = ((2 : ℚ)^s)^2 := by rw [Nat.mul_comm, pow_mul]
  have hnonneg : 0 ≤ ((τ : ℝ) / 2) * 2^s := by positivity
  rw [hceil, guardBits_le_iff, hpow, div_le_iff₀ (sq_pos_of_pos hτ),
    div_le_iff₀ (by positivity : (0 : ℝ) < 2^s), Real.sqrt_le_left hnonneg]
  norm_cast
  push_cast
  constructor <;> intro h <;> nlinarith only [h]

theorem vectorBits_spec (d : ℕ) (τ : ℚ) (hτ : 0 < τ) :
    Real.sqrt (d : ℝ) / 2^(vectorBits d τ) ≤ (τ : ℝ) / 2 :=
  (vectorBits_le_iff d τ _ hτ).1 le_rfl

#print axioms guardBits_le_iff
#print axioms guardBits_spec
#print axioms dyadicBits_le_iff
#print axioms dyadicBits_spec
#print axioms vectorBits_le_iff
#print axioms vectorBits_spec

end CoconutDecember.J5
