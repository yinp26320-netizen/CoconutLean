import Composition

/-! §J.1, equation (J.1), p. 128; §J.5, p. 131; pairing in §A.7, p. 44.
The scalar floor rule applies to rationals as well as reals. The row-level
theorems take the shared positive denominator and the precision as inputs. -/
namespace CoconutDecember.J1

section Scalar
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R]

/-- A coordinate written with s fractional bits by (J.1). -/
def roundDown (s : ℕ) (x : R) : R := (⌊(2 : R)^s * x⌋ : R) / 2^s

@[simp] theorem roundDown_zero (s : ℕ) : roundDown s (0 : R) = 0 := by
  simp [roundDown]

theorem roundDown_error (s : ℕ) (x : R) :
    0 ≤ x - roundDown s x ∧ x - roundDown s x < 1 / (2 : R)^s := by
  let m := (2 : R)^s
  have hm : 0 < m := by dsimp [m]; positivity
  change 0 ≤ x - (⌊m*x⌋ : R) / m ∧ x - (⌊m*x⌋ : R) / m < 1 / m
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_iff₀ hm).mpr
    simpa only [mul_comm x m] using Int.floor_le (m*x)
  · have h := Int.lt_floor_add_one (m*x)
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hm]
    simpa only [mul_comm x m, add_comm (1:R)] using h

@[simp] theorem roundDown_idem (s : ℕ) (x : R) :
    roundDown s (roundDown s x) = roundDown s x := by
  have hm : (2:R)^s ≠ 0 := by positivity
  simp [roundDown, mul_div_cancel₀, hm]

/-- Opposite inputs written once on the same grid have defect zero or
exactly one negative grid unit. -/
theorem roundDown_opposites (s : ℕ) (x : R) :
    roundDown s x + roundDown s (-x) = 0 ∨
      roundDown s x + roundDown s (-x) = -(1 / (2:R)^s) := by
  let t := (2:R)^s * x
  have h₁ := Int.floor_le_ceil t
  have h₂ := Int.ceil_le_floor_add_one t
  have h : ⌈t⌉ = ⌊t⌋ ∨ ⌈t⌉ = ⌊t⌋ + 1 := by omega
  simp only [roundDown, mul_neg, Int.floor_neg, Int.cast_neg, ← add_div]
  change ((⌊t⌋ : R) + -(⌈t⌉ : R)) / 2^s = 0 ∨ _
  rcases h with h | h
  · left
    simp [h]
  · right
    change ((⌊t⌋ : R) + -(⌈t⌉ : R)) / 2^s = -(1 / (2:R)^s)
    rw [h, Int.cast_add, Int.cast_one]
    ring

end Scalar

open PldrLlm A7

/-- Exact centering followed by division by the common positive endpoint
and a coordinatewise floor on the output's persistent grid. -/
noncomputable def writeRow {n : ℕ} (s : ℕ) (den : {a : ℝ // 0 < a}) (v : V n) : V n :=
  fun i => roundDown s ((v i - rowMean v) / den.val)

theorem writeRow_equal {n : ℕ} (s : ℕ) (den : {a : ℝ // 0 < a})
    (v : V n) (i j : Fin n) (h : v i = v j) :
    writeRow s den v i = writeRow s den v j := by simp only [writeRow, h]

variable {p r : ℕ} (A : M p p) (C : M r p) (D : M p r) (K : ℝ) (z : V (p+p))

theorem residual_mean_zero : rowMean (physicalResidual A C D K z) = 0 := by
  rw [residual_exact]
  exact mean_scaled_pair _ K

theorem residual_write_zero (s : ℕ) (den : {a : ℝ // 0 < a}) (j : Fin (p+p))
    (h : physicalResidual A C D K z j = 0) :
    writeRow s den (physicalResidual A C D K z) j = 0 := by
  simp only [writeRow, h, residual_mean_zero, sub_zero, zero_div, roundDown_zero]

/-- The final row is obtained from the actual p. 44 matrices on arbitrary
physical input. Both halves use one denominator and one precision. -/
theorem residual_write_opposites (s : ℕ) (den : {a : ℝ // 0 < a}) (j : Fin p) :
    let out := writeRow s den (physicalResidual A C D K z)
    out (Fin.castAdd p j) + out (Fin.natAdd p j) = 0 ∨
    out (Fin.castAdd p j) + out (Fin.natAdd p j) = -(1 / (2:ℝ)^s) := by
  dsimp only
  simp only [writeRow, residual_mean_zero, sub_zero]
  simp only [residual_exact, Pi.smul_apply,
    smul_eq_mul, pair, Fin.append_left, Fin.append_right, mul_neg, neg_div]
  exact roundDown_opposites (R := ℝ) s _

#print axioms roundDown_error
#print axioms roundDown_idem
#print axioms roundDown_opposites
#print axioms writeRow_equal
#print axioms residual_write_zero
#print axioms residual_write_opposites

end CoconutDecember.J1
