import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Appendix I.5, p. 127. Executable rational upper bounds for a
weight matrix and a bias vector, used with the Euclidean record metric.
The dimensions may be zero. -/

namespace CoconutDecember.I4

def biasBound {n : ℕ} (b : Fin n → ℚ) : ℚ := ∑ i, |b i|

def matrixBound {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ) : ℚ :=
  ∑ i, ∑ j, |W i j|

theorem biasBound_nonneg {n : ℕ} (b : Fin n → ℚ) : 0 ≤ biasBound b :=
  Finset.sum_nonneg fun i _ => abs_nonneg (b i)

theorem matrixBound_nonneg {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ) :
    0 ≤ matrixBound W :=
  Finset.sum_nonneg fun i _ => biasBound_nonneg (W i)

theorem norm_le_sum_abs {n : ℕ} (x : Fin n → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg (x i))).2
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg (x i)

theorem norm_cast_le_biasBound {n : ℕ} (b : Fin n → ℚ) :
    ‖(WithLp.toLp 2 (fun i => (b i : ℝ)) : EuclideanSpace ℝ (Fin n))‖ ≤ (biasBound b : ℝ) := by
  simpa only [biasBound, Rat.cast_sum, Rat.cast_abs] using norm_le_sum_abs (fun i => (b i : ℝ))

theorem norm_mulVec_le_matrixBound {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ) (x : Fin n → ℝ) :
    ‖(WithLp.toLp 2 ((W.map (fun w => (w : ℝ))).mulVec x) : EuclideanSpace ℝ (Fin m))‖ ≤
      (matrixBound W : ℝ) * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  apply (norm_le_sum_abs _).trans
  simp only [matrixBound, Rat.cast_sum, Rat.cast_abs, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change |∑ j, (W i j : ℝ) * x j| ≤ _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [PiLp.toLp_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) j

#print axioms biasBound_nonneg
#print axioms matrixBound_nonneg
#print axioms norm_le_sum_abs
#print axioms norm_cast_le_biasBound
#print axioms norm_mulVec_le_matrixBound

end CoconutDecember.I4
