import SameRowCache
import Mathlib.Algebra.BigOperators.Fin

/-! The head concatenation and output-projection bounds used in Appendix I.4.
Reuse Mathlib's executable head-major equivalence for dependent dimensions. -/

namespace CoconutDecember.I4
open scoped BigOperators

/-- Pack head outputs in ascending head order, and each head in coordinate order. -/
def concatHeads {α : Type*} {h : ℕ} (dims : Fin h → ℕ)
    (x : (j : Fin h) → Fin (dims j) → α) (i : Fin (∑ j, dims j)) : α :=
  let p := (finSigmaFinEquiv (n := dims)).symm i
  x p.1 p.2

theorem realVector_concatHeads {h : ℕ} (dims : Fin h → ℕ)
    (x : (j : Fin h) → Fin (dims j) → ℚ) :
    I10.realVector (concatHeads dims x) =
      WithLp.toLp 2 (concatHeads dims (fun j i => (x j i : ℝ))) := rfl

/-- Heterogeneous head widths are permitted. In Euclidean norm the blocks
contribute by summing their squared distances. -/
theorem concatHeads_dist_sq {h : ℕ} (dims : Fin h → ℕ)
    (x y : (j : Fin h) → Fin (dims j) → ℝ) :
    dist (WithLp.toLp 2 (concatHeads dims x) : EuclideanSpace ℝ (Fin (∑ j, dims j)))
      (WithLp.toLp 2 (concatHeads dims y)) ^ 2 =
    ∑ j, dist (WithLp.toLp 2 (x j) : EuclideanSpace ℝ (Fin (dims j)))
      (WithLp.toLp 2 (y j)) ^ 2 := by
  simp only [EuclideanSpace.dist_sq_eq]
  let f (j : Fin h) (i : Fin (dims j)) : ℝ := dist (x j i) (y j i) ^ 2
  let e := (finSigmaFinEquiv (n := dims)).symm
  change (∑ i, f (e i).1 (e i).2) = ∑ j, ∑ i, f j i
  rw [← Fintype.sum_sigma' f]
  exact e.sum_comp (fun p => f p.1 p.2)

theorem concatHeads_dist_le {h : ℕ} (dims : Fin h → ℕ)
    (x y : (j : Fin h) → Fin (dims j) → ℝ) (B : Fin h → ℝ)
    (hB0 : ∀ j, 0 ≤ B j)
    (hB : ∀ j, dist (WithLp.toLp 2 (x j) : EuclideanSpace ℝ (Fin (dims j)))
      (WithLp.toLp 2 (y j)) ≤ B j) :
    dist (WithLp.toLp 2 (concatHeads dims x) : EuclideanSpace ℝ (Fin (∑ j, dims j)))
      (WithLp.toLp 2 (concatHeads dims y)) ≤ Real.sqrt (∑ j, B j ^ 2) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [concatHeads_dist_sq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => pow_nonneg (hB0 j) 2)]
  exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ dist_nonneg (hB j) 2

theorem concatHeads_dist_le_sum {h : ℕ} (dims : Fin h → ℕ)
    (x y : (j : Fin h) → Fin (dims j) → ℝ) (B : Fin h → ℝ)
    (hB0 : ∀ j, 0 ≤ B j)
    (hB : ∀ j, dist (WithLp.toLp 2 (x j) : EuclideanSpace ℝ (Fin (dims j)))
      (WithLp.toLp 2 (y j)) ≤ B j) :
    dist (WithLp.toLp 2 (concatHeads dims x) : EuclideanSpace ℝ (Fin (∑ j, dims j)))
      (WithLp.toLp 2 (concatHeads dims y)) ≤ ∑ j, B j := by
  refine (concatHeads_dist_le dims x y B hB0 hB).trans
    ((Real.sqrt_le_left (Finset.sum_nonneg fun j _ => hB0 j)).2 ?_)
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hB0 j

/-- The entrywise rational bound also bounds the variation of an affine map
when its bias is shared. -/
theorem dist_affine_le_matrixBound {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (x y : Fin n → ℝ) :
    dist (affineProjection W b x) (affineProjection W b y) ≤
      (matrixBound W : ℝ) *
        dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 y) := by
  let A : Matrix (Fin m) (Fin n) ℝ := W.map (fun w => (w : ℝ))
  have hd : affineProjection W b x - affineProjection W b y =
      WithLp.toLp 2 (A.mulVec (x - y)) := by
    ext i
    change (A.mulVec x i + (b i : ℝ)) - (A.mulVec y i + (b i : ℝ)) = A.mulVec (x-y) i
    rw [Matrix.mulVec_sub]
    change (A.mulVec x i + (b i : ℝ)) - (A.mulVec y i + (b i : ℝ)) = A.mulVec x i - A.mulVec y i
    ring
  rw [dist_eq_norm, dist_eq_norm, hd]
  exact norm_mulVec_le_matrixBound W (x-y)

-- Exercise the runtime ordering with unequal widths and an empty middle head.
#guard List.ofFn (concatHeads (![2, 0, 1] : Fin 3 → ℕ)
  (fun j i => ((10 * j.val + i.val : ℕ) : ℚ))) == [0, 1, 20]

#print axioms realVector_concatHeads
#print axioms concatHeads_dist_sq
#print axioms concatHeads_dist_le
#print axioms concatHeads_dist_le_sum
#print axioms dist_affine_le_matrixBound

end CoconutDecember.I4
