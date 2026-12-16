import SameRowCache
import HeadMixture

/-! Appendix J.3, p. 129. The numerator and common denominator of (J.5)
are formed in ℚ before any coordinate is written. For a nonempty source
row, one shifted score is exactly zero, so the returned weights have a
positive denominator independently of the accuracy bound on expApprox. -/
namespace CoconutDecember.I10
open scoped BigOperators

def ratioRead {n d : ℕ} (weights : Fin n → ℚ) (values : Fin n → Fin d → ℚ) :
    Fin d → ℚ :=
  fun i => (∑ j, weights j * values j i) / ∑ j, weights j

theorem realVector_ratioRead {n d : ℕ} (weights : Fin n → ℚ)
    (values : Fin n → Fin d → ℚ) :
    realVector (ratioRead weights values) =
      I4.mixture (fun j => (weights j : ℝ) / ∑ k, (weights k : ℝ))
        (fun j => realVector (values j)) := by
  ext i
  let ev : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ i
  change ((ratioRead weights values i : ℚ) : ℝ) =
    ev (∑ j, ((weights j : ℝ) / ∑ k, (weights k : ℝ)) • realVector (values j))
  simp only [ratioRead, Rat.cast_div, Rat.cast_sum, Rat.cast_mul, map_sum, map_smul,
    smul_eq_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  change (weights j : ℝ) * (values j i : ℝ) / _ = (weights j : ℝ) / _ * (values j i : ℝ)
  ring

def maxScore {n : ℕ} (scores : Fin (n+1) → ℚ) : ℚ :=
  (Finset.univ.image scores).max' (Finset.univ_nonempty.image scores)

def shiftScores {n : ℕ} (scores : Fin (n+1) → ℚ) (j : Fin (n+1)) : ℚ :=
  scores j - maxScore scores

theorem shiftScores_nonpos {n : ℕ} (scores : Fin (n+1) → ℚ) (j : Fin (n+1)) :
    shiftScores scores j ≤ 0 := by
  apply sub_nonpos.mpr
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

theorem shiftScores_exists_zero {n : ℕ} (scores : Fin (n+1) → ℚ) :
    ∃ j, shiftScores scores j = 0 := by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
    ((Finset.univ.image scores).max'_mem (Finset.univ_nonempty.image scores))
  exact ⟨j, sub_eq_zero.mpr hj⟩

def expWeights {n : ℕ} (expApprox : ℚ → ℚ) (scores : Fin (n+1) → ℚ)
    (j : Fin (n+1)) : ℚ :=
  let x := shiftScores scores j
  if x = 0 then 1 else max 0 (expApprox x)

theorem expWeights_nonneg {n : ℕ} (expApprox : ℚ → ℚ) (scores : Fin (n+1) → ℚ)
    (j : Fin (n+1)) : 0 ≤ expWeights expApprox scores j := by
  unfold expWeights
  dsimp only
  split
  · exact zero_le_one
  · exact le_max_left _ _

theorem expWeights_total_ge_one {n : ℕ} (expApprox : ℚ → ℚ)
    (scores : Fin (n+1) → ℚ) : 1 ≤ ∑ j, expWeights expApprox scores j := by
  obtain ⟨j, hj⟩ := shiftScores_exists_zero scores
  calc
    1 = expWeights expApprox scores j := by simp [expWeights, hj]
    _ ≤ ∑ k, expWeights expApprox scores k :=
      Finset.single_le_sum (fun k _ => expWeights_nonneg expApprox scores k) (Finset.mem_univ j)

#print axioms realVector_ratioRead
#print axioms shiftScores_nonpos
#print axioms shiftScores_exists_zero
#print axioms expWeights_nonneg
#print axioms expWeights_total_ge_one
end CoconutDecember.I10
