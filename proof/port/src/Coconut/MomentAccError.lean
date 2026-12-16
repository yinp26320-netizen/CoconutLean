import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Error in the unscaled sum of completed moment rounds (Lemma F.5, (F.6)).
The caller supplies the coefficient and reading errors. The finite-sum
estimate applies over any linear ordered field, including the real numbers. -/
namespace Coconut.MomentAccError

open Finset
open scoped BigOperators

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Separate each product error at the stored reading. Only the true
coefficient mass and the stored readings need magnitude bounds. -/
private theorem productSum_error (n : ℕ) (a approx m t : ℕ → K) (C e θ : K)
    (hmass : (∑ j ∈ range n, |a j|) ≤ C) (he : 0 ≤ e) (hθ : 0 ≤ θ)
    (ht : ∀ j < n, 0 ≤ t j ∧ t j ≤ 1)
    (hm : ∀ j < n, |t j - m j| ≤ e)
    (ha : ∀ j < n, |approx j - a j| ≤ θ) :
    |(∑ j ∈ range n, approx j * t j) - ∑ j ∈ range n, a j * m j| ≤
      C * e + (n : K) * θ := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range n, |approx j * t j - a j * m j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range n, (|a j| * e + θ) := by
      apply sum_le_sum
      intro j hj
      have hjn := mem_range.mp hj
      obtain ⟨ht0, ht1⟩ := ht j hjn
      rw [show approx j * t j - a j * m j =
        a j * (t j - m j) + (approx j - a j) * t j by ring]
      calc
        _ ≤ |a j * (t j - m j)| + |(approx j - a j) * t j| := abs_add_le _ _
        _ ≤ |a j| * e + θ * 1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht0]
          exact add_le_add (mul_le_mul_of_nonneg_left (hm j hjn) (abs_nonneg _))
            (mul_le_mul (ha j hjn) ht1 ht0 hθ)
        _ = _ := by rw [mul_one]
    _ = (∑ j ∈ range n, |a j|) * e + (n : K) * θ := by
      simp [sum_add_distrib, sum_mul, nsmul_eq_mul]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hmass he) _

/-- Paper (F.6). The sums are the exact expansion of the completed accumulator
and the reference code. The caller can rewrite them using its two identities. -/
theorem momentAcc_error (n : ℕ) (hn : 0 < n) (a approx m t : ℕ → K)
    (C ν ξ θ δ : K) (hmass : (∑ j ∈ range n, |a j|) ≤ C)
    (ht : ∀ j < n, 0 ≤ t j ∧ t j ≤ 1)
    (hm : ∀ j < n, |t j - m j| ≤ ν + ξ / 16)
    (ha : ∀ j < n, |approx j - a j| ≤ θ)
    (hδ : 0 < δ) (hν : 0 ≤ ν) (hξ : ξ = ν)
    (hprec : ν ≤ δ / (8 * (C + 1))) (hθ : 0 ≤ θ)
    (hcoef : θ ≤ δ / (4 * (n : K))) :
    |(∑ j ∈ range n, approx j * t j) - ∑ j ∈ range n, a j * m j| ≤
        C * (ν + ξ / 16) + (n : K) * θ ∧
      C * (ν + ξ / 16) + (n : K) * θ ≤ 49 * δ / 128 ∧
      49 * δ / 128 < δ := by
  subst ξ
  have hC : 0 ≤ C := (sum_nonneg fun j _ => abs_nonneg (a j)).trans hmass
  have hn' : (0 : K) < n := by exact_mod_cast hn
  have he : 0 ≤ ν + ν / 16 := by linarith
  have hp := (le_div_iff₀ (show 0 < 8 * (C + 1) by linarith)).mp hprec
  have hc := (le_div_iff₀ (show 0 < 4 * (n : K) by linarith)).mp hcoef
  refine ⟨productSum_error n a approx m t C _ θ hmass he hθ ht hm ha, ?_, ?_⟩
  · nlinarith only [hp, hc, hν]
  · linarith only [hδ]

-- One negative coefficient, a reading at the upper endpoint and a
-- simultaneous coefficient/reading error that saturates the first bound.
example :
    let a : ℕ → ℚ := fun _ => -1
    let approx : ℕ → ℚ := fun _ => -(5/4)
    let m : ℕ → ℚ := fun _ => 239/256
    let t : ℕ → ℚ := fun _ => 1
    |(∑ j ∈ range 1, approx j * t j) - ∑ j ∈ range 1, a j * m j| = 81/256 := by
  norm_num

-- Zero mass and a zero reading on a nonempty input are permitted.
example : (0 : ℚ) ≤ 0 ∧ (0 : ℚ) ≤ 49 * 1 / 128 ∧ (49 : ℚ) * 1 / 128 < 1 := by
  simpa using momentAcc_error (K := ℚ) 1 (by decide) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) 0 0 0 0 1 (by norm_num) (by intros; norm_num)
    (by intros; norm_num) (by intros; norm_num) (by norm_num) (by norm_num) rfl
    (by norm_num) (by norm_num) (by norm_num)

#print axioms momentAcc_error

end Coconut.MomentAccError
