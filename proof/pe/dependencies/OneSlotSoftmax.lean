import PldrLlmMathFoundations.Softmax
import Mathlib.Tactic.Linarith

/-! The one-score perturbation needed for the current key write in
§I.4, equation (I.10), p. 125. The indices are precisely the sources
available to the causal head at this row, including its current source. -/
namespace CoconutDecember.I10
open Finset PldrLlm

/-- Increasing a single score makes its probability increase and all
others decrease. Conservation reduces the ℓ¹ error to twice the increase
at the modified source. -/
private theorem one_slot_increase {n : ℕ} [NeZero n] (s t : Fin n → ℝ) (j : Fin n)
    (h : ∀ k, k ≠ j → s k = t k) (hj : s j ≤ t j) :
    (∑ k, |softmax s k - softmax t k|) ≤ 2 * (t j - s j) := by
  have hZ : (∑ k, Real.exp (s k)) ≤ ∑ k, Real.exp (t k) := by
    apply sum_le_sum
    intro k _
    apply Real.exp_le_exp.mpr
    by_cases hkj : k = j
    · simpa only [hkj] using hj
    · exact (h k hkj).le
  have hoff (k : Fin n) (hk : k ≠ j) : softmax t k ≤ softmax s k := by
    unfold softmax
    rw [h k hk]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (softmax_denom_pos s) hZ
  let others := univ.erase j
  have mass (x : Fin n → ℝ) : (∑ k ∈ others, softmax x k) + softmax x j = 1 :=
    (sum_erase_add univ _ (mem_univ j)).trans (softmax_sum_one x)
  have other_mass : (∑ k ∈ others, softmax t k) ≤ ∑ k ∈ others, softmax s k :=
    sum_le_sum fun k hk => hoff k (mem_erase.mp hk).1
  have hmono : softmax s j ≤ softmax t j := by linarith only [mass s, mass t, other_mass]
  have hone : softmax t j ≤ 1 := by
    have hpos : 0 ≤ ∑ k ∈ others, softmax t k :=
      sum_nonneg fun k _ => (softmax_pos t k).le
    linarith only [mass t, hpos]
  have hr : Real.exp (s j - t j) * softmax t j ≤ softmax s j := by
    unfold softmax
    rw [← mul_div_assoc, ← Real.exp_add, sub_add_cancel]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (softmax_denom_pos s) hZ
  have hgain : softmax t j - softmax s j ≤ t j - s j := by
    have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s j - t j))
      (softmax_pos t j).le
    have hscale := mul_le_mul_of_nonneg_left hone (sub_nonneg.mpr hj)
    nlinarith only [hr, hexp, hscale]
  have ho :
      (∑ k ∈ others, |softmax s k - softmax t k|) =
        (∑ k ∈ others, softmax s k) - (∑ k ∈ others, softmax t k) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k hk =>
      abs_of_nonneg (sub_nonneg.mpr (hoff k (mem_erase.mp hk).1))
  calc
    _ = (∑ k ∈ others, |softmax s k - softmax t k|) + |softmax s j - softmax t j| :=
      (sum_erase_add univ _ (mem_univ j)).symm
    _ = 2 * (softmax t j - softmax s j) := by
      rw [ho, abs_of_nonpos (sub_nonpos.mpr hmono)]
      linarith only [mass s, mass t]
    _ ≤ _ := by linarith only [hgain]

theorem softmax_one_slot_l1 {n : ℕ} [NeZero n] (s t : Fin n → ℝ) (j : Fin n)
    (h : ∀ k, k ≠ j → s k = t k) :
    (∑ k, |softmax s k - softmax t k|) ≤ 2 * |s j - t j| := by
  rcases le_total (s j) (t j) with hj | hj
  · rw [abs_of_nonpos (sub_nonpos.mpr hj), neg_sub]
    exact one_slot_increase s t j h hj
  · rw [abs_of_nonneg (sub_nonneg.mpr hj)]
    simpa only [abs_sub_comm (softmax t _) (softmax s _)] using
      one_slot_increase t s j (fun k hk => (h k hk).symm) hj

#print axioms softmax_one_slot_l1
end CoconutDecember.I10
