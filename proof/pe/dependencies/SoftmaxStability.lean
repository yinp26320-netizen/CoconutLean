import PldrLlmMathFoundations.Softmax
import Mathlib.Tactic.Linarith

/-! Appendix I.2, equation (I.5), p. 123. A finite proof using only the
exponential inequality 1+x ≤ exp(x) and conservation of row mass. -/

namespace CoconutDecember.I10
open Finset PldrLlm

/-- Put the larger normalizer in the first row. Then every positive
coordinate change is bounded by δ times the first row's probability. -/
private theorem softmax_l1_of_denom_le {n : ℕ} [NeZero n] (s t : Fin n → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ j, s j - t j ≤ δ)
    (hZ : (∑ j, Real.exp (t j)) ≤ ∑ j, Real.exp (s j)) :
    (∑ j, |softmax s j - softmax t j|) ≤ 2*δ := by
  have hlower (j : Fin n) : Real.exp (-δ) * softmax s j ≤ softmax t j := by
    unfold softmax
    rw [← mul_div_assoc, ← Real.exp_add]
    apply (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (show -δ + s j ≤ t j by
      linarith only [h j])) (softmax_denom_pos s).le).trans
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (softmax_denom_pos t) hZ
  have habs (j : Fin n) :
      |softmax s j - softmax t j| ≤ (2*δ) * softmax s j - (softmax s j - softmax t j) := by
    have hp := (softmax_pos s j).le
    have hmass := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-δ)) hp).trans (hlower j)
    have hpos := mul_nonneg hδ hp
    apply abs_le.mpr
    constructor <;> nlinarith only [hmass, hpos]
  calc
    _ ≤ ∑ j, ((2*δ) * softmax s j - (softmax s j - softmax t j)) :=
      sum_le_sum fun j _ => habs j
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, softmax_sum_one, softmax_sum_one]
      ring

/-- The global ℓ∞ to ℓ¹ stability bound on any nonempty visible prefix.
Every score may change simultaneously. -/
theorem softmax_l1_le {n : ℕ} [NeZero n] (s t : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (h : ∀ j, |s j - t j| ≤ δ) :
    (∑ j, |softmax s j - softmax t j|) ≤ 2*δ := by
  rcases le_total (∑ j, Real.exp (t j)) (∑ j, Real.exp (s j)) with hZ | hZ
  · exact softmax_l1_of_denom_le s t δ hδ (fun j => (abs_le.mp (h j)).2) hZ
  · have hrev (j : Fin n) : t j - s j ≤ δ := by linarith only [(abs_le.mp (h j)).1]
    simpa only [abs_sub_comm (softmax t _) (softmax s _)] using
      softmax_l1_of_denom_le t s δ hδ hrev hZ

#print axioms softmax_l1_le

end CoconutDecember.I10
