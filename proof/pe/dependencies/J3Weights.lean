import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Appendix J.3, p. 129, the denominator estimate before (J.5).
This argument compares normalized nonnegative exact masses with
approximations whose sum is at least one. It is independent of how the
per-term approximations are obtained. -/
namespace CoconutDecember.J3

noncomputable def normalizedWeight {N : ℕ} (w : Fin N → ℝ) (j : Fin N) : ℝ :=
  w j / ∑ k, w k

theorem one_le_mass_of_unit_term {N : ℕ} (w : Fin N → ℝ) (j : Fin N)
    (hw : ∀ k, 0 ≤ w k) (hj : w j = 1) : 1 ≤ ∑ k, w k := by
  rw [← hj]
  exact Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)

theorem normalizedWeight_l1_error {N : ℕ} (w w' : Fin N → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hS : 0 < ∑ k, w k) (hS' : 1 ≤ ∑ k, w' k) :
    ∑ k, |normalizedWeight w' k - normalizedWeight w k| ≤
      2 * ∑ k, |w' k - w k| := by
  let S := ∑ k, w k
  let S' := ∑ k, w' k
  let Δ := ∑ k, |w' k - w k|
  have hSpos : 0 < S := hS
  have hS'pos : 0 < S' := lt_of_lt_of_le zero_lt_one hS'
  have hΔ : 0 ≤ Δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmass : |S - S'| ≤ Δ := by
    dsimp [S, S', Δ]
    rw [abs_sub_comm, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hnorm : ∑ k, w k / S = 1 := by rw [← Finset.sum_div, div_self hSpos.ne']
  have hsplit (k : Fin N) :
      |w' k / S' - w k / S| ≤ |w' k - w k| / S' + (w k / S) * (|S - S'| / S') := by
    have hid : w' k / S' - w k / S =
        (w' k - w k) / S' + (w k / S) * ((S - S') / S') := by
      field_simp
      ring
    rw [hid]
    apply (abs_add_le ..).trans_eq
    rw [abs_div, abs_of_pos hS'pos, abs_mul, abs_of_nonneg (div_nonneg (hw k) hSpos.le),
      abs_div, abs_of_pos hS'pos]
  calc
    _ ≤ ∑ k, (|w' k - w k| / S' + (w k / S) * (|S - S'| / S')) :=
      Finset.sum_le_sum fun k _ => hsplit k
    _ = Δ / S' + |S - S'| / S' := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hnorm, one_mul]
    _ ≤ Δ / S' + Δ / S' := add_le_add le_rfl (div_le_div_of_nonneg_right hmass hS'pos.le)
    _ ≤ 2 * Δ := by linarith only [div_le_self hΔ (show 1 ≤ S' from hS')]

/-- For the standard evaluator, the approximate masses are actual
rationals and a shifted maximizer contributes exactly one. -/
theorem rational_normalizedWeight_l1_error {N : ℕ} (w : Fin N → ℝ)
    (w' : Fin N → ℚ) (j : Fin N) (hw : ∀ k, 0 ≤ w k) (hS : 0 < ∑ k, w k)
    (hw' : ∀ k, 0 ≤ w' k) (hj : w' j = 1) :
    ∑ k, |((w' k / ∑ t, w' t : ℚ) : ℝ) - normalizedWeight w k| ≤
      2 * ∑ k, |(w' k : ℝ) - w k| := by
  have hmass : 1 ≤ ∑ k, (w' k : ℝ) :=
    one_le_mass_of_unit_term (fun k => (w' k : ℝ)) j
      (fun k => by exact_mod_cast hw' k) (by exact_mod_cast hj)
  simpa only [normalizedWeight, Rat.cast_div, Rat.cast_sum] using
    normalizedWeight_l1_error w (fun k => (w' k : ℝ)) hw hS hmass

#print axioms one_le_mass_of_unit_term
#print axioms normalizedWeight_l1_error
#print axioms rational_normalizedWeight_l1_error

end CoconutDecember.J3
