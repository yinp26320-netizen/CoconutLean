import Std

/-!
# Choosing the NoPE loading budget

Appendix G.5, equation (G.3), tests successive natural numbers starting at 19.
The constant `D` is an input from the preceding prefix-cost estimate.  The search
depends only on this constant, so the same exponent can be used for every input length.
-/

namespace Coconut.LoaderBudgetSearch

/-- The cost inequality tested by the loader construction. -/
def Fits (D σ : Nat) : Prop := 4 * D * (σ + 12)^8 ≤ 2^σ

instance (D σ : Nat) : Decidable (Fits D σ) := inferInstanceAs (Decidable (_ ≤ _))

/-- A finite endpoint for the sequential search, logarithmic in the cost constant. -/
def searchUpperBound (D : Nat) : Nat := 64 * (D.log2 + 2)

-- If a budget covers D, an extra 64 exponent bits suffice to cover 2D:
-- the polynomial factor grows by at most 2^8 on this interval.
private theorem fits_double {D σ : Nat} (hσ : 52 ≤ σ) (h : Fits D σ) :
    Fits (D * 2) (σ + 64) := by
  unfold Fits at *
  calc
    4 * (D * 2) * (σ + 64 + 12)^8
        ≤ 4 * (D * 2) * (2 * (σ + 12))^8 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8)
    _ = (2 * 2^8) * (4 * D * (σ + 12)^8) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (2 * 2^8) * 2^σ := Nat.mul_le_mul_left _ h
    _ ≤ 2^64 * 2^σ := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(σ + 64) := (Nat.pow_add' 2 σ 64).symm

private theorem fits_power (k : Nat) : Fits (2^k) (64 * (k + 1)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_add_one 2 k,
      show 64 * (k + 1 + 1) = 64 * (k + 1) + 64 by omega]
    exact fits_double (by omega) ih

theorem searchUpperBound_fits (D : Nat) : Fits D (searchUpperBound D) := by
  have h : D ≤ 2^(D.log2 + 1) := Nat.le_of_lt Nat.lt_log2_self
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h))
    (fits_power (D.log2 + 1))

/-- Test in increasing order. At zero fuel the current exponent is the certified endpoint. -/
private def scan (D start : Nat) : Nat → Nat
  | 0 => start
  | fuel + 1 => if Fits D start then start else scan D (start + 1) fuel

private theorem scan_spec (D start fuel : Nat) (hend : Fits D (start + fuel)) :
    start ≤ scan D start fuel ∧ scan D start fuel ≤ start + fuel ∧
    Fits D (scan D start fuel) ∧
    ∀ j, start ≤ j → j < scan D start fuel → ¬ Fits D j := by
  induction fuel generalizing start with
  | zero =>
    simp only [scan, Nat.add_zero] at hend ⊢
    exact ⟨Nat.le_refl _, Nat.le_refl _, hend, fun j hj hlt => by omega⟩
  | succ fuel ih =>
    by_cases h : Fits D start
    · rw [scan, if_pos h]
      exact ⟨Nat.le_refl _, by omega, h, fun j hj hlt => by omega⟩
    · have hend' : Fits D ((start + 1) + fuel) := by
        simpa only [Nat.add_assoc, Nat.add_comm 1 fuel] using hend
      obtain ⟨hlo, hhi, hfits, hfirst⟩ := ih (start + 1) hend'
      simp only [scan, if_neg h]
      refine ⟨by omega, by omega, hfits, ?_⟩
      intro j hj hlt
      by_cases heq : j = start
      · subst j
        exact h
      · exact hfirst j (by omega) hlt

/-- The first exponent from 19 satisfying equation (G.3). -/
def firstBudgetExponent (D : Nat) : Nat := scan D 19 (searchUpperBound D - 19)

theorem firstBudgetExponent_spec (D : Nat) :
    19 ≤ firstBudgetExponent D ∧ firstBudgetExponent D ≤ searchUpperBound D ∧
    Fits D (firstBudgetExponent D) ∧
    ∀ j, 19 ≤ j → j < firstBudgetExponent D → ¬ Fits D j := by
  have hcap : 19 ≤ searchUpperBound D := by unfold searchUpperBound; omega
  have hend : 19 + (searchUpperBound D - 19) = searchUpperBound D := by omega
  have hfits : Fits D (19 + (searchUpperBound D - 19)) := by
    rw [hend]
    exact searchUpperBound_fits D
  simpa only [firstBudgetExponent, hend] using scan_spec D 19 _ hfits

end Coconut.LoaderBudgetSearch
