import Coconut.LoaderBudgetSearch
import Mathlib.Data.Nat.Log

/-! # Conditional prefix budget for the NoPE loader

In §§G.4.5–G.5, `x` counts prompt positions and `V` counts absolute positions.
The width uses the ceiling of the logarithm of the full integer budget.
-/

namespace Coconut.LoaderPrefixBudget

open LoaderBudgetSearch

def positionBudget (x σ : Nat) : Nat := 2^σ * x^9

def prefixWidth (x σ : Nat) : Nat := x + Nat.clog 2 (positionBudget x σ)

/-- When the prompt length is a power of two the logarithm is already integral. -/
theorem prefixWidth_pow_two (k σ : Nat) :
    prefixWidth (2^k) σ = 2^k + (σ + k * 9) := by
  unfold prefixWidth positionBudget
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.clog_pow 2 _ (by decide)]

/-- The width estimate applies to every positive prompt length and every candidate exponent. -/
theorem prefixWidth_le {x : Nat} (hx : 0 < x) (σ : Nat) :
    prefixWidth x σ ≤ (σ + 12) * x := by
  have hlog : Nat.clog 2 (positionBudget x σ) ≤ σ + x * 9 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) 9)
  have hσ := Nat.le_mul_of_pos_right σ hx
  unfold prefixWidth
  rw [Nat.add_mul]
  omega

/-- Given the initialization and valid-prefix cost estimates from §G.4.5,
the exponent selected in §G.5 puts the prefix within one quarter of the absolute budget. -/
theorem four_mul_prefix_le_budget (n cInit κ cStage I P : Nat) (hn : 1 ≤ n) :
    let x := n + 2
    let D := cInit + κ * cStage + 1
    let σ := firstBudgetExponent D
    I ≤ cInit * (σ + 1)^2 * x^6 →
    P ≤ I + κ * x * cStage * (prefixWidth x σ)^8 →
    4 * P ≤ positionBudget x σ := by
  let x := n + 2
  let D := cInit + κ * cStage + 1
  let σ := firstBudgetExponent D
  let allowance := (σ + 12)^8 * x^9
  change I ≤ cInit * (σ + 1)^2 * x^6 →
    P ≤ I + κ * x * cStage * (prefixWidth x σ)^8 → 4 * P ≤ positionBudget x σ
  intro hI hP
  have hx : 0 < x := by dsimp [x]; omega
  have hσ : (σ + 1)^2 ≤ (σ + 12)^8 :=
    (Nat.pow_le_pow_left (by omega : σ + 1 ≤ σ + 12) 2).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hinit : I ≤ cInit * allowance := calc
    I ≤ cInit * (σ + 1)^2 * x^6 := hI
    _ = cInit * ((σ + 1)^2 * x^6) := Nat.mul_assoc _ _ _
    _ ≤ cInit * allowance :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hσ (Nat.pow_le_pow_right hx (by decide)))
  have hstage : κ * x * cStage * (prefixWidth x σ)^8 ≤ (κ * cStage) * allowance := calc
    _ ≤ κ * x * cStage * ((σ + 12) * x)^8 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (prefixWidth_le hx σ) 8)
    _ = (κ * cStage) * allowance := by
      dsimp only [allowance]
      rw [Nat.mul_pow, show x^9 = x^8 * x from Nat.pow_add_one x 8]
      ac_rfl
  have hprefix : P ≤ D * allowance := calc
    P ≤ I + κ * x * cStage * (prefixWidth x σ)^8 := hP
    _ ≤ cInit * allowance + (κ * cStage) * allowance := Nat.add_le_add hinit hstage
    _ = (cInit + κ * cStage) * allowance := (Nat.add_mul _ _ _).symm
    _ ≤ D * allowance := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hfits : 4 * D * (σ + 12)^8 ≤ 2^σ := (firstBudgetExponent_spec D).2.2.1
  calc
    4 * P ≤ 4 * (D * allowance) := Nat.mul_le_mul_left 4 hprefix
    _ = (4 * D * (σ + 12)^8) * x^9 := by dsimp only [allowance]; ac_rfl
    _ ≤ positionBudget x σ := Nat.mul_le_mul_right _ hfits

end Coconut.LoaderPrefixBudget
