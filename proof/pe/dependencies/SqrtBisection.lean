import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §J.4 p. 129. Rational midpoint tests for the square root. The fuel is
a bound on the number of halvings, with early exit at the width threshold
or on an exact midpoint. -/
namespace CoconutDecember.J4

def sqrtBracket (A δ L U : ℚ) (steps : ℕ) : ℚ × ℚ :=
  match steps with
  | 0 => (L, U)
  | n+1 =>
    if U - L ≤ δ then (L, U) else
    let m := (L + U) / 2
    if m^2 = A then (m, m) else
    if m^2 < A then sqrtBracket A δ m U n else sqrtBracket A δ L m n

theorem sqrtBracket_spec (A δ L U : ℚ) (steps : ℕ)
    (hL : 0 < L) (hLU : L ≤ U) (hlo : L^2 ≤ A) (hhi : A ≤ U^2)
    (hδ : 0 ≤ δ) (hsteps : (U - L) / 2^steps ≤ δ) :
    let b := sqrtBracket A δ L U steps
    L ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.1^2 ≤ A ∧ A ≤ b.2^2 ∧ b.2 - b.1 ≤ δ := by
  induction steps generalizing L U with
  | zero =>
    exact ⟨le_rfl, hLU, hlo, hhi, by simpa only [sqrtBracket, pow_zero, div_one] using hsteps⟩
  | succ n ih =>
    let m := (L + U) / 2
    have hLm : L ≤ m := by dsimp [m]; linarith
    have hmU : m ≤ U := by dsimp [m]; linarith
    have hwidth : ((U - L) / 2) / 2^n ≤ δ := by
      simpa only [div_div, pow_succ'] using hsteps
    dsimp only [sqrtBracket]
    split
    · rename_i h
      exact ⟨le_rfl, hLU, hlo, hhi, h⟩
    · split
      · rename_i h
        exact ⟨hLm, le_rfl, h.le, h.ge, by simpa using hδ⟩
      · split
        · rename_i h
          have hstep' : (U-m) / 2^n ≤ δ := by
            have he : U-m = (U-L)/2 := by dsimp [m]; ring
            rwa [he]
          obtain ⟨hb, rest⟩ := ih m U (hL.trans_le hLm) hmU h.le hhi hstep'
          exact ⟨hLm.trans hb, rest⟩
        · rename_i h
          have hstep' : (m-L) / 2^n ≤ δ := by
            have he : m-L = (U-L)/2 := by dsimp [m]; ring
            rwa [he]
          exact ih L m hL hLm hlo (le_of_not_gt h) hstep'

/-- The upper rational endpoint overestimates the real square root by
at most the requested rational tolerance. -/
theorem sqrtBracket_upper (A δ L U : ℚ) (steps : ℕ)
    (hL : 0 < L) (hLU : L ≤ U) (hlo : L^2 ≤ A) (hhi : A ≤ U^2)
    (hδ : 0 ≤ δ) (hsteps : (U - L) / 2^steps ≤ δ) :
    let b := sqrtBracket A δ L U steps
    (L : ℝ) ≤ Real.sqrt A ∧ Real.sqrt A ≤ (b.2 : ℝ) ∧
      (b.2 : ℝ) - Real.sqrt A ≤ δ := by
  let b := sqrtBracket A δ L U steps
  obtain ⟨hbase, hord, h₁, h₂, hw⟩ := sqrtBracket_spec A δ L U steps hL hLU hlo hhi hδ hsteps
  change L ≤ b.1 at hbase
  change b.1 ≤ b.2 at hord
  change b.1^2 ≤ A at h₁
  change A ≤ b.2^2 at h₂
  change b.2 - b.1 ≤ δ at hw
  have hbase' : (L : ℝ) ≤ b.1 := by exact_mod_cast hbase
  have h₁' : (b.1 : ℝ)^2 ≤ A := by exact_mod_cast h₁
  have h₂' : (A : ℝ) ≤ (b.2 : ℝ)^2 := by exact_mod_cast h₂
  have hw' : (b.2 : ℝ) - (b.1 : ℝ) ≤ δ := by exact_mod_cast hw
  have hnonneg : 0 ≤ (b.2 : ℝ) := by exact_mod_cast hL.le.trans (hbase.trans hord)
  have hleft : (b.1 : ℝ) ≤ Real.sqrt A := Real.le_sqrt_of_sq_le h₁'
  have hright : Real.sqrt A ≤ (b.2 : ℝ) := (Real.sqrt_le_left hnonneg).2 h₂'
  exact ⟨hbase'.trans hleft, hright, by change (b.2 : ℝ) - Real.sqrt A ≤ _; linarith⟩

/-- The least sufficient worst-case number of halvings in (J.7), computed
on rational input without evaluating a transcendental logarithm. -/
def bisectionFuel (δ L U : ℚ) : ℕ := Nat.clog 2 ⌈(U-L) / δ⌉₊

theorem bisectionFuel_le_iff (δ L U : ℚ) (n : ℕ) (hδ : 0 < δ) :
    bisectionFuel δ L U ≤ n ↔ (U-L) / 2^n ≤ δ := by
  unfold bisectionFuel
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.ceil_le]
  push_cast
  rw [div_le_iff₀ hδ, div_le_iff₀ (by positivity : (0:ℚ) < 2^n), mul_comm δ]

theorem bisectionFuel_sufficient (δ L U : ℚ) (hδ : 0 < δ) :
    (U-L) / 2^(bisectionFuel δ L U) ≤ δ :=
  (bisectionFuel_le_iff δ L U _ hδ).1 le_rfl

#print axioms bisectionFuel_le_iff
#print axioms bisectionFuel_sufficient
#print axioms sqrtBracket_spec
#print axioms sqrtBracket_upper

end CoconutDecember.J4
