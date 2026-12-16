import Coconut.MomentCoefficientMacroCost

/-! Charged prefixes of the actual coefficient calculator. This is the
logical coefficient stage only: caller supplies a uniform bound on one
macro's cost, as well as the cost of the rest of the loader. -/
namespace Coconut.NoPECoefficientChargeBridge

open MomentCoefficientMacroCost
open scoped BigOperators

variable {m : ℕ} (s ell : ℕ) (nodes : Fin (m+1) → ℤ) (num bits : Fin (m+1) → ℕ)

/-- Use the actual coefficient evaluator, in increasing request order. -/
def trace (k : ℕ) : List (ℚ × Counts) :=
  (List.range k).map fun r => runCounted s ell r nodes num bits

def charge (k : ℕ) : ℕ :=
  ((trace s ell nodes num bits k).map fun row => row.2.macros).sum

theorem trace_values (k : ℕ) :
    (trace s ell nodes num bits k).map Prod.fst =
      (List.range k).map fun r => MomentSignedRounding.fromNodes s ell r nodes num bits := by
  unfold trace
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  exact runCounted_value s ell r nodes num bits

theorem trace_succ (k : ℕ) :
    trace s ell nodes num bits (k+1) =
      trace s ell nodes num bits k ++ [runCounted s ell k nodes num bits] := by
  simp [trace, List.range_succ]

theorem charge_succ (k : ℕ) :
    charge s ell nodes num bits (k+1) =
      charge s ell nodes num bits k + (runCounted s ell k nodes num bits).2.macros := by
  simp [charge, trace_succ]

theorem charge_le (k : ℕ) :
    charge s ell nodes num bits k ≤ k * (44*(m+1)*(m+1)) := by
  induction k with
  | zero => simp [charge, trace]
  | succ k ih =>
    rw [charge_succ, Nat.succ_mul]
    exact Nat.add_le_add ih (runCounted_macros_le s ell k nodes num bits).2

/-- The whole prefix, including part of the next coefficient. The partial
cost is explicitly bounded by the macros of that very next request. -/
theorem prefix_charge_le (k p : ℕ) (hk : k < m+1)
    (hp : p ≤ (runCounted s ell k nodes num bits).2.macros) :
    charge s ell nodes num bits k + p ≤ 44*(m+1)^3 := by
  calc
    _ ≤ charge s ell nodes num bits (k+1) := by
      rw [charge_succ]
      exact Nat.add_le_add_left hp _
    _ ≤ (k+1) * (44*(m+1)*(m+1)) := charge_le s ell nodes num bits _
    _ ≤ (m+1) * (44*(m+1)*(m+1)) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
    _ = _ := by ring

theorem full_charge_le :
    charge s ell nodes num bits (m+1) ≤ 44*(m+1)^3 := by
  calc
    _ ≤ (m+1) * (44*(m+1)*(m+1)) := charge_le s ell nodes num bits _
    _ = _ := by ring

/-- A reusable conversion from local macro cost to the explicit coefficient
contribution to the loader's prefix budget, including unfinished work.
With D.1 cost C*x^2*P^2 and P ≤ B*x*L it gives degree 7 times L^2.
No width or physical execution claim is hidden in this accounting. -/
theorem sharpened_prefix_cost (k p cost C B L P x : ℕ) (hx : m+1 ≤ x)
    (hk : k < m+1) (hp : p ≤ (runCounted s ell k nodes num bits).2.macros)
    (hP : P ≤ B*x*L) (hcost : cost ≤ C*x^2*P^2) :
    (charge s ell nodes num bits k + p) * cost ≤ 44*C*B^2*x^7*L^2 := by
  have hcharge : charge s ell nodes num bits k + p ≤ 44*x^3 :=
    (prefix_charge_le s ell nodes num bits k p hk hp).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))
  have hcost' : cost ≤ C*x^2*(B*x*L)^2 :=
    hcost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP _))
  calc
    _ ≤ (44*x^3) * (C*x^2*(B*x*L)^2) := Nat.mul_le_mul hcharge hcost'
    _ = _ := by ring

/-- Cost at the endpoint, with no partially executed coefficient. -/
theorem sharpened_full_cost (cost C B L P x : ℕ) (hx : m+1 ≤ x)
    (hP : P ≤ B*x*L) (hcost : cost ≤ C*x^2*P^2) :
    charge s ell nodes num bits (m+1) * cost ≤ 44*C*B^2*x^7*L^2 := by
  have hcharge : charge s ell nodes num bits (m+1) ≤ 44*x^3 :=
    (full_charge_le s ell nodes num bits).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))
  have hcost' : cost ≤ C*x^2*(B*x*L)^2 :=
    hcost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP _))
  calc
    _ ≤ (44*x^3) * (C*x^2*(B*x*L)^2) := Nat.mul_le_mul hcharge hcost'
    _ = _ := by ring

end Coconut.NoPECoefficientChargeBridge
