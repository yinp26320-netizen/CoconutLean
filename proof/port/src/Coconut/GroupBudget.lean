import Coconut.CaptureHistory
import Coconut.ScaleBounds

/-! Computable rational certificates obtained from the actual group matrices.
The bound covers every register in every prefix, including compiler work slots.
It is deliberately conservative and depends only on the fixed finite program. -/
namespace Coconut.GroupBudget

open scoped BigOperators
open ScaleBounds

def matrixBudget {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℚ) : ℚ :=
  ∑ i, UnifiedMask.budget (M i)

theorem matrixBudget_nonneg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℚ) : 0 ≤ matrixBudget M :=
  Finset.sum_nonneg (fun _ _ => UnifiedMask.budget_nonneg _)

theorem row_scaled {p : ℕ} (row : Fin p → ℚ) {R : ℝ} (_hR : 0 ≤ R)
    (v : Vec p) (hv : Bounded R v) : |FiniteCircuit.dot row v| ≤ (UnifiedMask.budget row : ℝ) * R := by
  calc
    _ ≤ ∑ i, |(row i : ℝ) * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |(row i : ℝ)| * R := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ = _ := by simp [UnifiedMask.budget,Finset.sum_mul]

theorem matrix_bound {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℚ) {R : ℝ} (hR : 0 ≤ R)
    (v : Vec q) (hv : Bounded R v) : Bounded ((matrixBudget M : ℝ)*R) (qmul M v) := by
  intro i
  have hi : UnifiedMask.budget (M i) ≤ matrixBudget M :=
    Finset.single_le_sum (fun j _ => UnifiedMask.budget_nonneg (M j)) (Finset.mem_univ i)
  exact (row_scaled (M i) hR v hv).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hR)

def factor {p r : ℕ} (g : Groups.Group p r) : ℚ :=
  1 + matrixBudget g.A + matrixBudget g.D * matrixBudget g.C

theorem factor_one {p r : ℕ} (g : Groups.Group p r) : 1 ≤ factor g := by
  have := matrixBudget_nonneg g.A
  have := mul_nonneg (matrixBudget_nonneg g.D) (matrixBudget_nonneg g.C)
  unfold factor
  linarith

theorem eval_bound {p r : ℕ} (g : Groups.Group p r) {R : ℝ} (hR : 0 ≤ R)
    (v : Vec p) (hv : Bounded R v) : Bounded ((factor g : ℝ)*R) (Groups.eval g v) := by
  have hc := matrix_bound g.C hR v hv
  have hc0 : 0 ≤ (matrixBudget g.C : ℝ)*R :=
    mul_nonneg (by exact_mod_cast matrixBudget_nonneg g.C) hR
  have hr : Bounded ((matrixBudget g.C : ℝ)*R) (fun j => relu (qmul g.C v j)) := by
    intro j
    rw [abs_of_nonneg (show 0 ≤ relu (qmul g.C v j) from le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hc j)) hc0
  have hd := matrix_bound g.D hc0 _ hr
  have ha := matrix_bound g.A hR v hv
  intro i
  change |qmul g.A v i + qmul g.D (fun j => relu (qmul g.C v j)) i| ≤ _
  calc
    _ ≤ |qmul g.A v i| + |qmul g.D (fun j => relu (qmul g.C v j)) i| := abs_add_le _ _
    _ ≤ (matrixBudget g.A : ℝ)*R + (matrixBudget g.D : ℝ)*((matrixBudget g.C : ℝ)*R) := add_le_add (ha i) (hd i)
    _ ≤ (factor g : ℝ)*R := by simp only [factor,Rat.cast_add,Rat.cast_mul,Rat.cast_one]; nlinarith

def radius {p r : ℕ} : List (Groups.Group p r) → ℚ
  | [] => 1
  | g :: gs => factor g * radius gs

theorem radius_one {p r : ℕ} (gs : List (Groups.Group p r)) : 1 ≤ radius gs := by
  induction gs with
  | nil => exact le_refl _
  | cons g gs ih =>
    change 1 ≤ factor g * radius gs
    have hf := factor_one g
    nlinarith

theorem run_bound {p r : ℕ} (gs : List (Groups.Group p r)) {R : ℝ} (hR : 0 ≤ R)
    (v : Vec p) (hv : Bounded R v) : Bounded ((radius gs : ℝ)*R) (Groups.run gs v) := by
  induction gs generalizing R v with
  | nil => simpa [radius,Groups.run] using hv
  | cons g gs ih =>
    have hf : 0 ≤ (factor g : ℝ) := by exact_mod_cast le_trans (by norm_num : (0 : ℚ) ≤ 1) (factor_one g)
    have h := ih (mul_nonneg hf hR) _ (eval_bound g hR v hv)
    simpa only [Groups.run,radius,Rat.cast_mul,mul_assoc,mul_left_comm] using h

theorem take_radius {p r : ℕ} (gs : List (Groups.Group p r)) (n : ℕ) : radius (gs.take n) ≤ radius gs := by
  induction gs generalizing n with
  | nil => simp [radius]
  | cons g gs ih =>
    cases n with
    | zero => simpa [radius] using radius_one (g::gs)
    | succ n =>
      simp only [List.take_succ_cons,radius]
      exact mul_le_mul_of_nonneg_left (ih n) (le_trans (by norm_num) (factor_one g))

theorem prefix_bound {p r : ℕ} (gs : List (Groups.Group p r)) (v : Vec p) (hv : WaitClock.Box v) (n : ℕ) :
    Bounded (radius gs : ℝ) (Groups.run (gs.take n) v) := by
  have hb := run_bound (gs.take n) (R := 1) (by norm_num) v (fun i => abs_le.mpr (hv i))
  intro i
  have hi : |Groups.run (gs.take n) v i| ≤ (radius (gs.take n) : ℝ) := by simpa using hb i
  exact hi.trans (by exact_mod_cast take_radius gs n)

theorem prefix_square_sum {p r : ℕ} (gs : List (Groups.Group p r)) (v : Vec p) (hv : WaitClock.Box v) (n : ℕ) :
    WaitNorm.squareSum (Groups.run (gs.take n) v) ≤ (p : ℝ)*(radius gs : ℝ)^2 := by
  simpa [WaitNorm.squareSum] using square_sum_bound
    (show (0 : ℝ) ≤ radius gs by exact_mod_cast le_trans (by norm_num : (0 : ℚ) ≤ 1) (radius_one gs))
    _ (prefix_bound gs v hv n)

end Coconut.GroupBudget
