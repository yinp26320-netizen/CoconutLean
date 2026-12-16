import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Int.DivMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Init.Data.Int.Bitwise.Lemmas

/-! Appendix F.2, Lemma F.3. Read the supplied ascending product table
from the top down, stopping at the requested quotient coefficient. -/

namespace Coconut.MomentSyntheticQuotient

open Finset Polynomial
open scoped BigOperators

def scale (s : ℕ) : ℤ := 2 ^ s

private theorem scale_ne_zero (s : ℕ) : scale s ≠ 0 := by
  exact pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0)

noncomputable def factor (s : ℕ) (node : ℤ) : Polynomial ℤ := C (scale s) * X - C node

noncomputable def fullProduct {n : ℕ} (s : ℕ) (nodes : Fin n → ℤ) : Polynomial ℤ :=
  ∏ i ∈ univ, factor s (nodes i)

noncomputable def omittedProduct {n : ℕ} (s : ℕ) (nodes : Fin n → ℤ) (j : Fin n) : Polynomial ℤ :=
  ∏ i ∈ univ.erase j, factor s (nodes i)

/-- Zero reads leave the exterior coefficient at zero. Each step reads
one table cell and takes a signed binary shift to obtain the next coefficient. -/
def fromTop (table : ℕ → ℤ) (s : ℕ) (node : ℤ) (top : ℕ) : ℕ → ℤ
  | 0 => 0
  | depth + 1 =>
    let higher := fromTop table s node top depth
    (table (top - depth) + node * higher) >>> s

/-- The coefficient of degree r is reached after n-r reads. -/
def quotientCoeff (table : ℕ → ℤ) (s : ℕ) (node : ℤ) (n r : ℕ) : ℤ :=
  fromTop table s node n (n - r)

private theorem fullProduct_split {n : ℕ} (s : ℕ) (nodes : Fin n → ℤ) (j : Fin n) :
    fullProduct s nodes = factor s (nodes j) * omittedProduct s nodes j :=
  (Finset.mul_prod_erase univ (fun i => factor s (nodes i)) (mem_univ j)).symm

private theorem omitted_degree {n : ℕ} (s : ℕ) (nodes : Fin (n+1) → ℤ) (j : Fin (n+1)) :
    (omittedProduct s nodes j).natDegree ≤ n := by
  unfold omittedProduct
  calc
    _ ≤ ∑ i ∈ univ.erase j, (factor s (nodes i)).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _i ∈ univ.erase j, 1 := by
      apply Finset.sum_le_sum
      intro i _
      unfold factor
      refine (natDegree_sub_le (C (scale s) * X) (C (nodes i))).trans ?_
      rw [natDegree_C_mul_X (scale s) (scale_ne_zero s), natDegree_C]
      decide
    _ = n := by simp [card_erase_of_mem (mem_univ j)]

private theorem coefficient_step {n : ℕ} (s : ℕ) (nodes : Fin n → ℤ) (j : Fin n) (r : ℕ) :
    (fullProduct s nodes).coeff (r + 1) +
        nodes j * (omittedProduct s nodes j).coeff (r + 1) =
      scale s * (omittedProduct s nodes j).coeff r := by
  rw [fullProduct_split s nodes j]
  simp only [factor, sub_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul]
  ring

private theorem fromTop_spec {n : ℕ} (s : ℕ) (nodes : Fin (n+1) → ℤ) (j : Fin (n+1))
    (table : ℕ → ℤ) (hP : ∀ i ≤ n+1, table i = (fullProduct s nodes).coeff i) :
    ∀ d ≤ n+1, fromTop table s (nodes j) (n+1) d =
      (omittedProduct s nodes j).coeff (n+1-d) := by
  intro d
  induction d with
  | zero =>
    intro _
    simpa [fromTop] using
      (coeff_eq_zero_of_natDegree_lt ((omitted_degree s nodes j).trans_lt (Nat.lt_succ_self n))).symm
  | succ d ih =>
    intro hd
    have hscale : ((2 ^ s : ℕ) : ℤ) = scale s := by simp [scale]
    rw [fromTop, Int.shiftRight_eq_div_pow, hscale, hP _ (by omega), ih (by omega)]
    have hindex : n+1-d = (n+1-(d+1))+1 := by omega
    rw [hindex, coefficient_step, Int.mul_ediv_cancel_left _ (scale_ne_zero s)]

/-- Every division visited by the scan has an integer quotient. -/
theorem numerator_dvd {n : ℕ} (s : ℕ) (nodes : Fin (n+1) → ℤ) (j : Fin (n+1))
    (table : ℕ → ℤ) (hP : ∀ i ≤ n+1, table i = (fullProduct s nodes).coeff i)
    (d : ℕ) (hd : d < n+1) :
    scale s ∣ table (n+1-d) + nodes j * fromTop table s (nodes j) (n+1) d := by
  rw [hP _ (by omega), fromTop_spec s nodes j table hP d hd.le]
  have hindex : n+1-d = (n+1-(d+1))+1 := by omega
  rw [hindex, coefficient_step]
  exact dvd_mul_right _ _

theorem quotientCoeff_spec {n : ℕ} (s : ℕ) (nodes : Fin (n+1) → ℤ) (j : Fin (n+1))
    (table : ℕ → ℤ) (hP : ∀ i ≤ n+1, table i = (fullProduct s nodes).coeff i)
    (r : ℕ) (hr : r < n+1) :
    quotientCoeff table s (nodes j) (n+1) r = (omittedProduct s nodes j).coeff r := by
  rw [quotientCoeff, fromTop_spec s nodes j table hP _ (by omega)]
  congr 1
  omega


def denominator {n : ℕ} (nodes : Fin n → ℤ) (j : Fin n) : ℤ :=
  ∏ i ∈ univ.erase j, (nodes j - nodes i)

def approximateNode {n : ℕ} (s : ℕ) (nodes : Fin n → ℤ) (i : Fin n) : ℚ :=
  (nodes i : ℚ) / (scale s : ℚ)

private theorem eval_omitted {n : ℕ} (s : ℕ) (nodes : Fin n → ℤ) (j i : Fin n) :
    ((omittedProduct s nodes j).map (Int.castRingHom ℚ)).eval (approximateNode s nodes i) =
      ∏ l ∈ univ.erase j, ((nodes i : ℚ) - nodes l) := by
  have hscale : (scale s : ℚ) ≠ 0 := by exact_mod_cast scale_ne_zero s
  rw [omittedProduct, Polynomial.map_prod, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro l _
  simp only [factor, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, eval_sub, eval_mul, eval_C, eval_X, Int.coe_castRingHom, approximateNode]
  rw [mul_comm (scale s : ℚ), div_mul_cancel₀ _ hscale]

/-- The signed denominator is the value at the selected node.
Distinct nodes imply that this integer is nonzero. -/
theorem denominator_spec {n : ℕ} (s : ℕ) (nodes : Fin n → ℤ) (hinj : Function.Injective nodes)
    (j : Fin n) :
    ((omittedProduct s nodes j).map (Int.castRingHom ℚ)).eval (approximateNode s nodes j) =
      (denominator nodes j : ℚ) ∧ denominator nodes j ≠ 0 := by
  constructor
  · rw [eval_omitted]
    simp [denominator]
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr (fun h => (mem_erase.mp hi).1 (hinj h).symm)

/-- Normalizing the omitted product by its signed diagonal value gives
the standard basis polynomial, with value one at its own node and zero
at every other node. -/
theorem normalized_eq_basis {n : ℕ} (s : ℕ) (nodes : Fin (n+1) → ℤ)
    (hinj : Function.Injective nodes) (j : Fin (n+1)) :
    C ((denominator nodes j : ℚ)⁻¹) * (omittedProduct s nodes j).map (Int.castRingHom ℚ) =
      Lagrange.basis univ (approximateNode s nodes) j := by
  have hscale : (scale s : ℚ) ≠ 0 := by exact_mod_cast scale_ne_zero s
  have hinjQ : Set.InjOn (approximateNode s nodes) (univ : Finset (Fin (n+1))) := by
    intro i _ l _ he
    apply hinj
    have hx : (nodes i : ℚ) = nodes l := by
      simpa only [approximateNode, div_mul_cancel₀ _ hscale] using
        congrArg (fun x : ℚ => x * (scale s : ℚ)) he
    exact_mod_cast hx
  have hqdeg : (C ((denominator nodes j : ℚ)⁻¹) *
      (omittedProduct s nodes j).map (Int.castRingHom ℚ)).natDegree ≤ n := by
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    exact natDegree_map_le.trans (omitted_degree s nodes j)
  have hd : (denominator nodes j : ℚ) ≠ 0 := by
    exact_mod_cast (denominator_spec s nodes hinj j).2
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq univ hinjQ ?_ ?_ ?_
  · apply degree_le_natDegree.trans_lt
    rw [card_univ, Fintype.card_fin]
    exact_mod_cast hqdeg.trans_lt (Nat.lt_succ_self n)
  · rw [Lagrange.degree_basis hinjQ (mem_univ j), card_univ, Fintype.card_fin]
    norm_cast
    omega
  · intro i hi
    by_cases h : i = j
    · subst i
      rw [eval_C_mul, (denominator_spec s nodes hinj j).1, inv_mul_cancel₀ hd,
        Lagrange.eval_basis_self hinjQ (mem_univ j)]
    · rw [Lagrange.eval_basis_of_ne (Ne.symm h) hi, eval_C_mul, eval_omitted]
      rw [Finset.prod_eq_zero (mem_erase.mpr ⟨h, hi⟩) (sub_self ((nodes i : ℚ))), mul_zero]

/-- The computed ratio is the coefficient of mathlib's Lagrange basis
at the approximate nodes. -/
theorem lagrangeCoeff_spec {n : ℕ} (s : ℕ) (nodes : Fin (n+1) → ℤ)
    (hinj : Function.Injective nodes) (j : Fin (n+1))
    (table : ℕ → ℤ) (hP : ∀ i ≤ n+1, table i = (fullProduct s nodes).coeff i)
    (r : ℕ) (hr : r < n+1) :
    (quotientCoeff table s (nodes j) (n+1) r : ℚ) / (denominator nodes j : ℚ) =
      (Lagrange.basis univ (approximateNode s nodes) j).coeff r := by
  rw [quotientCoeff_spec s nodes j table hP r hr, ← normalized_eq_basis s nodes hinj j,
    coeff_C_mul, coeff_map]
  simp only [Int.coe_castRingHom, div_eq_mul_inv, mul_comm]

#print axioms numerator_dvd
#print axioms quotientCoeff_spec
#print axioms denominator_spec
#print axioms normalized_eq_basis
#print axioms lagrangeCoeff_spec

-- One node X = 1 at scale 2. The omitted polynomial is the constant 1.
private def singletonTable (degree : ℕ) : ℤ := if degree = 1 then 2 else -1
#guard quotientCoeff singletonTable 1 1 1 0 == 1
#guard denominator (fun _ : Fin 1 => 1) 0 == 1

-- Nodes 0, 1, 2 at scale 2, with node 1 selected. P = 8X³ - 12X² + 4X.
private def threeTable : ℕ → ℤ
  | 0 => 0
  | 1 => 4
  | 2 => -12
  | _ => 8

#guard quotientCoeff threeTable 1 1 3 2 == 4
#guard threeTable 2 + fromTop threeTable 1 1 3 1 == -8
#guard quotientCoeff threeTable 1 1 3 1 == -4
#guard quotientCoeff threeTable 1 1 3 0 == 0
#guard denominator (fun i : Fin 3 => (i.val : ℤ)) 1 == -1

end Coconut.MomentSyntheticQuotient
