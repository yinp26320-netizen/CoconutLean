import Coconut.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The actual rational, zero-bias matrices of (3.3), with sum-type indices.
`Fin p ⊕ Fin p` is the full physical space (both halves participate in LayerNorm).
`Fin p ⊕ (Fin p ⊕ Fin r)` is the standard single ReLU hidden layer of width 2p+r. -/
namespace Coconut

open scoped BigOperators

abbrev Vec (p : ℕ) := Fin p → ℝ
abbrev Phys (p : ℕ) := (Fin p ⊕ Fin p) → ℝ
abbrev Hidden (p r : ℕ) := Fin p ⊕ (Fin p ⊕ Fin r)

def pair {p : ℕ} (v : Vec p) : Phys p := Sum.elim v (-v)

@[simp] theorem pair_inl {p : ℕ} (v : Vec p) (i : Fin p) : pair v (.inl i) = v i := rfl
@[simp] theorem pair_inr {p : ℕ} (v : Vec p) (i : Fin p) : pair v (.inr i) = -v i := rfl

theorem pair_smul {p : ℕ} (c : ℝ) (v : Vec p) : pair (c • v) = c • pair v := by
  funext i
  cases i <;> simp [pair, mul_neg]

noncomputable def qmul {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℚ) (v : κ → ℝ) : ι → ℝ :=
  fun i => ∑ j, (M i j : ℝ) * v j

theorem qmul_add {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℚ) (v w : κ → ℝ) :
    qmul M (v + w) = qmul M v + qmul M w := by
  funext i
  simp [qmul, mul_add, Finset.sum_add_distrib]

theorem qmul_smul {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℚ) (c : ℝ) (v : κ → ℝ) :
    qmul M (c • v) = c • qmul M v := by
  funext i
  simp [qmul, Finset.mul_sum, mul_left_comm]

theorem qmul_sub_relu {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℚ) (v : κ → ℝ) :
    qmul M (fun i => relu (v i)) - qmul M (fun i => relu (-v i)) = qmul M v := by
  funext i
  simp only [qmul, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_sub, relu_sub_neg]

noncomputable def source {p r : ℕ} (A : Matrix (Fin p) (Fin p) ℚ)
    (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ) (v : Vec p) : Vec p :=
  qmul A v + qmul D (fun i => relu (qmul C v i))

theorem source_smul {p r : ℕ} (A : Matrix (Fin p) (Fin p) ℚ)
    (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ)
    {c : ℝ} (hc : 0 ≤ c) (v : Vec p) :
    source A C D (c • v) = c • source A C D v := by
  unfold source
  rw [qmul_smul, qmul_smul]
  have h : (fun i => relu ((c • qmul C v) i)) = c • (fun i => relu (qmul C v i)) := by
    funext i
    exact relu_mul hc _
  rw [h, qmul_smul, smul_add]

def firstWeights {p r : ℕ} (C : Matrix (Fin r) (Fin p) ℚ) :
    Matrix (Hidden p r) (Fin p ⊕ Fin p) ℚ :=
  fun h i => match i with
    | .inr _ => 0
    | .inl j => match h with
      | .inl k => if k = j then 1 else 0
      | .inr (.inl k) => -(if k = j then 1 else 0)
      | .inr (.inr k) => C k j

def correction {p : ℕ} (K : ℚ) (A : Matrix (Fin p) (Fin p) ℚ) :
    Matrix (Fin p) (Fin p) ℚ := fun i j => K * A i j - if i = j then 1 else 0

def secondWeights {p r : ℕ} (K : ℚ) (A : Matrix (Fin p) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) : Matrix (Fin p ⊕ Fin p) (Hidden p r) ℚ :=
  let row : Fin p → Hidden p r → ℚ := fun i h => match h with
    | .inl j => correction K A i j
    | .inr (.inl j) => -correction K A i j
    | .inr (.inr j) => K * D i j
  Sum.elim row (-row)

noncomputable def ffn {p r : ℕ} (K : ℚ) (A : Matrix (Fin p) (Fin p) ℚ)
    (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ)
    (x : Phys p) : Phys p :=
  qmul (secondWeights K A D) (fun i => relu (qmul (firstWeights C) x i))

theorem firstWeights_pair {p r : ℕ} (C : Matrix (Fin r) (Fin p) ℚ) (v : Vec p) :
    qmul (firstWeights C) (pair v) = Sum.elim v (Sum.elim (-v) (qmul C v)) := by
  funext h
  rcases h with i | (i | i)
  all_goals simp [qmul, firstWeights, Fintype.sum_sum_type, pair, apply_ite]

theorem correction_apply {p : ℕ} (K : ℚ) (A : Matrix (Fin p) (Fin p) ℚ) (v : Vec p) :
    qmul (correction K A) v = (K : ℝ) • qmul A v - v := by
  funext i
  have hid : (∑ j : Fin p, ((if i = j then 1 else 0 : ℚ) : ℝ) * v j) = v i := by
    simp [apply_ite]
  simp only [qmul, correction, Rat.cast_sub, Rat.cast_mul, sub_mul,
    Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hid, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem secondWeights_apply {p r : ℕ} (K : ℚ) (A : Matrix (Fin p) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) (u w : Vec p) (z : Vec r) :
    qmul (secondWeights K A D) (Sum.elim u (Sum.elim w z)) =
      pair (qmul (correction K A) u - qmul (correction K A) w + (K : ℝ) • qmul D z) := by
  funext i
  cases i <;>
    simp [qmul, secondWeights, pair, Fintype.sum_sum_type,
      Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc, sub_eq_add_neg]
    <;> ring

theorem ffn_pair {p r : ℕ} (K : ℚ) (A : Matrix (Fin p) (Fin p) ℚ)
    (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ) (v : Vec p) :
    ffn K A C D (pair v) = pair ((K : ℝ) • source A C D v - v) := by
  unfold ffn
  rw [firstWeights_pair]
  have h : (fun i => relu (Sum.elim v (Sum.elim (-v) (qmul C v)) i)) =
      Sum.elim (fun i => relu (v i))
        (Sum.elim (fun i => relu (-v i)) (fun i => relu (qmul C v i))) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  rw [h, secondWeights_apply, qmul_sub_relu, correction_apply]
  funext i
  simp [source, smul_add]
  ring_nf

theorem residual_ffn_pair {p r : ℕ} (K : ℚ) (A : Matrix (Fin p) (Fin p) ℚ)
    (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ) (v : Vec p) :
    pair v + ffn K A C D (pair v) = pair ((K : ℝ) • source A C D v) := by
  rw [ffn_pair]
  funext i
  rcases i with i | i
  · simp [pair]
  · simp only [Pi.add_apply, pair_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Coconut
