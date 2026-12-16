import Coconut.BaseFourCodeInit
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp

/-! Appendix F.1, equations (F.1) and (F.2). A zero-based position i
corresponds to paper position i+2. The moment with index r uses x_i^r,
so the coefficient of x^r in the interpolation basis multiplies m_r. -/
namespace Coconut.MomentReconstruction

open Finset Polynomial
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

/-- Coefficient of x^r in the basis polynomial for position i. -/
def lagrangeCoeff (x : Fin n → K) (i : Fin n) (r : ℕ) : K :=
  (Lagrange.basis univ x i).coeff r

def isolateCoeff (x ω : Fin n → K) (i : Fin n) (r : ℕ) : K :=
  (n : K) * lagrangeCoeff x i r / ω i

def codeWeight (i : Fin n) : K :=
  (1/4 : K)^(n - i.val)

/-- The weights of the moments depend on the length, nodes and position weights. -/
def codeCoeff (x ω : Fin n → K) (r : ℕ) : K :=
  ∑ i, codeWeight i * isolateCoeff x ω i r

def moment (x ω b : Fin n → K) (r : ℕ) : K :=
  (∑ i, ω i * b i * x i ^ r) / (n : K)

def inputCode (b : Fin n → K) : K :=
  ∑ i, codeWeight i * b i

private theorem basis_sum (x : Fin n → K) (hx : Function.Injective x) (i k : Fin n) :
    (∑ r ∈ range n, lagrangeCoeff x i r * x k ^ r) = if k = i then 1 else 0 := by
  have hvs : Set.InjOn x (↑(univ : Finset (Fin n))) :=
    hx.injOn
  have hdeg : (Lagrange.basis univ x i).natDegree = n - 1 := by
    simpa using Lagrange.natDegree_basis hvs (mem_univ i)
  have hlt : (Lagrange.basis univ x i).natDegree < n := by
    rw [hdeg]
    have := i.isLt
    omega
  change (∑ r ∈ range n, (Lagrange.basis univ x i).coeff r * x k ^ r) = _
  rw [← Polynomial.eval_eq_sum_range' hlt]
  by_cases h : k = i
  · subst k
    simpa using Lagrange.eval_basis_self hvs (mem_univ i)
  · rw [if_neg h]
    exact Lagrange.eval_basis_of_ne (Ne.symm h) (mem_univ k)

/-- Invert the weighted moment sum at an individual node. The natural-number
cast is nonzero in the real application because the input is nonempty. -/
theorem moment_isolates (x ω b : Fin n → K) (hx : Function.Injective x)
    (hn : (n : K) ≠ 0) (hω : ∀ i, ω i ≠ 0) (i : Fin n) :
    (∑ r ∈ range n, isolateCoeff x ω i r * moment x ω b r) = b i := by
  calc
    _ = ∑ r ∈ range n, ∑ k : Fin n,
        (ω k * b k / ω i) * (lagrangeCoeff x i r * x k ^ r) := by
      apply sum_congr rfl
      intro r _
      unfold isolateCoeff moment
      rw [div_eq_mul_inv (∑ i, ω i * b i * x i ^ r), Finset.sum_mul, Finset.mul_sum]
      apply sum_congr rfl
      intro k _
      field_simp [hn, hω i]
    _ = ∑ k : Fin n, (ω k * b k / ω i) *
        (∑ r ∈ range n, lagrangeCoeff x i r * x k ^ r) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = b i := by
      simp only [basis_sum x hx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ,
        if_true]
      field_simp [hω i]

/-- Weight the recovered entries by descending prompt order and collect
the terms for each moment. This is (F.2). -/
theorem inputCode_eq_sum_moments (x ω b : Fin n → K) (hx : Function.Injective x)
    (hn : (n : K) ≠ 0) (hω : ∀ i, ω i ≠ 0) :
    inputCode b = ∑ r ∈ range n, codeCoeff x ω r * moment x ω b r := by
  calc
    _ = ∑ i : Fin n, codeWeight i *
        (∑ r ∈ range n, isolateCoeff x ω i r * moment x ω b r) := by
      simp only [moment_isolates x ω b hx hn hω, inputCode]
    _ = _ := by
      simp only [codeCoeff, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

def bitValue {n : ℕ} (bits : Fin n → Bool) (i : Fin n) : ℝ :=
  if bits i then 1 else 0

/-- The paper's weighted sum agrees with the existing decoder's reversed list. -/
theorem bitCode_eq_inputCode (bits : Fin n → Bool) :
    BaseFourCodeInit.bitCode bits = inputCode (bitValue bits) := by
  suffices h : BaseFourCodeInit.bitCode bits =
      ∑ i : Fin n, (if bits i then (1 : ℝ) else 0) * (1/4 : ℝ)^(n-i.val) by
    simpa only [inputCode, codeWeight, bitValue, mul_comm] using h
  induction n with
  | zero => simp [BaseFourCodeInit.bitCode, BaseFourCodeInit.word]
  | succ n ih =>
    have hp (i : Fin n) : n + 1 - i.val = (n - i.val) + 1 := by
      have := i.isLt
      omega
    rw [BaseFourCodeInit.bitCode, List.ofFn_succ', List.concat_eq_append, List.reverse_concat,
      BaseFourCodeInit.word]
    change (0 + _ + BaseFourCodeInit.bitCode (fun i : Fin n => bits i.castSucc)) / 4 = _
    rw [ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel_left, hp, pow_succ]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    ring

/-- Real, nonempty-prompt specialization in the decoder's own code type,
with the right side in the same `range n` form as the accumulator theorems. -/
theorem bitCode_eq_sum_moments (hn : 0 < n) (x ω : Fin n → ℝ)
    (hx : Function.Injective x) (hω : ∀ i, ω i ≠ 0) (bits : Fin n → Bool) :
    BaseFourCodeInit.bitCode bits =
      ∑ r ∈ range n, codeCoeff x ω r * moment x ω (bitValue bits) r := by
  rw [bitCode_eq_inputCode]
  exact inputCode_eq_sum_moments x ω _ hx (by exact_mod_cast hn.ne') hω

-- The sole coefficient is the paper's 1/(4ω₂), regardless of its node.
example (x ω : Fin 1 → ℝ) (hω : ω 0 ≠ 0) :
    codeCoeff x ω 0 = 1 / (4 * ω 0) := by
  simp [codeCoeff, isolateCoeff, lagrangeCoeff, Lagrange.basis_singleton, codeWeight]
  field_simp [hω]

example (x ω : Fin n → ℝ) :
    (∑ r ∈ range n, codeCoeff x ω r * moment x ω (bitValue (fun _ => false)) r) = 0 := by
  simp [moment, bitValue]

-- The prompt 110 encodes as the base-four fraction 0.011.
example :
    (∑ r ∈ range 3, codeCoeff (fun i : Fin 3 => (i.val : ℝ)) (fun _ => 2) r *
      moment (fun i : Fin 3 => (i.val : ℝ)) (fun _ => 2) (bitValue (fun i => decide (i.val < 2))) r)
      = 5/64 := by
  have hx : Function.Injective (fun i : Fin 3 => (i.val : ℝ)) := by
    intro i j h
    change (i.val : ℝ) = (j.val : ℝ) at h
    exact Fin.ext (by exact_mod_cast h)
  rw [← bitCode_eq_sum_moments (by decide) _ _ hx (by intro i; norm_num)]
  norm_num [BaseFourCodeInit.bitCode, BaseFourCodeInit.word, List.ofFn_succ, Fin.val_succ]

#print axioms moment_isolates
#print axioms inputCode_eq_sum_moments
#print axioms bitCode_eq_inputCode
#print axioms bitCode_eq_sum_moments

end
end Coconut.MomentReconstruction
