import PairedScale
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! §A.7, p. 44. The physical index has two contiguous halves, just as
in PairedScale. The hidden index is the disjoint union of the three row
blocks, of sizes d, d and r. Both biases are zero. -/
namespace CoconutDecember.A7
open Matrix
noncomputable section

variable {p r : ℕ}
abbrev V (p : ℕ) := Fin p → ℝ
abbrev M (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
abbrev Hidden (p r : ℕ) := Fin (p+p) ⊕ (Fin (p+p) ⊕ Fin r)

/-- Vertical identity and negative identity blocks. -/
def pmat (p : ℕ) : M (p+p) p :=
  of fun i j => Fin.append (fun t => if t = j then (1 : ℝ) else 0)
    (fun t => if t = j then (-1 : ℝ) else 0) i

/-- The two horizontal blocks I/2 and -I/2. -/
def uPM (p : ℕ) : M p (p+p) :=
  of fun i => Fin.append (fun j => if i = j then (1/2 : ℝ) else 0)
    (fun j => if i = j then (-1/2 : ℝ) else 0)

def halfDiff (z : V (p+p)) : V p :=
  fun i => (z (Fin.castAdd p i) - z (Fin.natAdd p i)) / 2

theorem uPM_mulVec (z : V (p+p)) : uPM p *ᵥ z = halfDiff z := by
  funext i
  simp only [mulVec, dotProduct, uPM, of_apply, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, halfDiff, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem pmat_mulVec (v : V p) : pmat p *ᵥ v = pair v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [mulVec, dotProduct, pmat, of_apply, pair,
      Fin.append_left, Fin.append_right, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, one_mul, neg_one_mul]

theorem halfDiff_scaled_pair (v : V p) (k : ℝ) : halfDiff (k • pair v) = k • v := by
  funext i
  simp only [halfDiff, pair, Pi.smul_apply, smul_eq_mul, Fin.append_left, Fin.append_right]
  ring

def rho {ι : Type} (x : ι → ℝ) := fun i => max (x i) 0

theorem rho_sub_rho_neg {ι : Type} (x : ι → ℝ) : rho x - rho (-x) = x := by
  funext i
  change max (x i) 0 - max (-x i) 0 = x i
  by_cases h : 0 ≤ x i
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · have h' : x i ≤ 0 := le_of_not_ge h
    rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
    ring

/-- Port of Coconut.qmul_sub_relu (legacy Compiler.lean). Mathlib's real
mulVec_sub packages the original proof's sum_sub_distrib and mul_sub.
Real weights specialize to the original rational weights by casting. -/
theorem mulVec_sub_relu {ι κ : Type} [Fintype κ] (B : Matrix ι κ ℝ) (v : κ → ℝ) :
    B *ᵥ rho v - B *ᵥ rho (-v) = B *ᵥ v := by
  rw [← mulVec_sub, rho_sub_rho_neg]

variable (A : M p p) (C : M r p) (D : M p r)

def logical (v : V p) : V p := A *ᵥ v + D *ᵥ rho (C *ᵥ v)

def w₁ : Matrix (Hidden p r) (Fin (p+p)) ℝ :=
  fromRows 1 (fromRows (-1) (C * uPM p))

def w₂ (K : ℝ) : Matrix (Fin (p+p)) (Hidden p r) ℝ :=
  let B := K • (pmat p * A * uPM p) - 1
  fromCols B (fromCols (-B) (K • (pmat p * D)))

def physicalResidual (K : ℝ) (z : V (p+p)) : V (p+p) :=
  z + w₂ A D K *ᵥ rho (w₁ C *ᵥ z)

private theorem rho_sum {ι κ : Type} (v : ι → ℝ) (w : κ → ℝ) :
    rho (Sum.elim v w) = Sum.elim (rho v) (rho w) := by
  funext i
  cases i <;> rfl

/-- Exact pre-normalization output of the displayed A.7 matrices on every
physical row, including independently perturbed positive and negative slots. -/
theorem residual_exact (K : ℝ) (z : V (p+p)) :
    physicalResidual A C D K z = K • pair (logical A C D (halfDiff z)) := by
  let B : M (p+p) (p+p) := K • (pmat p * A * uPM p) - 1
  change z + fromCols B (fromCols (-B) (K • (pmat p * D))) *ᵥ rho (w₁ C *ᵥ z) = _
  simp only [w₁, fromRows_mulVec, neg_mulVec, one_mulVec, rho_sum, fromCols_mulVec_sumElim]
  rw [← add_assoc (B *ᵥ _) _ _, ← sub_eq_add_neg, mulVec_sub_relu]
  simp only [B, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, uPM_mulVec]
  rw [← pmat_mulVec, logical, mulVec_add, smul_add]
  abel

#print axioms uPM_mulVec
#print axioms pmat_mulVec
#print axioms mulVec_sub_relu
#print axioms residual_exact

end
end CoconutDecember.A7
