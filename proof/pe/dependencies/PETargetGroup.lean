import PEFirstLayerWeights
import LayerInputCompare
import Composition

/-! A.4/A.7 homogeneous target groups. The actual rational FFN uses
the full-input residual construction and the common J.5 normalization. -/
namespace CoconutDecember.PETargetGroup

open A7 I4 I10 J5 Matrix
open scoped BigOperators

variable {p r : ℕ}

/-- One fixed logical dependency group, in the paper's A/C/D form. -/
structure Circuit (p r : ℕ) where
  A : Matrix (Fin p) (Fin p) ℚ
  C : Matrix (Fin r) (Fin p) ℚ
  D : Matrix (Fin p) (Fin r) ℚ

def castMatrix {ι ϕ : Type*} (W : Matrix ι ϕ ℚ) : Matrix ι ϕ ℝ :=
  W.map fun x => (x : ℝ)

theorem realMatrix_mulVec_apply {ι ϕ : Type*} [Fintype ϕ]
    (W : Matrix ι ϕ ℚ) (x : ϕ → ℚ) (i : ι) :
    ((W *ᵥ x) i : ℝ) = (castMatrix W *ᵥ (fun j => (x j : ℝ))) i := by
  simp only [Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, castMatrix, Matrix.map_apply]

def Circuit.logicalQ (g : Circuit p r) (x : Fin p → ℚ) : Fin p → ℚ :=
  g.A *ᵥ x + g.D *ᵥ reluRow (g.C *ᵥ x)

noncomputable def Circuit.logical (g : Circuit p r) (x : V p) : V p :=
  A7.logical (castMatrix g.A) (castMatrix g.C) (castMatrix g.D) x

theorem Circuit.logical_cast (g : Circuit p r) (x : Fin p → ℚ) :
    (fun i => (g.logicalQ x i : ℝ)) = g.logical (fun i => (x i : ℝ)) := by
  funext i
  simp only [Circuit.logicalQ, Circuit.logical, A7.logical, Pi.add_apply,
    Rat.cast_add, realMatrix_mulVec_apply, reluRow, Rat.cast_max, Rat.cast_zero]
  rfl

def halfDiffMatrixQ (p : ℕ) : Matrix (Fin p) (Fin (p+p)) ℚ :=
  Matrix.of fun i => Fin.append
    (fun j => if i = j then (1/2 : ℚ) else 0)
    (fun j => if i = j then (-1/2 : ℚ) else 0)

private theorem cast_halfDiffMatrixQ (i : Fin p) (j : Fin (p+p)) :
    (halfDiffMatrixQ p i j : ℝ) = uPM p i j := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
    simp only [halfDiffMatrixQ, uPM, Matrix.of_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> norm_num

private theorem cast_pairMatrixQ (i : Fin (p+p)) (j : Fin p) :
    (PEFirstLayerWeights.pairMatrixQ p i j : ℝ) = pmat p i j := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
    simp only [PEFirstLayerWeights.pairMatrixQ, PEGeometricLoadQ.pairQ, PEGeometricLoadQ.unitQ,
      pmat, Matrix.of_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> norm_num

def hiddenIndex (p r : ℕ) : Fin ((p+p)+((p+p)+r)) ≃ Hidden p r :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)

def Circuit.W1 (g : Circuit p r) : Matrix (Hidden p r) (Fin (p+p)) ℚ :=
  fromRows 1 (fromRows (-1) (g.C * halfDiffMatrixQ p))

def Circuit.W2 (g : Circuit p r) (K : ℚ) : Matrix (Fin (p+p)) (Hidden p r) ℚ :=
  let P := PEFirstLayerWeights.pairMatrixQ p
  let B := K • (P * g.A * halfDiffMatrixQ p) - 1
  fromCols B (fromCols (-B) (K • (P * g.D)))

theorem cast_W1 (g : Circuit p r) (i : Hidden p r) (j : Fin (p+p)) :
    (g.W1 i j : ℝ) = w₁ (castMatrix g.C) i j := by
  rcases i with i | (i | i)
  · by_cases h : i = j <;> simp [Circuit.W1, w₁, h]
  · by_cases h : i = j <;> simp [Circuit.W1, w₁, h]
  · simp [Circuit.W1, w₁, Matrix.mul_apply, cast_halfDiffMatrixQ, castMatrix]

theorem cast_W2 (g : Circuit p r) (K : ℚ) (i : Fin (p+p)) (j : Hidden p r) :
    (g.W2 K i j : ℝ) = w₂ (castMatrix g.A) (castMatrix g.D) K i j := by
  rcases j with j | (j | j)
  · by_cases h : i = j <;>
      simp [Circuit.W2, w₂, Matrix.mul_apply, cast_halfDiffMatrixQ, cast_pairMatrixQ,
        castMatrix, smul_eq_mul, h]
  · by_cases h : i = j <;>
      simp [Circuit.W2, w₂, Matrix.mul_apply, cast_halfDiffMatrixQ, cast_pairMatrixQ,
        castMatrix, smul_eq_mul, h]
  · simp [Circuit.W2, w₂, Matrix.mul_apply, cast_pairMatrixQ, castMatrix, smul_eq_mul]

/-- The pure computation blocks retain the two heads and set the
attention output projection to zero. Both FFN biases are zero. -/
def Circuit.layer (g : Circuit p r) (K : ℚ) : LayerWeights (p+p) where
  headCount := 2
  heads := fun _ => PEFirstLayerWeights.inactiveHead p
  ffnDim := (p+p)+((p+p)+r)
  WO := 0
  W1 := fun i j => g.W1 (hiddenIndex p r i) j
  W2 := fun i j => g.W2 K i (hiddenIndex p r j)

theorem exactFfnResidual_eq (g : Circuit p r) (K : ℚ)
    (x : EuclideanSpace ℝ (Fin (p+p))) :
    exactFfnResidual (g.layer K) (LayerBiases.zero _) x = WithLp.toLp 2
      (physicalResidual (castMatrix g.A) (castMatrix g.C) (castMatrix g.D) K (WithLp.ofLp x)) := by
  ext i
  change (WithLp.ofLp x) i + ((∑ j, (g.W2 K i (hiddenIndex p r j) : ℝ) *
      max ((∑ k, (g.W1 (hiddenIndex p r j) k : ℝ) * (WithLp.ofLp x) k) + (0:ℚ)) 0)
      + (0:ℚ)) = _
  simp only [Rat.cast_zero, add_zero, cast_W1, cast_W2]
  let f (j : Hidden p r) := w₂ (castMatrix g.A) (castMatrix g.D) K i j *
    max (∑ k, w₁ (castMatrix g.C) j k * (WithLp.ofLp x) k) 0
  change (WithLp.ofLp x) i + (∑ j, f (hiddenIndex p r j)) = (WithLp.ofLp x) i + ∑ j, f j
  rw [(hiddenIndex p r).sum_comp f]

theorem exactFfnResidual_paired (g : Circuit p r) (K : ℚ)
    (x : EuclideanSpace ℝ (Fin (p+p))) :
    exactFfnResidual (g.layer K) (LayerBiases.zero _) x =
      WithLp.toLp 2 ((K : ℝ) • pair (g.logical (halfDiff (WithLp.ofLp x)))) := by
  rw [exactFfnResidual_eq, residual_exact]
  rfl

/-- For the actual zero-WO layer, all of the hidden computation uses
its supplied previous hidden vector. The cache result remains the
common evaluator's separately computed result. -/
theorem rationalLayer_zeroWO {n L : ℕ} (net : Fin L → LayerWeights (p+p))
    (R : Fin L → ℚ) (j : Fin L) (eps : ℚ) (a k0 len dmax : ℕ)
    (past : LayerCache (net j) n) (x : Fin (p+p) → ℚ) (hO : (net j).WO = 0) :
    let C := modelEvalConstant net eps R
    let M := modelFactors net eps R
    let plan := headWritePlan true (rowPrecision a k0 len (n+1)) dmax C M j
    (rationalLayer net R j (LayerBiases.zero _) eps true a k0 len dmax past x).2 =
      rationalLayerTail (net j) (LayerBiases.zero _) eps plan (decide (j.val+1=L)) x := by
  dsimp only [rationalLayer]
  have hz {n' : ℕ} (v : Fin n' → ℚ) : rationalAffine (0 : Matrix (Fin (p+p)) (Fin n') ℚ) 0 v = 0 := by
    funext i
    simp [rationalAffine]
  simp only [hO, LayerBiases.zero, hz, add_zero]

/-- The concrete full-input FFN with two exact LayerNorms is the
paper's homogeneous logical block, including its scale recurrence. -/
theorem exactTail_on_pair [NeZero p] (g : Circuit p r) (eps K : ℚ) (κ : ℝ)
    (x : V p) (heps : 0 < eps) (hK : 0 < K) (hκ : 0 < κ) :
    ∃ κ' : ℝ, 0 < κ' ∧
      exactLayerTail (g.layer K) (LayerBiases.zero _) eps (WithLp.toLp 2 (κ • pair x)) =
        WithLp.toLp 2 (κ' • pair (g.logical x)) ∧
      κ'⁻¹ ^ 2 = halfMoment (g.logical x) + (eps / (K : ℝ)^2) *
        (halfMoment x + eps * κ⁻¹^2) := by
  obtain ⟨κ', hy, hpos, hrec⟩ := block_A7_A5 (castMatrix g.A) (castMatrix g.C) (castMatrix g.D)
    x (eps : ℝ) (K : ℝ) κ (by exact_mod_cast heps) (by exact_mod_cast hK) hκ
  refine ⟨κ', hpos, ?_, hrec⟩
  unfold exactLayerTail
  rw [exactFfnResidual_eq]
  exact congrArg (WithLp.toLp 2) hy

#print axioms realMatrix_mulVec_apply
#print axioms Circuit.logical_cast
#print axioms cast_W1
#print axioms cast_W2
#print axioms exactFfnResidual_eq
#print axioms exactFfnResidual_paired
#print axioms rationalLayer_zeroWO
#print axioms exactTail_on_pair

end CoconutDecember.PETargetGroup
