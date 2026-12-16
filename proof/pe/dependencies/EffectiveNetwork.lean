import EffectiveFactors
import ProjectionRadii
import LayerRecurrence

/-! Concrete rational matrices for I.1/I.5, and their interface to the
NoPE and geometric-PE online budgets. Each layer may have its own head
count and each head its own key/query and value dimensions. -/

namespace CoconutDecember.I4
open J5 PldrLlm
open scoped BigOperators

structure HeadWeights (d : ℕ) where
  qkDim : ℕ
  valueDim : ℕ
  WQ : Matrix (Fin qkDim) (Fin d) ℚ
  WK : Matrix (Fin qkDim) (Fin d) ℚ
  WV : Matrix (Fin valueDim) (Fin d) ℚ
  bQ : Fin qkDim → ℚ
  bK : Fin qkDim → ℚ
  bV : Fin valueDim → ℚ

def HeadWeights.bounds {d : ℕ} (W : HeadWeights d) (R : ℚ) : HeadBounds :=
  ⟨matrixBound W.WQ, matrixBound W.WK, matrixBound W.WV,
    affineRadius W.WQ W.bQ R 0, affineRadius W.WK W.bK R 1, affineRadius W.WV W.bV R 1⟩

theorem HeadWeights.bounds_nonneg {d : ℕ} (W : HeadWeights d) (R : ℚ)
    (hR : 0 ≤ R) : (W.bounds R).Nonneg := by
  have hWQ := matrixBound_nonneg W.WQ
  have hWK := matrixBound_nonneg W.WK
  have hWV := matrixBound_nonneg W.WV
  have hbQ := biasBound_nonneg W.bQ
  have hbK := biasBound_nonneg W.bK
  have hbV := biasBound_nonneg W.bV
  refine ⟨hWQ, hWK, hWV, ?_, ?_, ?_⟩ <;>
    simp only [HeadWeights.bounds, affineRadius] <;> positivity

structure LayerWeights (d : ℕ) where
  headCount : ℕ
  heads : Fin headCount → HeadWeights d
  ffnDim : ℕ
  WO : Matrix (Fin d) (Fin (∑ j, (heads j).valueDim)) ℚ
  W1 : Matrix (Fin ffnDim) (Fin d) ℚ
  W2 : Matrix (Fin d) (Fin ffnDim) ℚ

def LayerWeights.factorA {d : ℕ} (W : LayerWeights d) (eps R : ℚ) : ℚ :=
  upperA eps (matrixBound W.WO) (matrixBound W.W1) (matrixBound W.W2)
    (fun j => (W.heads j).bounds R)

def LayerWeights.factorM {d : ℕ} (W : LayerWeights d) (eps R : ℚ) : ℚ :=
  upperM eps (matrixBound W.WO) (matrixBound W.W1) (matrixBound W.W2)
    (fun j => (W.heads j).bounds R)

theorem LayerWeights.factorA_nonneg {d : ℕ} (W : LayerWeights d) (eps R : ℚ)
    (hε : 0 ≤ eps) (hR : 0 ≤ R) : 0 ≤ W.factorA eps R :=
  upperA_nonneg _ _ _ _ _ hε (matrixBound_nonneg _) (matrixBound_nonneg _)
    (matrixBound_nonneg _) (fun j => (W.heads j).bounds_nonneg R hR)

theorem LayerWeights.factorM_ge_three {d : ℕ} (W : LayerWeights d) (eps R : ℚ)
    (hε : 0 ≤ eps) (hR : 0 ≤ R) : 3 ≤ W.factorM eps R :=
  upperM_ge_three _ _ _ _ _ hε (matrixBound_nonneg _) (matrixBound_nonneg _)
    (matrixBound_nonneg _) (fun j => (W.heads j).bounds_nonneg R hR)

noncomputable def HeadWeights.scale {d : ℕ} (W : HeadWeights d) : ℝ :=
  1 / Real.sqrt (W.qkDim : ℝ)

theorem HeadWeights.scale_bounds {d : ℕ} (W : HeadWeights d) (hd : 0 < W.qkDim) :
    W.scale ∈ Set.Icc 0 1 := by
  have h : (1 : ℝ) ≤ (W.qkDim : ℝ) := by exact_mod_cast hd
  have hs : 1 ≤ Real.sqrt (W.qkDim : ℝ) := by simpa using Real.sqrt_le_sqrt h
  unfold HeadWeights.scale
  exact ⟨by positivity, (one_div_le_one_div_of_le zero_lt_one hs).trans_eq (by simp)⟩

/-- The real I.9 coefficient uses the heads' actual reciprocal root scales. -/
theorem LayerWeights.analyticA_le_factorA {d : ℕ} (W : LayerWeights d) (eps R : ℚ)
    (heps : 0 ≤ eps) (hR : 0 ≤ R) (hheads : ∀ j, 0 < (W.heads j).qkDim) :
    analyticA eps (matrixBound W.WO) (matrixBound W.W1) (matrixBound W.W2)
        (fun j => (W.heads j).bounds R) (fun j => (W.heads j).scale) ≤
      (W.factorA eps R : ℝ) :=
  analyticA_le_upperA _ _ _ _ _ _ heps (matrixBound_nonneg _) (matrixBound_nonneg _)
    (matrixBound_nonneg _) (fun j => (W.heads j).bounds_nonneg R hR)
    (fun j => (W.heads j).scale_bounds (hheads j))

/-- The computable layer budget coefficient dominates the real I.11 bound. -/
theorem LayerWeights.analyticM_le_factorM {d : ℕ} (W : LayerWeights d) (eps R : ℚ)
    (heps : 0 < eps) (hR : 0 ≤ R) (hheads : ∀ j, 0 < (W.heads j).qkDim) :
    analyticM eps (matrixBound W.WO) (matrixBound W.W1) (matrixBound W.W2)
        (fun j => (W.heads j).bounds R) (fun j => (W.heads j).scale) ≤
      (W.factorM eps R : ℝ) :=
  analyticM_le_upperM _ _ _ _ _ _ heps (matrixBound_nonneg _) (matrixBound_nonneg _)
    (matrixBound_nonneg _) (fun j => (W.heads j).bounds_nonneg R hR)
    (fun j => (W.heads j).scale_bounds (hheads j))

/-- The real same-input hidden contribution of (I.11), and a new KV
write, fit in ξ when each operation uses the computed ξ/M. -/
theorem LayerWeights.analyticBudget_fits {d : ℕ} (W : LayerWeights d) (eps R : ℚ) (ξ : ℝ)
    (heps : 0 < eps) (hR : 0 ≤ R) (hheads : ∀ j, 0 < (W.heads j).qkDim) (hξ : 0 ≤ ξ) :
    (analyticM eps (matrixBound W.WO) (matrixBound W.W1) (matrixBound W.W2)
        (fun j => (W.heads j).bounds R) (fun j => (W.heads j).scale) - 1) *
        (ξ / (W.factorM eps R : ℝ)) ≤ ξ ∧ ξ / (W.factorM eps R : ℝ) ≤ ξ := by
  have hm : (1 : ℝ) ≤ (W.factorM eps R : ℝ) := by
    exact_mod_cast (show (1 : ℚ) ≤ W.factorM eps R from
      (by norm_num : (1 : ℚ) ≤ 3).trans (W.factorM_ge_three eps R heps.le hR))
  obtain ⟨hh, hk⟩ := layer_budget_fits _ ξ hm hξ
  have hq := div_nonneg hξ (zero_le_one.trans hm)
  exact ⟨(mul_le_mul_of_nonneg_right
    (sub_le_sub_right (W.analyticM_le_factorM eps R heps hR hheads) 1) hq).trans hh, hk⟩

variable {d L : ℕ}

def modelFactors (W : Fin L → LayerWeights d) (eps : ℚ) (R : Fin L → ℚ) : Fin L → ℚ :=
  fun j => (W j).factorM eps (R j)

def modelEvalConstant (W : Fin L → LayerWeights d) (eps : ℚ) (R : Fin L → ℚ) : ℚ :=
  evalConstant (heads := fun j => (W j).headCount) (fun j => (W j).factorA eps (R j))
    (fun j a => matrixBound ((W j).heads a).WK) (fun j a => matrixBound ((W j).heads a).WV)

theorem modelEvalConstant_ge_one (W : Fin L → LayerWeights d) (eps : ℚ) (R : Fin L → ℚ) :
    1 ≤ modelEvalConstant W eps R :=
  one_le_evalConstant _ _ _

/-- If the first layer alone sees a position-dependent radius, its
amplification factor is multiplied by the zero incoming error.
The effective I.4 record constant is then independent of that radius. -/
theorem modelEvalConstant_eq_of_after_first (W : Fin L → LayerWeights d) (eps : ℚ)
    (R S : Fin L → ℚ) (h : ∀ j : Fin L, 0 < j.val → R j = S j) :
    modelEvalConstant W eps R = modelEvalConstant W eps S := by
  apply evalConstant_eq_of_after_first
  intro j hj
  rw [h j hj]

theorem modelFactors_pos (W : Fin L → LayerWeights d) (eps : ℚ)
    (R : Fin L → ℚ) (heps : 0 ≤ eps) (hR : ∀ j, 0 ≤ R j) (j : Fin L) :
    0 < modelFactors W eps R j :=
  (show (0 : ℚ) < 3 by norm_num).trans_le ((W j).factorM_ge_three eps (R j) heps (hR j))

/-- Appendix I.1's fixed NoPE radii, using d as a rational upper
bound on sqrt(d) and a finite maximum over the token embeddings. -/
def noPERadius {vocab : ℕ} (emb : Fin vocab → Fin d → ℚ) (j : Fin L) : ℚ :=
  if j.val = 0 then max ((d : ℚ) + 1) (layerMax (fun t => biasBound (emb t)) + 1)
  else (d : ℚ) + 1

theorem normalizedRadius_le_noPERadius {vocab : ℕ} (emb : Fin vocab → Fin d → ℚ)
    (j : Fin L) : (d : ℚ) + 1 ≤ noPERadius emb j := by
  unfold noPERadius
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem rawNorm_le_noPERadius {vocab : ℕ} (emb : Fin vocab → Fin d → ℚ)
    (j : Fin L) (hj : j.val = 0) (token : Fin vocab) :
    ‖(WithLp.toLp 2 (fun k => (emb token k : ℝ)) : EuclideanSpace ℝ (Fin d))‖ ≤
      (noPERadius emb j : ℝ) := by
  apply (norm_cast_le_biasBound _).trans
  have h : biasBound (emb token) ≤ layerMax (fun t => biasBound (emb t)) := layer_le_max _ token
  have hh : biasBound (emb token) ≤ noPERadius emb j := by
    rw [noPERadius, if_pos hj]
    exact h.trans ((by linarith : layerMax (fun t => biasBound (emb t)) ≤
      layerMax (fun t => biasBound (emb t)) + 1).trans (le_max_right _ _))
  exact_mod_cast hh

/-- Real I.9 factor for this instantiated layer, before the effective
rational substitutions. -/
noncomputable def LayerWeights.realFactorA (W : LayerWeights d) (eps R : ℚ) : ℝ :=
  analyticA eps (matrixBound W.WO) (matrixBound W.W1) (matrixBound W.W2)
    (fun j => (W.heads j).bounds R) (fun j => (W.heads j).scale)

/-- Same-input record propagation from actual matrix-derived constants.
The per-block comparisons are explicit obligations on the row evaluator. -/
theorem model_record_error (W : Fin L → LayerWeights d) (eps : ℚ) (R : Fin L → ℚ)
    (e : Fin (L+1) → ℝ) (Kerr Verr : (j : Fin L) → Fin (W j).headCount → ℝ) (η : ℝ)
    (heps : 0 ≤ eps) (hR : ∀ j, 0 ≤ R j) (hdims : ∀ j a, 0 < ((W j).heads a).qkDim)
    (hη : 0 ≤ η) (hen : ∀ j, 0 ≤ e j) (hzero : e 0 = 0)
    (hstep : ∀ j : Fin L, e j.succ ≤ (W j).realFactorA eps (R j) * e j.castSucc +
      η / modelEvalConstant W eps R)
    (hkey : ∀ j a, Kerr j a ≤ (matrixBound ((W j).heads a).WK : ℝ) * e j.castSucc +
      η / modelEvalConstant W eps R)
    (hval : ∀ j a, Verr j a ≤ (matrixBound ((W j).heads a).WV : ℝ) * e j.castSucc +
      η / modelEvalConstant W eps R) :
    e (Fin.last L) ≤ η ∧ ∀ j a, Kerr j a ≤ η ∧ Verr j a ≤ η := by
  refine record_error (fun j => (W j).factorA eps (R j))
    (fun j a => matrixBound ((W j).heads a).WK)
    (fun j a => matrixBound ((W j).heads a).WV) e Kerr Verr η hη
    (fun j => (W j).factorA_nonneg eps (R j) heps (hR j))
    (fun _ _ => matrixBound_nonneg _) (fun _ _ => matrixBound_nonneg _)
    hzero ?_ hkey hval
  intro j
  exact (hstep j).trans (add_le_add
    (mul_le_mul_of_nonneg_right ((W j).analyticA_le_factorA eps (R j) heps (hR j) (hdims j))
      (hen j.castSucc)) le_rfl)

/-- Exact rational normalization, fed by matrix-derived I.5 budgets and
an executable centered norm bound on the current input. -/
def normalizeMatrixNoPE (W : Fin L → LayerWeights d) (R : Fin L → ℚ)
    (a k0 n i dmax : ℕ) (j : Fin L) (last : Bool) (eps : ℚ) (x : Fin d → ℚ) : Fin d → ℚ :=
  normalizeNoPERow a k0 n i dmax (modelEvalConstant W eps R) (modelFactors W eps R)
    j last eps (centeredBound x) x

theorem normalizeMatrixNoPE_error (W : Fin L → LayerWeights d) (R : Fin L → ℚ)
    (a k0 n i dmax : ℕ) (j : Fin L) (last : Bool) (eps : ℚ) (x : Fin d → ℚ)
    (hd : 0 < d) (hmax : d ≤ dmax) (heps : 0 < eps) (hR : ∀ j, 0 ≤ R j) :
    dist (WithLp.toLp 2 (fun k => (normalizeMatrixNoPE W R a k0 n i dmax j last eps x k : ℝ)) :
        EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun k => (x k : ℝ)))) ≤
      (noPEBudget (rowPrecision a k0 n i) (modelEvalConstant W eps R) (modelFactors W eps R j) : ℝ) :=
  normalizeNoPERow_error a k0 n i dmax _ _ j last eps _ x hd hmax heps
    (zero_lt_one.trans_le (modelEvalConstant_ge_one W eps R))
    (modelFactors_pos W eps R heps.le hR) (centeredNorm_le_centeredBound x)

theorem storedNorm_le_noPERadius {vocab : ℕ} [NeZero d] (emb : Fin vocab → Fin d → ℚ)
    (j : Fin L) (x : Fin d → ℝ) (eps : ℝ) (heps : 0 < eps)
    (stored : EuclideanSpace ℝ (Fin d))
    (hwrite : dist stored (WithLp.toLp 2 (lnEps eps (fun _ => 1) (fun _ => 0) x)) ≤ 1) :
    ‖stored‖ ≤ (noPERadius emb j : ℝ) := by
  apply (stored_normalized_norm_le x eps heps stored hwrite).trans
  unfold normalizedRadius
  exact_mod_cast normalizedRadius_le_noPERadius emb j

/-- NoPE needs only the decoder matrices, embeddings and the current
rational residual to compute these normalization parameters. -/
def normalizeNoPEFromEmbeddings {vocab : ℕ} (W : Fin L → LayerWeights d)
    (emb : Fin vocab → Fin d → ℚ) (a k0 n i dmax : ℕ) (j : Fin L)
    (last : Bool) (eps : ℚ) (x : Fin d → ℚ) : Fin d → ℚ :=
  normalizeMatrixNoPE W (noPERadius emb) a k0 n i dmax j last eps x

theorem normalizeNoPEFromEmbeddings_error {vocab : ℕ} (W : Fin L → LayerWeights d)
    (emb : Fin vocab → Fin d → ℚ) (a k0 n i dmax : ℕ) (j : Fin L)
    (last : Bool) (eps : ℚ) (x : Fin d → ℚ) (hd : 0 < d) (hmax : d ≤ dmax) (heps : 0 < eps) :
    dist (WithLp.toLp 2
        (fun k => (normalizeNoPEFromEmbeddings W emb a k0 n i dmax j last eps x k : ℝ)) :
        EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun k => (x k : ℝ)))) ≤
      (noPEBudget (rowPrecision a k0 n i) (modelEvalConstant W eps (noPERadius emb))
        (modelFactors W eps (noPERadius emb) j) : ℝ) :=
  normalizeMatrixNoPE_error W (noPERadius emb) a k0 n i dmax j last eps x hd hmax heps
    (fun j => (show (0 : ℚ) ≤ (d : ℚ) + 1 by positivity).trans (normalizedRadius_le_noPERadius emb j))

/-- The same construction uses the input radii at the current row for
geometric PE. The radius schedule is a model input. -/
def normalizeMatrixPE (W : Fin L → LayerWeights d) (R : ℕ → Fin L → ℚ)
    (a k0 n i dmax : ℕ) (j : Fin L) (last : Bool) (eps : ℚ) (x : Fin d → ℚ) : Fin d → ℚ :=
  normalizePERow a k0 n i dmax (fun k => modelEvalConstant W eps (R k))
    (fun k => modelFactors W eps (R k)) j last eps (centeredBound x) x

theorem normalizeMatrixPE_error (W : Fin L → LayerWeights d) (R : ℕ → Fin L → ℚ)
    (a k0 n i dmax : ℕ) (j : Fin L) (last : Bool) (eps : ℚ) (x : Fin d → ℚ)
    (hd : 0 < d) (hmax : d ≤ dmax) (heps : 0 < eps) (hR : ∀ j, 0 ≤ R i j) :
    dist (WithLp.toLp 2 (fun k => (normalizeMatrixPE W R a k0 n i dmax j last eps x k : ℝ)) :
        EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun k => (x k : ℝ)))) ≤
      (peBudget (rowPrecision a k0 n i) (modelEvalConstant W eps (R i)) (modelFactors W eps (R i) j) : ℝ) :=
  normalizePERow_error a k0 n i dmax _ _ j last eps _ x hd hmax heps
    (zero_lt_one.trans_le (modelEvalConstant_ge_one W eps (R i)))
    (modelFactors_pos W eps (R i) heps.le hR) (centeredNorm_le_centeredBound x)

private def exampleHead : HeadWeights 2 :=
  ⟨1, 1, Matrix.of (fun _ _ => 1), Matrix.of (fun _ _ => 1),
    Matrix.of (fun _ _ => 1), 0, 0, 0⟩

private def exampleLayer : LayerWeights 2 :=
  ⟨1, fun _ => exampleHead, 1, Matrix.of (fun _ _ => 1), 0, 0⟩

private def exampleModel : Fin 2 → LayerWeights 2 := fun _ => exampleLayer

#guard modelFactors exampleModel 1 (fun _ => 2) 1 = 88
#guard modelEvalConstant exampleModel 1 (fun _ => 2) = 366
#guard normalizeNoPEFromEmbeddings exampleModel (fun _ : Fin 1 => ![1, -1])
  1 1 0 1 2 1 true 3 (![1,-1]) 1 = -(1/2)
#guard normalizeMatrixPE exampleModel (fun i _ => (i : ℚ) + 2)
  1 1 0 2 2 1 true 3 (![1,-1]) 1 = -(1/2)

#print axioms HeadWeights.bounds_nonneg
#print axioms LayerWeights.analyticBudget_fits
#print axioms LayerWeights.analyticA_le_factorA
#print axioms LayerWeights.analyticM_le_factorM
#print axioms LayerWeights.factorA_nonneg
#print axioms LayerWeights.factorM_ge_three
#print axioms modelEvalConstant_ge_one
#print axioms modelEvalConstant_eq_of_after_first
#print axioms rawNorm_le_noPERadius
#print axioms model_record_error
#print axioms storedNorm_le_noPERadius
#print axioms normalizeNoPEFromEmbeddings_error
#print axioms normalizeMatrixNoPE_error
#print axioms normalizeMatrixPE_error

end CoconutDecember.I4
