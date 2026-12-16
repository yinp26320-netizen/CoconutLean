import LayerTail
import PEGeometricLoadQ
import PEGeometricNumeric

/-! B.4–B.7 and B.21 as the rational matrices of the common layer
evaluator. The FFN uses the positive half, as in B.21. -/
namespace CoconutDecember.PEFirstLayerWeights

open I4 I10 Matrix PEEOSReferenceLoad PEGeometricLoadQ
open scoped BigOperators

variable {p : ℕ}

def loadIndex (p : ℕ) : Fin (p+(p+4)) ≃ LoadHidden p :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)

def positiveSideQ (p : ℕ) : Matrix (Fin p) (Fin (p+p)) ℚ :=
  Matrix.of fun j => Fin.append (unitQ j) (fun _ => 0)

def loadCQ (hp : 5 ≤ p) : Matrix (Fin 4) (Fin p) ℚ :=
  ![unitQ (obsBSlot hp), unitQ (obsBSlot hp) - unitQ (eosSlot hp),
    unitQ (obsNSlot hp), unitQ (obsNSlot hp) - unitQ (eosSlot hp)]

def loadDQ (m : ℚ) (t0 rs : Fin p → ℚ) : Matrix (Fin p) (Fin 4) ℚ :=
  fun j => ![t0 j, -t0 j, m * rs j, -(m * rs j)]

def loadAQ (p : ℕ) : Matrix (Fin p) (Fin p) ℚ :=
  fun j k => if transient j then 0 else unitQ j k

def pairMatrixQ (p : ℕ) : Matrix (Fin (p+p)) (Fin p) ℚ :=
  Matrix.of fun i j => pairQ (unitQ j) i

def loadW1Q (hp : 5 ≤ p) : Matrix (LoadHidden p) (Fin (p+p)) ℚ :=
  fromRows (positiveSideQ p)
    (fromRows (-positiveSideQ p) (loadCQ hp * positiveSideQ p))

def loadW2Q (K m : ℚ) (t0 rs : Fin p → ℚ) : Matrix (Fin (p+p)) (LoadHidden p) ℚ :=
  let P := pairMatrixQ p
  let L := K • (P * loadAQ p) - P
  fromCols L (fromCols (-L) (K • (P * loadDQ m t0 rs)))

/-- Paper's second attention head has the same width and all Q/K/V
coefficients and biases zero. -/
def inactiveHead (p : ℕ) : HeadWeights (p+p) :=
  ⟨p, p, 0, 0, 0, 0, 0, 0⟩

def heads (hp : 5 ≤ p) (r : ℕ) : Fin 2 → HeadWeights (p+p) :=
  fun a => Fin.cases (PEGeometricNumeric.weights (by omega : 3 ≤ p) r)
    (fun _ => inactiveHead p) a

/-- T and -T on head 1, and zero on head 2, in the evaluator's
head-major coordinate system. -/
def outputColumn (hp : 5 ≤ p) (j : Fin p) : Fin (p+p) → ℚ :=
  if j = PEGeometricNumeric.digitLane (by omega : 3 ≤ p) then pairQ (unitQ (obsNSlot hp))
  else if j = PEGeometricNumeric.bosLane (by omega : 3 ≤ p) then pairQ (unitQ (obsBSlot hp))
  else 0

def headColumn (hp : 5 ≤ p) (r : ℕ)
    (a : Fin 2) : Fin ((heads hp r a).valueDim) → Fin (p+p) → ℚ :=
  Fin.cases (motive := fun a => Fin ((heads hp r a).valueDim) → Fin (p+p) → ℚ)
    (outputColumn hp) (fun _ _ => 0) a

def weights (hp : 5 ≤ p) (r : ℕ) (K m : ℚ)
    (t0 rs : Fin p → ℚ) : LayerWeights (p+p) where
  headCount := 2
  heads := heads hp r
  ffnDim := p+(p+4)
  WO := fun i j =>
    let c := (finSigmaFinEquiv (n := fun a => (heads hp r a).valueDim)).symm j
    headColumn hp r c.1 c.2 i
  W1 := fun i j => loadW1Q hp (loadIndex p i) j
  W2 := fun i j => loadW2Q K m t0 rs i (loadIndex p j)

private theorem cast_positiveSideQ (i : Fin p) (j : Fin (p+p)) :
    (positiveSideQ p i j : ℝ) = positiveSide p i j := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simpa only [positiveSideQ, positiveSide, Matrix.of_apply, Fin.append_left] using
      congrFun (unitQ_cast i) k
  · simp only [positiveSideQ, positiveSide, Matrix.of_apply, Fin.append_right, Rat.cast_zero]

private theorem cast_loadCQ (hp : 5 ≤ p) (i : Fin 4) (j : Fin p) :
    (loadCQ hp i j : ℝ) = loadC hp i j := by
  fin_cases i <;> simp [loadCQ, loadC, ← unitQ_cast]

private theorem cast_loadAQ (i j : Fin p) :
    (loadAQ p i j : ℝ) = loadA p i j := by
  by_cases hi : transient i = true <;> simp [loadAQ, loadA, hi, ← unitQ_cast]

private theorem cast_loadDQ (m : ℚ) (t0 rs : Fin p → ℚ) (i : Fin p) (j : Fin 4) :
    (loadDQ m t0 rs i j : ℝ) =
      loadD (m : ℝ) (fun k => (t0 k : ℝ)) (fun k => (rs k : ℝ)) i j := by
  fin_cases j <;> simp [loadDQ, loadD]

private theorem cast_pairMatrixQ (i : Fin (p+p)) (j : Fin p) :
    (pairMatrixQ p i j : ℝ) = A7.pmat p i j := by
  rw [show (pairMatrixQ p i j : ℝ) = (pairQ (unitQ j) i : ℝ) by rfl,
    congrFun (pairQ_cast (unitQ j)) i, unitQ_cast]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
    simp only [A7.pmat, pair, Matrix.of_apply, Fin.append_left, Fin.append_right, PECleanup.unit]
  split_ifs <;> norm_num

theorem cast_loadW1Q (hp : 5 ≤ p) (i : LoadHidden p) (j : Fin (p+p)) :
    (loadW1Q hp i j : ℝ) = loadW1 hp i j := by
  rcases i with i | (i | i) <;>
    simp [loadW1Q, loadW1, Matrix.mul_apply, cast_positiveSideQ, cast_loadCQ]

theorem cast_loadW2Q (K m : ℚ) (t0 rs : Fin p → ℚ) (i : Fin (p+p)) (j : LoadHidden p) :
    (loadW2Q K m t0 rs i j : ℝ) =
      loadW2 (K : ℝ) (m : ℝ) (fun k => (t0 k : ℝ)) (fun k => (rs k : ℝ)) i j := by
  rcases j with j | (j | j) <;>
    simp [loadW2Q, loadW2, Matrix.mul_apply, cast_pairMatrixQ, cast_loadAQ, cast_loadDQ,
      smul_eq_mul]

theorem exactFfnResidual_eq (hp : 5 ≤ p) (r : ℕ) (K m : ℚ)
    (t0 rs : Fin p → ℚ) (x : EuclideanSpace ℝ (Fin (p+p))) :
    exactFfnResidual (weights hp r K m t0 rs) (LayerBiases.zero _) x =
      WithLp.toLp 2 (loadResidual hp (K : ℝ) (m : ℝ) (fun j => (t0 j : ℝ))
        (fun j => (rs j : ℝ)) (WithLp.ofLp x)) := by
  ext i
  change (WithLp.ofLp x) i + ((∑ j, (loadW2Q K m t0 rs i (loadIndex p j) : ℝ) *
      max ((∑ k, (loadW1Q hp (loadIndex p j) k : ℝ) * (WithLp.ofLp x) k) + (0:ℚ)) 0)
      + (0:ℚ)) = _
  simp only [Rat.cast_zero, add_zero, cast_loadW1Q, cast_loadW2Q]
  let f (j : LoadHidden p) := loadW2 (K : ℝ) (m : ℝ) (fun k => (t0 k : ℝ))
    (fun k => (rs k : ℝ)) i j * max (∑ k, loadW1 hp j k * (WithLp.ofLp x) k) 0
  change (WithLp.ofLp x) i + (∑ j, f (loadIndex p j)) = (WithLp.ofLp x) i + ∑ j, f j
  rw [(loadIndex p).sum_comp f]

theorem ffnResidual_eq (hp : 5 ≤ p) (r : ℕ) (K m : ℚ)
    (t0 rs : Fin p → ℚ) (x : Fin (p+p) → ℚ) :
    ffnResidual (weights hp r K m t0 rs) (LayerBiases.zero _) x =
      loadResidualQ hp K m t0 rs x := by
  have h := (realVector_ffnResidual _ _ x).trans (exactFfnResidual_eq hp r K m t0 rs (realVector x))
  change _ = WithLp.toLp 2 (loadResidual hp (K : ℝ) (m : ℝ) (fun j => (t0 j : ℝ))
    (fun j => (rs j : ℝ)) (fun j => (x j : ℝ))) at h
  rw [← loadResidualQ_cast] at h
  funext i
  exact Rat.cast_injective (congrArg (fun v : EuclideanSpace ℝ (Fin (p+p)) => v i) h)

#print axioms cast_loadW1Q
#print axioms cast_loadW2Q
#print axioms exactFfnResidual_eq
#print axioms ffnResidual_eq

end CoconutDecember.PEFirstLayerWeights
