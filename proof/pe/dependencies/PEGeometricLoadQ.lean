import PEEOSReferenceLoad
import ProjectionRadii

/-! Numerical B.7 and B.21 in the first PE block. Both J.5
normalizations in this block use its work grid. -/

namespace CoconutDecember.PEGeometricLoadQ

open PEEOSReferenceLoad

abbrev QV (d : ℕ) := Fin d → ℚ

variable {p : ℕ}

def pairQ (v : QV p) : QV (p+p) :=
  Fin.append v fun j => -(v j)

theorem pairQ_cast (v : QV p) :
    (fun i => (pairQ v i : ℝ)) = pair (fun j => (v j : ℝ)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [pairQ, pair, Fin.append_left, Fin.append_right, Rat.cast_neg]

def unitQ (j : Fin p) : QV p := fun k => if k = j then 1 else 0

theorem unitQ_cast (j : Fin p) :
    (fun k => (unitQ j k : ℝ)) = PECleanup.unit j := by
  funext k
  by_cases h : k = j <;> simp [unitQ, PECleanup.unit, h]

def initTagQ (l : PECleanup.Layout p) (q0 init : Fin p) : QV p :=
  fun j => unitQ l.carrier j + unitQ q0 j + unitQ init j +
    (if q0 ∈ l.accepting then 1 else 0) * unitQ l.accept j

theorem initTagQ_cast (l : PECleanup.Layout p) (q0 init : Fin p) :
    (fun j => (initTagQ l q0 init j : ℝ)) = initTag l q0 init := by
  funext j
  have h (k : Fin p) := congrFun (unitQ_cast k) j
  simp only [initTagQ, initTag, Rat.cast_add, Rat.cast_mul, h]
  by_cases ha : q0 ∈ l.accepting <;> simp [ha]

def observedHalfQ (hp : 5 ≤ p) (uN uB : ℚ) : QV p :=
  fun j => (if j = obsNSlot hp then uN else 0) + (if j = obsBSlot hp then uB else 0)

theorem observedHalfQ_cast (hp : 5 ≤ p) (uN uB : ℚ) :
    (fun j => (observedHalfQ hp uN uB j : ℝ)) =
      PEBirthRange.observations (obsNSlot hp) (obsBSlot hp) (uN : ℝ) (uB : ℝ) := by
  funext j
  simp only [observedHalfQ, PEBirthRange.observations, Rat.cast_add]
  split_ifs <;> simp

/-- B.7's residual addition uses the incoming full physical row with
its already-added PE offset. The two observations have opposite signs. -/
def attentionResidualQ (hp : 5 ≤ p) (z : QV (p+p)) (uN uB : ℚ) : QV (p+p) :=
  fun j => z j + pairQ (observedHalfQ hp uN uB) j

theorem attentionResidualQ_cast (hp : 5 ≤ p) (z : QV (p+p)) (uN uB : ℚ) :
    (fun j => (attentionResidualQ hp z uN uB j : ℝ)) = fun j =>
      (z j : ℝ) + pair (PEBirthRange.observations (obsNSlot hp) (obsBSlot hp)
        (uN : ℝ) (uB : ℝ)) j := by
  funext j
  simp only [attentionResidualQ, Rat.cast_add]
  rw [congrFun (pairQ_cast _) j, observedHalfQ_cast]

def gateQ (x e : ℚ) : ℚ := max 0 x - max 0 (x-e)

theorem gateQ_cast (x e : ℚ) : (gateQ x e : ℝ) = PEBirthRange.eosGate x e := by
  simp only [gateQ, PEBirthRange.eosGate, Rat.cast_sub, Rat.cast_max, Rat.cast_zero]

def loadHalfQ (hp : 5 ≤ p) (m : ℚ) (t0 rs v : QV p) : QV p :=
  fun j => (if transient j then 0 else v j) +
    gateQ (v (obsBSlot hp)) (v (eosSlot hp)) * t0 j +
    m * gateQ (v (obsNSlot hp)) (v (eosSlot hp)) * rs j

theorem loadHalfQ_cast (hp : 5 ≤ p) (m : ℚ) (t0 rs v : QV p) :
    (fun j => (loadHalfQ hp m t0 rs v j : ℝ)) =
      A7.logical (loadA p) (loadC hp)
        (loadD (m : ℝ) (fun j => (t0 j : ℝ)) (fun j => (rs j : ℝ)))
        (fun j => (v j : ℝ)) := by
  rw [B19_matrix]
  funext j
  cases h : transient j <;>
    simp [loadHalfQ, PEBirthRange.initialMap, h, gateQ_cast]

def positiveQ (z : QV (p+p)) : QV p := fun j => z (Fin.castAdd p j)

/-- Algebraically reduced B.21. The term (z-P(v)) retains the
coordinatewise rounding discrepancy, with v the positive half. -/
def loadResidualQ (hp : 5 ≤ p) (K m : ℚ) (t0 rs : QV p) (z : QV (p+p)) : QV (p+p) :=
  let v := positiveQ z
  let pairedInput := pairQ v
  let pairedOutput := pairQ (loadHalfQ hp m t0 rs v)
  fun j => z j - pairedInput j + K * pairedOutput j

/-- For every independently rounded physical input, the executable
rational residual agrees with the displayed B.21 matrix FFN. -/
theorem loadResidualQ_cast (hp : 5 ≤ p) (K m : ℚ) (t0 rs : QV p) (z : QV (p+p)) :
    (fun j => (loadResidualQ hp K m t0 rs z j : ℝ)) =
      loadResidual hp (K : ℝ) (m : ℝ) (fun j => (t0 j : ℝ)) (fun j => (rs j : ℝ))
        (fun j => (z j : ℝ)) := by
  rw [B21_physical, positiveSide_apply]
  funext j
  simp only [loadResidualQ, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
    Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
  rw [congrFun (pairQ_cast (positiveQ z)) j,
    congrFun (pairQ_cast (loadHalfQ hp m t0 rs (positiveQ z))) j, loadHalfQ_cast]
  rfl

/-- The actual centered bound of this residual is computed before
J.4 bisection. This is the J.5 work-grid normalization. -/
def workNormalizeQ {d ℓ : ℕ} (a k0 n i dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (layer : Fin ℓ) (eps : ℚ) (x : QV d) : QV d :=
  J5.normalizePERow a k0 n i dmax C M layer false eps (I4.centeredBound x) x

theorem workNormalizeQ_error {d ℓ : ℕ} (a k0 n i dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (layer : Fin ℓ) (eps : ℚ) (x : QV d)
    (hd : 0 < d) (hmax : d ≤ dmax) (heps : 0 < eps)
    (hC : 0 < C i) (hM : ∀ l, 0 < M i l) :
    dist (WithLp.toLp 2 (fun k => (workNormalizeQ a k0 n i dmax C M layer eps x k : ℝ)) :
        EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (PldrLlm.lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun k => (x k : ℝ)))) ≤
      (J5.peBudget (J5.rowPrecision a k0 n i) (C i) (M i layer) : ℝ) :=
  J5.normalizePERow_error a k0 n i dmax C M layer false eps (I4.centeredBound x) x
    hd hmax heps hC hM (I4.centeredNorm_le_centeredBound x)

/-- First PE block after the current head has been read. The second
normalization in this block is still internal to the row. -/
def readBlockFromHeadQ {ℓ : ℕ} (hp : 5 ≤ p) (a k0 n i dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (layer : Fin ℓ) (eps K m : ℚ)
    (t0 rs : QV p) (z : QV (p+p)) (uN uB : ℚ) : QV (p+p) :=
  let z₁ := attentionResidualQ hp z uN uB
  let x₁ := workNormalizeQ a k0 n i dmax C M layer eps z₁
  let z₂ := loadResidualQ hp K m t0 rs x₁
  workNormalizeQ a k0 n i dmax C M layer eps z₂

/-- Second normalization's local budget against the exact B.21 residual
at the actual first normalized vector. -/
theorem readBlockFromHeadQ_second_error {ℓ : ℕ} (hp : 5 ≤ p) (a k0 n i dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (layer : Fin ℓ) (eps K m : ℚ)
    (t0 rs : QV p) (z : QV (p+p)) (uN uB : ℚ)
    (hmax : p+p ≤ dmax) (heps : 0 < eps) (hC : 0 < C i) (hM : ∀ l, 0 < M i l) :
    let x₁ := workNormalizeQ a k0 n i dmax C M layer eps (attentionResidualQ hp z uN uB)
    dist (WithLp.toLp 2 (fun k => (readBlockFromHeadQ hp a k0 n i dmax C M layer
        eps K m t0 rs z uN uB k : ℝ)) : EuclideanSpace ℝ (Fin (p+p)))
      (WithLp.toLp 2 (PldrLlm.lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0)
        (loadResidual hp (K : ℝ) (m : ℝ) (fun j => (t0 j : ℝ)) (fun j => (rs j : ℝ))
          (fun k => (x₁ k : ℝ))))) ≤
      (J5.peBudget (J5.rowPrecision a k0 n i) (C i) (M i layer) : ℝ) := by
  dsimp only
  rw [← loadResidualQ_cast]
  exact workNormalizeQ_error a k0 n i dmax C M layer eps _ (by omega) hmax heps hC hM

-- Independently rounded halves can leave a nonzero negative transient slot.
#guard loadResidualQ (p := 5) (by decide) 2 3 (fun _ => 0) (fun _ => 0)
  (Fin.append (unitQ 0) (fun _ => 0)) 5 = 1

private def eosInputWithShift : QV 16 :=
  fun j => pairQ (unitQ (0 : Fin 8)) j + 4/3

-- Exercise the first block's complete rational path at an EOS input.
#guard 0 < readBlockFromHeadQ (by decide) 1 2 1 3 16
  (fun _ => 1) (fun _ _ => 1) (0 : Fin 1) 1 2 3
  (unitQ (5 : Fin 8)) (unitQ (7 : Fin 8)) eosInputWithShift (1/4) 1 5
#guard 0 < readBlockFromHeadQ (by decide) 1 2 1 3 16
  (fun _ => 1) (fun _ _ => 1) (0 : Fin 1) 1 2 3
  (unitQ (5 : Fin 8)) (unitQ (7 : Fin 8)) eosInputWithShift (1/4) 1 7

#print axioms initTagQ_cast
#print axioms attentionResidualQ_cast
#print axioms loadResidualQ_cast
#print axioms workNormalizeQ_error
#print axioms readBlockFromHeadQ_second_error

end CoconutDecember.PEGeometricLoadQ
