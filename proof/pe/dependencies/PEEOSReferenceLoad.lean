import PEGeometricReference
import PECleanup
import Mathlib.Tactic.FinCases

/-! B.16–B.24 p.48–50. Realization of B.19 and the two exact
positive-epsilon normalizations of the reference EOS read block. -/
namespace CoconutDecember.PEEOSReferenceLoad
open A7 PECleanup PEBirthRange Matrix PldrLlm
open scoped BigOperators
noncomputable section

variable {p : ℕ}

/-- B.1's zero-based raw positions. BOS and digit are cleared with them. -/
def eosSlot (hp : 5 ≤ p) : Fin p := ⟨0, by omega⟩
def obsNSlot (hp : 5 ≤ p) : Fin p := ⟨3, by omega⟩
def obsBSlot (hp : 5 ≤ p) : Fin p := ⟨4, by omega⟩
def transient (i : Fin p) : Bool := decide (i.val < 5)

def eosHalf (hp : 5 ≤ p) (uN uB : ℝ) : V p :=
  fun i => unit (eosSlot hp) i + observations (obsNSlot hp) (obsBSlot hp) uN uB i

theorem eosHalf_slots (hp : 5 ≤ p) (uN uB : ℝ) :
    eosHalf hp uN uB (eosSlot hp) = 1 ∧
    eosHalf hp uN uB (obsNSlot hp) = uN ∧
    eosHalf hp uN uB (obsBSlot hp) = uB := by
  simp [eosHalf, unit, observations, eosSlot, obsNSlot, obsBSlot]

theorem eosHalf_outside (hp : 5 ≤ p) (uN uB : ℝ) (i : Fin p)
    (hi : transient i = false) : eosHalf hp uN uB i = 0 := by
  have hn : ¬ i.val < 5 := by simpa [transient] using hi
  have h0 : i ≠ eosSlot hp := by intro h; subst i; exact hn (by norm_num [eosSlot])
  have h3 : i ≠ obsNSlot hp := by intro h; subst i; exact hn (by norm_num [obsNSlot])
  have h4 : i ≠ obsBSlot hp := by intro h; subst i; exact hn (by norm_num [obsBSlot])
  simp [eosHalf, unit, observations, h0, h3, h4]

/-- B.19 Π and its four ReLU nodes (B.20). -/
def loadA (p : ℕ) : M p p := fun j k => if transient j then 0 else unit j k
def loadC (hp : 5 ≤ p) : M 4 p :=
  ![unit (obsBSlot hp), unit (obsBSlot hp) - unit (eosSlot hp),
    unit (obsNSlot hp), unit (obsNSlot hp) - unit (eosSlot hp)]
def loadD (m : ℝ) (t0 rs : V p) : M p 4 :=
  fun j => ![t0 j, -t0 j, m * rs j, -(m * rs j)]

/-- B.21 reads the positive half rather than the A.7 half difference. -/
def positiveSide (p : ℕ) : M p (p+p) :=
  of fun j => Fin.append (unit j) (fun _ => 0)

theorem positiveSide_pair (v : V p) : positiveSide p *ᵥ pair v = v := by
  funext j
  simp only [Matrix.mulVec, dotProduct, positiveSide, of_apply, Fin.sum_univ_add,
    pair, Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero,
    add_zero, unit_dot]

theorem positiveSide_apply (z : V (p+p)) :
    positiveSide p *ᵥ z = fun j => z (Fin.castAdd p j) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, positiveSide, of_apply, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero,
    add_zero, unit_dot]

abbrev LoadHidden (p : ℕ) := Fin p ⊕ (Fin p ⊕ Fin 4)

def loadW1 (hp : 5 ≤ p) : Matrix (LoadHidden p) (Fin (p+p)) ℝ :=
  fromRows (positiveSide p)
    (fromRows (-positiveSide p) (loadC hp * positiveSide p))

def loadW2 (K m : ℝ) (t0 rs : V p) : Matrix (Fin (p+p)) (LoadHidden p) ℝ :=
  let L := K • (pmat p * loadA p) - pmat p
  fromCols L (fromCols (-L) (K • (pmat p * loadD m t0 rs)))

def loadResidual (hp : 5 ≤ p) (K m : ℝ) (t0 rs : V p) (z : V (p+p)) : V (p+p) :=
  z + loadW2 K m t0 rs *ᵥ rho (loadW1 hp *ᵥ z)

private theorem rho_append {ι ϕ : Type} (x : ι → ℝ) (y : ϕ → ℝ) :
    rho (Sum.elim x y) = Sum.elim (rho x) (rho y) := by
  funext i
  cases i <;> rfl

/-- The B.21 FFN leaves the discrepancy from physical pairing in the
residual. Its numerical caller can have independently rounded halves. -/
theorem B21_physical (hp : 5 ≤ p) (K m : ℝ) (t0 rs : V p) (z : V (p+p)) :
    let v := positiveSide p *ᵥ z
    loadResidual hp K m t0 rs z =
      z - pair v + K • pair (logical (loadA p) (loadC hp) (loadD m t0 rs) v) := by
  let L := K • (pmat p * loadA p) - pmat p
  change z + fromCols L (fromCols (-L) (K • (pmat p * loadD m t0 rs))) *ᵥ
    rho (loadW1 hp *ᵥ z) = _
  simp only [loadW1, fromRows_mulVec, neg_mulVec, ← mulVec_mulVec,
    rho_append, fromCols_mulVec_sumElim]
  rw [← add_assoc (L *ᵥ _) _ _, ← sub_eq_add_neg, mulVec_sub_relu]
  simp only [L, sub_mulVec, smul_mulVec, ← mulVec_mulVec, ← pmat_mulVec, logical,
    mulVec_add, smul_add]
  abel

/-- On the paired reference input the original B.21 columns give B.22. -/
theorem B22_physical (hp : 5 ≤ p) (K m : ℝ) (t0 rs v : V p) :
    loadResidual hp K m t0 rs (pair v) =
      K • pair (logical (loadA p) (loadC hp) (loadD m t0 rs) v) := by
  simp only [B21_physical, positiveSide_pair, sub_self, zero_add]

theorem B21_eq_shared_on_pair (hp : 5 ≤ p) (K m : ℝ) (t0 rs v : V p) :
    loadResidual hp K m t0 rs (pair v) =
      physicalResidual (loadA p) (loadC hp) (loadD m t0 rs) K (pair v) := by
  rw [B22_physical, residual_exact]
  have h : halfDiff (pair v) = v := by
    funext i
    simp only [halfDiff, pair, Fin.append_left, Fin.append_right]
    ring
  rw [h]

theorem loadA_apply (v : V p) (j : Fin p) :
    (loadA p *ᵥ v) j = if transient j then 0 else v j := by
  cases h : transient j <;> simp [loadA, Matrix.mulVec, dotProduct, h, unit_dot]

theorem loadC_apply (hp : 5 ≤ p) (v : V p) :
    loadC hp *ᵥ v =
      ![v (obsBSlot hp), v (obsBSlot hp) - v (eosSlot hp),
        v (obsNSlot hp), v (obsNSlot hp) - v (eosSlot hp)] := by
  funext j
  fin_cases j <;>
    simp [loadC, Matrix.mulVec, dotProduct, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib, unit_dot]

/-- B.20 evaluated on the logical half. The physical realization below
uses the shared A.7 residual wrapper around these three matrices. -/
theorem B19_matrix (hp : 5 ≤ p) (m : ℝ) (t0 rs v : V p) :
    logical (loadA p) (loadC hp) (loadD m t0 rs) v =
      initialMap transient v t0 rs (v (obsNSlot hp)) (v (obsBSlot hp)) (v (eosSlot hp)) m := by
  funext j
  change (loadA p *ᵥ v) j + (loadD m t0 rs *ᵥ rho (loadC hp *ᵥ v)) j = _
  rw [loadA_apply, loadC_apply]
  simp only [loadD, Matrix.mulVec, dotProduct, rho, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero,
    initialMap, eosGate]
  rw [max_comm 0, max_comm 0, max_comm 0, max_comm 0]
  ring

/-- B.14 implies the EOS logical state before the common scale.
The ratio S is supplied by the geometric-head theorem. -/
def initialState (t0 rs : V p) (S : ℝ) : V p := t0 + S • rs

theorem B19_logical_eos (hp : 5 ≤ p) (m uN uB S : ℝ) (t0 rs : V p)
    (hN : 0 ≤ uN ∧ uN ≤ 1) (hB : 0 < uB ∧ uB ≤ 1)
    (hS : m*uN/uB = S) :
    logical (loadA p) (loadC hp) (loadD m t0 rs) (eosHalf hp uN uB) =
      uB • initialState t0 rs S := by
  obtain ⟨h0,h3,h4⟩ := eosHalf_slots hp uN uB
  rw [B19_matrix, h0, h3, h4]
  have hs := (div_eq_iff hB.1.ne').mp hS
  funext j
  rw [eos_B19 transient _ _ _ _ _ _ _ (eosHalf_outside hp uN uB) hN.1 hN.2 hB.1.le hB.2]
  simp only [initialState, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [hs]
  ring

def initTag (l : Layout p) (q0 init : Fin p) : V p :=
  fun j => unit l.carrier j + unit q0 j + unit init j +
    (if q0 ∈ l.accepting then 1 else 0) * unit l.accept j

/-- The paired reference attention residual has the native common shift.
After the first LayerNorm the original B.21 FFN acts on the paired row
by B.22. -/
def readBlock (hp : 5 ≤ p) (l : Layout p) (q0 init : Fin p)
    (eps K m shift uN uB : ℝ) : V (p+p) :=
  lnEps eps (fun _ => 1) (fun _ => 0)
    (loadResidual hp K m (initTag l q0 init) (unit l.rightStack)
      (lnEps eps (fun _ => 1) (fun _ => 0) (fun i => pair (eosHalf hp uN uB) i + shift)))

theorem B24_reference_load (hp : 5 ≤ p) (l : Layout p) (q0 init : Fin p)
    (eps K m shift uN uB S : ℝ) (heps : 0 < eps) (hK : 0 < K)
    (hN : 0 ≤ uN ∧ uN ≤ 1) (hB : 0 < uB ∧ uB ≤ 1)
    (hS : m*uN/uB = S) :
    let w := initialState (initTag l q0 init) (unit l.rightStack) S
    let lambdaN := scale eps 1 1 (halfMoment (eosHalf hp uN uB))
    let κ := scale eps 1 (lambdaN * K * uB) (halfMoment w)
    readBlock hp l q0 init eps K m shift uN uB = κ • pair w ∧ 0 < κ := by
  have : NeZero p := ⟨by omega⟩
  let v := eosHalf hp uN uB
  let w := initialState (initTag l q0 init) (unit l.rightStack) S
  let lambdaN := scale eps 1 1 (halfMoment v)
  have hn (x : V p) : 0 ≤ halfMoment x := by unfold halfMoment; positivity
  have hLambda : 0 < lambdaN := by
    dsimp [lambdaN, scale]
    exact mul_pos zero_lt_one (div_pos zero_lt_one (Real.sqrt_pos.2
      (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (hn v)) heps)))
  have hκ : 0 < scale eps 1 (lambdaN * K * uB) (halfMoment w) := by
    unfold scale
    exact mul_pos zero_lt_one (div_pos (mul_pos (mul_pos hLambda hK) hB.1)
      (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos
        (mul_nonneg (sq_nonneg _) (hn w)) heps)))
  refine ⟨?_, hκ⟩
  unfold readBlock
  have hLN : lnEps eps (fun _ => 1) (fun _ => 0) (fun i => pair v i + shift) =
      lambdaN • pair v := by
    funext i
    simpa only [one_mul, lambdaN, Pi.smul_apply, smul_eq_mul] using
      congrFun (paired_layerNorm_shift v eps 1 1 shift) i
  have hpair : lambdaN • pair v = pair (lambdaN • v) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Pi.smul_apply, smul_eq_mul, pair, Fin.append_left, Fin.append_right, mul_neg]
  change lnEps eps (fun _ => 1) (fun _ => 0)
      (loadResidual hp K m (initTag l q0 init) (unit l.rightStack)
        (lnEps eps (fun _ => 1) (fun _ => 0) (fun i => pair v i + shift))) = _
  rw [hLN, hpair, B22_physical, logical_nonneg_smul _ _ _ v lambdaN hLambda.le,
    B19_logical_eos hp m uN uB S _ _ hN hB hS]
  have hpaired : K • pair (lambdaN • uB • w) = (lambdaN * K * uB) • pair w := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Pi.smul_apply, smul_eq_mul, pair, Fin.append_left, Fin.append_right] <;> ring
  rw [hpaired]
  exact paired_layerNorm w eps 1 (lambdaN * K * uB)

/-- B.8–B.24, from the actual projected geometric prompt read through
the first block at EOS. No abstract BOS or digit observation is supplied. -/
theorem prompt_reference_load {n : ℕ} (hp : 5 ≤ p) (l : Layout p)
    (q0 init : Fin p) (w : Fin n → Bool) (m B eps K : ℝ)
    (hm : 2 ≤ m) (hB : 1 < B) (heps : 0 < eps) (hK : 0 < K) :
    let u := PEGeometricReference.observations m B w
    let S := PEGeometricReference.stackEncoding B w
    let state := initialState (initTag l q0 init) (unit l.rightStack) S
    let lambdaN := scale eps 1 1 (halfMoment (eosHalf hp u.1 u.2))
    let κ := scale eps 1 (lambdaN * K * u.2) (halfMoment state)
    readBlock hp l q0 init eps K m (PEGeometricReference.offset B (n+1)) u.1 u.2 =
      κ • pair state ∧ 0 < κ := by
  obtain ⟨huN, huN', _, huB', hS⟩ :=
    PEGeometricReference.eos_observation_bounds m B hm hB w
  have huB := PEGeometricReference.eos_anchor_pos m B (zero_lt_one.trans hB) w
  exact B24_reference_load hp l q0 init eps K m _ _ _ _ heps hK
    ⟨huN, huN'⟩ ⟨huB,huB'⟩ hS

#print axioms B19_matrix
#print axioms B21_physical
#print axioms B22_physical
#print axioms B21_eq_shared_on_pair
#print axioms B19_logical_eos
#print axioms B24_reference_load
#print axioms prompt_reference_load

end
end CoconutDecember.PEEOSReferenceLoad
