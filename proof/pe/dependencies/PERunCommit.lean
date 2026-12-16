import PETargetCommit

/-! The same A.2/A.7/B.2 commit matrices used at EOS implement the
selected RUN branch. Every inactive branch uses its actual affine
candidate with the fixed gate bound. -/

namespace CoconutDecember.PERunCommit

open Matrix A7 PECleanup PEEOSPhase PETargetCommit
open scoped BigOperators

noncomputable section

variable {p s : ℕ}

private def featureIndex (s : ℕ) : Fin s × Fin 5 ≃ Fin (s*5) :=
  finProdFinEquiv

private theorem featureInput (l : Layout p) (B G : ℚ) (blank : ℕ)
    (rules : Fin s → Rule p) (v : V p) (t : Fin s) (i : Fin 5) :
    (realMatrix (commitC l B G blank rules) *ᵥ v) (featureIndex s (t,i)) =
      ![stackDifference l (B : ℝ) blank (rules t) v false +
          (G : ℝ) * (v (rules t).selector - v l.carrier),
        -stackDifference l (B : ℝ) blank (rules t) v false +
          (G : ℝ) * (v (rules t).selector - v l.carrier),
        stackDifference l (B : ℝ) blank (rules t) v true +
          (G : ℝ) * (v (rules t).selector - v l.carrier),
        -stackDifference l (B : ℝ) blank (rules t) v true +
          (G : ℝ) * (v (rules t).selector - v l.carrier), v (rules t).selector] i := by
  have hrow : commitC l B G blank rules (featureIndex s (t,i)) =
      featureRow l B G blank (rules t) i := by simp [commitC, featureIndex]
  change ((fun k => (commitC l B G blank rules (featureIndex s (t,i)) k : ℝ)) ⬝ᵥ v) = _
  rw [hrow]
  exact featureRow_eval l B G blank _ i v

private theorem outputCoefficient (l : Layout p) (rules : Fin s → Rule p) (j : Fin p)
    (t : Fin s) (i : Fin 5) :
    (realMatrix (commitD l rules)) j (featureIndex s (t,i)) =
      ![unit l.leftStack j, -unit l.leftStack j, unit l.rightStack j, -unit l.rightStack j,
        (controlAcceptIncrement l (rules t) j : ℝ)] i := by
  have hd : commitD l rules j (featureIndex s (t,i)) =
      ![PEGeometricLoadQ.unitQ l.leftStack j, -(PEGeometricLoadQ.unitQ l.leftStack j),
        PEGeometricLoadQ.unitQ l.rightStack j, -(PEGeometricLoadQ.unitQ l.rightStack j),
        controlAcceptIncrement l (rules t) j] i := by simp [commitD, featureIndex]
  have hu (k : Fin p) : (PEGeometricLoadQ.unitQ k j : ℝ) = unit k j :=
    congrFun (PEGeometricLoadQ.unitQ_cast k) j
  change (commitD l rules j (featureIndex s (t,i)) : ℝ) = _
  rw [hd]
  fin_cases i <;> simp [hu]

private theorem relu_pair (x : ℝ) : max x 0 - max (-x) 0 = x :=
  congrFun (rho_sub_rho_neg (fun _ : Unit => x)) ()

/-- The full A/C/D output for a one-hot selector at common scale. -/
theorem logical_of_selected (l : Layout p) (init : Fin p) (B G : ℚ)
    (blank : ℕ) (rules : Fin s → Rule p) (active : Fin s) (v : V p)
    (hh : 0 ≤ v l.carrier)
    (hsel : v (rules active).selector = v l.carrier)
    (hzero : ∀ t, t ≠ active → v (rules t).selector = 0)
    (hbound : ∀ t side,
      |stackDifference l (B : ℝ) blank (rules t) v side| ≤ (G : ℝ) * v l.carrier) :
    logical l init B G blank rules v = fun j =>
      phaseCommit l init (fun k => if persistent l k then v k else 0) j +
        (unit l.leftStack j * stackDifference l (B : ℝ) blank (rules active) v false +
         unit l.rightStack j * stackDifference l (B : ℝ) blank (rules active) v true +
         (controlAcceptIncrement l (rules active) j : ℝ) * v l.carrier) := by
  let e := featureIndex s
  let z := rho (realMatrix (commitC l B G blank rules) *ᵥ v)
  let dL := stackDifference l (B : ℝ) blank (rules active) v false
  let dR := stackDifference l (B : ℝ) blank (rules active) v true
  have hoff (t : Fin s) (ht : t ≠ active) (i : Fin 5) : z (e (t,i)) = 0 := by
    change max ((realMatrix (commitC l B G blank rules) *ᵥ v) (featureIndex s (t,i))) 0 = 0
    rw [featureInput, hzero t ht]
    apply max_eq_right
    have hL := abs_le.mp (hbound t false)
    have hR := abs_le.mp (hbound t true)
    fin_cases i <;> simp <;> linarith
  have hactive (i : Fin 5) : z (e (active,i)) =
      ![max dL 0, max (-dL) 0, max dR 0, max (-dR) 0, v l.carrier] i := by
    change max ((realMatrix (commitC l B G blank rules) *ᵥ v)
      (featureIndex s (active,i))) 0 = _
    rw [featureInput, hsel]
    dsimp only [dL, dR]
    fin_cases i <;> simp [hh]
  funext j
  let D := realMatrix (commitD l rules)
  change (realMatrix (commitA l init) *ᵥ v) j + (D *ᵥ z) j = _
  rw [commitA_eval]
  congr 1
  change (∑ i, D j i * z i) = unit l.leftStack j * dL + unit l.rightStack j * dR +
    (controlAcceptIncrement l (rules active) j : ℝ) * v l.carrier
  calc
    _ = ∑ ti : Fin s × Fin 5, D j (e ti) * z (e ti) := (e.sum_comp _).symm
    _ = ∑ t : Fin s, ∑ i : Fin 5, D j (e (t,i)) * z (e (t,i)) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ i : Fin 5, D j (e (active,i)) * z (e (active,i)) := by
      apply Finset.sum_eq_single active
      · intro t _ ht
        simp [hoff t ht]
      · simp
    _ = _ := by
      simp_rw [hactive, show ∀ i : Fin 5, D j (e (active,i)) = _ from
        fun i => outputCoefficient l rules j active i]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, neg_mul, add_zero]
      linear_combination unit l.leftStack j * relu_pair dL + unit l.rightStack j * relu_pair dR

def acceptValue (l : Layout p) (q : Fin p) : ℝ :=
  if q ∈ l.accepting then 1 else 0

/-- Canonical logical RUN vector with explicit left and right stacks. -/
def runState (l : Layout p) (q : Fin p) (left right : ℝ) : V p :=
  phaseState l q l.run right + left • unit l.leftStack

theorem runState_apply (l : Layout p) (q : Fin p) (left right : ℝ) (j : Fin p) :
    runState l q left right j =
      unit l.carrier j + unit q j + unit l.run j +
        acceptValue l q * unit l.accept j + right * unit l.rightStack j +
        left * unit l.leftStack j := by
  rfl

private theorem castControlAcceptIncrement (l : Layout p) (t : Rule p) (j : Fin p) :
    (controlAcceptIncrement l t j : ℝ) =
      unit t.nextControl j - unit t.oldControl j +
        (acceptValue l t.nextControl - acceptValue l t.oldControl) * unit l.accept j := by
  have hu (i : Fin p) : (PEGeometricLoadQ.unitQ i j : ℝ) = unit i j :=
    congrFun (PEGeometricLoadQ.unitQ_cast i) j
  simp only [controlAcceptIncrement, acceptValue, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, hu]
  split_ifs <;> norm_num

private theorem fixed_ne {l : Layout p} {init : Fin p} (ok : PhaseLayout l init)
    (i j : Fin 6) (h : i ≠ j) : fixedSlots l init i ≠ fixedSlots l init j :=
  fun eq => h (ok.fixedDistinct eq)

theorem runState_fields {l : Layout p} {init q : Fin p} (ok : PhaseLayout l init)
    (hq : q ∈ l.controls) (left right : ℝ) :
    let v := runState l q left right
    v l.carrier = 1 ∧ v l.leftStack = left ∧ v l.rightStack = right ∧
      v l.run = 1 ∧ v l.accept = acceptValue l q := by
  obtain ⟨hc, hl, hr, ha⟩ := PEEOSPhase.runState_fields ok hq right
  have hd (i j : Fin 6) (h : i ≠ j) := fixed_ne ok i j h
  have hcL : l.carrier ≠ l.leftStack := hd 0 1 (by decide)
  have hrL : l.rightStack ≠ l.leftStack := hd 2 1 (by decide)
  have haL : l.accept ≠ l.leftStack := hd 3 1 (by decide)
  have hpL : l.run ≠ l.leftStack := hd 5 1 (by decide)
  have hpC : l.run ≠ l.carrier := hd 5 0 (by decide)
  have hpR : l.run ≠ l.rightStack := hd 5 2 (by decide)
  have hpA : l.run ≠ l.accept := hd 5 3 (by decide)
  have hpCtrl : l.run ∉ l.controls := fun h => ok.controlSeparate l.run h 5 rfl
  have hpKeep : ¬ kept l l.run := by simp [kept, hpC, hpL, hpR]
  have hp := (PEEOSPhase.runState_reference ok hq right).other l.run hpKeep hpA hpCtrl
  simp only [base, if_true, one_mul, hc] at hp
  dsimp only
  constructor
  · simp [runState, hc, unit, hcL]
  constructor
  · simp [runState, hl, unit]
  constructor
  · simp [runState, hr, unit, hrL]
  constructor
  · simp [runState, hp, unit, hpL]
  · simp [runState, ha, unit, haL, acceptValue]

theorem runState_reference {l : Layout p} {init q : Fin p} (ok : PhaseLayout l init)
    (hq : q ∈ l.controls) (left right : ℝ) :
    PEEOSMargins.Reference l q (runState l q left right) := by
  obtain ⟨hc, _, _, _, _⟩ := runState_fields ok hq left right
  have h0 := PEEOSPhase.runState_reference ok hq right
  have hc0 := (PEEOSPhase.runState_fields ok hq right).1
  refine ⟨hq, by rw [hc]; norm_num, ?_, ?_⟩
  · intro j hj
    have hne : j ≠ l.leftStack := ok.controlSeparate j hj 1
    rw [hc]
    simp [runState, unit, hne, h0.control j hj, hc0]
  · intro j hk ha hj
    have hne : j ≠ l.leftStack := fun h => hk (Or.inr (Or.inl h))
    rw [hc]
    simp [runState, unit, hne, h0.other j hk ha hj, hc0]

private theorem runState_frame (l : Layout p) (init q : Fin p)
    (v : V p) (ok : PhaseLayout l init) (hq : q ∈ l.controls)
    (hc : v l.carrier = 1)
    (hctrl : ∀ j ∈ l.controls, v j = unit q j)
    (hacc : v l.accept = acceptValue l q) :
    phaseCommit l init (fun j => if persistent l j then v j else 0) =
      runState l q (v l.leftStack) (v l.rightStack) := by
  have hqC : l.carrier ≠ q := (ok.controlSeparate q hq 0).symm
  have hqL : l.leftStack ≠ q := (ok.controlSeparate q hq 1).symm
  have hqR : l.rightStack ≠ q := (ok.controlSeparate q hq 2).symm
  have hqA : l.accept ≠ q := (ok.controlSeparate q hq 3).symm
  have hqI : init ≠ q := (ok.controlSeparate q hq 4).symm
  have hqP : l.run ≠ q := (ok.controlSeparate q hq 5).symm
  have hd (i j : Fin 6) (h : i ≠ j) := fixed_ne ok i j h
  have hcP : l.carrier ≠ l.run := hd 0 5 (by decide)
  have hcA : l.carrier ≠ l.accept := hd 0 3 (by decide)
  have hcI : l.carrier ≠ init := hd 0 4 (by decide)
  have hcL : l.carrier ≠ l.leftStack := hd 0 1 (by decide)
  have hcR : l.carrier ≠ l.rightStack := hd 0 2 (by decide)
  have hlP : l.leftStack ≠ l.run := hd 1 5 (by decide)
  have hlA : l.leftStack ≠ l.accept := hd 1 3 (by decide)
  have hlI : l.leftStack ≠ init := hd 1 4 (by decide)
  have hlR : l.leftStack ≠ l.rightStack := hd 1 2 (by decide)
  have hrP : l.rightStack ≠ l.run := hd 2 5 (by decide)
  have hrA : l.rightStack ≠ l.accept := hd 2 3 (by decide)
  have hrI : l.rightStack ≠ init := hd 2 4 (by decide)
  have haP : l.accept ≠ l.run := hd 3 5 (by decide)
  have haI : l.accept ≠ init := hd 3 4 (by decide)
  have hiP : init ≠ l.run := hd 4 5 (by decide)
  funext j
  rw [runState_apply]
  by_cases hi : j = init
  · subst j
    simp [phaseCommit, unit, hcI.symm, hqI, hiP, haI.symm, hrI.symm, hlI.symm]
  by_cases hP : j = l.run
  · subst j
    simp [phaseCommit, persistent, kept, hiP.symm, hc, unit, hcP.symm, hqP, haP.symm,
      hrP.symm, hlP.symm]
  by_cases hC : j = l.carrier
  · subst j
    simp [phaseCommit, persistent, kept, hcI, hcP, hc, unit, hqC, hcA, hcR, hcL]
  by_cases hL : j = l.leftStack
  · subst j
    simp [phaseCommit, persistent, kept, hlI, hlP, unit, hcL.symm, hqL, hlA, hlR]
  by_cases hR : j = l.rightStack
  · subst j
    simp [phaseCommit, persistent, kept, hrI, hrP, unit, hcR.symm, hqR, hrA, hlR.symm]
  by_cases hA : j = l.accept
  · subst j
    simp [phaseCommit, persistent, haI, haP, hacc, unit, hcA.symm, hqA, hrA.symm, hlA.symm]
  by_cases hJ : j ∈ l.controls
  · simp [phaseCommit, persistent, hi, hP, hJ, hctrl j hJ, unit, hC, hL, hR, hA]
  · have hqj : j ≠ q := fun e => hJ (e.symm ▸ hq)
    simp [phaseCommit, persistent, kept, hi, hP, hJ, unit, hC, hL, hR, hA, hqj]

/-- If the old RUN row has its canonical machine fields and a single
branch wire is one, the actual commit returns exactly the new machine
fields. The base phase commit clears every temporary slot. -/
theorem logical_run (l : Layout p) (init : Fin p) (B : ℚ) (blank : ℕ)
    (rules : Fin s → Rule p) (active : Fin s) (v : V p) (ok : PhaseLayout l init)
    (hold : (rules active).oldControl ∈ l.controls)
    (hc : v l.carrier = 1)
    (hctrl : ∀ j ∈ l.controls, v j = unit (rules active).oldControl j)
    (hacc : v l.accept = acceptValue l (rules active).oldControl)
    (hsel : v (rules active).selector = 1)
    (hzero : ∀ t, t ≠ active → v (rules t).selector = 0)
    (hstacks : ∀ j, kept l j → |v j| ≤ 1) :
    logical l init B (gateBound l B blank rules) blank rules v =
      runState l (rules active).nextControl
        (candidate (B : ℝ) blank (rules active) (v l.carrier) (v l.leftStack) (v l.rightStack) false)
        (candidate (B : ℝ) blank (rules active) (v l.carrier) (v l.leftStack) (v l.rightStack) true) := by
  have hh : 0 ≤ v l.carrier := by rw [hc]; norm_num
  have hsel' : v (rules active).selector = v l.carrier := hsel.trans hc.symm
  have hBound (t : Fin s) (side : Bool) :
      |stackDifference l (B : ℝ) blank (rules t) v side| ≤
        (gateBound l B blank rules : ℝ) * v l.carrier :=
    stackDifference_le_gateBound l B blank rules v t side hh
      (by simpa only [hc] using hstacks)
  rw [logical_of_selected _ _ _ _ _ _ _ _ hh hsel' hzero hBound,
    runState_frame l init _ v ok hold hc hctrl hacc]
  funext j
  rw [runState_apply, runState_apply, castControlAcceptIncrement, mul_comm (unit l.leftStack j),
    mul_comm (unit l.rightStack j)]
  simp only [stackDifference, stackSlot, Bool.false_eq_true, if_false, if_true, hc, mul_one]
  ring

#print axioms logical_of_selected
#print axioms runState_apply
#print axioms runState_fields
#print axioms runState_reference
#print axioms logical_run

end

private def testLayout : Layout 12 where
  carrier := 0
  leftStack := 1
  rightStack := 2
  accept := 3
  run := 5
  controls := {6, 7}
  accepting := {7}
  accepting_sub := by simp

private def testRules : Fin 2 → Rule 12 :=
  ![⟨8, 6, 6, 3, 3, 2, .left⟩, ⟨9, 6, 7, 0, 2, 1, .right⟩]

private def testCommit (v : Fin 12 → ℚ) : Fin 12 → ℚ :=
  let G := gateBound testLayout 8 3 testRules
  commitA testLayout 4 *ᵥ v +
    commitD testLayout testRules *ᵥ (fun j => max ((commitC testLayout 8 G 3 testRules *ᵥ v) j) 0)

-- The inactive branch has mismatched stack digits and uses a different
-- motion. It must contribute zero when the second selector is active.
#guard testCommit ![1, 0, 145/512, 0, 0, 1, 1, 0, 0, 1, -11, 15] =
  (![1, 1/8, 17/64, 1, 0, 1, 0, 1, 0, 0, 0, 0] : Fin 12 → ℚ)

end CoconutDecember.PERunCommit
