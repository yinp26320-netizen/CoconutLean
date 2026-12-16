import PEEOSPhase
import PEGeometricLoadQ

/-! A.2, A.4, A.7 and B.2: concrete rational matrices for the last
target computation group. Candidate expressions use the old state and
the previously stored branch selectors. The same group commits the
machine fields, changes INIT to RUN, and clears temporary slots. -/

namespace CoconutDecember.PETargetCommit

open A7 Matrix PECleanup PEEOSPhase
open scoped BigOperators

inductive Motion
  | right
  | left
  | stay
  | halt
  deriving DecidableEq

structure Rule (p : ℕ) where
  selector : Fin p
  oldControl : Fin p
  nextControl : Fin p
  leftTop : ℕ
  rightTop : ℕ
  write : ℕ
  motion : Motion

/-- The A.7 empty-pop candidate is identically zero, even on an
inactive candidate evaluated away from the empty stack. -/
def pop {α E : Type*} [Field α] [AddCommGroup E] [Module α E]
    (B : α) (d : ℕ) (h z : E) : E :=
  if d = 0 then 0 else B • z - (d : α) • h

def push {α E : Type*} [Field α] [AddCommGroup E] [Module α E]
    (B : α) (d : ℕ) (h z : E) : E :=
  B⁻¹ • ((d : α) • h + z)

/-- `side = false` is the left stack. On a left move, an unstored
left cell uses the fixed blank symbol as the new right top. -/
def candidate {α E : Type*} [Field α] [AddCommGroup E] [Module α E]
    {p : ℕ} (B : α) (blank : ℕ) (t : Rule p) (h left right : E) (side : Bool) : E :=
  match t.motion, side with
  | .right, false => push B t.write h left
  | .right, true => pop B t.rightTop h right
  | .left, false => pop B t.leftTop h left
  | .left, true =>
      push B (if t.leftTop = 0 then blank else t.leftTop) h
        (push B t.write h (pop B t.rightTop h right))
  | .stay, false => left
  | .stay, true => push B t.write h (pop B t.rightTop h right)
  | .halt, false => left
  | .halt, true => right

def stackSlot {p : ℕ} (l : Layout p) (side : Bool) : Fin p :=
  if side then l.rightStack else l.leftStack

def persistent {p : ℕ} (l : Layout p) (j : Fin p) : Prop :=
  kept l j ∨ j = l.accept ∨ j ∈ l.controls

instance {p : ℕ} (l : Layout p) (j : Fin p) : Decidable (persistent l j) := by
  unfold persistent kept
  infer_instance

variable {p s : ℕ}

def realMatrix {i j : ℕ} (W : Matrix (Fin i) (Fin j) ℚ) :
    Matrix (Fin i) (Fin j) ℝ := W.map (fun x => (x : ℝ))

def stackDeltaRow (l : Layout p) (B : ℚ) (blank : ℕ) (t : Rule p) (side : Bool) :
    Fin p → ℚ :=
  let unit := PEGeometricLoadQ.unitQ
  candidate B blank t (unit l.carrier) (unit l.leftStack) (unit l.rightStack) side -
    unit (stackSlot l side)

noncomputable def stackDifference (l : Layout p) (B : ℝ) (blank : ℕ)
    (t : Rule p) (v : V p) (side : Bool) : ℝ :=
  candidate B blank t (v l.carrier) (v l.leftStack) (v l.rightStack) side -
    v (stackSlot l side)

private theorem castUnitAt (i k : Fin p) : (PEGeometricLoadQ.unitQ i k : ℝ) = unit i k :=
  congrFun (PEGeometricLoadQ.unitQ_cast i) k

private theorem cast_deltaRow (l : Layout p) (B : ℚ) (blank : ℕ) (t : Rule p)
    (side : Bool) :
    (fun k => (stackDeltaRow l B blank t side k : ℝ)) =
    candidate (B : ℝ) blank t (unit l.carrier) (unit l.leftStack) (unit l.rightStack) side -
      unit (stackSlot l side) := by
  funext k
  cases hm : t.motion <;> cases side <;> by_cases hl : t.leftTop = 0 <;>
    by_cases hr : t.rightTop = 0 <;>
    simp [stackDeltaRow, candidate, hm, push, pop, hl, hr, smul_eq_mul, castUnitAt]

private theorem dotOfUnit (j : Fin p) (v : V p) : unit j ⬝ᵥ v = v j :=
  unit_dot j v

theorem stackDeltaRow_eval (l : Layout p) (B : ℚ) (blank : ℕ) (t : Rule p)
    (side : Bool) (v : V p) :
    (fun k => (stackDeltaRow l B blank t side k : ℝ)) ⬝ᵥ v =
      stackDifference l (B : ℝ) blank t v side := by
  rw [cast_deltaRow]
  cases hm : t.motion <;> cases side <;> by_cases hl : t.leftTop = 0 <;>
    by_cases hr : t.rightTop = 0 <;>
    simp [stackDifference, candidate, hm, push, pop, hl, hr, sub_dotProduct, smul_dotProduct,
      dotOfUnit, add_dotProduct, smul_eq_mul] <;> ring

/-- Positive fixed gate bound obtained from the two delta rows of every
branch. It can be larger than the rational upper bound used in the paper. -/
def gateBound (l : Layout p) (B : ℚ) (blank : ℕ) (rules : Fin s → Rule p) : ℚ :=
  1 + ∑ t, ((∑ j, |stackDeltaRow l B blank (rules t) false j|) +
    (∑ j, |stackDeltaRow l B blank (rules t) true j|))

private theorem stackDeltaRow_off (l : Layout p) (B : ℚ) (blank : ℕ)
    (t : Rule p) (side : Bool) (j : Fin p)
    (hc : j ≠ l.carrier) (hl : j ≠ l.leftStack) (hr : j ≠ l.rightStack) :
    stackDeltaRow l B blank t side j = 0 := by
  cases hm : t.motion <;> cases side <;> by_cases htL : t.leftTop = 0 <;>
    by_cases htR : t.rightTop = 0 <;>
    simp [stackDeltaRow, stackSlot, candidate, hm, push, pop, htL, htR,
      PEGeometricLoadQ.unitQ, hc, hl, hr, smul_eq_mul]

theorem stackDifference_le_gateBound (l : Layout p) (B : ℚ) (blank : ℕ)
    (rules : Fin s → Rule p) (v : V p) (t : Fin s) (side : Bool)
    (hh : 0 ≤ v l.carrier)
    (hv : ∀ j, kept l j → |v j| ≤ v l.carrier) :
    |stackDifference l (B : ℝ) blank (rules t) v side| ≤
      (gateBound l B blank rules : ℝ) * v l.carrier := by
  let a := stackDeltaRow l B blank (rules t) side
  let b := fun t side => ∑ j, |stackDeltaRow l B blank (rules t) side j|
  have hb (t : Fin s) (side : Bool) : 0 ≤ b t side :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hside : b t side ≤ b t false + b t true := by
    cases side
    · linarith [hb t true]
    · linarith [hb t false]
  have hs : (b t false + b t true) ≤ ∑ u, (b u false + b u true) :=
    Finset.single_le_sum (f := fun u => b u false + b u true)
      (fun i _ => add_nonneg (hb i false) (hb i true)) (Finset.mem_univ t)
  have hq : b t side ≤ gateBound l B blank rules := by
    unfold gateBound
    exact (hside.trans hs).trans (by linarith)
  have hcast : (b t side : ℝ) ≤ (gateBound l B blank rules : ℝ) := by exact_mod_cast hq
  rw [← stackDeltaRow_eval, dotProduct]
  calc
    _ ≤ ∑ j, |(a j : ℝ) * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(a j : ℝ)| * v l.carrier :=
      Finset.sum_le_sum fun j _ => by
        by_cases hj : kept l j
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hv j hj) (abs_nonneg _)
        · obtain ⟨hc, hl, hr⟩ := by simpa only [kept, not_or] using hj
          simp [a, stackDeltaRow_off l B blank (rules t) side j hc hl hr]
    _ = (b t side : ℝ) * v l.carrier := by
      simp only [b, a, Rat.cast_sum, Rat.cast_abs, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcast hh

/-- Linear part of B.2: preserve machine fields, copy the carrier to RUN,
and clear INIT, observation, and work slots. -/
def commitA (l : Layout p) (init : Fin p) : Matrix (Fin p) (Fin p) ℚ :=
  fun j => if j = init then 0
    else if j = l.run then PEGeometricLoadQ.unitQ l.carrier
    else if persistent l j then PEGeometricLoadQ.unitQ j else 0

private def gateRow (l : Layout p) (G : ℚ) (t : Rule p) : Fin p → ℚ :=
  G • (PEGeometricLoadQ.unitQ t.selector - PEGeometricLoadQ.unitQ l.carrier)

/-- Four gate features and one selector wire for every branch. -/
def featureRow (l : Layout p) (B G : ℚ) (blank : ℕ) (t : Rule p) (i : Fin 5) :
    Fin p → ℚ :=
  let dL := stackDeltaRow l B blank t false
  let dR := stackDeltaRow l B blank t true
  let g := gateRow l G t
  ![dL + g, -dL + g, dR + g, -dR + g, PEGeometricLoadQ.unitQ t.selector] i

def commitC (l : Layout p) (B G : ℚ) (blank : ℕ) (rules : Fin s → Rule p) :
    Matrix (Fin (s*5)) (Fin p) ℚ :=
  fun r => let (t, i) := finProdFinEquiv.symm r
           featureRow l B G blank (rules t) i

def controlAcceptIncrement (l : Layout p) (t : Rule p) (j : Fin p) : ℚ :=
  PEGeometricLoadQ.unitQ t.nextControl j - PEGeometricLoadQ.unitQ t.oldControl j +
    ((if t.nextControl ∈ l.accepting then 1 else 0) -
     (if t.oldControl ∈ l.accepting then 1 else 0)) * PEGeometricLoadQ.unitQ l.accept j

/-- The D coefficients write stack increments, the change in the old
one-hot control, and the corresponding change in ACCEPT simultaneously. -/
def commitD (l : Layout p) (rules : Fin s → Rule p) :
    Matrix (Fin p) (Fin (s*5)) ℚ :=
  fun j r => let (t, i) := finProdFinEquiv.symm r
    let a := PEGeometricLoadQ.unitQ l.leftStack j
    let b := PEGeometricLoadQ.unitQ l.rightStack j
    ![a, -a, b, -b, controlAcceptIncrement l (rules t) j] i

noncomputable def logical (l : Layout p) (init : Fin p) (B G : ℚ)
    (blank : ℕ) (rules : Fin s → Rule p) (v : V p) : V p :=
  A7.logical (realMatrix (commitA l init)) (realMatrix (commitC l B G blank rules))
    (realMatrix (commitD l rules)) v

theorem commitA_eval (l : Layout p) (init : Fin p) (v : V p) :
    realMatrix (commitA l init) *ᵥ v =
      phaseCommit l init (fun j => if persistent l j then v j else 0) := by
  funext j
  have hc : persistent l l.carrier := Or.inl (Or.inl rfl)
  change ((fun k => (commitA l init j k : ℝ)) ⬝ᵥ v) = _
  by_cases hi : j = init
  · simp [commitA, phaseCommit, hi, zero_dotProduct']
  · by_cases hr : j = l.run
    · subst j
      simp [commitA, phaseCommit, hi, hc, PEGeometricLoadQ.unitQ_cast, dotOfUnit]
    · by_cases hk : persistent l j
      · simp [commitA, phaseCommit, hi, hr, hk, PEGeometricLoadQ.unitQ_cast, dotOfUnit]
      · simp [commitA, phaseCommit, hi, hr, hk, zero_dotProduct']

private theorem gateRow_eval (l : Layout p) (G : ℚ) (t : Rule p) (v : V p) :
    (fun k => (gateRow l G t k : ℝ)) ⬝ᵥ v =
      (G : ℝ) * (v t.selector - v l.carrier) := by
  have h : (fun k => (gateRow l G t k : ℝ)) = (G : ℝ) • (unit t.selector - unit l.carrier) := by
    funext k
    simp only [gateRow, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_sub,
      castUnitAt]
  rw [h, smul_dotProduct, sub_dotProduct, dotOfUnit, dotOfUnit, smul_eq_mul]

private theorem castAdd_dot (x y : Fin p → ℚ) (v : V p) :
    (fun k => ((x + y) k : ℝ)) ⬝ᵥ v =
      (fun k => (x k : ℝ)) ⬝ᵥ v + (fun k => (y k : ℝ)) ⬝ᵥ v := by
  rw [← add_dotProduct]
  congr 1
  funext k
  exact Rat.cast_add _ _

private theorem castNeg_dot (x : Fin p → ℚ) (v : V p) :
    (fun k => ((-x) k : ℝ)) ⬝ᵥ v = -((fun k => (x k : ℝ)) ⬝ᵥ v) := by
  rw [← neg_dotProduct]
  congr 1
  funext k
  exact Rat.cast_neg _

theorem featureRow_eval (l : Layout p) (B G : ℚ) (blank : ℕ) (t : Rule p)
    (i : Fin 5) (v : V p) :
    (fun k => (featureRow l B G blank t i k : ℝ)) ⬝ᵥ v =
      ![stackDifference l (B : ℝ) blank t v false + (G : ℝ) * (v t.selector - v l.carrier),
        -stackDifference l (B : ℝ) blank t v false + (G : ℝ) * (v t.selector - v l.carrier),
        stackDifference l (B : ℝ) blank t v true + (G : ℝ) * (v t.selector - v l.carrier),
        -stackDifference l (B : ℝ) blank t v true + (G : ℝ) * (v t.selector - v l.carrier),
        v t.selector] i := by
  fin_cases i
  · change (fun k => ((stackDeltaRow l B blank t false + gateRow l G t) k : ℝ)) ⬝ᵥ v = _
    rw [castAdd_dot, stackDeltaRow_eval, gateRow_eval]
    rfl
  · change (fun k => ((-stackDeltaRow l B blank t false + gateRow l G t) k : ℝ)) ⬝ᵥ v = _
    rw [castAdd_dot, castNeg_dot, stackDeltaRow_eval, gateRow_eval]
    rfl
  · change (fun k => ((stackDeltaRow l B blank t true + gateRow l G t) k : ℝ)) ⬝ᵥ v = _
    rw [castAdd_dot, stackDeltaRow_eval, gateRow_eval]
    rfl
  · change (fun k => ((-stackDeltaRow l B blank t true + gateRow l G t) k : ℝ)) ⬝ᵥ v = _
    rw [castAdd_dot, castNeg_dot, stackDeltaRow_eval, gateRow_eval]
    rfl
  · change (fun k => (PEGeometricLoadQ.unitQ t.selector k : ℝ)) ⬝ᵥ v = _
    rw [PEGeometricLoadQ.unitQ_cast, dotOfUnit]
    rfl

theorem logical_of_disabled (l : Layout p) (init : Fin p) (B G : ℚ) (blank : ℕ)
    (rules : Fin s → Rule p) (v : V p)
    (hzero : ∀ t, v (rules t).selector = 0)
    (hbound : ∀ t side,
      |stackDifference l (B : ℝ) blank (rules t) v side| ≤ (G : ℝ) * v l.carrier) :
    logical l init B G blank rules v =
      phaseCommit l init (fun j => if persistent l j then v j else 0) := by
  have hfeatures : rho (realMatrix (commitC l B G blank rules) *ᵥ v) = 0 := by
    funext j
    let e : Fin s × Fin 5 ≃ Fin (s*5) := finProdFinEquiv
    obtain ⟨⟨t,i⟩, rfl⟩ := e.surjective j
    have hrow : commitC l B G blank rules (e (t,i)) = featureRow l B G blank (rules t) i := by
      simp [commitC, e]
    change max ((fun k => (commitC l B G blank rules (e (t,i)) k : ℝ)) ⬝ᵥ v) 0 = 0
    rw [hrow]
    rw [featureRow_eval, hzero]
    apply max_eq_right
    have hL := abs_le.mp (hbound t false)
    have hR := abs_le.mp (hbound t true)
    fin_cases i <;> simp <;> linarith
  rw [logical, A7.logical, hfeatures, Matrix.mulVec_zero, add_zero, commitA_eval]

/-- Actual matrix action on the EOS row after the selector block. It
consumes the loaded fields, clears all temporary rows, and switches the
phase exactly while preserving the initially loaded machine data. -/
theorem logical_eos (l : Layout p) (init q : Fin p) (B : ℚ) (blank : ℕ)
    (rules : Fin s → Rule p) (v : V p) (S : ℝ) (ok : PhaseLayout l init)
    (hq : q ∈ l.controls)
    (hdata : ∀ j, persistent l j → v j = phaseState l q init S j)
    (hzero : ∀ t, v (rules t).selector = 0)
    (hS : |S| ≤ 1) :
    logical l init B (gateBound l B blank rules) blank rules v = phaseState l q l.run S := by
  have hphase := phaseCommit_init ok hq S
  have hfields := runState_fields ok hq S
  have hdiff (i j : Fin 6) (hn : i ≠ j) : fixedSlots l init i ≠ fixedSlots l init j :=
    fun e => hn (ok.fixedDistinct e)
  have hdata' (j : Fin p) (hk : kept l j) (hI : j ≠ init) (hR : j ≠ l.run) :
      v j = phaseState l q l.run S j := by
    rw [hdata j (Or.inl hk)]
    simpa only [phaseCommit, if_neg hI, if_neg hR] using congrFun hphase j
  have hc : v l.carrier = 1 := (hdata' _ (Or.inl rfl)
    (hdiff 0 4 (by decide)) (hdiff 0 5 (by decide))).trans hfields.1
  have hl : v l.leftStack = 0 := (hdata' _ (Or.inr (Or.inl rfl))
    (hdiff 1 4 (by decide)) (hdiff 1 5 (by decide))).trans hfields.2.1
  have hr' : v l.rightStack = S := (hdata' _ (Or.inr (Or.inr rfl))
    (hdiff 2 4 (by decide)) (hdiff 2 5 (by decide))).trans hfields.2.2.1
  have hv (j : Fin p) (hj : kept l j) : |v j| ≤ v l.carrier := by
    rcases hj with hj | hj | hj <;> subst j
    · simp [hc]
    · simp [hl, hc]
    · simpa only [hr', hc] using hS
  have hh : 0 ≤ v l.carrier := by rw [hc]; norm_num
  rw [logical_of_disabled _ _ _ _ _ _ _ hzero
    (fun t side => stackDifference_le_gateBound l B blank rules v t side hh hv)]
  have hr := runState_reference ok hq S
  funext j
  by_cases hi : j = init
  · simpa [phaseCommit, hi] using congrFun hphase j
  · by_cases hrun : j = l.run
    · have hp : persistent l l.carrier := Or.inl (Or.inl rfl)
      simpa [phaseCommit, hi, hrun, hp, hdata _ hp] using congrFun hphase j
    · by_cases hp : persistent l j
      · simpa [phaseCommit, hi, hrun, hp, hdata _ hp] using congrFun hphase j
      · rcases (not_or.mp hp) with ⟨hkeep, hp'⟩
        rcases (not_or.mp hp') with ⟨hacc, hctrl⟩
        rw [hr.other j hkeep hacc hctrl]
        simp [phaseCommit, hi, hrun, persistent, hkeep, hacc, hctrl, base]

private def testLayout : Layout 10 where
  carrier := 0
  leftStack := 1
  rightStack := 2
  accept := 3
  run := 5
  controls := {6, 7}
  accepting := {6}
  accepting_sub := by simp

private def testRules : Fin 1 → Rule 10 := fun _ => ⟨8, 6, 7, 0, 2, 1, .right⟩

private def runTestCommit (v : Fin 10 → ℚ) : Fin 10 → ℚ :=
  let G := gateBound testLayout 8 3 testRules
  commitA testLayout 4 *ᵥ v +
    commitD testLayout testRules *ᵥ (fun j => max ((commitC testLayout 8 G 3 testRules *ᵥ v) j) 0)

-- INIT: copy the carrier to RUN, keep the old accepting control and
-- right stack, and erase INIT and the work coordinates simultaneously.
#guard runTestCommit ![1, 0, 145/512, 1, 1, 0, 1, 0, 0, 1] =
  (![1, 0, 145/512, 1, 0, 1, 1, 0, 0, 0] : Fin 10 → ℚ)

-- The same matrices apply the selected right move once RUN is active.
#guard runTestCommit ![1, 0, 145/512, 1, 0, 1, 1, 0, 1, 1] =
  (![1, 1/8, 17/64, 0, 0, 1, 0, 1, 0, 0] : Fin 10 → ℚ)

-- The empty-pop candidate ignores the old coordinate even if it is positive.
#guard pop (8 : ℚ) 0 (1 : ℚ) (145/512) = 0

#print axioms stackDeltaRow_eval
#print axioms stackDifference_le_gateBound
#print axioms commitA_eval
#print axioms featureRow_eval
#print axioms logical_of_disabled
#print axioms logical_eos

end CoconutDecember.PETargetCommit
