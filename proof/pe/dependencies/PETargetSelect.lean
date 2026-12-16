import PEEOSPhase
import Mathlib.Logic.Equiv.Fin.Basic

/-! A.2 and B.2 target selector block. The A.7 stack detector stage has
already written the two scaled top indicators read by each branch. -/
namespace CoconutDecember.PETargetSelect

open scoped BigOperators
open Matrix

/-- One output slot per branch. Control and top slots are read from
the old row, before any of the output slots is overwritten. -/
structure Slots (p r : ℕ) where
  out : Fin r ↪ Fin p
  control : Fin r → Fin p
  leftTop : Fin r → Fin p
  rightTop : Fin r → Fin p

/-- Enumerate the full state × left digit × right digit table. The
digit type can include the empty marker as its index zero. -/
def Slots.ofTriples {p q d : ℕ} (out : (Fin q × Fin d × Fin d) ↪ Fin p)
    (control : Fin q → Fin p) (leftTop rightTop : Fin d → Fin p) :
    Slots p (q * (d*d)) :=
  let rows : Fin (q * (d*d)) ≃ Fin q × Fin d × Fin d :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  ⟨rows.toEmbedding.trans out, fun i => control (rows i).1,
    fun i => leftTop (rows i).2.1, fun i => rightTop (rows i).2.2⟩

variable {p r : ℕ}

def outputSlots (s : Slots p r) : Finset (Fin p) := Finset.univ.image s.out

private def coefficient {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (j i : Fin p) : 𝕜 :=
  if i = j then 1 else 0

private theorem coefficient_dot {𝕜 : Type*} [Semiring 𝕜] (j : Fin p) (x : Fin p → 𝕜) :
    (∑ i, coefficient j i * x i) = x j := by
  simp [coefficient, ite_mul]

private def selectorA {𝕜 : Type*} [Semiring 𝕜] (s : Slots p r) :
    Matrix (Fin p) (Fin p) 𝕜 := fun j i =>
  if j ∈ outputSlots s then 0 else coefficient j i

private def selectorC {𝕜 : Type*} [Ring 𝕜] (l : PECleanup.Layout p) (s : Slots p r) :
    Matrix (Fin r) (Fin p) 𝕜 := fun k i =>
  coefficient l.run i + coefficient (s.control k) i +
    coefficient (s.leftTop k) i + coefficient (s.rightTop k) i -
    3 * coefficient l.carrier i

private def selectorD {𝕜 : Type*} [Semiring 𝕜] (s : Slots p r) :
    Matrix (Fin p) (Fin r) 𝕜 := fun j k => coefficient (s.out k) j

def selectAQ (s : Slots p r) : Matrix (Fin p) (Fin p) ℚ := selectorA s

def selectCQ (l : PECleanup.Layout p) (s : Slots p r) : Matrix (Fin r) (Fin p) ℚ := selectorC l s

def selectDQ (s : Slots p r) : Matrix (Fin p) (Fin r) ℚ := selectorD s

private def logicalOn {𝕜 : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    (l : PECleanup.Layout p) (s : Slots p r) (v : Fin p → 𝕜) : Fin p → 𝕜 :=
  selectorA s *ᵥ v + selectorD s *ᵥ (fun k => max ((selectorC l s *ᵥ v) k) 0)

/-- The actual rational A/C/D execution, with exact rational ReLU. -/
def logicalQ (l : PECleanup.Layout p) (s : Slots p r) (v : Fin p → ℚ) : Fin p → ℚ :=
  logicalOn l s v

noncomputable def logical (l : PECleanup.Layout p) (s : Slots p r) (v : Fin p → ℝ) : Fin p → ℝ :=
  logicalOn l s v

private theorem applyA {𝕜 : Type*} [Semiring 𝕜] (s : Slots p r) (v : Fin p → 𝕜) (j : Fin p) :
    (selectorA s *ᵥ v) j = if j ∈ outputSlots s then 0 else v j := by
  by_cases h : j ∈ outputSlots s <;> simp [selectorA, h, Matrix.mulVec, dotProduct, coefficient_dot]

private theorem applyC {𝕜 : Type*} [Ring 𝕜] (l : PECleanup.Layout p)
    (s : Slots p r) (v : Fin p → 𝕜) (k : Fin r) :
    (selectorC l s *ᵥ v) k =
      v l.run + v (s.control k) + v (s.leftTop k) + v (s.rightTop k) - 3*v l.carrier := by
  simp only [selectorC, Matrix.mulVec, dotProduct, sub_mul, add_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, coefficient_dot]

private theorem logicalOn_slot {𝕜 : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    (l : PECleanup.Layout p) (s : Slots p r) (v : Fin p → 𝕜) (k : Fin r) :
    logicalOn l s v (s.out k) =
      max (v l.run + v (s.control k) + v (s.leftTop k) + v (s.rightTop k) - 3*v l.carrier) 0 := by
  have ho : s.out k ∈ outputSlots s := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  unfold logicalOn
  change (selectorA s *ᵥ v) (s.out k) + (selectorD s *ᵥ _) (s.out k) = _
  rw [applyA, if_pos ho, zero_add]
  simp only [selectorD, coefficient, Matrix.mulVec, dotProduct, s.out.injective.eq_iff,
    ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  change max ((selectorC l s *ᵥ v) k) 0 = _
  rw [applyC]

private theorem logicalOn_preserve {𝕜 : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    (l : PECleanup.Layout p) (s : Slots p r) (v : Fin p → 𝕜) (j : Fin p)
    (h : ∀ k, j ≠ s.out k) : logicalOn l s v j = v j := by
  have ho : j ∉ outputSlots s := by
    intro hj
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hj
    exact h k hk.symm
  unfold logicalOn
  change (selectorA s *ᵥ v) j + (selectorD s *ᵥ _) j = _
  rw [applyA, if_neg ho]
  simp [selectorD, coefficient, h, Matrix.mulVec, dotProduct]

theorem logicalQ_slot (l : PECleanup.Layout p) (s : Slots p r) (v : Fin p → ℚ) (k : Fin r) :
    logicalQ l s v (s.out k) =
      max (v l.run + v (s.control k) + v (s.leftTop k) + v (s.rightTop k) - 3*v l.carrier) 0 :=
  logicalOn_slot l s v k

theorem logicalQ_preserve (l : PECleanup.Layout p) (s : Slots p r) (v : Fin p → ℚ)
    (j : Fin p) (h : ∀ k, j ≠ s.out k) : logicalQ l s v j = v j :=
  logicalOn_preserve l s v j h

theorem logical_slot (l : PECleanup.Layout p) (s : Slots p r) (v : Fin p → ℝ) (k : Fin r) :
    logical l s v (s.out k) =
      PEEOSPhase.runGuard (v l.carrier) (v l.run) (v (s.control k))
        (v (s.leftTop k)) (v (s.rightTop k)) :=
  logicalOn_slot l s v k

theorem logical_preserve (l : PECleanup.Layout p) (s : Slots p r) (v : Fin p → ℝ)
    (j : Fin p) (h : ∀ k, j ≠ s.out k) : logical l s v j = v j :=
  logicalOn_preserve l s v j h

/-- Replacing all selector slots simultaneously preserves each loaded
state coordinate that is disjoint from the allocated work slots. -/
theorem init_selectors_zero (l : PECleanup.Layout p) (s : Slots p r) (v : Fin p → ℝ)
    (hrun : v l.run = 0) (hc : ∀ k, v (s.control k) ≤ v l.carrier)
    (hl : ∀ k, v (s.leftTop k) ≤ v l.carrier) (hr : ∀ k, v (s.rightTop k) ≤ v l.carrier) :
    ∀ k, logical l s v (s.out k) = 0 := by
  intro k
  rw [logical_slot, hrun]
  exact PEEOSPhase.init_runGuard_zero _ _ _ _ (hc k) (hl k) (hr k)

theorem init_selectors_zeroQ (l : PECleanup.Layout p) (s : Slots p r) (v : Fin p → ℚ)
    (hrun : v l.run = 0) (hc : ∀ k, v (s.control k) ≤ v l.carrier)
    (hl : ∀ k, v (s.leftTop k) ≤ v l.carrier) (hr : ∀ k, v (s.rightTop k) ≤ v l.carrier) :
    ∀ k, logicalQ l s v (s.out k) = 0 := by
  intro k
  rw [logicalQ_slot, hrun]
  exact max_eq_right (by linarith only [hc k, hl k, hr k])

/-- The detector can have written arbitrary work coordinates. At an
INIT reference input the preserved carrier/RUN/control and bounded top
features are enough to disable every actual selector. -/
theorem loaded_init_selectors_zero {l : PECleanup.Layout p} {init q : Fin p}
    (s : Slots p r) (ok : PEEOSPhase.PhaseLayout l init) (hq : q ∈ l.controls) (S κ : ℝ)
    (hκ : 0 ≤ κ) (v : Fin p → ℝ)
    (hstate : ∀ j, j = l.carrier ∨ j = l.run ∨ j ∈ l.controls →
      v j = (κ • PEEOSPhase.phaseState l q init S) j)
    (hctrl : ∀ k, s.control k ∈ l.controls)
    (hl : ∀ k, v (s.leftTop k) ≤ κ) (hr : ∀ k, v (s.rightTop k) ≤ κ) :
    ∀ k, logical l s v (s.out k) = 0 := by
  intro k
  rw [logical_slot, hstate l.carrier (Or.inl rfl), hstate l.run (Or.inr (Or.inl rfl)),
    hstate (s.control k) (Or.inr (Or.inr (hctrl k)))]
  exact PEEOSPhase.loaded_init_branch_guard_zero ok hq S κ _ _ hκ _ (hctrl k) (hl k) (hr k)

/-- In a RUN row with exact scaled flags, a branch is enabled exactly
when all three tests match. -/
theorem run_guard_of_flags (h : ℝ) (hh : 0 ≤ h) (control leftTop rightTop : Bool) :
    PEEOSPhase.runGuard h h (if control then h else 0) (if leftTop then h else 0)
      (if rightTop then h else 0) = (if control && leftTop && rightTop then h else 0) := by
  cases control <;> cases leftTop <;> cases rightTop <;> simp
  all_goals first
    | exact PEEOSPhase.matching_runGuard h hh
    | unfold PEEOSPhase.runGuard
      apply max_eq_right
      linarith

theorem logical_run_slot (l : PECleanup.Layout p) (s : Slots p r) (v : Fin p → ℝ)
    (k : Fin r) (hh : 0 ≤ v l.carrier) (hrun : v l.run = v l.carrier)
    (control leftTop rightTop : Bool)
    (hc : v (s.control k) = if control then v l.carrier else 0)
    (hl : v (s.leftTop k) = if leftTop then v l.carrier else 0)
    (hr : v (s.rightTop k) = if rightTop then v l.carrier else 0) :
    logical l s v (s.out k) = if control && leftTop && rightTop then v l.carrier else 0 := by
  rw [logical_slot, hrun, hc, hl, hr]
  exact run_guard_of_flags _ hh _ _ _

private theorem coefficient_cast (j i : Fin p) :
    ((coefficient (𝕜 := ℚ) j i : ℚ) : ℝ) = coefficient j i := by
  by_cases h : i = j <;> simp [coefficient, h]

private theorem selectAQ_cast (s : Slots p r) :
    (selectAQ s).map (fun x => (x : ℝ)) = selectorA s := by
  ext j i
  by_cases h : j ∈ outputSlots s <;> simp [selectAQ, selectorA, h, coefficient_cast]

private theorem selectCQ_cast (l : PECleanup.Layout p) (s : Slots p r) :
    (selectCQ l s).map (fun x => (x : ℝ)) = selectorC l s := by
  ext k i
  simp [selectCQ, selectorC, coefficient_cast]

private theorem selectDQ_cast (s : Slots p r) :
    (selectDQ s).map (fun x => (x : ℝ)) = selectorD s := by
  ext j k
  simp [selectDQ, selectorD, coefficient_cast]

theorem logical_eq_shared (l : PECleanup.Layout p) (s : Slots p r) (v : Fin p → ℝ) :
    logical l s v = A7.logical ((selectAQ s).map (fun x => (x : ℝ)))
      ((selectCQ l s).map (fun x => (x : ℝ))) ((selectDQ s).map (fun x => (x : ℝ))) v := by
  rw [selectAQ_cast, selectCQ_cast, selectDQ_cast]
  rfl

private theorem mulVec_cast {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (x : Fin b → ℚ) :
    (fun j => ((A *ᵥ x) j : ℝ)) = A.map (fun y => (y : ℝ)) *ᵥ (fun i => (x i : ℝ)) := by
  funext j
  simp [Matrix.mulVec, dotProduct, Rat.cast_sum]

theorem logicalQ_cast (l : PECleanup.Layout p) (s : Slots p r) (v : Fin p → ℚ) :
    (fun j => (logicalQ l s v j : ℝ)) = logical l s (fun j => (v j : ℝ)) := by
  rw [logical_eq_shared]
  have hRelu :
      (fun k => ((max (((selectCQ l s) *ᵥ v) k) 0 : ℚ) : ℝ)) =
        A7.rho ((selectCQ l s).map (fun x => (x : ℝ)) *ᵥ (fun j => (v j : ℝ))) := by
    funext k
    simp only [Rat.cast_max, Rat.cast_zero, A7.rho]
    rw [congrFun (mulVec_cast (selectCQ l s) v) k]
  funext j
  change (((selectAQ s *ᵥ v) j + (selectDQ s *ᵥ (fun k => max ((selectCQ l s *ᵥ v) k) 0)) j : ℚ) : ℝ) = _
  rw [Rat.cast_add, congrFun (mulVec_cast (selectAQ s) v) j,
    congrFun (mulVec_cast (selectDQ s) (fun k => max ((selectCQ l s *ᵥ v) k) 0)) j, hRelu]
  rfl

theorem selector_physical_residual (l : PECleanup.Layout p) (s : Slots p r)
    (K : ℝ) (z : Fin (p+p) → ℝ) :
    A7.physicalResidual ((selectAQ s).map (fun x => (x : ℝ)))
      ((selectCQ l s).map (fun x => (x : ℝ))) ((selectDQ s).map (fun x => (x : ℝ))) K z =
      K • pair (logical l s (A7.halfDiff z)) := by
  rw [A7.residual_exact, ← logical_eq_shared]

private def testLayout : PECleanup.Layout 10 where
  carrier := 0
  leftStack := 1
  rightStack := 2
  accept := 3
  run := 4
  controls := {5, 6}
  accepting := ∅
  accepting_sub := Finset.empty_subset _

private def testSlots : Slots 10 2 where
  out := ⟨Fin.natAdd 8, Fin.natAdd_injective 2 8⟩
  control := ![5, 6]
  leftTop := fun _ => 7
  rightTop := fun _ => 7

-- Both branches read the old zero RUN slot and overwrite stale selectors;
-- the stack register is copied through the same rational matrix evaluation.
#guard
  let v := logicalQ testLayout testSlots (![2, 1/4, 1/2, 0, 0, 2, 0, 2, 9, 9])
  v 8 = 0 ∧ v 9 = 0 ∧ v 1 = 1/4

-- The same matrices enable only the matching branch when RUN is the carrier.
#guard
  let v := logicalQ testLayout testSlots (![2, 1/4, 1/2, 0, 2, 2, 0, 2, 9, 9])
  v 8 = 2 ∧ v 9 = 0

#print axioms logicalQ_slot
#print axioms logicalQ_preserve
#print axioms logical_slot
#print axioms logical_preserve
#print axioms init_selectors_zero
#print axioms init_selectors_zeroQ
#print axioms loaded_init_selectors_zero
#print axioms run_guard_of_flags
#print axioms logical_run_slot
#print axioms logicalQ_cast
#print axioms selector_physical_residual

end CoconutDecember.PETargetSelect
