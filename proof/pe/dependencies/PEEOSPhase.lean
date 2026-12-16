import PEEOSReferenceLoad
import PEEOSMargins

/-! B.2 pp. 50–51 and B.4 p. 52 on the exact EOS branch. The old RUN
value disables all machine updates in INIT. The simultaneous phase
write yields the target state with the loaded stacks. The separate A.7
cleanup fixes that logical state and contributes the A.5 scale update. -/

namespace CoconutDecember.PEEOSPhase
open scoped BigOperators
open A7 Matrix PECleanup PEEOSReferenceLoad PEEOSMargins PldrLlm
noncomputable section

variable {p : ℕ}

/-- The B.2 guard reads the old RUN flag, even when the commit will set it. -/
def runGuard (h run control leftTop rightTop : ℝ) : ℝ :=
  max (run + control + leftTop + rightTop - 3*h) 0

theorem init_runGuard_zero (h control leftTop rightTop : ℝ)
    (hc : control ≤ h) (hl : leftTop ≤ h) (hr : rightTop ≤ h) :
    runGuard h 0 control leftTop rightTop = 0 := by
  exact max_eq_right (by linarith)

theorem matching_runGuard (h : ℝ) (hh : 0 ≤ h) : runGuard h h h h h = h := by
  unfold runGuard
  rw [show h + h + h + h - 3*h = h by ring, max_eq_left hh]

/-- The B.2 stack update uses the homogeneous A.4 selection gate on
the candidate minus the old stack, including on inactive branches. -/
def stackDelta (h B difference selector : ℝ) : ℝ :=
  max (difference + B*(selector-h)) 0 - max (-difference + B*(selector-h)) 0

theorem init_stackDelta_zero (h B x : ℝ) (hx : |x| ≤ B*h) :
    stackDelta h B x 0 = 0 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have h1 : x + B*(0-h) ≤ 0 := by nlinarith only [hu]
  have h2 : -x + B*(0-h) ≤ 0 := by nlinarith only [hl]
  rw [stackDelta, max_eq_right h1, max_eq_right h2, sub_self]

/-- In INIT every control increment carries a zero guard, independently
of the candidate state table. -/
theorem init_control_unchanged {β : Type*} [Fintype β] (h old : ℝ)
    (control topL topR delta : β → ℝ)
    (hc : ∀ j, control j ≤ h) (hl : ∀ j, topL j ≤ h) (hr : ∀ j, topR j ≤ h) :
    old + ∑ j, runGuard h 0 (control j) (topL j) (topR j) * delta j = old := by
  simp [init_runGuard_zero h _ _ _ (hc _) (hl _) (hr _)]

def fixedSlots (l : Layout p) (init : Fin p) : Fin 6 → Fin p :=
  ![l.carrier, l.leftStack, l.rightStack, l.accept, init, l.run]

/-- The B.1 carrier, stacks, acceptance and phase slots have distinct
indices. The target control slots are outside these six allocated fields. -/
structure PhaseLayout (l : Layout p) (init : Fin p) : Prop where
  fixedDistinct : Function.Injective (fixedSlots l init)
  controlSeparate : ∀ q ∈ l.controls, ∀ i, q ≠ fixedSlots l init i

private theorem fixed_ne {l : Layout p} {init : Fin p} (ok : PhaseLayout l init)
    (i j : Fin 6) (hn : i ≠ j) : fixedSlots l init i ≠ fixedSlots l init j :=
  fun h => hn (ok.fixedDistinct h)

/-- The same logical state constructor as B.24, with a specified phase. -/
def phaseState (l : Layout p) (q phase : Fin p) (S : ℝ) : V p :=
  initialState (initTag l q phase) (unit l.rightStack) S

private theorem phaseState_apply (l : Layout p) (q phase : Fin p) (S : ℝ) (j : Fin p) :
    phaseState l q phase S j =
      ((if j = l.carrier then 1 else 0) + (if j = q then 1 else 0) +
        (if j = phase then 1 else 0) +
        (if q ∈ l.accepting then 1 else 0) * (if j = l.accept then 1 else 0)) +
        S * (if j = l.rightStack then 1 else 0) := by
  simp only [phaseState, initialState, initTag, unit, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The EOS-restricted part of the simultaneous commit. The machine data
are unchanged after all INIT gates vanish. This affine map clears INIT and
copies the carrier to RUN in the same commit. -/
def phaseCommit (l : Layout p) (init : Fin p) (v : V p) : V p :=
  fun j => if j = init then 0 else if j = l.run then v l.carrier else v j

def phaseMatrix (l : Layout p) (init : Fin p) : M p p :=
  fun j k => if j = init then 0 else if j = l.run then unit l.carrier k else unit j k

theorem phaseMatrix_apply (l : Layout p) (init : Fin p) (v : V p) :
    phaseMatrix l init *ᵥ v = phaseCommit l init v := by
  funext j
  by_cases hi : j = init
  · simp [phaseMatrix, phaseCommit, hi, Matrix.mulVec, dotProduct]
  · by_cases hr : j = l.run
    · simp [phaseMatrix, phaseCommit, hr, Matrix.mulVec, dotProduct, unit_dot]
    · simp [phaseMatrix, phaseCommit, hi, hr, Matrix.mulVec, dotProduct, unit_dot]

theorem phaseCommit_init {l : Layout p} {init q : Fin p} (ok : PhaseLayout l init)
    (hq : q ∈ l.controls) (S : ℝ) :
    phaseCommit l init (phaseState l q init S) = phaseState l q l.run S := by
  have hcq : q ≠ l.carrier := ok.controlSeparate q hq 0
  have hiq : q ≠ init := ok.controlSeparate q hq 4
  have hrq : q ≠ l.run := ok.controlSeparate q hq 5
  have hCI : l.carrier ≠ init := fixed_ne ok 0 4 (by decide)
  have hCA : l.carrier ≠ l.accept := fixed_ne ok 0 3 (by decide)
  have hCS : l.carrier ≠ l.rightStack := fixed_ne ok 0 2 (by decide)
  have hIR : init ≠ l.run := fixed_ne ok 4 5 (by decide)
  have hIA : init ≠ l.accept := fixed_ne ok 4 3 (by decide)
  have hIS : init ≠ l.rightStack := fixed_ne ok 4 2 (by decide)
  have hRC : l.run ≠ l.carrier := fixed_ne ok 5 0 (by decide)
  have hRA : l.run ≠ l.accept := fixed_ne ok 5 3 (by decide)
  have hRS : l.run ≠ l.rightStack := fixed_ne ok 5 2 (by decide)
  funext j
  by_cases hi : j = init
  · subst j
    simp [phaseCommit, phaseState_apply, hCI.symm, hiq.symm, hIR, hIA, hIS]
  · by_cases hr : j = l.run
    · subst j
      simp [phaseCommit, phaseState_apply, hIR.symm, hcq.symm,
        hCI, hCA, hCS, hRC, hrq.symm, hRA, hRS]
    · simp [phaseCommit, phaseState_apply, hi, hr]

theorem runState_fields {l : Layout p} {init q : Fin p} (ok : PhaseLayout l init)
    (hq : q ∈ l.controls) (S : ℝ) :
    let v := phaseState l q l.run S
    v l.carrier = 1 ∧ v l.leftStack = 0 ∧ v l.rightStack = S ∧
      v l.accept = (if q ∈ l.accepting then 1 else 0) := by
  have hs (i : Fin 6) : fixedSlots l init i ≠ q := (ok.controlSeparate q hq i).symm
  have h (i j : Fin 6) (hn : i ≠ j) := fixed_ne ok i j hn
  have hCq : l.carrier ≠ q := hs 0
  have hLq : l.leftStack ≠ q := hs 1
  have hSq : l.rightStack ≠ q := hs 2
  have hAq : l.accept ≠ q := hs 3
  have hCR : l.carrier ≠ l.run := h 0 5 (by decide)
  have hCA : l.carrier ≠ l.accept := h 0 3 (by decide)
  have hCS : l.carrier ≠ l.rightStack := h 0 2 (by decide)
  have hLC : l.leftStack ≠ l.carrier := h 1 0 (by decide)
  have hLR : l.leftStack ≠ l.run := h 1 5 (by decide)
  have hLA : l.leftStack ≠ l.accept := h 1 3 (by decide)
  have hLS : l.leftStack ≠ l.rightStack := h 1 2 (by decide)
  have hSR : l.rightStack ≠ l.run := h 2 5 (by decide)
  have hSA : l.rightStack ≠ l.accept := h 2 3 (by decide)
  have hAR : l.accept ≠ l.run := h 3 5 (by decide)
  dsimp only
  constructor
  · simp [phaseState_apply, hCq, hCR, hCA, hCS]
  constructor
  · simp [phaseState_apply, hLq, hLC, hLR, hLA, hLS]
  constructor
  · simp [phaseState_apply, hSq, hCS.symm, hSR, hSA]
  · simp [phaseState_apply, hAq, hCA.symm, hAR, hSA.symm]

theorem initState_old_run_zero {l : Layout p} {init q : Fin p} (ok : PhaseLayout l init)
    (hq : q ∈ l.controls) (S : ℝ) : phaseState l q init S l.run = 0 := by
  have hq' : q ≠ l.run := ok.controlSeparate q hq 5
  have hc : l.run ≠ l.carrier := fixed_ne ok 5 0 (by decide)
  have hi : l.run ≠ init := fixed_ne ok 5 4 (by decide)
  have ha : l.run ≠ l.accept := fixed_ne ok 5 3 (by decide)
  have hs : l.run ≠ l.rightStack := fixed_ne ok 5 2 (by decide)
  simp [phaseState_apply, hq'.symm, hc, hi, ha, hs]

theorem runState_reference {l : Layout p} {init q : Fin p} (ok : PhaseLayout l init)
    (hq : q ∈ l.controls) (S : ℝ) : Reference l q (phaseState l q l.run S) := by
  have hc := (runState_fields ok hq S).1
  refine ⟨hq, by rw [hc]; norm_num, ?_, ?_⟩
  · intro j hj
    have h0 : j ≠ l.carrier := ok.controlSeparate j hj 0
    have h2 : j ≠ l.rightStack := ok.controlSeparate j hj 2
    have h3 : j ≠ l.accept := ok.controlSeparate j hj 3
    have h5 : j ≠ l.run := ok.controlSeparate j hj 5
    rw [hc]
    simp [phaseState_apply, h0, h2, h3, h5]
  · intro j hk ha hn
    have h0 : j ≠ l.carrier := fun h => hk (Or.inl h)
    have h2 : j ≠ l.rightStack := fun h => hk (Or.inr (Or.inr h))
    have hq' : j ≠ q := fun h => hn (h.symm ▸ hq)
    rw [hc]
    simp [phaseState_apply, base, h0, h2, ha, hq']

/-- At any positive common scale of the loaded INIT state, every branch
guard is zero once the detector outputs lie below the carrier. -/
theorem loaded_init_branch_guard_zero {l : Layout p} {init q : Fin p}
    (ok : PhaseLayout l init) (hq : q ∈ l.controls) (S κ topL topR : ℝ)
    (hκ : 0 ≤ κ) (j : Fin p) (hj : j ∈ l.controls) (hL : topL ≤ κ) (hR : topR ≤ κ) :
    let v := κ • phaseState l q init S
    runGuard (v l.carrier) (v l.run) (v j) topL topR = 0 := by
  have hCI : l.carrier ≠ init := fixed_ne ok 0 4 (by decide)
  have hCR : l.carrier ≠ l.run := fixed_ne ok 0 5 (by decide)
  have hjI : j ≠ init := ok.controlSeparate j hj 4
  have hjR : j ≠ l.run := ok.controlSeparate j hj 5
  have hc : phaseState l q init S l.carrier = 1 := by
    have he := congrFun (phaseCommit_init ok hq S) l.carrier
    simp only [phaseCommit, if_neg hCI, if_neg hCR] at he
    exact he.trans (runState_fields ok hq S).1
  have hctrl : phaseState l q init S j = if j = q then 1 else 0 := by
    have he := congrFun (phaseCommit_init ok hq S) j
    simp only [phaseCommit, if_neg hjI, if_neg hjR] at he
    exact he.trans (((runState_reference ok hq S).control j hj).trans
      (by rw [(runState_fields ok hq S).1]))
  have hctrl' : κ * phaseState l q init S j ≤ κ := by
    rw [hctrl]
    split_ifs <;> simp [hκ]
  simpa only [Pi.smul_apply, smul_eq_mul, hc, mul_one, initState_old_run_zero ok hq S, mul_zero] using
    init_runGuard_zero κ (κ * phaseState l q init S j) topL topR hctrl' hL hR

private theorem reference_total {l : Layout p} {q : Fin p} {v : V p}
    (hv : Reference l q v) : total l v = v l.carrier := by
  unfold total
  calc
    _ = ∑ j : Fin p, if j = q then v l.carrier else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j ∈ l.controls
      · rw [if_pos h, hv.control j h]
      · have hq : j ≠ q := fun he => h (he.symm ▸ hv.active)
        rw [if_neg h, if_neg hq]
    _ = _ := by simp

theorem cleanup_fixes_reference {l : Layout p} {q : Fin p} {v : V p}
    (hv : Reference l q v) (ha : v l.accept = if q ∈ l.accepting then v l.carrier else 0) :
    clean l v = v := by
  have hnear : ∀ j ∈ l.controls,
      |v j - (if j = q then v l.carrier else 0)| ≤ v l.carrier/8 := by
    intro j hj
    rw [hv.control j hj, sub_self, abs_zero]
    exact div_nonneg hv.positive.le (by norm_num)
  have ht : v l.carrier/2 < total l v := by
    rw [reference_total hv]
    linarith [hv.positive]
  funext j
  by_cases hk : kept l j
  · exact clean_preserves l v j hk
  · by_cases hj : j = l.accept
    · subst j
      exact (accept_of_plateau l v q hk hv.positive hnear).trans ha.symm
    · by_cases hc : j ∈ l.controls
      · rw [show clean l v j = controlGate (v l.carrier) (v j) by simp [clean, hk, hj, hc],
          controls_of_plateau l v q hv.positive hnear j hc, hv.control j hc]
      · have hnear' : |v j - base l j * v l.carrier| < 2*v l.carrier := by
          rw [hv.other j hk hj hc, sub_self, abs_zero]
          exact mul_pos two_pos hv.positive
        exact (clean_other_plateau l v j hk hj hc hv.positive ht hnear').trans (hv.other j hk hj hc).symm

theorem cleanup_fixes_zero (l : Layout p) : clean l (0 : V p) = 0 := by
  funext j
  simp [clean, controlGate, eraseGate, total]

theorem cleanup_entrance_after_init_commit [NeZero p] {l : Layout p} {init q : Fin p}
    (ok : PhaseLayout l init) (hq : q ∈ l.controls) (S eps κ : ℝ)
    (heps : 0 < eps) (hκ : 0 < κ) (hκ2 : κ⁻¹ ^ 2 ≤ 2)
    (hm : halfMoment (phaseState l q l.run S) ≤ 1) :
    let v := phaseCommit l init (phaseState l q init S)
    let w := halfDiff (lnEps eps (fun _ => 1) (fun _ => 0) (κ • pair v))
    Reference l q w ∧ 1 / (2 + 2*eps) ≤ w l.carrier := by
  dsimp only
  rw [phaseCommit_init ok hq S]
  exact reference_after_layerNorm l q _ eps κ (runState_reference ok hq S)
    (runState_fields ok hq S).1 heps hκ hκ2 hm

/-- The B.4 block after commit keeps the RUN state and scales all its
coordinates together. The entry scale is the one after the target commit. -/
theorem cleanup_after_init_commit [NeZero p] {l : Layout p} {init q : Fin p}
    (ok : PhaseLayout l init) (hq : q ∈ l.controls) (S eps K κ : ℝ)
    (heps : 0 < eps) (hK : 0 < K) (hκ : 0 < κ) :
    let v := phaseCommit l init (phaseState l q init S)
    let w := phaseState l q l.run S
    ∃ κ' : ℝ,
      lnEps eps (fun _ => 1) (fun _ => 0)
        (residual l K (lnEps eps (fun _ => 1) (fun _ => 0) (κ • pair v))) =
        κ' • pair w ∧ 0 < κ' ∧
      κ'⁻¹ ^ 2 = halfMoment w + eps / K^2 * (halfMoment w + eps * κ⁻¹ ^ 2) := by
  have hv := runState_reference ok hq S
  obtain ⟨hh, _, _, ha⟩ := runState_fields ok hq S
  have hacc : phaseState l q l.run S l.accept =
      (if q ∈ l.accepting then phaseState l q l.run S l.carrier else 0) := by
    rw [hh]
    exact ha
  dsimp only
  rw [phaseCommit_init ok hq S]
  obtain ⟨κ', hout, hpos, hrec⟩ := block_A7_A5 (cleanA l) (cleanC l) (cleanD l)
    (phaseState l q l.run S) eps K κ heps hK hκ
  rw [clean_realized, cleanup_fixes_reference hv hacc] at hout hrec
  exact ⟨κ', hout, hpos, hrec⟩

#print axioms init_runGuard_zero
#print axioms matching_runGuard
#print axioms init_stackDelta_zero
#print axioms init_control_unchanged
#print axioms phaseMatrix_apply
#print axioms phaseCommit_init
#print axioms runState_fields
#print axioms initState_old_run_zero
#print axioms runState_reference
#print axioms loaded_init_branch_guard_zero
#print axioms cleanup_fixes_reference
#print axioms cleanup_fixes_zero
#print axioms cleanup_entrance_after_init_commit
#print axioms cleanup_after_init_commit

end
end CoconutDecember.PEEOSPhase
