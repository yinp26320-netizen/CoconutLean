import PEB4FiniteLayout
import PEFixedCommit

/-! B.4–B.5: the source machine's full dispatch table in the least square half-width. -/
namespace CoconutDecember.PEB4CompactRuleWiring

open PEFixedMachine PEFixedRuleKeys PERunCommit PERunStack PERunStep

variable {q m k : ℕ} {Q Γ : Type*}

abbrev width (q m : ℕ) := PEB4FiniteLayout.width q m (ruleCount q m)

def layout (program : Program q m) : PECleanup.Layout (width q m) :=
  PEB4FiniteLayout.layout (Equiv.refl (Fin q)) m (ruleCount q m) program.accepting

def physicalControl (program : Program q m) (state : Fin q) :
    {j // j ∈ (layout program).controls} :=
  ⟨PEB4FiniteLayout.control (Equiv.refl (Fin q)) m (ruleCount q m) state,
    (PEB4FiniteLayout.control_mem_iff _ program.accepting _).mpr ⟨state, rfl⟩⟩

@[simp] theorem physicalControl_accepting_iff (program : Program q m) (state : Fin q) :
    (physicalControl program state).val ∈ (layout program).accepting ↔
      state ∈ program.accepting :=
  PEB4FiniteLayout.control_accepting_iff _ _ _

/-- The index of a live control slot. Its address starts at the existing PE offset 11. -/
def controlIndex {program : Program q m} (state : {j // j ∈ (layout program).controls}) :
    Fin q where
  val := state.val.val - 11
  isLt := by
    obtain ⟨i, hi⟩ := (PEB4FiniteLayout.control_mem_iff
      (Equiv.refl (Fin q)) program.accepting state.val).mp state.property
    rw [← hi, PEB4FiniteLayout.control_val]
    simp

@[simp] theorem controlIndex_physicalControl (program : Program q m) (state : Fin q) :
    controlIndex (physicalControl program state) = state := by
  apply Fin.ext
  change (PEB4FiniteLayout.control (Equiv.refl (Fin q)) m (ruleCount q m) state).val - 11 =
    state.val
  simp [PEB4FiniteLayout.control_val]

@[simp] theorem physicalControl_controlIndex {program : Program q m}
    (state : {j // j ∈ (layout program).controls}) :
    physicalControl program (controlIndex state) = state := by
  obtain ⟨i, hi⟩ := (PEB4FiniteLayout.control_mem_iff
    (Equiv.refl (Fin q)) program.accepting state.val).mp state.property
  have he : physicalControl program i = state := Subtype.ext hi
  rw [← he, controlIndex_physicalControl]

def rules (program : Program q m) (i : Fin (ruleCount q m)) :
    PEB4FiniteLayout.Rule (Fin q) m :=
  let tags := key q m i
  let output := program.branch tags.1 tags.2.1 tags.2.2
  ⟨tags.1, output.next, tags.2.1, tags.2.2, output.write.succ, output.motion⟩

def wiring (program : Program q m) :
    PETargetEOS.Wiring (layout program) m (ruleCount q m) :=
  PEB4FiniteLayout.wiring (Equiv.refl (Fin q)) program.accepting
    (PEFixedCommit.blankDigit program) (rules program)

/-- All tags, including the empty tags, occur exactly once for each live control. -/
def table (program : Program q m) : TransitionTable (wiring program) where
  branch state left right := (key q m).symm (controlIndex state, left, right)
  branch_iff state left right i := by
    change (physicalControl program (key q m i).1).val = state.val ∧
      (key q m i).2.1 = left ∧ (key q m i).2.2 = right ↔
      i = (key q m).symm (controlIndex state, left, right)
    rw [← key_eq_iff]
    constructor
    · rintro ⟨hstate, hl, hr⟩
      have hs := congrArg (controlIndex (program := program)) (Subtype.ext hstate :
        physicalControl program (key q m i).1 = state)
      rw [controlIndex_physicalControl] at hs
      exact Prod.ext hs (Prod.ext hl hr)
    · rintro h
      rw [h, physicalControl_controlIndex]
      exact ⟨rfl, rfl, rfl⟩
  next_mem i := (physicalControl program (rules program i).nextControl).property
  blank_pos := PEFixedCommit.blankDigit_pos program
  blank_le := PEFixedCommit.blankDigit_le program
  write_pos i := Nat.succ_pos _
  write_le i :=
    Nat.succ_le_of_lt (program.branch (key q m i).1 (key q m i).2.1
      (key q m i).2.2).write.isLt

@[simp] theorem branch_key (program : Program q m) (state : Fin q) (left right : Fin (m+1)) :
    key q m ((table program).branch (physicalControl program state) left right) =
      (state, left, right) := by
  change key q m ((key q m).symm (controlIndex (physicalControl program state), left, right)) = _
  rw [Equiv.apply_symm_apply, controlIndex_physicalControl]

@[simp] theorem table_blank (program : Program q m) : (table program).blank = program.blank :=
  PEFixedCommit.symbolOfDigit_succ _ _ _

@[simp] theorem table_written (program : Program q m) (i : Fin (ruleCount q m)) :
    (table program).written i = (program.branch (key q m i).1
      (key q m i).2.1 (key q m i).2.2).write :=
  PEFixedCommit.symbolOfDigit_succ _ _ _

def physicalConfig (program : Program q m) (c : Configuration q m) :
    {j // j ∈ (layout program).controls} × Stack m × Stack m :=
  ⟨physicalControl program c.1, c.2⟩

def readConfig (program : Program q m)
    (c : {j // j ∈ (layout program).controls} × Stack m × Stack m) : Configuration q m :=
  ⟨controlIndex c.1, c.2⟩

@[simp] theorem readConfig_physicalConfig (program : Program q m) (c : Configuration q m) :
    readConfig program (physicalConfig program c) = c := by
  simp [readConfig, physicalConfig]

theorem selected_motion (program : Program q m) (c : Configuration q m) :
    ((wiring program).rules
      ((table program).branch (physicalControl program c.1) (top c.2.1) (top c.2.2))).motion =
      (program.active c).motion := by
  let i := (table program).branch (physicalControl program c.1) (top c.2.1) (top c.2.2)
  change (rules program i).motion = _
  simp [rules, i, Program.active]

theorem table_step (program : Program q m) (c : Configuration q m) :
    (table program).step (physicalControl program c.1) c.2.1 c.2.2 =
      physicalConfig program (program.step c) := by
  let i := (table program).branch (physicalControl program c.1) (top c.2.1) (top c.2.2)
  have hk : key q m i = (c.1, top c.2.1, top c.2.2) := branch_key program _ _ _
  refine Prod.ext (Subtype.ext ?_) ?_
  · change (physicalControl program (rules program i).nextControl).val =
      (physicalControl program (program.active c).next).val
    simp [rules, hk, Program.active]
  · change moveWords (table program).blank ((table program).written i)
      (rules program i).motion c.2.1 c.2.2 = _
    rw [table_blank, table_written]
    simp [rules, hk, physicalConfig, Program.step, Program.active]

noncomputable def logicalConfig (program : Program q m) (c : Configuration q m) :
    Fin (width q m) → ℝ :=
  runState (layout program) (physicalControl program c.1).val (encode c.2.1) (encode c.2.2)

theorem detector_values (program : Program q m) (c : Configuration q m) (d : Fin (m+1)) :
    let w := wiring program
    let x := w.detect.logical (logicalConfig program c)
    x (w.detector.out (0,d)) = (if d = top c.2.1 then 1 else 0) ∧
      x (w.detector.out (1,d)) = (if d = top c.2.2 then 1 else 0) := by
  let w := wiring program
  let z := logicalConfig program c
  have ok := PEB4FiniteLayout.phaseLayout (m := m) (s := ruleCount q m)
    (Equiv.refl (Fin q)) program.accepting
  obtain ⟨hc, hl, hr, _, _, _⟩ := run_fields ok (physicalControl program c.1).property
    (encode c.2.1) (encode c.2.2)
  change z (layout program).carrier = 1 at hc
  change z (layout program).leftStack = encode c.2.1 at hl
  change z (layout program).rightStack = encode c.2.2 at hr
  change w.detect.logical z (w.detector.out (0,d)) = _ ∧
    w.detect.logical z (w.detector.out (1,d)) = _
  constructor
  · rw [PETargetEOS.detect_eq, PETargetDetect.detectorQ_slot, w.carrier_eq, w.left_eq, hc, hl]
    exact PETargetDetect.indicator_near m d _ _ _ (encode_legal _) (by
      rw [sub_self, abs_zero]
      exact (stackRadius_pos m).le)
  · rw [PETargetEOS.detect_eq, PETargetDetect.detectorQ_slot, w.carrier_eq, w.right_eq, hc, hr]
    exact PETargetDetect.indicator_near m d _ _ _ (encode_legal _) (by
      rw [sub_self, abs_zero]
      exact (stackRadius_pos m).le)

/-- The actual selector writes exactly the flag indexed by the old state and both stack tops. -/
theorem selector_value (program : Program q m) (c : Configuration q m) (i : Fin (ruleCount q m)) :
    let w := wiring program
    let row := (table program).branch (physicalControl program c.1) (top c.2.1) (top c.2.2)
    w.select.logical (w.detect.logical (logicalConfig program c)) (w.selector.out i) =
      if i = row then 1 else 0 := by
  let l := layout program
  let w := wiring program
  let z := logicalConfig program c
  let x := w.detect.logical z
  let state := physicalControl program c.1
  let row := (table program).branch state (top c.2.1) (top c.2.2)
  have ok := PEB4FiniteLayout.phaseLayout (m := m) (s := ruleCount q m)
    (Equiv.refl (Fin q)) program.accepting
  obtain ⟨hc, _, _, hr, hControl, _⟩ := run_fields ok state.property
    (encode c.2.1) (encode c.2.2)
  have hc' : x l.carrier = 1 :=
    (PETargetEOS.detect_frame w z _ (Or.inl (Or.inl (Or.inl rfl)))).trans hc
  have hr' : x l.run = x l.carrier :=
    (PETargetEOS.detect_frame w z _ (Or.inr rfl)).trans (hr.trans hc'.symm)
  have hCtrl : x (w.selector.control i) =
      if decide (w.selector.control i = state.val) then x l.carrier else 0 := by
    have hf := PETargetEOS.detect_frame w z _ (Or.inl (Or.inr (Or.inr (w.control_mem i))))
    change x (w.selector.control i) = z (w.selector.control i) at hf
    have hv : z (w.selector.control i) = PECleanup.unit state.val (w.selector.control i) :=
      hControl _ (w.control_mem i)
    rw [hf, hv, hc']
    simp only [PECleanup.unit, decide_eq_true_eq]
  have hL : x (w.selector.leftTop i) =
      if decide (w.leftDigit i = top c.2.1) then x l.carrier else 0 := by
    have hd : x (w.detector.out (0, w.leftDigit i)) = (if w.leftDigit i = top c.2.1 then 1 else 0) :=
      (detector_values program c (w.leftDigit i)).1
    rw [w.leftTop_eq, hd, hc']
    simp only [decide_eq_true_eq]
  have hR : x (w.selector.rightTop i) =
      if decide (w.rightDigit i = top c.2.2) then x l.carrier else 0 := by
    have hd : x (w.detector.out (1, w.rightDigit i)) = (if w.rightDigit i = top c.2.2 then 1 else 0) :=
      (detector_values program c (w.rightDigit i)).2
    rw [w.rightTop_eq, hd, hc']
    simp only [decide_eq_true_eq]
  change w.select.logical x (w.selector.out i) = if i = row then 1 else 0
  rw [PETargetEOS.select_eq,
    PETargetSelect.logical_run_slot l w.selector x i (hc' ▸ zero_le_one) hr' _ _ _ hCtrl hL hR, hc']
  have hm : (w.selector.control i = state.val ∧ w.leftDigit i = top c.2.1) ∧
      w.rightDigit i = top c.2.2 ↔ i = row := by
    simpa only [Matches, and_assoc] using (table program).branch_iff state (top c.2.1) (top c.2.2) i
  simp only [Bool.and_eq_true, decide_eq_true_eq, hm]

/-- The actual detect, select and commit groups implement the same step. -/
theorem logical_step (program : Program q m) (c : Configuration q m) :
    targetLogical (wiring program) (PEB4FiniteLayout.initSlot q m (ruleCount q m))
      (logicalConfig program c) = logicalConfig program (program.step c) := by
  simpa only [logicalConfig, table_step, physicalConfig] using
    logical_run_words (wiring program) (table program)
      (PEB4FiniteLayout.phaseLayout (Equiv.refl (Fin q)) program.accepting)
      (physicalControl program c.1) c.2.1 c.2.2

/-- Decode the actual compact successor, using the motion of the row selected
by that same table. The equality includes the integer head and the entire tape. -/
theorem machine_step [DecidableEq Γ] (machine : Machine Q Γ) (eQ : Q ≃ Fin q)
    (eΓ : Γ ≃ Fin k) (head : ℤ) (c : Configuration q (k+2)) :
    let program := machine.compileWith eQ eΓ
    let tbl := table program
    let state := physicalControl program c.1
    let row := tbl.branch state (top c.2.1) (top c.2.2)
    let next := tbl.step state c.2.1 c.2.2
    machine.step (machine.decodeWith eQ eΓ head c) =
      machine.decodeWith eQ eΓ (head + displacement ((wiring program).rules row).motion)
        (readConfig program next) := by
  dsimp only
  rw [table_step, readConfig_physicalConfig, selected_motion]
  exact machine.step_decodeWith eQ eΓ head c

theorem machine_initial_accepting_iff [DecidableEq Γ] (machine : Machine Q Γ)
    (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k) :
    let program := machine.compileWith eQ eΓ
    (physicalControl program program.initial).val ∈ (layout program).accepting ↔
      machine.initial ∈ machine.accepting := by
  dsimp only
  rw [physicalControl_accepting_iff, Machine.accept_compileWith]
  simp [Machine.compileWith]

end CoconutDecember.PEB4CompactRuleWiring
