import PERunCommit
import PERunStack
import PETargetEOS

/-! A.2/A.7/B.4: the existing three rational target groups on a
legal RUN configuration and on a paired comparison with nearby stacks. -/
namespace CoconutDecember.PERunStep
open scoped BigOperators
open A7 PECleanup PEEOSPhase PETargetEOS
open PERunCommit PETargetCommit

variable {p m s : ℕ}

/-- The old control and the two old top markers determine the table row.
A blank symbol is a positive digit, distinct from the empty marker. -/
def Matches {l : Layout p} (w : Wiring l m s) (q : Fin p)
    (left right : Fin (m+1)) (j : Fin s) : Prop :=
  w.selector.control j = q ∧ w.leftDigit j = left ∧ w.rightDigit j = right

structure TransitionTable {l : Layout p} (w : Wiring l m s) where
  branch : {q : Fin p // q ∈ l.controls} → Fin (m+1) → Fin (m+1) → Fin s
  branch_iff : ∀ q left right j, Matches w q.val left right j ↔ j = branch q left right
  next_mem : ∀ j, (w.rules j).nextControl ∈ l.controls
  blank_pos : 0 < w.blank
  blank_le : w.blank ≤ m
  write_pos : ∀ j, 0 < (w.rules j).write
  write_le : ∀ j, (w.rules j).write ≤ m

noncomputable def stackRadius (m : ℕ) : ℝ :=
  PETargetDetect.buffer m / (2 * PETargetDetect.stackBase m)

theorem stackRadius_pos (m : ℕ) : 0 < stackRadius m :=
  div_pos (PETargetDetect.buffer_pos m) (mul_pos two_pos (PETargetDetect.stackBase_pos m))

/-- The paper's A.7 radius lies within the commit matrix's box [-1,1].
A legal stack reference lies in [0,U]. -/
theorem nearby_stack_abs_le_one (m : ℕ) (x S : ℝ)
    (hS : 0 ≤ S ∧ S ≤ PETargetDetect.stackCap m) (hx : |x-S| ≤ stackRadius m) :
    |x| ≤ 1 := by
  have hbase : (2:ℝ) ≤ PETargetDetect.stackBase m := by
    unfold PETargetDetect.stackBase
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    linarith
  have hcap := PETargetDetect.stackCap_lt_half m
  have hcap0 := PETargetDetect.stackCap_nonneg m
  have hrad : stackRadius m ≤ 1/4 := by
    unfold stackRadius
    apply (div_le_iff₀ (mul_pos two_pos (PETargetDetect.stackBase_pos m))).2
    unfold PETargetDetect.buffer
    linarith
  calc
    _ ≤ |x-S| + |S| := by
      simpa only [sub_add_cancel] using abs_add_le (x-S) S
    _ ≤ stackRadius m + PETargetDetect.stackCap m :=
      add_le_add hx (by simpa only [abs_of_nonneg hS.1] using hS.2)
    _ ≤ 1 := by linarith

theorem run_fields {l : Layout p} {init q : Fin p} (ok : PhaseLayout l init)
    (hq : q ∈ l.controls) (left right : ℝ) :
    let v := runState l q left right
    v l.carrier = 1 ∧ v l.leftStack = left ∧ v l.rightStack = right ∧ v l.run = 1 ∧
      (∀ j ∈ l.controls, v j = unit q j) ∧
      v l.accept = if q ∈ l.accepting then 1 else 0 := by
  obtain ⟨hc, hl, hr, hrun, ha⟩ := PERunCommit.runState_fields ok hq left right
  have href := PERunCommit.runState_reference ok hq left right
  refine ⟨hc, hl, hr, hrun, ?_, ha⟩
  intro j hj
  rw [href.control j hj, hc]
  rfl

theorem run_state_bounds {l : Layout p} {init q : Fin p} (ok : PhaseLayout l init)
    (hq : q ∈ l.controls) (left right : ℝ) (hL : |left| ≤ 1) (hR : |right| ≤ 1) :
    ∀ j, |runState l q left right j| ≤ 1 := by
  obtain ⟨hc, hl, hr, _, hctl, ha⟩ := run_fields ok hq left right
  have href := PERunCommit.runState_reference ok hq left right
  intro j
  by_cases hk : kept l j
  · rcases hk with hj | hj | hj <;> subst j
    · simp [hc]
    · rwa [hl]
    · rwa [hr]
  · by_cases hj : j = l.accept
    · subst j
      rw [ha]
      split_ifs <;> norm_num
    · by_cases hmem : j ∈ l.controls
      · rw [hctl j hmem]
        unfold unit
        split_ifs <;> norm_num
      · rw [href.other j hk hj hmem, hc, mul_one]
        unfold base
        split_ifs <;> norm_num

noncomputable def targetLogical {l : Layout p} (w : Wiring l m s) (init : Fin p)
    (x : V p) : V p :=
  (w.commit init).logical (w.select.logical (w.detect.logical x))

/-- On the buffered top plateaus, the three actual group matrices select
the prescribed old-control branch and evaluate both candidates on the
incoming numerical stack ratios. No absolute position is involved. -/
theorem logical_run_near {l : Layout p} (w : Wiring l m s) (tbl : TransitionTable w)
    {init q : Fin p} (ok : PhaseLayout l init) (hq : q ∈ l.controls)
    (Lref Rref left right : ℝ) (u v : Fin (m+1))
    (hlegL : PETargetDetect.legalTop m Lref u) (hlegR : PETargetDetect.legalTop m Rref v)
    (hbL : 0 ≤ Lref ∧ Lref ≤ PETargetDetect.stackCap m)
    (hbR : 0 ≤ Rref ∧ Rref ≤ PETargetDetect.stackCap m)
    (hnearL : |left-Lref| ≤ stackRadius m) (hnearR : |right-Rref| ≤ stackRadius m) :
    let active := tbl.branch ⟨q,hq⟩ u v
    let t := w.rules active
    let B : ℝ := PETargetDetect.stackBase m
    let z := runState l q left right
    (targetLogical w init z = runState l t.nextControl
      (candidate B w.blank t 1 left right false) (candidate B w.blank t 1 left right true)) ∧
      (∀ i, |z i| ≤ 1) ∧ (∀ i, |w.detect.logical z i| ≤ 1) ∧
      ∀ i, |w.select.logical (w.detect.logical z) i| ≤ 1 := by
  dsimp only
  let a := tbl.branch ⟨q,hq⟩ u v
  let B : ℚ := PETargetDetect.stackBase m
  let z := runState l q left right
  let x := w.detect.logical z
  let y := w.select.logical x
  have hMatch : Matches w q u v a := (tbl.branch_iff ⟨q,hq⟩ u v a).2 rfl
  obtain ⟨hc,hl,hr,hRun,hControl,hAccept⟩ := run_fields ok hq left right
  have hc' : z l.carrier = 1 := hc
  have hl' : z l.leftStack = left := hl
  have hr' : z l.rightStack = right := hr
  have hcarrier : PETargetCommit.persistent l l.carrier := Or.inl (Or.inl rfl)
  have hleft : PETargetCommit.persistent l l.leftStack := Or.inl (Or.inr (Or.inl rfl))
  have hright : PETargetCommit.persistent l l.rightStack := Or.inl (Or.inr (Or.inr rfl))
  have hcX : x l.carrier = 1 := (detect_frame w z _ (Or.inl hcarrier)).trans hc
  have hpX : x l.run = x l.carrier := (detect_frame w z _ (Or.inr rfl)).trans (hRun.trans hcX.symm)
  have hdetL (d : Fin (m+1)) : x (w.detector.out (0,d)) = if d=u then 1 else 0 := by
    change w.detect.logical z (w.detector.out (0,d)) = _
    rw [detect_eq, PETargetDetect.detectorQ_slot, w.carrier_eq, w.left_eq, hc', hl']
    exact PETargetDetect.indicator_scaled_near m d u 1 left Lref zero_lt_one hlegL
      (by simpa only [div_one, stackRadius] using hnearL)
  have hdetR (d : Fin (m+1)) : x (w.detector.out (1,d)) = if d=v then 1 else 0 := by
    change w.detect.logical z (w.detector.out (1,d)) = _
    rw [detect_eq, PETargetDetect.detectorQ_slot, w.carrier_eq, w.right_eq, hc', hr']
    exact PETargetDetect.indicator_scaled_near m d v 1 right Rref zero_lt_one hlegR
      (by simpa only [div_one, stackRadius] using hnearR)
  have hraw (i : Fin s) : y (w.selector.out i) = if i=a then 1 else 0 := by
    change w.select.logical x (w.selector.out i) = _
    rw [select_eq]
    have hCtrl : x (w.selector.control i) =
        if decide (w.selector.control i = q) then x l.carrier else 0 := by
      have h : x (w.selector.control i) = z (w.selector.control i) :=
        detect_frame w z _ (Or.inl (Or.inr (Or.inr (w.control_mem i))))
      have hv : z (w.selector.control i) = unit q (w.selector.control i) := hControl _ (w.control_mem i)
      rw [h, hv, hcX]
      simp only [unit, decide_eq_true_eq]
    have hL : x (w.selector.leftTop i) = if decide (w.leftDigit i=u) then x l.carrier else 0 := by
      rw [w.leftTop_eq, hdetL, hcX]
      simp only [decide_eq_true_eq]
    have hR : x (w.selector.rightTop i) = if decide (w.rightDigit i=v) then x l.carrier else 0 := by
      rw [w.rightTop_eq, hdetR, hcX]
      simp only [decide_eq_true_eq]
    rw [PETargetSelect.logical_run_slot l w.selector x i (hcX ▸ zero_le_one) hpX _ _ _ hCtrl hL hR, hcX]
    have hm : (w.selector.control i = q ∧ w.leftDigit i = u) ∧ w.rightDigit i = v ↔ i = a := by
      simpa only [Matches, and_assoc] using tbl.branch_iff ⟨q,hq⟩ u v i
    simp only [Bool.and_eq_true, decide_eq_true_eq, hm]
  have hframe (j : Fin p) (hj : PETargetCommit.persistent l j) : y j = z j := by
    change w.select.logical x j = _
    rw [select_eq, PETargetSelect.logical_preserve l w.selector x j (w.selFrame j hj)]
    exact detect_frame w z j (Or.inl hj)
  have hcy : y l.carrier = 1 := (hframe _ hcarrier).trans hc
  have hly : y l.leftStack = left := (hframe _ hleft).trans hl
  have hry : y l.rightStack = right := (hframe _ hright).trans hr
  have hold : (w.rules a).oldControl = q := (w.control_eq a).trans hMatch.1
  have hold_mem : (w.rules a).oldControl ∈ l.controls := hold ▸ hq
  have hctrlY j (hj : j ∈ l.controls) : y j = unit (w.rules a).oldControl j := by
    rw [hframe j (Or.inr (Or.inr hj)), hold]
    exact hControl j hj
  have haccY : y l.accept = if (w.rules a).oldControl ∈ l.accepting then 1 else 0 := by
    rw [hframe _ (Or.inr (Or.inl rfl)), hold]
    exact hAccept
  have hsel : y (w.rules a).selector = 1 := by rw [w.selected_eq, hraw, if_pos rfl]
  have hzero i (hi : i ≠ a) : y (w.rules i).selector = 0 := by rw [w.selected_eq, hraw, if_neg hi]
  have hstack j (hj : kept l j) : |y j| ≤ 1 := by
    rcases hj with hj | hj | hj <;> subst j
    · simp [hcy]
    · rw [hly]
      exact nearby_stack_abs_le_one m left Lref hbL hnearL
    · rw [hry]
      exact nearby_stack_abs_le_one m right Rref hbR hnearR
  have hbZ : ∀ i, |z i| ≤ 1 := run_state_bounds ok hq left right
    (nearby_stack_abs_le_one m left Lref hbL hnearL) (nearby_stack_abs_le_one m right Rref hbR hnearR)
  have hbX (i : Fin p) : |x i| ≤ 1 := by
    by_cases hi : i ∈ PETargetDetect.outputSlots w.detector
    · obtain ⟨⟨side,d⟩, _, rfl⟩ := Finset.mem_image.mp hi
      fin_cases side
      · change |x (w.detector.out (0,d))| ≤ 1
        rw [hdetL]
        split_ifs <;> norm_num
      · change |x (w.detector.out (1,d))| ≤ 1
        rw [hdetR]
        split_ifs <;> norm_num
    · change |w.detect.logical z i| ≤ 1
      rw [detect_eq, PETargetDetect.detectorQ_preserves w.detector z i hi]
      exact hbZ i
  have hbY (i : Fin p) : |y i| ≤ 1 := by
    by_cases hi : ∃ j, i = w.selector.out j
    · obtain ⟨j,rfl⟩ := hi
      rw [hraw]
      split_ifs <;> norm_num
    · change |w.select.logical x i| ≤ 1
      rw [select_eq, PETargetSelect.logical_preserve l w.selector x i (fun j h => hi ⟨j,h⟩)]
      exact hbX i
  refine ⟨?_, hbZ, hbX, hbY⟩
  change (w.commit init).logical y = _
  rw [commit_eq]
  have hh := PERunCommit.logical_run l init B w.blank w.rules a y ok
    hold_mem hcy hctrlY haccY hsel hzero hstack
  have hB : (B:ℝ) = PETargetDetect.stackBase m := by simp [B, PETargetDetect.stackBase]
  rw [hcy, hly, hry, hB] at hh
  exact hh

def symbolOfDigit (d : ℕ) (hd : 0 < d) (hmax : d ≤ m) : PERunStack.Symbol m :=
  ⟨d-1, by omega⟩

theorem digit_symbolOfDigit (d : ℕ) (hd : 0 < d) (hmax : d ≤ m) :
    PERunStack.digit (symbolOfDigit d hd hmax) = d := by
  change d-1+1 = d
  omega

def TransitionTable.blank {l : Layout p} {w : Wiring l m s} (tbl : TransitionTable w) :
    PERunStack.Symbol m := symbolOfDigit w.blank tbl.blank_pos tbl.blank_le

def TransitionTable.written {l : Layout p} {w : Wiring l m s} (tbl : TransitionTable w) (a : Fin s) :
    PERunStack.Symbol m := symbolOfDigit (w.rules a).write (tbl.write_pos a) (tbl.write_le a)

/-- Simultaneous list update selected by the old state and top markers.
The empty marker is kept separate from the fixed blank symbol. -/
def TransitionTable.step {l : Layout p} {w : Wiring l m s} (tbl : TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (left right : PERunStack.Stack m) :
    {q : Fin p // q ∈ l.controls} × PERunStack.Stack m × PERunStack.Stack m :=
  let a := tbl.branch q (PERunStack.top left) (PERunStack.top right)
  ⟨⟨(w.rules a).nextControl, tbl.next_mem a⟩,
    PERunStack.moveWords tbl.blank (tbl.written a) (w.rules a).motion left right⟩

/-- The actual three target groups implement one discrete step on any
legal pair of stack words and any target control in the given table. -/
theorem logical_run_words {l : Layout p} (w : Wiring l m s) (tbl : TransitionTable w)
    {init : Fin p} (ok : PhaseLayout l init) (q : {q : Fin p // q ∈ l.controls})
    (left right : PERunStack.Stack m) :
    let v := runState l q.val (PERunStack.encode left) (PERunStack.encode right)
    let next := tbl.step q left right
    targetLogical w init v = runState l next.1.val (PERunStack.encode next.2.1)
      (PERunStack.encode next.2.2) := by
  open PERunStack in
  let a := tbl.branch q (top left) (top right)
  let l₀ : ℝ := PERunStack.encode left
  let r₀ : ℝ := PERunStack.encode right
  have hL0 : |l₀-l₀| ≤ stackRadius m := by simpa only [sub_self, abs_zero] using (stackRadius_pos m).le
  have hR0 : |r₀-r₀| ≤ stackRadius m := by simpa only [sub_self, abs_zero] using (stackRadius_pos m).le
  have h := (logical_run_near w tbl ok q.property l₀ r₀ l₀ r₀
    (PERunStack.top left) (PERunStack.top right) (PERunStack.encode_legal left) (PERunStack.encode_legal right)
    (PERunStack.encode_bounds left) (PERunStack.encode_bounds right) hL0 hR0).1
  have hmatch := (tbl.branch_iff q (PERunStack.top left) (PERunStack.top right) a).2 rfl
  have hu := (w.ruleLeft_eq a).trans (congrArg Fin.val hmatch.2.1)
  have hv := (w.ruleRight_eq a).trans (congrArg Fin.val hmatch.2.2)
  have hb : PERunStack.digit tbl.blank = w.blank := digit_symbolOfDigit _ _ _
  have hw : (w.rules a).write = PERunStack.digit (tbl.written a) := (digit_symbolOfDigit _ _ _).symm
  have hleft := PERunStack.candidate_correct tbl.blank (tbl.written a) (w.rules a) left right 1 hu hv hw false
  have hright := PERunStack.candidate_correct tbl.blank (tbl.written a) (w.rules a) left right 1 hu hv hw true
  simp only [hb, one_mul, Bool.false_eq_true, if_false, if_true] at hleft hright
  dsimp only
  change targetLogical w init (runState l q.val l₀ r₀) = _
  have h' : targetLogical w init (runState l q.val l₀ r₀) = runState l (w.rules a).nextControl
      (candidate (PETargetDetect.stackBase m : ℝ) w.blank (w.rules a) 1 (PERunStack.encode left)
        (PERunStack.encode right) false)
      (candidate (PETargetDetect.stackBase m : ℝ) w.blank (w.rules a) 1 (PERunStack.encode left)
        (PERunStack.encode right) true) := h
  rw [h', hleft, hright]
  rfl

/-- K.1 for the branch chosen by the verified buffered detectors. Both
stack errors are charged using their own old and new word lengths. -/
theorem selected_branch_K1 {l : Layout p} (w : Wiring l m s) (tbl : TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (left right : PERunStack.Stack m)
    (x y : ℝ) (side : Bool) :
    let a := tbl.branch q (PERunStack.top left) (PERunStack.top right)
    let next := tbl.step q left right
    PERunStack.weightedError (if side then next.2.2 else next.2.1)
      (candidate (PETargetDetect.stackBase m : ℝ) w.blank (w.rules a) 1 x y side) ≤
        if side then PERunStack.weightedError right y else PERunStack.weightedError left x := by
  let a := tbl.branch q (PERunStack.top left) (PERunStack.top right)
  have hmatch := (tbl.branch_iff q (PERunStack.top left) (PERunStack.top right) a).2 rfl
  have hu := (w.ruleLeft_eq a).trans (congrArg Fin.val hmatch.2.1)
  have hv := (w.ruleRight_eq a).trans (congrArg Fin.val hmatch.2.2)
  have hb : PERunStack.digit tbl.blank = w.blank := digit_symbolOfDigit _ _ _
  have hw : (w.rules a).write = PERunStack.digit (tbl.written a) := (digit_symbolOfDigit _ _ _).symm
  simpa only [hb, TransitionTable.step, a] using
    PERunStack.candidate_weighted tbl.blank (tbl.written a) (w.rules a) left right x y hu hv hw side

/-- A selected branch remains inside the radius needed for the scale
recurrence. The reference candidate is a genuine finite stack word. -/
theorem selected_candidate_abs_le_one {l : Layout p} (w : Wiring l m s) (tbl : TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (left right : PERunStack.Stack m)
    (x y : ℝ) (side : Bool) (hL : |x-PERunStack.encode left| ≤ stackRadius m)
    (hR : |y-PERunStack.encode right| ≤ stackRadius m) :
    let a := tbl.branch q (PERunStack.top left) (PERunStack.top right)
    |candidate (PETargetDetect.stackBase m : ℝ) w.blank (w.rules a) 1 x y side| ≤ 1 := by
  let a := tbl.branch q (PERunStack.top left) (PERunStack.top right)
  let B : ℝ := PETargetDetect.stackBase m
  let Lref : ℝ := PERunStack.encode left
  let Rref : ℝ := PERunStack.encode right
  let val := candidate B w.blank (w.rules a) 1 x y side
  let ref := candidate B w.blank (w.rules a) 1 Lref Rref side
  have hmatch := (tbl.branch_iff q (PERunStack.top left) (PERunStack.top right) a).2 rfl
  have hu := (w.ruleLeft_eq a).trans (congrArg Fin.val hmatch.2.1)
  have hv := (w.ruleRight_eq a).trans (congrArg Fin.val hmatch.2.2)
  have hb : PERunStack.digit tbl.blank = w.blank := digit_symbolOfDigit _ _ _
  have hw : (w.rules a).write = PERunStack.digit (tbl.written a) := (digit_symbolOfDigit _ _ _).symm
  let result := PERunStack.moveWords tbl.blank (tbl.written a) (w.rules a).motion left right
  have hExact : ref = PERunStack.encode (if side then result.2 else result.1) := by
    simpa only [hb, one_mul] using PERunStack.candidate_correct tbl.blank (tbl.written a)
      (w.rules a) left right 1 hu hv hw side
  have hRef : |ref| ≤ PETargetDetect.stackCap m := by
    rw [hExact]
    obtain ⟨hn, hu⟩ := PERunStack.encode_bounds (if side then result.2 else result.1)
    simpa only [abs_of_nonneg hn] using hu
  have hB : 1 ≤ B := by
    have hn : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
    unfold B PETargetDetect.stackBase
    linarith
  have herr : |val-ref| ≤ B * stackRadius m :=
    (PERunStack.candidate_difference_le B hB w.blank (w.rules a) 1 x y Lref Rref side).trans
      (mul_le_mul_of_nonneg_left (max_le hL hR) (zero_le_one.trans hB))
  have hrad : B * stackRadius m ≤ 1/4 := by
    change B * (PETargetDetect.buffer m / (2*B)) ≤ _
    have hn : B ≠ 0 := by positivity
    rw [show B * (PETargetDetect.buffer m / (2*B)) = PETargetDetect.buffer m / 2 by field_simp]
    unfold PETargetDetect.buffer
    linarith [PETargetDetect.stackCap_nonneg m]
  change |val| ≤ 1
  calc
    _ ≤ |val-ref|+|ref| := by simpa only [sub_add_cancel] using abs_add_le (val-ref) ref
    _ ≤ B*stackRadius m + PETargetDetect.stackCap m := add_le_add herr hRef
    _ ≤ 1 := by linarith [PETargetDetect.stackCap_lt_half m]

theorem run_clear {l : Layout p} (q : Fin p) (left right : ℝ)
    (hq : q ∈ l.controls)
    (hLayout : ∀ j, kept l j ∨ j = l.accept ∨ j ∈ l.controls ∨ j = l.run → 5 ≤ j.val) :
    ∀ j : Fin p, j.val < 5 → runState l q left right j = 0 := by
  intro j hj
  obtain ⟨hkeep,hacc,hcontrol,hrun⟩ := leading_reserved l hLayout j hj
  have hc : j ≠ l.carrier := fun h => hkeep (Or.inl h)
  have hl : j ≠ l.leftStack := fun h => hkeep (Or.inr (Or.inl h))
  have hr : j ≠ l.rightStack := fun h => hkeep (Or.inr (Or.inr h))
  have hq' : j ≠ q := fun h => hcontrol (h ▸ hq)
  simp [runState_apply, unit, hc, hl, hr, hacc, hrun, hq']

#print axioms stackRadius_pos
#print axioms nearby_stack_abs_le_one
#print axioms run_fields
#print axioms run_state_bounds
#print axioms logical_run_near
#print axioms logical_run_words
#print axioms selected_branch_K1
#print axioms selected_candidate_abs_le_one
#print axioms run_clear
end CoconutDecember.PERunStep
