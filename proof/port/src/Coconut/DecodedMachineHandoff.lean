import Coconut.Machine
import Coconut.RobustCodeStackDecode

/-! Appendix F.5, Lemma F.9, p. 104. A logical handoff at carrier value
one. The work-slot and tape-head index types describe the caller's loading
workspace. The target read is evaluated on the old Machine.Encoded value. -/
noncomputable section
namespace Coconut.DecodedMachineHandoff

open Machine

inductive Phase
  | cleanup | install | idle
  deriving DecidableEq

structure Registers (q workSlots tapeHeads : ℕ) where
  target : Encoded q
  phase : Phase
  accept : ℝ
  work : Fin workSlots → ℝ
  heads : Fin tapeHeads → ℕ
  initFlag : ℝ
  carrier : ℝ

def accepted {q : ℕ} (A : Finset (Fin q)) (a : Fin q) : ℝ :=
  if a ∈ A then 1 else 0

def acceptFromControl {q : ℕ} (A : Finset (Fin q)) (x : Encoded q) : ℝ :=
  ∑ i ∈ A, x.control i

private theorem acceptFromControl_encode {q m : ℕ} (A : Finset (Fin q)) (c : Config q m) :
    acceptFromControl A (encodeConfig c) = accepted A c.state := by
  simp [acceptFromControl, encodeConfig, oneHot, accepted]

/-- Wrap the loader exit before resetting its remaining work and heads.
The scalar F.8 decoder has already cleared its two local scratch slots. -/
def loaderExit {q w t : ℕ} (d : RobustCodeStackDecode.Registers)
    (work : Fin w → ℝ) (heads : Fin t → ℕ) (initFlag : ℝ) : Registers q w t :=
  ⟨⟨fun _ => 0, d.leftStack, d.rightStack⟩, .cleanup, 0, work, heads, initFlag, 1⟩

/-- The decoded and empty sources take this same cleanup step. -/
def cleanup {q w t : ℕ} (s : Registers q w t) : Registers q w t :=
  { s with phase := .install, work := fun _ => 0, heads := fun _ => 0 }

/-- Install the one-hot start control and its acceptance bit. -/
def install {q w t : ℕ} (A : Finset (Fin q)) (q0 : Fin q)
    (s : Registers q w t) : Registers q w t :=
  { s with
    target := { s.target with control := oneHot q0 }
    phase := .idle
    accept := accepted A q0 }

def dormant {q m : ℕ} (l r : List (Fin m)) : Machine.Encoded q :=
  ⟨fun _ => 0, Stack.encode l, Stack.encode r⟩

private theorem flags_dormant {q m : ℕ} (l r : List (Fin m)) (b : Machine.Branch q m) :
    Machine.flag (dormant (q := q) l r) b = 0 := by
  simp only [Machine.flag, dormant, Machine.detector_tag, zero_add]
  apply relu_of_nonpos
  split_ifs <;> norm_num

def targetEnabled {q m : ℕ} (x : Machine.Encoded q) : Prop :=
  ∃ b : Machine.Branch q m, Machine.flag x b = 1

private theorem enabled_encode {q m : ℕ} (c : Machine.Config q m) :
    targetEnabled (m := m) (Machine.encodeConfig c) := by
  exact ⟨Machine.active c, by simp [Machine.flag_encode]⟩

/-- The Boolean result records whether a target instruction ran. Selection
tests the old target register, including on the handoff pass. -/
def pass {q m w t : ℕ} (M : Program q m) (A : Finset (Fin q)) (q0 : Fin q)
    (s : Registers q w t) : Bool × Registers q w t := by
  classical
  exact if targetEnabled (m := m) s.target then
    let next := sourceStep M s.target
    (true, { s with target := next, accept := acceptFromControl A next })
  else
    match s.phase with
    | .cleanup => (false, cleanup s)
    | .install => (false, install A q0 s)
    | .idle => (false, s)

/-- Common two-pass entry: clean the loader workspace, then install the
machine state. Each phase sees the old control, which is still zero. -/
def enter {q m w t : ℕ} (M : Program q m) (A : Finset (Fin q)) (q0 : Fin q)
    (s : Registers q w t) : Registers q w t :=
  (pass M A q0 (pass M A q0 s).2).2

theorem handoff_disabled {q m : ℕ} (l r : List (Fin m)) (b : Branch q m) :
    flag (dormant (q := q) l r) b = 0 :=
  flags_dormant l r b

private theorem dormant_disabled {q m : ℕ} (l r : List (Fin m)) :
    ¬ targetEnabled (m := m) (dormant (q := q) l r) := by
  rintro ⟨b, hb⟩
  rw [handoff_disabled l r b] at hb
  norm_num at hb

/-- Both loader passes suppress target execution. The completed handoff
has the exact machine encoding and the original carrier and flag. -/
theorem enter_spec {q m w t : ℕ} (M : Program q m) (A : Finset (Fin q)) (q0 : Fin q)
    (work : Fin w → ℝ) (heads : Fin t → ℕ) (initFlag : ℝ)
    (exit : RobustCodeStackDecode.Registers) (l r : List (Fin m))
    (hl : exit.leftStack = Stack.encode l) (hr : exit.rightStack = Stack.encode r) :
    let s := loaderExit (q := q) exit work heads initFlag
    let clean := pass M A q0 s
    let handoff := pass M A q0 clean.2
    clean = (false, cleanup s) ∧ handoff.1 = false ∧
    handoff.2 = ⟨encodeConfig ⟨q0, l, r⟩, .idle, accepted A q0,
      fun _ => 0, fun _ => 0, initFlag, 1⟩ := by
  have htarget : (loaderExit (q := q) exit work heads initFlag).target =
      dormant (q := q) l r := by simp [loaderExit, dormant, hl, hr]
  have hold := dormant_disabled (q := q) l r
  have hclean : pass M A q0 (loaderExit exit work heads initFlag) =
      (false, cleanup (loaderExit exit work heads initFlag)) := by
    rw [pass, if_neg (by rw [htarget]; exact hold)]
    rfl
  dsimp only
  rw [hclean]
  refine ⟨rfl, ?_⟩
  change (pass M A q0 (cleanup (loaderExit exit work heads initFlag))).1 = false ∧ _
  have hstill : (cleanup (loaderExit (q := q) exit work heads initFlag)).target =
      dormant (q := q) l r := htarget
  have hinstall : pass M A q0 (cleanup (loaderExit exit work heads initFlag)) =
      (false, install A q0 (cleanup (loaderExit exit work heads initFlag))) := by
    rw [pass, if_neg (by rw [hstill]; exact hold)]
    rfl
  rw [hinstall]
  simp [install, cleanup, loaderExit, encodeConfig, hl, hr]

/-- Actual F.8 exit, after its own scratch cleanup, enters F.9. -/
theorem decoded_handoff {q m n w t : ℕ} (hm : 2 ≤ m) (M : Program q m)
    (A : Finset (Fin q)) (q0 : Fin q) (bits : Fin n → Bool)
    (initial : RobustCodeStackDecode.Registers)
    (hL : initial.leftStack = 0) (hR : initial.rightStack = 0)
    (he : |initial.zcode - BaseFourCodeInit.trueCode bits| < BaseFourCodeInit.codeTolerance n)
    (work : Fin w → ℝ) (heads : Fin t → ℕ) (initFlag : ℝ) :
    let exit := RobustCodeStackDecode.finish (RobustCodeStackDecode.run m n initial).2
    let s := loaderExit exit work heads initFlag
    enter M A q0 s =
      ⟨encodeConfig ⟨q0, [], (List.ofFn bits).map (RobustCodeStackDecode.symbol hm)⟩,
        .idle, accepted A q0, fun _ => 0, fun _ => 0, initFlag, 1⟩ := by
  obtain ⟨hr, hl, _, _⟩ := RobustCodeStackDecode.finish_correct hm bits initial hR he
  exact (enter_spec M A q0 work heads initFlag _ [] _ (hl.trans hL) hr).2.2

/-- C.4's empty stacks give an independent entry into the same passes. -/
def emptyExit : RobustCodeStackDecode.Registers := ⟨0, 0, 0, 0⟩

theorem empty_handoff {q m w t : ℕ} (M : Program q m)
    (A : Finset (Fin q)) (q0 : Fin q) (work : Fin w → ℝ)
    (heads : Fin t → ℕ) (initFlag : ℝ) :
    enter M A q0 (loaderExit emptyExit work heads initFlag) =
      ⟨encodeConfig (⟨q0, [], []⟩ : Config q m), .idle, accepted A q0,
        fun _ => 0, fun _ => 0, initFlag, 1⟩ :=
  (enter_spec M A q0 work heads initFlag emptyExit [] [] rfl rfl).2.2

/-- The next pass with an installed legal configuration runs the actual
symbolic machine transition and writes acceptance for its new control. -/
theorem next_pass {q m w t : ℕ} (M : Program q m) (A : Finset (Fin q))
    (q0 : Fin q) (s : Registers q w t) (c : Config q m)
    (h : s.target = encodeConfig c) :
    pass M A q0 s =
      (true, { s with target := encodeConfig (Machine.step M c),
                      accept := accepted A (Machine.step M c).state }) := by
  rw [pass, if_pos (by rw [h]; exact enabled_encode c), h, sourceStep_encode]
  simp only [acceptFromControl_encode]

/-- A fully composed target read after clearing and installing the state.
The rule here is the rule of the actual initial machine configuration. -/
theorem first_target_pass {q m w t : ℕ} (M : Program q m) (A : Finset (Fin q))
    (q0 : Fin q) (work : Fin w → ℝ) (heads : Fin t → ℕ) (initFlag : ℝ)
    (exit : RobustCodeStackDecode.Registers) (l r : List (Fin m))
    (hl : exit.leftStack = Stack.encode l) (hr : exit.rightStack = Stack.encode r) :
    let installed := enter M A q0 (loaderExit exit work heads initFlag)
    let next := Machine.step M ⟨q0, l, r⟩
    pass M A q0 installed =
      (true, ⟨encodeConfig next, .idle, accepted A next.state,
        fun _ => 0, fun _ => 0, initFlag, 1⟩) := by
  have hi := (enter_spec M A q0 work heads initFlag exit l r hl hr).2.2
  change enter M A q0 (loaderExit exit work heads initFlag) = _ at hi
  dsimp only
  rw [hi]
  exact next_pass M A q0 _ ⟨q0, l, r⟩ rfl

/-- F.9 reference acceptance coordinate at the exported carrier scale. -/
theorem reference_accept {q : ℕ} (A : Finset (Fin q)) (q0 : Fin q)
    (scale : ℝ) (hs : 1/2 ≤ scale) :
    (q0 ∉ A → scale * accepted A q0 = 0) ∧
    (q0 ∈ A → 1/2 ≤ scale * accepted A q0) := by
  constructor
  · intro h
    simp [accepted, h]
  · intro h
    simpa [accepted, h] using hs

-- A nontrivial first instruction separates installation from execution.
private def switchMachine : Program 2 3 where
  blank := 2
  table _ _ := some ⟨1, 0, .stay⟩

-- The empty source accepts on installation and starts the transition only
-- on the next pass, which reaches the rejecting control 1.
example :
    let A : Finset (Fin 2) := {0}
    let out := enter switchMachine A 0
      (loaderExit emptyExit (w := 1) (t := 1) (fun _ => 7) (fun _ => 5) 1)
    out.accept = 1 ∧ out.heads 0 = 0 ∧
      (pass switchMachine A 0 out).1 = true ∧
      (pass switchMachine A 0 out).2.accept = 0 := by
  dsimp only
  rw [empty_handoff]
  refine ⟨by simp [accepted], rfl, ?_⟩
  rw [next_pass switchMachine _ 0 _ (⟨0, [], []⟩ : Config 2 3) rfl]
  exact ⟨rfl, by norm_num [accepted, Machine.step, switchMachine, applyRule]⟩

-- Nonempty input arrives from the F.8 decoder. Its true bit is preserved
-- on the stack while initial q0 rejects. The first instruction then accepts.
example :
    let A : Finset (Fin 2) := {1}
    let d : RobustCodeStackDecode.Registers := ⟨1/2, 0, 0, 0⟩
    let out := enter switchMachine A 0 (loaderExit
      (RobustCodeStackDecode.finish (RobustCodeStackDecode.run 3 1 d).2)
      (w := 1) (t := 1) (fun _ => 7) (fun _ => 5) 1)
    out.target.right = 1/4 ∧ out.accept = 0 ∧ out.work 0 = 0 ∧
      (pass switchMachine A 0 out).2.accept = 1 := by
  dsimp only
  let bits : Fin 1 → Bool := fun _ => true
  let start : Config 2 3 := ⟨0, [], (List.ofFn bits).map (RobustCodeStackDecode.symbol (by decide))⟩
  have hcode : BaseFourCodeInit.trueCode bits = 1/2 := by
    change BaseFourCodeInit.word 1 [true] = _
    norm_num [BaseFourCodeInit.word]
  have he : |(1/2 : ℝ) - BaseFourCodeInit.trueCode bits| < BaseFourCodeInit.codeTolerance 1 := by
    rw [hcode]
    norm_num [BaseFourCodeInit.codeTolerance]
  rw [decoded_handoff (by decide : 2 ≤ 3) switchMachine _ 0 bits _ rfl rfl he]
  refine ⟨?_, by norm_num [accepted], rfl, ?_⟩
  · change Stack.encode [RobustCodeStackDecode.symbol (m := 3) (by decide) true] = _
    norm_num [Stack.encode, Stack.digit, Stack.base, RobustCodeStackDecode.symbol]
  · rw [next_pass switchMachine _ 0 _ start rfl]
    norm_num [accepted, Machine.step, switchMachine, applyRule]

#print axioms handoff_disabled
#print axioms enter_spec
#print axioms decoded_handoff
#print axioms empty_handoff
#print axioms next_pass
#print axioms first_target_pass
#print axioms reference_accept

end Coconut.DecodedMachineHandoff
