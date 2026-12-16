import Coconut.F4UniformMomentRun
import Coconut.F6PhysicalDecodeEntry

/-!
# From the last moment to the physical decoder

The nonempty path in F.5–F.9 uses the same priority table as a call.
The decoder leaf is chosen only inside the shared-length successor.
The hypotheses concern the external part of the row entering decoding.
They do not constrain the decoder bank or the growing right stack.
-/

namespace Coconut.F6CallerWired
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7R9Network (Live Program)
open F4UniformMomentRun
open F6PhysicalDecodeEntry.CounterTape
open Groups (Group)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
set_option quotPrecheck false

variable {d a g r s : ℕ} (P : Caller.Plan d a) (F : Plan (base d))
  {x y : Vec (base d)}

local notation "room" => Caller.space P
local notation "pc" => control d
local notation "f" => fixedSlot d

/-- Inputs of the physical selectors, including both unit coordinates. -/
def Gates (v : Vec (base d)) : Prop :=
  v (f 0) = 1 ∧ v (f 6) = 1 ∧
  v (pc 2) = 0 ∧ v (pc 3) = 0 ∧ v (pc 4) = 0 ∧
  v (Successor.tag room) = 1 ∧ v (Successor.ready room) = 1 ∧
  v (Successor.lane room 3) = 1 ∧ v (enable F) = 1

/-- In the actual entrance frame only the unit in slot 6 is needed
in addition to the Live invariant. -/
theorem gates (live : Live d x) (one : x (pins F).one = 1)
    (capture : x (pc 2) = 0) (ret : x (pc 3) = 0) (jump : x (pc 4) = 0)
    (tag : x (Successor.tag room) = 1) (sent : x (Successor.ready room) = 1)
    (shared : x (Successor.lane room 3) = 1) (on : x (enable F) = 1) :
    Gates P F x :=
  ⟨live.ready.2.symm.trans one, one, capture, ret, jump, tag, sent, shared, on⟩

/-- The largest tested control is C+9, below the 32 private cells.
In particular this works when the decoder has just set its exit bit. -/
theorem inherit_gates (B : F.B = Successor.B) (A : F.a = a)
    (input : Gates P F x) (same : ∀ j, External F j → y j = x j) :
    Gates P F y := by
  have high : Successor.C a + 30 ≤ F.U := by
    unfold Successor.C
    rw [← B, ← A]
    exact F.high
  have low (j : Fin (base d)) (small : j.val < F.U) (ne : j.val ≠ 23) : y j = x j :=
    same j (.inl ⟨small,ne⟩)
  have big : 205 < F.U := by unfold Successor.C Successor.B at high; omega
  have ctrl (i : Fin 9) : y (pc i) = x (pc i) :=
    low _ (by change 25+i.val < F.U; omega) (by change 25+i.val ≠ 23; omega)
  have unit (i : Fin 25) (hi : i.val ≠ 23) : y (f i) = x (f i) :=
    low _ (by change i.val < F.U; omega) hi
  have lane : (Successor.lane room 3).val = Successor.C a + 1 :=
    (Successor.positions room).2.2.2
  have tag : (Successor.tag room).val + 2 = Successor.B := by
    change 206 + PostC7BudgetSetup.BudgetTape.W + 1 + 2 = 206 + PostC7BudgetSetup.BudgetTape.W + 3
    omega
  have sent : (Successor.ready room).val = Successor.B + 1 := rfl
  have first : 209 ≤ Successor.B := B ▸ F.budget
  have start : Successor.B + 2 + a = Successor.C a := rfl
  obtain ⟨u,v,c,h,j,t,b,l,e⟩ := input
  exact ⟨(unit 0 (by decide)).trans u, (unit 6 (by decide)).trans v,
    (ctrl 2).trans c, (ctrl 3).trans h, (ctrl 4).trans j,
    (low (Successor.tag room) (by omega) (by omega)).trans t,
    (low (Successor.ready room) (by omega) (by omega)).trans b,
    (low (Successor.lane room 3) (by omega) (by omega)).trans l, (same _ (enable_external F)).trans e⟩

/-- The last of the eight caller phases is exactly the decoder enable.
It cannot be used as a return to an unfinished ratio computation. -/
theorem phase_eq_enable_iff (B : F.B = Successor.B) (A : F.a = a) (i : Fin 8) :
    Caller.phase P i = enable F ↔ i = 7 := by
  rw [Fin.ext_iff]
  change Successor.C a + 2 + i.val = F.B + 2 + F.a + 9 ↔ i = 7
  unfold Successor.C
  rw [A, B]
  omega

/-- Read the entry bit directly from the bank of On facts returned by
Caller.dispatched. The jump back to phase 3 keeps the decoder off. -/
theorem enable_from_on (B : F.B = Successor.B) (A : F.a = a) (i : Fin 8)
    (flags : ∀ j, j ≠ i → Successor.On room (Caller.phase P i) (Caller.phase P j) x) :
    x (enable F) = if i = 7 then 1 else 0 := by
  rw [← (phase_eq_enable_iff P F B A 7).2 rfl]
  by_cases last : i = 7
  · subst i
    rw [if_pos rfl]
    exact (flags 3 (by decide)).yes
  · rw [if_neg last]
    exact (flags 7 (Ne.symm last)).no

/-- A final phase transition supplies both enclosing gates and C+9.
The priority controls are read separately from the same input. -/
theorem gates_of_on (B : F.B = Successor.B) (A : F.a = a) {previous : Fin (base d)}
    (live : Live d x) (capture : x (pc 2) = 0) (ret : x (pc 3) = 0) (jump : x (pc 4) = 0)
    (done : Successor.On room (Caller.phase P 7) previous x) :
    Gates P F x := by
  refine gates P F live done.en.one capture ret jump done.en.active done.en.setup done.shared ?_
  rw [← (phase_eq_enable_iff P F B A 7).2 rfl]
  exact done.yes

private theorem from_rows {k : ℕ} (unit : Fin d) (body : List (Group d s))
    (pulse : Fin (base d) → ℚ) (release : Matrix (Fin (base d)) (Fin (base d)) ℚ)
    (m : ℕ) (prior : Block (base d)) (rows : List (Group (base d) k))
    (h : ∀ y, Live d y → (∀ j, External F j → y j = x j) →
      Groups.run rows y = act (route F m prior (request F)) y) :
    Wired F ⟨unit,body,pulse,release,rows⟩ m prior x :=
  fun y live _ same => h y live same

variable (i : Fin 8) (stop : Fin a) (core : List (Group a g))
  (old : List (Group (base d) r)) (m : ℕ) (prior : Block (base d))

/-- The exact list to install before the run, with the old arm intact. -/
def nextRows :=
  Caller.exitNext P i stop core (enable F) old (route F m prior (request F)).2

local notation "code" => nextRows P F i stop core old m prior

/-- The leaf is a single group even though its internal selector observes
a private coordinate. Its input need not be a valid decoder phase here. -/
theorem selected (B : F.B = Successor.B) (A : F.a = a) (input : Gates P F x)
    (live : Live d y) (same : ∀ j, External F j → y j = x j) :
    Groups.run code y = act (route F m prior (request F)) y := by
  obtain ⟨u,v,c,h,j,t,b,l,e⟩ := inherit_gates P F B A input same
  exact Caller.exit_next P i stop core (enable F) old (route F m prior (request F)).2
    u v live.box c h j t b l e

/-- Width recovered from the installed rows, including the outer caller. -/
abbrev columns {p k : ℕ} (_ : List (Group p k)) := k

/-- For an already assembled program it suffices to identify the list
of groups. No equality of executions or of proposal values is required. -/
theorem wired_of_next (M : Program d s (columns code)) (installed : M.next = code)
    (B : F.B = Successor.B) (A : F.a = a) (input : Gates P F x) :
    Wired F M m prior x := by
  intro y live _ same
  rw [installed]
  exact selected P F i stop core old m prior B A input live same

/-- Direct specialization for the constructor used by the physical program.
All original fields are arbitrary and shared. The result is the exact
argument of CounterTape.wait_delivery for this program. -/
theorem wired (unit : Fin d) (body : List (Group d s))
    (pulse : Fin (base d) → ℚ) (release : Matrix (Fin (base d)) (Fin (base d)) ℚ)
    (B : F.B = Successor.B) (A : F.a = a)
    (live : Live d x) (one : x (pins F).one = 1)
    (capture : x (pc 2) = 0) (ret : x (pc 3) = 0) (jump : x (pc 4) = 0)
    (tag : x (Successor.tag room) = 1) (sent : x (Successor.ready room) = 1)
    (shared : x (Successor.lane room 3) = 1) (on : x (enable F) = 1) :
    Wired F ⟨unit,body,pulse,release,code⟩ m prior x :=
  from_rows F unit body pulse release m prior code fun _ valid same =>
    selected P F i stop core old m prior B A
      (gates P F live one capture ret jump tag sent shared on) valid same

end
end Coconut.F6CallerWired
