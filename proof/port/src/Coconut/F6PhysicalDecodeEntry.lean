import Coconut.F4SameRunRecordConsumer
import Coconut.F6PrefixPreservation
import Coconut.MomentDecodeHandoff
import Coconut.DecodedMachineHandoff
import Coconut.G2TargetPrefix
import Coconut.G2ExitCarrierBound
import Coconut.G2WaitCommit
import Coconut.ReferenceLoaderCost

/-!
145-page manuscript, F.6–F.8, pp.108–109. The decoder occupies the last
column of a same-depth selection on the existing two-reader network. The
counter stacks are unary, not natural-valued inputs to a runtime scheduler.
The physical theorem starts with observations of the deployed network at
the F.5 boundary. It does not build that boundary or install F.9.
-/
noncomputable section
namespace Coconut.F6PhysicalDecodeEntry

open FiniteCircuit ReturnSlots F4FixedFeedbackSchedule F4SameRunRecordConsumer
open F4PaperLayoutTransport (omegaSlot)
open BaseFourCodeInit (offset nextOffset codeTolerance bitCode trueCode)
open SeedCounter (code)
open DivisionConsumer (h)
open CausalNetwork


set_option maxHeartbeats 1200000

inductive PC where
  | amp | clear | shift | load | read | sample | update (bit : Bool) | finish | exit
  deriving DecidableEq

inductive Cell where
  | acc | rem | bit | off | right | clock | todo | active | pc (j : PC)
  deriving DecidableEq

variable {p : ℕ} {L : Layout p}

/-- Number the decoder PCs independently of their placement. -/
def pcNumber : PC → ℕ
  | .amp => 0 | .clear => 1 | .shift => 2 | .load => 3 | .read => 4
  | .sample => 5 | .update false => 6 | .update true => 7 | .finish => 8 | .exit => 9

theorem pc_lt (j : PC) : pcNumber j < 10 := by
  cases j with
  | update b => cases b <;> decide
  | _ => decide

theorem pc_injective : Function.Injective pcNumber := by
  intro a b
  cases a <;> cases b <;> simp [pcNumber] <;>
    repeat' (rename_i t; cases t <;> simp)

abbrev frontSlot (L : Layout p) (i : Fin 24) := ReturnSource.reg (pl L) i

def ctrl (L : Layout p) (j : Fin (nl L).base.states) : Fin p :=
  ⟨24 + j.val, by have := (nl L).base.room; omega⟩

/-- In a wide layout the counters can use D and the PCs use π after
the eight reserved entries. In the 484-wire specialization there are
only three original digital slots and fifteen PCs. A bank in the high
part of the compiler region avoids aliasing BOOT, CAPTURE or RETURN. -/
structure Ports (L : Layout p) where
  bank : ℕ
  tapes : ℕ
  flag : ℕ
  pcRange : 24 + (nl L).base.states + 8 ≤ bank
  place : (bank + 10 ≤ NoPELayout.digitalStart (nl L) ∧
      NoPELayout.digitalStart (nl L) + 3 ≤ tapes ∧ tapes + 2 ≤ NoPELayout.shadowStart (nl L)) ∨
    (NoPELayout.workStart (nl L) ≤ tapes ∧ tapes + 2 ≤ bank)
  flagHigh : NoPELayout.workStart (nl L) ≤ flag
  pcEnd : bank + 10 ≤ flag
  dataEnd : tapes + 2 ≤ flag
  room : flag < p

def highPorts (L : Layout p) (u : ℕ) (hu : NoPELayout.workStart (nl L) ≤ u)
    (fit : u + 13 ≤ p) : Ports L where
  bank := u+2
  tapes := u
  flag := u+12
  pcRange := by
    have := (nl L).analog_ge
    simp only [NoPELayout.workStart, NoPELayout.analogStart, NoPELayout.shadowStart,
      NoPELayout.digitalStart, Initialization.constant] at hu
    omega
  place := Or.inr ⟨hu,le_rfl⟩
  flagHigh := by omega
  pcEnd := by omega
  dataEnd := by omega
  room := by omega

def paperPorts (L : Layout p) (pc : 18 ≤ (nl L).base.controls)
    (hd : 5 ≤ (nl L).digitalCount) : Ports L where
  bank := 24 + (nl L).base.states + 8
  tapes := NoPELayout.digitalStart (nl L) + 3
  flag := NoPELayout.workStart (nl L)
  pcRange := le_rfl
  place := Or.inl ⟨by simp only [NoPELayout.digitalStart, Initialization.constant]; omega,
    le_rfl, by unfold NoPELayout.shadowStart; omega⟩
  flagHigh := le_rfl
  pcEnd := by
    simp only [NoPELayout.workStart, NoPELayout.analogStart, NoPELayout.shadowStart,
      NoPELayout.digitalStart, Initialization.constant]
    omega
  dataEnd := by
    unfold NoPELayout.workStart NoPELayout.analogStart NoPELayout.shadowStart
    omega
  room := (nl L).room

def slot (P : Ports L) : Cell → Fin p
  | .acc => omegaSlot L 22
  | .rem => omegaSlot L 23
  | .bit => omegaSlot L 24
  | .off => omegaSlot L 25
  | .right => frontSlot L 23
  | .clock => ⟨P.tapes, by have := P.dataEnd; have := P.room; omega⟩
  | .todo => ⟨P.tapes+1, by have := P.dataEnd; have := P.room; omega⟩
  | .active => ⟨P.flag, P.room⟩
  | .pc j => ⟨P.bank + pcNumber j, by have := P.pcEnd; have := P.room; have := pc_lt j; omega⟩

theorem slot_range (P : Ports L) (j : Cell) :
    (slot P j).val = 23 ∨ 24 + (nl L).base.states ≤ (slot P j).val := by
  have hc := P.place
  have ht := P.pcRange
  have ha := P.flagHigh
  have hf := P.pcEnd
  have hg := P.dataEnd
  cases j <;> simp only [slot, omegaSlot, NoPELayout.analog, NoPELayout.workStart,
    NoPELayout.analogStart, NoPELayout.shadowStart, NoPELayout.digitalStart, Initialization.constant] at *
  all_goals first | exact Or.inl rfl | omega

set_option maxHeartbeats 2400000 in
theorem slot_inj (P : Ports L) : Function.Injective (slot P) := by
  intro i j e
  have eq := congrArg Fin.val e
  have hc := P.place
  have ht := P.pcRange
  have ha := P.flagHigh
  have hf := P.pcEnd
  have hg := P.dataEnd
  have hw := (nl L).analog_ge
  have hd : 11 ≤ (nl L).base.controls := (sl L).controls_ge
  have vp (q : PC) := pc_lt q
  have vr : (frontSlot L 23).val = 23 := rfl
  cases i <;> cases j <;> try rfl
  all_goals simp only [slot, omegaSlot, NoPELayout.analog, NoPELayout.workStart,
    NoPELayout.analogStart, NoPELayout.shadowStart, NoPELayout.digitalStart, Initialization.constant,
    vr] at eq hc ha
  all_goals try omega
  all_goals try (rename_i q; have := vp q; omega)
  rename_i q r
  exact congrArg Cell.pc (pc_injective (by omega))

open scoped Classical in
/-- Write only the dedicated decoder ports. -/
def put (P : Ports L) {α : Type} (v : Fin p → α) (s : Cell → α) (i : Fin p) : α :=
  if e : ∃ j, slot P j = i then s e.choose else v i

@[simp] theorem put_slot (P : Ports L) {α : Type} (v : Fin p → α) (s : Cell → α) (j : Cell) :
    put P v s (slot P j) = s j := by
  have e : ∃ k, slot P k = slot P j := ⟨j,rfl⟩
  rw [put, dif_pos e, slot_inj P e.choose_spec]

theorem put_keep (P : Ports L) {α : Type} (v : Fin p → α) (s : Cell → α) (i : Fin p)
    (hi : i.val ≤ 22 ∨ (24 ≤ i.val ∧ i.val < 24 + (nl L).base.states)) :
    put P v s i = v i := by
  apply dif_neg
  rintro ⟨j,rfl⟩
  have := slot_range P j
  omega

@[simp] theorem put_h (P : Ports L) {α : Type} (v : Fin p → α) (s : Cell → α) :
    put P v s (h L) = v (h L) :=
  put_keep _ _ _ _ (.inl (by decide : (0:ℕ) ≤ 22))

structure Frame where
  pc : PC
  k : ℕ
  n : ℕ
  a : ℝ
  c : ℝ
  d : RobustCodeStackDecode.Registers

def cells (s : Frame) : Cell → ℝ
  | .acc => s.a | .off => s.c | .rem => s.d.zcode | .bit => s.d.readSlot
  | .right => s.d.rightStack | .clock => code s.k | .todo => code s.n
  | .active => if s.pc = .exit then 0 else 1
  | .pc j => if j = s.pc then 1 else 0

def image (P : Ports L) (v : Vec p) (s : Frame) : Vec p := put P v (cells s)

@[simp] theorem image_slot (P : Ports L) (v : Vec p) (s : Frame) (j : Cell) :
    image P v s (slot P j) = cells s j := put_slot _ _ _ _

@[simp] theorem image_h (P : Ports L) (v : Vec p) (s : Frame) :
    image P v s (h L) = v (h L) := put_h _ _ _

set_option maxHeartbeats 220000
/-! Each arm has four shared ReLUs. Two implement a clipped data
operation and two test whether the stack *after* a pop is nonempty. -/
abbrev Row (p : ℕ) := Fin p → ℚ
abbrev Wire (p : ℕ) := Row p × Row 4

def ar (x : Row p) : Wire p := (x, 0)
def taps (x : Row 4) : Wire p := (0, x)

def carrier (L : Layout p) := basis (h L)
def port (P : Ports L) (j : Cell) := basis (slot P j)

def popRow (P : Ports L) (j : Cell) := (10 : ℚ) • port P j - carrier L

def testRow (P : Ports L) (j : Cell) :=
  (18 : ℚ) • popRow P j - (4/5 : ℚ) • carrier L

def gates (P : Ports L) (op : PC) : Fin 4 → Row p :=
  let one := carrier L
  let pop := testRow P (if op = .shift then .todo else .clock)
  let a := (2 : ℚ) • port P .acc
  let y := (4 : ℚ) • port P .rem - one - port P .bit
  match op with
  | .amp => ![a, a-one, pop, pop-one]
  | .read => ![port P .rem - (7/16 : ℚ) • one, port P .rem - (15/32 : ℚ) • one, 0, 0]
  | .update _ => ![y+one, y-one, pop, pop-one]
  | _ => ![0, 0, pop, pop-one]

def gotoPC (L : Layout p) (q j : PC) : Wire p :=
  ar (if j = q then carrier L else 0)

def branch (L : Layout p) (yes no j : PC) : Wire p :=
  if j = yes then taps (basis 2 - basis 3)
  else if j = no then (carrier L, -(basis 2 - basis 3)) else ar 0

def control (P : Ports L) (op j : PC) : Wire p :=
  match op with
  | .amp => branch L .amp .clear j
  | .clear => gotoPC L .shift j
  | .shift => branch L .shift .load j
  | .load => gotoPC L .read j
  | .read => gotoPC L .sample j
  | .sample => ar (if j = .update true then port P .bit
      else if j = .update false then carrier L - port P .bit else 0)
  | .update _ => branch L .read .finish j
  | .finish | .exit => gotoPC L .exit j

def wire (P : Ports L) (m : ℕ) (op : PC) (j : Cell) : Wire p :=
  match j with
  | .pc q => control P op q
  | .active => ar (if op = .finish ∨ op = .exit then 0 else carrier L)
  | .clock => match op with
    | .amp | .update _ => ar (popRow P .clock)
    | .shift => ar ((1/10 : ℚ) • (port P .clock + carrier L))
    | _ => ar (port P .clock)
  | .todo => if op = .shift then ar (popRow P .todo) else ar (port P .todo)
  | .acc => if op = .amp then taps (basis 0 - basis 1) else ar (port P .acc)
  | .off => match op with
    | .clear => ar 0
    | .shift => ar ((1/4 : ℚ) • (carrier L + port P .off))
    | _ => ar (port P .off)
  | .rem => match op with
    | .load => ar (port P .off + port P .acc)
    | .update _ => (-carrier L, basis 0 - basis 1)
    | .finish => ar 0
    | _ => ar (port P .rem)
  | .bit => match op with
    | .read => taps ((32 : ℚ) • basis 0 - (32 : ℚ) • basis 1)
    | .update _ | .finish => ar 0
    | _ => ar (port P .bit)
  | .right => match op with
    | .update _ => ar ((2*(m:ℚ)+2)⁻¹ • (port P .right + carrier L + port P .bit))
    | _ => ar (port P .right)

def arm (P : Ports L) (m : ℕ) (op : PC) : Groups.Group p 4 where
  A := put P basis (fun j => (wire P m op j).1)
  C := gates P op
  D := put P 0 (fun j => (wire P m op j).2)

def readWire (P : Ports L) (v : Vec p) (s : Frame) (x : Wire p) :=
  dot x.1 (image P v s) + dot x.2 (fun k => relu (dot (gates P s.pc k) (image P v s)))

theorem arm_eq (P : Ports L) (m : ℕ) (v : Vec p) (s t : Frame)
    (hw : ∀ j, readWire P v s (wire P m s.pc j) = cells t j) :
    Groups.eval (arm P m s.pc) (image P v s) = image P v t := by
  funext i
  change dot ((arm P m s.pc).A i) (image P v s) +
    dot ((arm P m s.pc).D i) (fun k => relu (dot (gates P s.pc k) (image P v s))) = _
  by_cases hh : ∃ j, slot P j = i
  · obtain ⟨j,rfl⟩ := hh
    simp only [arm, put_slot, image_slot]
    exact hw j
  · simp [arm, image, put, hh]

def transit (k : ℕ) (yes no : PC) := if k = 0 then no else yes

theorem transit_ne (k : ℕ) (yes no : PC) (hy : yes ≠ .exit) (hn : no ≠ .exit) :
    transit k yes no ≠ .exit := by unfold transit; split <;> assumption

theorem branch_eval (P : Ports L) (v : Vec p) (s : Frame) (hv : v (h L) = 1)
    (k : ℕ) (yes no : PC) (hne : yes ≠ no)
    (test : relu (dot (gates P s.pc 2) (image P v s)) -
      relu (dot (gates P s.pc 3) (image P v s)) = SeedCounter.nonempty (code k))
    (j : PC) :
    readWire P v s (branch L yes no j) = if j = transit k yes no then 1 else 0 := by
  simp only [branch, readWire, taps, ar, carrier]
  by_cases hy : j = yes
  · subst j
    cases k <;> simp [test, transit, hne, SeedCounter.nonempty_zero, SeedCounter.nonempty_succ]
  by_cases hn : j = no
  · subst j
    cases k <;> simp [hv, transit, hy, SeedCounter.nonempty_zero, SeedCounter.nonempty_succ] at test ⊢ <;> linarith only [test]
  cases k <;> simp [hy, hn, transit]

theorem push_clock (k : ℕ) : (1/10:ℝ) * (code k + 1) = code (k+1) := by
  linarith [SeedCounter.pop k]

open RobustCodeStackDecode (readPass readBit bitValue updatePass)

@[simp] theorem vec2 (a b c d : Row p) : ![a,b,c,d] (2 : Fin 4) = c := rfl
@[simp] theorem vec3 (a b c d : Row p) : ![a,b,c,d] (3 : Fin 4) = d := rfl

section Arms
variable (P : Ports L) (m : ℕ) (v : Vec p) (hv : v (h L) = 1)
include hv

theorem amp_eval (k n : ℕ) (a c : ℝ) (d : RobustCodeStackDecode.Registers) :
    Groups.eval (arm P m .amp) (image P v ⟨.amp,k+1,n,a,c,d⟩) =
      image P v ⟨transit k .amp .clear,k,n,clip (2*a),c,d⟩ := by
  refine arm_eq P m v ⟨.amp,k+1,n,a,c,d⟩ ⟨transit k .amp .clear,k,n,clip (2*a),c,d⟩ ?_
  have hn := transit_ne k .amp .clear (by decide) (by decide)
  intro j
  cases j with
  | pc q =>
    apply branch_eval P v ⟨.amp,k+1,n,a,c,d⟩ hv k .amp .clear (by decide)
    simp [gates, testRow, popRow, port, carrier, cells, hv, SeedCounter.pop,
      SeedCounter.nonempty, clip]
  | _ => simp [readWire, wire, cells, ar, taps, gates, popRow, port, carrier, hv,
           SeedCounter.pop, clip, hn]

theorem clear_eval (n : ℕ) (a c : ℝ) (d : RobustCodeStackDecode.Registers) :
    Groups.eval (arm P m .clear) (image P v ⟨.clear,0,n,a,c,d⟩) =
      image P v ⟨.shift,0,n,a,0,d⟩ := by
  refine arm_eq P m v ⟨.clear,0,n,a,c,d⟩ ⟨.shift,0,n,a,0,d⟩ ?_
  intro j
  cases j <;> simp [readWire, wire, cells, ar, control, gotoPC, port, carrier, hv]
  split <;> simp [hv]

theorem shift_eval (k n : ℕ) (a c : ℝ) (d : RobustCodeStackDecode.Registers) :
    Groups.eval (arm P m .shift) (image P v ⟨.shift,k,n+1,a,c,d⟩) =
      image P v ⟨transit n .shift .load,k+1,n,a,nextOffset c,d⟩ := by
  refine arm_eq P m v ⟨.shift,k,n+1,a,c,d⟩ ⟨transit n .shift .load,k+1,n,a,nextOffset c,d⟩ ?_
  have hn := transit_ne n .shift .load (by decide) (by decide)
  intro j
  cases j with
  | pc q =>
    apply branch_eval P v ⟨.shift,k,n+1,a,c,d⟩ hv n .shift .load (by decide)
    simp [gates, testRow, popRow, port, carrier, cells, hv, SeedCounter.pop,
      SeedCounter.nonempty, clip]
  | _ => simp [readWire, wire, cells, ar, popRow, port, carrier, hv,
           SeedCounter.pop, nextOffset, hn] <;> linarith only [SeedCounter.pop k]

theorem load_eval (k : ℕ) (a c : ℝ) (d : RobustCodeStackDecode.Registers) :
    Groups.eval (arm P m .load) (image P v ⟨.load,k,0,a,c,d⟩) =
      image P v ⟨.read,k,0,a,c,{d with zcode := c+a}⟩ := by
  refine arm_eq P m v ⟨.load,k,0,a,c,d⟩ ⟨.read,k,0,a,c,{d with zcode := c+a}⟩ ?_
  intro j
  cases j <;> simp [readWire, wire, cells, ar, control, gotoPC, port, carrier, hv]
  split <;> simp [hv]

theorem read_eval (k : ℕ) (a c : ℝ) (d : RobustCodeStackDecode.Registers) :
    Groups.eval (arm P m .read) (image P v ⟨.read,k,0,a,c,d⟩) =
      image P v ⟨.sample,k,0,a,c,readPass d⟩ := by
  refine arm_eq P m v ⟨.read,k,0,a,c,d⟩ ⟨.sample,k,0,a,c,readPass d⟩ ?_
  intro j
  cases j <;> simp [readWire, wire, cells, ar, taps, gates, control, gotoPC, port, carrier,
    hv, readPass, readBit]
  split <;> simp [hv]

theorem sample_eval (k : ℕ) (a c : ℝ) (d : RobustCodeStackDecode.Registers)
    (b : Bool) (hb : d.readSlot = bitValue b) :
    Groups.eval (arm P m .sample) (image P v ⟨.sample,k,0,a,c,d⟩) =
      image P v ⟨.update b,k,0,a,c,d⟩ := by
  refine arm_eq P m v ⟨.sample,k,0,a,c,d⟩ ⟨.update b,k,0,a,c,d⟩ ?_
  intro j
  cases j with
  | pc q =>
    cases q with
    | update t => cases b <;> cases t <;>
        simp [readWire, wire, control, cells, ar, port, carrier, hv, hb, bitValue]
    | _ => simp [readWire, wire, control, cells, ar]
  | _ => simp [readWire, wire, cells, ar, port, carrier, hv]

theorem update_eval (k : ℕ) (a c : ℝ) (d : RobustCodeStackDecode.Registers) (b : Bool) :
    Groups.eval (arm P m (.update b)) (image P v ⟨.update b,k+1,0,a,c,d⟩) =
      image P v ⟨transit k .read .finish,k,0,a,c,updatePass m d⟩ := by
  refine arm_eq P m v ⟨.update b,k+1,0,a,c,d⟩ ⟨transit k .read .finish,k,0,a,c,updatePass m d⟩ ?_
  have hn := transit_ne k .read .finish (by decide) (by decide)
  intro j
  cases j with
  | pc q =>
    apply branch_eval P v ⟨.update b,k+1,0,a,c,d⟩ hv k .read .finish (by decide)
    simp [gates, testRow, popRow, port, carrier, cells, hv, SeedCounter.pop,
      SeedCounter.nonempty, clip]
  | _ => simp [readWire, wire, cells, ar, gates, popRow, port, carrier, hv,
           SeedCounter.pop, hn, updatePass, Stack.base, SignedAmplify.clamp_relu] <;> ring

theorem finish_eval (a c : ℝ) (d : RobustCodeStackDecode.Registers) :
    Groups.eval (arm P m .finish) (image P v ⟨.finish,0,0,a,c,d⟩) =
      image P v ⟨.exit,0,0,a,c,RobustCodeStackDecode.finish d⟩ := by
  refine arm_eq P m v ⟨.finish,0,0,a,c,d⟩ ⟨.exit,0,0,a,c,RobustCodeStackDecode.finish d⟩ ?_
  intro j
  cases j <;> simp [readWire, wire, cells, ar, control, gotoPC, port, carrier,
    RobustCodeStackDecode.finish]
  split <;> simp [hv]

end Arms

/-! Select one arm on the old PC. The decoder is one logical group,
in the final column of the original tail, not an additional layer. -/
set_option maxHeartbeats 400000

def pick (P : Ports L) (m : ℕ) (R : ℚ) : List PC → Σ r, Groups.Group p r
  | [] => ⟨0, NativeLayerPlan.idle p 0⟩
  | op :: ops =>
    let prev := pick P m R ops
    let g := arm P m op
    ⟨_, SelectGroup.select prev.2 g (h L) (slot P (.pc op))
      (SelectGroup.boxBudget prev.2 g R)⟩

theorem pick_eval (P : Ports L) (m : ℕ) (R : ℚ) (hR : 0 ≤ R)
    (v : Vec p) (s : Frame) (unit : v (h L) = 1)
    (box : ScaleBounds.Bounded R (image P v s)) (ops : List PC) (mem : s.pc ∈ ops) :
    Groups.eval (pick P m R ops).2 (image P v s) =
      Groups.eval (arm P m s.pc) (image P v s) := by
  induction ops with
  | nil => simp at mem
  | cons op ops ih =>
    rw [pick]
    dsimp only
    by_cases eq : op = s.pc
    · subst op
      exact SelectGroup.select_on_box _ _ _ _ R hR _ box (by simp [unit]) (by simp [cells])
    · refine (SelectGroup.select_off_box _ _ _ _ R hR _ box (by simp [unit])
        (by simp [cells, eq])).trans (ih ?_)
      exact (List.mem_cons.mp mem).resolve_left (Ne.symm eq)

def ops : List PC :=
  [.amp, .clear, .shift, .load, .read, .sample, .update false, .update true, .finish]

theorem enabled (j : PC) (hj : j ≠ .exit) : j ∈ ops := by
  cases j with
  | update b => cases b <;> simp [ops]
  | _ => simp_all [ops]

structure Device (L : Layout p) (m : ℕ) where
  ports : Ports L
  width : ℕ
  old : List (Groups.Group p width)
  depth : 1 ≤ old.length
  R : ℚ
  radius : 2 ≤ R
  eps : ℚ
  he : 0 < eps
  c : ℚ

variable {m n : ℕ}

namespace Device

def groups (T : Device L m) :=
  NativeSplice.groups (h L) (slot T.ports .active) T.R T.old
    [(pick T.ports m T.R ops).2]

theorem same_depth (T : Device L m) : T.groups.length = T.old.length :=
  NativeSplice.groups_length _ _ _ _ _ T.depth

theorem prior_blocks (T : Device L m) (v : Vec p)
    (trace : NativeLayerPlan.Along
      (NativeLayerPlan.port (h L) (slot T.ports .active) T.R 0) T.old v)
    {a : ℝ} (ha : 0 < a) :
    Groups.runBlocks T.eps (FixedTransport.gain L T.eps) T.groups (a • pair v) =
      Groups.runBlocks T.eps (FixedTransport.gain L T.eps) T.old (a • pair v) := by
  have pos := DispatchMergeBudget.gain_pos L (23/100) T.eps F4ReturnInitPC.ratioPC T.he
  exact NativeSplice.off_blocks (h L).isLt (h L) (slot T.ports .active) T.eps _ T.R T.he pos
    (by linarith [T.radius]) T.old [(pick T.ports m T.R ops).2] T.depth v trace ha

theorem selected (T : Device L m) (v : Vec p) (s : Frame) (on : s.pc ≠ .exit)
    (unit : v (h L) = 1) (box : ScaleBounds.Bounded T.R (image T.ports v s)) :
    Groups.run T.groups (image T.ports v s) =
      Groups.eval (arm T.ports m s.pc) (image T.ports v s) := by
  have hR : 0 ≤ T.R := by linarith [T.radius]
  let g := (pick T.ports m T.R ops).2
  let x := image T.ports v s
  have good : NativeLayerPlan.port (h L) (slot T.ports .active) T.R 1 x :=
    ⟨by simp [x, unit], by simp [x, cells, on], box⟩
  have tail (j : ℕ) : NativeLayerPlan.Along
      (NativeLayerPlan.port (h L) (slot T.ports .active) T.R 1)
      (List.replicate j (NativeLayerPlan.idle p _) ++ [g]) x := by
    induction j with
    | zero => exact ⟨good, trivial⟩
    | succ j ih =>
      rw [List.replicate_succ, List.cons_append]
      exact ⟨good, by rw [NativeLayerPlan.idle_eval]; exact ih⟩
  exact (NativeSplice.on_run _ _ _ hR T.old [g] T.depth x (tail _)).trans
    (pick_eval T.ports m T.R hR v s unit box ops (enabled _ on))

abbrev net (T : Device L m) := FixedTransport.network L T.eps T.c T.he T.groups

abbrev state (T : Device L m) (seed : Phys p) (w : Fin n → Bool) (i : ℕ) :=
  FixedTransport.state L T.eps T.c T.he T.groups seed w i

theorem history (T : Device L m) (seed : Phys p) (w : Fin n → Bool) (i : ℕ) :
    let z := T.state seed w i
    let z' := T.state seed w (i+1)
    ∀ l a, (∀ j : Fin (n+2+i), cacheAt T.net z'.caches l a j.castSucc =
      cacheAt T.net z.caches l a j) ∧ cacheAt T.net z'.caches l a (Fin.last (n+2+i)) =
      bornKV (layerHead T.net l a) (passInput T.net z.caches z.hidden l) :=
  FixedTransport.cache_step L T.eps T.c T.he T.groups seed w i

end Device

def Safe (s : Frame) : Prop :=
  |s.a| ≤ 1 ∧ |s.c| ≤ 1 ∧ |s.d.zcode| ≤ 2 ∧
  |s.d.readSlot| ≤ 1 ∧ |s.d.rightStack| ≤ 1

theorem safe_cells (s : Frame) (hs : Safe s) (j : Cell) : |cells s j| ≤ 2 := by
  have bd (i : ℕ) : |code i| ≤ 2 := by
    obtain ⟨a,b⟩ := SeedCounter.code_bounds i
    rw [abs_of_nonneg a]
    linarith
  rcases hs with ⟨ha,hc,hz,hb,hr⟩
  cases j <;> simp only [cells] <;> first | exact bd _ | linarith | (split <;> norm_num)

structure Running (T : Device L m) (v : Vec p) : Prop where
  unit : v (h L) = 1
  ready : Initialization.Ready (nl L).base v
  quiet : v (SampleSlots.reg (sl L) 9) = 0
  box : ScaleBounds.Bounded T.R v

def AtRow (T : Device L m) (seed : Phys p) (w : Fin n → Bool) (v : Vec p)
    (i : ℕ) (s : Frame) : Prop :=
  ∃ a : ℝ, 0 < a ∧ (T.state seed w i).hidden = a • pair (image T.ports v s)

theorem tick {T : Device L m} {seed : Phys p} {w : Fin n → Bool} {v : Vec p} {i : ℕ}
    {s t : Frame} (env : Running T v) (start : AtRow T seed w v i s)
    (on : s.pc ≠ .exit) (hs : Safe s)
    (action : Groups.eval (arm T.ports m s.pc) (image T.ports v s) = image T.ports v t) :
    AtRow T seed w v (i+1) t := by
  have box : ScaleBounds.Bounded T.R (image T.ports v s) := by
    intro j
    unfold image put
    split
    · exact (safe_cells _ hs _).trans (by exact_mod_cast T.radius)
    · exact env.box j
  have quiet := NativeF5Quiet.reader_quiet L v (image T.ports v s)
    (fun j hj => put_keep _ _ _ _ (.inl (by omega))) env.ready env.quiet
  obtain ⟨a,ha,eq⟩ := start
  obtain ⟨b,hb,out⟩ := FixedTransport.continue_quiet L T.eps T.c T.he T.groups seed w i
    (image T.ports v s) ha eq 1 (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact quiet) 1 le_rfl
  rw [Function.iterate_one, T.selected v s on env.unit box, action] at out
  exact ⟨b,hb,out⟩

/-! Physical clocks. A pop and its last-symbol test share a layer.
During offset generation the emptied clock receives one zero per round.
It then controls the number of three-pass iterations. -/

open RobustCodeStackDecode (Registers symbol step)

section Execution

variable {T : Device L m} {seed : Phys p} {w : Fin n → Bool} {v : Vec p} {i : ℕ}
  (env : Running T v)
include env

theorem amplify_rows {k : ℕ} {a c : ℝ} {d : Registers}
    (small : |a| ≤ 1/4) (hc : |c| ≤ 1) (hz : |d.zcode| ≤ 2)
    (hb : |d.readSlot| ≤ 1) (hr : |d.rightStack| ≤ 1)
    (start : AtRow T seed w v i ⟨transit k .amp .clear,k,n,a,c,d⟩)
    (j : ℕ) (hj : j ≤ k) :
    AtRow T seed w v (i+j)
      ⟨transit (k-j) .amp .clear,k-j,n,CodeRescale.run j a,c,d⟩ := by
  induction j with
  | zero => exact start
  | succ j ih =>
    have prev := ih (by omega)
    let r := k-(j+1)
    rw [show k-j = r+1 by unfold r; omega] at prev
    obtain ⟨⟨lo,hi⟩,_⟩ := CodeRescale.run_step_bounds j small
    have ha : |CodeRescale.run j a| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact tick env prev (by simp [transit]) ⟨ha,hc,hz,hb,hr⟩
      (amp_eval T.ports m v env.unit r n (CodeRescale.run j a) c d)

omit env in
theorem offset_bound (j : ℕ) : |offset j| ≤ 1 := by
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    rw [offset, nextOffset, abs_le]
    obtain ⟨lo,hi⟩ := abs_le.mp ih
    constructor <;> linarith

theorem offset_rows {a : ℝ} {d : Registers}
    (ha : |a| ≤ 1) (hz : |d.zcode| ≤ 2) (hb : |d.readSlot| ≤ 1) (hr : |d.rightStack| ≤ 1)
    (start : AtRow T seed w v i ⟨transit n .shift .load,0,n,a,0,d⟩)
    (j : ℕ) (hj : j ≤ n) :
    AtRow T seed w v (i+j)
      ⟨transit (n-j) .shift .load,j,n-j,a,offset j,d⟩ := by
  induction j with
  | zero => exact start
  | succ j ih =>
    have prev := ih (by omega)
    let r := n-(j+1)
    rw [show n-j = r+1 by unfold r; omega] at prev
    exact tick env prev (by simp [transit]) ⟨ha,offset_bound j,hz,hb,hr⟩
      (shift_eval T.ports m v env.unit j r a (offset j) d)

def waiting (bs : List Bool) := transit bs.length .read .finish

/-- SAMPLE actually selects one of the two UPDATE instructions on the
physical row. These are indexed by the consumed suffix, in reverse order. -/
def Sampled (T : Device L m) (seed : Phys p) (w : Fin n → Bool) (v : Vec p)
    (i : ℕ) (b : Bool) : Prop :=
  ∃ s : Frame, AtRow T seed w v i s ∧ s.pc = .update b ∧ s.d.readSlot = bitValue b

theorem push_rows (hm : 2 ≤ m) (bs : List Bool) (ds : List (Fin m))
    {a c : ℝ} (ha : |a| ≤ 1) (hc : |c| ≤ 1)
    (d : Registers) (hz : |d.zcode| ≤ 2) (hb : d.readSlot = 0)
    (hr : d.rightStack = Stack.encode ds)
    (err : |d.zcode - BaseFourCodeInit.word 1 bs| < codeTolerance bs.length)
    (start : AtRow T seed w v i ⟨waiting bs,bs.length,0,a,c,d⟩) :
    AtRow T seed w v (i+3*bs.length)
      ⟨.finish,0,0,a,c,(RobustCodeStackDecode.run m bs.length d).2⟩ ∧
    ∀ j b, bs[j]? = some b → Sampled T seed w v (i+3*j+2) b := by
  induction bs generalizing ds d i with
  | nil =>
    constructor
    · simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero, RobustCodeStackDecode.run]
        using! start
    · simp
  | cons b bs ih =>
    have small := err.trans_le (BaseFourCodeInit.codeTolerance_pos_le _ (by simp)).2
    have bit : (readPass d).readSlot = bitValue b :=
      RobustCodeStackDecode.readPass_correct b bs small
    have rbox : |d.rightStack| ≤ 1 := by
      rw [hr, abs_of_nonneg (Stack.encode_bounds ds).1]
      exact (Stack.encode_bounds ds).2.trans
        ((Stack.cap_lt_half m).le.trans (by norm_num))
    have bitbox : |(readPass d).readSlot| ≤ 1 := by rw [bit]; cases b <;> norm_num [bitValue]
    have read := tick (t := ⟨.sample,bs.length+1,0,a,c,readPass d⟩) env start
      (by simp [waiting,transit]) ⟨ha,hc,hz,by simp [hb],rbox⟩
      (read_eval T.ports m v env.unit (bs.length+1) a c d)
    have sample := tick (t := ⟨.update b,bs.length+1,0,a,c,readPass d⟩) env read
      (by simp) ⟨ha,hc,hz,bitbox,rbox⟩
      (sample_eval T.ports m v env.unit (bs.length+1) a c (readPass d) b bit)
    have push := tick (t := ⟨waiting bs,bs.length,0,a,c,(step m d).2⟩) env sample
      (by simp) ⟨ha,hc,hz,bitbox,rbox⟩
      (update_eval T.ports m v env.unit bs.length a c (readPass d) b)
    obtain ⟨_,_,eq,rs,_,zero⟩ := RobustCodeStackDecode.step_correct hm d b bs ds hr small
    have next : |(step m d).2.zcode - BaseFourCodeInit.word 1 bs| < codeTolerance bs.length := by
      rw [eq, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      have scale : 4 * codeTolerance (b :: bs).length = codeTolerance bs.length := by
        simp only [List.length_cons, codeTolerance, pow_succ]
        ring
      exact (mul_lt_mul_of_pos_left err (by norm_num : (0:ℝ)<4)).trans_eq scale
    have bound : |(step m d).2.zcode| ≤ 2 := by
      have range := SignedAmplify.clamp_range (4*d.zcode - 1 - (readPass d).readSlot)
      exact (abs_le.mpr range).trans (by norm_num : (1:ℝ) ≤ 2)
    obtain ⟨last,track⟩ := ih (symbol hm b :: ds) _ bound zero rs next push
    constructor
    · rw [List.length_cons, show i + 3*(bs.length+1) = i+1+1+1+3*bs.length by omega]
      exact last
    · rintro (_|j) t ht
      · simp at ht
        subst t
        exact ⟨_,sample,rfl,bit⟩
      · rw [show i+3*(j+1)+2 = i+1+1+1+3*j+2 by omega]
        exact track j t (by simpa using ht)

end Execution

/-! The F.5 interface is stated on the feedback row of the selected
network. No cache, stack suffix or future pass is supplied by the caller. -/

def raw (L : Layout p) (v : Vec p) (k n : ℕ) : Frame :=
  ⟨.amp,k,n,v (omegaSlot L 22),v (omegaSlot L 25),⟨v (omegaSlot L 23),0,0,0⟩⟩

def controlled (P : Ports L) (v : Vec p) (op : PC) : Prop :=
  (∀ j, v (slot P (.pc j)) = if j = op then 1 else 0) ∧
  (∀ j : Fin p, 24 + (nl L).base.states ≤ j.val → j.val < NoPELayout.digitalStart (nl L) →
    (∀ q, slot P (.pc q) ≠ j) → v j = 0)

/-- Exact boundary observations, including the two *encoded* counters.
Unmentioned coordinates of v are carried through unchanged. -/
structure Entry (T : Device L m) (seed : Phys p) (w : Fin n → Bool)
    (i k : ℕ) (v : Vec p) : Prop extends Running T v where
  reached : ∃ a : ℝ, 0 < a ∧ (T.state seed w i).hidden = a • pair v
  mode : controlled T.ports v .amp
  active : v (slot T.ports .active) = 1
  clock : v (slot T.ports .clock) = code k
  todo : v (slot T.ports .todo) = code n
  left : v (frontSlot L 22) = 0
  right : v (frontSlot L 23) = 0
  bit : v (omegaSlot L 24) = 0
  dormant : ∀ j, v (ctrl L j) = 0
  accept : v (frontSlot L 21) = 0
  small : |v (omegaSlot L 22)| ≤ 1/4
  offsetBox : |v (omegaSlot L 25)| ≤ 1
  remBox : |v (omegaSlot L 23)| ≤ 2
  error : |(2:ℝ)^k * v (omegaSlot L 22) - bitCode w| < codeTolerance n

variable {T : Device L m} {seed : Phys p} {w : Fin n → Bool} {v : Vec p} {i k : ℕ}

theorem entry_row (E : Entry T seed w i k v) :
    AtRow T seed w v i (raw L v k n) := by
  have eq : image T.ports v (raw L v k n) = v := by
    funext j
    by_cases hj : ∃ b, slot T.ports b = j
    · obtain ⟨b,rfl⟩ := hj
      rw [image_slot]
      symm
      cases b with
      | active => exact E.active
      | clock => exact E.clock
      | todo => exact E.todo
      | pc q => exact E.mode.1 q
      | right => exact E.right
      | bit => exact E.bit
      | _ => rfl
    · simp [image, put, hj]
  rw [AtRow, eq]
  exact E.reached

theorem code_range (w : Fin n → Bool) : 0 ≤ bitCode w ∧ bitCode w ≤ 1 := by
  unfold bitCode
  induction (List.ofFn w).reverse with
  | nil => simp [BaseFourCodeInit.word]
  | cons b bs ih =>
    cases b <;> simp only [BaseFourCodeInit.word, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [ih.1, ih.2]

def restored (L : Layout p) (v : Vec p) (k : ℕ) := CodeRescale.run k (v (omegaSlot L 22))
def initial (L : Layout p) (v : Vec p) (k n : ℕ) : Registers :=
  ⟨offset n + restored L v k,0,0,0⟩

theorem restore_error (E : Entry T seed w i k v) (hk : 1 ≤ k) :
    restored L v k = clip ((2:ℝ)^k * v (omegaSlot L 22)) ∧
    (0 ≤ restored L v k ∧ restored L v k ≤ 1) ∧
    |(initial L v k n).zcode - trueCode w| < codeTolerance n := by
  have hs := CodeRescale.restore_spec k hk _ _ _ (code_range w) E.error
  dsimp only at hs
  rw [mul_comm ((2:ℝ)^k), mul_div_cancel_right₀ _ (by positivity)] at hs
  refine ⟨hs.1.trans (congrArg clip (mul_comm _ _)), hs.2.1, ?_⟩
  rw [BaseFourCodeInit.trueCode_eq_offset_add]
  simp only [initial, add_sub_add_left_eq_sub]
  exact hs.2.2

def firstRead (i k n : ℕ) := i+k+1+n+1
def elapsed (k n : ℕ) := k+1+n+1+3*n+1

theorem at_read (E : Entry T seed w i k v) (hn : 0 < n) (hk : 1 ≤ k) :
    AtRow T seed w v (firstRead i k n)
      ⟨.read,n,0,restored L v k,offset n,initial L v k n⟩ := by
  let d : Registers := ⟨v (omegaSlot L 23),0,0,0⟩
  have hz : |d.zcode| ≤ 2 := E.remBox
  have hb : |d.readSlot| ≤ 1 := by simp [d]
  have hr : |d.rightStack| ≤ 1 := by simp [d]
  have source : AtRow T seed w v i
      ⟨transit k .amp .clear,k,n,v (omegaSlot L 22),v (omegaSlot L 25),d⟩ := by
    rw [show transit k .amp .clear = .amp by simp [transit, Nat.ne_of_gt hk]]
    exact entry_row E
  have amp := amplify_rows E.toRunning E.small E.offsetBox hz hb hr source k le_rfl
  rw [Nat.sub_self] at amp
  obtain ⟨_,⟨lo,hi⟩,_⟩ := restore_error E hk
  have bound : |restored L v k| ≤ 1 := by rwa [abs_of_nonneg lo]
  have cleared := tick (t := ⟨.shift,0,n,restored L v k,0,d⟩)
    E.toRunning amp (by simp [transit]) ⟨bound,E.offsetBox,hz,hb,hr⟩
    (clear_eval T.ports m v E.unit n _ _ d)
  have loop := offset_rows E.toRunning bound hz hb hr
    (by rw [show transit n .shift .load = .shift by simp [transit, hn.ne']]; exact cleared :
      AtRow T seed w v (i+k+1) ⟨transit n .shift .load,0,n,restored L v k,0,d⟩) n le_rfl
  rw [Nat.sub_self] at loop
  exact tick E.toRunning loop (by simp [transit]) ⟨bound,offset_bound n,hz,hb,hr⟩
    (load_eval T.ports m v E.unit _ _ _ d)

theorem read_and_push (E : Entry T seed w i k v) (hn : 0 < n) (hk : 1 ≤ k) (hm : 2 ≤ m) :
    let d := initial L v k n
    let last := (RobustCodeStackDecode.run m n d).2
    AtRow T seed w v (firstRead i k n + 3*n)
      ⟨.finish,0,0,restored L v k,offset n,last⟩ ∧
    ∀ j b, (List.ofFn w).reverse[j]? = some b →
      Sampled T seed w v (firstRead i k n+3*j+2) b := by
  intro d last
  let bs := (List.ofFn w).reverse
  have len : bs.length = n := by simp [bs]
  obtain ⟨_,⟨lo,hi⟩,err⟩ := restore_error E hk
  have bound : |restored L v k| ≤ 1 := by rwa [abs_of_nonneg lo]
  have hz : |d.zcode| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [offset_bound n] :
      |offset n| + |restored L v k| ≤ 2)
  have start : AtRow T seed w v (firstRead i k n)
      ⟨waiting bs,bs.length,0,restored L v k,offset n,d⟩ := by
    rw [waiting, len, show transit n .read .finish = .read by simp [transit, hn.ne']]
    exact at_read E hn hk
  have exactRows := push_rows E.toRunning hm bs [] bound (offset_bound n) d hz rfl rfl
    (by rw [len]; exact err) start
  rw [len] at exactRows
  exact exactRows

/-! The caller may retain loading records at this boundary. Work-tape
erasure, head reset and installing the target state belong to F.9. -/

def finalFrame (hm : 2 ≤ m) (w : Fin n → Bool) (L : Layout p) (v : Vec p) (k : ℕ) : Frame :=
  ⟨.exit,0,0,restored L v k,offset n,
   ⟨0,0,Stack.encode ((List.ofFn w).map (symbol hm)),0⟩⟩

def output (T : Device L m) (hm : 2 ≤ m) (w : Fin n → Bool) (v : Vec p) (k : ℕ) :=
  image T.ports v (finalFrame hm w L v k)

/-- All other physical fields, including unconsumed loading records, are
read at their old addresses. The exact signed-pair equation refers to
the whole feedback vector, not just to the chosen decoder projections. -/
theorem decode_to_handoff (E : Entry T seed w i k v) (hn : 0 < n) (hk : 1 ≤ k) (hm : 2 ≤ m) :
    (∃ a : ℝ, 0 < a ∧ (T.state seed w (i+elapsed k n)).hidden =
      a • pair (output T hm w v k)) ∧
    (∀ j b, (List.ofFn w).reverse[j]? = some b →
      Sampled T seed w v (firstRead i k n+3*j+2) b) ∧
    (∀ t l a, (∀ j : Fin (n+2+t), cacheAt T.net (T.state seed w (t+1)).caches l a j.castSucc =
      cacheAt T.net (T.state seed w t).caches l a j) ∧
      cacheAt T.net (T.state seed w (t+1)).caches l a (Fin.last (n+2+t)) =
        bornKV (layerHead T.net l a) (passInput T.net (T.state seed w t).caches
          (T.state seed w t).hidden l)) := by
  obtain ⟨done,sequence⟩ := read_and_push E hn hk hm
  refine ⟨?_,sequence,T.history seed w⟩
  let d := initial L v k n
  let endD := (RobustCodeStackDecode.run m n d).2
  obtain ⟨_,⟨lo,hi⟩,err⟩ := restore_error E hk
  have bound : |restored L v k| ≤ 1 := by rwa [abs_of_nonneg lo]
  obtain ⟨_,_,small,right,left⟩ := RobustCodeStackDecode.decode_correct hm w d rfl err
  have rb : |endD.rightStack| ≤ 1 := by
    dsimp only [endD]
    rw [right, abs_of_nonneg (Stack.encode_bounds _).1]
    exact (Stack.encode_bounds _).2.trans ((Stack.cap_lt_half m).le.trans (by norm_num))
  have cleared (j : ℕ) (s : Registers) :
      (RobustCodeStackDecode.run m j s).2.readSlot = 0 ∨ j = 0 := by
    cases j with
    | zero => exact Or.inr rfl
    | succ j =>
      left
      suffices ∀ r (z : Registers), z.readSlot = 0 →
          (RobustCodeStackDecode.run m r z).2.readSlot = 0 from
        this j (step m s).2 rfl
      intro r
      induction r with
      | zero => exact fun _ h0 => h0
      | succ r ih => exact fun z _ => ih (step m z).2 rfl
  have bit : endD.readSlot = 0 := (cleared n d).resolve_right hn.ne'
  have last := tick (t := ⟨.exit,0,0,restored L v k,offset n,RobustCodeStackDecode.finish endD⟩)
    E.toRunning done (by simp) ⟨bound,offset_bound n,small.le.trans (by norm_num),
      by change |endD.readSlot| ≤ 1; simp [bit],rb⟩
    (finish_eval T.ports m v E.unit _ _ endD)
  have eq : RobustCodeStackDecode.finish endD =
      (⟨0,0,Stack.encode ((List.ofFn w).map (symbol hm)),0⟩ : Registers) := by
    simp only [RobustCodeStackDecode.finish, endD, right, left]
    rfl
  rw [eq, show firstRead i k n+3*n+1 = i+elapsed k n by unfold firstRead elapsed; omega] at last
  exact last

theorem control_outside (P : Ports L) (j : Fin p)
    (lo : 24 + (nl L).base.states ≤ j.val) (hi : j.val < NoPELayout.digitalStart (nl L))
    (outside : ∀ q, slot P (.pc q) ≠ j) : ¬ ∃ a, slot P a = j := by
  rintro ⟨a,rfl⟩
  have hc := P.place
  have ha := P.flagHigh
  have vr : (frontSlot L 23).val = 23 := rfl
  cases a with
  | pc q => exact outside q rfl
  | _ =>
    simp only [slot, omegaSlot, NoPELayout.analog, NoPELayout.workStart, NoPELayout.analogStart,
      NoPELayout.shadowStart, vr] at hi lo hc ha
    omega

theorem output_ports (E : Entry T seed w i k v) (hm : 2 ≤ m) :
    let y := output T hm w v k
    y (h L) = 1 ∧ y (frontSlot L 6) = 1 ∧
    y (frontSlot L 22) = 0 ∧ y (frontSlot L 23) = Stack.encode ((List.ofFn w).map (symbol hm)) ∧
    y (omegaSlot L 23) = 0 ∧ y (omegaSlot L 24) = 0 ∧
    y (slot T.ports .clock) = 0 ∧ y (slot T.ports .todo) = 0 ∧
    y (slot T.ports .active) = 0 ∧ controlled T.ports y .exit ∧
    (∀ j, y (ctrl L j) = 0) ∧ y (frontSlot L 21) = 0 ∧
    (∀ j, (∀ b, slot T.ports b ≠ j) → y j = v j) := by
  intro y
  have keep (j : Fin p) (hj : j.val ≤ 22 ∨ (24 ≤ j.val ∧ j.val < 24+(nl L).base.states)) :
      y j = v j := put_keep _ _ _ _ hj
  have index (b : Cell) : y (slot T.ports b) = cells (finalFrame hm w L v k) b :=
    image_slot _ _ _ _
  refine ⟨(image_h _ _ _).trans E.unit,?_,?_,index .right,index .rem,index .bit,
    index .clock,index .todo,index .active,⟨fun j => index (.pc j),?_⟩,?_,?_,?_⟩
  · exact (keep _ (.inl (by decide : (6:ℕ) ≤ 22))).trans (E.ready.2.trans E.unit)
  · exact (keep _ (.inl (by decide : (22:ℕ) ≤ 22))).trans E.left
  · intro j lo hi ext
    exact (dif_neg (control_outside T.ports j lo hi ext) :
      y j = v j).trans (E.mode.2 j lo hi ext)
  · intro j
    exact (keep _ (.inr (by simp [ctrl]))).trans (E.dormant j)
  · exact (keep _ (.inl (by decide : (21:ℕ) ≤ 22))).trans E.accept
  · intro j ext
    exact dif_neg (not_exists.mpr ext)

/-- The concrete input order can be inspected on the two actual SAMPLE
outputs. All four binary words use exactly the same groups. -/
theorem binary_decode (T : Device L m) (hm : 2 ≤ m) (seed : Phys p) (w : Fin 2 → Bool)
    (E : Entry T seed w i k v) (hk : 1 ≤ k) :
    Sampled T seed w v (i+k+6) (w 1) ∧ Sampled T seed w v (i+k+9) (w 0) ∧
    ∃ a : ℝ, 0 < a ∧ (T.state seed w (i+k+11)).hidden = a • pair (output T hm w v k) := by
  obtain ⟨out,order,_⟩ := decode_to_handoff E (by decide) hk hm
  have rev : (List.ofFn w).reverse = [w 1,w 0] := by
    simp [List.ofFn_succ]
  rw [rev] at order
  refine ⟨?_,?_,?_⟩
  · simpa only [firstRead, Nat.mul_zero, Nat.add_zero, Nat.add_assoc] using order 0 (w 1) rfl
  · simpa only [firstRead, Nat.add_assoc] using order 1 (w 0) rfl
  · simpa only [elapsed, Nat.add_assoc] using! out

/-- Signed underflows reach a zero restored accumulator on the actual
entry to READ. -/
theorem negative_clip (E : Entry T seed w i k v) (hn : 0 < n) (hk : 1 ≤ k)
    (neg : v (omegaSlot L 22) ≤ 0) :
    AtRow T seed w v (firstRead i k n) ⟨.read,n,0,0,offset n,⟨offset n,0,0,0⟩⟩ := by
  have clip0 := (restore_error E hk).1.trans (clip_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg))
  simpa only [initial, clip0, add_zero] using at_read E hn hk

/-- Agreement with the existing F.5 to F.7 reference code when the
caller has identified the accumulated sum on the physical port. -/
theorem moment_projection (L : Layout p) (v : Vec p) (k n : ℕ) (a t : ℕ → ℝ)
    (sum : v (omegaSlot L 22) = MomentAccPrefix.acc a t ((2:ℝ)^k) n)
    (s : BaseFourCodeInit.Registers) :
    let r := MomentDecodeHandoff.run n k a t s
    (restored L v k,offset n,(initial L v k n).zcode) = (r.accumulator,r.ccode,r.zcode) := by
  simp [MomentDecodeHandoff.run, BaseFourCodeInit.initDecoder, BaseFourCodeInit.counter_state,
    initial, restored, sum]

def projected (L : Layout p) (y : Vec p) : Registers :=
  ⟨y (omegaSlot L 23),y (omegaSlot L 24),y (frontSlot L 23),y (frontSlot L 22)⟩

/-- The logical consumer sees these physical projections. This statement
does not identify its cleanup/install transitions with further passes. -/
theorem logical_consumer (E : Entry T seed w i k v) (hk : 1 ≤ k) (hm : 2 ≤ m)
    {q u t : ℕ} (M : Machine.Program q m) (A : Finset (Fin q)) (q0 : Fin q)
    (work : Fin u → ℝ) (heads : Fin t → ℕ) :
    DecodedMachineHandoff.enter M A q0 (DecodedMachineHandoff.loaderExit
      (projected L (output T hm w v k)) work heads 1) =
        ⟨Machine.encodeConfig ⟨q0, [], (List.ofFn w).map (symbol hm)⟩,
          .idle, DecodedMachineHandoff.accepted A q0, fun _ => 0, fun _ => 0, 1, 1⟩ := by
  obtain ⟨_,_,hl,hr,hz,hb,_⟩ := output_ports E hm
  have he := (restore_error E hk).2.2
  obtain ⟨_,_,_,rs,ls⟩ := RobustCodeStackDecode.decode_correct hm w (initial L v k n) rfl he
  have proj : projected L (output T hm w v k) =
      RobustCodeStackDecode.finish (RobustCodeStackDecode.run m n (initial L v k n)).2 := by
    simp only [projected, hz, hb, hr, hl, RobustCodeStackDecode.finish, rs, ls]
    rfl
  rw [proj]
  exact DecodedMachineHandoff.decoded_handoff hm M A q0 w _ rfl rfl he work heads 1

namespace Binary
open F4SameRunRecordConsumer.NativeReturnGate
open F4SameRunRecordConsumer.NativeReturnGate.Relocated.Settle

/-- The bridge is specialized to the certified two-symbol delivery. The
constants below depend only on the record format and the values 35 and 2.
The actual two tape coordinates, not an index into the word, drive it. -/
def record (j : ℕ) := BootstrapConstant.encode (F4SameRunHornerInit.RecordEmit.word j)

theorem record_pos (j : ℕ) : 0 < record j := by
  unfold record F4SameRunHornerInit.RecordEmit.word F4ReciprocalBitStream.frame
  rw [BootstrapConstant.encode]
  exact div_pos (add_pos_of_pos_of_nonneg (by positivity)
    (BootstrapConstant.encode_interval _).1) (by positivity)

def convert (i : Fin p) (j : ℕ) : Row p :=
  (SeedCounter.rational j / record j) • basis i

theorem converted (i : Fin p) (j : ℕ) (v : Vec p)
    (value : v i = Stack.encode (F4SameRunHornerInit.RecordEmit.word j)) :
    dot (convert i j) v = code j := by
  have ne : (record j : ℝ) ≠ 0 := by exact_mod_cast (record_pos j).ne'
  rw [convert, dot_smul, dot_basis, value, ← BootstrapConstant.cast_encode,
    Rat.cast_div, SeedCounter.rational_cast]
  exact div_mul_cancel₀ _ ne

def clean (L : Layout p) (j : Fin p) : Prop :=
  21 ≤ j.val ∧ j.val < NoPELayout.digitalStart (nl L)

instance (L : Layout p) (j : Fin p) : Decidable (clean L j) := by unfold clean; infer_instance

def oldRow (L : Layout p) (j : Fin p) : Row p := if clean L j then 0 else basis j

def prepare (P : Ports L) : Cell → Row p
  | .acc => basis (omegaSlot L 22)
  | .clock => convert (slot P .clock) 35
  | .todo => convert (slot P .todo) 2
  | .active | .pc .amp => carrier L
  | _ => 0

def adapter (P : Ports L) : Groups.Group p 0 :=
  ⟨put P (oldRow L) (prepare P), 0, 0⟩

def prepared (P : Ports L) (z : Vec p) := Groups.eval (adapter P) z

theorem prepared_slot (P : Ports L) (z : Vec p) (b : Cell) :
    prepared P z (slot P b) = dot (prepare P b) z := by
  change dot (put P (oldRow L) (prepare P) (slot P b)) z + dot (0 : Fin 0 → ℚ) _ = _
  rw [put_slot,dot_zero,add_zero]

theorem prepared_keep (P : Ports L) (z : Vec p) (i : Fin p) (hi : ¬∃ j, slot P j = i) :
    prepared P z i = if clean L i then 0 else z i := by
  change dot (put P (oldRow L) (prepare P) i) z + dot (0 : Fin 0 → ℚ) _ = _
  rw [put,dif_neg hi,dot_zero,add_zero,oldRow]
  split <;> simp

theorem prepared_low (P : Ports L) (z : Vec p) (i : Fin p) (hi : i.val ≤ 22 ∨
    (24 ≤ i.val ∧ i.val < 24+(nl L).base.states)) :
    prepared P z i = if 21 ≤ i.val then 0 else z i := by
  rw [prepared_keep _ _ _ (by rintro ⟨j,rfl⟩; have := slot_range P j; omega)]
  have : i.val < NoPELayout.digitalStart (nl L) := by
    simp only [NoPELayout.digitalStart, Initialization.constant]
    omega
  simp [clean, this]

structure Receipt (P : Ports L) (z : Vec p) (bits : Fin 2 → Bool) : Prop where
  unit : z (h L) = 1
  ready : Initialization.Ready (nl L).base z
  quiet : z (SampleSlots.reg (sl L) 9) = 0
  pc9 : z (PrepareSlots.pc (pl L) 9) = 1
  ck : z (slot P .clock) = Stack.encode (F4SameRunHornerInit.RecordEmit.word 35)
  cn : z (slot P .todo) = Stack.encode (F4SameRunHornerInit.RecordEmit.word 2)
  small : |z (omegaSlot L 22)| ≤ 1/4
  err : |(2:ℝ)^35 * z (omegaSlot L 22) - bitCode bits| < codeTolerance 2

variable {P : Ports L} {z : Vec p} {bits : Fin 2 → Bool}

theorem pc_word (hz : Receipt P z bits) (j : PC) :
    prepared P z (slot P (.pc j)) = if j = .amp then 1 else 0 := by
  rw [prepared_slot]
  cases j <;> simp [prepare,carrier,hz.unit]

theorem prepare_box (hz : Receipt P z bits) {R : ℚ} (hR : 2 ≤ R)
    (hzR : ScaleBounds.Bounded R z) : ScaleBounds.Bounded R (prepared P z) := by
  have bd : (2:ℝ) ≤ R := by exact_mod_cast hR
  have cnt (i : ℕ) : |code i| ≤ R := by
    rw [abs_of_nonneg (SeedCounter.code_bounds _).1]
    linarith [(SeedCounter.code_bounds i).2]
  intro j
  by_cases mem : ∃ b, slot P b = j
  · obtain ⟨b,rfl⟩ := mem
    cases b with
    | pc q => rw [pc_word hz]; split <;> norm_num <;> linarith
    | clock => rw [prepared_slot, prepare, converted _ _ _ hz.ck]; exact cnt _
    | todo => rw [prepared_slot, prepare, converted _ _ _ hz.cn]; exact cnt _
    | acc => rw [prepared_slot, prepare, dot_basis]; exact hzR _
    | _ => simp [prepared_slot,prepare,carrier,hz.unit]; linarith
  · rw [prepared_keep _ _ _ mem]
    split
    · rw [abs_zero]; linarith
    · exact hzR _

theorem prepared_entry (hz : Receipt T.ports z bits) (hzR : ScaleBounds.Bounded T.R z)
    (actual : ∃ a : ℝ, 0 < a ∧ (T.state seed bits i).hidden = a • pair (prepared T.ports z)) :
    Entry T seed bits i 35 (prepared T.ports z) := by
  let y := prepared T.ports z
  have low : ∀ j : Fin p, j.val ≤ 9 → y j = z j := by
    intro j hj
    unfold y
    rw [prepared_low _ _ _ (.inl (by omega)),
      if_neg (by omega)]
  have rq := NativeF5Quiet.reader_quiet L z y low hz.ready hz.quiet
  have acc : y (omegaSlot L 22) = z (omegaSlot L 22) :=
    (prepared_slot T.ports z .acc).trans (dot_basis _ _)
  refine { unit := (low _ (by decide : (0:ℕ) ≤ 9)).trans hz.unit
           ready := rq.1
           quiet := rq.2
           box := prepare_box hz T.radius hzR
           reached := actual
           mode := ⟨pc_word hz,?_⟩
           active := (prepared_slot T.ports z .active).trans ((dot_basis _ _).trans hz.unit)
           clock := (prepared_slot T.ports z .clock).trans (converted _ _ _ hz.ck)
           todo := (prepared_slot T.ports z .todo).trans (converted _ _ _ hz.cn)
           left := ?_
           right := (prepared_slot T.ports z .right).trans (dot_zero _)
           bit := (prepared_slot T.ports z .bit).trans (dot_zero _)
           dormant := ?_
           accept := ?_
           small := ?_
           offsetBox := ?_
           remBox := ?_
           error := ?_ }
  · intro j lo hi outside
    rw [prepared_keep _ _ _ (control_outside T.ports j lo hi outside), if_pos
      (show clean L j from ⟨by omega,hi⟩)]
  · rw [prepared_low _ _ _ (.inl (by decide : (22:ℕ) ≤ 22)), if_pos (show 21 ≤ (frontSlot L 22).val from (by decide : (21:ℕ) ≤ 22))]
  · intro j
    rw [prepared_low _ _ _ (.inr (by simp [ctrl])), if_pos (by simp [ctrl]; omega)]
  · rw [prepared_low _ _ _ (.inl (by decide : (21:ℕ) ≤ 22)), if_pos (show 21 ≤ (frontSlot L 21).val from le_rfl)]
  · change |y (omegaSlot L 22)| ≤ _
    rw [acc]; exact hz.small
  · have eq : y (omegaSlot L 25) = 0 := (prepared_slot T.ports z .off).trans (dot_zero _)
    change |y (omegaSlot L 25)| ≤ _
    simp [eq]
  · have eq : y (omegaSlot L 23) = 0 := (prepared_slot T.ports z .rem).trans (dot_zero _)
    change |y (omegaSlot L 23)| ≤ _
    simp [eq]
  · change |(2:ℝ)^35 * y (omegaSlot L 22) - bitCode bits| < _
    rw [acc]; exact hz.err

/-! Test both the actual PC and the presence of the second count
record. PC9 alone is also live after the first moment. The diagonal
change of basis below is folded into the rational input weights. -/

variable {r s : ℕ}

def times (f : Fin p) (a : ℚ) (i : Fin p) := if i = f then a else 1
def input (f : Fin p) (a : ℚ) (x : Vec p) : Vec p :=
  fun i => (times f a i : ℝ) * x i

def pre (f : Fin p) (a : ℚ) (g : Groups.Group p r) : Groups.Group p r where
  A i j := g.A i j * times f a j
  C i j := g.C i j * times f a j
  D := g.D

theorem pre_eval (f : Fin p) (a : ℚ) (g : Groups.Group p r) (x : Vec p) :
    Groups.eval (pre f a g) x = Groups.eval g (input f a x) := by
  have dotEq (row : Row p) : dot (fun j => row j * times f a j) x = dot row (input f a x) := by
    simp [dot,input,mul_assoc]
  funext i
  change dot (fun j => g.A i j * times f a j) x +
    dot (g.D i) (fun k => relu (dot (fun j => g.C k j * times f a j) x)) =
    dot (g.A i) (input f a x) + dot (g.D i) (fun k => relu (dot (g.C k) (input f a x)))
  simp only [dotEq]

theorem cancel_scale (f : Fin p) (a : ℚ) (ha : 0 < a) (x : Vec p) :
    input f a (input f a⁻¹ x) = x := by
  funext i
  have nz : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  by_cases hi : i = f <;> simp [input,times,hi,nz]

def mux (c f : Fin p) (R : ℚ) (g : Groups.Group p r) (b : Groups.Group p s) :=
  SelectGroup.select g b c f (SelectGroup.boxBudget g b R)

abbrev pc9 (L : Layout p) := PrepareSlots.pc (pl L) 9

def paid (L : Layout p) (f : Fin p) (a R : ℚ) (g : Groups.Group p r) (b : Groups.Group p s) :=
  pre f a⁻¹ (mux (h L) f R (pre f a g) (pre f a b))

theorem paid_eval (L : Layout p) (f : Fin p) (a R : ℚ) (g : Groups.Group p r) (b : Groups.Group p s)
    (ne : h L ≠ f) (ha : 0 < a) (hR : 2 ≤ R) (x : Vec p) (box : ScaleBounds.Bounded R x) (one : x (h L) = 1)
    (mark : x f = 0 ∨ x f = (a : ℝ)) :
    Groups.eval (paid L f a R g b) x =
      if x f = 0 then Groups.eval g x else Groups.eval b x := by
  let y := input f a⁻¹ x
  have nz : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have other (i : Fin p) (ne : i ≠ f) : y i = x i := by simp [y,input,times,ne]
  have hv : y (h L) = 1 := (other _ ne).trans one
  have hf : y f = if x f = 0 then 0 else 1 := by
    rcases mark with e|e <;> simp [y,input,times,e,nz]
  have by' : ScaleBounds.Bounded R y := by
    intro j
    by_cases eq : j = f
    · have : (2:ℝ) ≤ R := by exact_mod_cast hR
      rw [eq,hf]; split <;> norm_num <;> linarith
    rw [other j eq]; exact box j
  have pos : 0 ≤ R := by linarith
  change Groups.eval (pre f a⁻¹ (mux (h L) f R (pre f a g) (pre f a b))) x =
    if x f = 0 then _ else _
  rw [pre_eval, mux]
  split
  · rw [SelectGroup.select_off_box _ _ _ _ R pos y by' hv (by rw [hf,if_pos ‹_›]),
      pre_eval,show input f a y = x from cancel_scale f a ha x]
  · rw [SelectGroup.select_on_box _ _ _ _ R pos y by' hv (by rw [hf,if_neg ‹_›]),
      pre_eval,show input f a y = x from cancel_scale f a ha x]

/-- Capture the old entry test once. The last F.5 pass can set PC9 in
the penultimate column, so intermediate PC9 values cannot select us. -/
def mark (P : Ports L) : Groups.Group p 0 :=
  ⟨fun i => if i = slot P (.pc .amp) then carrier L else basis i, 0, 0⟩

def marked (P : Ports L) (z : Vec p) := Function.update z (slot P (.pc .amp)) (1:ℝ)

theorem mark_eval (P : Ports L) (z : Vec p) (one : z (h L) = 1) :
    Groups.eval (mark P) z = marked P z := by
  funext j
  change dot (if j = slot P (.pc .amp) then carrier L else basis j) z +
    dot (0 : Fin 0 → ℚ) _ = _
  rw [dot_zero, add_zero]
  by_cases eq : j = slot P (.pc .amp)
  · subst j; simp [marked,carrier,one]
  simp [marked,eq]

theorem unmark (P : Ports L) (z : Vec p) :
    prepared P (marked P z) = prepared P z := by
  have keep (b : Cell) (ne : b ≠ .pc .amp) : marked P z (slot P b) = z (slot P b) :=
    Function.update_of_ne (fun e => ne (slot_inj P e)) _ _
  have unit : marked P z (h L) = z (h L) := by
    apply Function.update_of_ne
    intro e
    have lt := slot_range P (.pc .amp)
    have bad : (slot P (.pc .amp)).val = 0 := congrArg Fin.val e.symm
    omega
  funext i
  by_cases mem : ∃ j, slot P j = i
  · obtain ⟨b,rfl⟩ := mem
    rw [prepared_slot,prepared_slot]
    cases b with
    | acc => exact (dot_basis _ _).trans ((keep .acc (by decide)).trans (dot_basis _ _).symm)
    | clock => simp only [prepare,convert,dot_smul,dot_basis,keep .clock (by decide)]
    | todo => simp only [prepare,convert,dot_smul,dot_basis,keep .todo (by decide)]
    | pc q => cases q <;> simp [prepare, carrier, unit]
    | _ => simp [prepare, carrier, unit]
  rw [prepared_keep _ _ _ mem,prepared_keep _ _ _ mem,marked,
      Function.update_of_ne (show i ≠ _ from fun e => mem ⟨.pc .amp,e.symm⟩)]

def arm (P : Ports L) (first : Bool) := if first then pc9 L else slot P (.pc .amp)

/-- Gate the entry by the length tape *before* testing PC9. All passes
with a blank tape (including the first return) bypass the PC test. -/
def key (P : Ports L) (first : Bool) := slot P (if first then .todo else .pc .amp)

def weight (first : Bool) : ℚ := if first then record 2 else 1

theorem key_ne (P : Ports L) (first : Bool) : h L ≠ key P first := by
  intro eq
  have hr := slot_range P (if first then .todo else .pc .amp)
  have low : (key P first).val = 0 := congrArg Fin.val eq.symm
  unfold key at low
  omega

theorem weight_pos (first : Bool) : 0 < weight first := by
  cases first
  · exact zero_lt_one
  · exact record_pos 2

def column (P : Ports L) (R : ℚ) (first : Bool)
    (z : Groups.Group p r × Groups.Group p 0) :=
  paid L (key P first) (weight first) R z.1
    (mux (h L) (arm P first) R z.1 (if first then mark P else z.2))

def Prior (P : Ports L) (R : ℚ) (first : Bool) (x : Vec p) : Prop :=
  x (h L) = 1 ∧ x (slot P .active) = 0 ∧ ScaleBounds.Bounded R x ∧
    (x (key P first) = 0 ∨ (x (key P first) = (weight first:ℝ) ∧ x (arm P first) = 0))

theorem column_off (P : Ports L) (R : ℚ) (hR : 2 ≤ R) (first : Bool)
    (b : Groups.Group p r × Groups.Group p 0) (x : Vec p) (off : Prior P R first x) :
    Groups.eval (column P R first b) x = Groups.eval b.1 x := by
  obtain ⟨one,_,box,low|⟨high,empty⟩⟩ := off
  · rw [column,paid_eval _ _ _ _ _ _ (key_ne P first) (weight_pos first) hR x box one
      (.inl low),if_pos low]
  rw [column,paid_eval _ _ _ _ _ _ (key_ne P first) (weight_pos first) hR x box one
    (.inr high),mux,SelectGroup.select_off_box _ _ _ _ _ (by linarith) _ box one empty,ite_self]

theorem column_on (P : Ports L) (R : ℚ) (hR : 2 ≤ R) (first : Bool)
    (b : Groups.Group p r × Groups.Group p 0) (x : Vec p)
    (box : ScaleBounds.Bounded R x) (one : x (h L) = 1) (on : x (arm P first) = 1)
    (cn : x (slot P .todo) = Stack.encode (F4SameRunHornerInit.RecordEmit.word 2)) :
    Groups.eval (column P R first b) x = Groups.eval (if first then mark P else b.2) x := by
  have hn : x (key P first) = (weight first:ℝ) := by
    cases first
    · simpa only [weight, Bool.false_eq_true, if_false, Rat.cast_one] using! on
    · exact cn.trans (BootstrapConstant.cast_encode _).symm
  have pos : (0:ℝ) < weight first := by exact_mod_cast weight_pos first
  rw [column,paid_eval _ _ _ _ _ _ (key_ne P first) (weight_pos first) hR x box one
    (.inr hn),if_neg (show x (key P first) ≠ 0 by rw [hn]; exact pos.ne'),mux,
    SelectGroup.select_on_box _ _ _ _ _ (by linarith) _ box one on]

def routed (P : Ports L) (R : ℚ) (first : Bool)
    (cs : List (Groups.Group p r × Groups.Group p 0)) :=
  match cs with
  | [] => []
  | b :: bs => column P R first b :: bs.map (column P R false)

theorem routed_false (P : Ports L) (R : ℚ) (cs : List (Groups.Group p r × Groups.Group p 0)) :
    routed P R false cs = cs.map (column P R false) := by cases cs <;> rfl

def traceOff (P : Ports L) (R : ℚ) (first : Bool) (gs : List (Groups.Group p r)) (x : Vec p) : Prop :=
  match gs with
  | [] => True
  | g :: rest => Prior P R first x ∧
    NativeLayerPlan.Along (Prior P R false) rest (Groups.eval g x)

theorem traceOff_false (P : Ports L) (R : ℚ) (gs : List (Groups.Group p r)) (x : Vec p) :
    traceOff P R false gs x = NativeLayerPlan.Along (Prior P R false) gs x := by
  cases gs <;> rfl

/-- The spare wires and ordinary box needed on the old layers. PC9 is
irrelevant after the first layer, even if it changes during commit. -/
def Clear (P : Ports L) (R : ℚ) (x : Vec p) : Prop :=
  x (h L) = 1 ∧ x (slot P .active) = 0 ∧ ScaleBounds.Bounded R x ∧ x (slot P (.pc .amp)) = 0

theorem guarded {P : Ports L} {R : ℚ} {gs : List (Groups.Group p r)} {x : Vec p}
    (safe : NativeLayerPlan.Along (Clear P R) gs x)
    (keyOff : x (slot P .todo) = 0 ∨
      (x (slot P .todo) = (record 2:ℝ) ∧ x (pc9 L) = 0)) :
    traceOff P R true gs x := by
  have rest (cs : List (Groups.Group p r)) (y : Vec p)
      (ok : NativeLayerPlan.Along (Clear P R) cs y) :
      NativeLayerPlan.Along (Prior P R false) cs y := by
    induction cs generalizing y with
    | nil => exact trivial
    | cons g cs ih =>
      obtain ⟨⟨one,low,box,amp⟩,more⟩ := ok
      exact ⟨⟨one,low,box,.inl amp⟩,ih _ more⟩
  cases gs with
  | nil => exact trivial
  | cons g gs =>
    obtain ⟨⟨one,low,box,_⟩,tail⟩ := safe
    exact ⟨⟨one,low,box,keyOff⟩,rest _ _ tail⟩

def columns (P : Ports L) (R : ℚ) (gs : List (Groups.Group p r)) :=
  routed P R true (NativeSplice.columns gs [adapter P])

theorem columns_length (P : Ports L) (R : ℚ) (gs : List (Groups.Group p r)) (fit : 2 ≤ gs.length) :
    (columns P R gs).length = gs.length := by
  have eq := congrArg List.length (NativeSplice.columns_projections gs [adapter P]
    ((by decide : 1 ≤ 2).trans fit)).1
  rw [List.length_map] at eq
  unfold columns
  rw [← eq]
  cases NativeSplice.columns gs [adapter P] <;> simp [routed]

def deploy (P : Ports L) (m : ℕ) (R : ℚ) (hR : 2 ≤ R) (eps c : ℚ) (he : 0 < eps)
    (gs : List (Groups.Group p r)) (fit : 2 ≤ gs.length) : Device L m :=
  ⟨P,_,columns P R gs,by rw [columns_length P R gs fit]; exact (by decide : 1 ≤ 2).trans fit,R,hR,eps,he,c⟩

variable (P : Ports L) (m : ℕ) (R : ℚ) (hR : 2 ≤ R) (eps c : ℚ) (he : 0 < eps)
    (gs : List (Groups.Group p r)) (fit : 2 ≤ gs.length)

theorem before (x : Vec p) (hx : traceOff P R true gs x)
    {a : ℝ} (ha : 0 < a) :
    Groups.runBlocks eps (FixedTransport.gain L eps) (deploy P m R hR eps c he gs fit).groups
      (a • pair x) = Groups.runBlocks eps (FixedTransport.gain L eps) gs (a • pair x) := by
  let K := FixedTransport.gain L eps
  have pos := DispatchMergeBudget.gain_pos L (23/100) eps F4ReturnInitPC.ratioPC he
  have walk (first : Bool) (cs : List (Groups.Group p r × Groups.Group p 0)) (v : Vec p)
      (ok : traceOff P R first (cs.map Prod.fst) v)
      {u : ℝ} (hu : 0 < u) :
      NativeLayerPlan.Along (NativeLayerPlan.port (h L) (slot P .active) R 0)
        (routed P R first cs) v ∧
      Groups.runBlocks eps K (routed P R first cs) (u • pair v) =
        Groups.runBlocks eps K (cs.map Prod.fst) (u • pair v) := by
    induction cs generalizing first v u with
    | nil => exact ⟨trivial,rfl⟩
    | cons b cs ih =>
      obtain ⟨now,tail⟩ := ok
      have eq := column_off P R hR first b v now
      obtain ⟨path,out⟩ := ih false (Groups.eval b.1 v) (by rw [traceOff_false]; exact tail) (nextScale_pos he pos b.1.A b.1.C b.1.D hu v)
      rw [routed_false] at path out
      constructor
      · simp only [routed,NativeLayerPlan.Along]
        exact ⟨⟨now.1,now.2.1,now.2.2.1⟩,by rw [eq]; exact path⟩
      · simp only [List.map_cons,Groups.runBlocks,routed]
        rw [SelectGroup.block_eq_of_eval _ _ (h L).isLt eps K he pos v hu eq,
            computationBlock_pair (h L).isLt he pos _ _ _ hu]
        exact out
  have eq := (NativeSplice.columns_projections gs [adapter P] ((by decide : 1 ≤ 2).trans fit)).1
  rw [← eq] at hx
  obtain ⟨path,blocks⟩ := walk true _ x hx ha
  rw [eq] at blocks
  exact ((deploy P m R hR eps c he gs fit).prior_blocks x path ha).trans blocks

theorem convert_run {z : Vec p} (hz : Receipt P z bits) (box : ScaleBounds.Bounded R z)
    (low : z (slot P .active) = 0) :
    Groups.run (deploy P m R hR eps c he gs fit).groups z = prepared P z := by
  let aux := NativeLayerPlan.port (h L) (slot P .active) R 0
  let y := marked P z
  have unit : y (h L) = 1 := by
    unfold y marked
    rw [Function.update_of_ne]
    · exact hz.unit
    · intro e
      have lt := slot_range P (.pc .amp)
      have bad : (slot P (.pc .amp)).val = 0 := congrArg Fin.val e.symm
      omega
  have keep (b : Cell) (ne : b ≠ .pc .amp) : y (slot P b) = z (slot P b) :=
    Function.update_of_ne (fun e => ne (slot_inj P e)) _ _
  have ylow := (keep .active (by decide)).trans low
  have ybox : ScaleBounds.Bounded R y := by
    intro j
    by_cases eq : j = slot P (.pc .amp)
    · have bd : (2:ℝ) ≤ R := by exact_mod_cast hR
      simp only [y,marked,eq,Function.update_self,abs_one]; linarith
    simpa only [y,marked,Function.update_of_ne eq] using box j
  have go (b : Groups.Group p r × Groups.Group p 0) :
      Groups.eval (column P R false b) y = Groups.eval b.2 y :=
    column_on P R hR false b y ybox unit (Function.update_self _ _ _)
      ((keep .todo (by decide)).trans hz.cn)
  have walk (cs : List (Groups.Group p r × Groups.Group p 0)) (j : ℕ)
      (shape : cs.map Prod.snd =
        List.replicate j (NativeLayerPlan.idle p 0) ++ [adapter P]) :
      NativeLayerPlan.Along aux (cs.map (column P R false)) y ∧
      Groups.run (cs.map (column P R false)) y = prepared P y := by
    induction j generalizing cs with
    | zero =>
      cases cs with
      | nil => simp at shape
      | cons b rest =>
        simp only [List.map_cons, List.replicate_zero, List.nil_append, List.cons.injEq,
          List.map_eq_nil_iff] at shape
        obtain ⟨eq,rfl⟩ := shape
        exact ⟨⟨⟨unit,ylow,ybox⟩,trivial⟩,(go b).trans
          (congrArg (fun u => Groups.eval u y) eq)⟩
    | succ j ih =>
      cases cs with
      | nil => simp at shape
      | cons b rest =>
        rw [List.map_cons,List.replicate_succ,List.cons_append,List.cons.injEq] at shape
        have eq := go b
        rw [shape.1, NativeLayerPlan.idle_eval] at eq
        obtain ⟨path,run⟩ := ih rest shape.2
        simp only [List.map_cons,NativeLayerPlan.Along,Groups.run,eq]
        exact ⟨⟨⟨unit,ylow,ybox⟩,path⟩,run⟩
  have both : NativeLayerPlan.Along aux (columns P R gs) z ∧
      Groups.run (columns P R gs) z = prepared P z := by
    have parts := NativeSplice.columns_projections gs [adapter P] ((by decide : 1 ≤ 2).trans fit)
    have shape : (NativeSplice.columns gs [adapter P]).map Prod.snd =
        NativeLayerPlan.idle p 0 :: (List.replicate (gs.length-2) (NativeLayerPlan.idle p 0) ++ [adapter P]) := by
      rw [parts.2,NativeLayerPlan.padded,show gs.length - [adapter P].length = (gs.length-2)+1 by simp; omega,
        List.replicate_succ,List.cons_append]
    unfold columns
    generalize hcs : NativeSplice.columns gs [adapter P] = all at shape ⊢
    cases all with
    | nil => simp at shape
    | cons b cs =>
      have ne := column_on P R hR true b z box hz.unit hz.pc9 hz.cn
      change Groups.eval (column P R true b) z = Groups.eval (mark P) z at ne
      rw [mark_eval P z hz.unit] at ne
      simp only [routed,NativeLayerPlan.Along,Groups.run,ne]
      simp only [List.map_cons,List.cons.injEq] at shape
      obtain ⟨path,out⟩ := walk cs (gs.length-2) shape.2
      exact ⟨⟨⟨hz.unit,low,box⟩,path⟩,out.trans (unmark P z)⟩
  obtain ⟨path,out⟩ := both
  let T := deploy P m R hR eps c he gs fit
  have silent := NativeLatch.clean_take (h L) (slot P .active) R (by linarith)
    T.old [(pick P m R ops).2] T.depth z T.old.length path
  rw [List.take_length] at silent
  rw [← T.same_depth] at silent
  change Groups.run (T.groups.take T.groups.length) z = _ at silent
  rw [List.take_length] at silent
  exact silent.trans out

/-! Prefix replay. The tests below mention only *old* tail inputs
and old intermediate rows, never a state of the new network. -/
open private FixedTransport.prefill_front from Coconut.F4SameRunRecordConsumer

def Earlier (seed : Phys p) (bits : Fin 2 → Bool) (stop : ℕ) : Prop :=
  traceOff P R true gs
    (BootTransition.profile (nl L) c (BosRead.fingerprint (2+1)) false) ∧
  ∀ j < stop, let prev := FixedTransport.state L eps c he gs seed bits j
    ∃ u : ℝ, ∃ x : Vec p, 0 < u ∧
      FixedTransport.front L eps c he gs prev.caches prev.hidden = u • pair x ∧
      traceOff P R true gs x

theorem replay (seed : Phys p) (bits : Fin 2 → Bool) (stop : ℕ)
    (earlier : Earlier P R eps c he gs seed bits stop) (j : ℕ) (hj : j ≤ stop) :
    let old := FixedTransport.state L eps c he gs seed bits j
    let curr := (deploy P m R hR eps c he gs fit).state seed bits j
    curr.hidden = old.hidden ∧ curr.caches.1 = old.caches.1 ∧ curr.caches.2.1 = old.caches.2.1 := by
  let T := deploy P m R hR eps c he gs fit
  let K := FixedTransport.gain L eps
  let prev := FixedTransport.state L eps c he gs seed bits
  let curr := FixedTransport.state L eps c he T.groups seed bits
  change (curr j).hidden = (prev j).hidden ∧ (curr j).caches.1 = (prev j).caches.1 ∧
    (curr j).caches.2.1 = (prev j).caches.2.1
  induction j with
  | zero =>
    have readers {d : ℕ} (g : List (Groups.Group p d)) :=
      NativeReaders.prefill_readers_eq (sl L) eps K c he (FixedTransport.original L)
        (FixedTransport.tail L eps he g) seed (FixedTransport.prompt L bits)
    refine ⟨?_,(readers T.groups).1.symm.trans (readers gs).1,
      (readers T.groups).2.symm.trans (readers gs).2⟩
    dsimp only [curr,prev]
    rw [FixedTransport.prefill_front,FixedTransport.prefill_front]
    have pos := DispatchMergeBudget.gain_pos L (23/100) eps F4ReturnInitPC.ratioPC he
    exact before P m R hR eps c he gs fit _ earlier.1 (nextScale_pos he pos _ _ _
      (BosBounds.kappa_pos he pos _) _)
  | succ j ih =>
    obtain ⟨hidden,bc,ec⟩ := ih (by omega)
    let reader := (nl L).base.reader.base
    let f := fun d => BosRead.parameters (r := d) reader eps K he
    let g := fun d => ReaderPadding.initial (r := d) (nl L).base eps K c he
    let width {k : ℕ} (_ : List (Groups.Group p k)) := k
    have bos : AttentionBlock.step (f (width T.groups)) (curr j).caches.1 (curr j).hidden =
        AttentionBlock.step (f r) (prev j).caches.1 (prev j).hidden := by
      rw [hidden,bc]
      exact ReaderPadding.bos_step_extra _ _ _ _ _ _
    have eos : AttentionBlock.step (g (width T.groups)) (curr j).caches.2.1
        (AttentionBlock.step (f (width T.groups)) (curr j).caches.1 (curr j).hidden).1 =
        AttentionBlock.step (g r) (prev j).caches.2.1
        (AttentionBlock.step (f r) (prev j).caches.1 (prev j).hidden).1 := by
      rw [bos,ec,ReaderPadding.initial_step_zero,ReaderPadding.initial_step_zero]
    refine ⟨?_,congrArg Prod.snd bos,congrArg Prod.snd eos⟩
    obtain ⟨u,x,hu,front,path⟩ := earlier.2 j hj
    have eq : FixedTransport.front L eps c he T.groups (curr j).caches (curr j).hidden =
        FixedTransport.front L eps c he gs (prev j).caches (prev j).hidden := congrArg Prod.fst eos
    change (pass (FixedTransport.network L eps c he T.groups) (curr j).caches (curr j).hidden).1 =
      (pass (FixedTransport.network L eps c he gs) (prev j).caches (prev j).hidden).1
    rw [FixedTransport.pass_tail,FixedTransport.pass_tail,eq]
    change FixedTransport.front L eps c he gs (prev j).caches (prev j).hidden = _ at front
    rw [front]
    exact before P m R hR eps c he gs fit _ path hu

theorem from_delivery (seed : Phys p) (bits : Fin 2 → Bool) (stop : ℕ)
    (hz : Receipt P z bits) (box : ScaleBounds.Bounded R z) (low : z (slot P .active) = 0)
    (actual : ∃ a : ℝ, 0 < a ∧
      (FixedTransport.state L eps c he gs seed bits stop).hidden = a • pair z)
    (earlier : Earlier P R eps c he gs seed bits stop) :
    Entry (deploy P m R hR eps c he gs fit) seed bits (stop+1) 35 (prepared P z) := by
  let T := deploy P m R hR eps c he gs fit
  have same := (replay P m R hR eps c he gs fit seed bits stop earlier stop le_rfl).1
  obtain ⟨a,ha,pairEq⟩ := actual
  obtain ⟨b,hb,out⟩ := FixedTransport.continue_quiet L eps c he T.groups seed bits stop z ha
    (same.trans pairEq) 1 (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact ⟨hz.ready,hz.quiet⟩) 1 le_rfl
  rw [Function.iterate_one, convert_run P m R hR eps c he gs fit hz box low] at out
  exact prepared_entry hz box ⟨b,hb,out⟩

/-! Direct use of Settle.binary_delivery (NoPE 6f8c4026).
The old and new networks have their own prefill and causal histories. -/

end Binary
namespace Binary
open F4SameRunRecordConsumer.NativeReturnGate
open F4SameRunRecordConsumer.NativeReturnGate.Relocated.Settle
open NativeReturnGate.Relocated
open F4SameRunHornerInit (normalized)
attribute [local irreducible] FixedTransport.state NativeLayerPlan.Along
  NativeFixed.groups NativeFixed.prep NativeFixed.guard watchedNative groupsWith
  NativeReturnGate.Relocated.Settle.instruction
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
section Leaf
variable (D : Layout 484)

theorem space (extra : PortLayout.firstFree D + 23 ≤ 484) : PortLayout.firstFree D + 12 ≤ 484 :=
  by omega

def bank (extra : PortLayout.firstFree D + 23 ≤ 484) : Ports D :=
  highPorts D (PortLayout.firstFree D+10) (by
    change width D ≤ _
    unfold PortLayout.firstFree NativePorts.spareStart
    omega) (by omega)

end Leaf
section Leaf
variable (m : ℕ) (R : ℚ) (hR : 2 ≤ R) (eps c : ℚ) (he : 0 < eps)
variable (D : Layout 484) (room : Room D) (words : Bool ↪ Fin (nl D).digitalCount)
    (wide : Wide D) (extra : PortLayout.firstFree D + 23 ≤ 484)

theorem bank_match :
    slot (bank D extra) .clock = F5Actual.kPort D (space D extra) ∧
    slot (bank D extra) .todo = F5Actual.nPort D (space D extra) ∧
    (slot (bank D extra) .active).val = PortLayout.firstFree D + 22 := ⟨rfl,rfl,rfl⟩

def source (σ d : ℕ) (eps : ℚ) :=
  @NativeReturnGate.Relocated.Settle.circuit (paper σ) 484 D room words wide d eps
    (@prepRadius (paper σ) 484 D room words eps)

theorem source_depth (σ d : ℕ) (eps : ℚ) :
    2 ≤ (source D room words wide σ d eps).length := by
  let : AnchorPlan := paper σ
  unfold source NativeReturnGate.Relocated.Settle.circuit
  rw [NativeReturnGate.Relocated.Settle.prep_depth]
  exact (by decide : 2 ≤ 17).trans (Relocated.depth_bound D room words)

def stopAt (σ d : ℕ) (eps : ℚ) := @finalAt 484 D room words (paper σ) d eps

def delivered (σ d : ℕ) (eps c : ℚ) (he : 0 < eps) (seed : Phys 484) (w : Fin 2 → Bool) :=
  normalized D (FixedTransport.state D eps c he (source D room words wide σ d eps)
    seed w (stopAt D room words σ d eps)).hidden

theorem actual_receipt {σ d : ℕ} {seed : Phys 484} {w : Fin 2 → Bool}
    (given : BinaryDelivery D room words wide (space D extra) σ d eps c he seed w) :
    let gs := source D room words wide σ d eps
    let stop := stopAt D room words σ d eps
    let z := delivered D room words wide σ d eps c he seed w
    (∃ a : ℝ, 0 < a ∧ (FixedTransport.state D eps c he gs seed w stop).hidden =
      a • pair z) ∧ Receipt (bank D extra) z w := by
  intro _ _ z
  obtain ⟨_,pairEq,unit,ready,quiet,_,nine,_,size,⟨_,ck,rfl,_⟩,⟨_,cn,rfl,_⟩,
    _,small,_,err,_⟩ := given
  rw [size] at ck err
  exact ⟨pairEq,unit,ready,quiet,nine,ck,cn,small,err⟩

def joined (extra : PortLayout.firstFree D + 23 ≤ 484) (σ d : ℕ) :=
  deploy (bank D extra) m R hR eps c he (source D room words wide σ d eps)
    (source_depth D room words wide σ d eps)

/-- The pre-activation condition is tested solely on the old circuit.
Neither the delivered value/error nor any new row or KV is an input. -/
def Precheck (extra : PortLayout.firstFree D + 23 ≤ 484) (σ d : ℕ) (seed : Phys 484) (w : Fin 2 → Bool) : Prop :=
  let gs := source D room words wide σ d eps
  let stop := stopAt D room words σ d eps
  let z := delivered D room words wide σ d eps c he seed w
  Earlier (bank D extra) R eps c he gs seed w stop ∧
    ScaleBounds.Bounded R z ∧ z (slot (bank D extra) .active) = 0

theorem delivery_entry {σ d : ℕ} {seed : Phys 484} {w : Fin 2 → Bool}
    (given : BinaryDelivery D room words wide (space D extra) σ d eps c he seed w)
    (check : Precheck R eps c he D room words wide extra σ d seed w) :
    Entry (joined m R hR eps c he D room words wide extra σ d) seed w
      (stopAt D room words σ d eps + 1) 35
      (prepared (bank D extra) (delivered D room words wide σ d eps c he seed w)) := by
  obtain ⟨reached,ports⟩ := actual_receipt eps c he D room words wide extra given
  exact from_delivery _ m R hR eps c he _ (source_depth D room words wide σ d eps)
    seed w _ ports check.2.1 check.2.2 reached check.1

open BinarySchedule F5Actual.FinalTerm

private theorem final_inputs_at {p : ℕ} [scheme : AnchorPlan] (D : Layout p) (room : Room D)
    (words : Bool ↪ Fin (nl D).digitalCount) (wide : Wide D) (space : PortLayout.firstFree D + 12 ≤ p)
    (P : Ports D) (ckP : slot P .clock = F5Actual.kPort D space) (cnP : slot P .todo = F5Actual.nPort D space)
    (d : ℕ) (eps c : ℚ) (he : 0 < eps) (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1)
    (seed : Phys p) (w : Fin 2 → Bool)
    (ht : cost D room words wide eps c (prepRadius D room words eps) he w ≤ (4:ℝ)^d)
    (hi : secondPosition D room words d eps ≤ horizon p)
    (len : (secondDigits p eps (FixedTransport.gain D eps)).length = 51)
    (exp : DecodePrecisionSchedule.accumulatorBits p 2 = 35) :
    let gs := Relocated.Settle.circuit D room words wide d eps (prepRadius D room words eps)
    let S := FixedTransport.state D eps c he gs seed w
    let r := ratioAt D room words d eps
    finalAt D room words d eps = r+1+52 ∧
    ∀ j < 52, let z := normalized D (S (r+1+j)).hidden
      (∃ b : ℝ, 0 < b ∧ (S (r+1+j)).hidden = b • pair z) ∧
      z (h D) = 1 ∧ Initialization.Ready (nl D).base z ∧ z (SampleSlots.reg (sl D) 9) = 0 ∧
      z (slot P .clock) = Stack.encode (F4SameRunHornerInit.RecordEmit.word 35) ∧
      z (slot P .todo) = Stack.encode (F4SameRunHornerInit.RecordEmit.word 2) ∧ z (arm P true) = 0 := by
  intro gs S r
  refine ⟨congrArg (fun n => r+1+(n+1)) len,?_⟩
  intro j hj z
  have run := (raw_final D room words wide space d eps c (prepRadius D room words eps)
    he hc le_rfl seed w ht hi).1
  have le : j ≤ (secondDigits p eps (FixedTransport.gain D eps)).length := by rw [len]; omega
  obtain ⟨pairEq,one,ready,quiet,_,ck,cn,prior⟩ := run j (le.trans (Nat.le_succ _))
  rw [exp] at ck
  exact ⟨pairEq,one,ready,quiet,(congrArg z ckP).trans ck,(congrArg z cnP).trans cn,(prior le).1⟩

/-- All 52 physical inputs after loading the second coefficient have n=2
already written but PC9 off, including the input of the sum commit. -/
theorem final_inputs (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1)
    {σ d : ℕ} (fit : FitsBoth D room words wide eps c he σ d)
    (seed : Phys 484) (w : Fin 2 → Bool) :
    let gs := source D room words wide σ d eps
    let S := FixedTransport.state D eps c he gs seed w
    let r := ratioAt (scheme := paper σ) D room words d eps
    let P := bank D extra
    stopAt D room words σ d eps = r+1+52 ∧
    ∀ j < 52, let z := normalized D (S (r+1+j)).hidden
      (∃ b : ℝ, 0 < b ∧ (S (r+1+j)).hidden = b • pair z) ∧
      z (h D) = 1 ∧ Initialization.Ready (nl D).base z ∧ z (SampleSlots.reg (sl D) 9) = 0 ∧
      z (slot P .clock) = Stack.encode (F4SameRunHornerInit.RecordEmit.word 35) ∧
      z (slot P .todo) = Stack.encode (F4SameRunHornerInit.RecordEmit.word 2) ∧
      z (arm P true) = 0 := by
  let : AnchorPlan := paper σ
  have hi : secondPosition D room words d eps ≤ horizon 484 := by
    rw [horizon_484]; exact fit.2.1
  have slots := bank_match D extra
  exact final_inputs_at D room words wide (space D extra) (bank D extra) slots.1 slots.2.1
    d eps c he hc seed w (fit.2.2 w) hi (final_digits_484 eps (FixedTransport.gain D eps)) exponent_484

/-- Direct one-pass frame conversion on the old delivered row. The
only premise on this old result is the actual upstream certificate. -/
theorem actual_frame {σ d : ℕ} {seed : Phys 484} {w : Fin 2 → Bool}
    (given : BinaryDelivery D room words wide (space D extra) σ d eps c he seed w) :
    let P := bank D extra
    let z := delivered D room words wide σ d eps c he seed w
    let v := Groups.eval (adapter P) z
    v (slot P .clock) = code 35 ∧ v (slot P .todo) = code 2 ∧
    v (omegaSlot D 22) = z (omegaSlot D 22) ∧
    |(2:ℝ)^35 * v (omegaSlot D 22) - bitCode w| < codeTolerance 2 ∧
    v (slot P .active) = 1 ∧ (∀ j, v (slot P (.pc j)) = if j = .amp then 1 else 0) := by
  intro P z v
  have ports : Receipt P z w := (actual_receipt eps c he D room words wide extra given).2
  have acc : v (omegaSlot D 22) = z (omegaSlot D 22) :=
    (prepared_slot P z .acc).trans (dot_basis _ _)
  exact ⟨(prepared_slot P z .clock).trans (converted _ _ _ ports.ck),
    (prepared_slot P z .todo).trans (converted _ _ _ ports.cn),acc,by rw [acc]; exact ports.err,
    (prepared_slot P z .active).trans ((dot_basis _ _).trans ports.unit),pc_word ports⟩

/-- Sufficient old-network checks. Before the second return, check for
an empty n tape only on the two-reader output. On the last 53 passes
no PC9 or tape observation is a hypothesis. No new state is given. -/
def OldBounds (extra : PortLayout.firstFree D + 23 ≤ 484) (σ d : ℕ)
    (seed : Phys 484) (w : Fin 2 → Bool) : Prop :=
  let P := bank D extra
  let gs := source D room words wide σ d eps
  let S := FixedTransport.state D eps c he gs seed w
  let r := ratioAt (scheme := paper σ) D room words d eps
  let eos := BootTransition.profile (nl D) c (BosRead.fingerprint (2+1)) false
  let z := delivered D room words wide σ d eps c he seed w
  (NativeLayerPlan.Along (Clear P R) gs eos ∧ eos (slot P .todo) = 0) ∧
  (∀ j < r, ∃ u : ℝ, ∃ x : Vec 484, 0 < u ∧
    FixedTransport.front D eps c he gs (S j).caches (S j).hidden = u • pair x ∧
    NativeLayerPlan.Along (Clear P R) gs x ∧ x (slot P .todo) = 0) ∧
  (∀ j, r ≤ j → j < r+1+52 →
    NativeLayerPlan.Along (Clear P R) gs (normalized D (S j).hidden)) ∧
  ScaleBounds.Bounded R z ∧ z (slot P .active) = 0

private theorem checked_prefix {p r : ℕ} (D : Layout p) (P : Ports D) (R eps c : ℚ) (he : 0 < eps)
    (gs : List (Groups.Group p r)) (seed : Phys p) (w : Fin 2 → Bool) (start stop : ℕ)
    (last : stop = start+1+52)
    (ready : let s := FixedTransport.state D eps c he gs seed w start
      let x := normalized D s.hidden
      (∃ a : ℝ, 0 < a ∧ s.hidden = a • pair x) ∧ Initialization.Ready (nl D).base x ∧
        x (SampleSlots.reg (sl D) 9) = 0 ∧ x (slot P .todo) = 0)
    (later : ∀ i < 52, let s := FixedTransport.state D eps c he gs seed w (start+1+i)
      let x := normalized D s.hidden
      (∃ a : ℝ, 0 < a ∧ s.hidden = a • pair x) ∧ Initialization.Ready (nl D).base x ∧
        x (SampleSlots.reg (sl D) 9) = 0 ∧ x (slot P .todo) = (record 2:ℝ) ∧ x (pc9 D) = 0)
    (late : ∀ j, start ≤ j → j < start+1+52 → NativeLayerPlan.Along (Clear P R) gs
      (normalized D (FixedTransport.state D eps c he gs seed w j).hidden))
    (j : ℕ) (lo : start ≤ j) (hi : j < stop) :
    let prev := FixedTransport.state D eps c he gs seed w j
    ∃ u : ℝ, ∃ x : Vec p, 0 < u ∧ FixedTransport.front D eps c he gs prev.caches prev.hidden = u • pair x ∧
      traceOff P R true gs x := by
  intro prev
  let x := normalized D prev.hidden
  have fields : (∃ a : ℝ, 0 < a ∧ prev.hidden = a • pair x) ∧
      Initialization.Ready (nl D).base x ∧ x (SampleSlots.reg (sl D) 9) = 0 ∧
      (x (slot P .todo) = 0 ∨ (x (slot P .todo) = (record 2:ℝ) ∧ x (pc9 D) = 0)) := by
    rcases lo.eq_or_lt with eq | lt
    · subst j
      exact ⟨ready.1,ready.2.1,ready.2.2.1,.inl ready.2.2.2⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show start+1 ≤ j from lt)
    have v := later i (by omega)
    exact ⟨v.1,v.2.1,v.2.2.1,.inr v.2.2.2⟩
  obtain ⟨⟨a,ha,hidden⟩,rd,quiet,test⟩ := fields
  have pos := DispatchMergeBudget.gain_pos D (23/100) eps F4ReturnInitPC.ratioPC he
  exact ⟨_,x,BosProtocol.gainScale_pos he pos (BosProtocol.gainScale_pos he pos ha x) x,
    Relocated.wait_front D gs eps c he seed w j x ha rd quiet hidden,guarded (late j lo (hi.trans_eq last)) test⟩

theorem prefix_check (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1)
    {σ d : ℕ} (fit : FitsBoth D room words wide eps c he σ d)
    (seed : Phys 484) (w : Fin 2 → Bool)
    (old : OldBounds R eps c he D room words wide extra σ d seed w) :
    Precheck R eps c he D room words wide extra σ d seed w := by
  let : AnchorPlan := paper σ
  let P := bank D extra
  let gs := source D room words wide σ d eps
  let S := FixedTransport.state D eps c he gs seed w
  let r := ratioAt D room words d eps
  obtain ⟨⟨eos,blank⟩,early,late,endBox⟩ := old
  refine ⟨⟨guarded eos (.inl blank),?_⟩,endBox⟩
  intro j hj prev
  by_cases lt : j < r
  · obtain ⟨u,x,pos,eq,path,empty⟩ := early j lt
    exact ⟨u,x,pos,eq,guarded path (.inl empty)⟩
  obtain ⟨stop,run⟩ := final_inputs eps c he D room words wide extra hc fit seed w
  refine checked_prefix D P R eps c he gs seed w r _ stop ?_ ?_ late j (le_of_not_gt lt) hj
  · have hi : secondPosition D room words d eps ≤ horizon 484 := by
      rw [horizon_484]; exact fit.2.1
    obtain ⟨_,pairEq,_,_,_,_,_,ready,quiet,_,_,_,_,_,_,_,_,_,free⟩ :=
      raw_second_ratio D room words wide d eps c (prepRadius D room words eps) he hc
        le_rfl seed w (fit.2.2 w) hi
    exact ⟨pairEq,ready,quiet,free (slot P .todo) (by
      change PortLayout.firstFree D + 7 ≤ PortLayout.firstFree D + 11
      omega)⟩
  · intro k hk
    obtain ⟨pairEq,_,ready,quiet,_,cn,off⟩ := run k hk
    exact ⟨pairEq,ready,quiet,cn.trans (BootstrapConstant.cast_encode _).symm,off⟩

theorem at_commit (T : Device L m) (hm : 2 ≤ m) (seed : Phys p) (w : Fin 2 → Bool)
    (stop : ℕ) (v : Vec p) (E : Entry T seed w (stop+1) 35 v) :
    Sampled T seed w v (stop+42) (w 1) ∧ Sampled T seed w v (stop+45) (w 0) ∧
    ∃ a : ℝ, 0 < a ∧ (T.state seed w (stop+47)).hidden = a • pair (output T hm w v 35) :=
  by simpa only [Nat.add_assoc, Nat.reduceAdd] using binary_decode T hm seed w E (by decide)

attribute [local irreducible] stopAt delivered source joined Precheck

theorem binary_chain (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1) (hm : 2 ≤ m) :
    ∃ σ d, FitsBoth D room words wide eps c he σ d ∧
    ∀ (seed : Phys 484) (w : Fin 2 → Bool),
      let stop := stopAt D room words σ d eps
      let z := delivered D room words wide σ d eps c he seed w
      let P := bank D extra
      let T := joined m R hR eps c he D room words wide extra σ d
      Receipt P z w ∧
      (OldBounds R eps c he D room words wide extra σ d seed w →
       let v := prepared P z
       Entry T seed w (stop+1) 35 v ∧
       Sampled T seed w v (stop+42) (w 1) ∧ Sampled T seed w v (stop+45) (w 0) ∧
       ∃ a : ℝ, 0 < a ∧ (T.state seed w (stop+47)).hidden = a • pair (output T hm w v 35)) := by
  obtain ⟨σ,d,paid,all⟩ := binary_delivery D room words wide (space D extra) eps c he hc
  refine ⟨σ,d,paid,?_⟩
  intro seed w stop z P T
  refine ⟨(actual_receipt eps c he D room words wide extra (all seed w)).2,?_⟩
  intro old v
  have check := prefix_check R eps c he D room words wide extra hc paid seed w old
  have E := delivery_entry m R hR eps c he D room words wide extra (all seed w) check
  exact ⟨E,at_commit m T hm seed w stop v E⟩

end Leaf
end Binary
end Coconut.F6PhysicalDecodeEntry

/-! Old-network prefixes. None of the statements in this section assume
a row, cache, or error certificate on the extended decoder. -/
namespace Coconut.F6PhysicalDecodeEntry.Binary

open FiniteCircuit ReturnSlots F4FixedFeedbackSchedule F4SameRunRecordConsumer
open F4SameRunRecordConsumer.NativeReturnGate
open F4SameRunHornerInit
open DivisionConsumer (h)
open CausalNetwork
open FixedConsumer LoadedConsumer

open private NativeFixed.incoming_rows NativeReturnGate.offTraces NativeReturnGate.watched_off_take
  NativeReturnGate.outerColumnWith NativeReturnGate.outer_lengthWith
  NativeReturnGate.prep_length NativeReturnGate.prefix_along
  NativeReturnGate.quiet_blocksWith NativeReturnGate.horner_free
  NativeReturnGate.iter_match from Coconut.F4SameRunRecordConsumer

set_option maxHeartbeats 550000
set_option maxRecDepth 4096

attribute [local irreducible] NativeFixed.prep NativeFixed.groups NativeFixed.guard
  FixedTransport.state FirstTrial.state NativeLayerPlan.Along groupsWith watchedNative

variable {p r : ℕ} (L : Layout p)

/-- Arithmetic, SAVE and the other branches can supply this observation
for each actual group input. Only the length tape is tested before layer 0. -/
def Blank (B : Ports L) (R : ℚ) (gs : List (Groups.Group p r)) (x : Vec p) : Prop :=
  NativeLayerPlan.Along (Clear B R) gs x ∧ x (slot B .todo) = 0

def BeforeRow (B : Ports L) (R eps c : ℚ) (he : 0 < eps)
    (gs : List (Groups.Group p r)) (seed : Phys p) (w : Fin 2 → Bool) (j : ℕ) : Prop :=
  let s := FixedTransport.state L eps c he gs seed w j
  ∃ u : ℝ, ∃ x : Vec p, 0 < u ∧
    FixedTransport.front L eps c he gs s.caches s.hidden = u • pair x ∧ Blank L B R gs x

theorem of_quiet (B : Ports L) (R eps c : ℚ) (he : 0 < eps)
    (gs : List (Groups.Group p r)) (seed : Phys p) (w : Fin 2 → Bool) (j : ℕ)
    (a : ℝ) (x : Vec p) (ha : 0 < a)
    (hx : (FixedTransport.state L eps c he gs seed w j).hidden = a • pair x)
    (ready : Initialization.Ready (nl L).base x) (quiet : x (SampleSlots.reg (sl L) 9) = 0)
    (clear : Blank L B R gs x) : BeforeRow L B R eps c he gs seed w j := by
  have pos := DispatchMergeBudget.gain_pos L (23/100) eps F4ReturnInitPC.ratioPC he
  exact ⟨_,x,BosProtocol.gainScale_pos he pos (BosProtocol.gainScale_pos he pos ha x) x,
    Relocated.wait_front L gs eps c he seed w j x ha ready quiet hx,clear⟩

def Reserve (B : Ports L) : Prop :=
  PortLayout.firstFree L + 5 ≤ (slot B .todo).val ∧
  PortLayout.firstFree L + 5 ≤ (slot B .active).val ∧
  PortLayout.firstFree L + 5 ≤ (slot B (.pc .amp)).val

theorem bank_reserve (D : Layout 484) (extra : PortLayout.firstFree D + 23 ≤ 484) :
    Reserve D (bank D extra) := by
  change PortLayout.firstFree D + 5 ≤ PortLayout.firstFree D + 11 ∧
    PortLayout.firstFree D + 5 ≤ PortLayout.firstFree D + 22 ∧
    PortLayout.firstFree D + 5 ≤ PortLayout.firstFree D + 12
  omega

variable [scheme : AnchorPlan] (room : Room L) (words : Bool ↪ Fin (nl L).digitalCount)
    (back : Backend p) (eps c R : ℚ) (he : 0 < eps) (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1)

abbrev panel := PortLayout.ports L (ordinaryRoom L room)
abbrev caller := PortLayout.caller L (ordinaryRoom L room) words

variable (guard : NativeFixed.guard (panel L room) (caller L room words) 14 ≤ R)
    (B : Ports L) (free : Reserve L B)

include guard free in
/-- Before the arithmetic arm, the last-column marker has not yet
fired at any strict prefix. Remove both selection layers at that index. -/
theorem off_blank (v : Vec p) (box : ScaleBounds.Bounded 1 v)
    (keep : ∀ j, let x := Groups.run ((FixedRun.groups (panel L room) (caller L room words)).take j) v
      x (h L) = 1 ∧ x (caller L room words .run) = 0)
    (empty : ∀ i : Fin p, PortLayout.firstFree L + 5 ≤ i.val → ∀ j,
      Groups.run ((FixedRun.groups (panel L room) (caller L room words)).take j) v i = 0) :
    Blank L B R (groupsWith L room words back eps R) v := by
  let base := FixedRun.groups (panel L room) (caller L room words)
  let prep := NativeFixed.prep (panel L room) (caller L room words)
  let top := watchedNative L room words
  let gs := groupsWith L room words back eps R
  have fit := (NativeReturnGate.outer_lengthWith L room words back eps R).le
  have dep : gs.length = top.length := by
    unfold gs groupsWith
    exact NativeSplice.groups_length (h L) (pending L room) R _ _ fit
  have len : prep.length = base.length := by
    simp only [prep,NativeFixed.prep,NativeLatch.arm_length,base,NativeFixed.base]
  have nonneg := (NativeFixed.mask_nonneg (panel L room) (caller L room words) 14).trans guard
  obtain ⟨inner,outer⟩ := NativeReturnGate.offTraces L room words R guard v box (fun j =>
    ⟨(keep j).1,(keep j).2,empty _ le_rfl j⟩)
  refine ⟨?_,empty _ free.1 0⟩
  apply NativeLayerPlan.along_of_prefixes
  intro k hk
  have lt : k < top.length := lt_of_lt_of_eq hk dep
  have pre : k < prep.length := lt_of_lt_of_eq lt (NativeReturnGate.prep_length L room words)
  have off := NativeLatch.clean_take (h L) (pending L room) R nonneg
    top (NativeReturnGate.outerColumnWith L room words back eps R) fit v k outer
  have short : Groups.run (prep.take k) v = Groups.run (base.take k) v := by
    unfold prep NativeFixed.prep NativeFixed.base
    exact congrArg (fun g => Groups.run g v) (NativeLatch.arm_prefix _ _ _ _ k (len ▸ pre))
  have q := NativeReturnGate.prefix_along _ _ _ outer k lt
  have eq : Groups.run (gs.take k) v = Groups.run (base.take k) v :=
    by unfold gs groupsWith; exact off.trans ((NativeReturnGate.watched_off_take L room words v inner k).trans short)
  change Clear B R (Groups.run (gs.take k) v)
  rw [eq]
  refine ⟨(keep k).1,empty _ free.2.1 k,?_,empty _ free.2.2 k⟩
  rw [← short,← NativeReturnGate.watched_off_take L room words v inner k]
  exact q.2.2

include guard free in
theorem clean_blank (v : Vec p) (box : WaitClock.Box v) (unit : v (h L) = 1)
    (clean : WaitClock.Clean (sl L) v) :
    Blank L B R (groupsWith L room words back eps R) v := by
  have keep := NativeClean.clean_ports L (ordinaryRoom L room) words v box unit clean
  exact off_blank L room words back eps R guard B free v (fun i => abs_le.mpr (box i))
    (fun j => ⟨(keep j).1,(keep j).2.1⟩)
    (NativeFreeHorner.clean_zero L (ordinaryRoom L room) words v box unit clean)

include guard free hc in
theorem eos_blank :
    Blank L B R (groupsWith L room words back eps R)
      (BootTransition.profile (nl L) c (BosRead.fingerprint (2+1)) false) :=
  clean_blank L room words back eps R guard B free _
    (UnifiedInput.profile_box (sl L) c _ false hc (UnifiedInput.fingerprint_box _))
    ((BootTransition.profile_front (nl L) c _ false 0).trans (if_pos rfl))
    (FixedPrefix.profile_clean L c _ false)

omit scheme in
theorem reader_front (gs : List (Groups.Group p r)) (seed : Phys p) (w : Fin 2 → Bool) (j : ℕ) :
    let s := FirstTrial.state L eps c 1 he seed w j
    let t := FixedTransport.state L eps c he gs seed w j
    t.hidden = s.hidden → t.caches.1 = s.caches.1 → t.caches.2.1 = s.caches.2.1 →
    FixedTransport.front L eps c he gs t.caches t.hidden = FixedPrefix.tailRead L eps c he seed w j := by
  intro s t hx hb heos
  let K := FixedTransport.gain L eps
  let f := fun q => BosRead.parameters (r := q) (nl L).base.reader.base eps K he
  let g := fun q => ReaderPadding.initial (r := q) (nl L).base eps K c he
  change t.hidden = s.hidden at hx
  change t.caches.1 = s.caches.1 at hb
  change t.caches.2.1 = s.caches.2.1 at heos
  have bos : AttentionBlock.step (f r) t.caches.1 t.hidden =
      AttentionBlock.step (f 2) s.caches.1 s.hidden := by
    rewrite [hx,hb]; exact ReaderPadding.bos_step_extra _ _ _ _ _ _
  have eos : AttentionBlock.step (g r) t.caches.2.1
        (AttentionBlock.step (f r) t.caches.1 t.hidden).1 =
      AttentionBlock.step (g 2) s.caches.2.1 (AttentionBlock.step (f 2) s.caches.1 s.hidden).1 := by
    rw [bos,heos,ReaderPadding.initial_step_zero,ReaderPadding.initial_step_zero]
  exact congrArg Prod.fst eos

include guard free hc in
/-- The actual two-reader input before each feedback pass, including the
pass that emits the records. Equality of hidden rows alone is insufficient. -/
theorem before_records (seed : Phys p) (w : Fin 2 → Bool) (j : ℕ) (hj : j < recordStep p) :
    BeforeRow L B R eps c he (groupsWith L room words back eps R) seed w j := by
  let gs := groupsWith L room words back eps R
  have pre := (raw_prefixWith L room words back eps c R he hc guard seed w 0 (Nat.zero_le _)).1
  obtain ⟨hx,hb,heos⟩ := FixedTransport.raw_prefix L eps c he gs seed w (recordStep p) pre
    (fun k hk => by
      obtain ⟨a,y,ha,front,box,unit,clean⟩ := FixedPrefix.raw_two_clean_read L eps c he hc seed w k hk
      change Groups.runBlocks eps (FixedTransport.gain L eps) gs (FixedPrefix.tailRead L eps c he seed w k) =
        Groups.runBlocks eps (FixedTransport.gain L eps) (FixedTransport.original L)
          (FixedPrefix.tailRead L eps c he seed w k)
      rw [front]
      exact NativeReturnGate.quiet_blocksWith L room words back eps R he guard y box unit clean ha) j hj.le
  obtain ⟨a,y,ha,eq,box,one,clean⟩ := FixedPrefix.raw_two_clean_read L eps c he hc seed w j hj
  refine ⟨a,y,ha,?_,clean_blank L room words back eps R guard B free y box one clean⟩
  exact (reader_front L eps c he gs seed w j hx hb heos).trans eq

include guard free hc in
/-- Actual loading and Horner passes up to the first arithmetic arm. -/
theorem first_load (seed : Phys p) (w : Fin 2 → Bool) (j : ℕ)
    (hj : j < 1+TwoDigitLoad.budget p+1) :
    BeforeRow L B R eps c he (groupsWith L room words back eps R) seed w (recordStep p+j) := by
  let gs := groupsWith L room words back eps R
  let f := caller L room words
  let raw := normalized L (FirstTrial.state L eps c 1 he seed w (recordStep p)).hidden
  let base := FixedRun.groups (panel L room) f
  let old := Groups.run base
  let g := Groups.run gs
  let stop := 1+TwoDigitLoad.budget p
  obtain ⟨rows,stage⟩ := NativeFixed.incoming_rows L (ordinaryRoom L room) words eps c he hc seed w
  have spare (q : ℕ) (hq : q ≤ stop) (i : Fin p) (hi : PortLayout.firstFree L + 5 ≤ i.val)
      (k : ℕ) : Groups.run (base.take k) (old^[q] raw) i = 0 :=
    NativeReturnGate.horner_free L room words eps c he hc seed w i hi q hq k
  have same : ∀ q ≤ stop, g^[q] raw = old^[q] raw := by
    apply NativeReturnGate.iter_match
    intro q hq
    have info := rows q hq.le
    have lift := horner_runWith L room words back eps R guard _ info.2.2.1 (fun k =>
      ⟨(info.2.2.2 k).1,(info.2.2.2 k).2,spare q hq.le _ le_rfl k⟩)
    have run := NativeFixed.prep_run (panel L room) f 14 _ info.2.2.1 info.2.2.2
    have after := stage q (by unfold stop at hq; omega)
    have off := (rows (q+1) hq).2.2.2 0
    have bound : (old^[q+1] raw) (f .run) = 0 := off.2
    rw [Function.iterate_succ_apply'] at bound
    apply lift.trans
    apply run.trans
    change Function.update (old (old^[q] raw)) (f .run)
      ((old (old^[q] raw)) (started (panel L room).flags) -
       (old (old^[q] raw)) (running (panel L room).flags)) = old (old^[q] raw)
    rw [← Function.iterate_succ_apply' old q raw, after.1, after.2.1, sub_self,
      Function.iterate_succ_apply', ← bound, Function.update_eq_self]
  have idle (q : ℕ) (hq : q < j) :
      Initialization.Ready (nl L).base (g^[q] raw) ∧
      (g^[q] raw) (SampleSlots.reg (sl L) 9) = 0 := by
    have le : q ≤ stop := hq.le.trans (Nat.le_of_lt_succ hj)
    rw [same q le]
    exact ⟨(rows q le).1,(rows q le).2.1⟩
  obtain ⟨⟨a,ha,hidden⟩,_⟩ := FirstTrial.raw_two_records L eps c he hc seed w
  have initial := (raw_prefixWith L room words back eps c R he hc guard seed w (recordStep p) le_rfl).1
  obtain ⟨b,hb,hid⟩ := FixedTransport.continue_quiet L eps c he gs seed w (recordStep p) raw ha
    (initial.trans hidden) j idle j le_rfl
  have last : j ≤ stop := Nat.le_of_lt_succ hj
  rw [same j last] at hid
  have info := rows j last
  exact of_quiet L B R eps c he gs seed w _ b _ hb hid info.1 info.2.1
    (off_blank L room words back eps R guard B free _ info.2.2.1 info.2.2.2 (spare j last))

open private NativeReturnGate.loadingColumn NativeReturnGate.loadFit
  NativeReturnGate.outerFitWith NativeReturnGate.loading_before_final from Coconut.F4SameRunRecordConsumer

include scheme in
/-- On either physical PC14 return the only active load instruction is
last. In particular it cannot expose the nonempty length tape in an
intermediate layer of the pass that issues the record. -/
theorem loading_prefix (hR : 0 ≤ R) (v : Vec p) (box : ScaleBounds.Bounded (R:ℝ) v)
    (one : v (h L) = 1) (armed : v (pending L room) = 1) (fresh : v (loaded L room) = 0) :
    let gs := groupsWith L room words back eps R
    ∀ k < gs.length, Groups.run (gs.take k) v = v := by
  intro gs
  let old := NativeReturnGate.loadingColumn L room words eps R
  let top := watchedNative L room words
  let g := NativeReturnGate.outerColumnWith L room words back eps R
  have low : NativeLayerPlan.Along (NativeLayerPlan.port (h L) (loaded L room) R 0) old v := by
    apply NativeLayerPlan.along_of_prefixes
    intro j hj
    rw [NativeReturnGate.loading_before_final L room words eps R v j hj]
    exact ⟨one,fresh,box⟩
  have lift (j : ℕ) : Groups.run (g.take j) v = Groups.run (old.take j) v :=
    NativeLatch.clean_take (h L) (loaded L room) R hR old (back.program top.length)
      (NativeReturnGate.outerFitWith L room words back eps R) v j low
  have len : g.length = top.length := NativeReturnGate.outer_lengthWith L room words back eps R
  have same (j : ℕ) (hj : j < top.length) :
      Groups.run ((NativeLayerPlan.padded top.length g).take j) v = v := by
    rw [NativeLatch.padded_prefix,← len,Nat.sub_self,Nat.sub_zero,lift]
    exact NativeReturnGate.loading_before_final L room words eps R v j (by
      rw [NativeReturnGate.loadingColumn,NativeLayerPlan.padded_length _ _ (NativeReturnGate.loadFit L room words eps R)]
      exact hj)
  have onTrace : NativeLayerPlan.Along (NativeLayerPlan.port (h L) (pending L room) R 1)
      (NativeLayerPlan.padded top.length g) v := by
    apply NativeLayerPlan.along_of_prefixes
    intro j hj
    rw [NativeLayerPlan.padded_length _ _ len.le] at hj
    rw [same j hj]
    exact ⟨one,armed,box⟩
  intro j hj
  have glen : gs.length = top.length := by
    unfold gs groupsWith
    exact NativeSplice.groups_length (h L) (pending L room) R _ _ len.le
  unfold gs groupsWith
  exact (NativeLatch.active_take (h L) (pending L room) R hR top g len.le v j onTrace).trans
    (same j (lt_of_lt_of_eq hj glen))

def WideReserve (B : Ports L) : Prop :=
  PortLayout.firstFree L + 7 ≤ (slot B .todo).val ∧
  PortLayout.firstFree L + 7 ≤ (slot B .active).val ∧
  PortLayout.firstFree L + 7 ≤ (slot B (.pc .amp)).val

include scheme in
theorem loading_blank (reserve : WideReserve L B) (hR : 0 ≤ R)
    (v : Vec p) (box : ScaleBounds.Bounded (R:ℝ) v)
    (unit : v (h L) = 1) (armed : v (pending L room) = 1) (fresh : v (loaded L room) = 0)
    (high : ∀ i : Fin p, PortLayout.firstFree L+7 ≤ i.val → v i = 0) :
    Blank L B R (groupsWith L room words back eps R) v := by
  refine ⟨?_,high _ reserve.1⟩
  apply NativeLayerPlan.along_of_prefixes
  intro j hj
  rw [loading_prefix L room words back eps R hR v box unit armed fresh j hj]
  exact ⟨unit,high _ reserve.2.1,box,high _ reserve.2.2⟩

def armTime (p : ℕ) := recordStep p + (1 + TwoDigitLoad.budget p + 1)

include guard free hc in
theorem before_arm (seed : Phys p) (w : Fin 2 → Bool) (j : ℕ) (hj : j < armTime p) :
    BeforeRow L B R eps c he (groupsWith L room words back eps R) seed w j := by
  by_cases lt : j < recordStep p
  · exact before_records L room words back eps c R he hc guard B free seed w j lt
  have range : j - recordStep p < 1 + TwoDigitLoad.budget p + 1 := by
    unfold armTime at hj; omega
  simpa only [Nat.add_sub_of_le (le_of_not_gt lt)] using
    first_load L room words back eps c R he hc guard B free seed w (j-recordStep p) range

include hc in
theorem first_return (reserve : WideReserve L B) (bound : loadRadius L room words ≤ R)
    (seed : Phys p) (w : Fin 2 → Bool) :
    BeforeRow L B R eps c he (groupsWith L room words back eps R) seed w
      (armTime p + NativeFixed.ticks p) := by
  obtain ⟨a,v,ha,eq,box,unit,_,pulse,fresh,ready,quiet,_⟩ :=
    raw_returnWith L room words back eps c R he hc bound seed w
  have high := (R7.raw_return_caller_fieldsWith L room words back eps c R he hc bound seed w).2.1
  have nonneg : 0 ≤ R := (NativeFixed.mask_nonneg (panel L room) (caller L room words) 14).trans
    ((le_max_left _ _).trans bound)
  apply of_quiet L B R eps c he _ seed w _ a v ha eq ready quiet
  refine loading_blank L room words back eps R B reserve nonneg v
    (fun i => (box i).trans (by exact_mod_cast bound)) unit pulse fresh ?_
  intro i hi
  exact (RepeatCallerHandoff.coordinate_ratio (h L) i v ha unit _ eq).symm.trans (high i hi)

omit scheme in
theorem wide_bank (D : Layout 484) (extra : PortLayout.firstFree D + 23 ≤ 484) :
    WideReserve D (bank D extra) := by
  change PortLayout.firstFree D + 7 ≤ PortLayout.firstFree D + 11 ∧
    PortLayout.firstFree D + 7 ≤ PortLayout.firstFree D + 22 ∧
    PortLayout.firstFree D + 7 ≤ PortLayout.firstFree D + 12
  omega

end Coconut.F6PhysicalDecodeEntry.Binary

namespace Coconut.F6PhysicalDecodeEntry.Binary
open FiniteCircuit ReturnSlots F4FixedFeedbackSchedule F4SameRunRecordConsumer
open F4SameRunRecordConsumer.NativeReturnGate
open NativeReturnGate.Relocated NativeReturnGate.Relocated.Settle
open F4SameRunHornerInit
open DivisionConsumer (h)
set_option maxHeartbeats 750000
attribute [local irreducible] FixedTransport.state FirstTrial.state NativeLayerPlan.Along
  NativeFixed.groups NativeFixed.prep NativeFixed.guard watchedNative NativeReturnGate.Relocated.Settle.instruction
  NativeDomain.inner IndexedPass.tick R7Joined.program

variable (D : Layout 484) (room : Room D) (words : Bool ↪ Fin (nl D).digitalCount)
    (wide : Wide D) (extra : PortLayout.firstFree D + 23 ≤ 484)
    (σ d : ℕ) (eps c : ℚ) (he : 0 < eps) (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1)

def radiusAt := @prepRadius (paper σ) 484 D room words eps

/-- Radius used by the upstream decoder itself. -/
theorem radius_load :
    loadRadius (scheme := paper σ) D room words ≤ radiusAt D room words σ eps :=
  (le_max_left _ _).trans (le_max_left _ _)

include hc in
theorem early_rows (seed : Phys 484) (w : Fin 2 → Bool) :
    let gs := source D room words wide σ d eps
    let R := radiusAt D room words σ eps
    let P := bank D extra
    Blank D P R gs (BootTransition.profile (nl D) c (BosRead.fingerprint (2+1)) false) ∧
    (∀ j < @armTime (paper σ) 484, BeforeRow D P R eps c he gs seed w j) ∧
    BeforeRow D P R eps c he gs seed w (@armTime (paper σ) 484 + @NativeFixed.ticks (paper σ) 484) := by
  intro gs R P
  let : AnchorPlan := paper σ
  let block := Relocated.backend D room words wide (plan D room words wide R) R
    (NativeReturnGate.Relocated.Settle.instruction D room words d (moreRoom D wide) wide eps R)
  have bound := radius_load D room words σ eps
  have hR : NativeFixed.guard (panel D room) (caller D room words) 14 ≤ R :=
    (le_max_left _ _).trans bound
  exact ⟨eos_blank D room words block eps c R hc hR P (bank_reserve D extra),
    before_arm D room words block eps c R he hc hR P (bank_reserve D extra) seed w,
    first_return D room words block eps c R he hc P (wide_bank D extra) bound seed w⟩

include hc in
theorem second_return (seed : Phys 484) (w : Fin 2 → Bool)
    (fit : FitsBoth D room words wide eps c he σ d) :
    let gs := source D room words wide σ d eps
    let R := radiusAt D room words σ eps
    let r := ratioAt (scheme := paper σ) D room words d eps
    let x := normalized D (FixedTransport.state D eps c he gs seed w r).hidden
    Blank D (bank D extra) R gs x := by
  intro gs R r x
  let : AnchorPlan := paper σ
  let block := Relocated.backend D room words wide (plan D room words wide R) R
    (NativeReturnGate.Relocated.Settle.instruction D room words d (moreRoom D wide) wide eps R)
  have bound := radius_load D room words σ eps
  have nonneg : 0 ≤ R := (NativeFixed.mask_nonneg (panel D room) (caller D room words) 14).trans
    ((le_max_left _ _).trans bound)
  have hi : secondPosition D room words d eps ≤ horizon 484 := by
    rw [BinarySchedule.horizon_484]; exact fit.2.1
  obtain ⟨_,_,box,one,_,armed,fresh,_,_,_,_,_,_,_,_,_,_,_,high⟩ :=
    raw_second_ratio D room words wide d eps c R he hc le_rfl seed w (fit.2.2 w) hi
  exact loading_blank D room words block eps R (bank D extra) (wide_bank D extra)
    nonneg x (fun i => (box i).trans (by exact_mod_cast bound)) one armed fresh high

theorem raise_box {p r : ℕ} {L : Layout p} {B : Ports L} {gs : List (Groups.Group p r)}
    {x : Vec p} {a b : ℚ} (le : a ≤ b) (path : NativeLayerPlan.Along (Clear B a) gs x) :
    NativeLayerPlan.Along (Clear B b) gs x := by
  induction gs generalizing x with
  | nil => rw [NativeLayerPlan.Along]; trivial
  | cons g gs ih =>
    rw [NativeLayerPlan.Along] at path ⊢
    obtain ⟨⟨u,v,box,t⟩,remaining⟩ := path
    exact ⟨⟨u,v,fun i => (box i).trans (by exact_mod_cast le),t⟩,ih remaining⟩

include hc in
/-- No old-network hypothesis. For each seed and word, the augmented
decoder starting at the original prompt agrees through the first arm,
including the two actual reader caches. -/
theorem first_arm_same (m : ℕ) (seed : Phys 484) (w : Fin 2 → Bool)
    (j : ℕ) (hj : j ≤ @armTime (paper σ) 484) :
    let gs := source D room words wide σ d eps
    let R := radiusAt D room words σ eps
    let T := joined m (max 2 R) (le_max_left _ _) eps c he D room words wide extra σ d
    let old := FixedTransport.state D eps c he gs seed w j
    let curr := T.state seed w j
    curr.hidden = old.hidden ∧ curr.caches.1 = old.caches.1 ∧ curr.caches.2.1 = old.caches.2.1 := by
  intro gs R T old curr
  let P := bank D extra
  obtain ⟨eos,early,_⟩ := early_rows D room words wide extra σ d eps c he hc seed w
  have prior : Earlier P (max 2 R) eps c he gs seed w (@armTime (paper σ) 484) := by
    refine ⟨guarded (raise_box (le_max_right 2 R) eos.1) (.inl eos.2),?_⟩
    intro k hk _
    obtain ⟨u,x,pos,front,path,empty⟩ := early k hk
    exact ⟨u,x,pos,front,guarded (raise_box (le_max_right 2 R) path) (.inl empty)⟩
  exact replay P m (max 2 R) (le_max_left _ _) eps c he gs
    (source_depth D room words wide σ d eps) seed w (@armTime (paper σ) 484) prior j hj

open private NativeReturnGate.pending_trace NativeReturnGate.active_stepWith
  NativeReturnGate.nativeFit NativeReturnGate.prefix_along from Coconut.F4SameRunRecordConsumer

section NativeTicks
open F4SameRunHornerInit FixedConsumer
open LoadedConsumer
variable {p : ℕ} [scheme : AnchorPlan] (L : Layout p) (rm : Room L)
    (ws : Bool ↪ Fin (nl L).digitalCount) (back : Backend p) (ε c₀ rad : ℚ) (he₀ : 0 < ε)
    (permit : NativeFixed.guard (panel L rm) (caller L rm ws) 14 ≤ rad)

include permit in
/-- Identify the hidden input of every strict arithmetic tick, for either
occurrence of the same program. The later PC14 transition is separate. -/
theorem native_input (seed : Phys p) (w : Fin 2 → Bool) (start : ℕ) (v : Vec p)
    (a : ℝ) (ha : 0 < a) (A B : ℝ) (hA : A ∈ Set.Icc 0 1) (hB : B ∈ Set.Icc 0 1)
    (box : ScaleBounds.Bounded 1 v) (ready : Initialization.Ready (nl L).base v)
    (quiet : v (SampleSlots.reg (sl L) 9) = 0) (pen : v (pending L rm) = 0)
    (ent : CallerEntry (caller L rm ws) (NativeFixed.b p) (NativeFixed.t p) A B v)
    (run : v (caller L rm ws .run) = 1)
    (eq : (FixedTransport.state L ε c₀ he₀ (groupsWith L rm ws back ε rad) seed w start).hidden =
      a • pair v) :
    let f := caller L rm ws
    let gs := groupsWith L rm ws back ε rad
    ∀ j < NativeFixed.ticks p,
      let z := (Groups.run (NativeFixed.arithmetic f 14))^[j] v
      (∃ b : ℝ, 0 < b ∧ (FixedTransport.state L ε c₀ he₀ gs seed w (start+j)).hidden =
        b • pair z) ∧ Initialization.Ready (nl L).base z ∧ z (SampleSlots.reg (sl L) 9) = 0 := by
  intro f gs
  let k := NativeFixed.ticks p
  let u := F4ClippedRatio.workBits 2 (NativeFixed.b p) (NativeFixed.t p)
  let ll := F4ClippedRatio.rounds (NativeFixed.b p) (NativeFixed.t p)
  let ar := NativeFixed.arithmetic f 14
  let z (j : ℕ) := (Groups.run ar)^[j] v
  have hh : NativePorts.spareStart L + NativePorts.spareCount ≤ p :=
    Nat.le_trans (Nat.le_add_right _ _) (ordinaryRoom L rm)
  have dom₀ := (NativeDomain.entry_domain L hh ws (23/100) 1 14
    (NativeFixed.b p) (NativeFixed.t p) A B v box ready quiet hA hB ent run).1
  have dom := NativeDomain.domain_mono L f (23/100) 1 14 (NativeDomain.inner f k)
    (show NativeDomain.outer L f (23/100) 1 14 k ≤ NativeFixed.guard (panel L rm) f 14
      from by unfold NativeFixed.guard; exact le_max_right _ _) v k dom₀
  have hx : v (f .x) ∈ Set.Icc 0 1 := by
    rw [ent.x,ent.savedB]
    exact ⟨sub_nonneg.mpr hB.2,sub_le_self _ hB.1⟩
  have hy : v (f .y) ∈ Set.Icc 0 1 := by
    rw [ent.y,ent.savedA]
    exact (F4RatioReadback.truncatedStart_bounds 2 u (by decide) A hA).1
  have pTrace (i : ℕ) (hi : i < k) :=
    NativeReturnGate.pending_trace L rm ws u ll i hi v box pen hx hy ent.carrier ent.retire ent.bits ent.rounds
  have step (i : ℕ) (hi : i+1 < k) : Groups.run gs (z i) = z (i+1) := by
    have hlt := Nat.lt_trans (Nat.lt_succ_self i) hi
    have trace : NativeLayerPlan.Along
        (NativeLayerPlan.port (h L) (f .run) (NativeFixed.guard (panel L rm) f 14) 1)
        (NativeLayerPlan.padded (NativeFixed.prep (panel L rm) f).length ar) (z i) := by
      rw [NativeFixed.depth]
      exact (dom i hlt).2.2
    have out := NativeReturnGate.active_stepWith L rm ws back ε rad permit (z i) trace (pTrace i hlt)
    have pc : Groups.run (ar.take (ar.length-1)) (z i) (f .retire) = if i+1 = k then 1 else 0 :=
      NativeReturnClock.precommit_clock f 14 u ll v box hx hy ent.carrier ent.retire ent.bits ent.rounds i hlt
    have nz : z (i+1) (pending L rm) = 0 := by
      have pos : 0 < (NativeFixed.prep (panel L rm) f).length := by
        rw [NativeFixed.depth]
        exact lt_of_lt_of_le (by decide) (NativeLayerPlan.sixteen_slots L (23/100) 1)
      have fit := NativeReturnGate.nativeFit L rm ws
      exact NativeReturnGate.prefix_along _ _ _ (pTrace (i+1) hi) 0 (by
        rw [NativeLayerPlan.padded_length _ _ fit]; exact pos)
    change Groups.run gs (z i) = Function.update (Groups.run ar (z i)) (pending L rm)
      (relu (Groups.run (ar.take (ar.length-1)) (z i) (f .retire))) at out
    rw [pc,if_neg hi.ne] at out
    have znext : Groups.run ar (z i) = z (i+1) := (Function.iterate_succ_apply' _ i _).symm
    rw [znext] at out
    rw [show relu 0 = 0 by simp [relu],← nz,Function.update_eq_self] at out
    exact out
  intro j hj
  refine ⟨?_,(dom j hj).1,(dom j hj).2.1⟩
  induction j with
  | zero => exact ⟨a,ha,eq⟩
  | succ j ih =>
    have prev := Nat.lt_trans (Nat.lt_succ_self j) hj
    obtain ⟨b,hb,line⟩ := ih prev
    obtain ⟨m,hm,next⟩ := FixedTransport.continue_quiet L ε c₀ he₀ gs seed w (start+j)
      (z j) hb line 1 (fun i hi => by
        have e : i = 0 := by omega
        subst i
        exact ⟨(dom j prev).1,(dom j prev).2.1⟩) 1 le_rfl
    rw [Function.iterate_one,step j hj] at next
    exact ⟨m,hm,next⟩

open private NativeReturnGate.R7.armed_keepsWith from Coconut.F4SameRunRecordConsumer
open F6PrefixPreservation

include permit in
/-- The slots used for the decoder cannot enable it on any arithmetic row.
The supplied state is the old network's actual arm, with arbitrary history. -/
theorem native_rows (B : Ports L) (reserve : WideReserve L B)
    (depth : 2 ≤ (groupsWith L rm ws back ε rad).length)
    (seed : Phys p) (w : Fin 2 → Bool) (start : ℕ) (v : Vec p)
    (a : ℝ) (ha : 0 < a) (A B₀ : ℝ) (hA : A ∈ Set.Icc 0 1) (hB : B₀ ∈ Set.Icc 0 1)
    (box : ScaleBounds.Bounded 1 v) (ready : Initialization.Ready (nl L).base v)
    (quiet : v (SampleSlots.reg (sl L) 9) = 0) (pen : v (pending L rm) = 0)
    (ent : CallerEntry (caller L rm ws) (NativeFixed.b p) (NativeFixed.t p) A B₀ v)
    (run : v (caller L rm ws .run) = 1)
    (eq : (FixedTransport.state L ε c₀ he₀ (groupsWith L rm ws back ε rad) seed w start).hidden =
      a • pair v)
    (high : ∀ i : Fin p, PortLayout.firstFree L + 7 ≤ i.val → v i = 0)
    (j : ℕ) (hj : j < NativeFixed.ticks p) :
    BeforeRow L B rad ε c₀ he₀ (groupsWith L rm ws back ε rad) seed w (start+j) := by
  let f := caller L rm ws
  let u := F4ClippedRatio.workBits 2 (NativeFixed.b p) (NativeFixed.t p)
  let z := (Groups.run (NativeFixed.arithmetic f 14))^[j] v
  have hx : v (f .x) ∈ Set.Icc 0 1 := by
    rw [ent.x,ent.savedB]
    exact ⟨sub_nonneg.mpr hB.2,sub_le_self _ hB.1⟩
  have hy : v (f .y) ∈ Set.Icc 0 1 := by
    rw [ent.y,ent.savedA]
    exact (F4RatioReadback.truncatedStart_bounds 2 u (by decide) A hA).1
  obtain ⟨⟨b,hb,line⟩,rd,sil⟩ := native_input L rm ws back ε c₀ rad he₀ permit seed w start
    v a ha A B₀ hA hB box ready quiet pen ent run eq j hj
  have safe (i : Fin p) (hi : PortLayout.firstFree L + 7 ≤ i.val) :=
    native_ticks L rm ws back ε rad permit j hj v box pen ready quiet hx hy ent.carrier
      ent.retire run ent.bits ent.rounds i hi (high i hi)
  apply of_quiet L B rad ε c₀ he₀ _ seed w _ b z hb line rd sil
  constructor
  · apply NativeLayerPlan.along_of_prefixes
    intro k hk
    obtain ⟨active,one,bounded⟩ := safe _ reserve.2.1 k hk
    exact ⟨one,active,bounded,(safe _ reserve.2.2 k hk).1⟩
  · exact (safe _ reserve.1 0 (lt_of_lt_of_le (by decide) depth)).1

include permit in
theorem first_native (hc₀ : -1 ≤ (c₀:ℝ) ∧ (c₀:ℝ) ≤ 1)
    (B : Ports L) (reserve : WideReserve L B)
    (depth : 2 ≤ (groupsWith L rm ws back ε rad).length)
    (seed : Phys p) (w : Fin 2 → Bool) (j : ℕ) (hj : j < NativeFixed.ticks p) :
    BeforeRow L B rad ε c₀ he₀ (groupsWith L rm ws back ε rad) seed w (armTime p+j) := by
  obtain ⟨a,v,ha,eq,ent,run,box,ready,quiet,pen,_⟩ :=
    raw_armedWith L rm ws back ε c₀ rad he₀ hc₀ permit seed w
  have saved := (NativeReturnGate.R7.armed_keepsWith L rm ws back ε c₀ rad he₀ hc₀ permit seed w).2
  have obs := raw_two_operands L ε c₀ he₀ hc₀ seed w
  refine native_rows L rm ws back ε c₀ rad he₀ permit B reserve depth seed w (armTime p)
    v a ha _ _ obs.2.2.2.2.2.1 obs.2.2.2.2.2.2.1 box ready quiet pen ent run eq ?_ j hj
  intro i hi
  have unit : v (h L) = 1 := ent.carrier
  exact (RepeatCallerHandoff.coordinate_ratio (h L) i v ha unit _ eq).symm.trans
    (saved i (by omega))

end NativeTicks

section SaveRegion
open DivisionConsumer (y)
open CausalNetwork GroupBudget
open F1ReturnToNextRequest F1ReturnToNextRequest.F5Outer F4ReciprocalBitStream
open private NativeReturnGate.mark_low NativeReturnGate.marks_distinct NativeReturnGate.loaded_high
  NativeReturnGate.orbit_bound NativeReturnGate.low_before_loaded NativeReturnGate.iter_match
  NativeReturnGate.preparation_clock NativeReturnGate.R7.first_selector NativeReturnGate.assemble
  from Coconut.F4SameRunRecordConsumer

set_option maxHeartbeats 2000000
attribute [local irreducible] CallerInstall.program F5Actual.program NativeLayerPlan.padded
  groupsWith saveBackend branch

variable [scheme : AnchorPlan]

set_option cleanup.letToHave false in
/-- Reopen the actual load and staged orbit of Relocated.save_window.
The old output bound alone does not determine the reserved bits inside
a group. Use the program bound before selection, not its converse. -/
theorem first_save_and_spares {p r : ℕ} (L : ReturnSlots.Layout p) (room : Room L)
    (words : Bool ↪ Fin (nl L).digitalCount) (more : More L) (wide : Wide L) (col : Column L room words) (act : Groups.Group p r) (eps c R : ℚ) (he : 0 < eps)
    (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1) (hR : firstCycleRadius L room words eps ≤ R)
    (B : Ports L) (reserve : ∀ i ∈ [slot B .todo, slot B .active, slot B (.pc .amp)],
      PortLayout.firstFree L + 10 ≤ i.val)
    (seed : Phys p) (word : Fin 2 → Bool) (j : ℕ)
    (lo : recordStep p+(1+TwoDigitLoad.budget p+1)+NativeFixed.ticks p ≤ j) (hi : j < secondSaveAt L eps) :
    let gs := groupsWith L room words (Relocated.backend L room words wide col R act) eps R
    BeforeRow L B R eps c he gs seed word j ∧
      ∀ i : Fin p, PortLayout.firstFree L + 7 ≤ i.val →
        normalized L (FixedTransport.state L eps c he gs seed word (secondSaveAt L eps)).hidden i = 0 := by
  intro gs
  refine NativeReturnGate.assemble fun _ finish => ?_
  let K := FixedTransport.gain L eps
  let atRet := recordStep p+(1+TwoDigitLoad.budget p+1)+NativeFixed.ticks p
  let loadAt := atRet+1
  let code := F5Actual.program L
  let n := F5Actual.passes p eps K
  let S := stagedRadius L room words eps
  let Bnd := loadRadius L room words
  let write := F5Actual.stage L eps K (y L)
  let f := Groups.run gs
  let g := Groups.run code
  have hBound : Bnd ≤ R := (le_max_left _ _).trans hR
  have bound : radius code^(n+1) * S ≤ R := (le_max_right _ _).trans hR
  have B0 : 0 ≤ Bnd := (NativeFixed.mask_nonneg (panel L room) (caller L room words) 14).trans (le_max_left _ _)
  have S0 : 0 ≤ S := zero_le_one.trans (le_max_left _ _)
  have saved := raw_returnWith L room words (Relocated.backend L room words wide col R act) eps c R he hc hBound seed word
  obtain ⟨a,v,ha,retEq,box,unit,pc,pulse,fresh,ready,quiet,_,_,hy,_⟩ := saved
  let w := Groups.eval write v
  let v₀ := Function.update w (loaded L room) 1
  have bigBox : ScaleBounds.Bounded (R:ℝ) v := fun i => (box i).trans (by exact_mod_cast hBound)
  have loadStep := load_physicalWith L room words (Relocated.backend L room words wide col R act) eps c R he (B0.trans hBound)
    seed word atRet v a ha bigBox unit pc pulse fresh ready quiet retEq
  obtain ⟨⟨a₀,ha₀,loadEq⟩,_⟩ := loadStep
  have firstLoad := NativeReturnGate.R7.first_selector L room words (Relocated.backend L room words wide col R act) eps c R he hc hBound
    (B0.trans hBound) seed word v a ha unit bigBox retEq
  rw [firstLoad] at loadEq
  have phaseWidth (i : Fin p) (hi : NativeF5Quiet.Kept L i) : w i = v i :=
    NativeF5Quiet.stage_keeps L eps K (y L) v i hi
  have rdy : Initialization.Ready (nl L).base v₀ ∧ v₀ (SampleSlots.reg (sl L) 9) = 0 := by
    apply NativeF5Quiet.reader_quiet L v v₀
    · intro i hi
      change Function.update w (loaded L room) 1 i = _
      rw [Function.update_of_ne (NativeReturnGate.mark_low L room i hi)]
      exact phaseWidth i (Or.inl hi)
    · exact ready
    · exact quiet
  have carrierLow : (h L).val ≤ 9 := by change (0:ℕ) ≤ 9; omega
  have armed0 : v₀ (pending L room) = 1 :=
    (Function.update_of_ne (NativeReturnGate.marks_distinct L room) _ _).trans ((phaseWidth _ (Or.inr le_rfl)).trans pulse)
  have loaded0 : v₀ (loaded L room) = 1 := Function.update_self ..
  have unit0 : v₀ (h L) = 1 :=
    (Function.update_of_ne (NativeReturnGate.mark_low L room _ carrierLow) _ _).trans ((phaseWidth _ (Or.inl carrierLow)).trans unit)
  have vbox : ScaleBounds.Bounded (S:ℝ) v₀ := by
    have boundW := GroupBudget.eval_bound write (by exact_mod_cast B0) v box
    intro i
    change |Function.update w (loaded L room) 1 i| ≤ _
    by_cases eq : i = loaded L room
    · subst i
      rw [Function.update_self,abs_one]
      exact_mod_cast (le_max_left 1 (factor write * Bnd))
    · rw [Function.update_of_ne eq]
      exact (boundW i).trans (by exact_mod_cast le_max_right 1 (factor write * Bnd))
  have limit (j : ℕ) (hj : j < n) (l : ℕ) :
      ScaleBounds.Bounded (R:ℝ) (Groups.run (code.take l) (g^[j] v₀)) := by
    have nonneg : 0 ≤ radius code := zero_le_one.trans (radius_one code)
    have first := NativeReturnGate.orbit_bound code v₀ S S0 vbox j
    have rc : 0 ≤ radius code ^ j * S := mul_nonneg (pow_nonneg nonneg _) S0
    have second := run_bound (code.take l) (by exact_mod_cast rc) _ first
    have cmp : radius (code.take l) * (radius code^j*S) ≤ radius code^(n+1)*S := by
      rw [← mul_assoc, pow_succ']
      apply mul_le_mul_of_nonneg_right _ S0
      exact mul_le_mul (take_radius code l) (pow_le_pow_right₀ (radius_one code) hj.le)
        (pow_nonneg nonneg _) nonneg
    exact fun i => (second i).trans (by exact_mod_cast cmp.trans bound)

  let k := (F5Actual.digits p eps K).length+2
  have kn : k+1 = n := rfl
  have before (j : ℕ) (i : Fin p) (hi : i.val < ReturnSlots.width L) :
      (g^[j] v₀) i = (g^[j] w) i := by
    change (Groups.run (F5Actual.program L))^[j] (Function.update w (loaded L room) 1) i = _
    rw [NativeF5Quiet.iterate_update L w j _ (NativeReturnGate.loaded_high L room) 1,
      Function.update_of_ne (NativeReturnGate.low_before_loaded L room i hi)]
  obtain ⟨stageRow,entryView⟩ := F5Actual.stage_entry L eps K (y L) v unit
  have e4 : 3+Nat.clog 2 2 = 4 := by rw [show Nat.clog 2 2 = 1 from Nat.clog_pow 2 1 (by decide)]
  rw [e4] at entryView
  have early := NativeReturnGate.preparation_clock L 14 9 (ports L)
    (wiring L 14 (by decide) (by decide) (by decide)) (by decide) w _ _ (v (y L)) hy 4 _ [] stageRow entryView
  have eqProg : F5Outer.groups L 14 9 (ports L) = code := by unfold code F5Actual.program; rfl
  rw [eqProg] at early
  have origin := R7.raw_return_caller_fieldsWith L room words (Relocated.backend L room words wide col R act) eps c R he hc hBound seed word
  have high0 (i : Fin p) (hi : PortLayout.firstFree L+7 ≤ i.val) : v₀ i = 0 := by
    have diff : i ≠ loaded L room := by
      intro eq
      rw [eq] at hi
      exact Nat.not_succ_le_self _ hi
    have high : NativeF5Quiet.Kept L i := Or.inr (le_trans (by change PortLayout.firstFree L+5 ≤ PortLayout.firstFree L+7; omega) hi)
    exact (Function.update_of_ne diff _ _).trans ((phaseWidth i high).trans
      ((RepeatCallerHandoff.coordinate_ratio (h L) i v ha unit _ retEq).symm.trans (origin.2.1 i hi)))
  have prior (j : ℕ) (hj : j < n) : (g^[j] v₀) (PrepareSlots.pc (pl L) 6) = 0 :=
    (before j _ (PrepareSlots.pc_before _ 6)).trans (early j (Nat.le_of_lt_succ (show j < k.succ from hj)))
  have route (act : Groups.Group p r) (j : ℕ) (hj : j < n) := branch_save L room words more wide col eps R (B0.trans hBound) act (g^[j] v₀)
    ((NativeF5Quiet.program_iterate L v₀ j _ (Or.inl carrierLow)).trans unit0)
    ((NativeF5Quiet.program_iterate L v₀ j _ (Or.inr le_rfl)).trans armed0)
    ((NativeF5Quiet.program_iterate L v₀ j _ (Or.inr (NativeReturnGate.loaded_high L room))).trans loaded0)
    ((NativeF5Quiet.program_iterate L v₀ j (tag L wide)
      (Or.inr (by change PortLayout.firstFree L+5 ≤ PortLayout.firstFree L+9; omega))).trans
      (high0 _ (by change PortLayout.firstFree L+7 ≤ PortLayout.firstFree L+9; omega)))
    ((NativeF5Quiet.program_iterate L v₀ j (phase L more) (Or.inr (Nat.le_succ_of_le (Nat.le_succ _)))).trans (high0 _ le_rfl))
    (prior j hj) (limit j hj)
  have agree : ∀ j ≤ k, f^[j] v₀ = g^[j] v₀ := by
    apply NativeReturnGate.iter_match
    intro j hj
    apply (route act j (by omega)).1
    change g (g^[j] v₀) (PrepareSlots.pc (pl L) 6) = _
    rw [← Function.iterate_succ_apply' g j v₀,before _ _ (PrepareSlots.pc_before _ _)]
    exact early _ hj
  have qnow (j : ℕ) (hj : j < n) : Initialization.Ready (nl L).base (f^[j] v₀) ∧
      (f^[j] v₀) (SampleSlots.reg (sl L) 9) = 0 := by
    rw [agree j (by omega)]
    exact NativeF5Quiet.reader_quiet L v₀ _ (fun i hi => NativeF5Quiet.program_iterate L v₀ j i (Or.inl hi))
      rdy.1 rdy.2

  have price (act : Groups.Group p r) (j : ℕ) (hj : j < n) := F6PrefixPreservation.save_prefix L room words more wide col eps R (B0.trans hBound) act (g^[j] v₀)
    ((NativeF5Quiet.program_iterate L v₀ j _ (Or.inl carrierLow)).trans unit0)
    ((NativeF5Quiet.program_iterate L v₀ j _ (Or.inr le_rfl)).trans armed0)
    ((NativeF5Quiet.program_iterate L v₀ j _ (Or.inr (NativeReturnGate.loaded_high L room))).trans loaded0)
    ((NativeF5Quiet.program_iterate L v₀ j (tag L wide)
      (Or.inr (by change PortLayout.firstFree L+5 ≤ PortLayout.firstFree L+9; omega))).trans
      (high0 _ (by change PortLayout.firstFree L+7 ≤ PortLayout.firstFree L+9; omega)))
    ((NativeF5Quiet.program_iterate L v₀ j (phase L more) (Or.inr (Nat.le_succ_of_le (Nat.le_succ _)))).trans (high0 _ le_rfl))
    (prior j hj) (limit j hj)
  have highEnd : ∀ i : Fin p, PortLayout.firstFree L + 7 ≤ i.val →
      normalized L (FixedTransport.state L eps c he gs seed word (secondSaveAt L eps)).hidden i = 0 := by
    have gainOk := DispatchMergeBudget.reader_budget L (23/100) eps F4ReturnInitPC.ratioPC he
    have p6 := (F5Actual.staged_saved L eps K he gainOk (y L) v unit hy).2.2.2.2.1
    let z := g^[n] v₀
    let post := Groups.eval (saveSix L) z
    have pc6 : z (PrepareSlots.pc (pl L) 6) = 1 :=
      (before n _ (PrepareSlots.pc_before _ _)).trans p6
    have selected : f^[n] v₀ = post := by
      have final := (route act k (by omega)).2
      change (g (g^[k] v₀) (PrepareSlots.pc (pl L) 6) = 1 → f (g^[k] v₀) =
          Groups.eval (saveSix L) (g (g^[k] v₀))) at final
      rw [← Function.iterate_succ_apply' g k v₀] at final
      change f^[k.succ] v₀ = post
      rw [Function.iterate_succ_apply',agree k le_rfl]
      exact final pc6
    have reached := FixedTransport.continue_quiet L eps c he gs seed word loadAt v₀
      ha₀ loadEq n qnow n le_rfl
    obtain ⟨b,hb,hpost⟩ := reached
    rw [selected] at hpost
    have last : secondSaveAt L eps = loadAt+n := Nat.add_assoc loadAt k 1
    have kept (i : Fin p) (hi : NativeF5Quiet.Kept L i) : post i = v₀ i := by
      refine (saveSix_keeps L z i ?_).trans (NativeF5Quiet.program_iterate L v₀ n i hi)
      intro hm
      have ub : i.val < ReturnSlots.width L := ReadySlots.shadow_before _ _ hm
      have lb : NoPELayout.shadowStart (nl L) ≤ i.val := hm.1
      rcases hi with lo|high
      · unfold NoPELayout.shadowStart NoPELayout.digitalStart at lb
        change 24 + _ + _ + _ ≤ i.val at lb
        omega
      · change 4*ReturnSlots.width L+17+NativePorts.spareCount+5 ≤ i.val at high
        omega
    have car := (kept _ (Or.inl carrierLow)).trans unit0
    intro i hi
    rw [last]
    exact (RepeatCallerHandoff.coordinate_ratio (h L) i post hb car _ hpost).trans
      ((kept i (Or.inr (by omega))).trans (high0 i hi))
  refine finish ⟨?_,highEnd⟩
  have rt := reserve (slot B .todo) (by simp)
  have ra := reserve (slot B .active) (by simp)
  have rp := reserve (slot B (.pc .amp)) (by simp)
  rcases lo.eq_or_lt with hj|hj
  · subst j
    exact first_return L room words (Relocated.backend L room words wide col R act) eps c R
      he hc B ⟨by omega,by omega,by omega⟩ hBound seed word
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show loadAt ≤ j from hj)
  subst j
  have lt : l < n := by
    change loadAt+l < loadAt+k+1 at hi
    omega
  obtain ⟨d,hd,st⟩ := FixedTransport.continue_quiet L eps c he gs seed word loadAt v₀ ha₀ loadEq n qnow l lt.le
  have query := qnow l lt
  apply of_quiet L B R eps c he gs seed word _ d _ hd st query.1 query.2
  rw [agree l (by omega)]
  have zero (i : Fin p) (hix : PortLayout.firstFree L+10 ≤ i.val) : (g^[l] v₀) i = 0 :=
    (NativeF5Quiet.program_iterate L v₀ l i (.inr (by omega))).trans (high0 i (by omega))
  refine ⟨?_,zero _ rt⟩
  apply NativeLayerPlan.along_of_prefixes
  intro m hm
  obtain ⟨q,one,bounded⟩ := price act l lt _ ra m hm
  exact ⟨one,q.trans (zero _ ra),bounded,(price act l lt _ rp m hm).1.trans (zero _ rp)⟩

theorem first_save_rows {p r : ℕ} (L : ReturnSlots.Layout p) (room : Room L)
    (words : Bool ↪ Fin (nl L).digitalCount) (more : More L) (wide : Wide L) (col : Column L room words) (act : Groups.Group p r) (eps c R : ℚ) (he : 0 < eps)
    (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1) (hR : firstCycleRadius L room words eps ≤ R)
    (B : Ports L) (reserve : ∀ i ∈ [slot B .todo, slot B .active, slot B (.pc .amp)],
      PortLayout.firstFree L + 10 ≤ i.val)
    (seed : Phys p) (word : Fin 2 → Bool) (j : ℕ)
    (lo : recordStep p+(1+TwoDigitLoad.budget p+1)+NativeFixed.ticks p ≤ j) (hi : j < secondSaveAt L eps) :
    let gs := groupsWith L room words (Relocated.backend L room words wide col R act) eps R
    BeforeRow L B R eps c he gs seed word j := by
  exact (first_save_and_spares L room words more wide col act eps c R he hc hR B reserve
    seed word j lo hi).1
end SaveRegion

def firstEnd := secondSaveAt (scheme := paper σ) D eps

include hc in
/-- Original input to the first SAVE, including the native PC14 and LOAD.
No front, cache or layer conditions come from the caller. -/
theorem until_save (seed : Phys 484) (w : Fin 2 → Bool)
    (j : ℕ) (hj : j < firstEnd D σ eps) :
    BeforeRow D (bank D extra) (radiusAt D room words σ eps) eps c he
      (source D room words wide σ d eps) seed w j := by
  let : AnchorPlan := paper σ
  let R := radiusAt D room words σ eps
  let col := plan D room words wide R
  let act := NativeReturnGate.Relocated.Settle.instruction D room words d (moreRoom D wide) wide eps R
  let back := Relocated.backend D room words wide col R act
  have hR : NativeFixed.guard (panel D room) (caller D room words) 14 ≤ R :=
    (le_max_left _ _).trans (radius_load D room words σ eps)
  by_cases lt : j < armTime 484
  · exact (early_rows D room words wide extra σ d eps c he hc seed w).2.1 j lt
  by_cases mid : j < armTime 484 + NativeFixed.ticks 484
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
    exact first_native D room words back eps c R he hR hc (bank D extra) (wide_bank D extra)
      (source_depth D room words wide σ d eps) seed w i (Nat.lt_of_add_lt_add_left mid)
  refine first_save_rows D room words (moreRoom D wide) wide col act eps c R he hc
    (le_max_left _ _) (bank D extra) ?_ seed w j (le_of_not_gt mid) hj
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · change PortLayout.firstFree D + 10 ≤ PortLayout.firstFree D + 11; omega
  · change PortLayout.firstFree D + 10 ≤ PortLayout.firstFree D + 22; omega
  · change PortLayout.firstFree D + 10 ≤ PortLayout.firstFree D + 12; omega
include hc in
/-- No old-network hypothesis. For each seed and word, the augmented
decoder starting at the original prompt agrees through the first SAVE,
including the two actual reader caches. -/
theorem first_save_same (m : ℕ) (seed : Phys 484) (w : Fin 2 → Bool)
    (j : ℕ) (hj : j ≤ firstEnd D σ eps) :
    let gs := source D room words wide σ d eps
    let R := radiusAt D room words σ eps
    let T := joined m (max 2 R) (le_max_left _ _) eps c he D room words wide extra σ d
    let old := FixedTransport.state D eps c he gs seed w j
    let curr := T.state seed w j
    curr.hidden = old.hidden ∧ curr.caches.1 = old.caches.1 ∧ curr.caches.2.1 = old.caches.2.1 := by
  intro gs R T old curr
  let P := bank D extra
  have eos := (early_rows D room words wide extra σ d eps c he hc seed w).1
  have prior : Earlier P (max 2 R) eps c he gs seed w (firstEnd D σ eps) := by
    refine ⟨guarded (raise_box (le_max_right 2 R) eos.1) (.inl eos.2),?_⟩
    intro k hk _
    obtain ⟨u,x,pos,front,path,empty⟩ := until_save D room words wide extra σ d eps c he hc seed w k hk
    exact ⟨u,x,pos,front,guarded (raise_box (le_max_right 2 R) path) (.inl empty)⟩
  exact replay P m (max 2 R) (le_max_left _ _) eps c he gs
    (source_depth D room words wide σ d eps) seed w (firstEnd D σ eps) prior j hj

section CountedWindow
open DivisionConsumer (y)
open F4PaperLayoutTransport (omegaSlot)
open CausalNetwork GroupBudget
open F1ReturnToNextRequest F1ReturnToNextRequest.F5Outer F4ReciprocalBitStream
open F5Actual (kPort nPort)
open F5Actual.FinalTerm
open private magnitude_length from Coconut.F1ReturnToNextRequest
open private NativeF5Quiet.cell_ne NativeReturnGate.iter_match Relocated.Settle.counted_prefix Relocated.Settle.counted_load
  Relocated.Settle.counted_iterate Relocated.Settle.counted_low Relocated.Settle.counted_box
  Relocated.Settle.width_count Relocated.Settle.sum_range NativeReturnGate.assemble from Coconut.F4SameRunRecordConsumer
attribute [local irreducible] groupsWith branch F5Actual.program F5Actual.stage F5Actual.hybrid
set_option maxHeartbeats 2400000

set_option cleanup.letToHave false in
/-- During the second SAVE the count tapes really are occupied. Prove that
both decoder latches remain clear at every proper prefix, including the
one immediately after the PC9 write. The final box uses the last complete
program pass, not an additional transition on the hidden trajectory. -/
theorem counted_window {p : ℕ} (L : Layout p) (room : Room L)
    (words : Bool ↪ Fin (nl L).digitalCount) (wide : Wide L)
    (space : PortLayout.firstFree L + 12 ≤ p) [scheme : AnchorPlan]
    (P : Ports L) (haPort : PortLayout.firstFree L+12 ≤ (slot P .active).val)
    (hpPort : PortLayout.firstFree L+12 ≤ (slot P (.pc .amp)).val)
    (d : ℕ) (eps c R : ℚ) (he : 0 < eps)
    (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1) (hR : prepRadius L room words eps ≤ R)
    (seed : Phys p) (word : Fin 2 → Bool)
    (ht : cost L room words wide eps c R he word ≤ (4:ℝ)^d)
    (hi : secondPosition L room words d eps ≤ horizon p) :
    let gs := Relocated.Settle.circuit L room words wide d eps R
    let S := FixedTransport.state L eps c he gs seed word
    let j := ratioAt L room words d eps
    let K := FixedTransport.gain L eps
    let bits := secondDigits p eps K
    let stop := finalAt L room words d eps
    let z := normalized L (S stop).hidden
    (∀ r < bits.length + 1,
      NativeLayerPlan.Along (Clear P R) gs (normalized L (S (j+1+r)).hidden)) ∧
    ScaleBounds.Bounded (R:ℝ) z ∧ z (slot P .active) = 0 := by
  intro gs S j K bits stop z
  refine NativeReturnGate.assemble fun _ finish => ?_
  let v := normalized L (S j).hidden
  let yd := normalized L (S (recordStep p+(1+TwoDigitLoad.budget p+1)+NativeFixed.ticks p)).hidden (y L)
  let neg := decide (secondInteger p eps K < 0)
  let more := moreRoom L wide
  let col := plan L room words wide R
  let act := Relocated.Settle.instruction L room words d more wide eps R
  let back := Relocated.backend L room words wide col R act
  let B := loadRadius L room words
  have cycle : firstCycleRadius L room words eps ≤ R := (le_max_left _ _).trans hR
  have br : B ≤ R := (le_max_left _ _).trans cycle
  have one : 1 ≤ B := by
    apply le_trans _ (le_max_left _ _)
    unfold NativeFixed.guard
    exact (radius_one _).trans (le_max_left _ _)
  have r1 := one.trans br
  have r0 : 0 ≤ R := zero_le_one.trans r1
  have returned := raw_second_ratio L room words wide d eps c R he hc hR seed word ht hi
  obtain ⟨_,⟨a,ha,ret⟩,box,unit,pc,pulse,fresh,ready,quiet,_,_,sum,fp,y0,err0,y1,_,err1,high⟩ := returned
  have roomBox : ScaleBounds.Bounded (R:ℝ) v := fun i => (box i).trans (by exact_mod_cast br)
  have first : v (omegaSlot L 22) ∈ Set.Icc (-1) 1 := by
    have eq : v (omegaSlot L 22) = F5Actual.firstSum p eps K yd := sum
    rw [eq]
    exact Relocated.Settle.sum_range L eps he yd y0
  let w := Groups.eval (F5Actual.hybrid L eps K R bits neg) v
  let v₀ := Function.update w (loaded L room) 1
  let start := counted L space v₀
  let f := Groups.run gs
  let code := F5Actual.program L
  let g := Groups.run code
  let n := bits.length+1
  have sized : bits.length = (F5Actual.digits p eps K).length := by
    unfold bits secondDigits F5Actual.digits
    rw [magnitude_length,magnitude_length]
  have budget : radius code^n * stagedRadius L room words eps ≤ R := by
    have bound : radius code^(F5Actual.passes p eps K+1)*stagedRadius L room words eps ≤ R :=
      (le_max_right _ _).trans cycle
    have lim : n ≤ F5Actual.passes p eps K + 1 := by unfold n F5Actual.passes; omega
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (radius_one code) lim)
      (zero_le_one.trans (le_max_left _ _))) bound
  have hybrid := hybrid_end L room more wide eps K R bits neg v r0 roomBox unit fp y1 first pulse ready quiet high
  obtain ⟨hctrl,completed,turn,off,_,earlier⟩ := hybrid
  have limits := second_program_bound L room eps K R bits neg v one br box unit fp budget
  have loadedRow := load_physicalWith L room words back eps c R he r0
    seed word j v a ha roomBox unit pc pulse fresh ready quiet ret
  obtain ⟨⟨a₀,ha₀,loadEq⟩,_⟩ := loadedRow
  have load : (S (j+1)).hidden = a₀ • pair start := by
    have sel := F5Actual.decorated_last L eps K R bits neg space v unit r0 roomBox fp high
    change Groups.eval (finalSelector L eps R) v = counted L space w at sel
    rw [sel,Relocated.Settle.counted_load] at loadEq
    exact loadEq
  have lifted (r : ℕ) : g^[r] start = counted L space (g^[r] v₀) := Relocated.Settle.counted_iterate L space v₀ r
  have low (r : ℕ) (i : Fin p) (h : i.val < PortLayout.firstFree L+10) :
      g^[r] start i = g^[r] v₀ i := (congrFun (lifted r) i).trans (Relocated.Settle.counted_low L space _ i h)
  have ctrl (r : ℕ) (q : Fin 15) :
      g^[r] start (PrepareSlots.pc (pl L) q) = g^[r] v₀ (PrepareSlots.pc (pl L) q) :=
    low r _ (Relocated.Settle.width_count L _ (PrepareSlots.pc_before (pl L) q))
  have unit' (r : ℕ) (hr : r ≤ n) : g^[r] start (h L) = 1 :=
    (low r _ (by change (0:ℕ) < PortLayout.firstFree L + 10; omega)).trans (hctrl r hr).1
  have valid (r : ℕ) (hr : r ≤ n) : Initialization.Ready (nl L).base (g^[r] start) ∧
      g^[r] start (SampleSlots.reg (sl L) 9) = 0 :=
    NativeF5Quiet.reader_quiet L (g^[r] v₀) _ (fun i hi => low r i (by omega))
      (hctrl r hr).2.2.2.2.2.2.1 (hctrl r hr).2.2.2.2.2.2.2
  have p6 (r : ℕ) (hr : r ≤ n) : g^[r] start (PrepareSlots.pc (pl L) 6) = 0 :=
    (ctrl r 6).trans (hctrl r hr).2.2.2.2.2.1
  have fits (r : ℕ) (hr : r < n) (l : ℕ) :
      ScaleBounds.Bounded (R:ℝ) (Groups.run (code.take l) (g^[r] start)) := by
    rw [lifted r, Relocated.Settle.counted_prefix]
    exact Relocated.Settle.counted_box L space r1 (limits r hr l)
  have agree : ∀ r ≤ n, f^[r] start = g^[r] start := by
    apply NativeReturnGate.iter_match
    intro r hr
    obtain ⟨_,pen,ld,tg,ph,_⟩ := hctrl r hr.le
    apply (branch_save L room words more wide col eps R r0 act (g^[r] start) (unit' r hr.le)
      ((low r _ (by change PortLayout.firstFree L+5 < PortLayout.firstFree L+10; omega)).trans pen)
      ((low r _ (by change PortLayout.firstFree L+6 < PortLayout.firstFree L+10; omega)).trans ld)
      ((low r _ (by change PortLayout.firstFree L+9 < PortLayout.firstFree L+10; omega)).trans tg)
      ((low r _ (by change PortLayout.firstFree L+7 < PortLayout.firstFree L+10; omega)).trans ph)
      (p6 r hr.le) (fits r hr)).1
    change g (g^[r] start) (PrepareSlots.pc (pl L) 6) = 0
    rw [← Function.iterate_succ_apply' g r start]
    exact p6 _ hr
  have physical (r : ℕ) (hr : r ≤ n) :
      (∃ b : ℝ, 0 < b ∧ (S (j+1+r)).hidden = b • pair (g^[r] start)) ∧
      normalized L (S (j+1+r)).hidden = g^[r] start := by
    have silent (i : ℕ) (hi : i < n) : Initialization.Ready (nl L).base (f^[i] start) ∧
        f^[i] start (SampleSlots.reg (sl L) 9) = 0 := by
      rw [agree i hi.le]
      exact valid i hi.le
    obtain ⟨b,hb,hid⟩ := FixedTransport.continue_quiet L eps c he gs seed word (j+1) start ha₀ load n silent r hr
    change (S (j+1+r)).hidden = b • pair (f^[r] start) at hid
    rw [agree r hr] at hid
    exact ⟨⟨b,hb,hid⟩,funext fun i => RepeatCallerHandoff.coordinate_ratio (h L) i _ hb (unit' r hr) _ hid⟩
  have last : z = g^[n] start := (physical n le_rfl).2
  have free (r : ℕ) (i : Fin p) (hix : PortLayout.firstFree L + 12 ≤ i.val) :
      g^[r] start i = 0 := by
    have hn : i ≠ nPort L space := by
      intro e
      rw [e] at hix
      change _ ≤ PortLayout.firstFree L+11 at hix
      omega
    have hk : i ≠ kPort L space := by
      intro e
      rw [e] at hix
      change _ ≤ PortLayout.firstFree L+10 at hix
      omega
    have hl : i ≠ loaded L room := by
      intro e
      rw [e] at hix
      change _ ≤ PortLayout.firstFree L+6 at hix
      omega
    have kept : NativeF5Quiet.Kept L i := Or.inr (by omega)
    have same : w i = v i := by
      have eq := F5Actual.hybrid_last L eps K R bits neg v unit r0 roomBox fp
      unfold w
      rw [eq,if_neg (NativeF5Quiet.cell_ne L i kept 4),if_neg (NativeF5Quiet.cell_ne L i kept 8),
        if_neg (NativeF5Quiet.cell_ne L i kept 22)]
      exact NativeF5Quiet.stage_keeps L eps K (y L) v i kept
    rw [lifted r,counted,Function.update_of_ne hn,Function.update_of_ne hk]
    exact (NativeF5Quiet.program_iterate L v₀ r i kept).trans
      ((Function.update_of_ne hl _ _).trans (same.trans (high i (by omega))))
  refine finish ⟨?_,?_⟩
  · intro r hr
    rw [(physical r hr.le).2]
    obtain ⟨_,pen,ld,tg,ph,_⟩ := hctrl r hr.le
    have row := F6PrefixPreservation.save_prefix L room words more wide col eps R r0 act (g^[r] start) (unit' r hr.le)
      ((low r _ (by change PortLayout.firstFree L+5 < PortLayout.firstFree L+10; omega)).trans pen)
      ((low r _ (by change PortLayout.firstFree L+6 < PortLayout.firstFree L+10; omega)).trans ld)
      ((low r _ (by change PortLayout.firstFree L+9 < PortLayout.firstFree L+10; omega)).trans tg)
      ((low r _ (by change PortLayout.firstFree L+7 < PortLayout.firstFree L+10; omega)).trans ph)
      (p6 r hr.le) (fits r hr)
    apply NativeLayerPlan.along_of_prefixes
    intro t ht
    obtain ⟨keep,one,bounded⟩ := row (slot P .active) (by omega) t ht
    exact ⟨one,keep.trans (free r _ haPort),bounded,
      (row (slot P (.pc .amp)) (by omega) t ht).1.trans (free r _ hpPort)⟩
  · rw [last]
    refine ⟨?_,free n _ haPort⟩
    have endPass := fits bits.length (Nat.lt_succ_self _) code.length
    rw [List.take_length] at endPass
    unfold n
    rw [Function.iterate_succ_apply']
    exact endPass
end CountedWindow

open BinarySchedule F5Actual.FinalTerm
set_option maxHeartbeats 1200000

private theorem join_counted_window {n : ℕ} (r : ℕ) (Q : ℕ → Prop)
    (size : n = 51) (init : Q r) (rows : ∀ k < n+1, Q (r+1+k)) :
    ∀ j, r ≤ j → j < r+1+52 → Q j := by
  intro j lo hi
  rcases lo.eq_or_lt with eq|lt
  · exact eq ▸ init
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ j from lt)
  exact rows k (by omega)

private theorem counted_suffix {p : ℕ} [scheme : AnchorPlan] (L : Layout p) (rm : Room L)
    (ws : Bool ↪ Fin (nl L).digitalCount) (wd : Wide L) (space : PortLayout.firstFree L + 12 ≤ p)
    (P : Ports L) (ha : PortLayout.firstFree L+12 ≤ (slot P .active).val)
    (hp : PortLayout.firstFree L+12 ≤ (slot P (.pc .amp)).val)
    (d : ℕ) (eps c R : ℚ) (he : 0 < eps) (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1)
    (hR : prepRadius L rm ws eps ≤ R) (seed : Phys p) (w : Fin 2 → Bool)
    (ht : cost L rm ws wd eps c R he w ≤ (4:ℝ)^d)
    (hi : secondPosition L rm ws d eps ≤ horizon p)
    (length : (secondDigits p eps (FixedTransport.gain L eps)).length = 51) :
    let gs := Relocated.Settle.circuit L rm ws wd d eps R
    let S := FixedTransport.state L eps c he gs seed w
    let r := ratioAt L rm ws d eps
    let z := normalized L (S (finalAt L rm ws d eps)).hidden
    Blank L P R gs (normalized L (S r).hidden) →
    (∀ j, r ≤ j → j < r+1+52 →
      NativeLayerPlan.Along (Clear P R) gs (normalized L (S j).hidden)) ∧
    ScaleBounds.Bounded R z ∧ z (slot P .active) = 0 := by
  intro gs S r z start
  have tail := counted_window L rm ws wd space P ha hp d eps c R he hc hR seed w ht hi
  exact ⟨join_counted_window r (fun j =>
    NativeLayerPlan.Along (Clear P R) gs (normalized L (S j).hidden)) length start.1 tail.1,tail.2⟩

include hc in
/-- Both the second load and its 52 following passes. The terminal vector
is bounded and the active latch is still low until the next position. -/
theorem after_ratio (seed : Phys 484) (w : Fin 2 → Bool)
    (fit : FitsBoth D room words wide eps c he σ d) :
    let P := bank D extra
    let R := radiusAt D room words σ eps
    let gs := source D room words wide σ d eps
    let S := FixedTransport.state D eps c he gs seed w
    let r := ratioAt (scheme := paper σ) D room words d eps
    let z := delivered D room words wide σ d eps c he seed w
    (∀ j, r ≤ j → j < r+1+52 →
      NativeLayerPlan.Along (Clear P R) gs (normalized D (S j).hidden)) ∧
    ScaleBounds.Bounded R z ∧ z (slot P .active) = 0 := by
  intro P R gs S r z
  let : AnchorPlan := paper σ
  have hi : secondPosition D room words d eps ≤ horizon 484 := by
    rw [horizon_484]; exact fit.2.1
  exact counted_suffix D room words wide (space D extra) P
    (by change PortLayout.firstFree D+12 ≤ PortLayout.firstFree D+22; omega)
    le_rfl d eps c R he hc le_rfl seed w (fit.2.2 w) hi
    (final_digits_484 eps (FixedTransport.gain D eps))
    (second_return D room words wide extra σ d eps c he hc seed w fit)

/-- The only part left to control on the old two-bit trajectory lies
between the first SAVE and the second native return. -/
def Middle (seed : Phys 484) (w : Fin 2 → Bool) : Prop :=
  ∀ j, firstEnd D σ eps ≤ j → j < ratioAt (scheme := paper σ) D room words d eps →
    BeforeRow D (bank D extra) (radiusAt D room words σ eps) eps c he
      (source D room words wide σ d eps) seed w j

include hc in
theorem bounds_of_middle (seed : Phys 484) (w : Fin 2 → Bool)
    (fit : FitsBoth D room words wide eps c he σ d)
    (mid : Middle D room words wide extra σ d eps c he seed w) :
    OldBounds (max 2 (radiusAt D room words σ eps)) eps c he D room words wide extra σ d seed w := by
  let R := radiusAt D room words σ eps
  have le : R ≤ max 2 R := le_max_right _ _
  have eos := (early_rows D room words wide extra σ d eps c he hc seed w).1
  obtain ⟨late,box,last⟩ := after_ratio D room words wide extra σ d eps c he hc seed w fit
  refine ⟨⟨raise_box le eos.1,eos.2⟩,?_,fun j lo hi => raise_box le (late j lo hi),
    fun i => (box i).trans (by exact_mod_cast le),last⟩
  intro j hj
  have row : BeforeRow D (bank D extra) R eps c he (source D room words wide σ d eps) seed w j := by
    by_cases lt : j < firstEnd D σ eps
    · exact until_save D room words wide extra σ d eps c he hc seed w j lt
    exact mid j (le_of_not_gt lt) hj
  obtain ⟨u,x,hu,eq,safe,blank⟩ := row
  exact ⟨u,x,hu,eq,raise_box le safe,blank⟩

include hc in
theorem chain_of_middle (m : ℕ) (hm : 2 ≤ m) (seed : Phys 484) (w : Fin 2 → Bool)
    (fit : FitsBoth D room words wide eps c he σ d)
    (mid : Middle D room words wide extra σ d eps c he seed w) :
    let stop := stopAt D room words σ d eps
    let z := delivered D room words wide σ d eps c he seed w
    let P := bank D extra
    let R := max 2 (radiusAt D room words σ eps)
    let T := joined m R (le_max_left _ _) eps c he D room words wide extra σ d
    let v := prepared P z
    Entry T seed w (stop+1) 35 v ∧
    Sampled T seed w v (stop+42) (w 1) ∧ Sampled T seed w v (stop+45) (w 0) ∧
    ∃ a : ℝ, 0 < a ∧ (T.state seed w (stop+47)).hidden = a • pair (output T hm w v 35) := by
  intro stop z P R T v
  have all := final_of_budget D room words wide (space D extra) eps c he hc σ d fit seed w
  have old := bounds_of_middle D room words wide extra σ d eps c he hc seed w fit mid
  have check := prefix_check R eps c he D room words wide extra hc fit seed w old
  have E := delivery_entry m R (le_max_left _ _) eps c he D room words wide extra all check
  exact ⟨E,at_commit m T hm seed w stop v E⟩

section Reentry
open FixedConsumer LoadedConsumer
open DivisionConsumer (obsA obsB y)
open F4PaperLayoutTransport (omegaSlot)
open private NativeReturnGate.replay_inputs NativeReturnGate.replay_free
  NativeReturnGate.iter_match from Coconut.F4SameRunRecordConsumer
set_option maxHeartbeats 2400000
attribute [local irreducible] groupsWith

variable {p : ℕ} [scheme : AnchorPlan] (L : Layout p) (rm : Room L)
    (ws : Bool ↪ Fin (nl L).digitalCount) (back : Backend p)
    (ε c₀ rad : ℚ) (he₀ : 0 < ε)
    (permit : NativeFixed.guard (panel L rm) (caller L rm ws) 14 ≤ rad)

include permit in
/-- The reload before the second arm reuses the live history at start. -/
theorem reload_rows (B : Ports L) (free : Reserve L B)
    (seed : Phys p) (w : Fin 2 → Bool) (start : ℕ) (raw : Vec p)
    (entry : ReplayRow L raw) {a : ℝ} (ha : 0 < a)
    (initial : (FixedTransport.state L ε c₀ he₀ (groupsWith L rm ws back ε rad)
      seed w start).hidden = a • pair raw)
    (j : ℕ) (hj : j < 1+TwoDigitLoad.budget p+1) :
    BeforeRow L B rad ε c₀ he₀ (groupsWith L rm ws back ε rad) seed w (start+j) := by
  let gs := groupsWith L rm ws back ε rad
  let f := caller L rm ws
  let base := FixedRun.groups (panel L rm) f
  let old := Groups.run base
  let g := Groups.run gs
  let stop := 1+TwoDigitLoad.budget p
  obtain ⟨rows,stage⟩ := NativeReturnGate.replay_inputs L (ordinaryRoom L rm) ws raw entry
  have spare (q : ℕ) (hq : q ≤ stop) (i : Fin p) (hi : PortLayout.firstFree L + 5 ≤ i.val)
      (k : ℕ) : Groups.run (base.take k) (old^[q] raw) i = 0 :=
    NativeReturnGate.replay_free L rm ws raw entry i hi q hq k
  have same : ∀ q ≤ stop, g^[q] raw = old^[q] raw := by
    apply NativeReturnGate.iter_match
    intro q hq
    have info := rows q hq.le
    have lift := horner_runWith L rm ws back ε rad permit _ info.2.2.1 (fun k =>
      ⟨(info.2.2.2 k).1,(info.2.2.2 k).2,spare q hq.le _ le_rfl k⟩)
    have run := NativeFixed.prep_run (panel L rm) f 14 _ info.2.2.1 info.2.2.2
    have after := stage q (by unfold stop at hq; omega)
    have off := (rows (q+1) hq).2.2.2 0
    have bound : (old^[q+1] raw) (f .run) = 0 := off.2
    rw [Function.iterate_succ_apply'] at bound
    apply lift.trans
    apply run.trans
    change Function.update (old (old^[q] raw)) (f .run)
      ((old (old^[q] raw)) (started (panel L rm).flags) -
       (old (old^[q] raw)) (running (panel L rm).flags)) = old (old^[q] raw)
    rw [← Function.iterate_succ_apply' old q raw, after.1, after.2.1, sub_self,
      Function.iterate_succ_apply', ← bound, Function.update_eq_self]
  have idle (q : ℕ) (hq : q < j) :
      Initialization.Ready (nl L).base (g^[q] raw) ∧
      (g^[q] raw) (SampleSlots.reg (sl L) 9) = 0 := by
    have le : q ≤ stop := hq.le.trans (Nat.le_of_lt_succ hj)
    rw [same q le]
    exact ⟨(rows q le).1,(rows q le).2.1⟩
  obtain ⟨b,hb,hid⟩ := FixedTransport.continue_quiet L ε c₀ he₀ gs seed w start raw ha initial j idle j le_rfl
  have last : j ≤ stop := Nat.le_of_lt_succ hj
  rw [same j last] at hid
  have info := rows j last
  exact of_quiet L B rad ε c₀ he₀ gs seed w _ b _ hb hid info.1 info.2.1
    (off_blank L rm ws back ε rad permit B free _ info.2.2.1 info.2.2.2 (spare j last))


end Reentry

section ReloadInterval
open DivisionConsumer (obsA obsB)
set_option maxHeartbeats 2000000
attribute [local irreducible] groupsWith

include hc in
/-- The second read returns to the same caller bank. From that concrete
reentry, discharge all reload rows and every native arithmetic row. -/
theorem reload_to_ratio (seed : Phys 484) (w : Fin 2 → Bool)
    (fit : FitsBoth D room words wide eps c he σ d)
    (t : ℕ) (lo : readAt (scheme := paper σ) D room words d eps + 4 ≤ t)
    (hi : t < ratioAt (scheme := paper σ) D room words d eps) :
    BeforeRow D (bank D extra) (radiusAt D room words σ eps) eps c he
      (source D room words wide σ d eps) seed w t := by
  let : AnchorPlan := paper σ
  let gs := source D room words wide σ d eps
  let R := radiusAt D room words σ eps
  let j := readAt D room words d eps
  let raw := normalized D (FixedTransport.state D eps c he gs seed w (j+4)).hidden
  let more := moreRoom D wide
  let col := plan D room words wide R
  let act := Relocated.Settle.instruction D room words d more wide eps R
  let back := Relocated.backend D room words wide col R act
  have mask : NativeFixed.guard (panel D room) (caller D room words) 14 ≤ R :=
    (le_max_left _ _).trans (radius_load D room words σ eps)
  obtain ⟨⟨_,h₀,st,_⟩,live,high,hA,_⟩ :=
    raw_reloaded D room words wide d eps c R he hc le_rfl seed w (fit.2.2 w)
  obtain ⟨_,frames,_,_,eb,hx,hy,_⟩ :=
    raw_reentry D room words wide d eps c R he hc le_rfl seed w (fit.2.2 w)
  have entry : ReplayRow D raw := ⟨live,frames,high,hA,hy⟩
  let len := 1+TwoDigitLoad.budget 484+1
  by_cases short : t < j+4+len
  · obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le (show j+4 ≤ t from lo)
    rw [eq] at short ⊢
    exact reload_rows D room words back eps c R he mask (bank D extra) (bank_reserve D extra)
      seed w (j+4) raw entry h₀ st i (Nat.lt_of_add_lt_add_left short)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,bb,_,_,_,up,pos,_⟩ :=
    raw_dispatch D room words wide d eps c R he hc le_rfl seed w (fit.2.2 w)
  have hB : raw (obsB D) ∈ Set.Icc 0 1 :=
    ⟨(pos.trans_eq (bb.trans eb.symm)).le,(eb.trans bb.symm).trans_le (up.trans (by norm_num))⟩
  obtain ⟨⟨a₁,ha₁,reached⟩,free⟩ :=
    replay_physical D room words back eps c R he mask seed w (j+4) raw entry h₀ st
  obtain ⟨call,run,box,init,quiet,_⟩ :=
    logical_armed D room words raw frames entry.clock live.ready live.idle hy
      (hx.trans (congrArg (1-·) eb.symm)) (fun i => abs_le.mpr (live.box i)) hA high
  obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le (le_of_not_gt short)
  change t < j+4+len+NativeFixed.ticks 484 at hi
  rw [eq] at hi ⊢
  exact native_rows D room words back eps c R he mask (bank D extra) (wide_bank D extra)
    (source_depth D room words wide σ d eps) seed w (j+4+len) _ a₁ ha₁ _ _ hA hB box init
    quiet (free _ le_rfl) call run reached (fun i h => free i (by omega)) i
    (Nat.lt_of_add_lt_add_left hi)

def Between (seed : Phys 484) (w : Fin 2 → Bool) : Prop :=
  ∀ j, firstEnd D σ eps ≤ j → j < readAt (scheme := paper σ) D room words d eps + 4 →
    BeforeRow D (bank D extra) (radiusAt D room words σ eps) eps c he
      (source D room words wide σ d eps) seed w j

include hc in
theorem middle_of_between (seed : Phys 484) (w : Fin 2 → Bool)
    (fit : FitsBoth D room words wide eps c he σ d)
    (run : Between D room words wide extra σ d eps c he seed w) :
    Middle D room words wide extra σ d eps c he seed w := by
  intro j lo hi
  by_cases lt : j < readAt (scheme := paper σ) D room words d eps + 4
  · exact run j lo lt
  exact reload_to_ratio D room words wide extra σ d eps c he hc seed w fit j (le_of_not_gt lt) hi
end ReloadInterval

section PrepareRows
open CausalNetwork GroupBudget
open NativeLayerPlan (padded)
open F6PrefixPreservation
open private NativeReturnGate.latchValue NativeReturnGate.samplePhase_eval
  NativeReturnGate.dispatch NativeReturnGate.dispatch_len NativeReturnGate.fits Relocated.Allowed
  NativeReturnGate.prep_keep NativeReturnGate.prep_pc NativeReturnGate.phaseHigh
  NativeReturnGate.smallLow NativeReturnGate.pre_keeps from Coconut.F4SameRunRecordConsumer
open private F6PrefixPreservation.keepOff F6PrefixPreservation.padEach F6PrefixPreservation.select_overlay
  from Coconut.F6PrefixPreservation
attribute [local irreducible] groupsWith prep F5Actual.program
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
variable {p r : ℕ} [scheme : AnchorPlan]

/-- PREP samples the phase and acts in the last group. The padding and
both selectors leave all reserved high cells untouched until then. -/
theorem prepare_cell (L : ReturnSlots.Layout p) (room : Room L)
    (words : Bool ↪ Fin (nl L).digitalCount) (more : More L) (wide : Wide L) (col : Column L room words) (eps R : ℚ) (hR : 0 ≤ R)
    (act : Groups.Group p r) (v : Vec p)
    (unit : v (h L) = 1) (armed : v (pending L room) = 1) (done : v (loaded L room) = 1) (t0 : v (tag L wide) = 0)
    (trigger : (v (PrepareSlots.pc (pl L) 6) = 1 ∧ 0 ≤ v (phase L more)) ∨
      (v (PrepareSlots.pc (pl L) 6) = 0 ∧ v (phase L more) = 1)) (box : ScaleBounds.Bounded (R:ℝ) v)
    (big : 1 ≤ R) :
    let gs := groupsWith L room words (Relocated.backend L room words wide col R act) eps R
    ∀ i : Fin p, PortLayout.firstFree L + 10 ≤ i.val →
    ∀ k < gs.length, let x := Groups.run (gs.take k) v
                     x i = v i ∧ x (h L) = 1 ∧ ScaleBounds.Bounded (R:ℝ) x := by
  intro gs i hi
  have on : NativeReturnGate.latchValue L more v = 1 := by
    rcases trigger with ⟨e,b⟩|⟨e,b⟩
    · rw [NativeReturnGate.latchValue,e,unit,show 1+v (phase L more)-1 = v (phase L more) by ring,
        show relu (v (phase L more)) = v (phase L more) from max_eq_left b]
      ring
    · norm_num [NativeReturnGate.latchValue,e,b,unit,relu]
  let w := Function.update v (phase L more) 1
  have val : Relocated.Allowed L room wide R w := by
    have ne (i : Fin p) (hi : i.val ≤ PortLayout.firstFree L+6) : i ≠ phase L more := by
      intro e; rw [e] at hi; exact Nat.not_succ_le_self _ hi
    refine ⟨(Function.update_of_ne (ne _ (Nat.zero_le _)) _ _).trans unit,
      (Function.update_of_ne (ne _ (Nat.le_succ _)) _ _).trans armed,
      (Function.update_of_ne (ne _ le_rfl) _ _).trans done,?_,?_⟩
    · have diff : tag L wide ≠ phase L more := by
        intro e
        have h : PortLayout.firstFree L+9=PortLayout.firstFree L+7 := congrArg Fin.val e
        omega
      exact (Function.update_of_ne diff _ _).trans t0
    intro i
    by_cases e : i = phase L more
    · subst i; rw [show w _ = 1 from Function.update_self ..,abs_one]; exact_mod_cast big
    unfold w; rw [Function.update_of_ne e]; exact box i
  have pads (j : ℕ) (hj : j < (saveBackend L R).code.length) :
      Groups.run ((NativeLayerPlan.padded (saveBackend L R).code.length [act]).take j) w = w := by
    rw [NativeLatch.padded_prefix,show j - ((saveBackend L R).code.length - [act].length) = 0 from
      by simp only [List.length_singleton]; omega]
    rfl
  have trace : NativeLayerPlan.Along (NativeLayerPlan.port (h L) (phase L more) R 1)
      (NativeLayerPlan.padded (saveBackend L R).code.length [act]) w := by
    apply NativeLayerPlan.along_of_prefixes
    intro j hj
    rw [NativeLayerPlan.padded_length _ _ (NativeReturnGate.fits L R act)] at hj
    rw [pads j hj]
    exact ⟨val.1,Function.update_self ..,val.2.2.2.2⟩
  let Q := fun x : Vec p => x i = v i ∧ x (tag L wide) = 0 ∧ x (h L) = 1 ∧
    x (pending L room) = 1 ∧ x (loaded L room) = 1 ∧ ScaleBounds.Bounded (R:ℝ) x
  let old := (NativeReturnGate.branch L more R act).code
  let D := (watchedNative L room words).length
  have small : old.length ≤ D := (NativeReturnGate.branch L more R act).fit.trans (depth_bound L room words)
  have pos : 0 < old.length := by simp [old,NativeReturnGate.branch]
  have good : BeforeEach Q old v := by
    intro j hj
    cases j with
    | zero => exact ⟨rfl,t0,unit,armed,done,box⟩
    | succ j =>
      have lt : j < (saveBackend L R).code.length := by
        simpa only [old,NativeReturnGate.branch,List.length_cons,NativeReturnGate.dispatch_len,Nat.succ_lt_succ_iff] using hj
      have ne : i ≠ phase L more := by
        intro eq
        rw [eq] at hi
        change PortLayout.firstFree L+10 ≤ PortLayout.firstFree L+7 at hi
        omega
      simp only [old,NativeReturnGate.branch,List.take_succ_cons,Groups.run,NativeReturnGate.samplePhase_eval,on]
      rw [show Groups.run ((NativeReturnGate.dispatch L more R act).take j) w = w from
        (NativeLatch.active_take (h L) (phase L more) R hR _ _ (NativeReturnGate.fits L R act) w j trace).trans (pads j lt)]
      exact ⟨Function.update_of_ne ne _ _,val.2.2.2.1,val.1,val.2.1,val.2.2.1,val.2.2.2.2⟩
  have fit : col.groups.length ≤ (padded D old).length :=
    (col.length.trans (NativeLayerPlan.padded_length _ _ small).symm).le
  have routed : BeforeEach Q (overlay L room words wide col R act) v :=
    F6PrefixPreservation.keepOff (h L) (tag L wide) hR fit (F6PrefixPreservation.padEach small pos good)
      (fun _ q => ⟨q.2.2.1,q.2.1,q.2.2.2.2.2⟩)
  have all : BeforeEach Q gs v :=
    F6PrefixPreservation.select_overlay L room words wide col eps R hR act v Q routed (fun _ q => q.2.2)
  intro k hk
  have q := all k hk
  exact ⟨q.1,q.2.2.1,q.2.2.2.2.2⟩

end PrepareRows

section RealPrep
open CausalNetwork GroupBudget
open private NativeReturnGate.prep_keep NativeReturnGate.prep_pc NativeReturnGate.phaseHigh
  NativeReturnGate.smallLow NativeReturnGate.pre_keeps Relocated.prep_source from Coconut.F4SameRunRecordConsumer
attribute [local irreducible] groupsWith NativeReturnGate.branch prep
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def FreeHigh {p : ℕ} (D : Layout p) (v : Vec p) : Prop :=
  ∀ i : Fin p, PortLayout.firstFree D + 10 ≤ i.val → v i = 0

theorem offsets :
    PortLayout.firstFree D+10 ≤ (slot (bank D extra) .todo).val ∧
    PortLayout.firstFree D+10 ≤ (slot (bank D extra) .active).val ∧
    PortLayout.firstFree D+10 ≤ (slot (bank D extra) (.pc .amp)).val := by
  change PortLayout.firstFree D+10 ≤ PortLayout.firstFree D+11 ∧
    PortLayout.firstFree D+10 ≤ PortLayout.firstFree D+22 ∧
    PortLayout.firstFree D+10 ≤ PortLayout.firstFree D+12
  omega

private theorem preparing_at {p : ℕ} [scheme : AnchorPlan] (D : Layout p) (room : Room D)
    (words : Bool ↪ Fin (nl D).digitalCount) (wide : Wide D) (B : Ports D)
    (hh : PortLayout.firstFree D+10 ≤ (slot B .todo).val ∧
      PortLayout.firstFree D+10 ≤ (slot B .active).val ∧
      PortLayout.firstFree D+10 ≤ (slot B (.pc .amp)).val)
    (d : ℕ) (eps c : ℚ) (he : 0 < eps) (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1)
    (seed : Phys p) (word : Fin 2 → Bool) (j : ℕ) (lo : secondSaveAt D eps ≤ j)
    (hi : j ≤ readyAt D room words eps) :
    let R := prepRadius D room words eps
    let gs := Relocated.Settle.circuit D room words wide d eps R
    let S := FixedTransport.state D eps c he gs seed word
    FreeHigh D (normalized D (S j).hidden) ∧
    (j < readyAt D room words eps → BeforeRow D B R eps c he gs seed word j) := by
  intro R gs S
  have hR : prepRadius D room words eps ≤ R := le_rfl
  let more := moreRoom D wide
  let col := plan D room words wide R
  let act := Relocated.Settle.instruction D room words d more wide eps R
  let k := secondSaveAt D eps
  let pg := prep D room words eps
  let q := j-k
  have input := Relocated.prep_source D room words more wide col act eps c R he hc hR seed word
  obtain ⟨a,v,ha,st,unit,armed,done,pc,init,zero,t0,box,rdy,quiet⟩ := input
  let z := preRow D room words more eps v
  change (S k).hidden = a • pair v at st
  have tr := Relocated.Settle.prep_physical D room words d more wide col eps c R he hR seed word k v ha st
    unit armed done pc init zero t0 box rdy quiet
  have index : k+q = j := Nat.add_sub_of_le lo
  have hq : q ≤ pg.length := by
    change j ≤ k + pg.length at hi
    omega
  obtain ⟨⟨b,hb,row⟩,normal,limit,step⟩ := tr q hq
  change (S (k+q)).hidden = b • pair (z q) at row
  change normalized D (S (k+q)).hidden = z q at normal
  rw [index] at row normal
  have hlow : (h D).val ≤ 9 := by change (0:ℕ) ≤ 9; omega
  have car (i : ℕ) : z i (h D) = 1 :=
    (NativeReturnGate.pre_keeps D room words more eps v i _ (Or.inl hlow) (NativeReturnGate.smallLow D _ hlow)).trans unit
  have clean := NativeF5Quiet.reader_quiet D v (z q) (fun i h =>
    NativeReturnGate.pre_keeps D room words more eps v q i (Or.inl h) (NativeReturnGate.smallLow D i h)) rdy quiet
  have hs : ∀ i ∈ [slot B .todo, slot B .active, slot B (.pc .amp)],
      PortLayout.firstFree D+10 ≤ i.val := by
    intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2
  have ix : armTime p + NativeFixed.ticks p < secondSaveAt D eps := by
    exact Nat.lt_succ_of_le ((Nat.le_succ _).trans (Nat.le_add_right _ _))
  have free₀ := (first_save_and_spares D room words more wide col act eps c R he hc
    ((le_max_left _ _).trans hR) B hs seed word _ le_rfl ix).2
  have spare : FreeHigh D (z q) := by
    intro i hi'
    have neq : i ≠ timer D more ∧ i ≠ phase D more := by
      simp only [ne_eq,Fin.ext_iff]
      change ¬ i.val = PortLayout.firstFree D+8 ∧ ¬ i.val = PortLayout.firstFree D+7
      omega
    have iv : v i = 0 := (RepeatCallerHandoff.coordinate_ratio (h D) i v ha unit _ st).symm.trans
      (free₀ i (by omega))
    unfold z preRow
    split
    · exact iv
    rw [Function.update_of_ne neq.1,NativeReturnGate.prep_keep D room words eps _ _ i (.inr (by omega)),
      Function.update_of_ne neq.2,iv]
  refine ⟨normal.symm ▸ spare,?_⟩
  intro before
  have proper : q < pg.length := by
    change j < k + pg.length at before
    omega
  have big := Relocated.legal D room words eps R hR
  have arm : z q (pending D room) = 1 :=
    (NativeReturnGate.pre_keeps D room words more eps v q _ (Or.inr le_rfl) (Nat.le_succ _)).trans armed
  have load : z q (loaded D room) = 1 :=
    (NativeReturnGate.pre_keeps D room words more eps v q _ (Or.inr (Nat.le_succ _)) le_rfl).trans done
  let Q := PrepareSlots.pc (pl D) 6
  have free := NativeReturnGate.phaseHigh D more Q (by
    have hq' : Q.val < ReturnSlots.width D := PrepareSlots.pc_before _ _
    change Q.val ≤ 4*ReturnSlots.width D+17+NativePorts.spareCount+6
    omega)
  have pc6 : z q Q = 1 := by
    unfold z preRow
    split
    · exact pc
    rw [Function.update_of_ne free.2]
    exact NativeReturnGate.prep_pc D room words eps _ ((Function.update_of_ne free.1 _ _).trans pc) q proper
  have active : 0 ≤ z q (phase D more) := by
    have diff : phase D more ≠ timer D more := by
      intro e
      have heq : PortLayout.firstFree D+7 = PortLayout.firstFree D+8 := congrArg Fin.val e
      omega
    unfold z preRow
    split
    · exact init.ge
    rw [Function.update_of_ne diff,NativeReturnGate.prep_keep D room words eps _ _ _
      (Or.inr (Nat.le_succ_of_le (Nat.le_succ _))),Function.update_self]
    exact zero_le_one
  have kept := prepare_cell D room words more wide col eps R (zero_le_one.trans big) act
    (z q) (car _) arm load (pre_tag D room words more wide eps v t0 q) (Or.inl ⟨pc6,active⟩) limit big
  apply of_quiet D B R eps c he gs seed word j b (z q) hb row clean.1 clean.2
  refine ⟨?_,spare _ hh.1⟩
  apply NativeLayerPlan.along_of_prefixes
  intro l hl
  obtain ⟨active',one,bounded⟩ := kept _ hh.2.1 l hl
  exact ⟨one,active'.trans (spare _ hh.2.1),bounded,(kept _ hh.2.2 l hl).1.trans (spare _ hh.2.2)⟩

include hc in
/-- Keep the chosen delay in the actual column for every PREP step. -/
theorem preparing (seed : Phys 484) (word : Fin 2 → Bool)
    (j : ℕ) (lo : firstEnd D σ eps ≤ j)
    (hi : j ≤ readyAt (scheme := paper σ) D room words eps) :
    let gs := source D room words wide σ d eps
    let S := FixedTransport.state D eps c he gs seed word
    FreeHigh D (normalized D (S j).hidden) ∧
    (j < readyAt (scheme := paper σ) D room words eps →
      BeforeRow D (bank D extra) (radiusAt D room words σ eps) eps c he gs seed word j) :=
  preparing_at (scheme := paper σ) D room words wide (bank D extra) (offsets D extra)
    d eps c he hc seed word j lo hi

end RealPrep

section Stabilizing
open private R7Capture.Clock8.physical_step from Coconut.F4SameRunRecordConsumer
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
attribute [local irreducible] groupsWith NativeReturnGate.branch prep

-- Induct on the row and remaining delay before specializing to the physical clock.
private theorem countdown (C : ℕ → ℕ → Prop) (start d : ℕ) (init : C start (d+1))
    (step : ∀ t k, k ≤ d → C t (k+1) → C (t+1) k) (j : ℕ) (hj : j ≤ d+1) :
    C (start+j) (d+1-j) := by
  induction j with
  | zero => exact init
  | succ j ih =>
    have old := ih (by omega)
    rw [show d+1-j = d-j+1 by omega] at old
    rw [show d+1-j.succ = d-j by omega, Nat.add_succ]
    exact step _ _ (Nat.sub_le _ _) old

private theorem stable_at {p : ℕ} [scheme : AnchorPlan] (D : Layout p) (room : Room D)
    (words : Bool ↪ Fin (nl D).digitalCount) (wide : Wide D) (P : Ports D)
    (port : PortLayout.firstFree D+10 ≤ (slot P .todo).val ∧
      PortLayout.firstFree D+10 ≤ (slot P .active).val ∧
      PortLayout.firstFree D+10 ≤ (slot P (.pc .amp)).val)
    (d : ℕ) (eps c : ℚ) (he : 0 < eps) (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1)
    (seed : Phys p) (w : Fin 2 → Bool) (t : ℕ)
    (lo : readyAt D room words eps ≤ t) (hi : t ≤ commitAt D room words d eps) :
    let R := prepRadius D room words eps
    let gs := Relocated.Settle.circuit D room words wide d eps R
    BeforeRow D P R eps c he gs seed w t := by
  intro R gs
  let S := FixedTransport.state D eps c he gs seed w
  let start := readyAt D room words eps
  let z := normalized D (S start).hidden
  have high : FreeHigh D z := (preparing_at D room words wide P port d eps c he hc seed w start
    (Nat.le_add_right _ _) le_rfl).1
  have hR : 1 ≤ R := Relocated.legal D room words eps R le_rfl
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live0,box0,a,ha,rep⟩ :=
    Relocated.Settle.raw_prep D room words d (moreRoom D wide) wide (plan D room words wide R)
      eps c R he hc le_rfl seed w
  change (S start).hidden = a • pair z at rep
  change Relocated.Settle.Live D room wide d (d+1) z at live0
  change ScaleBounds.Bounded (R:ℝ) z at box0
  let C (i k : ℕ) : Prop := ∃ (v : Vec p) (b : ℝ), 0 < b ∧
    (S i).hidden = b • pair v ∧ Relocated.Settle.Live D room wide d k v ∧
    ScaleBounds.Bounded (R:ℝ) v ∧ FreeHigh D v
  have init : C start (d+1) := ⟨z,a,ha,rep,live0,box0,high⟩
  have step (i k : ℕ) (hk : k ≤ d) (cur : C i (k+1)) : C (i+1) k := by
    obtain ⟨v,b,hb,hidden,live,box,free⟩ := cur
    let u := Groups.eval (pulses D d) v
    have go : Groups.run gs v = u :=
      (pre_final D room words wide d (k+1) eps R hR v live box).2.trans
        (if_neg (Nat.succ_ne_zero _))
    obtain ⟨next,small,keep⟩ := pulse_live D room wide hk live
    let b' := R7Capture.Clock8.advanceScale D gs eps b v
    have hb' : 0 < b' := R7Capture.Clock8.advance_pos D gs eps he hb v
    have pass : (S (i+1)).hidden = b' • pair u := by
      rw [←go]
      exact R7Capture.Clock8.physical_step D gs eps c he seed w i v hb hidden live.ready live.quiet
    refine ⟨u,b',hb',pass,next,fun j => (small j).trans hR',?_⟩
    intro j hj
    have zero := free j hj
    have away : Away D j := by
      apply high_free
      change 4 * width D + 17 + NativePorts.spareCount + 10 ≤ j.val at hj
      omega
    exact (keep j away (by rw [zero,abs_zero]; exact zero_le_one)).trans zero
  change start ≤ t at lo
  change t ≤ start+1+d at hi
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨v,b,hb,hidden,live,box,free⟩ := countdown C start d init step j (by omega)
  rw [←eq] at hidden
  apply of_quiet D P R eps c he gs seed w t b v hb
    hidden live.ready live.quiet
  refine ⟨?_,free _ port.1⟩
  apply NativeLayerPlan.along_of_prefixes
  intro m hm
  have same : Groups.run (gs.take m) v = v :=
    (pre_final D room words wide d (d+1-j) eps R hR v live box).1 m hm
  rw [same]
  exact ⟨live.unit,free _ port.2.1,box,free _ port.2.2⟩

include hc in
/-- The settle counter decreases exactly once per live position. The
last position still sees only identity prefixes, even at delay zero. -/
theorem stable_window (seed : Phys 484) (w : Fin 2 → Bool)
    (t : ℕ)
    (lo : readyAt (scheme := paper σ) D room words eps ≤ t)
    (hi : t ≤ commitAt (scheme := paper σ) D room words d eps) :
    BeforeRow D (bank D extra) (radiusAt D room words σ eps) eps c he
      (source D room words wide σ d eps) seed w t :=
  stable_at (scheme := paper σ) D room words wide (bank D extra) (offsets D extra)
    d eps c he hc seed w t lo hi
end Stabilizing

section WaitInterval
open R7Capture
open DecodePrecisionSchedule (queryBits)
open F1ReturnToNextRequest.F5Outer (ports)
open private NativeReturnGate.Relocated.candidates from Coconut.F4SameRunRecordConsumer
set_option maxHeartbeats 2000000
attribute [local irreducible] groupsWith NativeReturnGate.branch

theorem wait_stage_zero {p : ℕ} (L : Layout p) (m : ℕ) (src : Vec p)
    (hv : Clock8.Inputs L m src) (i : ℕ) (hi : i ≤ m+1)
    (q : Fin p) (hq : PortLayout.firstFree L + 10 ≤ q.val) :
    Clock8.stage L src i q = 0 := by
  have clean : WaitClock.Clean (sl L)
      (WaitFeedback.run (sl L) (ReadyReset.reset (rl L) src) i) := by
    by_cases h₀ : i ≤ m
    · exact (Clock8.stage_wait L m src hv i h₀).clean
    rw [show i = m+1 by omega]
    exact (WaitFeedback.run_terminal (sl L) m _ (Clock8.initial_wait L m src hv)).clean
  change 4 * width L + 17 + NativePorts.spareCount + 10 ≤ q.val at hq
  have outside : ¬ (q = ports L .bround ∨ q = ports L .bacc) := by
    rintro (rfl|rfl)
    · change _ ≤ 3 * width L + 17 + 2 at hq
      omega
    · change _ ≤ 3 * width L + 17 + 3 at hq
      omega
  rw [Clock8.stage,Clock8.keep,if_neg outside]
  exact clean q (by change width L ≤ q.val; omega)

theorem wait_prefix_zero {p r : ℕ} (L : Layout p) (rm : Room L) (wd : Wide L)
    (gs : List (Groups.Group p r)) (N m : ℕ) (src : Vec p)
    (hv : Clock8.Inputs L m src) (sel : Relocated.Selected L rm wd gs N m src)
    (i : ℕ) (hi : i ≤ m) (j : ℕ) (q : Fin p)
    (hq : PortLayout.firstFree L + 10 ≤ q.val) :
    Groups.run (gs.take j) (movedStage L rm wd src i) q = 0 := by
  rw [sel.waitEq i hi j,F6PrefixPreservation.move_high L rm wd _ q hq]
  have high : 17 ≤ q.val := by
    unfold PortLayout.firstFree NativePorts.spareStart at hq
    omega
  have ne (a : Fin 17) : q ≠ SampleSlots.reg (sl L) a :=
    BootTransition.high_ne_reg (nl L) _ high _
  have zero := wait_stage_zero L m src hv i (by omega) q hq
  rcases NativeReturnGate.Relocated.candidates L N i j src (Clock8.stage_wait L m src hv i hi).clean
      with e|e|e|e
  · rw [e]; exact zero
  · rw [e,WaitNorm.clock12_update (sl L),Function.update_of_ne (ne _),
      Function.update_of_ne (ne _)]
    exact zero
  · rw [e,ReadyCommit.clocked_high (rl L) _ _ high]
    exact zero
  · rw [e]
    exact wait_stage_zero L m src hv (i+1) (by omega) q hq

private theorem wait_at {p : ℕ} [scheme : AnchorPlan] (D : Layout p) (room : Room D)
    (words : Bool ↪ Fin (nl D).digitalCount) (wide : Wide D) (B : Ports D)
    (index : PortLayout.firstFree D+10 ≤ (slot B .todo).val ∧
      PortLayout.firstFree D+10 ≤ (slot B .active).val ∧
      PortLayout.firstFree D+10 ≤ (slot B (.pc .amp)).val)
    (d : ℕ) (eps c R : ℚ) (he : 0 < eps) (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1)
    (hR : prepRadius D room words eps ≤ R) (seed : Phys p) (w : Fin 2 → Bool)
    (ht : cost D room words wide eps c R he w ≤ (4:ℝ)^d)
    (t : ℕ) (lo : commitAt D room words d eps + 1 ≤ t)
    (hi : t < readAt D room words d eps) :
    let gs := Relocated.Settle.circuit D room words wide d eps R
    BeforeRow D B R eps c he gs seed w t := by
  intro gs
  let S := FixedTransport.state D eps c he gs seed w
  let k := commitAt D room words d eps
  let N := waitDepth D room words
  let m := R7Joined.clock p (queryBits p 2)
  let src := normalized D (S k).hidden
  have big : 1 ≤ R := Relocated.legal D room words eps R hR
  obtain ⟨_,eight,_,_,_,_,_,_,_,_,_,_,_,_,_,_,bk,_,_,_,
      hv,h4,h5,_,_,⟨a,ha,_,entry⟩,_⟩ :=
    Relocated.Settle.raw_ready D room words wide d eps c R he hc hR seed w ht
  have hr : |src (ports D .bround)| ≤ 1 := (congrArg abs (bk 6)).trans_le (eight 6)
  have hs : |src (ports D .bacc)| ≤ 1 := (congrArg abs (bk 7)).trans_le (eight 7)
  have sel : Relocated.Selected D room wide gs N m src :=
    Relocated.Settle.selected D room words wide d eps R hR m src hv hr hs h4 h5
  let z := Clock8.advanceScale D gs eps a src
  have hz : 0 < z := Clock8.advance_pos D gs eps he ha src
  have run := Relocated.run_physical D room wide gs eps c he seed w k N m src hv sel hz entry
  obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ t from lo)
  change t < k+1+(m+1) at hi
  rw [eq] at hi ⊢
  have h₀ : i ≤ m := Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_left hi)
  have h₁ : i ≤ m+1 := by omega
  have ready := move_ready D room wide _ (Clock8.stage_ready D m src hv i h₁)
  have quiet : movedStage D room wide src i (SampleSlots.reg (sl D) 9) = 0 :=
    (Relocated.reg_kept D room wide _ 9).trans
      ((Clock8.reg_kept D src _ 9).trans (Clock8.stage_wait D m src hv i h₀).capture)
  refine of_quiet D B R eps c he gs seed w (k+1+i) _
    (movedStage D room wide src i)
    (Relocated.scale_pos D room wide gs eps he hz src i) (run i h₁) ready quiet ⟨?_,?_⟩
  · apply NativeLayerPlan.along_of_prefixes
    intro j _
    have zero := wait_prefix_zero D room wide gs N m src hv sel i h₀ j
    have port := Relocated.wait_ports D room wide m src hv hr hs h4 h5 N i h₀ j
    change Clear B R (Groups.run (gs.take j) (movedStage D room wide src i))
    refine ⟨?_,zero _ index.2.1,?_,zero _ index.2.2⟩
    · rw [sel.waitEq i h₀ j]
      exact port.1
    · rw [sel.waitEq i h₀ j]
      exact fun q => (port.2.2.2.2 q).trans (by exact_mod_cast big)
  · exact wait_prefix_zero D room wide gs N m src hv sel i h₀ 0 _ index.1

include hc in
theorem wait_to_read (seed : Phys 484) (w : Fin 2 → Bool)
    (fit : FitsBoth D room words wide eps c he σ d)
    (t : ℕ) (lo : commitAt (scheme := paper σ) D room words d eps + 1 ≤ t)
    (hi : t < readAt (scheme := paper σ) D room words d eps) :
    BeforeRow D (bank D extra) (radiusAt D room words σ eps) eps c he
      (source D room words wide σ d eps) seed w t :=
  wait_at (scheme := paper σ) D room words wide (bank D extra) (offsets D extra)
    d eps c (radiusAt D room words σ eps) he hc le_rfl seed w (fit.2.2 w) t lo hi
end WaitInterval

section TailFour
open F1ReturnToNextRequest.F5Outer (ports)
open DecodePrecisionSchedule (queryBits)
open private NativeClean.old_zero from Coconut.F4SameRunRecordConsumer
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096
attribute [local irreducible] groupsWith NativeReturnGate.branch FixedRun.groups

private theorem four_at {p : ℕ} [scheme : AnchorPlan] (D : Layout p) (room : Room D)
    (words : Bool ↪ Fin (nl D).digitalCount) (wide : Wide D) (B : Ports D)
    (reserve : Reserve D B)
    (three : PortLayout.firstFree D+10 ≤ (slot B .todo).val ∧
      PortLayout.firstFree D+10 ≤ (slot B .active).val ∧
      PortLayout.firstFree D+10 ≤ (slot B (.pc .amp)).val)
    (d : ℕ) (eps c R : ℚ) (he : 0 < eps) (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1)
    (fitR : prepRadius D room words eps ≤ R) (seed : Phys p) (w : Fin 2 → Bool)
    (ht : cost D room words wide eps c R he w ≤ (4:ℝ)^d)
    (t : ℕ) (lo : readAt D room words d eps ≤ t)
    (hi : t < readAt D room words d eps + 4) :
    let gs := Relocated.Settle.circuit D room words wide d eps R
    BeforeRow D B R eps c he gs seed w t := by
  intro gs
  let j := readAt D room words d eps
  let S := FixedTransport.state D eps c he gs seed w
  let k := commitAt D room words d eps
  let src := normalized D (S k).hidden
  let m := R7Joined.clock p (queryBits p 2)
  let u := R7Capture.readInput D eps c he gs seed w j
    (EosRead.pos (nl D).base.reader 9)
  let z := tailInput D room wide eps c he gs seed w j src m u
  let cap := Groups.eval (captureGroup D room wide) z
  let N := waitDepth D room words
  let col := Relocated.column D room wide R N
  let back := Relocated.backend D room words wide (plan D room words wide R) R
    (Relocated.Settle.instruction D room words d (moreRoom D wide) wide eps R)
  have guard : NativeFixed.guard (panel D room) (caller D room words) 14 ≤ R :=
    (le_max_left _ _).trans (((le_max_left _ _).trans (le_max_left _ _)).trans fitR)
  have roomR := Relocated.legal D room words eps R fitR
  have br : (1:ℝ) ≤ R := by exact_mod_cast roomR
  have hlen : gs.length = col.length := by
    change (Relocated.Settle.circuit D room words wide d eps R).length =
      (plan D room words wide R).groups.length
    unfold Relocated.Settle.circuit
    rw [Relocated.Settle.prep_depth, (plan D room words wide R).length]
  have idleBlank (x : Vec p) (idle : IdleClock D x)
      (free : FreeHigh D x)
      (adm : ∀ l < col.length, let y := Groups.run (col.take l) x
        y (h D) = 1 ∧ y (pending D room) = 1 ∧ y (loaded D room) = 1 ∧
        y (tag D wide) = 1 ∧ ScaleBounds.Bounded (R:ℝ) y) :
      Blank D B R gs x := by
    have sel := Relocated.Settle.choose D room words wide d eps R fitR x adm
    refine ⟨?_,free _ three.1⟩
    apply NativeLayerPlan.along_of_prefixes
    intro l hl
    have lt : l < col.length := hl.trans_eq hlen
    have old : Groups.run (col.take l) x = x :=
      column_idle D room wide R N x idle l lt
    have e : Groups.run (gs.take l) x = x := (sel.1 l).trans old
    have q := adm l lt
    dsimp only at q
    rw [old] at q
    rw [e]
    exact ⟨q.1,free _ three.2.1,q.2.2.2.2,free _ three.2.2⟩
  change j ≤ t at lo
  change t < j+4 at hi
  by_cases first : t < j+2
  · obtain ⟨hv,hr,ha,h4,h5,_,hist,_,hu,_,input,_⟩ :=
      Relocated.Settle.raw_query D room words wide d eps c R he hc fitR seed w ht
    obtain ⟨ba,bb⟩ := Relocated.read_sharp D eps c he gs seed w j u hist hu rfl
    obtain ⟨cg,rg,cp,rp,_⟩ := tail_columns D room wide eps c he gs seed w j src m u
      hv hr ha h4 h5 R roomR N
      (ba.trans (le_trans (by norm_num) br)) (bb.trans (le_trans (by norm_num) br))
    have far (i : Fin p) (hᵢ : PortLayout.firstFree D+10 ≤ i.val) :
        width D ≤ i.val ∧ i.val ≠ 15 ∧ i.val ≠ 16 ∧
        ¬(i = ports D .bround ∨ i = ports D .bacc) := by
      change 4*width D + 17 + NativePorts.spareCount + 10 ≤ i.val at hᵢ
      simp only [Fin.ext_iff]
      change width D ≤ i.val ∧ i.val ≠ 15 ∧ i.val ≠ 16 ∧
        ¬(i.val = 3*width D+17+2 ∨ i.val = 3*width D+17+3)
      omega
    rcases (show t = j ∨ t = j+1 by omega) with e|e
    · rw [e]
      obtain ⟨hb,front,_⟩ := tail_physical D room wide eps c he gs seed w j src m u hv hu input
      refine ⟨_,z,hb,front,idleBlank z
        (tail_idle D room wide eps c he gs seed w j src m u hv) ?_ (fun l _ => cp l)⟩
      intro i hᵢ
      obtain ⟨_,a,b,_⟩ := far i hᵢ
      unfold z
      rw [tail_outside D room wide eps c he gs seed w j src m u i a b,
        movedStage,F6PrefixPreservation.move_high D room wide _ i hᵢ]
      exact wait_stage_zero D m src hv (m+1) le_rfl i hᵢ
    · rw [e]
      have go := (Relocated.Settle.choose D room words wide d eps R fitR z
        (fun l _ => cp l)).2.trans cg
      have ret := (Relocated.Settle.choose D room words wide d eps R fitR cap rp).2.trans rg
      obtain ⟨a,_,ha',_,reached,_,cc,_⟩ :=
        return_physical D room wide eps c he gs seed w j src m u hv hu input go ret
      refine of_quiet D B R eps c he gs seed w (j+1) a cap ha' reached cc.ready cc.quiet
        (idleBlank cap (capture_idle D room wide z) ?_ rp)
      intro i hᵢ
      obtain ⟨big,_,_,nb⟩ := far i hᵢ
      have no : ¬(i = pending D room ∨ i = loaded D room ∨ i = tag D wide) := by
        simp only [Fin.ext_iff]
        change ¬(i.val = PortLayout.firstFree D+5 ∨ i.val = PortLayout.firstFree D+6 ∨
          i.val = PortLayout.firstFree D+9)
        omega
      unfold cap
      rw [capture_eval,if_neg no,if_neg nb]
      exact ReturnSource.target_clean (pl D) 0 _ i big
  obtain ⟨_,rr,_,_,⟨a,ha,ar,an⟩,_,st,_⟩ :=
    raw_dispatch D room words wide d eps c R he hc fitR seed w ht
  let ret := normalized D (S (j+2)).hidden
  let next := normalized D (S (j+3)).hidden
  rcases (show t = j+2 ∨ t = j+3 by omega) with eq|eq
  · rw [eq]
    obtain ⟨_,_,rx,bound,_⟩ :=
      Relocated.Settle.raw_return D room words wide d eps c R he hc fitR seed w ht
    have box : WaitClock.Box ret := fun i => abs_le.mp (bound i)
    obtain ⟨high,kill⟩ := sparse_return D _ ret rx box rr.carrier
    have same := NativeClean.late_original D (panel D room) (caller D room words)
      ret box rr.carrier high kill
    have hold (i : Fin p) (hi' : NativePorts.spareStart D ≤ i.val) (l : ℕ) :
        Groups.run ((FixedRun.groups (panel D room) (caller D room words)).take l) ret i = 0 :=
      (congrFun (same l) i).trans (NativeClean.old_zero D ret i hi' (high _ hi') l)
    refine of_quiet D B R eps c he gs seed w (j+2) a ret ha ar rr.ready rr.quiet
      (off_blank D room words back eps R guard B reserve ret bound ?_ ?_)
    · intro l
      exact ⟨(congrFun (same l) _).trans
        ((FixedPrefix.raw_original_carrier D (23/100) 1 ret l).trans rr.carrier),
        hold _ (by change NativePorts.spareStart D ≤ NativePorts.spareStart D + _; omega) l⟩
    · intro i hi'
      exact hold i (by unfold PortLayout.firstFree at hi'; omega)
  · rw [eq]
    exact of_quiet D B R eps c he gs seed w (j+3) _ next
      (R7Capture.Clock8.advance_pos D gs eps he ha ret) an st.initialized (st.idle 9 (by decide))
      (clean_blank D room words back eps R guard B reserve
        next st.box st.carrier st.clean)

include hc in
/-- The read position uses the observed front, not its unmodified incoming
hidden vector. The three subsequent rows are quiet again. -/
theorem read_four (seed : Phys 484) (w : Fin 2 → Bool)
    (fit : FitsBoth D room words wide eps c he σ d)
    (t : ℕ) (lo : readAt (scheme := paper σ) D room words d eps ≤ t)
    (hi : t < readAt (scheme := paper σ) D room words d eps + 4) :
    BeforeRow D (bank D extra) (radiusAt D room words σ eps) eps c he
      (source D room words wide σ d eps) seed w t :=
  four_at (scheme := paper σ) D room words wide (bank D extra) (bank_reserve D extra)
    (offsets D extra) d eps c (radiusAt D room words σ eps) he hc le_rfl seed w (fit.2.2 w) t lo hi
end TailFour

section BinaryRun
open CausalNetwork
open F4PaperLayoutTransport (omegaSlot)
open RobustCodeStackDecode (symbol)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
attribute [local irreducible] groupsWith source delivered stopAt

include hc in
theorem actual_between (seed : Phys 484) (w : Fin 2 → Bool)
    (fit : FitsBoth D room words wide eps c he σ d) :
    Between D room words wide extra σ d eps c he seed w := by
  let : AnchorPlan := paper σ
  intro t lo hi
  by_cases prepTime : t < readyAt D room words eps
  · exact (preparing D room words wide extra σ d eps c he hc seed w t lo prepTime.le).2 prepTime
  by_cases waitTime : t ≤ commitAt D room words d eps
  · exact stable_window D room words wide extra σ d eps c he hc seed w t
      (le_of_not_gt prepTime) waitTime
  by_cases early : t < readAt D room words d eps
  · exact wait_to_read D room words wide extra σ d eps c he hc seed w fit t
      (lt_of_not_ge waitTime) early
  exact read_four D room words wide extra σ d eps c he hc seed w fit t (le_of_not_gt early) hi

include hc in
theorem actual_bounds (seed : Phys 484) (w : Fin 2 → Bool)
    (fit : FitsBoth D room words wide eps c he σ d) :
    OldBounds (max 2 (radiusAt D room words σ eps)) eps c he D room words wide extra σ d seed w :=
  bounds_of_middle D room words wide extra σ d eps c he hc seed w fit
    (middle_of_between D room words wide extra σ d eps c he hc seed w fit
      (actual_between D room words wide extra σ d eps c he hc seed w fit))

include hc in
/-- Same pair of schedule parameters and same decoder for every word
and every prefill seed. No assumption about an intermediate trace. -/
theorem binary_chain_reachable (m : ℕ) (hm : 2 ≤ m) :
    ∃ σ d, FitsBoth D room words wide eps c he σ d ∧
    ∀ (seed : Phys 484) (w : Fin 2 → Bool),
      let stop := stopAt D room words σ d eps
      let z := delivered D room words wide σ d eps c he seed w
      let P := bank D extra
      let R := max 2 (radiusAt D room words σ eps)
      let T := joined m R (le_max_left _ _) eps c he D room words wide extra σ d
      let gs := source D room words wide σ d eps
      let v := prepared P z
      let y := output T hm w v 35
      Receipt P z w ∧
      (∀ j ≤ stop, let prev := FixedTransport.state D eps c he gs seed w j
        let cur := T.state seed w j
        cur.hidden = prev.hidden ∧ cur.caches.1 = prev.caches.1 ∧ cur.caches.2.1 = prev.caches.2.1) ∧
      Entry T seed w (stop+1) 35 v ∧
      Sampled T seed w v (stop+42) (w 1) ∧ Sampled T seed w v (stop+45) (w 0) ∧
      (∃ a : ℝ, 0 < a ∧ (T.state seed w (stop+47)).hidden = a • pair y) ∧
      y (h D) = 1 ∧ y (frontSlot D 6) = 1 ∧ y (frontSlot D 22) = 0 ∧
      y (frontSlot D 23) = Stack.encode ((List.ofFn w).map (symbol hm)) ∧
      y (omegaSlot D 23) = 0 ∧ y (omegaSlot D 24) = 0 ∧
      y (slot P .clock) = 0 ∧ y (slot P .todo) = 0 ∧
      y (slot P .active) = 0 ∧ controlled P y .exit ∧
      (∀ j, y (ctrl D j) = 0) ∧ y (frontSlot D 21) = 0 ∧
      (∀ t l a, (∀ j : Fin (2+2+t), cacheAt T.net (T.state seed w (t+1)).caches l a j.castSucc =
        cacheAt T.net (T.state seed w t).caches l a j) ∧
        cacheAt T.net (T.state seed w (t+1)).caches l a (Fin.last (2+2+t)) =
          bornKV (layerHead T.net l a) (passInput T.net (T.state seed w t).caches
            (T.state seed w t).hidden l)) := by
  obtain ⟨σ,d,fit,all⟩ := binary_delivery D room words wide (space D extra) eps c he hc
  refine ⟨σ,d,fit,?_⟩
  intro seed w stop z P R T gs v y
  have old := actual_bounds D room words wide extra σ d eps c he hc seed w fit
  have check := prefix_check R eps c he D room words wide extra hc fit seed w old
  have E : Entry T seed w (stop+1) 35 v :=
    delivery_entry m R (le_max_left _ _) eps c he D room words wide extra (all seed w) check
  obtain ⟨r₁,r₀,out⟩ := at_commit m T hm seed w stop v E
  obtain ⟨unit,init,left,right,rem,bit,clock,todo,active,mode,dormant,accept,_⟩ := output_ports E hm
  exact ⟨(actual_receipt eps c he D room words wide extra (all seed w)).2,
    replay P m R (le_max_left _ _) eps c he gs (source_depth D room words wide σ d eps)
      seed w stop check.1,E,r₁,r₀,out,unit,init,left,right,rem,bit,clock,todo,active,mode,dormant,
    accept,Device.history T seed w⟩
end BinaryRun
end Coconut.F6PhysicalDecodeEntry.Binary

end


/-! Variable-length counter records. This transducer has no numerical
parameter. A step reads one top glyph or moves one unary mark and has
only finite control. Tick indices below describe its run externally.
The dedicated real registers and the exit pulse are not scratch space. -/
namespace Coconut.F6PhysicalDecodeEntry.CounterTape

open F4ReciprocalBitStream
open C7RecoveredLengthRecords (payload)
open F4SameRunHornerInit
open ReturnSlots F4FixedFeedbackSchedule
open F4PaperLayoutTransport (omegaSlot)
open F4SameRunRecordConsumer

inductive Mode where
  | sign | read | copy (bit : Bool) | extra (bit : Bool) | done | fault
  deriving DecidableEq, Repr

structure Machine where
  phase : Mode
  input : List Glyph
  left : List Glyph
  right : List Glyph
  deriving DecidableEq, Repr

def start (xs : List Glyph) : Machine := ⟨.sign,xs,[],[]⟩

def tick : Machine → Machine
  | ⟨.sign,2::xs,[],[]⟩ => ⟨.read,xs,[],[]⟩
  | ⟨.read,0::xs,ys,[]⟩ => ⟨.copy false,xs,ys,[]⟩
  | ⟨.read,1::xs,ys,[]⟩ => ⟨.copy true,xs,ys,[]⟩
  | ⟨.read,3::xs,ys,[]⟩ => ⟨.done,xs,ys,[]⟩
  | ⟨.copy b,xs,0::ys,zs⟩ => ⟨.extra b,xs,ys,0::zs⟩
  | ⟨.extra b,xs,ys,zs⟩ => ⟨.copy b,xs,ys,0::zs⟩
  | ⟨.copy b,xs,[],zs⟩ => ⟨.read,xs,if b then 0::zs else zs,[]⟩
  | ⟨.done,xs,ys,zs⟩ => ⟨.done,xs,ys,zs⟩
  | ⟨_,xs,ys,zs⟩ => ⟨.fault,xs,ys,zs⟩

def readState (xs : List Bool) (rest : List Glyph) (v : ℕ) : Machine :=
  ⟨.read,xs.map recordBit ++ 3 :: rest,SeedCounter.word v,[]⟩

theorem move_marks (b : Bool) (xs : List Glyph) (v u : ℕ) :
    tick^[2*v] ⟨.copy b,xs,SeedCounter.word v,SeedCounter.word u⟩ =
      ⟨.copy b,xs,[],SeedCounter.word (2*v+u)⟩ := by
  induction v generalizing u with
  | zero => simp [SeedCounter.word]
  | succ v ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply]
    have two : tick^[2] ⟨.copy b,xs,SeedCounter.word (v+1),SeedCounter.word u⟩ =
        ⟨.copy b,xs,SeedCounter.word v,SeedCounter.word (u+2)⟩ := by
      simp [Function.iterate_succ_apply,SeedCounter.word,List.replicate_succ,tick]
    rw [two,ih,show 2*v+2+u = 2*v+(u+2) by omega]

theorem digit (b : Bool) (xs : List Bool) (rest : List Glyph) (v : ℕ) :
    tick^[2*v+2] (readState (b::xs) rest v) =
      readState xs rest ((if b then 1 else 0) + 2*v) := by
  let tail := xs.map recordBit ++ 3 :: rest
  have rd : tick (readState (b::xs) rest v) =
      ⟨.copy b,tail,SeedCounter.word v,SeedCounter.word 0⟩ := by cases b <;> rfl
  rw [Function.iterate_succ_apply,rd,Function.iterate_succ_apply',move_marks,Nat.add_zero]
  cases b <;> simp [tick,readState,tail,SeedCounter.word,Nat.one_add,List.replicate_succ]

theorem scan (xs seen : List Bool) (rest : List Glyph) :
    let v := valueLE seen.reverse
    let z := valueLE (seen ++ xs).reverse
    ∃ j, j + 2*v ≤ 2*z + 2*xs.length + 1 ∧
      tick^[j] (readState xs rest v) = ⟨.done,rest,SeedCounter.word z,[]⟩ := by
  intro v z
  induction xs generalizing seen with
  | nil =>
    have eq : z = v := by simp [z,v]
    rw [eq]
    exact ⟨1,by simp; omega,rfl⟩
  | cons b xs ih =>
    obtain ⟨j,hj,hend⟩ := ih (seen ++ [b])
    have val : valueLE (seen ++ [b]).reverse = (if b then 1 else 0) + 2*v := by
      simp [List.reverse_append,valueLE,v]
    have words : seen ++ [b] ++ xs = seen ++ b::xs := by simp
    rw [words,val] at hj hend
    refine ⟨j+(2*v+2),?_,?_⟩
    · change j + 2*((if b then 1 else 0) + 2*v) ≤ 2*z + 2*xs.length + 1 at hj
      rw [List.length_cons]
      omega
    · rw [Function.iterate_add_apply,digit]
      exact hend

/-- One record, without touching the suffix. Even zero consumes a digit. -/
theorem transduce (k : ℕ) (rest : List Glyph) :
    ∃ t ≤ 2*k + 2*(k.log2+1) + 2,
      tick^[t] (start (RecordEmit.word k ++ rest)) =
        ⟨.done,rest,SeedCounter.word k,[]⟩ := by
  obtain ⟨j,hj,out⟩ := scan (payload k) [] rest
  simp only [List.nil_append,List.reverse_nil,valueLE,C7RecoveredLengthRecords.payload_value,
    C7RecoveredLengthRecords.payload_length] at hj out
  have rd : tick (start (RecordEmit.word k ++ rest)) = readState (payload k) rest 0 := by
    simp [start,RecordEmit.word,frame,List.append_assoc,tick,readState,SeedCounter.word]
  exact ⟨j+1,by omega,by rw [Function.iterate_succ_apply,rd,out]⟩

def limit (k : ℕ) := 2*k + 2*(k.log2+1) + 2

theorem stable (xs ys : List Glyph) (t : ℕ) :
    tick^[t] ⟨.done,xs,ys,[]⟩ = ⟨.done,xs,ys,[]⟩ :=
  Function.iterate_fixed (by rfl) t

theorem transduce_at (k fuel : ℕ) (rest : List Glyph) (hf : limit k ≤ fuel) :
    tick^[fuel] (start (RecordEmit.word k ++ rest)) =
      ⟨.done,rest,SeedCounter.word k,[]⟩ := by
  obtain ⟨t,ht,done⟩ := transduce k rest
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_trans ht hf)
  rw [Nat.add_comm,Function.iterate_add_apply,done,stable]

def pairTick (z : Machine × Machine) := (tick z.1, tick z.2)

theorem parallel (x y : Machine) (t : ℕ) :
    pairTick^[t] (x,y) = (tick^[t] x,tick^[t] y) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply' tick,
      Function.iterate_succ_apply' tick]; rfl

theorem pair_done (k n : ℕ) (x y : List Glyph) :
    pairTick^[max (limit k) (limit n)]
      (start (RecordEmit.word k ++ x), start (RecordEmit.word n ++ y)) =
      (⟨.done,x,SeedCounter.word k,[]⟩,⟨.done,y,SeedCounter.word n,[]⟩) := by
  rw [parallel,transduce_at k _ _ (le_max_left _ _),transduce_at n _ _ (le_max_right _ _)]

/-- The F.5 loop's Q already holds a unary length tally. Do not
interpret it as another framed record. -/
theorem tally_done (k n : ℕ) (xs : List Glyph) :
    pairTick^[limit k]
      (start (RecordEmit.word k ++ xs),⟨.done,[],List.replicate n 0,[]⟩) =
      (⟨.done,xs,SeedCounter.word k,[]⟩,⟨.done,[],SeedCounter.word n,[]⟩) := by
  rw [parallel,transduce_at k _ _ le_rfl, stable]
  rfl

/-! The deployed caller stores the exponent and the tally in different
formats. The following groups read a framed, MSB-first bit string and
perform the moves above on actual base-ten stack coordinates. -/
noncomputable section
open FiniteCircuit
open SeedCounter (code)
open F4SameRunRecordConsumer.NativeReturnGate
variable {p : ℕ}

structure Pins (p : ℕ) where
  one : Fin p
  src : Fin p
  aux : Fin 9 ↪ Fin p
  away : ∀ j, aux j ≠ one

open Classical in
def fill (P : Pins p) {α : Type} (v : Fin p → α) (x : Fin 9 → α) (i : Fin p) :=
  if h : ∃ j, P.aux j = i then x h.choose else v i

@[simp] theorem fill_aux (P : Pins p) {α : Type} (v : Fin p → α) (x : Fin 9 → α)
    (j : Fin 9) : fill P v x (P.aux j) = x j := by
  have hh : ∃ k, P.aux k = P.aux j := ⟨j,rfl⟩
  rw [fill,dif_pos hh,P.aux.injective hh.choose_spec]

@[simp] theorem fill_unit (P : Pins p) {α : Type} (v : Fin p → α) (x : Fin 9 → α) :
    fill P v x P.one = v P.one := dif_neg (not_exists.mpr P.away)

def rack (r : Mode) (x y z : ℝ) : Vec 9 :=
  match r with
  | .read => ![x,y,z,1,0,0,0,0,0]
  | .copy false => ![x,y,z,0,1,0,0,0,0]
  | .copy true => ![x,y,z,0,0,1,0,0,0]
  | .extra false => ![x,y,z,0,0,0,1,0,0]
  | .extra true => ![x,y,z,0,0,0,0,1,0]
  | .done => ![x,y,z,0,0,0,0,0,1]
  | _ => ![x,y,z,0,0,0,0,0,0]

theorem coord6_2 {α : Type} (a b c d e f : α) :
    ![a,b,c,d,e,f] (2 : Fin 6) = c := rfl
theorem coord6_3 {α : Type} (a b c d e f : α) :
    ![a,b,c,d,e,f] (3 : Fin 6) = d := rfl
theorem coord6_4 {α : Type} (a b c d e f : α) :
    ![a,b,c,d,e,f] (4 : Fin 6) = e := rfl
theorem coord6_5 {α : Type} (a b c d e f : α) :
    ![a,b,c,d,e,f] (5 : Fin 6) = f := rfl
theorem coord9_2 {α : Type} (a b c d e f g h i : α) :
    ![a,b,c,d,e,f,g,h,i] (2 : Fin 9) = c := rfl
theorem coord9_3 {α : Type} (a b c d e f g h i : α) :
    ![a,b,c,d,e,f,g,h,i] (3 : Fin 9) = d := rfl
theorem coord9_4 {α : Type} (a b c d e f g h i : α) :
    ![a,b,c,d,e,f,g,h,i] (4 : Fin 9) = e := rfl
theorem coord9_5 {α : Type} (a b c d e f g h i : α) :
    ![a,b,c,d,e,f,g,h,i] (5 : Fin 9) = f := rfl
theorem coord9_6 {α : Type} (a b c d e f g h i : α) :
    ![a,b,c,d,e,f,g,h,i] (6 : Fin 9) = g := rfl
theorem coord9_7 {α : Type} (a b c d e f g h i : α) :
    ![a,b,c,d,e,f,g,h,i] (7 : Fin 9) = h := rfl
theorem coord9_8 {α : Type} (a b c d e f g h i : α) :
    ![a,b,c,d,e,f,g,h,i] (8 : Fin 9) = i := rfl

attribute [local simp] coord6_2 coord6_3 coord6_4 coord6_5 coord9_2 coord9_3 coord9_4 coord9_5 coord9_6 coord9_7 coord9_8

def view (P : Pins p) (v : Vec p) (r : Mode) (xs : List Glyph) (y z : ℕ) :=
  fill P v (rack r (Stack.encode xs) (code y) (code z))

theorem view_box (P : Pins p) (v : Vec p) (r : Mode) (xs : List Glyph) (y z : ℕ)
    {R : ℚ} (hR : 1 ≤ R) (box : ScaleBounds.Bounded R v) :
    ScaleBounds.Bounded R (view P v r xs y z) := by
  have one : (1:ℝ) ≤ R := by exact_mod_cast hR
  have small (ys : List Glyph) : |Stack.encode ys| ≤ (R:ℝ) := by
    rw [abs_of_nonneg (Stack.encode_bounds ys).1]
    linarith [(Stack.encode_bounds ys).2,Stack.cap_lt_half 4]
  intro i
  unfold view fill
  split
  · suffices ∀ j : Fin 9, |rack r (Stack.encode xs) (code y) (code z) j| ≤ (R:ℝ) from this _
    intro j
    cases r <;> (try rename_i b; cases b) <;> fin_cases j <;>
      simp [rack,code] <;> first | exact small _ | linarith
  · exact box i

abbrev LocalRow := Fin 6 → ℚ

def circuit (P : Pins p) (A : Fin 9 → Row p) (C : Fin 6 → Row p)
    (D : Fin 9 → LocalRow) : Groups.Group p 6 :=
  ⟨fill P basis A,C,fill P 0 D⟩

theorem circuit_eq (P : Pins p) (A : Fin 9 → Row p) (C : Fin 6 → Row p)
    (D : Fin 9 → LocalRow) (v : Vec p) (y : Vec 9)
    (hh : ∀ j, dot (A j) v + dot (D j) (fun k => relu (dot (C k) v)) = y j) :
    Groups.eval (circuit P A C D) v = fill P v y := by
  funext i
  change dot (fill P basis A i) v + dot (fill P 0 D i) _ = _
  by_cases hi : ∃ j, P.aux j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [fill_aux,fill_aux,fill_aux]
    exact hh j
  · simp [fill,hi]

@[simp] theorem fill_twice (P : Pins p) (v : Vec p) (x y : Vec 9) :
    fill P (fill P v x) y = fill P v y := by
  funext i
  unfold fill
  split <;> rfl

def first (P : Pins p) : Groups.Group p 6 :=
  let u := basis P.one
  circuit P ![(10:ℚ) • basis P.src - (3:ℚ) • u,0,0,u,0,0,0,0,0] 0 0

def next (P : Pins p) : Groups.Group p 6 :=
  let x := basis (P.aux 0)
  let y := basis (P.aux 1)
  let u := basis P.one
  let v := (20:ℚ) • x - (3:ℚ) • u
  let w := (20:ℚ) • x - (7:ℚ) • u
  let b : LocalRow := basis 0 - basis 1
  let e : LocalRow := basis 2 - basis 3
  circuit P ![(10:ℚ) • x - u,y,0,0,u,0,0,0,0] ![v,v-u,w,w-u,0,0]
    ![-b - (2:ℚ) • e,0,0,0,-b,b-e,0,0,e]

def move (P : Pins p) (b : Bool) : Groups.Group p 6 :=
  let x := basis (P.aux 0)
  let y := basis (P.aux 1)
  let z := basis (P.aux 2)
  let u := basis P.one
  let t := (20:ℚ) • y
  let inc := (1/10:ℚ) • (z+u)
  let f : LocalRow := basis 3 - basis 4
  circuit P ![x,0,0,u,0,0,0,0,0]
    ![(10:ℚ) • y - u,(if b then inc else z) - t,inc+t-u,t-u,t-(2:ℚ) • u,0]
    ![0,basis 0 + basis 1,basis 2 - basis 3,-f,0,0,if b then 0 else f,if b then f else 0,0]

def again (P : Pins p) (b : Bool) : Groups.Group p 6 :=
  let u := basis P.one
  circuit P ![basis (P.aux 0),basis (P.aux 1),(1/10:ℚ) • (basis (P.aux 2)+u),0,
    if b then 0 else u,if b then u else 0,0,0,0] 0 0

theorem pop_glyph (d : Glyph) (xs : List Glyph) :
    (10:ℝ) * Stack.encode (d::xs) - ((d.val:ℝ)+1) = Stack.encode xs := by
  have e := Stack.pop_cons d xs
  norm_num [Stack.digit, Stack.base] at e
  exact e

set_option maxHeartbeats 1200000
variable (P : Pins p) (v : Vec p) (hu : v P.one = 1)
include hu

theorem first_eval (bits : List Bool) (stored : v P.src = Stack.encode (frame bits)) :
    Groups.eval (first P) v = view P v .read (bits.map recordBit ++ [3]) 0 0 := by
  apply circuit_eq
  have pop := pop_glyph 2 (bits.map recordBit ++ [3])
  norm_num at pop
  intro j
  fin_cases j <;> norm_num [rack,hu,stored,frame]
  linarith

theorem again_eval (b : Bool) (xs : List Glyph) (y z : ℕ) :
    Groups.eval (again P b) (view P v (.extra b) xs y z) =
      view P v (.copy b) xs y (z+1) := by
  unfold view
  rw [←fill_twice P v (rack (.extra b) (Stack.encode xs) (code y) (code z)) (rack (.copy b) _ _ _)]
  apply circuit_eq
  intro j
  cases b <;> fin_cases j <;> norm_num [rack,hu] <;> linarith [push_clock z]

omit hu in
theorem thresholds (d : Glyph) (xs : List Glyph) :
    let x := Stack.encode (d::xs)
    clip (20*x-3) = (if 1 ≤ d.val then 1 else 0) ∧
    clip (20*x-7) = (if 3 ≤ d.val then 1 else 0) := by
  intro x
  have eq : 10*x-((d.val:ℝ)+1) = Stack.encode xs := pop_glyph d xs
  obtain ⟨a,b⟩ := Stack.encode_bounds xs
  have c := Stack.cap_lt_half 4
  fin_cases d <;> norm_num at eq ⊢ <;> constructor <;>
    first | (apply clip_of_one_le; linarith) | (apply clip_of_nonpos; linarith)

theorem next_eval (d : Glyph) (ok : d ≠ 2) (xs : List Glyph) (y : ℕ) :
    Groups.eval (next P) (view P v .read (d::xs) y 0) =
      view P v (if d = 3 then .done else .copy (decide (d = 1))) xs y 0 := by
  unfold view
  conv_rhs => rw [←fill_twice P v (rack .read (Stack.encode (d::xs)) (code y) (code 0)) (rack _ _ _ _)]
  apply circuit_eq
  intro j
  obtain ⟨e,f⟩ := thresholds d xs
  have g := pop_glyph d xs
  rcases (show d = 0 ∨ d = 1 ∨ d = 3 from (by decide : ∀ a : Glyph, a ≠ 2 → a = 0 ∨ a = 1 ∨ a = 3) d ok) with rfl | rfl | rfl
  all_goals
    norm_num [clip,show (3:Glyph).val = 3 by rfl] at e f g
    fin_cases j <;> norm_num [rack,hu,show (0:Glyph) ≠ 3 by decide,show (1:Glyph) ≠ 3 by decide] <;> linarith only [e,f,g]

omit hu in
theorem advance_values (b : Bool) (y z : ℕ) :
    let u := code y
    let t := (1/10:ℝ) * (code z+1)
    let f := relu (20*u-1) - relu (20*u-2)
    relu (10*u-1) + relu ((if b then t else code z) - 20*u) =
      (if y = 0 then (if b then code (z+1) else code z) else code (y-1)) ∧
    relu (t + 20*u-1) - relu (20*u-1) = (if y = 0 then 0 else code (z+1)) ∧
    f = if y = 0 then 0 else 1 := by
  intro u t f
  have ht : t = code (z+1) := push_clock z
  obtain ⟨a,c⟩ := SeedCounter.code_bounds z
  obtain ⟨d,e⟩ := SeedCounter.code_bounds (z+1)
  cases y with
  | zero =>
    simp only [f,u,ht,SeedCounter.code_zero,if_true,mul_zero,sub_zero,add_zero]
    have h : code (z+1)-1 ≤ 0 := by linarith
    cases b <;> norm_num [relu,h,a,d]
  | succ y =>
    have k := SeedCounter.pop y
    obtain ⟨s,_⟩ := SeedCounter.code_bounds y
    have h1 : 0 ≤ 20*u-1 := by unfold u; linarith
    have h2 : 0 ≤ 20*u-2 := by unfold u; linarith
    have h3 : 0 ≤ t+20*u-1 := by linarith
    have h4 : (if b then t else code z) - 20*u ≤ 0 := by split <;> linarith
    simp only [f, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, relu,
      max_eq_left h1,max_eq_left h2,max_eq_left h3,max_eq_right h4,add_zero]
    unfold u
    rw [k]
    simp [max_eq_left s]
    all_goals constructor <;> linarith

theorem move_eval (b : Bool) (xs : List Glyph) (y z : ℕ) :
    Groups.eval (move P b) (view P v (.copy b) xs y z) =
      view P v (if y = 0 then .read else .extra b) xs
        (if y = 0 then (if b then z+1 else z) else y-1)
        (if y = 0 then 0 else z+1) := by
  unfold view
  conv_rhs => rw [←fill_twice P v (rack (.copy b) (Stack.encode xs) (code y) (code z)) (rack _ _ _ _)]
  apply circuit_eq
  intro j
  obtain ⟨e,f,g⟩ := advance_values b y z
  cases b <;> cases y
  all_goals
    norm_num [mul_add] at e f g
    fin_cases j <;> norm_num [rack,hu] <;> linarith only [e,f,g]

abbrev Block (p : ℕ) := Σ r, Groups.Group p r

def fork (u f : Fin p) (R : ℚ) (a b : Block p) : Block p :=
  ⟨_,SelectGroup.select a.2 b.2 u f (SelectGroup.boxBudget a.2 b.2 R)⟩

def act (a : Block p) := Groups.eval a.2

omit hu in
theorem fork_eval {x : Vec p} {u : Fin p} (f : Fin p) {R : ℚ}
    (hR : 1 ≤ R) (box : ScaleBounds.Bounded R x) (unit : x u = 1)
    (bit : x f = 0 ∨ x f = 1) (a b : Block p) :
    act (fork u f R a b) x = if x f = 1 then act b x else act a x := by
  rcases bit with h|h
  · rw [if_neg (by simp [h])]
    exact SelectGroup.select_off_box _ _ _ _ R (by linarith) x box unit h
  · rw [if_pos h]
    exact SelectGroup.select_on_box _ _ _ _ R (by linarith) x box unit h

def program (R : ℚ) :=
  let choose := fun i => fork P.one (P.aux i) R
  choose 3 (choose 4 (choose 5 (choose 6 (choose 7 ⟨_,first P⟩ ⟨_,again P true⟩)
    ⟨_,again P false⟩) ⟨_,move P true⟩) ⟨_,move P false⟩) ⟨_,next P⟩

variable {R : ℚ} (hR : 1 ≤ R) (box : ScaleBounds.Bounded R v)
include hR box

theorem selected (r : Mode) (xs : List Glyph) (y z : ℕ) :
    act (program P R) (view P v r xs y z) = Groups.eval
      (match r with
        | .read => next P
        | .copy b => move P b
        | .extra b => again P b
        | _ => first P) (view P v r xs y z) := by
  have bd := view_box P v r xs y z hR box
  have one : view P v r xs y z P.one = 1 := by simp [view,hu]
  have atAux (i : Fin 9) :
      view P v r xs y z (P.aux i) = rack r (Stack.encode xs) (code y) (code z) i :=
    fill_aux _ _ _ _
  have bits (i : Fin 9) (hi : 3 ≤ i.val) :
      view P v r xs y z (P.aux i) = 0 ∨ view P v r xs y z (P.aux i) = 1 := by
    rw [atAux]
    fin_cases i <;> norm_num at hi
    all_goals cases r <;> (try rename_i b; cases b) <;> simp [rack]
  unfold program
  simp only [fork_eval _ hR bd one (bits 3 (by decide)), fork_eval _ hR bd one (bits 4 (by decide)),
    fork_eval _ hR bd one (bits 5 (by decide)), fork_eval _ hR bd one (bits 6 (by decide)),
    fork_eval _ hR bd one (bits 7 (by decide))]
  cases r <;> (try rename_i b; cases b) <;> simp [atAux,rack,act]

/-- Every strict prefix has the same underlying caller vector and the
conversion's done cell is low. -/
def Live (R : ℚ) (x : Vec p) : Prop :=
  ScaleBounds.Bounded R x ∧ x (P.aux 8) = 0 ∧
  ∀ i, (∀ j, P.aux j ≠ i) → x i = v i

omit hu in
theorem live (r : Mode) (hr : r ≠ .done) (xs : List Glyph) (y z : ℕ) :
    Live P v R (view P v r xs y z) := by
  refine ⟨view_box P v r xs y z hR box,?_,?_⟩
  · cases r <;> (try rename_i b; cases b) <;> simp_all only [view,fill_aux,rack,coord9_8,ne_eq,not_true_eq_false]
  · intro i hi
    exact dif_neg (not_exists.mpr hi)

def Trip (R : ℚ) (x : Vec p) (t : ℕ) (z : Vec p) : Prop :=
  (act (program P R))^[t] x = z ∧ ∀ i < t, Live P v R ((act (program P R))^[i] x)

omit hu hR box in
theorem compose {x y z : Vec p} {a b : ℕ} (f : Trip P v R x a y) (g : Trip P v R y b z) :
    Trip P v R x (b+a) z := by
  refine ⟨by rw [Function.iterate_add_apply,f.1,g.1],?_⟩
  intro i hi
  by_cases h : i < a
  · exact f.2 i h
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [eq,add_comm,Function.iterate_add_apply,f.1]
  exact g.2 j (by omega)

omit hu hR box in
theorem single {x y : Vec p} (f : Live P v R x) (g : act (program P R) x = y) :
    Trip P v R x 1 y :=
  ⟨g,fun i hi => by rw [show i = 0 by omega]; exact f⟩

theorem double (b : Bool) (xs : List Glyph) (y z : ℕ) :
    Trip P v R (view P v (.copy b) xs y z) (2*y)
      (view P v (.copy b) xs 0 (2*y+z)) := by
  induction y generalizing z with
  | zero => simp [Trip]
  | succ y ih =>
    have m : Trip P v R (view P v (.copy b) xs (y+1) z) 1
        (view P v (.extra b) xs y (z+1)) := by
      apply single P v (live P v hR box _ (by simp) _ _ _)
      rw [selected P v hu hR box]
      simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using
        move_eval P v hu b xs (y+1) z
    have e : Trip P v R (view P v (.extra b) xs y (z+1)) 1
        (view P v (.copy b) xs y (z+2)) := by
      apply single P v (live P v hR box _ (by simp) _ _ _)
      rw [selected P v hu hR box]
      exact again_eval P v hu b xs y (z+1)
    rw [Nat.mul_succ,show 2*y+2+z=2*y+(z+2) by omega]
    exact compose P v (compose P v m e) (ih (z+2))

theorem physical_scan (bits seen : List Bool) :
    let y := valueLE seen.reverse
    let k := valueLE (seen ++ bits).reverse
    ∃ j, j+2*y ≤ 2*k+2*bits.length+1 ∧
      Trip P v R (view P v .read (bits.map recordBit ++ [3]) y 0) j
        (view P v .done [] k 0) := by
  intro y k
  induction bits generalizing seen with
  | nil =>
    rw [show k = y by simp [k,y]]
    refine ⟨1,by simp; omega,?_⟩
    apply single P v (live P v hR box _ (by simp) _ _ _)
    rw [selected P v hu hR box]
    exact next_eval P v hu 3 (by decide) [] y
  | cons b bits ih =>
    let xs := bits.map recordBit ++ [3]
    have r : Trip P v R (view P v .read (recordBit b::xs) y 0) 1
        (view P v (.copy b) xs y 0) := by
      apply single P v (live P v hR box _ (by simp) _ _ _)
      rw [selected P v hu hR box]
      cases b
      · exact next_eval P v hu 0 (by decide) xs y
      · exact next_eval P v hu 1 (by decide) xs y
    have d := double P v hu hR box b xs y 0
    rw [Nat.add_zero] at d
    have a : Trip P v R (view P v (.copy b) xs 0 (2*y)) 1
        (view P v .read xs ((if b then 1 else 0) + 2*y) 0) := by
      apply single P v (live P v hR box _ (by simp) _ _ _)
      rw [selected P v hu hR box]
      cases b
      · simpa using move_eval P v hu false xs 0 (2*y)
      · simpa [Nat.one_add] using move_eval P v hu true xs 0 (2*y)
    obtain ⟨j,hj,fin⟩ := ih (seen ++ [b])
    have val : valueLE (seen ++ [b]).reverse = (if b then 1 else 0) + 2*y := by
      simp [List.reverse_append,valueLE,y]
    rw [show seen ++ [b] ++ bits = seen ++ b::bits by simp,val] at hj fin
    refine ⟨_,?_,compose P v (compose P v (compose P v r d) a) fin⟩
    change j + 2*((if b then 1 else 0)+2*y) ≤ 2*k + 2*bits.length+1 at hj
    rw [List.length_cons]
    omega

theorem physical_counter (bits : List Bool) (stored : v P.src = Stack.encode (frame bits))
    (blank : ∀ j, v (P.aux j) = 0) :
    ∃ t ≤ 2*valueLE bits.reverse + 2*bits.length + 2,
      Trip P v R v t (view P v .done [] (valueLE bits.reverse) 0) := by
  have init : Trip P v R v 1 (view P v .read (bits.map recordBit ++ [3]) 0 0) := by
    apply single P v ⟨box,blank _,fun _ _ => rfl⟩
    unfold program
    simp only [fork_eval _ hR box hu (Or.inl (blank 3)),fork_eval _ hR box hu (Or.inl (blank 4)),
      fork_eval _ hR box hu (Or.inl (blank 5)),fork_eval _ hR box hu (Or.inl (blank 6)),
      fork_eval _ hR box hu (Or.inl (blank 7)),blank,zero_ne_one,↓reduceIte]
    exact first_eval P v hu bits stored
  obtain ⟨j,hj,fin⟩ := physical_scan P v hu hR box bits []
  simp only [List.nil_append,List.reverse_nil,valueLE] at hj fin
  exact ⟨j+1,by omega,compose P v init fin⟩

open ConstantParserPrefixCost (binary binary_length)
open DecodePrecisionSchedule (accumulatorBits)

omit hu hR box in
theorem binary_readback (k : ℕ) : valueLE (binary k).reverse = k := by
  have bits (n : ℕ) : valueLE n.bits = n := by
    induction n using Nat.binaryRec' with
    | zero => simp [valueLE]
    | bit b m h ih =>
      rw [Nat.bits_append_bit m b h, valueLE, ih]
      cases b <;> simp [Nat.bit, Nat.add_comm]
  by_cases z : k = 0
  · subst k; rfl
  · simp only [binary,if_neg z,List.reverse_reverse,bits]

theorem from_g3 (k : ℕ) (stored : v P.src = Stack.encode (frame (binary k)))
    (blank : ∀ j, v (P.aux j) = 0) :
    ∃ t ≤ limit k, Trip P v R v t (view P v .done [] k 0) := by
  simpa only [limit,binary_readback,binary_length] using
    physical_counter P v hu hR box (binary k) stored blank

omit hu hR box in
theorem bits_pos (p n : ℕ) (hn : 0 < n) : 1 ≤ accumulatorBits p n := by
  by_contra! h
  have ze : accumulatorBits p n ≤ 0 := by omega
  rw [accumulatorBits,Nat.clog_le_iff_le_pow (by decide : 1 < 2),
    DecodePrecisionSchedule.scaleThreshold,pow_zero] at ze
  have h' : 4*n*1 ≤ 4*n*(DecodePrecisionSchedule.coefficientBound p n+1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

omit hu hR box

/-! A local template for the existing rational arms. Only the row
matrices are reused. No template trajectory, cache or width-dependent
choice of time is used in the caller. -/
def template : Layout 484 := by
  let u : PrepareSlots.Layout 484 := {
    base := {
      base := {
        base := {
          base := {
            base := {
              reader := { base := ⟨by decide, 22, by decide⟩, room := by decide }
              states := 1
              controls := 15
              controls_ge := by decide
              room := by decide }
            digitalCount := 3
            digital_ge := by decide
            shadowCount := 6
            analogCount := 40
            analog_ge := by decide
            room := by decide }
          controls_ge := by decide
          work_ge := by decide }
        room := by decide }
      room := by decide }
    controls := by decide
    shadows := rfl
    room := by decide }
  exact ⟨⟨u,by decide⟩,by decide⟩

def ports := highPorts template 464 (by decide) (by decide)

def baseVec : Vec 484 := fun j => if j = DivisionConsumer.h template then 1 else 0

theorem base_one : baseVec (DivisionConsumer.h template) = 1 := if_pos rfl

/-- Offsets are in the narrow caller, before callerAt. tail is
readerWidth, so allocation cannot reach the extra tail coordinate. -/
structure Plan (p : ℕ) where
  B : ℕ
  a : ℕ
  U : ℕ
  tail : ℕ
  Q : Fin p
  budget : 209 ≤ B
  arity : 16 ≤ a
  high : B+2+a+30 ≤ U
  before : Q.val < U
  fit : U+32 ≤ tail
  width : tail ≤ p

variable (F : Plan p)

def low (F : Plan p) (i : ℕ) (hi : i ≤ 205) : Fin p :=
  ⟨i, by have := F.budget; have := F.high; have := F.fit; have := F.width; omega⟩

def bank (i : ℕ) (hi : i < 32) : Fin p :=
  ⟨F.U+i, by have := F.fit; have := F.width; omega⟩

def pins : Pins p where
  one := low F 6 (by decide)
  src := ⟨F.B+14,by have := F.high; have := F.fit; have := F.width; omega⟩
  aux := ⟨fun j => bank F (17+j.val) (by omega),by
    intro i j e
    simpa [bank,Fin.ext_iff] using e⟩
  away := by
    intro i
    have := F.high
    intro e
    have h : F.U+(17+i.val) = 6 := congrArg Fin.val e
    omega

def idx : Cell → Fin p
  | .clock => bank F 0 (by decide)
  | .todo => bank F 1 (by decide)
  | .pc q => bank F (2+pcNumber q) (by have := pc_lt q; omega)
  | .active => bank F 12 (by decide)
  | .acc => bank F 13 (by decide)
  | .rem => bank F 14 (by decide)
  | .bit => bank F 15 (by decide)
  | .off => bank F 16 (by decide)
  | .right => low F 23 (by decide)

theorem index_bounds (c : Cell) : (idx F c).val = 23 ∨
    F.U ≤ (idx F c).val ∧ (idx F c).val ≤ F.U+16 := by
  have helper (i : ℕ) (l : i < 32) (h : i ≤ 16) :
      F.U ≤ (bank F i l).val ∧ (bank F i l).val ≤ F.U+16 := by
    change F.U ≤ F.U+i ∧ F.U+i ≤ F.U+16
    omega
  cases c with
  | right => exact Or.inl rfl
  | pc q => exact Or.inr (helper (2+pcNumber q) (by have := pc_lt q; omega)
        (by have := pc_lt q; omega))
  | _ => right; unfold idx; apply helper; decide

theorem index_injective : Function.Injective (idx F) := by
  intro i j e
  have h := congrArg Fin.val e
  have big := F.high
  cases i <;> cases j <;> try rfl
  all_goals simp only [idx,bank,low] at h
  all_goals try omega
  all_goals try (rename_i q; have := pc_lt q; omega)
  exact congrArg Cell.pc (pc_injective (by omega))

open Classical in
def setCells {α : Type} (v : Fin p → α) (x : Cell → α) (i : Fin p) :=
  if h : ∃ j, idx F j = i then x h.choose else v i

@[simp] theorem set_key {α : Type} (z : Fin p → α) (x : Cell → α) (c : Cell) :
    setCells F z x (idx F c) = x c := by
  have ht : ∃ j, idx F j = idx F c := ⟨c,rfl⟩
  rw [setCells,dif_pos ht,index_injective F ht.choose_spec]

def screen (v : Vec p) (F : Plan p) (s : Frame) : Vec p := setCells F v (cells s)

theorem spare (i : Fin p) (hi : (i.val < F.U ∧ i.val ≠ 23) ∨ F.U+16 < i.val) :
    ¬∃ c, idx F c = i := by
  rintro ⟨c,rfl⟩
  have := index_bounds F c
  have := F.high
  omega

theorem unchanged (s : Frame) (i : Fin p)
    (hi : (i.val < F.U ∧ i.val ≠ 23) ∨ F.U+16 < i.val) :
    screen v F s i = v i := dif_neg (spare F i hi)

theorem screen_box {R : ℚ} (big : 1 ≤ R) (bounded : ScaleBounds.Bounded R v)
    {s : Frame} (safe : Safe s) (hz : |s.d.zcode| ≤ 1) :
    ScaleBounds.Bounded R (screen v F s) := by
  have one : (1:ℝ) ≤ R := by exact_mod_cast big
  have cnt (j : ℕ) : |code j| ≤ (R:ℝ) := by
    rw [abs_of_nonneg (SeedCounter.code_bounds j).1]
    linarith [(SeedCounter.code_bounds j).2]
  intro i
  by_cases e : ∃ j, idx F j = i
  · obtain ⟨j,rfl⟩ := e
    rw [screen,set_key]
    obtain ⟨ha,hc,_,hb,hr⟩ := safe
    cases j <;> simp only [cells] <;> first | exact cnt _ | linarith | (split <;> norm_num <;> linarith)
  · rw [screen,setCells,dif_neg e]
    exact bounded i

def inputRow : Fin 484 → Row p :=
  put ports (fun j => if j = DivisionConsumer.h template then basis (pins F).one else 0)
    (fun c => basis (idx F c))

def pull (w : Row 484) : Row p := ∑ i, w i • inputRow F i

theorem read_input (s : Frame) (one : v (pins F).one = 1) (i : Fin 484) :
    dot (inputRow F i) (screen v F s) = image ports baseVec s i := by
  by_cases e : ∃ j, slot ports j = i
  · obtain ⟨j,rfl⟩ := e
    simp [inputRow,screen]
  · have old := unchanged v F s (pins F).one (by
      have := F.high
      change (6 < F.U ∧ (6:ℕ) ≠ 23) ∨ F.U+16 < 6
      omega)
    simp only [inputRow,put,image,dif_neg e,baseVec]
    split <;> simp [old,one]

theorem pull_eval (s : Frame) (one : v (pins F).one = 1) (w : Row 484) :
    dot (pull F w) (screen v F s) = dot w (image ports baseVec s) := by
  simp only [pull,dot_sum,dot_smul,read_input v F s one]
  rfl

set_option maxRecDepth 4096
attribute [local irreducible] pull pick

def write (A : Cell → Row p) {r : ℕ} (C : Fin r → Row p) (D : Cell → Row r) :
    Groups.Group p r := ⟨setCells F basis A,C,setCells F 0 D⟩

def mount {r : ℕ} (g : Groups.Group 484 r) :=
  write F (fun c => pull F (g.A (slot ports c))) (fun j => pull F (g.C j))
    (fun c => g.D (slot ports c))

theorem mount_step {r : ℕ} (g : Groups.Group 484 r) (one : v (pins F).one = 1)
    {s t : Frame} (out : Groups.eval g (image ports baseVec s) = image ports baseVec t) :
    Groups.eval (mount F g) (screen v F s) = screen v F t := by
  funext j
  change dot (setCells F basis (fun c => pull F (g.A (slot ports c))) j) (screen v F s) +
    dot (setCells F 0 (fun c => g.D (slot ports c)) j)
      (fun k => relu (dot (pull F (g.C k)) (screen v F s))) = screen v F t j
  by_cases h : ∃ c, idx F c = j
  · obtain ⟨c,rfl⟩ := h
    simp only [set_key,pull_eval v F s one]
    exact (congrFun out (slot ports c)).trans ((image_slot _ _ _ _).trans
      (set_key F v (cells t) c).symm)
  · simp [setCells,screen,h]

def installed (m : ℕ) : Block p := ⟨_,mount F (pick ports m 2 ops).2⟩

theorem installed_step (m : ℕ) (one : v (pins F).one = 1)
    {s t : Frame} (safe : Safe s) (on : s.pc ≠ .exit)
    (go : Groups.eval (arm ports m s.pc) (image ports baseVec s) = image ports baseVec t) :
    act (installed F m) (screen v F s) = screen v F t := by
  let g := (pick ports m 2 ops).2
  have box : ScaleBounds.Bounded ((2:ℚ):ℝ) (image ports baseVec s) := by
    intro i
    unfold image put
    split
    · simpa using safe_cells s safe _
    · unfold baseVec
      split <;> norm_num
  have out : Groups.eval g (image ports baseVec s) = image ports baseVec t :=
    (pick_eval ports m 2 (by decide) baseVec s base_one box ops (enabled _ on)).trans go
  exact mount_step v F g one out

/-- End-marker and finish actions, each a single rational linear row.
Both use the *old* 6, never the exit-pulse address. -/
def launchRow : Cell → Row p
  | .clock => basis ((pins F).aux 1)
  | .todo => basis F.Q
  | .pc .amp | .active => basis (pins F).one
  | .acc => basis (low F 187 (by decide))
  | _ => 0

def launch : Block p :=
  ⟨0,⟨setCells F (fill (pins F) basis 0) (launchRow F),0,0⟩⟩

def releaseRow : Cell → Row p
  | .pc .exit => basis (pins F).one
  | .right => basis (idx F .right)
  | _ => 0

def release : Block p := ⟨0,write F (releaseRow F) 0 0⟩

attribute [local irreducible] installed program

def decoder (m : ℕ) : Block p :=
  let e := (pins F).one
  fork e (idx F .active) 1
    (fork e ((pins F).aux 8) 1 (program (pins F) 1) (launch F))
    (fork e (idx F (.pc .finish)) 1 (installed F m) (release F))

def trajectory (m t : ℕ) := (act (decoder F m))^[t] v

def Unused (z : Vec p) := ∀ j h, z (bank F j h) = 0

def External (i : Fin p) : Prop :=
  (i.val < F.U ∧ i.val ≠ 23) ∨ F.U+32 ≤ i.val

theorem external_aux (i : Fin p) (hi : External F i) : ∀ j, (pins F).aux j ≠ i := by
  intro j e
  have h : F.U+(17+j.val) = i.val := congrArg Fin.val e
  unfold External at hi
  omega

theorem clear_aux (c : Cell) : ∀ j, (pins F).aux j ≠ idx F c := by
  intro j e
  have h : F.U+(17+j.val) = (idx F c).val := congrArg Fin.val e
  have := index_bounds F c
  have := F.high
  omega

theorem six : External F (pins F).one := by
  have := F.high
  exact .inl (by change 6 < F.U ∧ (6:ℕ) ≠ 23; omega)

theorem accumulator : External F (low F 187 (by decide)) := by
  have := F.budget
  have := F.high
  exact .inl (by change 187 < F.U ∧ (187:ℕ) ≠ 23; omega)

open BaseFourCodeInit (bitCode trueCode codeTolerance offset)
open RobustCodeStackDecode (Registers symbol readPass step bitValue)

def beginState (k n : ℕ) : Frame :=
  ⟨.amp,k,n,v (low F 187 (by decide)),0,⟨0,0,0,0⟩⟩

def endState (right : ℝ) : Frame :=
  ⟨.exit,0,0,0,0,⟨0,0,right,0⟩⟩

variable (unit : v (pins F).one = 1) (bounded : ScaleBounds.Bounded 1 v)
  (blank : Unused F v)
include unit blank

theorem launch_eval (k n : ℕ) (tally : v F.Q = code n) :
    act (launch F) (view (pins F) v .done [] k 0) =
      screen v F (beginState v F k n) := by
  let z := view (pins F) v .done [] k 0
  have same (i : Fin p) (hi : i.val < F.U) : z i = v i := by
    apply dif_neg
    rintro ⟨j,rfl⟩
    change F.U+(17+j.val)<F.U at hi
    omega
  have q := same _ F.before
  have a := same (low F 187 (by decide)) (by
    have := F.budget; have := F.high; change 187 < F.U; omega)
  have e : z (pins F).one = 1 := by simp [z,view,unit]
  have clk : z ((pins F).aux 1) = code k := by simp [z,view,rack]
  funext i
  change dot (setCells F (fill (pins F) basis 0) (launchRow F) i) z +
    dot (0 : Row 0) _ = setCells F v _ i
  erw [dot_zero,add_zero]
  by_cases loc : ∃ c, idx F c = i
  · obtain ⟨c,rfl⟩ := loc
    rw [set_key,set_key]
    cases c with
    | pc j => cases j <;> simp [launchRow,cells,beginState,e]
    | _ => simp [launchRow,cells,beginState,e,q,tally,a,clk]
  · rw [setCells,dif_neg loc,setCells,dif_neg loc]
    by_cases aux : ∃ j, (pins F).aux j = i
    · obtain ⟨j,rfl⟩ := aux
      rw [fill_aux]
      exact (dot_zero z).trans (blank (17+j.val) (by omega)).symm
    · rw [fill,dif_neg aux,dot_basis]
      exact dif_neg aux

omit blank in
theorem release_eval (s : Frame) :
    act (release F) (screen v F s) = screen v F (endState s.d.rightStack) := by
  have hx : screen v F s (pins F).one = 1 :=
    (unchanged v F s _ (by have := F.high; exact .inl (by change 6 < F.U ∧ (6:ℕ) ≠ 23; omega))).trans unit
  funext j
  change dot (setCells F basis (releaseRow F) j) (screen v F s) +
    dot (setCells F 0 (0 : Cell → Row 0) j) _ = setCells F v _ j
  by_cases loc : ∃ c, idx F c = j
  · obtain ⟨c,rfl⟩ := loc
    rw [set_key,set_key,set_key]
    change dot (releaseRow F c) (screen v F s) + dot (0 : Row 0) _ = _
    erw [dot_zero,add_zero]
    cases c with
    | pc q => cases q <;> simp [cells,endState,releaseRow,hx]
    | right => simp [releaseRow,screen,cells,endState]
    | _ => simp [cells,endState,releaseRow]
  · simp only [setCells,screen,dif_neg loc,Pi.zero_apply,dot_basis]
    erw [dot_zero,add_zero]

attribute [local irreducible] launch release decoder

def Good (x : Vec p) :=
  ScaleBounds.Bounded 1 x ∧ x (idx F (.pc .exit)) = 0 ∧
  ∀ i, External F i → x i = v i

def At (m i : ℕ) (s : Frame) :=
  trajectory v F m i = screen v F s ∧
  ∀ j < i, Good v F (trajectory v F m j)

include bounded in
theorem via_tapes (m k n : ℕ)
    (stored : v (pins F).src = Stack.encode (frame (binary k))) (tally : v F.Q = code n) :
    ∃ t ≤ limit k, At v F m (t+1) (beginState v F k n) := by
  obtain ⟨t,ht,fin,pre⟩ := from_g3 (pins F) v unit (R := 1) le_rfl
    (by simpa using bounded) k stored (fun j => blank (17+j.val) (by omega))
  let Z := fun j => (act (program (pins F) 1))^[j] v
  have all (j : ℕ) (hj : j ≤ t) :
      ScaleBounds.Bounded ((1:ℚ):ℝ) (Z j) ∧
      (∀ i, (∀ l, (pins F).aux l ≠ i) → Z j i = v i) ∧
      Z j ((pins F).aux 8) = if j = t then 1 else 0 := by
    by_cases eq : j = t
    · subst j
      unfold Z
      rw [fin]
      refine ⟨view_box _ _ _ _ _ _ le_rfl (by simpa using bounded),fun i hi =>
        dif_neg (not_exists.mpr hi),?_⟩
      simp [view,rack]
    · obtain ⟨bd,hf,hi⟩ := pre j (by omega)
      exact ⟨bd,hi,by simpa only [if_neg eq] using hf⟩
  have step (j : ℕ) (hj : j ≤ t) :
      act (decoder F m) (Z j) =
        (if j = t then screen v F (beginState v F k n) else Z (j+1)) ∧
      Good v F (Z j) := by
    obtain ⟨bd,keep,flag⟩ := all j hj
    have one := (keep _ (pins F).away).trans unit
    have off : Z j (idx F .active) = 0 := (keep _ (clear_aux F _)).trans (blank 12 (by decide))
    have end0 : Z j (idx F (.pc .exit)) = 0 :=
      (keep _ (clear_aux F _)).trans (blank 11 (by decide))
    have test : Z j ((pins F).aux 8) = 0 ∨ Z j ((pins F).aux 8) = 1 := by rw [flag]; split <;> simp
    refine ⟨?_,by simpa using bd,end0,fun l hl => keep _ (external_aux F l hl)⟩
    unfold decoder
    rw [fork_eval _ le_rfl bd one (Or.inl off),if_neg (by simp [off]),
      fork_eval _ le_rfl bd one test,flag]
    by_cases eq : j = t
    · subst j
      simp only [if_true]
      unfold Z
      rw [fin,launch_eval v F unit blank k n tally]
    · rw [if_neg eq,if_neg zero_ne_one,if_neg eq]
      exact (Function.iterate_succ_apply' _ _ _).symm
  have walk (j : ℕ) (hj : j ≤ t) : trajectory v F m j = Z j := by
    induction j with
    | zero => simp only [trajectory,Z,Function.iterate_zero_apply]
    | succ j ih =>
      rw [trajectory,Function.iterate_succ_apply']
      rw [show (act (decoder F m))^[j] v = Z j from ih (by omega)]
      exact (step j (by omega)).1.trans (if_neg (by omega))
  refine ⟨t,ht,?_,fun j hj => by rw [walk j (by omega)]; exact (step j (by omega)).2⟩
  rw [trajectory,Function.iterate_succ_apply']
  rw [show (act (decoder F m))^[t] v = Z t from walk t le_rfl]
  simpa using (step t le_rfl).1

omit blank
include bounded
variable {m i : ℕ}

theorem progress {s t : Frame} (fromRow : At v F m i s)
    (on : s.pc ≠ .exit) (safe : Safe s) (rem : |s.d.zcode| ≤ 1)
    (go : if s.pc = .finish then t = endState s.d.rightStack else
      Groups.eval (arm ports m s.pc) (image ports baseVec s) = image ports baseVec t) :
    At v F m (i+1) t := by
  have box : ScaleBounds.Bounded ((1:ℚ):ℝ) (screen v F s) :=
    screen_box v F le_rfl (by simpa using bounded) safe rem
  have ext (l : Fin p) (hl : External F l) : screen v F s l = v l :=
    unchanged v F s l (hl.imp_right fun h => by omega)
  have one := (ext _ (six F)).trans unit
  have live : screen v F s (idx F .active) = 1 := by simp [screen,cells,on]
  have off : screen v F s (idx F (.pc .exit)) = 0 := by simp [screen,cells,Ne.symm on]
  have test : screen v F s (idx F (.pc .finish)) = if s.pc = .finish then 1 else 0 := by
    simp [screen,cells,eq_comm]
  constructor
  · rw [trajectory,Function.iterate_succ_apply']
    change act _ (trajectory v F m i) = _
    rw [fromRow.1]
    unfold decoder
    have b : screen v F s (idx F (.pc .finish)) = 0 ∨
        screen v F s (idx F (.pc .finish)) = 1 := by rw [test]; split <;> simp
    rw [fork_eval _ le_rfl box one (Or.inr live),if_pos live,fork_eval _ le_rfl box one b,test]
    by_cases h : s.pc = .finish
    · rw [if_pos h] at go
      rw [if_pos h,if_pos rfl,go]
      exact release_eval v F unit s
    · rw [if_neg h] at go
      rw [if_neg h,if_neg zero_ne_one]
      exact installed_step v F m unit safe on go
  · intro j hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|h
    · rw [fromRow.1]
      exact ⟨by simpa using box,off,ext⟩
    · exact fromRow.2 j h

theorem advance {s t : Frame} (fromRow : At v F m i s)
    (on : s.pc ≠ .exit) (run : s.pc ≠ .finish)
    (safe : Safe s) (rem : |s.d.zcode| ≤ 1)
    (go : Groups.eval (arm ports m s.pc) (image ports baseVec s) = image ports baseVec t) :
    At v F m (i+1) t :=
  progress v F unit bounded fromRow on safe rem (by rw [if_neg run]; exact go)

def empty : Registers := ⟨0,0,0,0⟩

theorem amplification {x : ℝ} {k n : ℕ} (small : |x| ≤ 1/4)
    (start : At v F m i ⟨transit k .amp .clear,k,n,x,0,empty⟩)
    (j : ℕ) (hj : j ≤ k) :
    At v F m (i+j) ⟨transit (k-j) .amp .clear,k-j,n,CodeRescale.run j x,0,empty⟩ := by
  induction j with
  | zero => exact start
  | succ j ih =>
    have prev := ih (by omega)
    let r := k-(j+1)
    rw [show k-j = r+1 by unfold r; omega] at prev
    obtain ⟨⟨lo,hi⟩,_⟩ := CodeRescale.run_step_bounds j small
    have ha : |CodeRescale.run j x| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact advance v F unit bounded prev (by simp [transit]) (by simp [transit])
      (by simpa [Safe,empty] using ha) (by simp [empty])
      (amp_eval ports m baseVec base_one r n _ _ empty)

theorem shifts {x : ℝ} {n : ℕ} (bound : |x| ≤ 1)
    (start : At v F m i ⟨transit n .shift .load,0,n,x,0,empty⟩)
    (j : ℕ) (hj : j ≤ n) :
    At v F m (i+j) ⟨transit (n-j) .shift .load,j,n-j,x,offset j,empty⟩ := by
  induction j with
  | zero => exact start
  | succ j ih =>
    have prev := ih (by omega)
    let r := n-(j+1)
    rw [show n-j = r+1 by unfold r; omega] at prev
    exact advance v F unit bounded prev (by simp [transit]) (by simp [transit])
      (by simpa [Safe,empty] using And.intro bound (offset_bound j)) (by simp [empty])
      (shift_eval ports m baseVec base_one j r _ _ empty)

def Sample (m i : ℕ) (b : Bool) :=
  trajectory v F m i (idx F (.pc (.update b))) = 1 ∧
  trajectory v F m i (idx F .bit) = bitValue b

open private BaseFourCodeInit.word_bounds from Coconut.BaseFourCodeInit

theorem drain (hm : 2 ≤ m) (bs : List Bool) (ds : List (Fin m))
    {a c : ℝ} (ha : |a| ≤ 1) (hc : |c| ≤ 1)
    (d : Registers) (hb : d.readSlot = 0) (hr : d.rightStack = Stack.encode ds)
    (err : |d.zcode - BaseFourCodeInit.word 1 bs| < codeTolerance bs.length)
    (start : At v F m i ⟨waiting bs,bs.length,0,a,c,d⟩) :
    At v F m (i+3*bs.length+1) (endState (Stack.encode (bs.reverse.map (symbol hm) ++ ds))) ∧
    ∀ j b, bs[j]? = some b → Sample v F m (i+3*j+2) b := by
  induction bs generalizing ds d i with
  | nil =>
    have hz : |d.zcode| ≤ 1 := by
      norm_num [codeTolerance,BaseFourCodeInit.word] at err
      linarith
    have rb : |d.rightStack| ≤ 1 := by
      rw [hr,abs_of_nonneg (Stack.encode_bounds ds).1]
      linarith [(Stack.encode_bounds ds).2,Stack.cap_lt_half m]
    have stop := progress v F unit bounded (t := endState d.rightStack) start
      (by simp [waiting,transit]) ⟨ha,hc,hz.trans (by norm_num),by simp [hb],rb⟩
      hz (by simp [waiting,transit])
    exact ⟨by simpa only [hr,List.reverse_nil,List.map_nil,List.nil_append,List.length_nil,
      Nat.mul_zero,Nat.add_zero] using stop,by simp⟩
  | cons b bs ih =>
    have small := err.trans_le (BaseFourCodeInit.codeTolerance_pos_le _ (by simp)).2
    have h1 : |d.zcode| ≤ 1 := by
      obtain ⟨lo,hi⟩ := BaseFourCodeInit.word_bounds (b::bs)
      obtain ⟨l,r⟩ := abs_lt.mp small
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hz := h1.trans (by norm_num : (1:ℝ) ≤ 2)
    have bit : (readPass d).readSlot = bitValue b :=
      RobustCodeStackDecode.readPass_correct b bs small
    have rbox : |d.rightStack| ≤ 1 := by
      rw [hr, abs_of_nonneg (Stack.encode_bounds ds).1]
      exact (Stack.encode_bounds ds).2.trans ((Stack.cap_lt_half m).le.trans (by norm_num))
    have bitbox : |(readPass d).readSlot| ≤ 1 := by rw [bit]; cases b <;> norm_num [bitValue]
    have read := advance v F unit bounded (t := ⟨.sample,bs.length+1,0,a,c,readPass d⟩)
      start (by simp [waiting,transit]) (by simp [waiting,transit])
      ⟨ha,hc,hz,by simp [hb],rbox⟩ h1
      (read_eval ports m baseVec base_one (bs.length+1) a c d)
    have sample := advance v F unit bounded (t := ⟨.update b,bs.length+1,0,a,c,readPass d⟩)
      read (by simp) (by simp) ⟨ha,hc,hz,bitbox,rbox⟩ h1
      (sample_eval ports m baseVec base_one (bs.length+1) a c (readPass d) b bit)
    have push := advance v F unit bounded (t := ⟨waiting bs,bs.length,0,a,c,(step m d).2⟩)
      sample (by simp) (by simp) ⟨ha,hc,hz,bitbox,rbox⟩ h1
      (update_eval ports m baseVec base_one bs.length a c (readPass d) b)
    obtain ⟨_,_,eq,rs,_,zero⟩ := RobustCodeStackDecode.step_correct hm d b bs ds hr small
    have next : |(step m d).2.zcode - BaseFourCodeInit.word 1 bs| < codeTolerance bs.length := by
      rw [eq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      have scale : 4 * codeTolerance (b :: bs).length = codeTolerance bs.length := by
        simp only [List.length_cons,codeTolerance,pow_succ]
        ring
      exact (mul_lt_mul_of_pos_left err (by norm_num : (0:ℝ)<4)).trans_eq scale
    obtain ⟨last,track⟩ := ih (symbol hm b :: ds) _ zero rs next push
    constructor
    · rw [List.length_cons,show i+3*(bs.length+1)=i+1+1+1+3*bs.length by omega]
      simpa using last
    · rintro (_|j) t ht
      · simp at ht
        subst t
        unfold Sample
        rw [show i+3*0+2 = i+1+1 by omega,sample.1]
        simp [screen,cells,bit]
      · rw [show i+3*(j+1)+2 = i+1+1+1+3*j+2 by omega]
        exact track j t (by simpa using ht)

variable {n k : ℕ}

theorem decode (hm : 2 ≤ m) (w : Fin n → Bool) (hn : 0 < n) (hk : 1 ≤ k)
    (small : |v (low F 187 (by decide))| ≤ 1/4)
    (err : |(2:ℝ)^k * v (low F 187 (by decide)) - bitCode w| < codeTolerance n)
    (start : At v F m i (beginState v F k n)) :
    At v F m (i+elapsed k n) (endState (Stack.encode ((List.ofFn w).map (symbol hm)))) ∧
    ∀ j b, (List.ofFn w).reverse[j]? = some b → Sample v F m (firstRead i k n+3*j+2) b := by
  let x := v (low F 187 (by decide))
  let y := CodeRescale.run k x
  have restore := CodeRescale.restore_spec k hk _ _ _ (code_range w) err
  dsimp only at restore
  rw [mul_comm ((2:ℝ)^k),mul_div_cancel_right₀ _ (by positivity)] at restore
  have h1 : |y| ≤ 1 := by rw [abs_of_nonneg restore.2.1.1]; exact restore.2.1.2
  have source : At v F m i ⟨transit k .amp .clear,k,n,x,0,empty⟩ := by
    rw [show transit k .amp .clear = .amp by simp [transit,Nat.ne_of_gt hk]]
    exact start
  have amp := amplification v F unit bounded small source k le_rfl
  rw [Nat.sub_self] at amp
  have clear := advance v F unit bounded (t := ⟨.shift,0,n,y,0,empty⟩) amp
    (by simp [transit]) (by simp [transit]) ⟨h1,by simp,by simp [empty],by simp [empty],by simp [empty]⟩
    (by simp [empty]) (clear_eval ports m baseVec base_one n _ _ empty)
  have off := shifts v F unit bounded h1
    (by rw [show transit n .shift .load = .shift by simp [transit,hn.ne']]; exact clear :
      At v F m (i+k+1) ⟨transit n .shift .load,0,n,y,0,empty⟩) n le_rfl
  rw [Nat.sub_self] at off
  let d : Registers := ⟨offset n+y,0,0,0⟩
  have entry := advance v F unit bounded (t := ⟨.read,n,0,y,offset n,d⟩) off
    (by simp [transit]) (by simp [transit])
    ⟨h1,offset_bound n,by simp [empty],by simp [empty],by simp [empty]⟩ (by simp [empty])
    (load_eval ports m baseVec base_one n _ _ empty)
  let bs := (List.ofFn w).reverse
  have len : bs.length = n := by simp [bs]
  have error : |d.zcode - trueCode w| < codeTolerance n := by
    rw [BaseFourCodeInit.trueCode_eq_offset_add]
    simp only [d,add_sub_add_left_eq_sub]
    exact restore.2.2
  have firstRow : At v F m (firstRead i k n) ⟨waiting bs,bs.length,0,y,offset n,d⟩ := by
    rw [waiting,len,show transit n .read .finish = .read by simp [transit,hn.ne']]
    exact entry
  have finish := drain v F unit bounded hm bs [] h1 (offset_bound n) d rfl rfl
    (by rw [len]; exact error) firstRow
  rw [len,show firstRead i k n+3*n+1 = i+elapsed k n by unfold firstRead elapsed; omega] at finish
  simpa only [bs,List.reverse_reverse,List.append_nil] using finish

omit unit bounded

theorem all_low (j : ℕ) (h : j ≤ 205) (ne : j ≠ 23) :
    External F (low F j h) := by
  have := F.budget
  have := F.high
  exact .inl ⟨by change j < F.U; omega,ne⟩

theorem exponent_external : External F (pins F).src := by
  have := F.budget
  have := F.high
  exact .inl (by change F.B+14 < F.U ∧ F.B+14 ≠ 23; omega)

theorem end_bank (right : ℝ) (blank : Unused F v) (j : ℕ) (hj : j < 32) :
    screen v F (endState right) (bank F j hj) = if j = 11 then 1 else 0 := by
  by_cases e : ∃ c, idx F c = bank F j hj
  · obtain ⟨c,eq⟩ := e
    rw [←eq,screen,set_key]
    have h := congrArg Fin.val eq
    have high := F.high
    have pos : c ≠ .right := by
      rintro rfl
      change 23 = F.U+j at h
      omega
    have flag : c = .pc .exit ↔ j = 11 := by
      constructor
      · rintro rfl
        change F.U+(2+9) = F.U+j at h
        omega
      · intro h'
        apply index_injective F
        rw [eq]
        exact Fin.ext (by change F.U+j=F.U+(2+9); omega)
    have ef : (if j = 11 then (1:ℝ) else 0) = if c = .pc .exit then 1 else 0 := by simp [flag]
    rw [ef]
    cases c with
    | pc a => cases a <;> simp [endState,cells]
    | _ => simp_all only [endState,cells,SeedCounter.code_zero,ne_eq,not_true_eq_false,reduceCtorEq,↓reduceIte]
  · have ne : j ≠ 11 := by
      rintro rfl
      exact e ⟨.pc .exit,rfl⟩
    rw [if_neg ne,screen,setCells,dif_neg e]
    exact blank j hj

def rows (m : ℕ) := [(decoder F m).2]

theorem rows_step (m : ℕ) (t : ℕ) :
    (Groups.run (rows F m))^[t] v = trajectory v F m t := by
  have eq : Groups.run (rows F m) = act (decoder F m) := by
    funext x
    rfl
  rw [eq]
  rfl

def completed (m : ℕ) (hm : 2 ≤ m) (w : Fin n → Bool) (z : Vec p) :=
  ScaleBounds.Bounded 1 z ∧
  (∀ i, External F i → z i = v i) ∧
  z (pins F).one = 1 ∧ z (low F 21 (by decide)) = 0 ∧
  z (low F 22 (by decide)) = 0 ∧
  z (low F 23 (by decide)) = Stack.encode ((List.ofFn w).map (symbol hm)) ∧
  z (low F 24 (by decide)) = 0 ∧ z (low F 205 (by decide)) = 0 ∧
  z (low F 187 (by decide)) = v (low F 187 (by decide)) ∧
  z (pins F).src = v (pins F).src ∧ z F.Q = v F.Q ∧
  ∀ j h, z (bank F j h) = if j = 11 then 1 else 0

include unit bounded blank in
/-- The last F.5 row supplies the accumulated sum at 187, unary tally at
Q and the positive binary frame at B+14. The external selector owns C+9.
This theorem executes one fixed group at each caller tick. The exit PC is
an old-control input to a later commit, never a write to 205. -/
theorem run_spec (precision : ℕ) (hm : 2 ≤ m) (w : Fin n → Bool) (hn : 0 < n)
    (stored : v (pins F).src = Stack.encode (frame (binary (accumulatorBits precision n))))
    (tally : v F.Q = Stack.encode (List.replicate n (0:Glyph))) (sep : F.Q.val ≠ 23)
    (small : |v (low F 187 (by decide))| ≤ 1/4)
    (err : |(2:ℝ)^(accumulatorBits precision n) * v (low F 187 (by decide)) - bitCode w| <
      codeTolerance n)
    (accept : v (low F 21 (by decide)) = 0) (left : v (low F 22 (by decide)) = 0)
    (target : v (low F 24 (by decide)) = 0) (pulse : v (low F 205 (by decide)) = 0) :
    let k := accumulatorBits precision n
    let X := fun j => (Groups.run (rows F m))^[j] v
    ∃ t ≤ limit k, let endAt := t+1+elapsed k n
      (∀ j < endAt, Good v F (X j)) ∧
      completed v F m hm w (X endAt) ∧
      (∀ j b, (List.ofFn w).reverse[j]? = some b →
        let y := X (firstRead (t+1) k n+3*j+2)
        y (idx F (.pc (.update b))) = 1 ∧ y (idx F .bit) = bitValue b) ∧
      endAt ≤ 3*k + 2*(k.log2+1) + 4*n + 6 := by
  intro k X
  obtain ⟨t,ht,init⟩ := via_tapes v F unit bounded blank m k n stored tally
  obtain ⟨⟨last,inside⟩,bits⟩ :=
    decode v F unit bounded hm w hn (bits_pos precision n hn) small err init
  let r := Stack.encode ((List.ofFn w).map (symbol hm))
  have hr : |r| ≤ 1 := by
    unfold r
    rw [abs_of_nonneg (Stack.encode_bounds _).1]
    exact (Stack.encode_bounds _).2.trans ((Stack.cap_lt_half m).le.trans (by norm_num))
  have keep (l : Fin p) (hl : External F l) : screen v F (endState r) l = v l :=
    unchanged v F _ _ (hl.imp_right fun h => by omega)
  have smallEnd : ScaleBounds.Bounded 1 (screen v F (endState r)) := by
    have safe : Safe (endState r) := by simpa [Safe,endState] using hr
    simpa using screen_box v F (R:=1) le_rfl (by simpa using bounded) safe (by simp [endState])
  refine ⟨t,ht,?_,?_,?_,?_⟩
  · intro j hj
    unfold X
    rw [rows_step]
    exact inside j hj
  · unfold X
    rw [rows_step,last]
    exact ⟨smallEnd,keep,(keep _ (six F)).trans unit,
      (keep _ (all_low F 21 (by decide) (by decide))).trans accept,
      (keep _ (all_low F 22 (by decide) (by decide))).trans left,
      set_key F v (cells (endState r)) .right,
      (keep _ (all_low F 24 (by decide) (by decide))).trans target,
      (keep _ (all_low F 205 (by decide) (by decide))).trans pulse,
      keep _ (accumulator F),keep _ (exponent_external F),keep _ (.inl ⟨F.before,sep⟩),
      end_bank v F r blank⟩
  · intro j b h
    dsimp only [X]
    rw [rows_step]
    exact bits j b h
  · unfold limit at ht
    unfold elapsed
    omega

/-- C+9 is read after the last F.5 update. A separate old-control test
chooses the caller's handoff instruction exactly on the first .exit
input. Neither selector uses the proposed pulse at 205. -/
def enable : Fin p :=
  ⟨F.B+2+F.a+9,by have := F.high; have := F.fit; have := F.width; omega⟩

theorem enable_external : External F (enable F) := by
  have := F.budget
  have := F.high
  exact .inl (by change F.B+2+F.a+9 < F.U ∧ F.B+2+F.a+9 ≠ 23; omega)

def route (m : ℕ) (prior handoff : Block p) : Block p :=
  fork (pins F).one (enable F) 1 prior
    (fork (pins F).one (idx F (.pc .exit)) 1 (decoder F m) handoff)

theorem route_old (m : ℕ) (prior handoff : Block p) (unit : v (pins F).one = 1)
    (box : ScaleBounds.Bounded 1 v) (off : v (enable F) = 0) :
    act (route F m prior handoff) v = act prior v := by
  have bd : ScaleBounds.Bounded ((1:ℚ):ℝ) v := by simpa using box
  rw [route,fork_eval _ le_rfl bd unit (Or.inl off),if_neg (by simp [off])]

include unit in
theorem route_until (m T : ℕ) (prior handoff : Block p) (on : v (enable F) = 1)
    (live : ∀ j < T, Good v F ((Groups.run (rows F m))^[j] v)) (j : ℕ) (hj : j ≤ T) :
    (act (route F m prior handoff))^[j] v = (Groups.run (rows F m))^[j] v := by
  induction j with
  | zero => simp only [Function.iterate_zero_apply]
  | succ j ih =>
    let x := (Groups.run (rows F m))^[j] v
    obtain ⟨box,old,hold⟩ := live j hj
    have bd : ScaleBounds.Bounded ((1:ℚ):ℝ) x := by simpa using box
    have u := (hold _ (six F)).trans unit
    have e := (hold _ (enable_external F)).trans on
    rw [Function.iterate_succ_apply',ih (by omega),Function.iterate_succ_apply']
    rw [route,fork_eval _ le_rfl bd u (Or.inr e),if_pos e,
      fork_eval _ le_rfl bd u (Or.inl old),if_neg (by simp [x,old])]
    rfl

theorem route_exit (m : ℕ) (hm : 2 ≤ m) (w : Fin n → Bool) (prior handoff : Block p)
    (on : v (enable F) = 1) {z : Vec p} (done : completed v F m hm w z) :
    act (route F m prior handoff) z = act handoff z := by
  obtain ⟨box,hold,u,_,_,_,_,_,_,_,_,flag⟩ := done
  have bd : ScaleBounds.Bounded ((1:ℚ):ℝ) z := by simpa using box
  have e := (hold _ (enable_external F)).trans on
  have old : z (idx F (.pc .exit)) = 1 := (flag 11 (by decide)).trans (if_pos rfl)
  rw [route,fork_eval _ le_rfl bd u (Or.inr e),if_pos e,
    fork_eval _ le_rfl bd u (Or.inr old),if_pos old]

/-- Interface to the existing logical F.9 consumer. The actual installed
commit and any finite-precision error analysis belong to the caller. -/
theorem to_handoff (hm : 2 ≤ m) (w : Fin n → Bool) {z : Vec p}
    (done : completed v F m hm w z) {q a b : ℕ} (M : Coconut.Machine.Program q m)
    (A : Finset (Fin q)) (q0 : Fin q) (work : Fin a → ℝ) (heads : Fin b → ℕ) :
    let d : Registers := ⟨z (idx F .rem),z (idx F .bit),
      z (low F 23 (by decide)),z (low F 22 (by decide))⟩
    let s := DecodedMachineHandoff.loaderExit (q := q) d work heads (z (pins F).one)
    let clean := DecodedMachineHandoff.pass M A q0 s
    let enter := DecodedMachineHandoff.pass M A q0 clean.2
    clean.1 = false ∧ enter.1 = false ∧
    enter.2 = ⟨Coconut.Machine.encodeConfig ⟨q0,[],(List.ofFn w).map (symbol hm)⟩,
      .idle,DecodedMachineHandoff.accepted A q0,fun _ => 0,fun _ => 0,1,1⟩ := by
  intro d s clean enter
  obtain ⟨_,_,u,_,l,r,_⟩ := done
  obtain ⟨first,second,out⟩ := DecodedMachineHandoff.enter_spec M A q0 work heads
    (z (pins F).one) d [] ((List.ofFn w).map (symbol hm)) l r
  exact ⟨congrArg Prod.fst first,second,out.trans (by rw [u])⟩

end
end Coconut.F6PhysicalDecodeEntry.CounterTape

/-! The F.9 handoff is the last branch of the same decoder selector.
The reserved target blocks are included even in the history predicate.
The stored hidden row and the proposal at the last FFN have distinct scales. -/
namespace Coconut.F6PhysicalDecodeEntry.CounterTape
noncomputable section
open FiniteCircuit
open C7R9Tap (base)
open C7R9Network (HighRow stored)
open C7DeployedLayout (Fits push History targetAt entrySlot)
open C7SameNetworkBoot (readerWidth)
open G2TerminalTransport (exitSlot proposed feedbackZ commit Silent QuietPair)
open G2TargetPrefix (frontRows fullRows Before)
open G2DeployedParameters (LowIdle)
open ScaleBounds (Bounded)
open RobustCodeStackDecode (symbol)
open F4ReciprocalBitStream
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (accumulatorBits)
open BaseFourCodeInit (codeTolerance bitCode)
set_option maxRecDepth 8500
set_option maxHeartbeats 1400000
set_option quotPrecheck false

section
variable {w : ℕ} (F : Plan w)

/-- Homogeneous commit request. The old exit bit selects this group,
but is itself cleared. The stack is copied without inspecting its digits. -/
def request : Block w := ⟨0, {
  A := fun i => if i.val = 23 then basis i
    else if i.val = 0 ∨ i.val = 6 ∨ i.val = 205 then basis (pins F).one else 0
  C := 0
  D := 0
}⟩

def packet (r : ℝ) : Vec w := fun i =>
  if i.val = 23 then r else if i.val = 0 ∨ i.val = 6 ∨ i.val = 205 then 1 else 0

theorem request_eval (x : Vec w) (u : x (pins F).one = 1) :
    act (request F) x = packet (x (idx F .right)) := by
  funext i
  change dot ((request F).2.A i) x + dot (0 : Fin 0 → ℚ) _ = _
  erw [dot_zero,add_zero]
  by_cases h : i.val = 23
  · have eq : i = idx F .right := Fin.ext h
    simp only [request,packet,if_pos h,dot_basis]
    exact congrArg x eq
  · simp only [request,packet,if_neg h]
    split <;> simp [u]

variable {m n : ℕ} {x z : Vec w}

theorem request_selected (hm : 2 ≤ m) (raw : Fin n → Bool) (prior : Block w)
    (on : x (enable F) = 1) (done : completed x F m hm raw z) :
    act (route F m prior (request F)) z =
      packet (Stack.encode ((List.ofFn raw).map (symbol hm))) := by
  rw [route_exit x F m hm raw prior (request F) on done,request_eval F z done.2.2.1]
  exact congrArg packet done.2.2.2.2.2.1

end

section
open C7DeployedLayout (callerAt push_image push_off move_fixed)
open G2TerminalTransport (marker marker_off)
variable {d p : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)

/-- A nonempty exit has exactly one additional possible support coordinate
compared with the existing empty-input marker. -/
def loadImage (L : NoPELayout.Layout p) (r : ℝ) : Vec p := fun i =>
  if i = entrySlot L 23 then r else marker L i

def embedRow (x : Vec (base d)) := push (C7DeployedLayout.move fit) (stored d x 0)

theorem packet_image (r : ℝ) : embedRow fit (packet r) = loadImage L r := by
  have read (j : Fin (base d)) :
      embedRow fit (packet r) (callerAt fit j) = packet r j :=
    (push_image ..).trans (C7R9Network.lower (packet r) 0 j)
  let a := C7R9ReadyLayout.fixedSlot d 23
  have ma : callerAt fit a = entrySlot L 23 := Fin.ext (move_fixed fit 23)
  funext i
  rw [loadImage]
  split
  · rename_i h
    rw [h,←ma,read]
    rfl
  · rename_i h
    rw [←G2TerminalTransport.flare_image fit]
    by_cases inside : ∃ j, C7DeployedLayout.move fit j = i
    · obtain ⟨j,rfl⟩ := inside
      unfold embedRow
      rw [push_image,push_image]
      revert h
      refine Fin.addCases (m:=base d) (n:=C7R9FullLayout.extra d) ?_ ?_ j
      · intro k no
        have ne : k.val ≠ 23 := by
          intro he
          have eq : k = a := Fin.ext he
          exact no (eq ▸ ma)
        refine (C7R9Network.lower (packet r) 0 k).trans
          (Eq.trans ?_ (C7R9Network.lower (G2TerminalTransport.flare d) 0 k).symm)
        rw [packet,if_neg ne]
        rfl
      · intro k _
        rw [C7R9Network.no_scratch,C7R9Network.no_scratch,Fin.append_right,Fin.append_right]
    · unfold embedRow
      rw [push_off _ _ _ inside,push_off _ _ _ inside]

/-- Actual physical projections consumed by the deployed A.7 layout.
A global bound also covers every work coordinate outside the narrow image. -/
def exitPorts (L : NoPELayout.Layout p) (v : Vec p) (c r : ℝ) : Prop :=
  v (Initialization.slot L.base 0) = c ∧
  v (entrySlot L 22) = 0 ∧ v (entrySlot L 23) = c*r ∧
  (∀ i, v (targetAt L i) = 0) ∧ v (exitSlot L) = c ∧
  v (entrySlot L 6) = c ∧ (∀ i, |v i| ≤ c) ∧ v (entrySlot L 21) = 0 ∧
  ∀ i, i ≠ Initialization.slot L.base 0 → i ≠ entrySlot L 6 →
    i ≠ entrySlot L 23 → i ≠ exitSlot L → v i = 0

theorem projection {m : ℕ} (word : List (Fin m)) {c : ℝ} (pos : 0 < c) :
    exitPorts L (c • loadImage L (Stack.encode word)) c (Stack.encode word) := by
  have scale (i : Fin p) (h : i ≠ entrySlot L 23) :
      (c • loadImage L (Stack.encode word)) i = c * marker L i := by
    simp only [Pi.smul_apply,smul_eq_mul,loadImage,if_neg h]
  have test (i : Fin 24) (ne : i.val ≠ 23) : entrySlot L i ≠ entrySlot L 23 :=
    fun eq => ne (congrArg Fin.val eq)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [scale (Initialization.slot L.base 0) (test 0 (by decide)),G2TerminalTransport.marker_carrier,mul_one]
  · rw [scale _ (test 22 (by decide)),G2TerminalTransport.marker_left,mul_zero]
  · simp [loadImage]
  · intro j
    have ne : targetAt L j ≠ entrySlot L 23 := fun eq => by
      have : 24+j.val = 23 := congrArg Fin.val eq
      omega
    rw [scale _ ne,G2TerminalTransport.marker_target,mul_zero]
  · rw [scale _ (G2TerminalTransport.exit_ne_entry L _),G2TerminalTransport.marker_exit,mul_one]
  · rw [scale _ (test 6 (by decide)),G2TerminalTransport.marker_flag,mul_one]
  · intro i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos pos]
    apply mul_le_of_le_one_right pos.le
    unfold loadImage
    split
    · rw [abs_of_nonneg (Stack.encode_bounds word).1]
      exact (Stack.encode_bounds word).2.trans ((Stack.cap_lt_half m).le.trans (by norm_num))
    · exact G2TerminalTransport.marker_bounded L i
  · rw [scale _ (test 21 (by decide)),G2TerminalTransport.marker_accept,mul_zero]
  · intro i h0 h6 h23 he
    rw [scale i h23,marker_off L i h0 h6 he,mul_zero]
end

section
variable {p d r s n m : ℕ} {L : NoPELayout.Layout p}
  (F : Plan (base d)) (H : ℕ) (fit : Fits d L) (M : C7R9Network.Program d r s)
  (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n → Bool)
  {x y : Vec (base d)}
local notation "g" => commit fit M
local notation "gs" => frontRows H fit M
local notation "go" => C7DeployedLayout.run L (fullRows H fit M) eps K hp fs seed raw
local notation "loop" => feedbackZ L gs g eps K hp fs seed raw

/-- The selector is tested on *inputs* of groups. It can clear every
selector on the request, including the successor and decoder enables. -/
def Wired (m : ℕ) (prior : Block (base d)) (x : Vec (base d)) : Prop :=
  ∀ y, C7R9Network.Live d y → LowIdle d y → (∀ i, External F i → y i = x i) →
    Groups.run M.next y = act (route F m prior (request F)) y

/-- The same prefix, with H reserved groups already present at prefill. -/
def reached (j : ℕ) (v : Vec (base d)) : Prop :=
  ∃ a : ℝ, 0 < a ∧ (go j).hidden = a • pair (embedRow fit v)

local notation "reachedAt" => reached H fit M eps K hp fs seed raw

theorem still_live (tail : F.tail ≤ readerWidth d)
    (live : C7R9Network.Live d x) (idle : LowIdle d x) (box : Bounded 1 y)
    (hold : ∀ i, External F i → y i = x i) : C7R9Network.Live d y ∧ LowIdle d y := by
  have hi : 205 < F.U := by have := F.budget; have := F.high; omega
  have lower (i : Fin (base d)) (small : i.val < F.U) (ne : i.val ≠ 23) : y i = x i :=
    hold _ (.inl ⟨small,ne⟩)
  have pc (i) : y (C7R9ReadyLayout.control d i) = x (C7R9ReadyLayout.control d i) :=
    lower _ (by change 25+i.val < F.U; omega) (by change 25+i.val ≠ 23; omega)
  have front (i : Fin 17) : y (Initialization.slot (C7SameNetworkBoot.layout d).base i) =
      x (Initialization.slot (C7SameNetworkBoot.layout d).base i) :=
    lower _ (by change i.val < F.U; omega) (by change i.val ≠ 23; omega)
  refine ⟨⟨⟨fun i h => (lower i (by omega) (by omega)).trans (live.ready.1 i h),?_⟩,
    (front _).trans live.idle,?_,box,?_⟩,fun i h u => (front i).trans (idle i h u)⟩
  · rw [front,front,live.ready.2]
  · simpa only [C7R9Tap.enabled,dot_add,dot_basis,pc] using live.pc
  · intro i
    apply Eq.trans _ (live.clear i)
    apply hold
    right
    change F.U+32 ≤ readerWidth d + i.val
    have := F.fit
    omega

theorem deployed_pass (hk : 0 < K) (high : HighRow M) (j : ℕ)
    (at_x : reachedAt j x) (live : C7R9Network.Live d x) (idle : LowIdle d x)
    (step : Groups.run M.next x = y) :
    reachedAt (j+1) y ∧ ∃ a : ℝ, 0 < a ∧ proposed (g).A (loop j) = a • embedRow fit y := by
  have q := C7DeployedLayout.quiet_stored d x 0 live.ready live.idle
  obtain ⟨ready,zero⟩ := C7DeployedLayout.idle fit (stored d x 0) q.1 q.2
  have law : Groups.run (C7R9Network.rows M) (stored d x 0) = stored d y 0 := by
    rw [←step]
    exact C7R9Join.active _ _ _ _ _ _ _ _ live.pc (by simpa using live.box) (high x live.clear)
  have act : Groups.run (fullRows H fit M) (embedRow fit x) = embedRow fit y := by
    rw [G2TargetPrefix.full_run,embedRow,embedRow,G2DeployedParameters.rows_idle fit M _
      ((G2DeployedParameters.low_stored_iff d x 0).mpr idle)]
    exact congrArg (push (C7DeployedLayout.move fit)) law
  have hidden := C7DeployedLayout.physical_step L (fullRows H fit M) eps K hp fs seed raw hk
    j _ at_x ready zero
  rw [act] at hidden
  unfold reached C7DeployedLayout.run at at_x
  rw [G2TargetPrefix.full_network] at at_x
  have out := G2TerminalTransport.feedback_value L gs g eps K hp fs seed raw hk
    (G2TerminalTransport.commit_D fit M) j _ at_x ready zero
  rw [show gs ++ [g] = fullRows H fit M from rfl,act] at out
  exact ⟨hidden,out⟩

theorem dormant (live : C7R9Network.Live d y) (u : y (pins F).one = 1)
    (accept : y (low F 21 (by decide)) = 0) (target : y (low F 24 (by decide)) = 0)
    (off : y (low F 205 (by decide)) = 0) :
    Silent L (embedRow fit y) ∧ embedRow fit y (exitSlot L) = 0 := by
  have car := live.ready.2.symm.trans u
  exact ⟨G2TerminalTransport.silent_stored fit y 0 (by rw [car]; norm_num) accept target,
    (G2TerminalTransport.exit_stored fit y 0).trans off⟩

theorem protected_pass (hk : 0 < K) {j : ℕ}
    (at_y : reachedAt (j+1) y) (live : C7R9Network.Live d y)
    (quiet : Silent L (embedRow fit y) ∧ embedRow fit y (exitSlot L) = 0)
    (out : ∃ a : ℝ, 0 < a ∧ proposed (g).A (loop j) = a • embedRow fit y) :
    QuietPair L (g).A (loop j) ∧ G2TargetPrefix.Bound fit (go (j+1)).hidden := by
  obtain ⟨c,pos,eq⟩ := out
  obtain ⟨a,ha,hidden⟩ := at_y
  have q := C7DeployedLayout.quiet_stored d y 0 live.ready live.idle
  have rd := (C7DeployedLayout.idle fit (stored d y 0) q.1 q.2).1
  refine ⟨⟨?_,G2TerminalTransport.feedback_paired _ _ _ _ _ _ _ _ _ hk j⟩,
    ⟨G2TerminalTransport.initialized_scale L ha hidden rd quiet.1,?_⟩,?_⟩
  · rw [eq]
    exact ⟨G2TerminalTransport.silent_scale c pos.le quiet.1,by rw [Pi.smul_apply,quiet.2,smul_zero]⟩
  · rw [hidden,Pi.smul_apply,pair_inl,quiet.2,smul_zero]
  · intro i hi
    change (go (j+1)).hidden (.inl i) = 0
    rw [hidden,Pi.smul_apply,pair_inl]
    exact (congrArg (fun z : ℝ => a • z) (G2TargetPrefix.free_push fit (stored d y 0) i hi)).trans
      (smul_zero a)

local notation "preAt" => Before H fit M eps K hp fs seed raw
local notation "walk" => (fun i => (Groups.run (rows F m))^[i] x)

theorem trace_to_exit {j T : ℕ} (prior : Block (base d)) (hk : 0 < K) (high : HighRow M)
    (tail : F.tail ≤ readerWidth d) (wire : Wired F M m prior x)
    (here : reachedAt j x) (live : C7R9Network.Live d x) (idle : LowIdle d x)
    (unit : x (pins F).one = 1) (on : x (enable F) = 1)
    (accept : x (low F 21 (by decide)) = 0) (target : x (low F 24 (by decide)) = 0)
    (pulse : x (low F 205 (by decide)) = 0)
    (early : ∀ i < T, Good x F (walk i))
    (last : Bounded 1 (walk T) ∧ ∀ l, External F l → walk T l = x l) :
    (∀ i ≤ T, reachedAt (j+i) (walk i)) ∧
    (∀ i < T, QuietPair L (g).A (loop (j+i))) ∧
    (preAt j → preAt (j+T)) := by
  have whole (i) (hi : i ≤ T) :
      C7R9Network.Live d (walk i) ∧ LowIdle d (walk i) ∧ ∀ l, External F l → walk i l = x l := by
    have st : Bounded 1 (walk i) ∧ ∀ l, External F l → walk i l = x l := by
      rcases hi.eq_or_lt with rfl | lt
      · exact last
      · exact ⟨(early i lt).1,(early i lt).2.2⟩
    obtain ⟨lv,clk⟩ := still_live F tail live idle st.1 st.2
    exact ⟨lv,clk,st.2⟩
  have next (i) (hi : i < T) (at_i : reachedAt (j+i) (walk i)) :
      reachedAt (j+i+1) (walk (i+1)) ∧ QuietPair L (g).A (loop (j+i)) ∧
        G2TargetPrefix.Bound fit (go (j+i+1)).hidden := by
    obtain ⟨lv,clk,keep⟩ := whole i hi.le
    have law := route_until x F unit m T prior (request F) on early
    have row : Groups.run M.next (walk i) = walk (i+1) := by
      refine (wire _ lv clk keep).trans ?_
      dsimp only
      rw [←law i hi.le,←law (i+1) hi,Function.iterate_succ_apply']
    obtain ⟨step,out⟩ := deployed_pass H fit M eps K hp fs seed raw hk high _ at_i lv clk row
    obtain ⟨new,_,held⟩ := whole (i+1) hi
    have quiet := dormant F fit new ((held _ (six F)).trans unit)
      ((held _ (all_low F 21 (by decide) (by decide))).trans accept)
      ((held _ (all_low F 24 (by decide) (by decide))).trans target)
      ((held _ (all_low F 205 (by decide) (by decide))).trans pulse)
    exact ⟨step,protected_pass H fit M eps K hp fs seed raw hk step new quiet out⟩
  have states (i) (hi : i ≤ T) : reachedAt (j+i) (walk i) := by
    induction i with
    | zero => exact here
    | succ i ih => exact (next i hi (ih (by omega))).1
  refine ⟨states,fun i h => (next i h (states i h.le)).2.1,?_⟩
  intro past
  refine ⟨hk,past.history,past.prompt,?_,?_⟩
  · intro t ht
    rcases lt_or_ge t j with h | h
    · exact past.feedback t h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (next i (by omega) (states i (by omega))).2.1
  · intro t ht
    rcases le_or_gt t j with h | h
    · exact past.state t h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ t by omega)
    rw [show j+1+i = j+i+1 by omega]
    exact (next i (by omega) (states i (by omega))).2.2

/-- The feedback at j+T uses the old exit control. Its proposal carries
the original word. In the reference loader the corresponding stored
hidden row is j+T+1, with its own positive scale. -/
def Fires (hm : 2 ≤ m) (k : ℕ) : Prop :=
  let r := Stack.encode ((List.ofFn raw).map (symbol hm))
  (∃ v, loop k = pair v) ∧
  (∃ c : ℝ, 0 < c ∧ proposed (g).A (loop k) = c • loadImage L r ∧
    exitPorts L (proposed (g).A (loop k)) c r) ∧
  (∃ b : ℝ, 0 < b ∧ (go (k+1)).hidden = b • pair (loadImage L r))

theorem commit_request {j : ℕ} (hm : 2 ≤ m) (prior : Block (base d))
    (hk : 0 < K) (high : HighRow M) (tail : F.tail ≤ readerWidth d)
    (wire : Wired F M m prior x)
    (live : C7R9Network.Live d x) (idle : LowIdle d x) (on : x (enable F) = 1)
    (here : reachedAt j y) (done : completed x F m hm raw y) :
    Fires H fit M eps K hp fs seed raw hm j := by
  obtain ⟨lv,clk⟩ := still_live F tail live idle done.1 done.2.1
  have step := (wire _ lv clk done.2.1).trans (request_selected F hm raw prior on done)
  obtain ⟨⟨b,hb,hidden⟩,c,hc,act⟩ :=
    deployed_pass H fit M eps K hp fs seed raw hk high _ here lv clk step
  rw [packet_image fit] at hidden act
  exact ⟨G2TerminalTransport.feedback_paired _ _ _ _ _ _ _ _ _ hk j,
    ⟨c,hc,act,by rw [act]; exact projection _ hc⟩,b,hb,hidden⟩

/-- Interface for the caller at the actual last F.5 row. The law Wired
only fixes how the existing selector dispatches one group. A protected
history before j extends to the input of the selected handoff. -/
theorem after_arrival {j : ℕ} (precision : ℕ) (hm : 2 ≤ m) (hn : 0 < n)
    (prior : Block (base d)) (hk : 0 < K) (high : HighRow M) (tail : F.tail ≤ readerWidth d)
    (wire : Wired F M m prior x) (here : reachedAt j x)
    (live : C7R9Network.Live d x) (idle : LowIdle d x)
    (unit : x (pins F).one = 1) (on : x (enable F) = 1) (blank : Unused F x)
    (record : x (pins F).src = Stack.encode (frame (binary (accumulatorBits precision n))))
    (tally : x F.Q = Stack.encode (List.replicate n (0:Glyph))) (sep : F.Q.val ≠ 23)
    (small : |x (low F 187 (by decide))| ≤ 1/4)
    (err : |(2:ℝ)^(accumulatorBits precision n) * x (low F 187 (by decide)) - bitCode raw| <
      codeTolerance n)
    (accept : x (low F 21 (by decide)) = 0) (left : x (low F 22 (by decide)) = 0)
    (target : x (low F 24 (by decide)) = 0) (pulse : x (low F 205 (by decide)) = 0) :
    let k := accumulatorBits precision n
    ∃ t ≤ limit k, let T := t+1+elapsed k n
      T+1 ≤ 3*k+2*(k.log2+1)+4*n+7 ∧
      (∀ i ≤ T, reachedAt (j+i) (walk i)) ∧
      (∀ i < T, QuietPair L (g).A (loop (j+i))) ∧
      completed x F m hm raw (walk T) ∧
      History L (fullRows H fit M) eps K hp fs seed raw ∧
      (preAt j → preAt (j+T)) ∧ Fires H fit M eps K hp fs seed raw hm (j+T) := by
  intro k
  obtain ⟨t,budget,early,done,_,time⟩ :=
    run_spec x F unit live.box blank precision hm raw hn record tally sep small err accept left target pulse
  obtain ⟨states,quiet,past⟩ := trace_to_exit F H fit M eps K hp fs seed raw prior hk high tail wire
    here live idle unit on accept target pulse early ⟨done.1,done.2.1⟩
  exact ⟨t,budget,Nat.succ_le_succ time,states,quiet,done,C7DeployedLayout.history _ _ _ _ _ _ _ _,
    past,commit_request F H fit M eps K hp fs seed raw hm prior hk high tail wire live idle on
      (states _ le_rfl) done⟩

end

section
open C7DeployedLayout (network)
open G2TerminalTransport (native_feedback prompt_rows alphabet)
open NoPEExactPathBridge
open T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed

variable {p d r s H j m : ℕ} {L : NoPELayout.Layout p}
    {fit : Fits d L} {M : C7R9Network.Program d r s}
    {eps K : ℚ} {hp : 0 < eps} {fs : List (List Bool)} (raw : List Bool)
local notation "gs" => frontRows H fit M
local notation "g" => commit fit M
local notation "front" => network L gs eps K hp fs
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "bs" => (front ++ [last])
local notation "midAt" => (fun i => terminalMid last front
    (stateAt (alphabet L) bs raw i).caches (stream (alphabet L) bs raw i))

/-- Absolute input position of the first old-control request, including
BOS and EOS. The proposed right stack is in input order, even when the
last decoded digit was zero. -/
theorem at_terminal {hm : 2 ≤ m}
    (before : Before H fit M eps K hp fs 0 raw.get j)
    (exit : Fires H fit M eps K hp fs 0 raw.get hm j) :
    let i := raw.length+2+j
    (∀ a < i, QuietPair L (g).A (midAt a)) ∧
    (∀ a ≤ i, G2TargetPrefix.ClearAt fit
      (G2TargetPrefix.inlet L (G2TargetPrefix.ordinaryRows H fit M) g eps K hp fs raw a)) ∧
    (∃ v, midAt i = pair v) ∧
    ∃ c : ℝ, 0 < c ∧ exitPorts L (proposed (g).A (midAt i)) c
      (Stack.encode (raw.map (symbol hm))) ∧ proposed (g).A (midAt i) (exitSlot L) ≠ 0 := by
  obtain ⟨past,clear⟩ := before.absolute raw
  refine ⟨past,clear,?_⟩
  dsimp only
  rw [native_feedback L gs g eps K hp fs (alphabet L) raw (prompt_rows L raw) j]
  obtain ⟨paired,⟨c,pos,_,fields⟩,_⟩ := exit
  rw [List.ofFn_get] at fields
  exact ⟨paired,c,pos,fields,ne_of_eq_of_ne fields.2.2.2.2.1 pos.ne'⟩
end

end
end Coconut.F6PhysicalDecodeEntry.CounterTape

/-! Legal feedback intervals for the post-publication carrier estimate.
The endpoint is the input of the commit, so it is included in the bound. -/
namespace Coconut.F6PhysicalDecodeEntry.CounterTape
noncomputable section
open C7R9Tap (base)
open C7R9Network (stored HighRow)
open C7DeployedLayout (Fits push_image push_off History)
open C7SameNetworkBoot (readerWidth)
open G2TerminalTransport (commit proposed QuietPair feedbackZ)
open G2TargetPrefix (frontRows fullRows)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open ScaleBounds (Bounded)
open DecodePrecisionSchedule (accumulatorBits)
open F4ReciprocalBitStream
open ConstantParserPrefixCost (binary)
open BaseFourCodeInit (codeTolerance bitCode)
open RobustCodeStackDecode (symbol)
set_option maxRecDepth 8500
set_option maxHeartbeats 1400000
set_option quotPrecheck false

variable {p d r s n m : ℕ} {L : NoPELayout.Layout p}
  (F : Plan (base d)) (H : ℕ) (fit : Fits d L) (M : C7R9Network.Program d r s)
  (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n → Bool)
  {x y : Vec (base d)}

local notation "walk" => (fun i => (Groups.run (rows F m))^[i] x)
local notation "unitIndex" => Initialization.slot (C7SameNetworkBoot.layout d).base 0

theorem embed_unit : embedRow fit x (Initialization.slot L.base 0) = x unitIndex := by
  rw [←G2TerminalTransport.moved_carrier fit]
  exact (push_image ..).trans (C7R9Network.lower x 0 _)

theorem embed_bound {B : ℝ} (hb : 1 ≤ B) (box : Bounded 1 x) :
    Bounded B (embedRow fit x) := by
  intro i
  unfold embedRow
  by_cases inside : ∃ j, C7DeployedLayout.move fit j = i
  · obtain ⟨j,rfl⟩ := inside
    rw [push_image]
    refine Fin.addCases (m:=base d) (n:=C7R9FullLayout.extra d) ?_ ?_ j
    · intro k
      exact (congrArg abs (C7R9Network.lower x 0 k)).le.trans ((box k).trans hb)
    · intro k
      rw [C7R9Network.no_scratch,Fin.append_right]
      exact (abs_zero.le.trans (zero_le_one.trans hb))
  · rw [push_off _ _ _ inside,abs_zero]
    exact zero_le_one.trans hb


/- This is a logical law for one idle input, without any hypotheses
on the history, the exit time or the values of the output ports.
A replacement of WAIT has to prove it for its own physical groups. -/
variable {R : ℕ} (front : List (Groups.Group p R)) (last : Groups.Group p R)
local notation "full" => (front ++ [last])
local notation "state" => C7DeployedLayout.run L full eps K hp fs seed raw
local notation "mid" => feedbackZ L front last eps K hp fs seed raw
local notation "dom" => Legal L front last eps K hp fs seed raw

def CallsNext (x : Vec (base d)) : Prop :=
  ∀ y, C7R9Network.Live d y → LowIdle d y → (∀ l, External F l → y l = x l) →
    Groups.run full (embedRow fit y) = embedRow fit (Groups.run M.next y)

theorem reserved_calls (high : HighRow M) :
    CallsNext F fit M (frontRows H fit M) (commit fit M) x := by
  intro v live idle _
  have act : Groups.run (C7R9Network.rows M) (stored d v 0) =
      stored d (Groups.run M.next v) 0 :=
    C7R9Join.active _ _ _ _ _ _ _ _ live.pc (by simpa using live.box) (high v live.clear)
  change Groups.run (fullRows H fit M) _ = _
  rw [G2TargetPrefix.full_run,embedRow,embedRow,G2DeployedParameters.rows_idle fit M _
    ((G2DeployedParameters.low_stored_iff d v 0).mpr idle)]
  exact congrArg (C7DeployedLayout.push (C7DeployedLayout.move fit)) act

def current (j : ℕ) (v : Vec (base d)) : Prop :=
  ∃ a : ℝ, 0 < a ∧ (state j).hidden = a • pair (embedRow fit v)

local notation "atRow" => current fit eps K hp fs seed raw front last

theorem legal_pass {j : ℕ} {B : ℝ} (hb : 1 ≤ B) (hk : 0 < K) (linear : last.D = 0)
    (at_x : atRow j x) (live : C7R9Network.Live d x) (input : x unitIndex = 1)
    (law : Groups.run full (embedRow fit x) = embedRow fit y) (output : y unitIndex = 1) :
    dom B j ∧ atRow (j+1) y ∧
    ∃ a : ℝ, 0 < a ∧ proposed last.A (mid j) = a • embedRow fit y := by
  have q := C7DeployedLayout.quiet_stored d x 0 live.ready live.idle
  obtain ⟨ready,off⟩ := C7DeployedLayout.idle fit (stored d x 0) q.1 q.2
  have hidden := C7DeployedLayout.physical_step L full eps K hp fs seed raw hk j _ at_x ready off
  rw [law] at hidden
  unfold current C7DeployedLayout.run at at_x
  have split : C7DeployedLayout.network L full eps K hp fs =
      C7DeployedLayout.network L front eps K hp fs ++ [C7R3ReaderPrefix.compute L eps K hp last] := by
    simp only [C7DeployedLayout.network,C7R3ReaderPrefix.net,List.map_append,
      List.cons_append,List.map_cons,List.map_nil]
  rw [split] at at_x
  have out := G2TerminalTransport.feedback_value L front last eps K hp fs seed raw hk linear j _
    at_x ready off
  rw [law] at out
  obtain ⟨a,pos,eq⟩ := at_x
  refine ⟨G2ExitCarrierBound.idle_legal L front last eps K hp fs seed raw pos eq
    ((embed_unit fit).trans input) ready (embed_bound fit hb live.box) off ?_,hidden,out⟩
  rw [law]
  exact (embed_unit fit).trans output


section
open ReferenceLoaderCost (Timing Event closingEvents decoderRounds decoderPasses)

/-- The exponent conversion and the launch consume t+1 rows. Offset
increments start immediately after reset. The first READ alone needs
the preceding load of the residual. Release clears the private decoder,
and the install row also clears the outer loader. -/
def finishTiming (c : Timing n) (t : ℕ) : Timing n :=
  { c with
    rescaleControl := t+1
    offsetControl := 0
    decodeControl := fun a => if a.val = 0 then 1 else 0
    releaseDecoder := 1
    cleanup := 0 }

theorem bill_append (a b : List Event) :
    ReferenceLoaderCost.elapsed (a ++ b) =
      ReferenceLoaderCost.elapsed a + ReferenceLoaderCost.elapsed b := by
  simp [ReferenceLoaderCost.elapsed]

theorem round_passes (hn : 0 < n) (c : Timing n) (t : ℕ) :
    ReferenceLoaderCost.elapsed (decoderRounds (finishTiming c t)).flatten = 1+3*n := by
  cases n with
  | zero => omega
  | succ n =>
    let body : List Event := ⟨.decodeControl,0⟩ :: decoderPasses
    have cost : ∀ l, ReferenceLoaderCost.elapsed (List.replicate l body).flatten = 3*l := by
      intro l
      induction l with
      | zero => rfl
      | succ l ih =>
        rw [List.replicate_succ,List.flatten_cons,bill_append,ih,
          show ReferenceLoaderCost.elapsed body = 3 from rfl]
        omega
    have split : decoderRounds (finishTiming c t) =
        (⟨.decodeControl,1⟩ :: decoderPasses) :: List.replicate n body := by
      rw [decoderRounds,List.ofFn_succ]
      simp [finishTiming,body,List.ofFn_const]
    rw [split,List.flatten_cons,bill_append,cost,
      show ReferenceLoaderCost.elapsed (⟨.decodeControl,1⟩ :: decoderPasses) = 4 from rfl]
    omega

theorem closing_exact (hn : 0 < n) (c : Timing n) (t precision : ℕ) :
    ReferenceLoaderCost.elapsed (closingEvents precision (finishTiming c t)) =
      t+1+elapsed (accumulatorBits precision n) n+1 := by
  have copies (op : ReferenceLoaderCost.Operation) (i : ℕ) :
      ReferenceLoaderCost.elapsed (List.replicate i ⟨op,1⟩) = i := by
    simp [ReferenceLoaderCost.elapsed]
  simp only [closingEvents,if_neg hn.ne',bill_append,copies,round_passes hn c t]
  simp [ReferenceLoaderCost.elapsed,finishTiming,elapsed]
  omega

theorem positions_exact {n : ℕ} (j t k : ℕ) :
    let T := t+1+elapsed k n
    j+T = j+(t+1)+k+1+n+1+3*n+1 ∧
    j+T+1 = j+(k+4*n+2)+(t+3) ∧
    ∀ T₀ ≤ j, T₀+n ≤ j+T := by
  unfold elapsed
  dsimp only
  refine ⟨by omega,by omega,fun a h => by omega⟩

end

/-- The same number of actual passes witnesses the legal interval,
the first handoff within the suffix and the nonempty G.5 bill.
Only the logical single-row selection law depends on the WAIT table. -/
theorem legal_rows {j : ℕ} {B : ℝ} (hb : 1 ≤ B) (precision : ℕ)
    (hm : 2 ≤ m) (hn : 0 < n) (prior : Block (base d)) (hk : 0 < K)
    (linear : last.D = 0) (call : CallsNext F fit M front last x)
    (tail : F.tail ≤ readerWidth d) (wire : Wired F M m prior x)
    (here : atRow j x)
    (live : C7R9Network.Live d x) (idle : LowIdle d x)
    (unit : x (pins F).one = 1) (on : x (enable F) = 1) (blank : Unused F x)
    (record : x (pins F).src = Stack.encode (frame (binary (accumulatorBits precision n))))
    (tally : x F.Q = Stack.encode (List.replicate n (0:Glyph))) (sep : F.Q.val ≠ 23)
    (small : |x (low F 187 (by decide))| ≤ 1/4)
    (err : |(2:ℝ)^(accumulatorBits precision n) * x (low F 187 (by decide)) - bitCode raw| <
      codeTolerance n)
    (accept : x (low F 21 (by decide)) = 0) (left : x (low F 22 (by decide)) = 0)
    (target : x (low F 24 (by decide)) = 0) (pulse : x (low F 205 (by decide)) = 0) :
    let k := accumulatorBits precision n
    let r₀ := Stack.encode ((List.ofFn raw).map (symbol hm))
    ∃ t ≤ limit k, let T := t+1+elapsed k n
      (∀ i ≤ T, atRow (j+i) (walk i)) ∧
      (∀ i ≤ T, G2TargetPrefix.Bound fit (state (j+i)).hidden) ∧
      (∀ i < T, QuietPair L last.A (mid (j+i))) ∧
      completed x F m hm raw (walk T) ∧
      History L full eps K hp fs seed raw ∧
      (∀ l, j ≤ l → l ≤ j+T → dom B l) ∧
      (∀ T₀ ≤ j, T₀+n ≤ j+T ∧
        ((∀ l, T₀ ≤ l → l < j → dom B l) → ∀ l, T₀ ≤ l → l ≤ j+T → dom B l)) ∧
      (∀ c, ReferenceLoaderCost.elapsed (ReferenceLoaderCost.closingEvents precision
        (finishTiming (n:=n) c t)) = T+1) ∧
      j+T+1 = j+(k+4*n+2)+(t+3) ∧
      (∃ v, mid (j+T) = pair v) ∧
      (∃ a : ℝ, 0 < a ∧ proposed last.A (mid (j+T)) = a • loadImage L r₀ ∧
        exitPorts L (proposed last.A (mid (j+T))) a r₀) ∧
      (∃ b : ℝ, 0 < b ∧ (state (j+T+1)).hidden = b • pair (loadImage L r₀)) := by
  intro k r₀
  obtain ⟨t,budget,early,done,_,_⟩ :=
    run_spec x F unit live.box blank precision hm raw hn record tally sep small err accept left target pulse
  let T := t+1+elapsed k n
  have valid (i) (hi : i ≤ T) : C7R9Network.Live d (walk i) ∧ LowIdle d (walk i) ∧
      ∀ l, External F l → walk i l = x l := by
    have h : Bounded 1 (walk i) ∧ ∀ l, External F l → walk i l = x l := by
      rcases hi.eq_or_lt with rfl | lt
      · exact ⟨done.1,done.2.1⟩
      · exact ⟨(early i lt).1,(early i lt).2.2⟩
    obtain ⟨lv,clk⟩ := still_live F tail live idle h.1 h.2
    exact ⟨lv,clk,h.2⟩
  have one (i) (hi : i ≤ T) : walk i unitIndex = 1 :=
    ((valid i hi).2.2 _ (all_low F 0 (by decide) (by decide))).trans (live.ready.2.symm.trans unit)
  have select (i) (hi : i ≤ T) : Groups.run full (embedRow fit (walk i)) =
      embedRow fit (act (route F m prior (request F)) (walk i)) := by
    obtain ⟨lv,clk,keep⟩ := valid i hi
    rw [call _ lv clk keep,wire _ lv clk keep]
  have step (i) (hi : i < T) (at_i : atRow (j+i) (walk i)) :
      dom B (j+i) ∧ atRow (j+i+1) (walk (i+1)) ∧ QuietPair L last.A (mid (j+i)) := by
    have law := route_until x F unit m T prior (request F) on early
    have row : Groups.run full (embedRow fit (walk i)) = embedRow fit (walk (i+1)) := by
      refine (select i hi.le).trans (congrArg (embedRow fit) ?_)
      dsimp only
      rw [←law i hi.le,←law (i+1) hi,Function.iterate_succ_apply']
    obtain ⟨leg,now,c,pos,act⟩ := legal_pass fit eps K hp fs seed raw front last hb hk linear
      at_i (valid i hi.le).1 (one i hi.le) row (one _ hi)
    obtain ⟨new,_,held⟩ := valid (i+1) hi
    have quiet := dormant F fit new ((held _ (six F)).trans unit)
      ((held _ (all_low F 21 (by decide) (by decide))).trans accept)
      ((held _ (all_low F 24 (by decide) (by decide))).trans target)
      ((held _ (all_low F 205 (by decide) (by decide))).trans pulse)
    refine ⟨leg,now,?_,G2TerminalTransport.feedback_paired _ _ _ _ _ _ _ _ _ hk _⟩
    rw [act]
    exact ⟨G2TerminalTransport.silent_scale c pos.le quiet.1,by rw [Pi.smul_apply,quiet.2,smul_zero]⟩
  have states (i) (hi : i ≤ T) : atRow (j+i) (walk i) := by
    induction i with
    | zero => exact here
    | succ i ih => exact (step i hi (ih (by omega))).2.1
  have protectedRows (i) (hi : i ≤ T) : G2TargetPrefix.Bound fit (state (j+i)).hidden := by
    obtain ⟨lv,_,held⟩ := valid i hi
    have quiet := dormant F fit lv ((held _ (six F)).trans unit)
      ((held _ (all_low F 21 (by decide) (by decide))).trans accept)
      ((held _ (all_low F 24 (by decide) (by decide))).trans target)
      ((held _ (all_low F 205 (by decide) (by decide))).trans pulse)
    obtain ⟨a,pos,eq⟩ := states i hi
    have q := C7DeployedLayout.quiet_stored d _ 0 lv.ready lv.idle
    have rd := (C7DeployedLayout.idle fit _ q.1 q.2).1
    refine ⟨⟨G2TerminalTransport.initialized_scale L pos eq rd quiet.1,?_⟩,?_⟩
    · rw [eq,Pi.smul_apply,pair_inl,quiet.2,smul_zero]
    · intro u hu
      change (state (j+i)).hidden (.inl u) = 0
      rw [eq,Pi.smul_apply,pair_inl]
      exact (congrArg (fun z : ℝ => a • z)
        (G2TargetPrefix.free_push fit (stored d (walk i) 0) u hu)).trans (smul_zero a)
  have finalLaw := (select T le_rfl).trans
    (congrArg (embedRow fit) (request_selected F hm raw prior on done))
  obtain ⟨endLegal,⟨b,hb',hidden⟩,c,pos,out⟩ :=
    legal_pass fit eps K hp fs seed raw front last hb hk linear (states T le_rfl)
      (valid T le_rfl).1 (one T le_rfl) finalLaw rfl
  rw [packet_image] at hidden out
  have legal (l) (lo : j ≤ l) (hi : l ≤ j+T) : dom B l := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rcases (show i ≤ T by omega).eq_or_lt with rfl | lt
    · exact endLegal
    · exact (step i lt (states i lt.le)).1
  have clock := positions_exact (n:=n) j t k
  refine ⟨t,budget,states,protectedRows,fun i hi => (step i hi (states i hi.le)).2.2,done,
    C7DeployedLayout.history _ _ _ _ _ _ _ _,legal,?_,fun c => closing_exact hn c t precision,
    clock.2.1,G2TerminalTransport.feedback_paired _ _ _ _ _ _ _ _ _ hk _,
    ⟨c,pos,out,by rw [out]; exact projection _ pos⟩,b,hb',hidden⟩
  intro T₀ hT
  refine ⟨clock.2.2 T₀ hT,?_⟩
  intro earlier l lo hi
  exact (lt_or_ge l j).elim (earlier l lo) (fun h => legal l h hi)

/-- The same number of actual passes witnesses the legal interval,
the first handoff within the suffix and the nonempty G.5 bill.
Only the logical single-row selection law depends on the WAIT table. -/
theorem legal_after_arrival {j : ℕ} {B : ℝ} (hb : 1 ≤ B) (precision : ℕ)
    (hm : 2 ≤ m) (hn : 0 < n) (prior : Block (base d)) (hk : 0 < K)
    (linear : last.D = 0) (call : CallsNext F fit M front last x)
    (tail : F.tail ≤ readerWidth d) (wire : Wired F M m prior x)
    (here : atRow j x)
    (live : C7R9Network.Live d x) (idle : LowIdle d x)
    (unit : x (pins F).one = 1) (on : x (enable F) = 1) (blank : Unused F x)
    (record : x (pins F).src = Stack.encode (frame (binary (accumulatorBits precision n))))
    (tally : x F.Q = Stack.encode (List.replicate n (0:Glyph))) (sep : F.Q.val ≠ 23)
    (small : |x (low F 187 (by decide))| ≤ 1/4)
    (err : |(2:ℝ)^(accumulatorBits precision n) * x (low F 187 (by decide)) - bitCode raw| <
      codeTolerance n)
    (accept : x (low F 21 (by decide)) = 0) (left : x (low F 22 (by decide)) = 0)
    (target : x (low F 24 (by decide)) = 0) (pulse : x (low F 205 (by decide)) = 0) :
    let k := accumulatorBits precision n
    let r₀ := Stack.encode ((List.ofFn raw).map (symbol hm))
    ∃ t ≤ limit k, let T := t+1+elapsed k n
      (∀ i ≤ T, atRow (j+i) (walk i)) ∧
      (∀ i < T, QuietPair L last.A (mid (j+i))) ∧
      completed x F m hm raw (walk T) ∧
      History L full eps K hp fs seed raw ∧
      (∀ l, j ≤ l → l ≤ j+T → dom B l) ∧
      (∀ T₀ ≤ j, T₀+n ≤ j+T ∧
        ((∀ l, T₀ ≤ l → l < j → dom B l) → ∀ l, T₀ ≤ l → l ≤ j+T → dom B l)) ∧
      (∀ c, ReferenceLoaderCost.elapsed (ReferenceLoaderCost.closingEvents precision
        (finishTiming (n:=n) c t)) = T+1) ∧
      j+T+1 = j+(k+4*n+2)+(t+3) ∧
      (∃ v, mid (j+T) = pair v) ∧
      (∃ a : ℝ, 0 < a ∧ proposed last.A (mid (j+T)) = a • loadImage L r₀ ∧
        exitPorts L (proposed last.A (mid (j+T))) a r₀) ∧
      (∃ b : ℝ, 0 < b ∧ (state (j+T+1)).hidden = b • pair (loadImage L r₀)) := by
  intro k r₀
  obtain ⟨t,h,rows',_,rest⟩ := legal_rows F fit M eps K hp fs seed raw front last hb precision hm hn
    prior hk linear call tail wire here live idle unit on blank record tally sep small err accept left target pulse
  exact ⟨t,h,rows',rest⟩

section
open C7DeployedLayout (network)
open G2TerminalTransport (native_feedback prompt_rows alphabet)
open NoPEExactPathBridge
open T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed

local notation "headNet" => network L front eps K hp fs
local notation "endNet" => C7R3ReaderPrefix.compute L eps K hp last
local notation "model" => (headNet ++ [endNet])

/-- Feedback indexing for any linear terminal. Every layer here belongs
to the supplied list, including the two clocks and the actual WAIT groups. -/
theorem native_interval (w : List Bool) (j T : ℕ) (hm : 2 ≤ m)
    (quiet : ∀ i < T, QuietPair L last.A (feedbackZ L front last eps K hp fs 0 w.get (j+i)))
    (hk : 0 < K)
    (fire : ∃ a : ℝ, 0 < a ∧
      proposed last.A (feedbackZ L front last eps K hp fs 0 w.get (j+T)) =
        a • loadImage L (Stack.encode ((List.ofFn w.get).map (symbol hm)))) :
    let z := fun i => terminalMid endNet headNet (stateAt (alphabet L) model w i).caches
      (stream (alphabet L) model w i)
    let i := w.length+2+(j+T)
    (∀ l, w.length+2+j ≤ l → l < i → QuietPair L last.A (z l)) ∧
    (∃ v, z i = pair v) ∧
    ∃ a : ℝ, 0 < a ∧ exitPorts L (proposed last.A (z i)) a (Stack.encode (w.map (symbol hm))) := by
  intro z i
  have atText (t : ℕ) : z (w.length+2+t) = feedbackZ L front last eps K hp fs 0 w.get t :=
    native_feedback L front last eps K hp fs (alphabet L) w (prompt_rows L w) t
  unfold i
  rw [atText]
  obtain ⟨a,pos,eq⟩ := fire
  rw [List.ofFn_get] at eq
  refine ⟨?_,G2TerminalTransport.feedback_paired _ _ _ _ _ _ _ _ _ hk _,a,pos,?_⟩
  case refine_2 => rw [eq]; exact projection _ pos
  intro l lo hi
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [Nat.add_assoc (w.length+2),atText]
  exact quiet u (by omega)

end

section
variable {b u : ℕ} (ts : List (Groups.Group p u)) (room : G2WaitCommit.Room d b L)
local notation "wf" => G2WaitCommit.frontRows ts fit M room
local notation "wg" => G2WaitCommit.commit u fit M room
local notation "wfull" => G2WaitCommit.fullRows ts fit M room
local notation "wc" => current fit eps K hp fs seed raw wf wg
local notation "wb" => G2WaitCommit.Before ts room fit M eps K hp fs seed raw
local notation "wd" => Legal L wf wg eps K hp fs seed raw
local notation "wm" => feedbackZ L wf wg eps K hp fs seed raw

/-- The ordinary law for the gated WAIT implementation. Dormancy uses
the input, including the final input before the outer selector is cleared.
The prefix may contain the actual target program. -/
theorem wait_calls (passive : G2WaitCommit.Passive room ts) (high : HighRow M)
    (unit : x (pins F).one = 1) (accept : x (low F 21 (by decide)) = 0)
    (target : x (low F 24 (by decide)) = 0) (pulse : x (low F 205 (by decide)) = 0) :
    CallsNext F fit M wf wg x := by
  intro v lv idle keep
  have quiet := dormant F fit lv ((keep _ (six F)).trans unit)
    ((keep _ (all_low F 21 (by decide) (by decide))).trans accept)
    ((keep _ (all_low F 24 (by decide) (by decide))).trans target)
    ((keep _ (all_low F 205 (by decide) (by decide))).trans pulse)
  have low := (G2DeployedParameters.low_stored_iff d v 0).mpr idle
  have hz := G2DeployedParameters.dormant_push fit (stored d v 0) low
  have act : Groups.run (C7R9Network.rows M) (stored d v 0) =
      stored d (Groups.run M.next v) 0 :=
    C7R9Join.active _ _ _ _ _ _ _ _ lv.pc (by simpa using lv.box) (high v lv.clear)
  change Groups.run wfull (embedRow fit v) = _
  rw [embedRow,embedRow,
    G2WaitCommit.full_run ts fit M room passive _ hz quiet.1 (G2TargetPrefix.free_push fit _),
    G2DeployedParameters.rows_idle fit M _ low]
  exact congrArg (C7DeployedLayout.push (C7DeployedLayout.move fit)) act

theorem wait_before {j T : ℕ} (past : wb j)
    (quiet : ∀ i < T, QuietPair L (wg).A (wm (j+i)))
    (bounds : ∀ i ≤ T, G2TargetPrefix.Bound fit
      (C7DeployedLayout.run L wfull eps K hp fs seed raw (j+i)).hidden) :
    wb (j+T) := by
  refine ⟨past.positive,past.history,past.prompt,?_,?_⟩
  · intro l hl
    rcases lt_or_ge l j with h | h
    · exact past.feedback l h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    exact quiet i (by omega)
  · intro l hl
    rcases le_or_gt l j with h | h
    · exact past.state l h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h.le
    exact bounds i (by omega)


/-- Specialization to the new WAIT table. The program, target prefix,
terminal and input history are fixed at the start. In particular no
frame of the old reserved table is transported to this run. -/
theorem wait_after_arrival {j : ℕ} {B : ℝ} (hb : 1 ≤ B) (precision : ℕ)
    (hm : 2 ≤ m) (hn : 0 < n) (prior : Block (base d)) (hk : 0 < K)
    (high : HighRow M) (passive : G2WaitCommit.Passive room ts)
    (tail : F.tail ≤ readerWidth d) (wire : Wired F M m prior x)
    (here : wc j x)
    (live : C7R9Network.Live d x) (idle : LowIdle d x)
    (unit : x (pins F).one = 1) (on : x (enable F) = 1) (blank : Unused F x)
    (record : x (pins F).src = Stack.encode (frame (binary (accumulatorBits precision n))))
    (tally : x F.Q = Stack.encode (List.replicate n (0:Glyph))) (sep : F.Q.val ≠ 23)
    (small : |x (low F 187 (by decide))| ≤ 1/4)
    (err : |(2:ℝ)^(accumulatorBits precision n) * x (low F 187 (by decide)) - bitCode raw| <
      codeTolerance n)
    (accept : x (low F 21 (by decide)) = 0) (left : x (low F 22 (by decide)) = 0)
    (target : x (low F 24 (by decide)) = 0) (pulse : x (low F 205 (by decide)) = 0) :
    let k := accumulatorBits precision n
    let r₀ := Stack.encode ((List.ofFn raw).map (symbol hm))
    ∃ t ≤ limit k, let T := t+1+elapsed k n
      (∀ i ≤ T, wc (j+i) (walk i)) ∧
      (∀ i < T, QuietPair L (wg).A (wm (j+i))) ∧
      completed x F m hm raw (walk T) ∧
      History L wfull eps K hp fs seed raw ∧
      (wb j → wb (j+T)) ∧
      (∀ l, j ≤ l → l ≤ j+T → wd B l) ∧
      (∀ T₀ ≤ j, T₀+n ≤ j+T ∧
        ((∀ l, T₀ ≤ l → l < j → wd B l) → ∀ l, T₀ ≤ l → l ≤ j+T → wd B l)) ∧
      (∀ c, ReferenceLoaderCost.elapsed (ReferenceLoaderCost.closingEvents precision
        (finishTiming (n:=n) c t)) = T+1) ∧
      j+T+1 = j+(k+4*n+2)+(t+3) ∧
      (∃ v, wm (j+T) = pair v) ∧
      (∃ a : ℝ, 0 < a ∧ proposed (wg).A (wm (j+T)) = a • loadImage L r₀ ∧
        exitPorts L (proposed (wg).A (wm (j+T))) a r₀) ∧
      (∃ b : ℝ, 0 < b ∧ (C7DeployedLayout.run L wfull eps K hp fs seed raw (j+T+1)).hidden = b • pair (loadImage L r₀)) := by
  intro k r₀
  have call := wait_calls F fit M ts room passive high unit accept target pulse
  obtain ⟨t,ht,states,bounds,quiet,done,hist,legal,join,bill,time,fire⟩ :=
    legal_rows F fit M eps K hp fs seed raw wf wg hb precision hm hn prior hk
      (G2WaitCommit.commit_D ..) call tail wire here live idle unit on blank record tally sep
      small err accept left target pulse
  exact ⟨t,ht,states,quiet,done,hist,fun past => wait_before fit M eps K hp fs seed raw ts room
    past quiet bounds,legal,join,bill,time,fire⟩

end

section
open C7DeployedLayout (network)
open G2TerminalTransport (native_feedback prompt_rows alphabet)
open G2TargetPrefix (wider wider_mid)
open NoPEExactPathBridge
open T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed

variable {b u i : ℕ} {ts : List (Groups.Group p u)} {room : G2WaitCommit.Room d b L}
    {fit : Fits d L} {M : C7R9Network.Program d r s} {eps K : ℚ} {hp : 0 < eps}
    {fs : List (List Bool)} (w : List Bool)
local notation "wf" => G2WaitCommit.frontRows ts fit M room
local notation "wg" => G2WaitCommit.commit u fit M room
local notation "baseNet" => network L wf eps K hp fs
local notation "endNet" => C7R3ReaderPrefix.compute L eps K hp wg
local notation "net" => (baseNet ++ [endNet])
local notation "out" => proposed (G2WaitCommit.J fit M room)
local notation "z" => (fun a => terminalMid endNet baseNet
    (stateAt (alphabet L) net w a).caches (stream (alphabet L) net w a))

/-- Inclusive support at the absolute row. The nonempty right stack is
in the relocated image, so restoring the target does not overwrite it. -/
theorem wait_terminal {hm : 2 ≤ m}
    (past : G2WaitCommit.Before ts room fit M eps K hp fs 0 w.get i)
    (passive : G2WaitCommit.Passive room ts)
    (fire : ∃ c : ℝ, 0 < c ∧ proposed (wg).A (feedbackZ L wf wg eps K hp fs 0 w.get i) =
      c • loadImage L (Stack.encode ((List.ofFn w.get).map (symbol hm)))) :
    let j := w.length+2+i
    (∀ l < j, QuietPair L (wg).A (z l)) ∧ (∃ v, z j = pair v) ∧
    (∀ l ≤ j, G2TargetPrefix.Free fit (out (z l))) ∧
    ∃ c : ℝ, 0 < c ∧ exitPorts L (out (z j)) c (Stack.encode (w.map (symbol hm))) := by
  intro j
  have at_i : z j = feedbackZ L wf wg eps K hp fs 0 w.get i :=
    native_feedback L wf wg eps K hp fs (alphabet L) w (prompt_rows L w) i
  obtain ⟨c,pos,fire⟩ := fire
  rw [G2WaitCommit.commit_A,List.ofFn_get] at fire
  refine ⟨(past.absolute w).1,?_,?_,c,pos,?_⟩
  · rw [at_i]
    exact G2TerminalTransport.feedback_paired _ _ _ _ _ _ _ _ _ past.positive i
  · intro l h
    rcases h.lt_or_eq with lt | eq
    · exact past.all_free w passive l lt
    rw [eq,at_i,fire,←packet_image fit]
    exact G2TargetPrefix.free_scale fit _ (G2TargetPrefix.free_push fit _)
  · rw [at_i,fire]
    exact projection _ pos

variable (extra : ℕ)
local notation "wFront" => ((baseNet).map (wider extra))
local notation "wNet" => (wFront ++ [wider extra endNet])
local notation "wZ" => (fun a => terminalMid (wider extra endNet) wFront
    (stateAt (alphabet L) wNet w a).caches (stream (alphabet L) wNet w a))

theorem wait_widened {hm : 2 ≤ m}
    (past : G2WaitCommit.Before ts room fit M eps K hp fs 0 w.get i)
    (passive : G2WaitCommit.Passive room ts)
    (fire : ∃ c : ℝ, 0 < c ∧ proposed (wg).A (feedbackZ L wf wg eps K hp fs 0 w.get i) =
      c • loadImage L (Stack.encode ((List.ofFn w.get).map (symbol hm)))) :
    let j := w.length+2+i
    (∀ l < j, QuietPair L (wg).A (wZ l)) ∧ (∃ v, wZ j = pair v) ∧
    (∀ l ≤ j, ∀ a, out (wZ l) (G2WaitCommit.sh room a) = 0) ∧
    ∃ c : ℝ, 0 < c ∧ exitPorts L (out (wZ j)) c (Stack.encode (w.map (symbol hm))) := by
  intro j
  obtain ⟨quiet,paired,free,ports⟩ := wait_terminal w past passive fire
  have eq (l : ℕ) : wZ l = z l := by dsimp only; rw [wider_mid]
  rw [eq j]
  refine ⟨?_,paired,?_,ports⟩
  · intro l h
    rw [eq l]
    exact quiet l h
  · intro l h a
    rw [eq l]
    exact free l h _ (G2WaitCommit.sh_off fit room a)


local notation "wp" => G2WaitCommit.Before ts room fit M eps K hp fs 0 w.get
local notation "wl" => Legal L wf wg eps K hp fs 0 w.get
local notation "wv" => feedbackZ L wf wg eps K hp fs 0 w.get

/-- Nonempty handoff at an absolute row of the widened WAIT network.
The carrier is literally the coordinate used by uniform recovery, and
the recovery interval ends at the very feedback pass billed to G.5.
The earlier legal passes are needed only to extend back to publication. -/
theorem wait_delivery {j : ℕ} {B : ℝ} (hb : 1 ≤ B) (precision : ℕ)
    (hm : 2 ≤ m) (hn : 0 < w.length) (prior : Block (base d))
    (high : HighRow M) (passive : G2WaitCommit.Passive room ts)
    (tail : F.tail ≤ readerWidth d) (wire : Wired F M m prior x)
    (past : wp j) (here : current fit eps K hp fs 0 w.get wf wg j x)
    (live : C7R9Network.Live d x) (idle : LowIdle d x)
    (unit : x (pins F).one = 1) (on : x (enable F) = 1) (blank : Unused F x)
    (record : x (pins F).src = Stack.encode (frame (binary (accumulatorBits precision w.length))))
    (tally : x F.Q = Stack.encode (List.replicate w.length (0:Glyph))) (sep : F.Q.val ≠ 23)
    (small : |x (low F 187 (by decide))| ≤ 1/4)
    (err : |(2:ℝ)^(accumulatorBits precision w.length) * x (low F 187 (by decide)) -
      bitCode w.get| < codeTolerance w.length)
    (accept : x (low F 21 (by decide)) = 0) (left : x (low F 22 (by decide)) = 0)
    (target : x (low F 24 (by decide)) = 0) (pulse : x (low F 205 (by decide)) = 0) :
    let k := accumulatorBits precision w.length
    ∃ t ≤ limit k, let i := j+(t+1+elapsed k w.length)
      let a := w.length+2+i
      let c := proposed (wg).A (wv i) (Initialization.slot L.base 0)
      wp i ∧ (∀ l, j ≤ l → l ≤ i → wl B l) ∧
      (∀ T₀ ≤ j, T₀+w.length ≤ i ∧
        ((∀ l, T₀ ≤ l → l < j → wl B l) → ∀ l, T₀ ≤ l → l ≤ i → wl B l)) ∧
      (∀ budget, j+ReferenceLoaderCost.elapsed (ReferenceLoaderCost.closingEvents precision
        (finishTiming (n:=w.length) budget t)) = i+1) ∧
      i+1 = j+(k+4*w.length+2)+(t+3) ∧
      (∀ l < a, QuietPair L (wg).A (wZ l)) ∧ (∃ v, wZ a = pair v) ∧
      (∀ l ≤ a, ∀ q, out (wZ l) (G2WaitCommit.sh room q) = 0) ∧
      wZ a = wv i ∧ 0 < c ∧
      exitPorts L (out (wZ a)) c (Stack.encode (w.map (symbol hm))) := by
  intro k
  obtain ⟨t,budget,_,_,_,_,carry,legal,join,bill,time,_,⟨c,pos,fire,_⟩,_⟩ :=
    wait_after_arrival F fit M eps K hp fs 0 w.get ts room hb precision hm hn prior past.positive
      high passive tail wire here live idle unit on blank record tally sep small err accept left target pulse
  let i := j+(t+1+elapsed k w.length)
  let a := w.length+2+i
  obtain ⟨quiet,paired,zero,u,hu,ports⟩ :=
    wait_widened w extra (carry past) passive ⟨c,pos,fire⟩
  have eq : wZ a = wv i := by
    dsimp only
    rw [wider_mid]
    exact native_feedback L wf wg eps K hp fs (alphabet L) w (prompt_rows L w) i
  have scale : proposed (wg).A (wv i) (Initialization.slot L.base 0) = u := by
    rw [G2WaitCommit.commit_A,←eq]
    exact ports.1
  refine ⟨t,budget,carry past,legal,join,?_,time,quiet,paired,zero,eq,?_⟩
  · intro pay
    rw [bill pay,← Nat.add_assoc]
  · change 0 < proposed (wg).A (wv i) (Initialization.slot L.base 0) ∧ _
    rw [scale]
    exact ⟨hu,ports⟩

end

end
end Coconut.F6PhysicalDecodeEntry.CounterTape
