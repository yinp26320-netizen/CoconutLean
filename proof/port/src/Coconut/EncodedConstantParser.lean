import Coconut.ConstantParserPrefixCost
import Coconut.BootstrapConstant

/-! Appendix C.5, pp. 63–64 of the 139-page manuscript.
The input and counter use only their right stacks. All six output tape pairs
have fixed addresses. The control has distinct LENGTH, LEN/BIT/REV per
field, and exit states. Stack scalars are logical coordinates with h = 1. -/
noncomputable section
namespace Coconut.EncodedConstantParser

open ConstantParserPrefixCost (Symbol)

def bitGlyph (b : Bool) : Fin 4 := if b then 1 else 0

def glyph : Symbol → Fin 4
  | .plus => 2
  | .digit b => bitGlyph b
  | .stop => 3

def bitStack (bs : List Bool) : ℝ := Stack.encode (bs.map bitGlyph)
def symbolStack (ss : List Symbol) : ℝ := Stack.encode (ss.map glyph)

def emptyHead (x : ℝ) : Bool := decide (Stack.detector 4 0 x = 1)

def readBit (x : ℝ) : Option Bool :=
  if Stack.detector 4 1 x = 1 then some false
  else if Stack.detector 4 2 x = 1 then some true else none

def popBit (b : Bool) (x : ℝ) : ℝ := Stack.base 4 * x - Stack.digit (bitGlyph b)
def pushBit (b : Bool) (x : ℝ) : ℝ := (Stack.digit (bitGlyph b) + x) / Stack.base 4
def pushSymbol (a : Symbol) (x : ℝ) : ℝ := (Stack.digit (glyph a) + x) / Stack.base 4

@[simp] theorem readBit_bitStack (bs : List Bool) : readBit (bitStack bs) = bs.head? := by
  cases bs with
  | nil => norm_num [readBit, bitStack, Stack.detector_encode, Stack.top]
  | cons b bs => cases b <;> norm_num [readBit, bitStack, bitGlyph, Stack.detector_encode, Stack.top]

@[simp] theorem emptyHead_bitStack (bs : List Bool) : emptyHead (bitStack bs) = bs.isEmpty := by
  cases bs with
  | nil => norm_num [emptyHead, bitStack, Stack.detector_encode, Stack.top]
  | cons b bs => cases b <;> norm_num [emptyHead, bitStack, bitGlyph, Stack.detector_encode, Stack.top]

@[simp] theorem popBit_bitStack (b : Bool) (bs : List Bool) :
    popBit b (bitStack (b :: bs)) = bitStack bs := Stack.pop_cons _ _

@[simp] theorem pushBit_bitStack (b : Bool) (bs : List Bool) :
    pushBit b (bitStack bs) = bitStack (b :: bs) := rfl

@[simp] theorem pushSymbol_symbolStack (a : Symbol) (ss : List Symbol) :
    pushSymbol a (symbolStack ss) = symbolStack (a :: ss) := rfl

@[simp] theorem pushBit_symbolStack (b : Bool) (ss : List Symbol) :
    pushBit b (symbolStack ss) = symbolStack (.digit b :: ss) := rfl

example : readBit (bitStack []) = none ∧ readBit (bitStack [false]) = some false ∧
    emptyHead (bitStack []) = true ∧ emptyHead (bitStack [false]) = false := by simp

@[simp] theorem readBit_symbolStack (ss : List Symbol) :
    readBit (symbolStack ss) =
      match ss with
      | .digit b :: _ => some b
      | _ => none := by
  cases ss with
  | nil => norm_num [readBit, symbolStack, Stack.detector_encode, Stack.top]
  | cons a ss =>
    cases a with
    | plus | stop => norm_num [readBit, symbolStack, glyph, Stack.detector_encode, Stack.top]
    | digit b =>
      cases b <;> norm_num [readBit, symbolStack, glyph, bitGlyph, Stack.detector_encode, Stack.top]

@[simp] theorem emptyHead_symbolStack (ss : List Symbol) : emptyHead (symbolStack ss) = ss.isEmpty := by
  cases ss with
  | nil => norm_num [emptyHead, symbolStack, Stack.detector_encode, Stack.top]
  | cons a ss => simp [emptyHead, symbolStack, Stack.detector_encode, Stack.top]


private def readSlot (xs : List ℝ) (pending : ℝ) (i : Nat) : ℝ :=
  if i = xs.length then pending else xs[i]?.getD 0

private theorem readSlot_default (xs : List ℝ) (i : Nat) :
    readSlot xs 0 i = xs[i]?.getD 0 := by
  by_cases hi : i = xs.length
  · subst i; simp [readSlot]
  · simp [readSlot, hi]

private theorem readSlot_append (xs : List ℝ) (pending committed : ℝ) (i : Nat) :
    readSlot (xs ++ [committed]) 0 i =
      if i = xs.length then committed else readSlot xs pending i := by
  rw [readSlot_default]
  by_cases he : i = xs.length
  · subst i; simp
  · simp only [he, if_false, readSlot]
    by_cases hl : i < xs.length
    · rw [List.getElem?_append_left hl]
    · have hxs : xs.length ≤ i := by omega
      have hnew : (xs ++ [committed]).length ≤ i := by simp; omega
      rw [List.getElem?_eq_none hnew, List.getElem?_eq_none hxs]


inductive Control
  | entry | len (field : Fin 6) | bit (field : Fin 6) | rev (field : Fin 6) | done | invalid
  deriving DecidableEq, Repr

structure Registers where
  constant : ℝ
  fingerprint : ℝ
  pc : Control
  unread : ℝ
  markers : ℝ
  left : Fin 6 → ℝ
  right : Fin 6 → ℝ

def start (u constant : ℝ) : Registers :=
  ⟨constant, u, .entry, 0, 0, fun _ => 0, fun _ => 0⟩

def setAt (f : Fin 6 → ℝ) (a : Fin 6) (v : ℝ) (i : Fin 6) : ℝ :=
  if i = a then v else f i

def nextField (j : Fin 6) : Control :=
  if h : j.val + 1 < 6 then .len ⟨j.val + 1, h⟩ else .done

/-- Read only the old controls and encodings. In BIT and REV, both writes
use the same symbol returned by the corresponding old-stack detector. -/
def step (s : Registers) : Registers :=
  match s.pc with
  | .entry => { s with pc := .len 0, unread := s.constant,
                       markers := 0, left := fun _ => 0, right := fun _ => 0 }
  | .len j => match readBit s.unread with
    | some true => { s with unread := popBit true s.unread, markers := pushBit true s.markers }
    | some false => { s with pc := .bit j, unread := popBit false s.unread }
    | none => { s with pc := .invalid }
  | .bit j =>
    if emptyHead s.markers then
      { s with pc := .rev j, right := setAt s.right j (pushSymbol .stop 0) }
    else match readBit s.unread with
      | some b => { s with unread := popBit b s.unread, markers := popBit true s.markers,
                           left := setAt s.left j (pushBit b (s.left j)) }
      | none => { s with pc := .invalid }
  | .rev j =>
    if emptyHead (s.left j) then
      { s with pc := nextField j, right := setAt s.right j (pushSymbol .plus (s.right j)) }
    else match readBit (s.left j) with
      | some b => { s with left := setAt s.left j (popBit b (s.left j)),
                           right := setAt s.right j (pushSymbol (.digit b) (s.right j)) }
      | none => { s with pc := .invalid }
  | .done | .invalid => s

/-- The executable controller uses an element of a fixed finite type.
The symbolic completed-list length is used only by the abstraction map. -/
def controlOf (phase : ConstantParserPrefixCost.Phase) (count : ℕ) : Control :=
  match phase with
  | .entry => .entry
  | .len => if h : count < 6 then .len ⟨count, h⟩ else .invalid
  | .bit => if h : count < 6 then .bit ⟨count, h⟩ else .invalid
  | .rev => if h : count < 6 then .rev ⟨count, h⟩ else .invalid
  | .done => .done
  | .invalid => .invalid

private def rightSlots (s : ConstantParserPrefixCost.State ℝ) : Fin 6 → ℝ := fun i =>
  readSlot (s.completedRev.reverse.map symbolStack) (symbolStack s.right) i.val

private def leftSlots (s : ConstantParserPrefixCost.State ℝ) : Fin 6 → ℝ := fun i =>
  if i.val = s.completedRev.length then bitStack s.left else 0

def encode (s : ConstantParserPrefixCost.State ℝ) : Registers :=
  ⟨bitStack s.constant, s.fingerprint, controlOf s.phase s.completedRev.length,
    bitStack s.unread, bitStack (s.markers.map fun _ => true), leftSlots s, rightSlots s⟩

theorem encoded_start (u : ℝ) (raw : List Bool) :
    encode (ConstantParserPrefixCost.start u raw) = start u (bitStack raw) := by
  simp [encode, ConstantParserPrefixCost.start, start, controlOf, leftSlots, rightSlots, readSlot,
    bitStack, symbolStack, Stack.encode, funext_iff]

/-- An active field points at one of the six fixed output tape pairs. -/
def validIndex (s : ConstantParserPrefixCost.State ℝ) : Prop :=
  match s.phase with
  | .len | .bit | .rev => s.completedRev.length < 6
  | _ => True

private theorem nextField_correct (done : List (List ConstantParserPrefixCost.Symbol)) (tape : List ConstantParserPrefixCost.Symbol)
    (h : done.length < 6) :
    nextField ⟨done.length, h⟩ =
      controlOf (ConstantParserPrefixCost.fieldMode (tape :: done)) (done.length + 1) := by
  unfold nextField ConstantParserPrefixCost.fieldMode
  by_cases he : done.length + 1 = 6
  · simp [he, controlOf]
  · have hl : done.length + 1 < 6 := by omega
    simp [he, hl, controlOf]

@[simp] private theorem bitStack_nil : bitStack [] = 0 := rfl
@[simp] private theorem symbolStack_nil : symbolStack [] = 0 := rfl
@[simp] private theorem readBit_zero : readBit 0 = none := readBit_bitStack []
@[simp] private theorem emptyHead_zero : emptyHead 0 = true := emptyHead_bitStack []

private theorem leftAt (s : ConstantParserPrefixCost.State ℝ) (h : s.completedRev.length < 6) :
    leftSlots s ⟨s.completedRev.length, h⟩ = bitStack s.left := by
  simp [leftSlots]

private theorem rightAt (s : ConstantParserPrefixCost.State ℝ) (h : s.completedRev.length < 6) :
    rightSlots s ⟨s.completedRev.length, h⟩ = symbolStack s.right := by
  simp [rightSlots, readSlot]

private theorem writeLeft (s : ConstantParserPrefixCost.State ℝ) (h : s.completedRev.length < 6) (bs : List Bool) :
    setAt (leftSlots s) ⟨s.completedRev.length, h⟩ (bitStack bs) =
      leftSlots { s with left := bs } := by
  funext i
  by_cases hi : i.val = s.completedRev.length <;> simp [setAt, leftSlots, Fin.ext_iff, hi]

private theorem writeRight (s : ConstantParserPrefixCost.State ℝ) (h : s.completedRev.length < 6)
    (word : List ConstantParserPrefixCost.Symbol) :
    setAt (rightSlots s) ⟨s.completedRev.length, h⟩ (symbolStack word) =
      rightSlots { s with right := word } := by
  funext i
  by_cases hi : i.val = s.completedRev.length <;> simp [setAt, rightSlots, readSlot, Fin.ext_iff, hi]

private theorem commitRight (s : ConstantParserPrefixCost.State ℝ) (h : s.completedRev.length < 6) :
    setAt (rightSlots s) ⟨s.completedRev.length, h⟩ (symbolStack (.plus :: s.right)) =
      rightSlots { s with right := [], completedRev := (.plus :: s.right) :: s.completedRev } := by
  funext i
  simp only [rightSlots, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, symbolStack_nil]
  rw [readSlot_append _ (symbolStack s.right)]
  simp [setAt, Fin.ext_iff, rightSlots]

private theorem step_preserves_index (s : ConstantParserPrefixCost.State ℝ) (hs : validIndex s) :
    validIndex (ConstantParserPrefixCost.step s) := by
  rcases s with ⟨src,u,phase,r,t,l,right,done,k⟩
  cases phase with
  | entry => simp [ConstantParserPrefixCost.step, validIndex]
  | len =>
    cases r with
    | nil => simp [ConstantParserPrefixCost.step, validIndex]
    | cons b r => cases b <;> simpa [ConstantParserPrefixCost.step, validIndex] using hs
  | bit => cases t <;> cases r <;> simp_all [ConstantParserPrefixCost.step, validIndex]
  | rev =>
    cases l with
    | cons b l => simpa [ConstantParserPrefixCost.step, validIndex] using hs
    | nil =>
      have h : done.length < 6 := hs
      by_cases ht : done.length + 1 = 6
      · simp [ConstantParserPrefixCost.step, ConstantParserPrefixCost.fieldMode, validIndex, ht]
      · have hn : done.length + 1 < 6 := by omega
        simp [ConstantParserPrefixCost.step, ConstantParserPrefixCost.fieldMode, validIndex, ht, hn]
  | done => simp [ConstantParserPrefixCost.step, validIndex]
  | invalid => simp [ConstantParserPrefixCost.step, validIndex]

/-- One encoded transition commutes with the C.5 source table. No
source symbol or tape-top witness is provided to the encoded program. -/
theorem encoded_step_refines (s : ConstantParserPrefixCost.State ℝ) (hs : validIndex s) :
    step (encode s) = encode (ConstantParserPrefixCost.step s) := by
  rcases s with ⟨src,u,phase,r,t,l,right,done,k⟩
  cases phase with
  | entry =>
    simp only [step, encode, ConstantParserPrefixCost.step, controlOf, List.length_nil, List.map_nil,
      Nat.reduceLT]
    congr <;> funext i <;> simp [leftSlots, rightSlots, readSlot]
  | len =>
    have hk : done.length < 6 := hs
    cases r with
    | nil =>
      simp [step, encode, ConstantParserPrefixCost.step, controlOf, hk]
      exact ⟨rfl, rfl⟩
    | cons b r =>
      cases b <;> simp [step, encode, ConstantParserPrefixCost.step, controlOf, hk] <;>
        exact ⟨rfl, rfl⟩
  | bit =>
    have hk : done.length < 6 := hs
    cases t with
    | nil =>
      simp only [step, encode, ConstantParserPrefixCost.step, controlOf, dif_pos hk, List.map_nil,
        emptyHead_bitStack, List.isEmpty_nil, if_true]
      have hstop : pushSymbol .stop 0 = symbolStack [.stop] := rfl
      rw [hstop, writeRight]
      simp [hk]
      exact ⟨rfl,rfl⟩
    | cons mark t =>
      cases r with
      | nil =>
      simp [step, encode, ConstantParserPrefixCost.step, controlOf, hk]
      exact ⟨rfl, rfl⟩
      | cons b r =>
        simp only [step, encode, ConstantParserPrefixCost.step, controlOf, dif_pos hk, List.map_cons,
          emptyHead_bitStack, List.isEmpty_cons, Bool.false_eq_true, if_false, readBit_bitStack,
          List.head?_cons, popBit_bitStack]
        have hleft : leftSlots ⟨src,u,.bit,b :: r,mark :: t,l,right,done,k⟩ ⟨done.length,hk⟩ =
            bitStack l := leftAt _ hk
        rw [hleft, pushBit_bitStack, writeLeft]
        simp [hk]
        exact ⟨rfl,rfl⟩
  | rev =>
    have hk : done.length < 6 := hs
    cases l with
    | nil =>
      simp only [step, encode, ConstantParserPrefixCost.step, controlOf, dif_pos hk]
      rw [leftAt, emptyHead_bitStack, List.isEmpty_nil]
      simp only [if_true]
      rw [rightAt, pushSymbol_symbolStack, commitRight, nextField_correct done (.plus :: right) hk]
      by_cases hdone : done.length + 1 = 6
      · simp [leftSlots, rightSlots, controlOf, funext_iff, ConstantParserPrefixCost.fieldMode, hdone]
      · have hsmall : done.length + 1 < 6 := by omega
        simp [leftSlots, rightSlots, controlOf, funext_iff, ConstantParserPrefixCost.fieldMode, hdone, hsmall]
    | cons b l =>
      simp only [step, encode, ConstantParserPrefixCost.step, controlOf, dif_pos hk]
      rw [leftAt, emptyHead_bitStack, List.isEmpty_cons]
      simp only [Bool.false_eq_true, if_false]
      rw [readBit_bitStack, List.head?_cons]
      dsimp only
      have hright : rightSlots ⟨src,u,.rev,r,t,b :: l,right,done,k⟩ ⟨done.length,hk⟩ =
          symbolStack right := rightAt _ hk
      rw [popBit_bitStack, hright, pushSymbol_symbolStack, writeLeft, writeRight]
      simp [hk]
      exact ⟨rfl,rfl⟩
  | done => rfl
  | invalid => rfl

private def advance {S : Type} (f : S → S) : ℕ → S → S
  | 0, s => s
  | n+1, s => advance f n (f s)

private theorem advance_refines (fuel : ℕ) (s : ConstantParserPrefixCost.State ℝ) (hs : validIndex s) :
    advance step fuel (encode s) = encode (advance ConstantParserPrefixCost.step fuel s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [advance, encoded_step_refines s hs]
    exact ih (ConstantParserPrefixCost.step s) (step_preserves_index s hs)

/-- The actual BOOT rational word gives the same exact-real LENGTH
entrance after casting its encoded scalar. This is the carrier-normalized
entry interface. -/
theorem boot_entry (u : ℝ) (raw : List Bool) :
    start u (BootstrapConstant.encode (raw.map bitGlyph) : ℝ) =
      encode (ConstantParserPrefixCost.start u raw) := by
  rw [BootstrapConstant.cast_encode, encoded_start]
  rfl

/-- Normalize the actual initialization matrix output at its nonzero
carrier. The old initialization flag, BOOT slot, and constant slot are
zero on this entrance. The raw snapshot is read from the same output. -/
theorem initialization_length_entry {p : ℕ} (layout : Initialization.Layout p)
    (v : Vec p) (raw : List Bool)
    (hcarrier : v (Initialization.slot layout 0) ≠ 0)
    (hflag : v (Initialization.slot layout 6) = 0)
    (hboot : v (Initialization.boot layout) = 0)
    (hconstant : v (Initialization.constant layout) = 0) :
    let c := BootstrapConstant.encode (raw.map bitGlyph)
    let post := qmul (Initialization.matrix layout c) v
    let carrier := post (Initialization.slot layout 0)
    let u := post (Initialization.slot layout 7) / carrier
    post (Initialization.boot layout) = carrier ∧
      step (start u (post (Initialization.constant layout) / carrier)) =
        encode (ConstantParserPrefixCost.step (ConstantParserPrefixCost.start u raw)) := by
  dsimp only
  simp only [Initialization.matrix_apply, Initialization.update_carrier, Initialization.update_boot,
    Initialization.update_constant, hflag, hboot, hconstant, sub_zero, zero_add,
    mul_div_cancel_right₀ _ hcarrier]
  refine ⟨trivial, ?_⟩
  rw [boot_entry]
  exact encoded_step_refines _ trivial

def runPrefix (u constant : ℝ) (fuel : ℕ) : Registers :=
  advance step fuel (start u constant)

/-- Relate the encoded run, which receives only U and the constant
scalar, to any prefix of the source parser. -/
theorem encoded_prefix_spec (u : ℝ) (raw : List Bool) (fuel : ℕ) :
    runPrefix u (BootstrapConstant.encode (raw.map bitGlyph) : ℝ) fuel =
      encode (ConstantParserPrefixCost.parsePrefix u raw fuel) := by
  rw [runPrefix, boot_entry]
  rw [advance_refines fuel (ConstantParserPrefixCost.start u raw) trivial]
  congr 1
  unfold ConstantParserPrefixCost.parsePrefix
  generalize ConstantParserPrefixCost.start u raw = s
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    change advance ConstantParserPrefixCost.step n (ConstantParserPrefixCost.step s) = _
    exact ih (ConstantParserPrefixCost.step s)

/-- The six tape pairs are ready at qout. The closed loop reads only
the encoded constant and retains both original scalar registers. -/
theorem encoded_parse_spec (u : ℝ) (payloads : List (List Bool)) (h : payloads.length = 6) :
    let raw := ConstantParserPrefixCost.packed payloads
    let original : ℝ := BootstrapConstant.encode (raw.map bitGlyph)
    let out := runPrefix u original (2 * raw.length + 7)
    out.pc = .done ∧ out.unread = 0 ∧ out.markers = 0 ∧ out.constant = original ∧
    out.fingerprint = u ∧
    ∀ i : Fin 6, out.left i = 0 ∧
      out.right i = symbolStack ((payloads.map ConstantParserPrefixCost.signedRecord)[i.val]?.getD []) := by
  let raw := ConstantParserPrefixCost.packed payloads
  let source := ConstantParserPrefixCost.parseSix u raw
  obtain ⟨hp, hc, hu, hr, hm, _, _, ho, _⟩ :=
    ConstantParserPrefixCost.parseSix_spec u payloads h
  have hlen : source.completedRev.length = 6 := by
    have hlen := congrArg List.length ho
    simpa [ConstantParserPrefixCost.outputs, h] using hlen
  dsimp only
  rw [encoded_prefix_spec]
  change (encode source).pc = .done ∧ (encode source).unread = 0 ∧
    (encode source).markers = 0 ∧
    (encode source).constant = (BootstrapConstant.encode (raw.map bitGlyph) : ℝ) ∧
    (encode source).fingerprint = u ∧ _
  refine ⟨?_, ?_, ?_, ?_, hu, ?_⟩
  · change controlOf source.phase _ = _
    rw [hp]
    rfl
  · change bitStack source.unread = _
    rw [hr, bitStack_nil]
  · change bitStack (source.markers.map fun _ => true) = _
    rw [hm]
    rfl
  · change bitStack source.constant = _
    rw [hc, BootstrapConstant.cast_encode]
    rfl
  · intro i
    have hi : i.val ≠ source.completedRev.length := by rw [hlen]; exact Nat.ne_of_lt i.isLt
    constructor
    · change leftSlots source i = 0
      simp [leftSlots, hi]
    · change rightSlots source i = _
      unfold rightSlots readSlot
      simp only [List.length_map, List.length_reverse, if_neg hi]
      rw [show source.completedRev.reverse = payloads.map ConstantParserPrefixCost.signedRecord from ho]
      rw [List.getElem?_map]
      cases (payloads.map ConstantParserPrefixCost.signedRecord)[i.val]? <;> rfl

/-- The output control is a fixed point of the encoded transition. -/
theorem step_done (s : Registers) (h : s.pc = .done) : step s = s := by
  simp [step, h]

/-- At any cut of the encoded run, the corresponding C.5 trace has
charged exactly the lesser of the cutoff and the parser's full cost. -/
theorem encoded_prefix_cost (u : ℝ) (payloads : List (List Bool))
    (h : payloads.length = 6) (fuel : ℕ) :
    let raw := ConstantParserPrefixCost.packed payloads
    let source := ConstantParserPrefixCost.parsePrefix u raw fuel
    runPrefix u (BootstrapConstant.encode (raw.map bitGlyph) : ℝ) fuel = encode source ∧
      source.ticks = min fuel (ConstantParserPrefixCost.parserTicks payloads) :=
  ⟨encoded_prefix_spec u _ fuel, ConstantParserPrefixCost.parsePrefix_bound u payloads h fuel⟩

example (u : ℝ) :
    (runPrefix u (bitStack []) 2).pc = .invalid ∧
    (runPrefix u (bitStack [false]) 2).pc = .bit 0 := by
  simp [runPrefix, advance, start, step]

example (u : ℝ) :
    let payloads := [[false, true], [], [true], [false], [true, false], [true]]
    let raw := ConstantParserPrefixCost.packed payloads
    let out := runPrefix u (BootstrapConstant.encode (raw.map bitGlyph) : ℝ) (2 * raw.length + 7)
    step out = out ∧
      out.right 0 = symbolStack [.plus, .digit false, .digit true, .stop] ∧
      out.right 1 = symbolStack [.plus, .stop] ∧
      out.right 5 = symbolStack [.plus, .digit true, .stop] := by
  dsimp only
  obtain ⟨hstop, _, _, _, _, hslots⟩ :=
    encoded_parse_spec u [[false, true], [], [true], [false], [true, false], [true]] rfl
  exact ⟨step_done _ hstop, (hslots 0).2, (hslots 1).2, (hslots 5).2⟩

end Coconut.EncodedConstantParser
