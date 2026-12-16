import Coconut.EncodedConstantParser
import Coconut.FiniteCircuit
import Mathlib.Tactic.DeriveFintype

/-! C.5 of the 139-page manuscript (pp. 63–64). The parser uses a fixed
six-field layout. One pass computes the old tape-head detectors, selects
one row, commits its simultaneous update and clears scratch. The
computation-only POST-LN interface starts with paired parser feedback
and preserves the logical register vector up to a positive common scale. -/

namespace Coconut.EncodedParserGates

open EncodedConstantParser

deriving instance Fintype for EncodedConstantParser.Control

inductive Reg
  | carrier | constant | fingerprint | unread | markers
  | left (j : Fin 6) | right (j : Fin 6) | control (pc : Control)
  deriving DecidableEq, Fintype

inductive Row
  | entry | done | invalid
  | len (j : Fin 6) (top : Fin 3)
  | bitEnd (j : Fin 6)
  | bit (j : Fin 6) (top : Fin 3)
  | rev (j : Fin 6) (top : Fin 3)
  deriving DecidableEq, Fintype

def Row.source : Row → Control
  | .entry => .entry
  | .done => .done
  | .invalid => .invalid
  | .len j _ => .len j
  | .bitEnd j | .bit j _ => .bit j
  | .rev j _ => .rev j

def Row.target : Row → Control
  | .entry => .len 0
  | .done => .done
  | .invalid => .invalid
  | .len j t => if t = 0 then .invalid else if t = 1 then .bit j else .len j
  | .bitEnd j => .rev j
  | .bit j t => if t = 0 then .invalid else .bit j
  | .rev j t => if t = 0 then nextField j else .rev j

def registerVector (s : Registers) : Reg → ℝ
  | .carrier => 1
  | .constant => s.constant
  | .fingerprint => s.fingerprint
  | .unread => s.unread
  | .markers => s.markers
  | .left j => s.left j
  | .right j => s.right j
  | .control q => if q = s.pc then 1 else 0

theorem encoded_left (s : ConstantParserPrefixCost.State ℝ) (j : Fin 6) :
    (encode s).left j = if j.val = s.completedRev.length then bitStack s.left else 0 := rfl

theorem encoded_right (s : ConstantParserPrefixCost.State ℝ) (j : Fin 6) :
    (encode s).right j =
      if j.val = s.completedRev.length then symbolStack s.right
      else (s.completedRev.reverse.map symbolStack)[j.val]?.getD 0 := by
  change (if j.val = (s.completedRev.reverse.map symbolStack).length then symbolStack s.right
      else (s.completedRev.reverse.map symbolStack)[j.val]?.getD 0) = _
  simp

end Coconut.EncodedParserGates

namespace Coconut.EncodedParserGates

open EncodedConstantParser
noncomputable section

inductive Port
  | unread | markers | left (j : Fin 6)
  deriving DecidableEq, Fintype

def Port.reg : Port → Reg
  | .unread => .unread
  | .markers => .markers
  | .left j => .left j

def tests (s : Registers) (p : Port) (t : Fin 3) : ℝ :=
  Stack.detector 4 t.val (registerVector s p.reg)

def Row.conditions : Row → List (Port × Fin 3)
  | .entry | .done | .invalid => []
  | .len _ t => [(.unread,t)]
  | .bitEnd _ => [(.markers,0)]
  | .bit _ t => [(.markers,2),(.unread,t)]
  | .rev j t => [(.left j,t)]

def rowFlag (s : Registers) (row : Row) : ℝ :=
  relu (registerVector s (.control row.source) +
    (row.conditions.map (fun c => tests s c.1 c.2)).sum - (row.conditions.length : ℝ))

def topTag : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

def heads (s : Registers) (p : Port) : Fin 3 :=
  topTag (readBit (registerVector s p.reg))

def chooseRow (pc : Control) (h : Port → Fin 3) : Row :=
  match pc with
  | .entry => .entry
  | .done => .done
  | .invalid => .invalid
  | .len j => .len j (h .unread)
  | .bit j => if h .markers = 0 then .bitEnd j else .bit j (h .unread)
  | .rev j => .rev j (h (.left j))

def chosenRow (s : ConstantParserPrefixCost.State ℝ) : Row :=
  chooseRow (encode s).pc (heads (encode s))

private theorem port_word (s : ConstantParserPrefixCost.State ℝ) (p : Port) :
    ∃ bs, registerVector (encode s) p.reg = bitStack bs := by
  cases p with
  | unread => exact ⟨s.unread, rfl⟩
  | markers => exact ⟨s.markers.map (fun _ => true), rfl⟩
  | left j =>
    change ∃ bs, (encode s).left j = bitStack bs
    rw [encoded_left]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨[], rfl⟩

theorem emptyHead_iff_heads_zero (s : ConstantParserPrefixCost.State ℝ) (p : Port) :
    emptyHead (registerVector (encode s) p.reg) = true ↔ heads (encode s) p = 0 := by
  obtain ⟨bs, hbs⟩ := port_word s p
  rw [heads, hbs, emptyHead_bitStack, readBit_bitStack]
  cases bs with
  | nil => decide
  | cons b bs => cases b <;> simp [topTag, Fin.ext_iff]

theorem markers_tag (s : ConstantParserPrefixCost.State ℝ) :
    heads (encode s) .markers = 0 ∨ heads (encode s) .markers = 2 := by
  change topTag (readBit (bitStack (s.markers.map (fun _ => true)))) = 0 ∨ _
  have h := readBit_bitStack (s.markers.map (fun _ => true))
  change topTag (readBit (bitStack (s.markers.map (fun _ => true)))) = 0 ∨
    topTag (readBit (bitStack (s.markers.map (fun _ => true)))) = 2
  rw [h]
  cases s.markers <;> simp [topTag]

theorem tests_encoded (s : ConstantParserPrefixCost.State ℝ) (p : Port) (t : Fin 3) :
    tests (encode s) p t = if t = heads (encode s) p then 1 else 0 := by
  obtain ⟨bs, hb⟩ := port_word s p
  rw [tests, heads, hb, readBit_bitStack]
  cases bs with
  | nil =>
    fin_cases t <;> norm_num [bitStack, Stack.detector_encode, Stack.top, topTag]
  | cons b bs =>
    cases b <;> fin_cases t <;> norm_num [bitStack, Stack.detector_encode, Stack.top, topTag, bitGlyph, Fin.ext_iff]

private theorem choose_source (pc : Control) (h : Port → Fin 3) : (chooseRow pc h).source = pc := by
  cases pc <;> simp only [chooseRow] <;> first | rfl | (split_ifs <;> rfl)

private theorem choose_iff (r : Row) (pc : Control) (h : Port → Fin 3)
    (hm : h .markers = 0 ∨ h .markers = 2) :
    r = chooseRow pc h ↔ r.source = pc ∧ ∀ c ∈ r.conditions, c.2 = h c.1 := by
  by_cases hs : r.source = pc
  · subst pc
    cases r <;> rcases hm with hzero | htwo <;>
      simp [Row.source, chooseRow, Row.conditions, *, eq_comm]
  · have hn : r ≠ chooseRow pc h := by
      intro he
      apply hs
      rw [he, choose_source]
    simp [hn, hs]

theorem chosenRow_source (s : ConstantParserPrefixCost.State ℝ) :
    (chosenRow s).source = (encode s).pc :=
  choose_source _ _

theorem chosenRow_conditions (s : ConstantParserPrefixCost.State ℝ) :
    ∀ c ∈ (chosenRow s).conditions, c.2 = heads (encode s) c.1 :=
  ((choose_iff (chosenRow s) _ _ (markers_tag s)).mp rfl).2

private theorem binaryFlag (pc : Prop) [Decidable pc] {α : Type} (ok : α → Prop)
    [DecidablePred ok] (cs : List α) :
    relu ((if pc then 1 else 0 : ℝ) +
      (cs.map (fun c => (if ok c then 1 else 0 : ℝ))).sum - (cs.length : ℝ)) =
      if pc ∧ (∀ c ∈ cs, ok c) then 1 else 0 := by
  classical
  let tot (l : List α) := (l.map (fun c => (if ok c then 1 else 0 : ℝ))).sum
  have bounds (l : List α) : (∀ c ∈ l, ok c) ∧ tot l = (l.length : ℝ) ∨
      (¬ ∀ c ∈ l, ok c) ∧ tot l ≤ (l.length : ℝ) - 1 := by
    induction l with
    | nil => exact Or.inl ⟨by simp, by simp [tot]⟩
    | cons a l ih =>
      change (∀ c ∈ a::l, ok c) ∧ (if ok a then 1 else 0 : ℝ) + tot l = _ ∨
        (¬∀ c ∈ a::l, ok c) ∧ (if ok a then 1 else 0 : ℝ) + tot l ≤ _
      simp only [List.forall_mem_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      by_cases ha : ok a
      · rw [if_pos ha]
        rcases ih with ⟨hp, hn⟩ | ⟨hp, hn⟩
        · exact Or.inl ⟨⟨ha, hp⟩, by linarith⟩
        · exact Or.inr ⟨fun h => hp h.2, by linarith⟩
      · rw [if_neg ha]
        rcases ih with ⟨_, hn⟩ | ⟨_, hn⟩ <;> exact Or.inr ⟨fun h => ha h.1, by linarith⟩
  change relu ((if pc then 1 else 0 : ℝ) + tot cs - (cs.length : ℝ)) = _
  rcases bounds cs with ⟨hy, he⟩ | ⟨hn, he⟩
  · rw [he]
    by_cases hp : pc
    · rw [if_pos hp, if_pos ⟨hp, hy⟩]; simp [Coconut.relu]
    · rw [if_neg hp, if_neg (fun h => hp h.1)]; simp [Coconut.relu]
  · have hfail : ¬ (pc ∧ ∀ c ∈ cs, ok c) := fun h => hn h.2
    rw [if_neg hfail]
    by_cases hp : pc <;> simp only [hp, if_true, if_false] <;>
      apply relu_of_nonpos <;> linarith

theorem rowFlags_spec (s : ConstantParserPrefixCost.State ℝ) (row : Row) :
    rowFlag (encode s) row = if row = chosenRow s then 1 else 0 := by
  classical
  unfold rowFlag
  simp only [registerVector, tests_encoded]
  rw [binaryFlag (row.source = (encode s).pc) (fun c : Port × Fin 3 => c.2 = heads (encode s) c.1)]
  have hm := choose_iff row (encode s).pc (heads (encode s)) (markers_tag s)
  by_cases h : row = chosenRow s
  · rw [if_pos h, if_pos (hm.mp h)]
  · rw [if_neg h, if_neg (fun hrow => h (hm.mpr hrow))]


end
end Coconut.EncodedParserGates

noncomputable section
namespace Coconut.EncodedParserGates
open EncodedConstantParser FiniteCircuit

/-- Possible outputs for a single coordinate in the fixed parser table. -/
inductive Instruction
  | keep | clear | unit | copyConstant | stop
  | pop (b : Bool) | push (d : Fin 4)

def instruction (r : Row) : Reg → Instruction
  | .carrier | .constant | .fingerprint => .keep
  | .control q => if q = r.target then .unit else .clear
  | .unread => match r with
    | .entry => .copyConstant
    | .len _ t | .bit _ t => if t = 0 then .keep else .pop (t = 2)
    | _ => .keep
  | .markers => match r with
    | .entry => .clear
    | .len _ t => if t = 2 then .push (bitGlyph true) else .keep
    | .bit _ t => if t = 0 then .keep else .pop true
    | _ => .keep
  | .left k => match r with
    | .entry => .clear
    | .bit j t => if k = j ∧ t ≠ 0 then .push (bitGlyph (t = 2)) else .keep
    | .rev j t => if k = j ∧ t ≠ 0 then .pop (t = 2) else .keep
    | _ => .keep
  | .right k => match r with
    | .entry => .clear
    | .bitEnd j => if k = j then .stop else .keep
    | .rev j t => if k = j then .push (if t = 0 then glyph .plus else bitGlyph (t = 2)) else .keep
    | _ => .keep

def qdigit (d : Fin 4) : ℚ := (d.val : ℚ) + 1

def Instruction.coeffs (i : Reg) : Instruction → Reg → ℚ
  | .keep => basis i
  | .clear => 0
  | .unit => basis .carrier
  | .copyConstant => basis .constant
  | .stop => (4 / 10 : ℚ) • basis .carrier
  | .pop b => (10 : ℚ) • basis i - qdigit (bitGlyph b) • basis .carrier
  | .push d => (1 / 10 : ℚ) • (qdigit d • basis .carrier + basis i)

def candidateRow (r : Row) (i : Reg) : Reg → ℚ := (instruction r i).coeffs i

def deltaRow (r : Row) (i : Reg) : Reg → ℚ := candidateRow r i - basis i

def Instruction.value (s : Registers) (i : Reg) : Instruction → ℝ
  | .keep => registerVector s i
  | .clear => 0
  | .unit => 1
  | .copyConstant => s.constant
  | .stop => pushSymbol .stop 0
  | .pop b => popBit b (registerVector s i)
  | .push d => (Stack.digit d + registerVector s i) / Stack.base 4

@[simp] theorem candidateRow_eval (r : Row) (i : Reg) (s : Registers) :
    dot (candidateRow r i) (registerVector s) = (instruction r i).value s i := by
  unfold candidateRow
  cases instruction r i <;>
    norm_num [Instruction.coeffs, Instruction.value, popBit, pushSymbol, glyph, registerVector,
      Stack.base, Stack.digit, qdigit, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  all_goals ring

structure RegistersBounded (s : Registers) : Prop where
  constant : 0 ≤ s.constant ∧ s.constant ≤ Stack.cap 4
  unread : 0 ≤ s.unread ∧ s.unread ≤ Stack.cap 4
  markers : 0 ≤ s.markers ∧ s.markers ≤ Stack.cap 4
  left : ∀ j, 0 ≤ s.left j ∧ s.left j ≤ Stack.cap 4
  right : ∀ j, 0 ≤ s.right j ∧ s.right j ≤ Stack.cap 4

private theorem instruction_stack_bound (s : Registers) (hs : RegistersBounded s) (i : Reg)
    (hi : 0 ≤ registerVector s i ∧ registerVector s i ≤ Stack.cap 4) (v : Instruction) :
    |v.value s i - registerVector s i| ≤ 5 := by
  have hc := hs.constant
  norm_num [Stack.cap, Stack.base] at hi hc
  cases v with
  | pop b =>
    have h0 := Stack.digit_pos (bitGlyph b)
    have h1 := Stack.digit_le (bitGlyph b)
    apply abs_le.mpr
    norm_num [Instruction.value, popBit, Stack.base] at *
    constructor <;> linarith
  | push d =>
    have h0 := Stack.digit_pos d
    have h1 := Stack.digit_le d
    apply abs_le.mpr
    norm_num [Instruction.value, Stack.base] at *
    constructor <;> linarith
  | keep | clear | unit | copyConstant | stop =>
    norm_num [Instruction.value, pushSymbol, glyph, Stack.digit, Stack.base, show ((3 : Fin 4) : ℕ) = 3 from rfl] <;>
      rw [abs_le] <;> constructor <;> linarith

theorem deltaRow_bound (s : Registers) (hs : RegistersBounded s) (r : Row) (i : Reg) :
    |dot (deltaRow r i) (registerVector s)| ≤ 5 := by
  simp only [deltaRow, dot_sub, dot_basis, candidateRow_eval]
  cases i with
  | carrier | constant | fingerprint => simp [instruction, Instruction.value]
  | control q =>
    simp only [instruction]; split <;> simp only [Instruction.value, registerVector] <;>
      split <;> norm_num
  | unread => exact instruction_stack_bound s hs .unread hs.unread _
  | markers => exact instruction_stack_bound s hs .markers hs.markers _
  | left j => exact instruction_stack_bound s hs (.left j) (hs.left j) _
  | right j => exact instruction_stack_bound s hs (.right j) (hs.right j) _

private theorem zero_cap : 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ Stack.cap 4 :=
  ⟨le_rfl, Stack.cap_nonneg 4⟩

theorem encode_bounded (s : ConstantParserPrefixCost.State ℝ) :
    RegistersBounded (EncodedConstantParser.encode s) := by
  constructor
  · exact Stack.encode_bounds _
  · exact Stack.encode_bounds _
  · exact Stack.encode_bounds _
  · intro j; rw [encoded_left]; split
    · exact Stack.encode_bounds _
    · exact zero_cap
  · intro j; rw [encoded_right]; split
    · exact Stack.encode_bounds _
    · rw [List.getElem?_map]
      cases s.completedRev.reverse[j.val]? with
      | none => exact zero_cap
      | some ss => exact Stack.encode_bounds _

end Coconut.EncodedParserGates

namespace Coconut.EncodedParserGates

open FiniteCircuit
open scoped BigOperators

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- A positive and a negative ReLU for each branch and destination. -/
abbrev GateUnit (ρ ι : Type*) := (ρ × ι) ⊕ (ρ × ι)

private def signedOutput (i : ι) : GateUnit ρ ι → ℚ :=
  Sum.elim (fun p => basis i p.2) (fun p => -basis i p.2)

private theorem signedOutput_dot (i : ι) (v : GateUnit ρ ι → ℝ) :
    dot (signedOutput i) v = ∑ r, (v (.inl (r, i)) - v (.inr (r, i))) := by
  simp [dot, signedOutput, basis, Fintype.sum_sum_type, Fintype.sum_prod_type,
    apply_ite, sub_eq_add_neg, Finset.sum_add_distrib]

/-- All outputs retain their old value and add the selected branch differences. -/
def gateLayer (carrier : ι) (flag : ρ → ι) (delta : ρ → ι → ι → ℚ) :
    Layer ι (GateUnit ρ ι) where
  writes := Finset.univ
  linear := basis
  reluInput := Sum.elim
    (fun p => delta p.1 p.2 + (5 : ℚ) • (basis (flag p.1) - basis carrier))
    (fun p => -delta p.1 p.2 + (5 : ℚ) • (basis (flag p.1) - basis carrier))
  reluOutput := signedOutput

theorem gateLayer_eval (carrier : ι) (flag : ρ → ι) (delta : ρ → ι → ι → ℚ)
    (x : ι → ℝ) (hc : x carrier = 1) (i : ι) :
    evalLayer (gateLayer carrier flag delta) x i =
      x i + ∑ r, gate 5 (dot (delta r i) x) (x (flag r)) := by
  simp only [evalLayer, gateLayer, Finset.mem_univ, if_true, dot_basis, signedOutput_dot]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simp [gate, hc]

def padLayerLeft (η : Type*) [Fintype η] {κ : Type*} [Fintype κ]
    (L : Layer ι κ) : Layer ι (κ ⊕ η) where
  writes := L.writes
  linear := L.linear
  reluInput := Sum.elim L.reluInput (fun _ => 0)
  reluOutput i := Sum.elim (L.reluOutput i) (fun _ => 0)

def padLayerRight (η : Type*) [Fintype η] {κ : Type*} [Fintype κ]
    (L : Layer ι κ) : Layer ι (η ⊕ κ) where
  writes := L.writes
  linear := L.linear
  reluInput := Sum.elim (fun _ => 0) L.reluInput
  reluOutput i := Sum.elim (fun _ => 0) (L.reluOutput i)

@[simp] theorem padLayerLeft_eval (η : Type*) [Fintype η] {κ : Type*} [Fintype κ]
    (L : Layer ι κ) (x : ι → ℝ) : evalLayer (padLayerLeft η L) x = evalLayer L x := by
  funext i
  simp [evalLayer, padLayerLeft, dot, Fintype.sum_sum_type]

@[simp] theorem padLayerRight_eval (η : Type*) [Fintype η] {κ : Type*} [Fintype κ]
    (L : Layer ι κ) (x : ι → ℝ) : evalLayer (padLayerRight η L) x = evalLayer L x := by
  funext i
  simp [evalLayer, padLayerRight, dot, Fintype.sum_sum_type]

end Coconut.EncodedParserGates

namespace Coconut.EncodedParserGates

open EncodedConstantParser FiniteCircuit

/-- Scratch coordinates hold the old-stack detectors and the selected row. -/
inductive Slot
  | reg (i : Reg)
  | test (p : Port) (top : Fin 3)
  | flag (r : Row)
  deriving DecidableEq, Fintype

abbrev DetectorNeuron := (Port × Fin 3) ⊕ (Port × Fin 3)

def liftRegisters (s : Registers) : Slot → ℝ
  | .reg i => registerVector s i
  | .test _ _ | .flag _ => 0

/-- For `k = j+1` the unclipped threshold at alphabet size four
is `18 * z - (9*j+4)/5`. The second ReLU subtracts the excess over 1. -/
def thresholdInput (p : Port) (j : Fin 3) (upper : Bool) : Slot → ℚ :=
  (18 : ℚ) • basis (.reg p.reg) -
    (((9 * (j.val : ℚ) + 4) / 5) + if upper then 1 else 0) • basis (.reg .carrier)

def thresholdOutput (p : Port) (j : Fin 3) : DetectorNeuron → ℚ :=
  basis (.inl (p, j)) - basis (.inr (p, j))

/-- The detector matrix writes only the old-stack test scratch slots. -/
def detectorLayer : FiniteCircuit.Layer Slot DetectorNeuron where
  writes := Finset.univ.image fun p : Port × Fin 3 => Slot.test p.1 p.2
  linear
    | .test _ t => if t = 0 then basis (.reg .carrier) else 0
    | _ => 0
  reluInput
    | .inl (p, j) => thresholdInput p j false
    | .inr (p, j) => thresholdInput p j true
  reluOutput
    | .test p t =>
      if t = 0 then -thresholdOutput p 0
      else if t = 1 then thresholdOutput p 0 - thresholdOutput p 1
      else thresholdOutput p 1 - thresholdOutput p 2
    | _ => 0

private theorem thresholdOutput_correct (x : Slot → ℝ) (hc : x (.reg .carrier) = 1)
    (p : Port) (j : Fin 3) :
    dot (thresholdOutput p j) (fun n => relu (dot (detectorLayer.reluInput n) x)) =
      Stack.threshold 4 (j.val + 1) (x (.reg p.reg)) := by
  have hcap : Stack.cap 4 = (4 : ℝ) / 9 := by norm_num [Stack.cap, Stack.base]
  simp [thresholdOutput, detectorLayer, thresholdInput, hc, Stack.threshold, Stack.base, hcap, clip]
  congr 1 <;> congr 1 <;> ring

theorem detectorLayer_correct (x : Slot → ℝ) (hc : x (.reg .carrier) = 1)
    (p : Port) (t : Fin 3) :
    evalLayer detectorLayer x (.test p t) = Stack.detector 4 t.val (x (.reg p.reg)) := by
  have htest : Slot.test p t ∈ detectorLayer.writes := by simp [detectorLayer]
  simp only [evalLayer, if_pos htest]
  change dot (if t = 0 then basis (.reg .carrier) else 0) x +
    dot (if t = 0 then -thresholdOutput p 0
         else if t = 1 then thresholdOutput p 0 - thresholdOutput p 1
         else thresholdOutput p 1 - thresholdOutput p 2)
      (fun n => relu (dot (detectorLayer.reluInput n) x)) = _
  fin_cases t <;> simp [Stack.detector, hc, thresholdOutput_correct x hc p, sub_eq_add_neg]

@[simp] theorem detectorLayer_keeps (x : Slot → ℝ) (i : Reg) :
    evalLayer detectorLayer x (.reg i) = x (.reg i) := by
  simp [evalLayer, detectorLayer]

private def testSum (cs : List (Port × Fin 3)) : Slot → ℚ :=
  (cs.map fun c => basis (.test c.1 c.2)).sum

private theorem dot_testSum (cs : List (Port × Fin 3)) (x : Slot → ℝ) :
    dot (testSum cs) x = (cs.map fun c => x (.test c.1 c.2)).sum := by
  induction cs with
  | nil => simp [testSum]
  | cons c cs ih => simpa [testSum] using congrArg (x (.test c.1 c.2) + ·) ih

def selectorInput (r : Row) : Slot → ℚ :=
  basis (.reg (.control r.source)) + testSum r.conditions -
    (r.conditions.length : ℚ) • basis (.reg .carrier)

/-- Selector neurons implement the conjunction of the old control and the
required old-stack detector bits with one ReLU per row. -/
def selectorLayer : FiniteCircuit.Layer Slot Row where
  writes := Finset.univ.image Slot.flag
  linear := 0
  reluInput := selectorInput
  reluOutput
    | .flag r => basis r
    | _ => 0

private theorem selectorLayer_eval (x : Slot → ℝ) (r : Row) :
    evalLayer selectorLayer x (.flag r) = relu (dot (selectorInput r) x) := by
  simp [evalLayer, selectorLayer]

theorem selectorLayer_correct (s : Registers) (r : Row) :
    evalLayer selectorLayer (evalLayer detectorLayer (liftRegisters s)) (.flag r) = rowFlag s r := by
  rw [selectorLayer_eval]
  have hc : liftRegisters s (.reg .carrier) = 1 := rfl
  simp only [selectorInput, dot_sub, dot_add, dot_basis, dot_smul, dot_testSum, Rat.cast_natCast,
    detectorLayer_keeps, detectorLayer_correct (liftRegisters s) hc, mul_one, liftRegisters,
    tests, rowFlag, show registerVector s .carrier = 1 from rfl]

@[simp] theorem selectorLayer_keeps (x : Slot → ℝ) (i : Reg) :
    evalLayer selectorLayer x (.reg i) = x (.reg i) := by
  simp [evalLayer, selectorLayer]

end Coconut.EncodedParserGates

namespace Coconut.EncodedParserGates

open EncodedConstantParser FiniteCircuit

@[simp] private theorem instruction_value_ite (s : Registers) (i : Reg) (p : Prop) [Decidable p]
    (a b : Instruction) :
    (if p then a else b).value s i = if p then a.value s i else b.value s i := by
  split <;> rfl

private theorem chosenCandidate (s : Registers)
    (hm : emptyHead s.markers = true ↔ heads s .markers = 0)
    (hl : ∀ j, emptyHead (s.left j) = true ↔ heads s (.left j) = 0)
    (i : Reg) :
    dot (candidateRow (chooseRow s.pc (heads s)) i) (registerVector s) =
      registerVector (step s) i := by
  rw [candidateRow_eval]
  cases hpc : s.pc with
  | entry | done | invalid =>
    cases i <;> simp [step, hpc, chooseRow, instruction, Row.target, registerVector] <;> simp [Instruction.value, registerVector]
    all_goals split_ifs with h <;> simp [h]
  | len j =>
    cases hread : readBit s.unread with
    | none =>
      cases i <;> simp [step, hpc, hread, chooseRow, heads, Port.reg, topTag,
        Row.target, instruction, registerVector] <;> simp [Instruction.value, registerVector]
    | some b =>
      cases b <;> cases i <;> simp [step, hpc, hread, chooseRow, heads, Port.reg, topTag,
        Row.target, instruction, registerVector, pushBit] <;> simp [Instruction.value, registerVector]
  | bit j =>
    cases hmark : emptyHead s.markers with
    | true =>
      have htop : heads s .markers = 0 := hm.mp hmark
      cases i <;> simp [step, hpc, hmark, htop, chooseRow, instruction, Row.target,
        registerVector, setAt] <;> simp [Instruction.value, registerVector]
    | false =>
      have htop : heads s .markers ≠ 0 := by
        intro h
        simpa [hmark] using hm.mpr h
      have hrow : chooseRow (.bit j) (heads s) = .bit j (heads s .unread) := by
        simp [chooseRow, htop]
      rw [hrow]
      cases hread : readBit s.unread with
      | none =>
        cases i <;> simp [step, hpc, hmark, hread, heads, Port.reg, topTag,
          Row.target, instruction, registerVector] <;> simp [Instruction.value, registerVector]
      | some b =>
        cases b <;> cases i <;> simp [step, hpc, hmark, hread, heads, Port.reg,
          topTag, Row.target, instruction, registerVector, setAt, pushBit] <;> simp [Instruction.value, registerVector] <;> split <;> simp_all
  | rev j =>
    cases hread : readBit (s.left j) with
    | none =>
      have htop : heads s (.left j) = 0 := by simp [heads, Port.reg, registerVector, hread, topTag]
      have he := (hl j).mpr htop
      cases i <;> simp [step, hpc, he, htop, chooseRow, Row.target, instruction,
        registerVector, setAt, pushSymbol] <;> simp [Instruction.value, registerVector]
      split <;> simp_all
    | some b =>
      cases b <;>
        have htop : heads s (.left j) ≠ 0 := by
          simp [heads, Port.reg, registerVector, hread, topTag, Fin.ext_iff]
      all_goals
        have he : emptyHead (s.left j) = false :=
          Bool.eq_false_of_not_eq_true fun ht => htop ((hl j).mp ht)
        cases i <;> simp [step, hpc, he, hread, chooseRow, heads, Port.reg, topTag, Row.target,
          instruction, registerVector, setAt, pushSymbol, glyph] <;> simp [Instruction.value, registerVector] <;> split <;> simp_all

theorem chosenCandidate_correct (s : ConstantParserPrefixCost.State ℝ) (i : Reg) :
    dot (candidateRow (chosenRow s) i) (registerVector (encode s)) =
      registerVector (step (encode s)) i := by
  apply chosenCandidate
  · exact emptyHead_iff_heads_zero s .markers
  · intro j
    exact emptyHead_iff_heads_zero s (.left j)

end Coconut.EncodedParserGates

namespace Coconut.EncodedParserGates

open FiniteCircuit

private def regEmbedding : Reg ↪ Slot where
  toFun := Slot.reg
  inj' := fun _ _ h => Slot.reg.inj h

private def onRegisters (a : Reg → ℚ) : Slot → ℚ
  | .reg i => a i
  | .test _ _ | .flag _ => 0

private theorem dot_onRegisters (a : Reg → ℚ) (x : Slot → ℝ) :
    dot (onRegisters a) x = dot a (fun i => x (.reg i)) := by
  unfold dot
  calc
    _ = ∑ i ∈ (Finset.univ : Finset Reg).map regEmbedding, (onRegisters a i : ℝ) * x i := by
      symm
      apply Finset.sum_subset (fun _ _ => Finset.mem_univ _)
      intro i _ hi
      cases i with
      | reg i => exact False.elim (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      | test | flag => simp [onRegisters]
    _ = _ := by
      rw [Finset.sum_map]
      rfl

/-- The selected update uses only old registers. Test and flag scratch
positions are cleared by the final linear commit. -/
def writebackLayer : Layer Slot (GateUnit Row Slot) :=
  gateLayer (.reg .carrier) Slot.flag fun r i =>
    match i with
    | .reg j => onRegisters (deltaRow r j)
    | .test _ _ | .flag _ => 0

private noncomputable def beforeWriteback (s : EncodedConstantParser.Registers) : Slot → ℝ :=
  evalLayer selectorLayer (evalLayer detectorLayer (liftRegisters s))

private theorem beforeWriteback_register (s : EncodedConstantParser.Registers) (i : Reg) :
    beforeWriteback s (.reg i) = registerVector s i := by
  simp [beforeWriteback, liftRegisters]

theorem writebackLayer_correct (s : ConstantParserPrefixCost.State ℝ) (i : Reg) :
    evalLayer writebackLayer (beforeWriteback (EncodedConstantParser.encode s)) (.reg i) =
      registerVector (EncodedConstantParser.step (EncodedConstantParser.encode s)) i := by
  have hc : beforeWriteback (EncodedConstantParser.encode s) (.reg .carrier) = 1 :=
    beforeWriteback_register _ _
  rw [writebackLayer, gateLayer_eval _ _ _ _ hc]
  simp only [dot_onRegisters, beforeWriteback_register]
  have hf (r : Row) : beforeWriteback (EncodedConstantParser.encode s) (.flag r) =
      if r = chosenRow s then 1 else 0 := (selectorLayer_correct _ r).trans (rowFlags_spec s r)
  simp_rw [hf]
  rw [Finset.sum_eq_single (chosenRow s)]
  · rw [if_pos rfl, gate_one, deltaRow, dot_sub, dot_basis]
    linarith [chosenCandidate_correct s i]
  · intro r _ hr
    rw [if_neg hr, gate_zero (deltaRow_bound _ (encode_bounded s) r i)]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

abbrev ParserNeuron := DetectorNeuron ⊕ (Row ⊕ GateUnit Row Slot)

def parserLayers : List (Layer Slot ParserNeuron) :=
  [padLayerLeft (Row ⊕ GateUnit Row Slot) detectorLayer,
   padLayerRight DetectorNeuron (padLayerLeft (GateUnit Row Slot) selectorLayer),
   padLayerRight DetectorNeuron (padLayerRight Row writebackLayer)]

def parserCommit : Slot → Option Slot
  | .reg i => some (.reg i)
  | .test _ _ | .flag _ => none

noncomputable def slotIndex : Slot ≃ Fin (Fintype.card Slot) := Fintype.equivFin Slot

noncomputable def neuronIndex : ParserNeuron ≃ Fin (Fintype.card ParserNeuron) :=
  Fintype.equivFin ParserNeuron

/-- A fixed four-group rational FFN program. The first three groups
compute test bits, row flags and updates. The last group clears scratch. -/
noncomputable def parserProgram : Circuit.Program (Fintype.card Slot) (Fintype.card ParserNeuron) :=
  ⟨parserLayers.map (lower slotIndex neuronIndex), lowerCommit slotIndex parserCommit⟩

noncomputable def parserInput (s : EncodedConstantParser.Registers) : Vec (Fintype.card Slot) :=
  FiniteCircuit.encode slotIndex (liftRegisters s)

theorem parserGate_step_correct (s : ConstantParserPrefixCost.State ℝ) :
    Circuit.eval parserProgram (parserInput (EncodedConstantParser.encode s)) =
      parserInput (EncodedConstantParser.step (EncodedConstantParser.encode s)) := by
  unfold Circuit.eval parserProgram parserInput
  rw [lower_run, lower_commit]
  apply congrArg (FiniteCircuit.encode slotIndex)
  funext i
  cases i with
  | reg j =>
    simpa only [parserCommit, run, parserLayers, padLayerLeft_eval, padLayerRight_eval,
      liftRegisters, beforeWriteback] using writebackLayer_correct s j
  | test | flag => rfl

theorem parserGate_refines (s : ConstantParserPrefixCost.State ℝ)
    (hs : EncodedConstantParser.validIndex s) :
    Circuit.eval parserProgram (parserInput (EncodedConstantParser.encode s)) =
      parserInput (EncodedConstantParser.encode (ConstantParserPrefixCost.step s)) := by
  rw [parserGate_step_correct, EncodedConstantParser.encoded_step_refines s hs]

theorem parserGroup_count : (Circuit.compile parserProgram).length = 4 := by
  rw [Circuit.compile_length]
  rfl

/-- One physical parser pass on paired feedback. A positive common
carrier and positive normalization constants give a new common carrier.
The parser computation blocks use zero attention output. -/
theorem parserGate_forward {t : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : Fin (parserProgram.layers.length + 1) → Cache t 1)
    {c : ℝ} (hc : 0 < c) (s : ConstantParserPrefixCost.State ℝ) :
    ∃ c' : ℝ, 0 < c' ∧
      (Circuit.execute eps K parserProgram past
          (c • pair (parserInput (EncodedConstantParser.encode s)))).1 =
        c' • pair (parserInput (EncodedConstantParser.step (EncodedConstantParser.encode s))) := by
  have hp : 0 < Fintype.card Slot := Fintype.card_pos_iff.mpr ⟨Slot.reg .carrier⟩
  refine ⟨Groups.runScale eps K (Circuit.compile parserProgram) c
    (parserInput (EncodedConstantParser.encode s)), Groups.runScale_pos eps K heps hK _ hc _, ?_⟩
  rw [Circuit.execute_correct hp eps K heps hK parserProgram past hc, parserGate_step_correct]

end Coconut.EncodedParserGates

namespace Coconut.EncodedParserGates

open EncodedConstantParser

@[simp] theorem parserInput_register (s : Registers) (i : Reg) :
    parserInput s (slotIndex (.reg i)) = registerVector s i := by
  simp [parserInput, FiniteCircuit.encode, liftRegisters]

/-- Normalizing by the physical output carrier recovers every committed
register. Its paired negative coordinate is the additive inverse. -/
theorem parserGate_readback {t : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : Fin (parserProgram.layers.length + 1) → Cache t 1)
    {c : ℝ} (hc : 0 < c) (s : ConstantParserPrefixCost.State ℝ) (i : Reg) :
    let y := (Circuit.execute eps K parserProgram past (c • pair (parserInput (encode s)))).1
    let h := slotIndex (.reg .carrier)
    let j := slotIndex (.reg i)
    0 < y (.inl h) ∧ y (.inl j) / y (.inl h) = registerVector (step (encode s)) i ∧
      y (.inr j) = -y (.inl j) := by
  dsimp only
  obtain ⟨scale, hscale, hout⟩ := parserGate_forward eps K heps hK past hc s
  rw [hout]
  simp [Pi.smul_apply, smul_eq_mul, hscale, ne_of_gt hscale,
    show registerVector (step (encode s)) .carrier = 1 from rfl]

private def sample (phase : ConstantParserPrefixCost.Phase) (unread : List Bool)
    (markers : List Unit) (completed : Nat) : ConstantParserPrefixCost.State ℝ :=
  ⟨[false, true], 17, phase, unread, markers, [], [.stop], List.replicate completed [], 0⟩

example :
    chosenRow (sample .len [] [] 0) = .len 0 0 ∧
    chosenRow (sample .len [false] [] 0) = .len 0 1 := by
  change Row.len 0 (topTag (readBit (bitStack []))) = _ ∧
    Row.len 0 (topTag (readBit (bitStack [false]))) = _
  simp [topTag]

example (unread : List Bool) : chosenRow (sample .bit unread [] 0) = .bitEnd 0 := by
  change (if topTag (readBit (bitStack [])) = 0 then Row.bitEnd 0
    else Row.bit 0 (topTag (readBit (bitStack unread)))) = _
  simp [topTag]

example :
    (chosenRow (sample .rev [] [] 0)).target = .len 1 ∧
    (chosenRow (sample .rev [] [] 5)).target = .done := by
  change (Row.rev 0 (topTag (readBit (bitStack [])))).target = .len 1 ∧
    (Row.rev 5 (topTag (readBit (bitStack [])))).target = .done
  simp [topTag, Row.target, nextField]

example :
    let s := sample .rev [] [] 5
    let y := Circuit.eval parserProgram (parserInput (encode s))
    y (slotIndex (.reg (.control .done))) = 1 ∧
      y (slotIndex (.reg (.right 5))) = symbolStack [.plus, .stop] ∧
      y (slotIndex (.reg .fingerprint)) = 17 ∧
      y (slotIndex (.flag (.rev 5 0))) = 0 := by
  dsimp only
  have hv : validIndex (sample .rev [] [] 5) := by
    change 5 < 6
    decide
  rw [parserGate_refines _ hv]
  simp only [parserInput_register]
  refine ⟨?_, ?_, rfl, ?_⟩
  · change (if Control.done = controlOf (ConstantParserPrefixCost.step (sample .rev [] [] 5)).phase
        (ConstantParserPrefixCost.step (sample .rev [] [] 5)).completedRev.length then (1 : ℝ) else 0) = 1
    rfl
  · rfl
  · simp [parserInput, FiniteCircuit.encode, liftRegisters]

example (s : ConstantParserPrefixCost.State ℝ) (h : (encode s).pc = .done) :
    Circuit.eval parserProgram (parserInput (encode s)) = parserInput (encode s) := by
  rw [parserGate_step_correct, step_done _ h]

end Coconut.EncodedParserGates
