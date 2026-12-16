import Coconut.F4ReturnInitPC
import Coconut.F4RealRatioLoop
import Coconut.BootSampleNetwork
import Coconut.BosBounds
import Coconut.F4SquareProductGates
import Coconut.EncodedParserGates
import Coconut.SeedCounter
import Coconut.Prefill
import Coconut.EncodedConstantParser

/-! F.4 arithmetic feedback. The exact-real calculation uses a fixed-depth group
list. A legal base-ten countdown is tested and popped by the network itself.
Logical coordinates are read after dividing by the positive feedback carrier. -/
namespace Coconut.F4FixedFeedbackSchedule

open FiniteCircuit F4SquareProductGates
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false in
inductive Stage
  | loop | square | plus | minus | writeback | ordinary
  deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency false in
inductive Reg
  | carrier | x | y | rounds | squareBudget | productBudget | remaining
  | a | h | f | squareResult | plusResult | productResult
  deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency false in
inductive Work
  | hasRound | hasRefinement | fold | average | difference | clipX | clipY
  deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency false in
inductive Row
  | start | finish | refine | saveSquare | savePlus | saveProduct | writeback
  deriving DecidableEq, Fintype

inductive Slot (p : ℕ)
  | reg (r : Reg) | pc (q : Stage) | work (w : Work) | flag (r : Row) | kept (i : Fin p)
  deriving DecidableEq, Fintype

structure State where
  stage : Stage
  rounds : ℕ
  squareBudget : ℕ
  productBudget : ℕ
  remaining : ℕ
  x : ℝ
  y : ℝ
  work : SquareState
  squareResult : ℝ
  plusResult : ℝ
  productResult : ℝ

def entry (u rounds : ℕ) (x y : ℝ) : State :=
  ⟨.loop, rounds, squarePrecision u, productPrecision u, 0, x, y, ⟨0, 0, 0⟩, 0, 0, 0⟩

def plusArg (x y : ℝ) : ℝ := (y + (1 + x) / 2) / 2
def minusArg (x y : ℝ) : ℝ := (relu (y - (1 + x) / 2) + relu ((1 + x) / 2 - y)) / 2

def clipResult (s : State) : State :=
  { s with stage := .loop, x := clip s.squareResult, y := clip (2 * s.productResult), work := ⟨0, 0, 0⟩, squareResult := 0, plusResult := 0, productResult := 0 }

def State.read (s : State) : Reg → ℝ
  | .carrier => 1
  | .x => s.x
  | .y => s.y
  | .rounds => SeedCounter.code s.rounds
  | .squareBudget => SeedCounter.code s.squareBudget
  | .productBudget => SeedCounter.code s.productBudget
  | .remaining => SeedCounter.code s.remaining
  | .a => s.work.a
  | .h => s.work.h
  | .f => s.work.f
  | .squareResult => s.squareResult
  | .plusResult => s.plusResult
  | .productResult => s.productResult

def render {p : ℕ} (s : State) (kept : Vec p) : Slot p → ℝ
  | .reg r => s.read r
  | .pc q => if s.stage = q then 1 else 0
  | .work _ | .flag _ => 0
  | .kept i => kept i

def action (s : State) : Option Row :=
  match s.stage with
  | .loop => some (if s.rounds = 0 then .finish else .start)
  | .square => some (if s.remaining = 0 then .saveSquare else .refine)
  | .plus => some (if s.remaining = 0 then .savePlus else .refine)
  | .minus => some (if s.remaining = 0 then .saveProduct else .refine)
  | .writeback => some .writeback
  | .ordinary => none

def applyRow (r : Row) (s : State) : State :=
  match r with
  | .start => { s with stage := .square, rounds := s.rounds - 1, remaining := s.squareBudget, work := squareInit s.x }
  | .finish => { s with stage := .ordinary }
  | .refine => { s with remaining := s.remaining - 1, work := squareStep s.work }
  | .saveSquare => { s with stage := .plus, remaining := s.productBudget, squareResult := s.work.f, work := squareInit (plusArg s.x s.y) }
  | .savePlus => { s with stage := .minus, remaining := s.productBudget, plusResult := s.work.f, work := squareInit (minusArg s.x s.y) }
  | .saveProduct => { s with stage := .writeback, productResult := s.plusResult - s.work.f }
  | .writeback => clipResult s

def step (s : State) : State :=
  match action s with
  | some r => applyRow r s
  | none => s

def State.Valid (s : State) : Prop :=
  (∀ r, r ≠ .productResult → s.read r ∈ Set.Icc (0 : ℝ) 1) ∧ |s.productResult| ≤ 1

private theorem code_mem (n : ℕ) : SeedCounter.code n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(SeedCounter.code_bounds n).1, (SeedCounter.code_bounds n).2.le.trans (by norm_num)⟩

private theorem counter_test (n : ℕ) :
    SeedCounter.nonempty (SeedCounter.code n) = (if n = 0 then 0 else 1) := by
  cases n with
  | zero => exact SeedCounter.nonempty_zero
  | succ n => simpa using SeedCounter.nonempty_succ n

private theorem counter_pop (n : ℕ) (hn : n ≠ 0) :
    10 * SeedCounter.code n - 1 = SeedCounter.code (n - 1) := by
  cases n with
  | zero => contradiction
  | succ n => simpa using SeedCounter.pop n

private theorem clip_mem (z : ℝ) : clip z ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hz : z ≤ 0
  · simp [clip_of_nonpos hz]
  by_cases ho : 1 ≤ z
  · simp [clip_of_one_le ho]
  simpa [clip, relu_of_nonneg (le_of_not_ge hz), relu_of_nonpos (by linarith : z - 1 ≤ 0)]
    using (show z ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)

theorem minusArg_eq (x y : ℝ) : minusArg x y = |y - (1 + x) / 2| / 2 := by
  unfold minusArg
  have h : (1 + x) / 2 - y = -(y - (1 + x) / 2) := by ring
  rw [h]
  by_cases hz : 0 ≤ y - (1 + x) / 2
  · rw [relu_of_nonneg hz, relu_of_nonpos (neg_nonpos.mpr hz), abs_of_nonneg hz, add_zero]
  · rw [relu_of_nonpos (le_of_not_ge hz), relu_of_nonneg (by linarith),
      abs_of_nonpos (le_of_not_ge hz), zero_add]

private theorem argument_bounds {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : plusArg x y ∈ Set.Icc (0 : ℝ) 1 ∧
      minusArg x y ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have h := abs_le.mpr (show -1 ≤ y - (1 + x) / 2 ∧ y - (1 + x) / 2 ≤ 1 from
    ⟨by linarith, by linarith⟩)
  have hn := abs_nonneg (y - (1 + x) / 2)
  rw [minusArg_eq]
  exact ⟨⟨by unfold plusArg; linarith, by unfold plusArg; linarith⟩,
    ⟨by linarith, by linarith⟩⟩

private def reg {p : ℕ} (r : Reg) : Slot p → ℚ := basis (.reg r)
private def pc {p : ℕ} (q : Stage) : Slot p → ℚ := basis (.pc q)
private def aux {p : ℕ} (w : Work) : Slot p → ℚ := basis (.work w)


set_option backward.isDefEq.respectTransparency false in
inductive TestUnit
  | outerLow | outerHigh | innerLow | innerHigh | foldFirst | foldSecond
  | diffPos | diffNeg | xLow | xHigh | yLow | yHigh
  deriving DecidableEq, Fintype

private def testInput {p : ℕ} : TestUnit → Slot p → ℚ
  | .outerLow => (18 : ℚ) • reg .rounds - (4 / 5 : ℚ) • reg .carrier
  | .outerHigh => (18 : ℚ) • reg .rounds - (9 / 5 : ℚ) • reg .carrier
  | .innerLow => (18 : ℚ) • reg .remaining - (4 / 5 : ℚ) • reg .carrier
  | .innerHigh => (18 : ℚ) • reg .remaining - (9 / 5 : ℚ) • reg .carrier
  | .foldFirst => reg .h - (1 / 2 : ℚ) • reg .a
  | .foldSecond => reg .h - reg .a
  | .diffPos => reg .y - (1 / 2 : ℚ) • (reg .carrier + reg .x)
  | .diffNeg => (1 / 2 : ℚ) • (reg .carrier + reg .x) - reg .y
  | .xLow => reg .squareResult
  | .xHigh => reg .squareResult - reg .carrier
  | .yLow => (2 : ℚ) • reg .productResult
  | .yHigh => (2 : ℚ) • reg .productResult - reg .carrier

private def testOutput : Work → TestUnit → ℚ
  | .hasRound => basis .outerLow - basis .outerHigh
  | .hasRefinement => basis .innerLow - basis .innerHigh
  | .fold => -basis .foldFirst + (1 / 2 : ℚ) • basis .foldSecond
  | .average => 0
  | .difference => (1 / 2 : ℚ) • (basis .diffPos + basis .diffNeg)
  | .clipX => basis .xLow - basis .xHigh
  | .clipY => basis .yLow - basis .yHigh

private def testLinear {p : ℕ} : Work → Slot p → ℚ
  | .fold => (1 / 2 : ℚ) • reg .h
  | .average => (1 / 2 : ℚ) • reg .y + (1 / 4 : ℚ) • (reg .carrier + reg .x)
  | _ => 0

private def testLayer (p : ℕ) : Layer (Slot p) TestUnit where
  writes := Finset.univ.filter (fun i => i matches .work _)
  linear i := match i with | .work w => testLinear w | _ => 0
  reluInput := testInput
  reluOutput i := match i with | .work w => testOutput w | _ => 0

private def tested {p : ℕ} (s : State) (v : Vec p) : Slot p → ℝ
  | .work .hasRound => if s.rounds = 0 then 0 else 1
  | .work .hasRefinement => if s.remaining = 0 then 0 else 1
  | .work .fold => fold s.work.a s.work.h
  | .work .average => plusArg s.x s.y
  | .work .difference => minusArg s.x s.y
  | .work .clipX => clip s.squareResult
  | .work .clipY => clip (2 * s.productResult)
  | i => render s v i

private theorem testLayer_correct {p : ℕ} (s : State) (v : Vec p) :
    evalLayer (testLayer p) (render s v) = tested s v := by
  funext i
  cases i with
  | work w =>
    cases w <;>
      simp [evalLayer, testLayer, testInput, testOutput, testLinear, tested, reg, render,
        State.read, fold, plusArg, minusArg, clip, ← counter_test, SeedCounter.nonempty] <;> ring_nf
  | reg r => simp [evalLayer, testLayer, tested]
  | pc q => simp [evalLayer, testLayer, tested]
  | flag r => simp [evalLayer, testLayer, tested]
  | kept j => simp [evalLayer, testLayer, tested]

private def selectInput {p : ℕ} : Row → Slot p → ℚ
  | .start => pc .loop + aux .hasRound - reg .carrier
  | .finish => pc .loop - aux .hasRound
  | .refine => (pc .square + pc .plus + pc .minus) + aux .hasRefinement - reg .carrier
  | .saveSquare => pc .square - aux .hasRefinement
  | .savePlus => pc .plus - aux .hasRefinement
  | .saveProduct => pc .minus - aux .hasRefinement
  | .writeback => pc .writeback

private def selectLayer (p : ℕ) : Layer (Slot p) Row where
  writes := Finset.univ.filter (fun i => i matches .flag _)
  linear := fun _ => 0
  reluInput := selectInput
  reluOutput i := match i with | .flag r => basis r | _ => 0

private def selected {p : ℕ} (s : State) (v : Vec p) : Slot p → ℝ
  | .flag r => if action s = some r then 1 else 0
  | i => tested s v i

set_option maxHeartbeats 1600000 in
private theorem selectLayer_correct {p : ℕ} (s : State) (v : Vec p) :
    evalLayer (selectLayer p) (tested s v) = selected s v := by
  funext i
  cases i with
  | flag r =>
    change (if _ then _ else _) = _
    simp only [selectLayer, Finset.mem_filter, Finset.mem_univ, and_self, if_true,
      dot_zero, zero_add, dot_basis, selected]
    cases r <;> cases hq : s.stage <;>
      simp [selectInput, action, pc, aux, reg, tested, render, State.read, hq, relu] <;>
      split_ifs <;> norm_num <;> assumption
  | reg r => simp [evalLayer, selectLayer, selected]
  | pc q => simp [evalLayer, selectLayer, selected]
  | work w => cases w <;> simp [evalLayer, selectLayer, selected]
  | kept j => simp [evalLayer, selectLayer, selected]



private def popInput {p : ℕ} (r : Reg) : Slot p → ℚ :=
  (10 : ℚ) • reg r - reg .carrier

private def target : Row → Option Stage
  | .start => some .square
  | .finish => some .ordinary
  | .refine => none
  | .saveSquare => some .plus
  | .savePlus => some .minus
  | .saveProduct => some .writeback
  | .writeback => some .loop

private def writeReg {p : ℕ} : Row → Reg → Slot p → ℚ
  | .start, .rounds => popInput .rounds
  | .start, .remaining => reg .squareBudget
  | .start, .a => reg .carrier
  | .start, .h | .start, .f => reg .x
  | .refine, .remaining => popInput .remaining
  | .refine, .a => (1 / 4 : ℚ) • reg .a
  | .refine, .h => aux .fold
  | .refine, .f => reg .f - aux .fold
  | .saveSquare, .remaining | .savePlus, .remaining => reg .productBudget
  | .saveSquare, .a | .savePlus, .a => reg .carrier
  | .saveSquare, .h | .saveSquare, .f => aux .average
  | .savePlus, .h | .savePlus, .f => aux .difference
  | .saveSquare, .squareResult | .savePlus, .plusResult => reg .f
  | .saveProduct, .productResult => reg .plusResult - reg .f
  | .writeback, .x => aux .clipX
  | .writeback, .y => aux .clipY
  | .writeback, .a | .writeback, .h | .writeback, .f
  | .writeback, .squareResult | .writeback, .plusResult | .writeback, .productResult => 0
  | _, i => reg i

private def candidate {p : ℕ} (r : Row) (i : Slot p) : Slot p → ℚ :=
  match i with
  | .reg j => writeReg r j
  | .pc q => match target r with
    | none => pc q
    | some dest => if dest = q then reg .carrier else 0
  | _ => basis i

private def delta {p : ℕ} (r : Row) (i : Slot p) : Slot p → ℚ := candidate r i - basis i

private theorem dot_reg {p : ℕ} (s : State) (v : Vec p) (r : Reg) :
    dot (reg r) (selected s v) = s.read r := by
  simp [reg, selected, tested, render]

private theorem dot_work {p : ℕ} (s : State) (v : Vec p) (w : Work) :
    dot (aux w) (selected s v) = tested s v (.work w) := by
  cases w <;> simp [aux, selected, tested]

private theorem start_nonzero {s : State} (h : action s = some .start) : s.rounds ≠ 0 := by
  intro hz
  cases hp : s.stage <;> simp [action, hp, hz] at h
  all_goals split at h <;> contradiction

private theorem refine_nonzero {s : State} (h : action s = some .refine) : s.remaining ≠ 0 := by
  intro hz
  cases hp : s.stage <;> simp [action, hp, hz] at h
  split at h <;> contradiction

private theorem active_reg {p : ℕ} (s : State) (v : Vec p) (r : Row) (j : Reg)
    (hr : action s = some r) :
    dot (writeReg r j) (selected s v) = (applyRow r s).read j := by
  have hout : (10 : ℝ) * SeedCounter.code s.rounds - 1 = SeedCounter.code (s.rounds - 1) ∨
      r ≠ .start := by
    by_cases h : r = .start
    · subst r; exact Or.inl (counter_pop _ (start_nonzero hr))
    · exact Or.inr h
  have hin : (10 : ℝ) * SeedCounter.code s.remaining - 1 = SeedCounter.code (s.remaining - 1) ∨
      r ≠ .refine := by
    by_cases h : r = .refine
    · subst r; exact Or.inl (counter_pop _ (refine_nonzero hr))
    · exact Or.inr h
  cases r <;> cases j <;>
    simp_all [writeReg, popInput, dot_reg, dot_work, State.read, tested, applyRow,
      clipResult, squareInit, squareStep]; ring

private theorem bound_delta {p : ℕ} (s : State) (v : Vec p) (hs : s.Valid)
    (r : Row) (i : Slot p) : |dot (delta r i) (selected s v)| ≤ 5 := by
  have hx := hs.1 .x (by decide)
  have hy := hs.1 .y (by decide)
  have ⟨ha0, ha1⟩ := hs.1 .a (by decide)
  have ⟨hh0, hh1⟩ := hs.1 .h (by decide)
  have ⟨hf0, hf1⟩ := hs.1 .f (by decide)
  have ⟨hxs0, hxs1⟩ := hs.1 .squareResult (by decide)
  have ⟨hps0, hps1⟩ := hs.1 .plusResult (by decide)
  have ⟨hp0, hp1⟩ := abs_le.mp hs.2
  have ⟨hor0, hor1⟩ := SeedCounter.code_bounds s.rounds
  have ⟨hin0, hin1⟩ := SeedCounter.code_bounds s.remaining
  have ⟨hsq0, hsq1⟩ := SeedCounter.code_bounds s.squareBudget
  have ⟨hpm0, hpm1⟩ := SeedCounter.code_bounds s.productBudget
  have ⟨hplus, hminus⟩ := argument_bounds (x := s.x) (y := s.y) hx hy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hpl0, hpl1⟩ := hplus
  obtain ⟨hm0, hm1⟩ := hminus
  have ⟨hcx0, hcx1⟩ := clip_mem s.squareResult
  have ⟨hcy0, hcy1⟩ := clip_mem (2 * s.productResult)
  change 0 ≤ s.work.a at ha0
  change s.work.a ≤ 1 at ha1
  change 0 ≤ s.work.h at hh0
  change s.work.h ≤ 1 at hh1
  change 0 ≤ s.work.f at hf0
  change s.work.f ≤ 1 at hf1
  change 0 ≤ s.squareResult at hxs0
  change s.squareResult ≤ 1 at hxs1
  change 0 ≤ s.plusResult at hps0
  change s.plusResult ≤ 1 at hps1
  change 0 ≤ s.x at hx0
  change s.x ≤ 1 at hx1
  change 0 ≤ s.y at hy0
  change s.y ≤ 1 at hy1
  obtain ⟨hfo0, hfo1⟩ := fold_bounds ha0 hh0
  cases i with
  | reg j =>
    cases r <;> cases j <;>
      simp [delta, candidate, writeReg, popInput, reg, aux, selected, tested, render, State.read, abs_le] <;>
      constructor <;> linarith
  | pc q =>
    have hb : selected s v (.pc q) ∈ Set.Icc (0 : ℝ) 1 := by
      change (if s.stage = q then (1 : ℝ) else 0) ∈ Set.Icc 0 1
      split <;> norm_num
    obtain ⟨hb0, hb1⟩ := hb
    simp only [delta, dot_sub, dot_basis, candidate]
    cases hr : target r with
    | none => simp [pc]
    | some d =>
      by_cases hd : d = q <;> simp [hd, dot_reg, State.read, abs_le] <;>
        constructor <;> linarith
  | work w => simp [delta, candidate]
  | flag j => simp [delta, candidate]
  | kept j => simp [delta, candidate]


private def updateLayer (p : ℕ) : Layer (Slot p) (EncodedParserGates.GateUnit Row (Slot p)) :=
  EncodedParserGates.gateLayer (.reg .carrier) .flag delta

private theorem updateLayer_selected {p : ℕ} (s : State) (v : Vec p) (hs : s.Valid) (i : Slot p) :
    evalLayer (updateLayer p) (selected s v) i =
      match action s with
      | none => selected s v i
      | some r => dot (candidate r i) (selected s v) := by
  rw [updateLayer, EncodedParserGates.gateLayer_eval _ _ _ _ (by rfl)]
  cases h : action s with
  | none =>
    have hz (r : Row) : gate 5 (dot (delta r i) (selected s v)) (selected s v (.flag r)) = 0 := by
      rw [show selected s v (.flag r) = 0 by simp [selected, h]]
      exact gate_zero (bound_delta s v hs r i)
    simp [hz]
  | some r =>
    rw [Finset.sum_eq_single r]
    · simp [selected, h, gate_one, delta]
    · intro j _ hj
      rw [show selected s v (.flag j) = 0 by simp [selected, h, Ne.symm hj]]
      exact gate_zero (bound_delta s v hs j i)
    · simp

private def slotOrder (p : ℕ) : Slot p ≃ Fin (Fintype.card (Slot p)) := Fintype.equivFin _
abbrev Width (p : ℕ) := Fintype.card (Slot p)

abbrev Unit (p : ℕ) := TestUnit ⊕ (Row ⊕ EncodedParserGates.GateUnit Row (Slot p))

private def testFixed (p : ℕ) : Layer (Slot p) (Unit p) :=
  EncodedParserGates.padLayerLeft _ (testLayer p)
private def selectFixed (p : ℕ) : Layer (Slot p) (Unit p) :=
  EncodedParserGates.padLayerRight _ (EncodedParserGates.padLayerLeft _ (selectLayer p))
private def updateFixed (p : ℕ) : Layer (Slot p) (Unit p) :=
  EncodedParserGates.padLayerRight _ (EncodedParserGates.padLayerRight _ (updateLayer p))

private def commit (p : ℕ) : Circuit.Commit (Width p) :=
  lowerCommit (slotOrder p) (fun s => match s with | .work _ | .flag _ => none | _ => some s)

def program (p : ℕ) : Circuit.Program (Width p) (Fintype.card (Unit p)) where
  layers := [testFixed p, selectFixed p, updateFixed p].map
    (lower (slotOrder p) (Fintype.equivFin _))
  commit := commit p

theorem fixed_depth (p : ℕ) : (Circuit.compile (program p)).length = 4 := by
  rw [Circuit.compile_length]
  rfl

def encoded (s : State) {p : ℕ} (v : Vec p) : Vec (Width p) :=
  encode (slotOrder p) (render s v)

def location {p : ℕ} (i : Slot p) : Fin (Width p) := slotOrder p i

theorem encoded_coordinate {p : ℕ} (s : State) (v : Vec p) (i : Slot p) :
    encoded s v (location i) = render s v i := by
  simp [encoded, location, encode]

theorem pass_refines {p : ℕ} (s : State) (v : Vec p) (hs : s.Valid) :
    Groups.run (Circuit.compile (program p)) (encoded s v) = encoded (step s) v := by
  rw [Circuit.compile_eval]
  unfold Circuit.eval encoded program
  rw [lower_run]
  simp only [commit]
  rw [lower_commit]
  simp only [FiniteCircuit.run, testFixed, selectFixed, updateFixed,
    EncodedParserGates.padLayerLeft_eval, EncodedParserGates.padLayerRight_eval,
    testLayer_correct, selectLayer_correct]
  apply congrArg (encode (slotOrder p))
  funext i
  cases i with
  | work w => rfl
  | flag r => rfl
  | kept j =>
    change evalLayer (updateLayer p) (selected s v) (.kept j) = render (step s) v (.kept j)
    rw [updateLayer_selected s v hs]
    cases h : action s <;> simp [candidate, selected, tested, render]
  | reg j =>
    change evalLayer (updateLayer p) (selected s v) (.reg j) = render (step s) v (.reg j)
    rw [updateLayer_selected s v hs]
    cases h : action s with
    | none => simp [step, h, selected, tested, render]
    | some r => simpa only [candidate, render, step, h] using active_reg s v r j h
  | pc q =>
    change evalLayer (updateLayer p) (selected s v) (.pc q) = render (step s) v (.pc q)
    rw [updateLayer_selected s v hs]
    cases h : action s with
    | none => simp [step, h, selected, tested, render]
    | some r =>
      cases r <;> simp [candidate, target, pc, step, applyRow, clipResult, h,
        render, selected, tested] <;> split <;> simp_all [reg, selected, tested, render, State.read]


end
end Coconut.F4FixedFeedbackSchedule

namespace Coconut.F4FixedFeedbackSchedule

open F4SquareProductGates
noncomputable section

/-- Every executed pass begins in the bounded domain of the physical gates. -/
inductive Chain : ℕ → State → State → Prop
  | nil (s : State) : Chain 0 s s
  | cons {n : ℕ} {s z : State} : s.Valid → Chain n (step s) z → Chain (n+1) s z

theorem Chain.append {m n : ℕ} {s t z : State}
    (h : Chain m s t) (g : Chain n t z) : Chain (m+n) s z := by
  induction h with
  | nil => simpa using g
  | cons hs _ ih => simpa [Nat.succ_add] using Chain.cons hs (ih g)

private theorem once {s t : State} (h : s.Valid) (hs : step s = t) : Chain 1 s t :=
  hs ▸ Chain.cons h (Chain.nil _)

private abbrev UnitBox (x : ℝ) := x ∈ Set.Icc (0:ℝ) 1

private theorem validFields (s : State) (hx : UnitBox s.x) (hy : UnitBox s.y)
    (ha : UnitBox s.work.a) (hh : UnitBox s.work.h) (hf : UnitBox s.work.f)
    (hz : UnitBox s.squareResult) (hp : UnitBox s.plusResult) (hd : |s.productResult| ≤ 1) :
    s.Valid := by
  refine ⟨?_, hd⟩
  intro r hr
  cases r <;> simp only [State.read] <;> first
    | exact hx | exact hy | exact ha | exact hh | exact hf | exact hz | exact hp
    | exact code_mem _ | exact False.elim (hr rfl) | exact ⟨by norm_num, le_rfl⟩

private theorem entryValid (u n : ℕ) {x y : ℝ} (hx : UnitBox x) (hy : UnitBox y) :
    (entry u n x y).Valid := by
  apply validFields _ hx hy <;> norm_num [entry, UnitBox]

private def frame (u n : ℕ) (q : Stage) (x y z p d arg : ℝ) (j rem : ℕ) : State :=
  ⟨q, n, squarePrecision u, productPrecision u, rem, x, y, squareTrace arg j, z, p, d⟩

private theorem frameValid (u n : ℕ) (q : Stage) {x y z p d arg : ℝ} (j rem : ℕ)
    (hx : UnitBox x) (hy : UnitBox y) (hz : UnitBox z) (hp : UnitBox p)
    (hd : |d| ≤ 1) (ht : UnitBox arg) : (frame u n q x y z p d arg j rem).Valid := by
  obtain ⟨ha, hh, hha, hf0, hf1, _⟩ := squareTrace_spec arg j ht.1 ht.2
  have ha1 : (squareTrace arg j).a ≤ 1 := by rw [ha]; exact pow_le_one₀ (by norm_num) (by norm_num)
  exact validFields _ hx hy ⟨hh.trans hha, ha1⟩ ⟨hh, hha.trans ha1⟩ ⟨hf0, hf1⟩ hz hp hd

private theorem squareFrame (u n : ℕ) (q : Stage) (hq : q = .square ∨ q = .plus ∨ q = .minus)
    {x y z p d arg : ℝ} (j rem : ℕ) (hx : UnitBox x) (hy : UnitBox y)
    (hz : UnitBox z) (hp : UnitBox p) (hd : |d| ≤ 1) (ht : UnitBox arg) :
    Chain rem (frame u n q x y z p d arg j rem) (frame u n q x y z p d arg (j+rem) 0) := by
  induction rem generalizing j with
  | zero => exact Chain.nil _
  | succ k ih =>
    apply Chain.cons (frameValid u n q j (k+1) hx hy hz hp hd ht)
    have hs : step (frame u n q x y z p d arg j (k+1)) = frame u n q x y z p d arg (j+1) k := by
      rcases hq with rfl | rfl | rfl <;> rfl
    rw [hs, show j+(k+1)=(j+1)+k by omega]
    exact ih _

def roundResult (u : ℕ) (x y : ℝ) : ℝ × ℝ :=
  let z := (squareTrace x (squarePrecision u)).f
  let fp := (squareTrace (plusArg x y) (productPrecision u)).f
  let fm := (squareTrace (minusArg x y) (productPrecision u)).f
  (clip z, clip (2 * (fp - fm)))

def roundSteps (u : ℕ) : ℕ := squarePrecision u + 2 * productPrecision u + 5

/-- The clock decrements once, executes the three refinements, then commits both old-value outputs. -/
theorem roundChain (u n : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    Chain (roundSteps u) (entry u (n+1) x y) (entry u n (roundResult u x y).1 (roundResult u x y).2) := by
  let k := squarePrecision u
  let m := productPrecision u
  let z := (squareTrace x k).f
  let fp := (squareTrace (plusArg x y) m).f
  let fm := (squareTrace (minusArg x y) m).f
  obtain ⟨hplus, hminus⟩ := argument_bounds hx hy
  have fbound (t : ℝ) (j : ℕ) (ht : UnitBox t) : UnitBox (squareTrace t j).f := by
    obtain ⟨_, _, _, h, h', _⟩ := squareTrace_spec t j ht.1 ht.2
    exact ⟨h, h'⟩
  have hz : UnitBox z := fbound _ _ hx
  have hp : UnitBox fp := fbound _ _ hplus
  have hm : UnitBox fm := fbound _ _ hminus
  have zeroUnit : UnitBox 0 := ⟨le_rfl, by norm_num⟩
  have hzero : |(0 : ℝ)| ≤ 1 := by norm_num
  let s := frame u n .square x y 0 0 0 x
  let p := frame u n .plus x y z 0 0 (plusArg x y)
  let mns := frame u n .minus x y z fp 0 (minusArg x y)
  let wb := frame u n .writeback x y z fp (fp-fm) (minusArg x y) m 0
  have start : Chain 1 (entry u (n+1) x y) (s 0 k) := once (entryValid u (n+1) hx hy) rfl
  have sq : Chain k (s 0 k) (s k 0) := by
    simpa only [Nat.zero_add] using squareFrame u n .square (.inl rfl) 0 k hx hy zeroUnit zeroUnit hzero hx
  have saveSq : Chain 1 (s k 0) (p 0 m) :=
    once (frameValid u n .square k 0 hx hy zeroUnit zeroUnit hzero hx) rfl
  have ps : Chain m (p 0 m) (p m 0) := by
    simpa only [Nat.zero_add] using squareFrame u n .plus (.inr (.inl rfl)) 0 m hx hy hz zeroUnit hzero hplus
  have saveP : Chain 1 (p m 0) (mns 0 m) :=
    once (frameValid u n .plus m 0 hx hy hz zeroUnit hzero hplus) rfl
  have ms : Chain m (mns 0 m) (mns m 0) := by
    simpa only [Nat.zero_add] using squareFrame u n .minus (.inr (.inr rfl)) 0 m hx hy hz hp hzero hminus
  have saveM : Chain 1 (mns m 0) wb := once (frameValid u n .minus m 0 hx hy hz hp hzero hminus) rfl
  have hdiff : |fp - fm| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1, hm.2], by linarith [hp.2, hm.1]⟩
  have write : Chain 1 wb (entry u n (roundResult u x y).1 (roundResult u x y).2) :=
    once (frameValid u n .writeback m 0 hx hy hz hp hdiff hminus) rfl
  have path := (((((((start.append sq).append saveSq).append ps).append saveP).append ms).append saveM).append write)
  convert path using 1
  dsimp [roundSteps, k, m]
  omega

def repeatedResult (u : ℕ) : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, x, y => (x,y)
  | n+1, x, y => repeatedResult u n (roundResult u x y).1 (roundResult u x y).2

/-- All rounds, followed by the single guarded ordinary-mode exit. -/
theorem exitChain (u n : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    let out := repeatedResult u n x y
    Chain (n * roundSteps u + 1) (entry u n x y) { entry u 0 out.1 out.2 with stage := .ordinary } := by
  induction n generalizing x y with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, repeatedResult]
    exact once (entryValid u 0 hx hy) rfl
  | succ n ih =>
    have next := ih (roundResult u x y).1 (roundResult u x y).2 (clip_mem _) (clip_mem _)
    have path := (roundChain u n x y hx hy).append next
    simpa only [repeatedResult, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using path

end
end Coconut.F4FixedFeedbackSchedule

namespace Coconut.F4FixedFeedbackSchedule.Physical

open CausalNetwork

/-- Standard rational blocks for a fixed list of group weights. The network is
the same at every feedback position, including after the logical return. -/
def block {p r : ℕ} (hp : 0 < p) (eps K : ℚ) (heps : 0 < eps) (g : Groups.Group p r) :
    AttentionBlock.Parameters p 1 1 r :=
  AttentionBlock.single hp eps K heps (Circuit.computationHead p) 0 g.A g.C g.D

def network {p r : ℕ} (hp : 0 < p) (eps K : ℚ) (heps : 0 < eps) (gs : List (Groups.Group p r)) :
    Network p 1 1 r := gs.map (block hp eps K heps)

theorem network_length {p r : ℕ} (hp : 0 < p) (eps K : ℚ) (heps : 0 < eps)
    (gs : List (Groups.Group p r)) : (network hp eps K heps gs).length = gs.length := by
  simp [network]

private theorem block_output {p r t : ℕ} (hp : 0 < p) (eps K : ℚ) (heps : 0 < eps)
    (g : Groups.Group p r) (past : AttentionBlock.History 1 t 1) (x : Phys p) :
    (AttentionBlock.step (block hp eps K heps g) past x).1 = computationBlock eps K g.A g.C g.D x := by
  have he : past = fun _ => past 0 := by
    funext j
    exact congrArg past (Subsingleton.elim j 0)
  calc
    _ = (AttentionBlock.step (block hp eps K heps g) (fun _ => past 0) x).1 :=
      congrArg (fun h => (AttentionBlock.step (block hp eps K heps g) h x).1) he
    _ = (standardBlock eps K (Circuit.computationHead p) 0 g.A g.C g.D (past 0) x).1 :=
      congrArg Prod.fst (AttentionBlock.single_compatible hp eps K heps _ 0 g.A g.C g.D (past 0) x)
    _ = _ := standardBlock_zero_projection eps K _ g.A g.C g.D _ _

theorem pass_output {p r t : ℕ} (hp : 0 < p) (eps K : ℚ) (heps : 0 < eps)
    (gs : List (Groups.Group p r)) (past : Caches (network hp eps K heps gs) t) (x : Phys p) :
    (pass (network hp eps K heps gs) past x).1 = Groups.runBlocks eps K gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (pass (network hp eps K heps gs) past.2
      (AttentionBlock.step (block hp eps K heps g) past.1 x).1).1 = _
    erw [ih, block_output]
    rfl

theorem pass_pair {p r t : ℕ} (hp : 0 < p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (gs : List (Groups.Group p r)) (past : Caches (network hp eps K heps gs) t)
    {a : ℝ} (ha : 0 < a) (v : Vec p) :
    (pass (network hp eps K heps gs) past (a • pair v)).1 =
      Groups.runScale eps K gs a v • pair (Groups.run gs v) := by
  rw [pass_output, Groups.runBlocks_pair hp eps K heps hK gs ha v]

/-- Each application consumes the previous complete hidden vector and its returned caches. -/
theorem continue_pair {p r t : ℕ} (hp : 0 < p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (gs : List (Groups.Group p r)) (initial : FeedbackPrefix.State (network hp eps K heps gs) t)
    {c : ℝ} (hc : 0 < c) (v : Vec p) (hhidden : initial.hidden = c • pair v) (k : ℕ) :
    ∃ a : ℝ, 0 < a ∧ (Prefill.continueRun (network hp eps K heps gs) initial k).hidden =
      a • pair ((Groups.run gs)^[k] v) := by
  induction k with
  | zero => exact ⟨c, hc, hhidden⟩
  | succ k ih =>
    obtain ⟨a, ha, hout⟩ := ih
    let state := Prefill.continueRun (network hp eps K heps gs) initial k
    let w := (Groups.run gs)^[k] v
    refine ⟨_, Groups.runScale_pos eps K heps hK gs ha w, ?_⟩
    change (pass (network hp eps K heps gs) state.caches state.hidden).1 = _
    rw [show state.hidden = a • pair w from hout, pass_pair hp eps K heps hK gs _ ha w,
      Function.iterate_succ_apply']

/-- The original entries at every layer and head survive any number of feedback steps. -/
theorem continue_frozen {p H d r t : ℕ} (bs : Network p H d r) (s : FeedbackPrefix.State bs t)
    (k : ℕ) (i : Fin bs.length) (a : Fin H) (j : Fin t) :
    cacheAt bs (Prefill.continueRun bs s k).caches i a (j.castAdd k) = cacheAt bs s.caches i a j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change cacheAt bs (pass bs (Prefill.continueRun bs s k).caches
      (Prefill.continueRun bs s k).hidden).2 i a (j.castAdd (k + 1)) = _
    have he : j.castAdd (k + 1) = (j.castAdd k).castSucc := by apply Fin.ext; rfl
    rw [he, pass_old, ih]

/-- Each new K/V is born at the corresponding layer's actual incremental input. -/
theorem continue_current {p H d r t : ℕ} (bs : Network p H d r) (s : FeedbackPrefix.State bs t)
    (k : ℕ) (i : Fin bs.length) (a : Fin H) :
    cacheAt bs (Prefill.continueRun bs s (k + 1)).caches i a (Fin.last (t + k)) =
      bornKV (layerHead bs i a) (passInput bs (Prefill.continueRun bs s k).caches
        (Prefill.continueRun bs s k).hidden i) := pass_current bs _ _ i a

end Coconut.F4FixedFeedbackSchedule.Physical

namespace Coconut.F4FixedFeedbackSchedule

open scoped BigOperators
open CausalNetwork

noncomputable section

private theorem width_pos (p : ℕ) : 0 < Width p := by
  exact Fintype.card_pos_iff.mpr ⟨Slot.reg .carrier⟩

def network (p : ℕ) (eps K : ℚ) (heps : 0 < eps) :
    Network (Width p) 1 1 (Fintype.card (Unit p)) :=
  Physical.network (width_pos p) eps K heps (Circuit.compile (program p))

theorem network_depth (p : ℕ) (eps K : ℚ) (heps : 0 < eps) :
    (network p eps K heps).length = 4 :=
  (Physical.network_length _ eps K heps _).trans (fixed_depth p)

theorem positive_readback {p : ℕ} (s : State) (v : Vec p) {c : ℝ}
    (hc : 0 < c) (i : Slot p) :
    (c • pair (encoded s v)) (.inl (location i)) /
      (c • pair (encoded s v)) (.inl (location (.reg .carrier))) = render s v i := by
  simp [encoded_coordinate, render, State.read, mul_div_cancel_left₀, ne_of_gt hc]

set_option maxHeartbeats 400000 in
theorem feedback_step {p t : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network p eps K heps) t)
    (s : State) (v : Vec p) (hs : s.Valid)
    {c : ℝ} (hc : 0 < c) (he : initial.hidden = c • pair (encoded s v)) :
    ∃ a : ℝ, 0 < a ∧
      (FeedbackPrefix.advance (network p eps K heps) initial).hidden =
        a • pair (encoded (step s) v) := by
  refine ⟨_, Groups.runScale_pos eps K heps hK (Circuit.compile (program p)) hc (encoded s v), ?_⟩
  change (pass (network p eps K heps) initial.caches initial.hidden).1 = _
  rw [he]
  change (pass (Physical.network (width_pos p) eps K heps (Circuit.compile (program p)))
    initial.caches (c • pair (encoded s v))).1 = _
  erw [Physical.pass_pair _ eps K heps hK _ _ hc, pass_refines s v hs]

theorem preserves_initial_cache {p t : ℕ} (eps K : ℚ) (heps : 0 < eps)
    (initial : FeedbackPrefix.State (network p eps K heps) t)
    (j : ℕ) (layer : Fin (network p eps K heps).length) (i : Fin t) :
    cacheAt (network p eps K heps) (Prefill.continueRun _ initial j).caches layer 0 (i.castAdd j) =
      cacheAt (network p eps K heps) initial.caches layer 0 i :=
  Physical.continue_frozen _ initial j layer 0 i

theorem new_cache_from_actual_feedback {p t : ℕ} (eps K : ℚ) (heps : 0 < eps)
    (initial : FeedbackPrefix.State (network p eps K heps) t)
    (j : ℕ) (layer : Fin (network p eps K heps).length) :
    cacheAt (network p eps K heps) (Prefill.continueRun _ initial (j+1)).caches
        layer 0 (Fin.last (t+j)) =
      bornKV (layerHead (network p eps K heps) layer 0)
        (passInput (network p eps K heps) (Prefill.continueRun _ initial j).caches
          (Prefill.continueRun _ initial j).hidden layer) :=
  Physical.continue_current _ initial j layer 0

end

end Coconut.F4FixedFeedbackSchedule

namespace Coconut.F4FixedFeedbackSchedule

open CausalNetwork

theorem chain_iterate {p n : ℕ} {s z : State} (proof : Chain n s z) (v : Vec p) :
    ((Groups.run (Circuit.compile (program p)))^[n]) (encoded s v) = encoded z v := by
  induction proof with
  | nil => rfl
  | cons h _ ih =>
    rw [Function.iterate_succ_apply, pass_refines _ _ h, ih]

theorem feedback_chain {p t n : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network p eps K heps) t)
    {s z : State} (proof : Chain n s z) (v : Vec p)
    {c : ℝ} (hc : 0 < c) (hinit : initial.hidden = c • pair (encoded s v)) :
    ∃ a : ℝ, 0 < a ∧
      (Prefill.continueRun (network p eps K heps) initial n).hidden = a • pair (encoded z v) := by
  obtain ⟨a, ha, h⟩ := Physical.continue_pair (width_pos p) eps K heps hK
    (Circuit.compile (program p)) initial hc (encoded s v) hinit n
  rw [chain_iterate proof v] at h
  exact ⟨a, ha, h⟩

end Coconut.F4FixedFeedbackSchedule

namespace Coconut.F4FixedFeedbackSchedule

theorem ordinary_holds (s : State) (hs : s.Valid) (hpc : s.stage = .ordinary) (n : ℕ) :
    Chain n s s := by
  have h : step s = s := by simp [step, action, hpc]
  induction n with
  | zero => exact Chain.nil _
  | succ k ih =>
    apply Chain.cons hs
    simpa only [h] using ih

theorem run_round {p t : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network p eps K heps) t)
    (u n : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (kept : Vec p)
    {c : ℝ} (hc : 0 < c) (hinit : initial.hidden = c • pair (encoded (entry u (n+1) x y) kept)) :
    let out := roundResult u x y
    ∃ a : ℝ, 0 < a ∧
      (Prefill.continueRun (network p eps K heps) initial (roundSteps u)).hidden =
        a • pair (encoded (entry u n out.1 out.2) kept) :=
  feedback_chain eps K heps hK initial (roundChain u n x y hx hy) kept hc hinit

theorem run_exit {p t : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network p eps K heps) t)
    (u n : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (kept : Vec p)
    {c : ℝ} (hc : 0 < c) (hinit : initial.hidden = c • pair (encoded (entry u n x y) kept)) :
    let out := repeatedResult u n x y
    ∃ a : ℝ, 0 < a ∧
      (Prefill.continueRun (network p eps K heps) initial (n * roundSteps u + 1)).hidden =
        a • pair (encoded { entry u 0 out.1 out.2 with stage := .ordinary } kept) :=
  feedback_chain eps K heps hK initial (exitChain u n x y hx hy) kept hc hinit

private example (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    Chain 1 (entry 0 0 x y) { entry 0 0 x y with stage := .ordinary } :=
  exitChain 0 0 x y hx hy

private example :
    Chain 5 (entry 0 1 (1/2) (1/4))
      (entry 0 0 (roundResult 0 (1/2) (1/4)).1 (roundResult 0 (1/2) (1/4)).2) :=
  roundChain 0 0 _ _ (by norm_num) (by norm_num)

private example :
    let out := repeatedResult 3 2 (1/2) (1/4)
    Chain 17 (entry 3 2 (1/2) (1/4)) { entry 3 0 out.1 out.2 with stage := .ordinary } :=
  exitChain 3 2 _ _ (by norm_num) (by norm_num)

end Coconut.F4FixedFeedbackSchedule

namespace Coconut.F4FixedFeedbackSchedule.BinaryInput

open EncodedConstantParser
open SeedCounter (code)

inductive PC | read | expand (pending : Bool) | done
  deriving DecidableEq, Repr

structure State where
  pc : PC
  digits : ℝ
  acc : ℝ
  counter : ℝ
  half : ℝ
  lower : ℝ

noncomputable def dec (x : ℝ) : ℝ := relu (10*x - 1)
noncomputable def inc (x : ℝ) : ℝ := (1+x)/10

@[simp] theorem inc_code (n : ℕ) : inc (code n) = code (n+1) := by
  unfold inc
  linarith [SeedCounter.pop n]

@[simp] theorem dec_code (n : ℕ) : dec (code n) = code (n-1) := by
  cases n with
  | zero => norm_num [dec, relu]
  | succ n => simp [dec, SeedCounter.pop, relu_of_nonneg (SeedCounter.code_bounds n).1]

/-- Read MSB first. Expansion doubles by popping a unary working copy and
pushing once per pop onto the running accumulator. -/
noncomputable def step (s : State) : State :=
  match s.pc with
  | .read =>
      match readBit s.digits with
      | none => { s with pc := .done }
      | some b => {s with pc := .expand b, digits := popBit b s.digits, counter := s.acc,
                           half := s.acc, lower := if b then s.acc else dec s.acc }
  | .expand b =>
      if SeedCounter.nonempty s.counter = 1 then
        {s with counter := 10*s.counter-1, acc := inc s.acc}
      else
        {s with pc := .read, acc := if b then inc s.acc else s.acc }
  | .done => s

noncomputable def walk : ℕ → State → State
  | 0, s => s
  | k+1, s => walk k (step s)

private theorem walk_add (m n : ℕ) (s : State) :
    walk (m+n) s = walk n (walk m s) := by
  induction m generalizing s with
  | zero => simp [walk]
  | succ m ih => simpa only [Nat.succ_add, walk] using ih (step s)

private theorem expand_run (b : Bool) (digits half lower : ℝ) (r a : ℕ) :
    walk (r+1) ⟨.expand b, digits, code a, code r, half, lower⟩ =
      ⟨.read, digits, code (a+r+b.toNat), 0, half, lower⟩ := by
  induction r generalizing a with
  | zero => cases b <;> norm_num [walk, step, SeedCounter.nonempty_zero]
  | succ r ih =>
    rw [walk]
    simp only [step, SeedCounter.nonempty_succ, ite_true, SeedCounter.pop, inc_code]
    rw [ih, show a + 1 + r + b.toNat = a + (r+1) + b.toNat by omega]

def value (a : ℕ) : List Bool → ℕ
  | [] => a
  | b :: bs => value (2*a+b.toNat) bs

/-- Proof clock for the read, the unary expansion, and the final end test. -/
def ticks (a : ℕ) : List Bool → ℕ
  | [] => 1
  | b :: bs => (a+2) + ticks (2*a+b.toNat) bs

theorem scan (a : ℕ) (bs : List Bool) :
    let n := value a bs
    walk (ticks a bs) ⟨.read, bitStack bs, code a, 0, code (a/2), code ((a-1)/2)⟩ =
      ⟨.done, 0, code n, 0, code (n/2), code ((n-1)/2)⟩ := by
  induction bs generalizing a with
  | nil =>
    simp only [value, ticks, walk, step, readBit_bitStack, List.head?_nil]
    rfl
  | cons b bs ih =>
    simp only [ticks, value]
    rw [walk_add (a+2)]
    have first : step ⟨.read, bitStack (b::bs), code a, 0, code (a/2), code ((a-1)/2)⟩ =
        ⟨.expand b, bitStack bs, code a, code a, code a, if b then code a else code (a-1)⟩ := by
      simp [step]
    rw [show a + 2 = (a+1)+1 by omega, walk, first, expand_run]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true,
      ite_false, ite_true, add_zero]
    · simpa only [show 2*a / 2 = a by omega, show (2*a-1)/2 = a-1 by omega,
        show a+a = 2*a by omega] using ih (2*a)
    · simpa only [show (2*a+1) / 2 = a by omega, show (2*a+1-1)/2 = a by omega,
        show a+a = 2*a by omega] using ih (2*a+1)

def start (digits : ℝ) : State := ⟨.read, digits, 0, 0, 0, 0⟩

theorem run_from_bits (bs : List Bool) :
    let n := value 0 bs
    walk (ticks 0 bs) (start (bitStack bs)) =
      ⟨.done, 0, code n, 0, code (n/2), code ((n-1)/2)⟩ := by
  simpa [start] using scan 0 bs


private theorem value_append (a : ℕ) (xs ys : List Bool) :
    value a (xs ++ ys) = value (value a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => exact ih _

private theorem bits_value (n : ℕ) : value 0 n.bits.reverse = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have hp : n.div2 ≠ 0 := by rw [Nat.div2_val]; omega
      have lt : n.div2 < n := by rw [Nat.div2_val]; exact Nat.log2_terminates n hn
      have bits : n.bits = n.bodd :: n.div2.bits := calc
        n.bits = (Nat.bit n.bodd n.div2).bits := congrArg Nat.bits (Nat.bit_bodd_div2 n).symm
        _ = _ := Nat.bits_append_bit _ _ (fun h => (hp h).elim)
      rw [bits, List.reverse_cons, value_append, ih _ lt]
      change 2*n.div2+n.bodd.toNat = n
      rw [Nat.add_comm, Nat.bodd_add_div2]
    · have h : n = 0 ∨ n = 1 := by omega
      rcases h with rfl | rfl <;> simp [Nat.zero_bits, Nat.one_bits, value]

theorem run_binary (n : ℕ) :
    let bs := ConstantParserPrefixCost.binary n
    walk (ticks 0 bs) (start (bitStack bs)) =
      ⟨.done, 0, code n, 0, code (n/2), code ((n-1)/2)⟩ := by
  have hv : value 0 (ConstantParserPrefixCost.binary n) = n := by
    by_cases h : n = 0
    · subst n; rfl
    · simpa only [ConstantParserPrefixCost.binary, if_neg h] using bits_value n
  simpa only [hv] using run_from_bits (ConstantParserPrefixCost.binary n)

/-- A base-ten positive unary record is one of the signed, terminated C.5 tape outputs. -/
noncomputable def unaryRecord (k : ℕ) : ℝ :=
  symbolStack (ConstantParserPrefixCost.signedRecord (List.replicate k true))

private theorem symbolStack_cons (b : ConstantParserPrefixCost.Symbol) (rest : List ConstantParserPrefixCost.Symbol) :
    symbolStack (b :: rest) = (Stack.digit (glyph b) + symbolStack rest) / Stack.base 4 := rfl

private theorem unary_digits (k : ℕ) :
    symbolStack ((List.replicate k true).map ConstantParserPrefixCost.Symbol.digit ++ [.stop]) =
      2/5 - (8/5) * code k := by
  induction k with
  | zero => norm_num [symbolStack, glyph, Stack.encode, Stack.base, Stack.digit, Fin.coe_ofNat_eq_mod]
  | succ k ih =>
    rw [List.replicate_succ]
    simp only [List.map_cons, List.cons_append, symbolStack_cons]
    rw [ih]
    norm_num [glyph, bitGlyph, Stack.digit, Stack.base, Fin.coe_ofNat_eq_mod]
    linarith [SeedCounter.pop k]

theorem unaryRecord_decode (k : ℕ) : (17/8 : ℝ) - 25/4 * unaryRecord k = code k := by
  simp only [unaryRecord, ConstantParserPrefixCost.signedRecord, symbolStack_cons, unary_digits]
  norm_num [glyph, Stack.digit, Stack.base, Fin.coe_ofNat_eq_mod]
  ring


open FiniteCircuit

/-- Registers 0--3 are the carrier and the records L, ks, km.
Destinations 4--7 are the live L and the three saved counts. -/
def unaryEntryGroup {p : ℕ} (L : Fin 8 ↪ Fin p) : Groups.Group p 4 where
  A i := if i = L 4 ∨ i = L 5 then (17/8 : ℚ) • basis (L 0) - (25/4 : ℚ) • basis (L 1)
    else if i = L 6 then (17/8 : ℚ) • basis (L 0) - (25/4 : ℚ) • basis (L 2)
    else if i = L 7 then (17/8 : ℚ) • basis (L 0) - (25/4 : ℚ) • basis (L 3)
    else basis i
  C := 0
  D := 0

theorem unaryEntry_eval {p : ℕ} (L : Fin 8 ↪ Fin p) (v : Vec p) (i : Fin p) :
    Groups.eval (unaryEntryGroup L) v i =
      if i = L 4 ∨ i = L 5 then 17/8*v (L 0) - 25/4*v (L 1)
      else if i = L 6 then 17/8*v (L 0) - 25/4*v (L 2)
      else if i = L 7 then 17/8*v (L 0) - 25/4*v (L 3)
      else v i := by
  change dot ((unaryEntryGroup L).A i) v + dot 0 _ = _
  simp only [unaryEntryGroup, dot_zero, add_zero]
  split_ifs <;> norm_num

theorem unaryEntry_writes {p : ℕ} (L : Fin 8 ↪ Fin p) (v : Vec p) (n ks km : ℕ)
    (hu : v (L 0) = 1) (h1 : v (L 1) = unaryRecord n) (h2 : v (L 2) = unaryRecord ks)
    (h3 : v (L 3) = unaryRecord km) :
    let out := Groups.eval (unaryEntryGroup L) v
    out (L 4) = code n ∧ out (L 5) = code n ∧ out (L 6) = code ks ∧ out (L 7) = code km := by
  simp (config := { decide := true }) [unaryEntry_eval, L.injective.eq_iff,
    hu, h1, h2, h3, unaryRecord_decode]


/-- Fixed expansion microinstruction. The slots are carrier, accumulator,
unary remainder, pending bit, and the continuation flag for the old remainder. -/
def expandGroup {p : ℕ} (L : Fin 5 ↪ Fin p) : Groups.Group p 4 where
  A i := if i = L 1 then (1/10 : ℚ) • (basis (L 0) + basis (L 1))
    else if i = L 2 ∨ i = L 4 then 0 else basis i
  C j := if j = 0 then (10 : ℚ) • basis (L 2) - basis (L 0)
    else if j = 1 then (1/10 : ℚ) • (basis (L 0) + basis (L 1)) - basis (L 1) -
      (10 : ℚ) • basis (L 2) - basis (L 3)
    else if j = 2 then (18 : ℚ) • basis (L 2) - (4/5 : ℚ) • basis (L 0)
    else (18 : ℚ) • basis (L 2) - (4/5 : ℚ) • basis (L 0) - basis (L 0)
  D i := if i = L 1 then -basis 1 else if i = L 2 then basis 0
    else if i = L 4 then basis 2 - basis 3 else 0

private theorem expand_values {p : ℕ} (L : Fin 5 ↪ Fin p) (v : Vec p) (hu : v (L 0) = 1) :
    let out := Groups.eval (expandGroup L) v
    out (L 1) = inc (v (L 1)) - relu (inc (v (L 1)) - v (L 1) - 10*v (L 2) - v (L 3)) ∧
    out (L 2) = dec (v (L 2)) ∧ out (L 4) = SeedCounter.nonempty (v (L 2)) := by
  have row (i : Fin p) : Groups.eval (expandGroup L) v i =
      dot ((expandGroup L).A i) v + dot ((expandGroup L).D i) (fun j => relu (dot ((expandGroup L).C j) v)) := rfl
  dsimp only
  rw [row (L 1), row (L 2), row (L 4)]
  simp (config := { decide := true }) [expandGroup, L.injective.eq_iff, hu, dec, inc,
    SeedCounter.nonempty, clip, div_eq_mul_inv, mul_comm, sub_eq_add_neg, mul_add]

private theorem code_le_ninth (a : ℕ) : code a ≤ 1/9 := by
  induction a with
  | zero => norm_num
  | succ a ih => linarith [SeedCounter.pop a]

theorem expandGroup_writes {p : ℕ} (L : Fin 5 ↪ Fin p) (v : Vec p) (a r : ℕ) (b : Bool)
    (hu : v (L 0) = 1) (ha : v (L 1) = code a) (hr : v (L 2) = code r)
    (hb : v (L 3) = (b.toNat : ℝ)) :
    let out := Groups.eval (expandGroup L) v
    out (L 1) = code (if r = 0 then a+b.toNat else a+1) ∧
    out (L 2) = code (r-1) ∧ out (L 4) = if r = 0 then 0 else 1 := by
  obtain ⟨ia, ir, it⟩ := expand_values L v hu
  rw [ha, hr, hb] at ia
  rw [hr, dec_code] at ir
  rw [hr] at it
  refine ⟨?_, ir, ?_⟩
  · have hpos := (SeedCounter.code_bounds a).1
    have hi := code_le_ninth a
    have hp : 0 ≤ inc (code a) - code a := by unfold inc; linarith
    have hmax : inc (code a) - code a ≤ 1 := by unfold inc; linarith
    cases r with
    | zero =>
      cases b
      · simp only [SeedCounter.code_zero, Bool.toNat_false, Nat.cast_zero, mul_zero, sub_zero,
          relu_of_nonneg hp] at ia
        simpa using ia
      · simp only [SeedCounter.code_zero, Bool.toNat_true, Nat.cast_one, mul_zero, sub_zero] at ia
        rw [relu_of_nonpos (sub_nonpos.mpr hmax), sub_zero, inc_code] at ia
        simpa using ia
    | succ r =>
      have hpop := SeedCounter.pop r
      have hnon := (SeedCounter.code_bounds r).1
      have hb' : 0 ≤ (b.toNat : ℝ) := Nat.cast_nonneg _
      have hzero : inc (code a) - code a - 10 * code (r+1) - (b.toNat : ℝ) ≤ 0 := by linarith
      rw [relu_of_nonpos hzero, sub_zero, inc_code] at ia
      simpa using ia
  · cases r with
    | zero => simpa [SeedCounter.nonempty_zero] using it
    | succ r => simpa [SeedCounter.nonempty_succ] using it

theorem expandGroup_keeps {p : ℕ} (L : Fin 5 ↪ Fin p) (v : Vec p) (i : Fin p)
    (h1 : i ≠ L 1) (h2 : i ≠ L 2) (h4 : i ≠ L 4) :
    Groups.eval (expandGroup L) v i = v i := by
  change dot ((expandGroup L).A i) v + dot ((expandGroup L).D i) _ = _
  simp [expandGroup, h1, h2, h4]

end Coconut.F4FixedFeedbackSchedule.BinaryInput

namespace Coconut.F4FixedFeedbackSchedule

/-- The terminal outputs of the binary stack program match the three
countdown inputs of the scheduler. This is a register contract between the
two executions. It does not assert a network pass between them. -/
theorem binary_entry_counts (u n : ℕ) (x y : ℝ) :
    let ub := ConstantParserPrefixCost.binary u
    let nb := ConstantParserPrefixCost.binary n
    let precision := BinaryInput.walk (BinaryInput.ticks 0 ub)
      (BinaryInput.start (EncodedConstantParser.bitStack ub))
    let count := BinaryInput.walk (BinaryInput.ticks 0 nb)
      (BinaryInput.start (EncodedConstantParser.bitStack nb))
    precision.pc = .done ∧ count.pc = .done ∧
      (entry u n x y).read .squareBudget = precision.lower ∧
      (entry u n x y).read .productBudget = precision.half ∧
      (entry u n x y).read .rounds = count.acc := by
  dsimp only
  rw [BinaryInput.run_binary u, BinaryInput.run_binary n]
  simp [entry, State.read, F4SquareProductGates.squarePrecision,
    F4SquareProductGates.productPrecision]

end Coconut.F4FixedFeedbackSchedule

namespace Coconut.F4FixedFeedbackSchedule

open FiniteCircuit
open scoped BigOperators

noncomputable section

/-- Transport the columns of a rational row into disjoint coordinates. -/
private def injectRows {ι κ M : Type*} [Fintype ι] [DecidableEq κ] [AddCommMonoid M]
    (e : ι ↪ κ) (f : ι → M) (j : κ) : M :=
  ∑ i, if e i = j then f i else 0

@[simp] private theorem injectRows_at {ι κ M : Type*} [Fintype ι] [DecidableEq κ]
    [AddCommMonoid M] (e : ι ↪ κ) (f : ι → M) (i : ι) :
    injectRows e f (e i) = f i := by
  classical
  unfold injectRows
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [e.injective.eq_iff, hj]
  · simp

private theorem injectRows_outside {ι κ M : Type*} [Fintype ι] [DecidableEq κ]
    [AddCommMonoid M] (e : ι ↪ κ) (f : ι → M) {j : κ} (h : ∀ i, e i ≠ j) :
    injectRows e f j = 0 := by
  simp [injectRows, h]

@[simp] private theorem dot_injectRows {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : ι ↪ κ) (f : ι → ℚ) (v : κ → ℝ) :
    dot (injectRows e f) v = dot f (fun i => v (e i)) := by
  classical
  unfold dot
  simp only [injectRows, Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (e i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Extend a compiled group to new coordinate and neuron sets. The linear
part is the identity plus the embedded old change. Outside the embedding
both the change and the nonlinear output row vanish identically. -/
def extendGroup {p r q s : ℕ} (space : Fin p ↪ Fin q) (neurons : Fin r ↪ Fin s)
    (g : Groups.Group p r) : Groups.Group q s where
  A i := basis i + injectRows space (fun j => injectRows space (g.A j - basis j)) i
  C i := injectRows neurons (fun j => injectRows space (g.C j)) i
  D i := injectRows space (fun j => injectRows neurons (g.D j)) i

theorem extendGroup_reads {p r q s : ℕ} (space : Fin p ↪ Fin q) (neurons : Fin r ↪ Fin s)
    (g : Groups.Group p r) (v : Vec q) (i : Fin p) :
    Groups.eval (extendGroup space neurons g) v (space i) =
      Groups.eval g (fun j => v (space j)) i := by
  change dot ((extendGroup space neurons g).A (space i)) v +
      dot ((extendGroup space neurons g).D (space i))
        (fun j => relu (dot ((extendGroup space neurons g).C j) v)) =
    dot (g.A i) (fun j => v (space j)) +
      dot (g.D i) (fun j => relu (dot (g.C j) (fun k => v (space k))))
  simp [extendGroup]

theorem extendGroup_keeps {p r q s : ℕ} (space : Fin p ↪ Fin q) (neurons : Fin r ↪ Fin s)
    (g : Groups.Group p r) (v : Vec q) (i : Fin q) (hi : ∀ j, space j ≠ i) :
    Groups.eval (extendGroup space neurons g) v i = v i := by
  change dot ((extendGroup space neurons g).A i) v +
      dot ((extendGroup space neurons g).D i)
        (fun j => relu (dot ((extendGroup space neurons g).C j) v)) = v i
  simp [extendGroup, injectRows_outside _ _ hi]

def extendGroups {p r q s : ℕ} (space : Fin p ↪ Fin q) (neurons : Fin r ↪ Fin s)
    (gs : List (Groups.Group p r)) : List (Groups.Group q s) :=
  gs.map (extendGroup space neurons)

theorem extendGroups_reads {p r q s : ℕ} (space : Fin p ↪ Fin q) (neurons : Fin r ↪ Fin s)
    (gs : List (Groups.Group p r)) (v : Vec q) :
    (fun i => Groups.run (extendGroups space neurons gs) v (space i)) =
      Groups.run gs (fun i => v (space i)) := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    simp only [extendGroups, List.map_cons, Groups.run]
    change (fun i => Groups.run (extendGroups space neurons gs)
      (Groups.eval (extendGroup space neurons g) v) (space i)) = _
    rw [ih]
    apply congrArg (Groups.run gs)
    funext i
    exact extendGroup_reads space neurons g v i

theorem extendGroups_keeps {p r q s : ℕ} (space : Fin p ↪ Fin q) (neurons : Fin r ↪ Fin s)
    (gs : List (Groups.Group p r)) (v : Vec q) (i : Fin q) (hi : ∀ j, space j ≠ i) :
    Groups.run (extendGroups space neurons gs) v i = v i := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    change Groups.run (extendGroups space neurons gs) (Groups.eval (extendGroup space neurons g) v) i = _
    rw [ih, extendGroup_keeps space neurons g v i hi]

end

end Coconut.F4FixedFeedbackSchedule

namespace Coconut.F4FixedFeedbackSchedule

open EncodedConstantParser

noncomputable section

def binaryStart (n : ℕ) : BinaryInput.State :=
  BinaryInput.start (bitStack (ConstantParserPrefixCost.binary n))

def binaryDone (n : ℕ) : BinaryInput.State :=
  ⟨.done, 0, SeedCounter.code n, 0, SeedCounter.code (n/2), SeedCounter.code ((n-1)/2)⟩

def binaryTicks (n : ℕ) := BinaryInput.ticks 0 (ConstantParserPrefixCost.binary n)

def binaryPairTicks (u n : ℕ) := max (binaryTicks u) (binaryTicks n)

theorem binary_walk_add (a b : ℕ) (s : BinaryInput.State) :
    BinaryInput.walk (a+b) s = BinaryInput.walk b (BinaryInput.walk a s) := by
  induction a generalizing s with
  | zero => simp [BinaryInput.walk]
  | succ a ih => simpa only [Nat.succ_add, BinaryInput.walk] using ih (BinaryInput.step s)

theorem binary_walk_done (t : ℕ) (s : BinaryInput.State) (h : s.pc = .done) : BinaryInput.walk t s = s := by
  have hs : BinaryInput.step s = s := by simp [BinaryInput.step, h]
  induction t with
  | zero => rfl
  | succ t ih => simpa only [BinaryInput.walk, hs] using ih

theorem binary_done_ge (n t : ℕ) (h : binaryTicks n ≤ t) :
    BinaryInput.walk t (binaryStart n) = binaryDone n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [binary_walk_add, show BinaryInput.walk (binaryTicks n) (binaryStart n) = binaryDone n from
    BinaryInput.run_binary n]
  exact binary_walk_done _ _ rfl

theorem binary_pair_done_ge (u n t : ℕ) (h : binaryPairTicks u n ≤ t) :
    (BinaryInput.walk t (binaryStart u), BinaryInput.walk t (binaryStart n)) =
      (binaryDone u, binaryDone n) := by
  exact Prod.ext (binary_done_ge u t ((le_max_left _ _).trans h))
    (binary_done_ge n t ((le_max_right _ _).trans h))

theorem binary_pair_done (u n : ℕ) :
    let t := binaryPairTicks u n
    (BinaryInput.walk t (binaryStart u), BinaryInput.walk t (binaryStart n)) =
      (binaryDone u, binaryDone n) :=
  binary_pair_done_ge u n _ le_rfl

private theorem expand_to_next_digit (b : Bool) (digits half lower : ℝ) (r a : ℕ) :
    BinaryInput.walk (r+1) ⟨.expand b, digits, SeedCounter.code a, SeedCounter.code r, half, lower⟩ =
      ⟨.read, digits, SeedCounter.code (a+r+b.toNat), 0, half, lower⟩ := by
  induction r generalizing a with
  | zero => cases b <;> norm_num [BinaryInput.walk, BinaryInput.step, SeedCounter.nonempty_zero]
  | succ r ih =>
    rw [BinaryInput.walk]
    simp only [BinaryInput.step, SeedCounter.nonempty_succ, ite_true, SeedCounter.pop, BinaryInput.inc_code]
    rw [ih, show a+1+r+b.toNat = a+(r+1)+b.toNat by omega]

private theorem binary_ticks_pos (a : ℕ) (bs : List Bool) : 0 < BinaryInput.ticks a bs := by
  cases bs <;> simp [BinaryInput.ticks]

/-- Immediately before the terminal tick, the converter still has read control. -/
private theorem binary_scan_last_read (a : ℕ) (bs : List Bool) :
    (BinaryInput.walk (BinaryInput.ticks a bs - 1)
      ⟨.read, bitStack bs, SeedCounter.code a, 0, SeedCounter.code (a/2),
        SeedCounter.code ((a-1)/2)⟩).pc = .read := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have hpos := binary_ticks_pos (2*a+b.toNat) bs
    rw [BinaryInput.ticks, show a+2+BinaryInput.ticks (2*a+b.toNat) bs-1 =
      (a+2)+(BinaryInput.ticks (2*a+b.toNat) bs-1) by omega, binary_walk_add]
    have first : BinaryInput.step ⟨.read, bitStack (b::bs), SeedCounter.code a, 0,
        SeedCounter.code (a/2), SeedCounter.code ((a-1)/2)⟩ =
        ⟨.expand b, bitStack bs, SeedCounter.code a, SeedCounter.code a, SeedCounter.code a,
          if b then SeedCounter.code a else SeedCounter.code (a-1)⟩ := by simp [BinaryInput.step]
    rw [show a+2=(a+1)+1 by omega, BinaryInput.walk, first, expand_to_next_digit]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true,
      ite_false, ite_true, add_zero]
    · simpa only [show 2*a/2=a by omega, show (2*a-1)/2=a-1 by omega,
        show a+a=2*a by omega] using ih (2*a)
    · simpa only [show (2*a+1)/2=a by omega, show (2*a+1-1)/2=a by omega,
        show a+a=2*a by omega] using ih (2*a+1)

theorem binary_done_iff (n t : ℕ) :
    (BinaryInput.walk t (binaryStart n)).pc = .done ↔ binaryTicks n ≤ t := by
  constructor
  · intro h
    by_contra hn
    have ht : t ≤ binaryTicks n - 1 := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
    have hr : (BinaryInput.walk (binaryTicks n-1) (binaryStart n)).pc = .read := by
      simpa [binaryTicks, binaryStart, BinaryInput.start] using
        binary_scan_last_read 0 (ConstantParserPrefixCost.binary n)
    rw [hk, binary_walk_add, binary_walk_done _ _ h, h] at hr
    contradiction
  · intro h
    rw [binary_done_ge n t h]
    rfl

theorem binary_pair_done_iff (u n t : ℕ) :
    (BinaryInput.walk t (binaryStart u)).pc = .done ∧
      (BinaryInput.walk t (binaryStart n)).pc = .done ↔ binaryPairTicks u n ≤ t := by
  rw [binary_done_iff, binary_done_iff, binaryPairTicks, max_le_iff]

private theorem binary_walk_succ (s : BinaryInput.State) (j : ℕ) :
    BinaryInput.walk (j+1) s = BinaryInput.step (BinaryInput.walk j s) :=
  binary_walk_add j 1 s

/-- A single transition system can run the scanner pair, consume their old done
flags on one handoff pass, then perform the bounded ratio trace. The three
premises are local transition equations on the corresponding representations. -/
theorem binary_ratio_timed {α : Type*} (transition : α → α)
    (loading : BinaryInput.State → BinaryInput.State → α) (running : State → α)
    (u n : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (hload : ∀ j : ℕ,
      let a := BinaryInput.walk j (binaryStart u)
      let b := BinaryInput.walk j (binaryStart n)
      ¬ (a.pc = .done ∧ b.pc = .done) →
        transition (loading a b) = loading (BinaryInput.step a) (BinaryInput.step b))
    (hhandoff : transition (loading (binaryDone u) (binaryDone n)) = running (entry u n x y))
    (hrun : ∀ s, s.Valid → transition (running s) = running (step s)) :
    let out := repeatedResult u n x y
    transition^[binaryPairTicks u n + 1 + (n * roundSteps u + 1)]
      (loading (binaryStart u) (binaryStart n)) =
        running {entry u 0 out.1 out.2 with stage := .ordinary} := by
  have scanSteps (j : ℕ) (hj : j ≤ binaryPairTicks u n) :
      transition^[j] (loading (binaryStart u) (binaryStart n)) =
        loading (BinaryInput.walk j (binaryStart u)) (BinaryInput.walk j (binaryStart n)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have guard := (binary_pair_done_iff u n j).not.mpr (show ¬binaryPairTicks u n ≤ j by omega)
      rw [Function.iterate_succ_apply', ih (by omega), hload j guard, binary_walk_succ, binary_walk_succ]
  have runChain {k : ℕ} {s z : State} (hc : Chain k s z) :
      transition^[k] (running s) = running z := by
    induction hc with
    | nil => rfl
    | cons hv _ ih => rw [Function.iterate_succ_apply, hrun _ hv, ih]
  have hprefix := scanSteps _ le_rfl
  rw [binary_done_ge u (binaryPairTicks u n) (le_max_left _ _),
    binary_done_ge n (binaryPairTicks u n) (le_max_right _ _)] at hprefix
  have handed : transition^[binaryPairTicks u n + 1] (loading (binaryStart u) (binaryStart n)) =
      running (entry u n x y) := by rw [Function.iterate_succ_apply', hprefix, hhandoff]
  rw [Nat.add_comm (binaryPairTicks u n + 1) _, Function.iterate_add_apply, handed]
  exact runChain (exitChain u n x y hx hy)


end
end Coconut.F4FixedFeedbackSchedule

namespace Coconut.F4FixedFeedbackSchedule.BinaryPhysical
open FiniteCircuit
open EncodedConstantParser (bitStack bitGlyph)
open EncodedParserGates (GateUnit gateLayer gateLayer_eval padLayerLeft padLayerRight)
open BinaryInput (PC)
noncomputable section
open scoped BigOperators

inductive Reg | carrier | digits | acc | counter | half | lower | pc (i : Fin 4)
  deriving DecidableEq, Fintype
set_option backward.isDefEq.respectTransparency false in
inductive Probe | first | second | count | pred
  deriving DecidableEq, Fintype
inductive Row | stop | read (b : Bool) | expand (b more : Bool) | idle
  deriving DecidableEq, Fintype
inductive Slot | reg (i : Reg) | probe (t : Probe) | flag (r : Row)
  deriving DecidableEq, Fintype

def pcIndex : PC → Fin 4
  | .read => 0 | .expand false => 1 | .expand true => 2 | .done => 3

def read (s : BinaryInput.State) : Reg → ℝ
  | .carrier => 1 | .digits => s.digits | .acc => s.acc | .counter => s.counter
  | .half => s.half | .lower => s.lower | .pc i => if pcIndex s.pc = i then 1 else 0

def render (s : BinaryInput.State) : Slot → ℝ | .reg i => read s i | _ => 0
abbrev width := Fintype.card Slot
def index : Slot ≃ Fin width := Fintype.equivFin Slot
def location (i : Reg) := index (.reg i)
def encoded (s : BinaryInput.State) := FiniteCircuit.encode index (render s)
@[simp] theorem encoded_location (s : BinaryInput.State) (i : Reg) : encoded s (location i) = read s i := by
  simp [encoded, location, FiniteCircuit.encode, render]

def model (q : PC) (bs : List Bool) (a k h l : ℕ) : BinaryInput.State :=
  ⟨q,bitStack bs,SeedCounter.code a,SeedCounter.code k,SeedCounter.code h,SeedCounter.code l⟩
def WellFormed (s : BinaryInput.State) : Prop := ∃ q bs a k h l, s = model q bs a k h l
theorem start_wf (bs : List Bool) : WellFormed (BinaryInput.start (bitStack bs)) :=
  ⟨.read,bs,0,0,0,0,rfl⟩

private def chosen (q : PC) (bs : List Bool) (k : ℕ) : Row :=
  match q with
  | .read => match bs with | [] => .stop | b::_ => .read b
  | .expand b => .expand b (decide (0 < k))
  | .done => .idle

private def source : Row → PC
  | .stop | .read _ => .read | .expand b _ => .expand b | .idle => .done
private def target : Row → PC
  | .stop | .idle => .done | .read b => .expand b
  | .expand b true => .expand b | .expand _ false => .read

private def probeRow : Probe → Slot → ℚ
  | .first => (18:ℚ) • basis (.reg .digits) - (4/5:ℚ) • basis (.reg .carrier)
  | .second => (18:ℚ) • basis (.reg .digits) - (13/5:ℚ) • basis (.reg .carrier)
  | .count => (18:ℚ) • basis (.reg .counter) - (4/5:ℚ) • basis (.reg .carrier)
  | .pred => (10:ℚ) • basis (.reg .acc) - basis (.reg .carrier)

private def probes : Layer Slot (Probe × Bool) where
  writes := Finset.univ.image Slot.probe
  linear _ := 0
  reluInput := fun (t,b) => if b then
    (if t = .pred then 0 else probeRow t - basis (.reg .carrier)) else probeRow t
  reluOutput | .probe t => basis (t,false) - basis (t,true) | _ => 0

private def bv (b : Bool) : ℝ := if b then 1 else 0
private def signal (bs : List Bool) (a k : ℕ) : Probe → ℝ
  | .first => bv (!bs.isEmpty)
  | .second => bv (bs.head? == some true)
  | .count => bv (decide (0 < k))
  | .pred => SeedCounter.code (a-1)

private def tested (s : BinaryInput.State) (bs : List Bool) (a k : ℕ) : Slot → ℝ
  | .probe t => signal bs a k t
  | i => render s i

private theorem threshold_formula (x : ℝ) (j : ℕ) :
    Stack.threshold 4 (j+1) x = clip (18*x - (9*(j:ℝ)+4)/5) := by
  have hc : Stack.cap 4 = (4:ℝ)/9 := by norm_num [Stack.cap,Stack.base]
  unfold Stack.threshold
  rw [hc]
  apply congrArg clip
  norm_num [Stack.base]
  ring

private theorem digitSignal (bs : List Bool) :
    clip (18*bitStack bs-4/5) = bv (!bs.isEmpty) ∧
    clip (18*bitStack bs-13/5) = bv (bs.head? == some true) := by
  have h1 := Stack.threshold_encode (m:=4) (k:=1) (by decide) (bs.map bitGlyph)
  have h2 := Stack.threshold_encode (m:=4) (k:=2) (by decide) (bs.map bitGlyph)
  rw [threshold_formula _ 0] at h1
  rw [threshold_formula _ 1] at h2
  norm_num only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, zero_add, mul_one, reduceCtorEq] at h1 h2
  change _ ∧ _
  unfold bitStack
  rw [h1,h2]
  cases bs with
  | nil => norm_num [bv,Stack.top]
  | cons b bs => cases b <;> norm_num [bv,Stack.top,bitGlyph,Fin.coe_ofNat_eq_mod]

private theorem probes_eval (q : PC) (bs : List Bool) (a k h l : ℕ) :
    let s := model q bs a k h l
    evalLayer probes (render s) = tested s bs a k := by
  dsimp only
  funext i
  cases i with
  | reg i => simp [evalLayer,probes,tested]
  | flag r => simp [evalLayer,probes,tested]
  | probe t =>
    obtain ⟨d1,d2⟩ := digitSignal bs
    have nz : SeedCounter.nonempty (SeedCounter.code k) = bv (decide (0<k)) := by
      cases k <;> simp [bv,SeedCounter.nonempty_zero,SeedCounter.nonempty_succ]
    have pr := BinaryInput.dec_code a
    simp only [SeedCounter.nonempty,clip] at nz
    simp only [BinaryInput.dec] at pr
    simp only [clip] at d1 d2
    cases t <;> simp [evalLayer,probes,probeRow,read,render,model,tested,signal, d1,d2,nz,pr,relu_of_nonpos (le_refl (0:ℝ))]

private def condition : Row → Slot → ℚ
  | .stop => basis (.reg .carrier) - basis (.probe .first)
  | .read false => basis (.probe .first) - basis (.probe .second)
  | .read true => basis (.probe .second)
  | .expand _ false => basis (.reg .carrier) - basis (.probe .count)
  | .expand _ true => basis (.probe .count)
  | .idle => basis (.reg .carrier)

private def flags : Layer Slot Row where
  writes := Finset.univ.image Slot.flag
  linear _ := 0
  reluInput r := basis (.reg (.pc (pcIndex (source r)))) + condition r - basis (.reg .carrier)
  reluOutput | .flag r => basis r | _ => 0

private def flagged (s : BinaryInput.State) (bs : List Bool) (a k : ℕ) : Slot → ℝ
  | .flag r => if r = chosen s.pc bs k then 1 else 0
  | i => tested s bs a k i

private def fits (bs : List Bool) (k : ℕ) : Row → Bool
  | .stop => bs.isEmpty | .read b => bs.head? == some b
  | .expand _ more => (decide (0<k)) == more | .idle => true

private theorem condition_eval (q : PC) (bs : List Bool) (a k h l : ℕ) (r : Row) :
    dot (condition r) (tested (model q bs a k h l) bs a k) = bv (fits bs k r) := by
  cases r with
  | idle => simp [condition, tested, render,model,read,bv,fits]
  | stop => cases bs <;> simp [condition,tested,render,read,signal,bv,fits]
  | read b =>
    cases bs with
    | nil => cases b <;> simp [condition,tested,signal,bv,fits]
    | cons d ds => cases b <;> cases d <;> simp [condition,tested,signal,bv,fits]
  | expand b more => cases more <;> cases k <;> simp [condition,tested,render,read,signal,bv,fits]

private theorem choose_iff (q : PC) (bs : List Bool) (k : ℕ) (r : Row) :
    (pcIndex q = pcIndex (source r) ∧ fits bs k r = true) ↔ r = chosen q bs k := by
  have hi : Function.Injective pcIndex := by
    rintro ( _ | b | _ ) ( _ | d | _ ) <;> first | decide | rfl | cases b <;> (try cases d) <;> decide | cases d <;> decide
  rw [hi.eq_iff]
  cases q <;> cases r <;> cases bs <;> cases k <;> simp [fits,chosen,source] <;> aesop

private theorem flags_eval (q : PC) (bs : List Bool) (a k h l : ℕ) :
    let s := model q bs a k h l
    evalLayer flags (tested s bs a k) = flagged s bs a k := by
  dsimp only
  funext i
  cases i with
  | reg i => simp [evalLayer,flags,flagged]
  | probe t => simp [evalLayer,flags,flagged]
  | flag r =>
    have hm : Slot.flag r ∈ flags.writes := by simp [flags]
    rw [evalLayer,if_pos hm]
    simp only [flags,dot_zero,zero_add,dot_basis,dot_sub,dot_add,condition_eval,flagged]
    change relu ((if pcIndex q = pcIndex (source r) then 1 else 0) + bv (fits bs k r) - 1) =
      if r = chosen q bs k then 1 else 0
    simp only [← choose_iff]
    unfold bv relu
    split_ifs <;> norm_num <;> simp_all


private inductive Op | copy (r : Reg) | zero | one | popBit (b : Bool) | pred | tick | push

private def op : Row → Reg → Op
  | r, .pc i => if pcIndex (target r) = i then .one else .zero
  | .read b, .digits => .popBit b
  | .read _, .counter | .read _, .half | .read true, .lower => .copy .acc
  | .read false, .lower => .pred
  | .expand _ true, .counter => .tick
  | .expand _ true, .acc | .expand true false, .acc => .push
  | _, i => .copy i

private def expr : Op → Slot → ℚ
  | .copy r => basis (.reg r) | .zero => 0 | .one => basis (.reg .carrier)
  | .popBit b => (10:ℚ) • basis (.reg .digits) - (if b then 2 else 1 : ℚ) • basis (.reg .carrier)
  | .pred => basis (.probe .pred)
  | .tick => (10:ℚ) • basis (.reg .counter) - basis (.reg .carrier)
  | .push => (1/10:ℚ) • (basis (.reg .carrier) + basis (.reg .acc))

private def den (s : BinaryInput.State) : Op → ℝ
  | .copy r => read s r | .zero => 0 | .one => 1
  | .popBit b => 10*s.digits - (if b then 2 else 1)
  | .pred => BinaryInput.dec s.acc
  | .tick => 10*s.counter-1
  | .push => BinaryInput.inc s.acc

private theorem expr_eval (q : PC) (bs : List Bool) (a k h l : ℕ) (o : Op) :
    let s := model q bs a k h l
    dot (expr o) (flagged s bs a k) = den s o := by
  dsimp only
  cases o <;> simp [expr,flagged,tested,render,signal,read,model,den,BinaryInput.inc,div_eq_mul_inv,mul_comm]
  case copy r => cases r <;> rfl
  case popBit b => cases b <;> norm_num [flagged,tested,render,read]
  case push => ring

private theorem read_range (q : PC) (bs : List Bool) (a k h l : ℕ) (i : Reg) :
    0 ≤ read (model q bs a k h l) i ∧ read (model q bs a k h l) i ≤ 1 := by
  have hu (n : ℕ) : 0 ≤ SeedCounter.code n ∧ SeedCounter.code n ≤ 1 := by
    have := SeedCounter.code_bounds n
    constructor <;> linarith
  cases i with
  | carrier => simp [read]
  | digits =>
    have ht := Stack.encode_bounds (bs.map bitGlyph)
    have hh := Stack.cap_lt_half 4
    constructor <;> dsimp only [read,model,bitStack] <;> linarith
  | pc i => simp [read]; split <;> norm_num
  | _ => exact hu _

private theorem den_range (q : PC) (bs : List Bool) (a k h l : ℕ) (o : Op) :
    -2 ≤ den (model q bs a k h l) o ∧ den (model q bs a k h l) o ≤ 4 := by
  have da : 0 ≤ bitStack bs ∧ bitStack bs < 1/2 := by
    have hw := Stack.encode_bounds (bs.map bitGlyph)
    exact ⟨hw.1, hw.2.trans_lt (Stack.cap_lt_half 4)⟩
  have ca := SeedCounter.code_bounds k
  have ac := SeedCounter.code_bounds a
  have hp := SeedCounter.code_bounds (a-1)
  cases o with
  | copy i => have := read_range q bs a k h l i; dsimp [den]; constructor <;> linarith
  | popBit b => cases b <;> norm_num [den,model] <;> constructor <;> linarith
  | _ => simp [den,model,BinaryInput.inc] <;> (try constructor) <;> linarith

private theorem pop_eq (b : Bool) (x : ℝ) :
    EncodedConstantParser.popBit b x = 10*x - (if b then 2 else 1) := by
  cases b <;> norm_num [EncodedConstantParser.popBit,bitGlyph,Stack.base,Stack.digit,Fin.coe_ofNat_eq_mod]

private def fire (r : Row) (s : BinaryInput.State) : BinaryInput.State :=
  match r with
  | .stop => {s with pc:=.done}
  | .read b => {s with pc:=.expand b, digits:=EncodedConstantParser.popBit b s.digits, counter:=s.acc,
                        half:=s.acc, lower:=if b then s.acc else BinaryInput.dec s.acc}
  | .expand b true => {s with pc:=.expand b, acc:=BinaryInput.inc s.acc, counter:=10*s.counter-1}
  | .expand b false => {s with pc:=.read, acc:=if b then BinaryInput.inc s.acc else s.acc}
  | .idle => {s with pc:=.done}

private theorem fire_eval (s : BinaryInput.State) (r : Row) (i : Reg) :
    den s (op r i) = read (fire r s) i := by
  cases i with
  | pc i =>
    have ht : (fire r s).pc = target r := by
      cases r with
      | expand b more => cases more <;> rfl
      | _ => rfl
    change den s (if pcIndex (target r) = i then .one else .zero) =
      if pcIndex (fire r s).pc = i then 1 else 0
    rw [ht]
    split <;> rfl
  | _ =>
    cases r with
    | read b => cases b <;> simp [op,fire,read,pop_eq,den]
    | expand b more => cases b <;> cases more <;> simp [op,fire,read,den]
    | _ => simp [op,fire,read,den]





private theorem selected (q : PC) (bs : List Bool) (a k h l : ℕ) :
    let s := model q bs a k h l
    fire (chosen q bs k) s = BinaryInput.step s := by
  cases q with
  | read => cases bs <;> simp [model,chosen,fire,BinaryInput.step]
  | expand b => cases k <;> simp [model,chosen,fire,BinaryInput.step,SeedCounter.nonempty_succ,SeedCounter.nonempty_zero]
  | done => rfl

theorem step_wf {s : BinaryInput.State} (hs : WellFormed s) : WellFormed (BinaryInput.step s) := by
  obtain ⟨q,bs,a,k,h,l,rfl⟩ := hs
  cases q with
  | read =>
    cases bs with
    | nil => exact ⟨.done,[],a,k,h,l,by simp [model,BinaryInput.step]⟩
    | cons b bs =>
      exact ⟨.expand b,bs,a,a,a,if b then a else a-1,by cases b <;> simp [model,BinaryInput.step]⟩
  | expand b =>
    cases k with
    | zero => exact ⟨.read,bs,if b then a+1 else a,0,h,l,by cases b <;> simp [model,BinaryInput.step,SeedCounter.nonempty_zero]⟩
    | succ k => exact ⟨.expand b,bs,a+1,k,h,l,by simp [model,BinaryInput.step,SeedCounter.nonempty_succ,SeedCounter.pop]⟩
  | done => exact ⟨.done,bs,a,k,h,l,rfl⟩

private def delta (r : Row) : Slot → Slot → ℚ
  | .reg i => expr (op r i) - basis (.reg i)
  | _ => 0

private def output := gateLayer (Slot.reg .carrier) Slot.flag delta

private theorem output_eval (q : PC) (bs : List Bool) (a k h l : ℕ) (i : Reg) :
    let s := model q bs a k h l
    evalLayer output (flagged s bs a k) (.reg i) = read (BinaryInput.step s) i := by
  dsimp only
  rw [output, gateLayer_eval (.reg .carrier) Slot.flag delta (flagged (model q bs a k h l) bs a k) (by rfl), Finset.sum_eq_single (chosen q bs k)]
  · simp only [delta,dot_sub,dot_basis,expr_eval]
    change _ + gate 5 _ (if chosen q bs k = chosen q bs k then 1 else 0) = _
    rw [if_pos rfl,gate_one,fire_eval,selected]
    change read (model q bs a k h l) i + (_ - read _ i) = _
    ring
  · intro r _ hr
    change gate 5 _ (if r = chosen q bs k then 1 else 0) = 0
    rw [if_neg hr]
    apply gate_zero
    simp only [delta,dot_sub,dot_basis,expr_eval]
    change |den _ _ - read _ i| ≤ _
    have := read_range q bs a k h l i
    have := den_range q bs a k h l (op r i)
    rw [abs_le]
    constructor <;> linarith
  · simp

abbrev Neuron := (Probe × Bool) ⊕ (Row ⊕ GateUnit Row Slot)
abbrev neurons := Fintype.card Neuron
private def layers : List (Layer Slot Neuron) :=
  [padLayerLeft _ probes, padLayerRight _ (padLayerLeft _ flags), padLayerRight _ (padLayerRight _ output)]
private def commit : Slot → Option Slot | .reg i => some (.reg i) | _ => none
def program : Circuit.Program width neurons :=
  ⟨layers.map (lower index (Fintype.equivFin Neuron)), lowerCommit index commit⟩
def groups : List (Groups.Group width neurons) := Circuit.compile program

theorem step_refines (s : BinaryInput.State) (hs : WellFormed s) :
    Groups.run groups (encoded s) = encoded (BinaryInput.step s) := by
  obtain ⟨q,bs,a,k,h,l,rfl⟩ := hs
  rw [groups, Circuit.compile_eval]
  unfold Circuit.eval program encoded
  rw [lower_run, lower_commit]
  apply congrArg (FiniteCircuit.encode index)
  funext i
  cases i with
  | reg i =>
    simpa only [commit,run,layers,EncodedParserGates.padLayerLeft_eval,
      EncodedParserGates.padLayerRight_eval,probes_eval,flags_eval,render] using output_eval q bs a k h l i
  | probe _ | flag _ => rfl


/-- Each iteration uses the same four groups. Fuel observes a prefix. -/
def groupWalk : ℕ → Vec width → Vec width
  | 0,v => v
  | k+1,v => groupWalk k (Groups.run groups v)

theorem groupWalk_refines (s : BinaryInput.State) (hs : WellFormed s) (fuel : ℕ) :
    groupWalk fuel (encoded s) = encoded (BinaryInput.walk fuel s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih => simpa only [groupWalk,BinaryInput.walk,step_refines s hs] using ih _ (step_wf hs)

theorem groupWalk_binary (n : ℕ) :
    let bs := ConstantParserPrefixCost.binary n
    groupWalk (BinaryInput.ticks 0 bs) (encoded (BinaryInput.start (bitStack bs))) =
      encoded ⟨.done,0,SeedCounter.code n,0,SeedCounter.code (n/2),SeedCounter.code ((n-1)/2)⟩ := by
  dsimp only
  rw [groupWalk_refines _ (start_wf _),BinaryInput.run_binary]

theorem done_fixed (s : BinaryInput.State) (hs : WellFormed s) (hd : s.pc = .done) :
    Groups.run groups (encoded s) = encoded s := by
  rw [step_refines _ hs]
  simp [BinaryInput.step,hd]

end
end Coconut.F4FixedFeedbackSchedule.BinaryPhysical

namespace Coconut.F4FixedFeedbackSchedule.BinaryHandoff

open FiniteCircuit EncodedParserGates

noncomputable section

abbrev Layout (q : ℕ) := Fin 13 ↪ Fin q
abbrev Neuron (q : ℕ) : Type := GateUnit PUnit (Fin q)
abbrev groupWidth (q : ℕ) := Fintype.card (Neuron q)

theorem groupWidth_eq (q : ℕ) : groupWidth q = 2 * q := by
  simp [groupWidth, Neuron, GateUnit, two_mul]

private def unitIndex {q : ℕ} (L : Layout q) : Fin (groupWidth q) :=
  (Fintype.equivFin (Neuron q)) (.inl (PUnit.unit, L 4))

/-- Form the conjunction from the three old Boolean ports. -/
def testGroup {q : ℕ} (L : Layout q) : Groups.Group q (groupWidth q) where
  A i := if i = L 4 then 0 else basis i
  C j := if j = unitIndex L then basis (L 1) + basis (L 2) + basis (L 3) - (2 : ℚ) • basis (L 0) else 0
  D i := if i = L 4 then basis (unitIndex L) else 0

def testValue {q : ℕ} (L : Layout q) (v : Vec q) : ℝ :=
  relu (v (L 1) + v (L 2) + v (L 3) - 2 * v (L 0))

theorem testGroup_eval {q : ℕ} (L : Layout q) (v : Vec q) (i : Fin q) :
    Groups.eval (testGroup L) v i = if i = L 4 then testValue L v else v i := by
  change dot ((testGroup L).A i) v + dot ((testGroup L).D i)
    (fun k => relu (dot ((testGroup L).C k) v)) = _
  by_cases hi : i = L 4 <;> simp [testGroup, hi, testValue]

private def diffRow {q : ℕ} (L : Layout q) (i : Fin q) : Fin q → ℚ :=
  if i = L 1 ∨ i = L 11 then -basis i
  else if i = L 8 then basis (L 5) - basis i
  else if i = L 9 then basis (L 6) - basis i
  else if i = L 10 then basis (L 7) - basis i
  else if i = L 12 then basis (L 0) - basis i
  else 0

def activeValue {q : ℕ} (L : Layout q) (v : Vec q) (i : Fin q) : ℝ :=
  if i = L 1 ∨ i = L 11 then 0
  else if i = L 8 then v (L 5)
  else if i = L 9 then v (L 6)
  else if i = L 10 then v (L 7)
  else if i = L 12 then v (L 0)
  else v i

private theorem diff_eval {q : ℕ} (L : Layout q) (v : Vec q) (i : Fin q) :
    dot (diffRow L i) v = activeValue L v i - v i := by
  unfold diffRow activeValue
  split_ifs <;> simp

private def conditionalLayer {q : ℕ} (L : Layout q) : Layer (Fin q) (Neuron q) :=
  gateLayer (L 0) (fun _ : PUnit => L 4) (fun _ => diffRow L)

private def loweredGroup {q : ℕ} (L : Layout q) : Groups.Group q (groupWidth q) :=
  Circuit.compileLayer (lower (Equiv.refl _) (Fintype.equivFin _) (conditionalLayer L))

def transferGroup {q : ℕ} (L : Layout q) : Groups.Group q (groupWidth q) where
  A i := if i = L 4 then 0 else (loweredGroup L).A i
  C := (loweredGroup L).C
  D i := if i = L 4 then 0 else (loweredGroup L).D i

private theorem lowered_eval {q : ℕ} (L : Layout q) (v : Vec q) (hc : v (L 0) = 1) (i : Fin q) :
    Groups.eval (loweredGroup L) v i = v i + gate 5 (dot (diffRow L i) v) (v (L 4)) := by
  have he := congrFun (lower_eval (Equiv.refl (Fin q)) (Fintype.equivFin _) (conditionalLayer L) v) i
  change Circuit.evalLayer (lower (Equiv.refl _) (Fintype.equivFin _) (conditionalLayer L)) v i =
    evalLayer (conditionalLayer L) v i at he
  unfold loweredGroup
  rw [Circuit.compileLayer_eval, he]
  simp [conditionalLayer, gateLayer_eval _ _ _ _ hc]

theorem transferGroup_eval {q : ℕ} (L : Layout q) (v : Vec q) (hc : v (L 0) = 1) (i : Fin q) :
    Groups.eval (transferGroup L) v i = if i = L 4 then 0 else
      v i + gate 5 (activeValue L v i - v i) (v (L 4)) := by
  change dot ((transferGroup L).A i) v + dot ((transferGroup L).D i)
    (fun k => relu (dot ((transferGroup L).C k) v)) = _
  by_cases hi : i = L 4
  · simp [transferGroup, hi]
  · simp only [transferGroup, if_neg hi]
    exact (lowered_eval L v hc i).trans (by rw [diff_eval])

def groups {q : ℕ} (L : Layout q) : List (Groups.Group q (groupWidth q)) := [testGroup L, transferGroup L]

def fires {q : ℕ} (L : Layout q) (v : Vec q) : Prop := v (L 1) = 1 ∧ v (L 2) = 1 ∧ v (L 3) = 1

instance {q : ℕ} (L : Layout q) (v : Vec q) : Decidable (fires L v) := inferInstanceAs
  (Decidable (v (L 1) = 1 ∧ v (L 2) = 1 ∧ v (L 3) = 1))

def result {q : ℕ} (L : Layout q) (v : Vec q) (i : Fin q) : ℝ :=
  if i = L 4 then 0 else if fires L v then activeValue L v i else v i

theorem result_off {q : ℕ} (L : Layout q) (v : Vec q) (hf : ¬ fires L v) (hscratch : v (L 4) = 0) :
    result L v = v := by
  funext i
  by_cases h : i = L 4 <;> simp [result, hf, h, hscratch]

theorem result_keeps {q : ℕ} (L : Layout q) (v : Vec q) (i : Fin q) (h1 : i ≠ L 1)
    (h4 : i ≠ L 4) (h8 : i ≠ L 8) (h9 : i ≠ L 9) (h10 : i ≠ L 10)
    (h11 : i ≠ L 11) (h12 : i ≠ L 12) : result L v i = v i := by
  simp [result, activeValue, h1, h4, h8, h9, h10, h11, h12]

theorem result_ports {q : ℕ} (L : Layout q) (v : Vec q) (hf : fires L v) (hc : v (L 0) = 1) :
    result L v (L 1) = 0 ∧ result L v (L 4) = 0 ∧ result L v (L 8) = v (L 5) ∧
    result L v (L 9) = v (L 6) ∧ result L v (L 10) = v (L 7) ∧
    result L v (L 11) = 0 ∧ result L v (L 12) = 1 := by
  simp only [result, activeValue, hf, if_true, EmbeddingLike.apply_eq_iff_eq, hc]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

set_option maxHeartbeats 800000 in
theorem run_eq {q : ℕ} (L : Layout q) (v : Vec q) (hc : v (L 0) = 1)
    (hflags : ∀ j : Fin 13, 1 ≤ j.val → j.val ≤ 3 → v (L j) = 0 ∨ v (L j) = 1)
    (hbounded : ∀ j : Fin 13, 5 ≤ j.val → |v (L j)| ≤ 1) :
    Groups.run (groups L) v = result L v := by
  let w := Groups.eval (testGroup L) v
  have hold {j : Fin 13} (h : j ≠ 4) : w (L j) = v (L j) := by
    simp [w, testGroup_eval, L.injective.ne h]
  have h4 : w (L 4) = if fires L v then 1 else 0 := by
    change Groups.eval (testGroup L) v (L 4) = _
    rw [testGroup_eval, if_pos rfl]
    rcases hflags 1 (by decide) (by decide) with h1 | h1 <;>
      rcases hflags 2 (by decide) (by decide) with h2 | h2 <;>
      rcases hflags 3 (by decide) (by decide) with h3 | h3 <;>
      norm_num [testValue, fires, h1, h2, h3, hc, relu]
  have hw0 := (hold (j := 0) (by decide)).trans hc
  have hb (j : Fin 13) (hj : 5 ≤ j.val) : -1 ≤ w (L j) ∧ w (L j) ≤ 1 := by
    rw [hold (by intro h; subst j; contradiction)]
    exact abs_le.mp (hbounded j hj)
  have h1 : -1 ≤ w (L 1) ∧ w (L 1) ≤ 1 := by
    rw [hold (by decide)]
    rcases hflags 1 (by decide) (by decide) with h | h <;> rw [h] <;> norm_num
  have bound (i : Fin q) : |activeValue L w i - w i| ≤ 5 := by
    have h5 := hb 5 (by decide)
    have h6 := hb 6 (by decide)
    have h7 := hb 7 (by decide)
    have h8 := hb 8 (by decide)
    have h9 := hb 9 (by decide)
    have h10 := hb 10 (by decide)
    have h11 := hb 11 (by decide)
    have h12 := hb 12 (by decide)
    rw [abs_le]
    unfold activeValue
    split_ifs with h h h h h
    · rcases h with h | h <;> subst i <;> constructor <;> linarith
    all_goals first | subst i; constructor <;> linarith | constructor <;> linarith
  funext i
  change Groups.eval (transferGroup L) w i = _
  rw [transferGroup_eval L w hw0, h4]
  unfold result
  by_cases hi : i = L 4
  · simp [hi]
  · have hwi : w i = v i := by simp [w, testGroup_eval, hi]
    simp only [if_neg hi]
    by_cases hf : fires L v
    · simp only [if_pos hf, gate_one]
      rw [show w i + (activeValue L w i - w i) = activeValue L w i by ring]
      unfold activeValue
      split_ifs <;> first | rfl | exact hold (by decide) | exact hwi
    · simp only [if_neg hf, gate_zero (bound i), add_zero]
      exact hwi

end
end Coconut.F4FixedFeedbackSchedule.BinaryHandoff

namespace Coconut.F4FixedFeedbackSchedule.MultiHeadPhysical

open CausalNetwork

/-- The supplied heads append full-width keys and values. Their common output
projection is zero, so only the group weights affect the hidden computation. -/
def block {p H d r : ℕ} (hp : 0 < p) (hH : 0 < H) (eps K : ℚ) (heps : 0 < eps)
    (heads : Fin H → Head p d) (g : Groups.Group p r) : AttentionBlock.Parameters p H d r where
  physical_pos := hp
  head_count_pos := hH
  eps := eps
  eps_pos := heps
  heads := heads
  WO := 0
  bO := 0
  W1 := firstWeights g.C
  b1 := 0
  W2 := secondWeights K g.A g.D
  b2 := 0

def network {p H d r : ℕ} (hp : 0 < p) (hH : 0 < H) (eps K : ℚ) (heps : 0 < eps)
    (heads : Fin H → Head p d) (gs : List (Groups.Group p r)) : Network p H d r :=
  gs.map (block hp hH eps K heps heads)

section

variable {p H d r : ℕ} (hp : 0 < p) (hH : 0 < H)
  (eps K : ℚ) (heps : 0 < eps) (heads : Fin H → Head p d)

theorem network_length (gs : List (Groups.Group p r)) :
    (network hp hH eps K heps heads gs).length = gs.length := by simp [network]

private theorem finish (g : Groups.Group p r) (x : Phys p) (a : Fin H → Vec d) :
    AttentionBlock.finish (block hp hH eps K heps heads g) x a = computationBlock eps K g.A g.C g.D x := by
  have hm : AttentionBlock.mix (block hp hH eps K heps heads g) a = 0 := by
    funext i
    simp [AttentionBlock.mix, block, qmul]
  have hf (y : Phys p) : AttentionBlock.feedForward (block hp hH eps K heps heads g) y =
      ffn K g.A g.C g.D y := by
    simp [AttentionBlock.feedForward, block, ffn]
    rfl
  simp only [AttentionBlock.finish, hm, add_zero, hf, computationBlock]
  rfl

theorem pass_output {t : ℕ} (gs : List (Groups.Group p r))
    (past : Caches (network hp hH eps K heps heads gs) t) (x : Phys p) :
    (pass (network hp hH eps K heps heads gs) past x).1 = Groups.runBlocks eps K gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (pass (network hp hH eps K heps heads gs) past.2
      (AttentionBlock.finish (block hp hH eps K heps heads g) x _)).1 = _
    erw [finish, ih]
    rfl

theorem pass_pair (hK : 0 < K) {t : ℕ} (gs : List (Groups.Group p r))
    (past : Caches (network hp hH eps K heps heads gs) t) {a : ℝ} (ha : 0 < a) (v : Vec p) :
    (pass (network hp hH eps K heps heads gs) past (a • pair v)).1 =
      Groups.runScale eps K gs a v • pair (Groups.run gs v) := by
  rw [pass_output, Groups.runBlocks_pair hp eps K heps hK gs ha v]

theorem continue_pair (hK : 0 < K) {t : ℕ} (gs : List (Groups.Group p r))
    (initial : FeedbackPrefix.State (network hp hH eps K heps heads gs) t)
    {c : ℝ} (hc : 0 < c) (v : Vec p) (hhidden : initial.hidden = c • pair v) (k : ℕ) :
    ∃ a : ℝ, 0 < a ∧ (Prefill.continueRun (network hp hH eps K heps heads gs) initial k).hidden =
      a • pair ((Groups.run gs)^[k] v) := by
  induction k with
  | zero => exact ⟨c, hc, hhidden⟩
  | succ k ih =>
    obtain ⟨a, ha, hout⟩ := ih
    let net := network hp hH eps K heps heads gs
    let s := Prefill.continueRun net initial k
    let w := (Groups.run gs)^[k] v
    refine ⟨_, Groups.runScale_pos eps K heps hK gs ha w, ?_⟩
    change (pass net s.caches s.hidden).1 = _
    rw [show s.hidden = a • pair w from hout, pass_pair hp hH eps K heps heads hK gs _ ha w,
      Function.iterate_succ_apply']

theorem layer_head (gs : List (Groups.Group p r))
    (i : Fin (network hp hH eps K heps heads gs).length) (a : Fin H) :
    layerHead (network hp hH eps K heps heads gs) i a = heads a := by
  rcases i with ⟨n, hn⟩
  change ((gs.map (block hp hH eps K heps heads))[n]'hn).heads a = heads a
  erw [List.getElem_map]
  rfl

/-- At every layer the original entries remain intact, and the new key and
value are computed by the supplied head at that layer's actual input. -/
theorem continue_cache {t : ℕ} (gs : List (Groups.Group p r))
    (s : FeedbackPrefix.State (network hp hH eps K heps heads gs) t) (k : ℕ) :
    let net := network hp hH eps K heps heads gs
    ∀ (i : Fin net.length) (a : Fin H),
      (∀ j : Fin t, cacheAt net (Prefill.continueRun net s k).caches i a (j.castAdd k) =
        cacheAt net s.caches i a j) ∧
      cacheAt net (Prefill.continueRun net s (k+1)).caches i a (Fin.last (t+k)) =
        bornKV (heads a) (passInput net (Prefill.continueRun net s k).caches
          (Prefill.continueRun net s k).hidden i) := by
  intro net i a
  refine ⟨Physical.continue_frozen net s k i a, ?_⟩
  rw [Physical.continue_current, layer_head]

end
end Coconut.F4FixedFeedbackSchedule.MultiHeadPhysical

namespace Coconut.F4FixedFeedbackSchedule.Joined

open CausalNetwork

noncomputable section

/-- The caller's original arithmetic coordinates, two independent digit
controllers, the pending latch, and the handoff detector scratch. -/
abbrev Coordinate (p : ℕ) := Fin (Width p) ⊕ ((Bool × Fin BinaryPhysical.width) ⊕ Bool)
abbrev width (p : ℕ) := Fintype.card (Coordinate p)

def order (p : ℕ) : Coordinate p ≃ Fin (width p) := Fintype.equivFin _

def arithmetic (p : ℕ) : Fin (Width p) ↪ Fin (width p) where
  toFun i := order p (.inl i)
  inj' _ _ h := Sum.inl.inj ((order p).injective h)

def digits (p : ℕ) (isLength : Bool) : Fin BinaryPhysical.width ↪ Fin (width p) where
  toFun i := order p (.inr (.inl (isLength, i)))
  inj' _ _ h := by
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj ((order p).injective h)))

def latch (p : ℕ) (scratch : Bool) : Fin (width p) :=
  order p (.inr (.inr scratch))

private theorem arithmetic_loc_inj (p : ℕ) : Function.Injective (@location p) := by
  intro i j h
  unfold location at h
  exact Equiv.injective _ h

private theorem binary_loc_inj : Function.Injective BinaryPhysical.location := by
  intro i j h
  exact BinaryPhysical.Slot.reg.inj (BinaryPhysical.index.injective h)

private def handCoordinates (p : ℕ) : Fin 13 → Coordinate p :=
  ![.inl (location (.reg .carrier)), .inr (.inr false),
    .inr (.inl (false, BinaryPhysical.location (.pc 3))),
    .inr (.inl (true, BinaryPhysical.location (.pc 3))), .inr (.inr true),
    .inr (.inl (true, BinaryPhysical.location .acc)),
    .inr (.inl (false, BinaryPhysical.location .lower)),
    .inr (.inl (false, BinaryPhysical.location .half)),
    .inl (location (.reg .rounds)), .inl (location (.reg .squareBudget)),
    .inl (location (.reg .productBudget)), .inl (location (.pc .ordinary)),
    .inl (location (.pc .loop))]

set_option maxHeartbeats 600000 in
private theorem handCoordinates_inj (p : ℕ) : Function.Injective (handCoordinates p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [handCoordinates, (arithmetic_loc_inj p).eq_iff, binary_loc_inj.eq_iff]

def handPorts (p : ℕ) : Fin 13 ↪ Fin (width p) :=
  (⟨handCoordinates p, handCoordinates_inj p⟩ : Fin 13 ↪ Coordinate p).trans (order p).toEmbedding

def pack {p : ℕ} (arith : Vec (Width p)) (prec count : Vec BinaryPhysical.width)
    (pending : ℝ) : Vec (width p) :=
  fun i => match (order p).symm i with
    | .inl j => arith j
    | .inr (.inl (false, j)) => prec j
    | .inr (.inl (true, j)) => count j
    | .inr (.inr false) => pending
    | .inr (.inr true) => 0

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem pack_arithmetic {p : ℕ} (a : Vec (Width p)) (b c : Vec BinaryPhysical.width)
    (f : ℝ) (i : Fin (Width p)) : pack a b c f (arithmetic p i) = a i := by
  simp [pack, arithmetic]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem pack_precision {p : ℕ} (a : Vec (Width p)) (b c : Vec BinaryPhysical.width)
    (f : ℝ) (i : Fin BinaryPhysical.width) : pack a b c f (digits p false i) = b i := by
  simp [pack, digits]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem pack_count {p : ℕ} (a : Vec (Width p)) (b c : Vec BinaryPhysical.width)
    (f : ℝ) (i : Fin BinaryPhysical.width) : pack a b c f (digits p true i) = c i := by
  simp [pack, digits]

@[simp] theorem pack_pending {p : ℕ} (a : Vec (Width p)) (b c : Vec BinaryPhysical.width)
    (f : ℝ) : pack a b c f (latch p false) = f := by simp [pack, latch]

@[simp] theorem pack_scratch {p : ℕ} (a : Vec (Width p)) (b c : Vec BinaryPhysical.width)
    (f : ℝ) : pack a b c f (latch p true) = 0 := by simp [pack, latch]

set_option backward.isDefEq.respectTransparency false in
private theorem pack_ext {p : ℕ} {v : Vec (width p)} {a : Vec (Width p)}
    {b c : Vec BinaryPhysical.width} {f : ℝ}
    (ha : ∀ i, v (arithmetic p i) = a i)
    (hb : ∀ i, v (digits p false i) = b i)
    (hc : ∀ i, v (digits p true i) = c i)
    (hf : v (latch p false) = f) (hz : v (latch p true) = 0) :
    v = pack a b c f := by
  funext i
  obtain ⟨k, rfl⟩ := (order p).surjective i
  rcases k with j | ⟨⟨d,j⟩ | d⟩
  · simpa [arithmetic, pack] using ha j
  · cases d
    · simpa [digits, pack] using hb j
    · simpa [digits, pack] using hc j
  · cases d
    · simpa [latch, pack] using hf
    · simpa [latch, pack] using hz

end

end Coconut.F4FixedFeedbackSchedule.Joined

namespace Coconut.F4FixedFeedbackSchedule.Joined

open CausalNetwork
noncomputable section

abbrev neurons (p : ℕ) :=
  Fintype.card (Unit p) + BinaryPhysical.neurons + BinaryHandoff.groupWidth (width p)

private def liftNeurons {m n : ℕ} (h : m ≤ n) : Fin m ↪ Fin n :=
  ⟨fun i => ⟨i.val, i.isLt.trans_le h⟩, fun _ _ he => Fin.ext (congrArg (fun j : Fin n => j.val) he)⟩

private def arithGroups (p : ℕ) : List (Groups.Group (width p) (neurons p)) :=
  extendGroups (arithmetic p) (liftNeurons (by unfold neurons; omega)) (Circuit.compile (program p))

private def digitGroups (p : ℕ) (count : Bool) : List (Groups.Group (width p) (neurons p)) :=
  extendGroups (digits p count) (liftNeurons (by unfold neurons; omega)) BinaryPhysical.groups

private def copyGroups (p : ℕ) : List (Groups.Group (width p) (neurons p)) :=
  extendGroups (Function.Embedding.refl _) (liftNeurons (by unfold neurons; omega))
    (BinaryHandoff.groups (handPorts p))

/-- The handoff tests both old terminal flags. That makes the first arithmetic
step occur on the pass after the transfer, with no host action between them. -/
def groups (p : ℕ) : List (Groups.Group (width p) (neurons p)) :=
  arithGroups p ++ copyGroups p ++ digitGroups p false ++ digitGroups p true

set_option backward.isDefEq.respectTransparency false in
private theorem activ_arith {p : ℕ} (a : Vec (Width p)) (b c : Vec BinaryPhysical.width)
    (f : ℝ) :
    Groups.run (arithGroups p) (pack a b c f) =
      pack (Groups.run (Circuit.compile (program p)) a) b c f := by
  apply pack_ext
  · intro i
    simpa [arithGroups] using congrFun (extendGroups_reads (arithmetic p)
      (liftNeurons (by unfold neurons; omega)) (Circuit.compile (program p)) (pack a b c f)) i
  · intro i
    rw [arithGroups, extendGroups_keeps _ _ _ _ _ (by simp [arithmetic, digits])]
    simp
  · intro i
    rw [arithGroups, extendGroups_keeps _ _ _ _ _ (by simp [arithmetic, digits])]
    simp
  · rw [arithGroups, extendGroups_keeps _ _ _ _ _ (by simp [arithmetic, latch])]
    simp
  · rw [arithGroups, extendGroups_keeps _ _ _ _ _ (by simp [arithmetic, latch])]
    simp

set_option backward.isDefEq.respectTransparency false in
private theorem activ_precision {p : ℕ} (a : Vec (Width p)) (b c : Vec BinaryPhysical.width)
    (f : ℝ) : Groups.run (digitGroups p false) (pack a b c f) =
      pack a (Groups.run BinaryPhysical.groups b) c f := by
  apply pack_ext
  · intro i
    rw [digitGroups, extendGroups_keeps _ _ _ _ _ (by simp [arithmetic, digits])]
    simp
  · intro i
    simpa [digitGroups] using congrFun (extendGroups_reads (digits p false)
      (liftNeurons (by unfold neurons; omega)) BinaryPhysical.groups (pack a b c f)) i
  · intro i
    rw [digitGroups, extendGroups_keeps _ _ _ _ _ (by simp [digits])]
    simp
  · rw [digitGroups, extendGroups_keeps _ _ _ _ _ (by simp [digits, latch])]
    simp
  · rw [digitGroups, extendGroups_keeps _ _ _ _ _ (by simp [digits, latch])]
    simp

set_option backward.isDefEq.respectTransparency false in
private theorem activ_count {p : ℕ} (a : Vec (Width p)) (b c : Vec BinaryPhysical.width)
    (f : ℝ) : Groups.run (digitGroups p true) (pack a b c f) =
      pack a b (Groups.run BinaryPhysical.groups c) f := by
  apply pack_ext
  · intro i
    rw [digitGroups, extendGroups_keeps _ _ _ _ _ (by simp [arithmetic, digits])]
    simp
  · intro i
    rw [digitGroups, extendGroups_keeps _ _ _ _ _ (by simp [digits])]
    simp
  · intro i
    simpa [digitGroups] using congrFun (extendGroups_reads (digits p true)
      (liftNeurons (by unfold neurons; omega)) BinaryPhysical.groups (pack a b c f)) i
  · rw [digitGroups, extendGroups_keeps _ _ _ _ _ (by simp [digits, latch])]
    simp
  · rw [digitGroups, extendGroups_keeps _ _ _ _ _ (by simp [digits, latch])]
    simp

private theorem activ_copy {p : ℕ} (v : Vec (width p)) :
    Groups.run (copyGroups p) v = Groups.run (BinaryHandoff.groups (handPorts p)) v := by
  simpa [copyGroups] using (extendGroups_reads (Function.Embedding.refl (Fin (width p)))
    (liftNeurons (n := neurons p) (by unfold neurons; omega)) (BinaryHandoff.groups (handPorts p)) v)

private theorem width_pos (p : ℕ) : 0 < width p :=
  Fintype.card_pos_iff.mpr ⟨.inr (.inr false)⟩

def network (p : ℕ) (eps K : ℚ) (heps : 0 < eps) :
    Network (width p) 1 1 (neurons p) :=
  Physical.network (width_pos p) eps K heps (groups p)

theorem network_depth (p : ℕ) (eps K : ℚ) (heps : 0 < eps) :
    (network p eps K heps).length = 14 := rfl

end

end Coconut.F4FixedFeedbackSchedule.Joined

namespace Coconut.F4FixedFeedbackSchedule.Joined

open F4SquareProductGates

noncomputable section

def statePack {p : ℕ} (s : State) (keep : Vec p) (prec count : BinaryInput.State)
    (pending : ℝ) : Vec (width p) :=
  pack (encoded s keep) (BinaryPhysical.encoded prec) (BinaryPhysical.encoded count) pending

def waiting (x y : ℝ) : State := { entry 0 0 x y with stage := .ordinary }

private theorem counter_mem (n : ℕ) : SeedCounter.code n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(SeedCounter.code_bounds n).1, (SeedCounter.code_bounds n).2.le.trans (by norm_num)⟩

private theorem waiting_valid (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    (waiting x y).Valid := by
  refine ⟨?_, by norm_num [waiting, entry]⟩
  intro i hi
  cases i <;> first
    | exact hx
    | exact hy
    | exact counter_mem _
    | exact (hi rfl).elim
    | norm_num [waiting, entry, State.read]

private theorem waiting_step (x y : ℝ) : step (waiting x y) = waiting x y := rfl

private theorem code_abs (n : ℕ) : |SeedCounter.code n| ≤ 1 :=
  (abs_of_nonneg (SeedCounter.code_bounds n).1).trans_le (counter_mem n).2

private theorem code_fields (s : BinaryInput.State) (h : BinaryPhysical.WellFormed s) :
    |s.acc| ≤ 1 ∧ |s.half| ≤ 1 ∧ |s.lower| ≤ 1 := by
  obtain ⟨q, bs, a, k, h, l, rfl⟩ := h
  exact ⟨code_abs a, code_abs h, code_abs l⟩

private theorem hand_values {p : ℕ} (s : State) (v : Vec p) (b c : BinaryInput.State)
    (f : ℝ) (i : Fin 13) :
    statePack s v b c f (handPorts p i) =
      ![1, f, BinaryPhysical.read b (.pc 3), BinaryPhysical.read c (.pc 3), 0,
        c.acc, b.lower, b.half, SeedCounter.code s.rounds, SeedCounter.code s.squareBudget,
        SeedCounter.code s.productBudget, if s.stage = .ordinary then 1 else 0,
        if s.stage = .loop then 1 else 0] i := by
  fin_cases i <;>
    simp [handPorts, handCoordinates, statePack, pack, encoded_coordinate, render,
      State.read, BinaryPhysical.read]

private theorem reads_done (s : BinaryInput.State) :
    BinaryPhysical.read s (.pc 3) = (if s.pc = .done then 1 else 0) := by
  have h0 : (0 : Fin 4) ≠ 3 := by decide
  have h1 : (1 : Fin 4) ≠ 3 := by decide
  have h2 : (2 : Fin 4) ≠ 3 := by decide
  cases h : s.pc with
  | read => simp [BinaryPhysical.read, BinaryPhysical.pcIndex, h, h0]
  | expand b => cases b <;> simp [BinaryPhysical.read, BinaryPhysical.pcIndex, h, h1, h2]
  | done => simp [BinaryPhysical.read, BinaryPhysical.pcIndex, h]

private theorem hand_run {p : ℕ} (s : State) (v : Vec p) (b c : BinaryInput.State) (f : ℝ)
    (hb : BinaryPhysical.WellFormed b) (hc : BinaryPhysical.WellFormed c)
    (hf : f = 0 ∨ f = 1) :
    Groups.run (copyGroups p) (statePack s v b c f) =
      BinaryHandoff.result (handPorts p) (statePack s v b c f) := by
  rw [activ_copy]
  apply BinaryHandoff.run_eq
  · rw [hand_values]; rfl
  · intro i h1 h3
    rw [hand_values]
    fin_cases i <;> norm_num at h1 <;> norm_num at h3
    · exact hf
    · by_cases h : b.pc = .done <;> simp [reads_done, h]
    · by_cases h : c.pc = .done <;> simp [reads_done, h]
  · intro i h
    rw [hand_values]
    obtain ⟨_, hhalf, hlower⟩ := code_fields b hb
    obtain ⟨hacc, _, _⟩ := code_fields c hc
    fin_cases i <;> norm_num at h
    · exact hacc
    · exact hlower
    · exact hhalf
    · exact code_abs _
    · exact code_abs _
    · exact code_abs _
    all_goals simp; split <;> norm_num

private theorem pass_copy_off {p : ℕ} (s : State) (v : Vec p) (b c : BinaryInput.State)
    (f : ℝ) (hb : BinaryPhysical.WellFormed b) (hc : BinaryPhysical.WellFormed c)
    (hf : f = 0 ∨ f = 1) (hn : ¬ (f = 1 ∧ b.pc = .done ∧ c.pc = .done)) :
    Groups.run (copyGroups p) (statePack s v b c f) = statePack s v b c f := by
  rw [hand_run s v b c f hb hc hf]
  have hnot : ¬ BinaryHandoff.fires (handPorts p) (statePack s v b c f) := by
    simpa [BinaryHandoff.fires, hand_values, reads_done] using hn
  have hzero : statePack s v b c f (handPorts p 4) = 0 := by rw [hand_values]; rfl
  funext i
  by_cases he : i = handPorts p 4
  · subst i
    simp [BinaryHandoff.result, hzero]
  · simp [BinaryHandoff.result, he, hnot]

private theorem arithmetic_location_surj (p : ℕ) : Function.Surjective (@location p) := by
  unfold location
  exact Equiv.surjective _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem pass_copy_on {p : ℕ} (u n : ℕ) (x y : ℝ) (v : Vec p)
    (hb : BinaryPhysical.WellFormed (binaryDone u)) (hc : BinaryPhysical.WellFormed (binaryDone n)) :
    Groups.run (copyGroups p) (statePack (waiting x y) v (binaryDone u) (binaryDone n) 1) =
      statePack (entry u n x y) v (binaryDone u) (binaryDone n) 0 := by
  rw [hand_run _ _ _ _ _ hb hc (Or.inr rfl)]
  have hon : BinaryHandoff.fires (handPorts p) (statePack (waiting x y) v (binaryDone u) (binaryDone n) 1) := by
    simp [BinaryHandoff.fires, hand_values, reads_done, binaryDone]
  apply pack_ext
  · intro i
    simp only [BinaryHandoff.result, if_pos hon]
    obtain ⟨j, rfl⟩ := (arithmetic_location_surj p) i
    cases j <;> rename_i k
    all_goals first | cases (k : Reg) | cases (k : Stage) | skip
    all_goals simp [BinaryHandoff.activeValue, handPorts,
      handCoordinates, arithmetic, statePack, pack, encoded_coordinate, render, State.read,
      (arithmetic_loc_inj p).eq_iff, waiting, entry, binaryDone, squarePrecision, productPrecision,
      BinaryPhysical.read]
  · intro i
    simp only [BinaryHandoff.result, if_pos hon]
    simp [BinaryHandoff.activeValue, handPorts, handCoordinates,
      digits, statePack, pack]
  · intro i
    simp only [BinaryHandoff.result, if_pos hon]
    simp [BinaryHandoff.activeValue, handPorts, handCoordinates,
      digits, statePack, pack]
  · simp only [BinaryHandoff.result, if_pos hon]
    simp [BinaryHandoff.activeValue, handPorts, handCoordinates, latch]
  · simp only [BinaryHandoff.result, if_pos hon]
    simp [handPorts, handCoordinates, latch]

end

end Coconut.F4FixedFeedbackSchedule.Joined

namespace Coconut.F4FixedFeedbackSchedule.Joined

open CausalNetwork
noncomputable section

def start {p : ℕ} (u n : ℕ) (x y : ℝ) (kept : Vec p) : Vec (width p) :=
  statePack (waiting x y) kept (binaryStart u) (binaryStart n) 1

def running {p : ℕ} (u n : ℕ) (kept : Vec p) (s : State) : Vec (width p) :=
  statePack s kept (binaryDone u) (binaryDone n) 0

def totalPasses (u n : ℕ) : ℕ := binaryPairTicks u n + 1 + (n * roundSteps u + 1)

def outputState (u n : ℕ) (x y : ℝ) : State :=
  let out := repeatedResult u n x y
  { entry u 0 out.1 out.2 with stage := .ordinary }

theorem walk_wf (j n : ℕ) : BinaryPhysical.WellFormed (BinaryInput.walk j (binaryStart n)) := by
  induction j with
  | zero => exact BinaryPhysical.start_wf _
  | succ j ih => rw [binary_walk_succ]; exact BinaryPhysical.step_wf ih

private theorem done_wf (n : ℕ) : BinaryPhysical.WellFormed (binaryDone n) := by
  rw [← binary_done_ge n (binaryTicks n) le_rfl]
  exact walk_wf _ _

private theorem arith_pass {p : ℕ} (s : State) (v : Vec p) (b c : BinaryInput.State)
    (f : ℝ) (hs : s.Valid) :
    Groups.run (arithGroups p) (statePack s v b c f) = statePack (step s) v b c f := by
  unfold statePack
  rw [activ_arith, pass_refines _ _ hs]

private theorem bits_pass {p : ℕ} (s : State) (v : Vec p) (b c : BinaryInput.State) (f : ℝ)
    (hb : BinaryPhysical.WellFormed b) (hc : BinaryPhysical.WellFormed c) :
    Groups.run (digitGroups p true) (Groups.run (digitGroups p false) (statePack s v b c f)) =
      statePack s v (BinaryInput.step b) (BinaryInput.step c) f := by
  unfold statePack
  rw [activ_precision, activ_count, BinaryPhysical.step_refines _ hb, BinaryPhysical.step_refines _ hc]

private theorem bits_done {p : ℕ} (s : State) (v : Vec p) (u n : ℕ) (f : ℝ) :
    Groups.run (digitGroups p true)
      (Groups.run (digitGroups p false) (statePack s v (binaryDone u) (binaryDone n) f)) =
      statePack s v (binaryDone u) (binaryDone n) f := by
  rw [bits_pass _ _ _ _ _ (done_wf u) (done_wf n)]
  rfl

/-- Before transfer, the only active instructions are the two actual
binary controllers. In particular the old x and y have not been touched. -/
theorem load_pass {p : ℕ} (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (v : Vec p)
    (b c : BinaryInput.State) (hb : BinaryPhysical.WellFormed b) (hc : BinaryPhysical.WellFormed c)
    (ht : ¬ (b.pc = .done ∧ c.pc = .done)) :
    Groups.run (groups p) (statePack (waiting x y) v b c 1) =
      statePack (waiting x y) v (BinaryInput.step b) (BinaryInput.step c) 1 := by
  simp only [groups, Groups.run_append]
  rw [arith_pass _ _ _ _ _ (waiting_valid x y hx hy), waiting_step,
    pass_copy_off _ _ _ _ _ hb hc (Or.inr rfl) (fun h => ht h.2), bits_pass _ _ _ _ _ hb hc]

theorem handoff_pass {p : ℕ} (u n : ℕ) (x y : ℝ)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (v : Vec p) :
    Groups.run (groups p) (statePack (waiting x y) v (binaryDone u) (binaryDone n) 1) =
       running u n v (entry u n x y) := by
  simp only [groups, Groups.run_append, running]
  rw [arith_pass _ _ _ _ _ (waiting_valid x y hx hy), waiting_step,
    pass_copy_on _ _ _ _ _ (done_wf u) (done_wf n), bits_done]

theorem arithmetic_pass {p : ℕ} (u n : ℕ) (s : State) (v : Vec p) (hs : s.Valid) :
    Groups.run (groups p) (running u n v s) = running u n v (step s) := by
  simp only [groups, Groups.run_append, running]
  rw [arith_pass _ _ _ _ _ hs, pass_copy_off _ _ _ _ _ (done_wf u) (done_wf n) (Or.inl rfl)
    (by norm_num), bits_done]

theorem load_prefix {p : ℕ} (u n : ℕ) (x y : ℝ)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (kept : Vec p) (j : ℕ)
    (hj : j ≤ binaryPairTicks u n) :
    ((Groups.run (groups p))^[j]) (start u n x y kept) =
      statePack (waiting x y) kept (BinaryInput.walk j (binaryStart u))
        (BinaryInput.walk j (binaryStart n)) 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hg := (binary_pair_done_iff u n j).not.mpr (show ¬binaryPairTicks u n ≤ j by omega)
    rw [Function.iterate_succ_apply', ih (by omega),
      load_pass x y hx hy kept _ _ (walk_wf j u) (walk_wf j n) hg,
      binary_walk_succ, binary_walk_succ]

theorem run_to_handoff {p : ℕ} (u n : ℕ) (x y : ℝ)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (kept : Vec p) :
    ((Groups.run (groups p))^[binaryPairTicks u n+1]) (start u n x y kept) =
      running u n kept (entry u n x y) := by
  rw [Function.iterate_succ_apply', load_prefix u n x y hx hy kept _ le_rfl,
    binary_done_ge u (binaryPairTicks u n) (le_max_left _ _),
    binary_done_ge n (binaryPairTicks u n) (le_max_right _ _), handoff_pass u n x y hx hy kept]

theorem run_groups {p : ℕ} (u n : ℕ) (x y : ℝ)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (kept : Vec p) :
    ((Groups.run (groups p))^[totalPasses u n]) (start u n x y kept) =
      running u n kept (outputState u n x y) := by
  apply binary_ratio_timed _ (statePack (waiting x y) kept · · 1) (running u n kept) u n x y hx hy
  · intro j
    exact load_pass x y hx hy kept _ _ (walk_wf j u) (walk_wf j n)
  · exact handoff_pass u n x y hx hy kept
  · intro s h
    exact arithmetic_pass u n s kept h

set_option maxHeartbeats 600000 in
/-- One exact-real feedback execution, using a single weight set and each
pass's entire returned state. The initial caches already have this network's
layer/head shape, and include all pre-existing entries. -/
theorem run_binary_exit {p t : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (init : FeedbackPrefix.State (network p eps K heps) t)
    (u n : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (kept : Vec p)
    {c : ℝ} (hc : 0 < c) (hinit : init.hidden = c • pair (start u n x y kept)) :
    ∃ a : ℝ, 0 < a ∧
      (Prefill.continueRun (network p eps K heps) init (totalPasses u n)).hidden =
        a • pair (running u n kept (outputState u n x y)) := by
  obtain ⟨a, ha, h⟩ := Physical.continue_pair (width_pos p) eps K heps hK
    (groups p) init hc (start u n x y kept) hinit (totalPasses u n)
  rw [run_groups u n x y hx hy kept] at h
  exact ⟨a, ha, h⟩

set_option maxHeartbeats 600000 in
theorem run_binary_handoff {p t : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (init : FeedbackPrefix.State (network p eps K heps) t)
    (u n : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (kept : Vec p)
    {c : ℝ} (hc : 0 < c) (hinit : init.hidden = c • pair (start u n x y kept)) :
    ∃ a : ℝ, 0 < a ∧
      (Prefill.continueRun (network p eps K heps) init (binaryPairTicks u n+1)).hidden =
        a • pair (running u n kept (entry u n x y)) := by
  obtain ⟨a, ha, h⟩ := Physical.continue_pair (width_pos p) eps K heps hK
    (groups p) init hc (start u n x y kept) hinit (binaryPairTicks u n+1)
  rw [run_to_handoff u n x y hx hy kept] at h
  exact ⟨a, ha, h⟩

def readArithmetic {p : ℕ} (h : Phys (width p)) (i : Slot p) : ℝ :=
  h (.inl (arithmetic p (location i))) / h (.inl (arithmetic p (location (.reg .carrier))))

theorem readArithmetic_scaled {p : ℕ} (s : State) (v : Vec p)
    (b c : BinaryInput.State) (flag : ℝ) {a : ℝ} (ha : 0 < a) (i : Slot p) :
    readArithmetic (a • pair (statePack s v b c flag)) i = render s v i := by
  simpa [readArithmetic, statePack, Pi.smul_apply, smul_eq_mul, pair_inl] using
    positive_readback s v ha i

/-- Observable ordinary-mode output, in the same slots that the next
caller reads. Protected values, including the original readings when kept
by the caller, are read back with the same positive carrier. -/
theorem ordinary_readback {p : ℕ} (u n : ℕ) (x y : ℝ) (v : Vec p) {a : ℝ} (ha : 0 < a) :
    let z := a • pair (running u n v (outputState u n x y))
    let out := repeatedResult u n x y
    readArithmetic z (.pc .ordinary) = 1 ∧
      readArithmetic z (.reg .x) = out.1 ∧ readArithmetic z (.reg .y) = out.2 ∧
      (∀ i, readArithmetic z (.kept i) = v i) := by
  simp only [running, readArithmetic_scaled _ _ _ _ _ ha]
  simp [outputState, entry, render, State.read]

theorem old_cache {p t : ℕ} (eps K : ℚ) (heps : 0 < eps)
    (init : FeedbackPrefix.State (network p eps K heps) t) (j : ℕ)
    (layer : Fin (network p eps K heps).length) (i : Fin t) :
    cacheAt (network p eps K heps) (Prefill.continueRun _ init j).caches layer 0 (i.castAdd j) =
      cacheAt (network p eps K heps) init.caches layer 0 i :=
  Physical.continue_frozen _ init j layer 0 i

theorem current_cache {p t : ℕ} (eps K : ℚ) (heps : 0 < eps)
    (init : FeedbackPrefix.State (network p eps K heps) t) (j : ℕ)
    (layer : Fin (network p eps K heps).length) :
    cacheAt (network p eps K heps) (Prefill.continueRun _ init (j+1)).caches layer 0 (Fin.last (t+j)) =
      bornKV (layerHead (network p eps K heps) layer 0)
        (passInput (network p eps K heps) (Prefill.continueRun _ init j).caches
          (Prefill.continueRun _ init j).hidden layer) :=
  Physical.continue_current _ init j layer 0

example {p : ℕ} (v : Vec p) :
    ((Groups.run (groups p))^[5]) (start 0 0 1 0 v) =
      running 0 0 v (outputState 0 0 1 0) :=
  run_groups 0 0 1 0 (by norm_num) (by norm_num) v

example {p : ℕ} (v : Vec p) :
    ((Groups.run (groups p))^[totalPasses 3 2]) (start 3 2 (1/2) (1/4) v) =
      running 3 2 v (outputState 3 2 (1/2) (1/4)) :=
  run_groups 3 2 (1/2) (1/4) (by norm_num) (by norm_num) v

end

end Coconut.F4FixedFeedbackSchedule.Joined

namespace Coconut.F4FixedFeedbackSchedule.Joined

open CausalNetwork

noncomputable section

/-- Fixed heads continue to write their real histories during the computation
stage. Its groups have zero attention output projection. -/
def networkWithHeads {H d : ℕ} (p : ℕ) (hH : 0 < H) (eps K : ℚ) (heps : 0 < eps)
    (heads : Fin H → Head (width p) d) : Network (width p) H d (neurons p) :=
  MultiHeadPhysical.network (width_pos p) hH eps K heps heads (groups p)

theorem run_binary_exit_with_heads {p H d t : ℕ} (hH : 0 < H) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (heads : Fin H → Head (width p) d)
    (init : FeedbackPrefix.State (networkWithHeads p hH eps K heps heads) t)
    (u n : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (kept : Vec p)
    {c : ℝ} (hc : 0 < c) (hinit : init.hidden = c • pair (start u n x y kept)) :
    ∃ a : ℝ, 0 < a ∧
      (Prefill.continueRun (networkWithHeads p hH eps K heps heads) init (totalPasses u n)).hidden =
        a • pair (running u n kept (outputState u n x y)) := by
  obtain ⟨a, ha, h⟩ := MultiHeadPhysical.continue_pair (width_pos p) hH eps K heps heads hK
    (groups p) init hc (start u n x y kept) hinit (totalPasses u n)
  rw [run_groups u n x y hx hy kept] at h
  exact ⟨a, ha, h⟩

theorem cache_with_heads {p H d t : ℕ} (hH : 0 < H) (eps K : ℚ) (heps : 0 < eps)
    (heads : Fin H → Head (width p) d)
    (init : FeedbackPrefix.State (networkWithHeads p hH eps K heps heads) t) (k : ℕ) :
    let bs := networkWithHeads p hH eps K heps heads
    ∀ (i : Fin bs.length) (a : Fin H),
      (∀ j : Fin t, cacheAt bs (Prefill.continueRun bs init k).caches i a (j.castAdd k) =
        cacheAt bs init.caches i a j) ∧
      cacheAt bs (Prefill.continueRun bs init (k+1)).caches i a (Fin.last (t+k)) =
        bornKV (heads a) (passInput bs (Prefill.continueRun bs init k).caches
          (Prefill.continueRun bs init k).hidden i) :=
  MultiHeadPhysical.continue_cache (width_pos p) hH eps K heps heads (groups p) init k

end

end Coconut.F4FixedFeedbackSchedule.Joined

namespace Coconut.F4FixedFeedbackSchedule.GuardedBlock

open FiniteCircuit
open scoped BigOperators

abbrev PhysicalIndex (p : ℕ) := Fin p ⊕ Fin p

/-- Widen only the FFN's inner dimension. The two POST-LNs still read the
same original physical coordinates. -/
private def hiddenSplit (p r s : ℕ) : Hidden p (r+s) ≃ Hidden p r ⊕ Fin s :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumAssoc _ _ _).symm).trans (Equiv.sumAssoc _ _ _).symm)

def withNeurons {p H d r s : ℕ} (B : AttentionBlock.Parameters p H d r)
    (input : Matrix (Fin s) (PhysicalIndex p) ℚ) (output : Matrix (PhysicalIndex p) (Fin s) ℚ) :
    AttentionBlock.Parameters p H d (r+s) where
  physical_pos := B.physical_pos
  head_count_pos := B.head_count_pos
  eps := B.eps
  eps_pos := B.eps_pos
  heads := B.heads
  WO := B.WO
  bO := B.bO
  W1 i := Sum.elim B.W1 input (hiddenSplit p r s i)
  b1 i := Sum.elim B.b1 (fun _ => 0) (hiddenSplit p r s i)
  W2 i j := Sum.elim (B.W2 i) (output i) (hiddenSplit p r s j)
  b2 := B.b2

theorem originalHeads {p H d r s : ℕ} (B : AttentionBlock.Parameters p H d r)
    (input : Matrix (Fin s) (PhysicalIndex p) ℚ) (output : Matrix (PhysicalIndex p) (Fin s) ℚ) :
    (withNeurons B input output).heads = B.heads ∧
      (withNeurons B input output).WO = B.WO ∧ (withNeurons B input output).bO = B.bO :=
  ⟨rfl, rfl, rfl⟩

theorem feedForward_withNeurons {p H d r s : ℕ} (B : AttentionBlock.Parameters p H d r)
    (input : Matrix (Fin s) (PhysicalIndex p) ℚ) (output : Matrix (PhysicalIndex p) (Fin s) ℚ)
    (z : Phys p) :
    AttentionBlock.feedForward (withNeurons B input output) z =
      AttentionBlock.feedForward B z + qmul output (fun j => relu (qmul input z j)) := by
  funext i
  let a : Hidden p r ⊕ Fin s → ℚ := Sum.elim (B.W2 i) (output i)
  let b : Hidden p r ⊕ Fin s → ℝ := Sum.elim
    (fun j => relu (qmul B.W1 z j + (B.b1 j : ℝ))) (fun j => relu (qmul input z j))
  have hb (j : Hidden p (r+s)) :
      relu (qmul (withNeurons B input output).W1 z j + ((withNeurons B input output).b1 j : ℝ)) =
        b (hiddenSplit p r s j) := by
    unfold withNeurons
    change relu (dot (Sum.elim B.W1 input (hiddenSplit p r s j)) z +
      ((Sum.elim B.b1 (fun _ => 0) (hiddenSplit p r s j) : ℚ) : ℝ)) = _
    cases h : hiddenSplit p r s j <;> simp [b, qmul, dot] <;> rfl
  change dot (fun j => a (hiddenSplit p r s j)) (fun j =>
    relu (qmul (withNeurons B input output).W1 z j + ((withNeurons B input output).b1 j : ℝ))) +
    (B.b2 i : ℝ) = (AttentionBlock.feedForward B z) i + _
  simp only [hb]
  have he := dot_reindex (hiddenSplit p r s).symm a b
  simp only [Equiv.symm_symm] at he
  rw [he]
  simp [dot, a, b, Fintype.sum_sum_type, AttentionBlock.feedForward, qmul]
  ring

noncomputable def attended {p H d r t : ℕ} (B : AttentionBlock.Parameters p H d r)
    (past : AttentionBlock.History H t d) (x : Phys p) : Phys p :=
  layerNorm B.eps (x + AttentionBlock.mix B (fun a => attention (B.heads a) (past a) x))

/-- Exact block equality for an inactive extension, including physical
amplitude and the actual historical/current KV rows of the original heads. -/
theorem block_off {p H d r s t : ℕ} (B : AttentionBlock.Parameters p H d r)
    (input : Matrix (Fin s) (PhysicalIndex p) ℚ) (output : Matrix (PhysicalIndex p) (Fin s) ℚ)
    (past : AttentionBlock.History H t d) (x : Phys p)
    (h : ∀ j, qmul input (attended B past x) j ≤ 0) :
    AttentionBlock.step (withNeurons B input output) past x = AttentionBlock.step B past x := by
  apply Prod.ext
  · change layerNorm B.eps (attended B past x +
        AttentionBlock.feedForward (withNeurons B input output) (attended B past x)) =
      layerNorm B.eps (attended B past x + AttentionBlock.feedForward B (attended B past x))
    rw [feedForward_withNeurons]
    have hz : (fun j => relu (qmul input (attended B past x) j)) = 0 := by
      funext j
      exact relu_of_nonpos (h j)
    have hm : qmul output (0 : Vec s) = 0 := by
      funext j
      simp [qmul]
    rw [hz, hm, add_zero]
  · rfl

end Coconut.F4FixedFeedbackSchedule.GuardedBlock

namespace Coconut.F4FixedFeedbackSchedule.GuardedBlock

open CausalNetwork

abbrev InputPlan (p H d r s : ℕ) :=
  AttentionBlock.Parameters p H d r → Matrix (Fin s) (PhysicalIndex p) ℚ

abbrev OutputPlan (p H d r s : ℕ) :=
  AttentionBlock.Parameters p H d r → Matrix (PhysicalIndex p) (Fin s) ℚ

def extendNetwork {p H d r s : ℕ} (input : InputPlan p H d r s)
    (output : OutputPlan p H d r s) (bs : Network p H d r) : Network p H d (r+s) :=
  bs.map (fun B => withNeurons B (input B) (output B))

/-- The layer list, physical width, attention heads and width of each key and
value stay fixed. This map transports a tuple of caches without changing any
of its entries. -/
def extendCaches {p H d r s t : ℕ} (input : InputPlan p H d r s) (output : OutputPlan p H d r s) :
    (bs : Network p H d r) → Caches bs t → Caches (extendNetwork input output bs) t
  | [], cs => cs
  | _ :: bs, cs => (cs.1, extendCaches input output bs cs.2)

def restrictCaches {p H d r s t : ℕ} (input : InputPlan p H d r s) (output : OutputPlan p H d r s) :
    (bs : Network p H d r) → Caches (extendNetwork input output bs) t → Caches bs t
  | [], cs => cs
  | _ :: bs, cs => (cs.1, restrictCaches input output bs cs.2)

theorem restrict_extend_caches {p H d r s t : ℕ} (input : InputPlan p H d r s)
    (output : OutputPlan p H d r s) (bs : Network p H d r) (cs : Caches bs t) :
    restrictCaches input output bs (extendCaches input output bs cs) = cs := by
  induction bs with
  | nil => rfl
  | cons B bs ih => exact Prod.ext rfl (ih cs.2)

/-- Check the sign of every new neuron's input on the exact attended
and normalized layer input of the original pass. -/
def LayerQuiet {p H d r s t : ℕ} (input : InputPlan p H d r s) :
    (bs : Network p H d r) → Caches bs t → Phys p → Prop
  | [], _, _ => True
  | B :: bs, cs, x =>
    (∀ j, qmul (input B) (attended B cs.1 x) j ≤ 0) ∧
      LayerQuiet input bs cs.2 (AttentionBlock.step B cs.1 x).1

theorem pass_off {p H d r s t : ℕ} (input : InputPlan p H d r s)
    (output : OutputPlan p H d r s) (bs : Network p H d r) (cs : Caches bs t) (x : Phys p)
    (quiet : LayerQuiet input bs cs x) :
    let old := pass bs cs x
    pass (extendNetwork input output bs) (extendCaches input output bs cs) x =
      (old.1, extendCaches input output bs old.2) := by
  induction bs generalizing x with
  | nil => rfl
  | cons B bs ih =>
    obtain ⟨front, tail⟩ := quiet
    change pass (withNeurons B (input B) (output B) :: extendNetwork input output bs)
      (cs.1, extendCaches input output bs cs.2) x = _
    erw [pass, block_off B (input B) (output B) cs.1 x front]
    exact congrArg (fun rest : Phys p × Caches (extendNetwork input output bs) (t+1) =>
      (rest.1, ((AttentionBlock.step B cs.1 x).2, rest.2)))
      (ih cs.2 (AttentionBlock.step B cs.1 x).1 tail)

def extendState {p H d r s t : ℕ} (input : InputPlan p H d r s)
    (output : OutputPlan p H d r s) (bs : Network p H d r) (st : FeedbackPrefix.State bs t) :
    FeedbackPrefix.State (extendNetwork input output bs) t :=
  ⟨st.hidden, extendCaches input output bs st.caches⟩

theorem advance_off {p H d r s t : ℕ} (input : InputPlan p H d r s)
    (output : OutputPlan p H d r s) (bs : Network p H d r) (st : FeedbackPrefix.State bs t)
    (quiet : LayerQuiet input bs st.caches st.hidden) :
    FeedbackPrefix.advance (extendNetwork input output bs) (extendState input output bs st) =
      extendState input output bs (FeedbackPrefix.advance bs st) := by
  unfold FeedbackPrefix.advance extendState
  rw [pass_off input output bs st.caches st.hidden quiet]

/-- Every input of the extended run is the same real vector as in the native
run, up to the first pass on which a guard can fire. -/
theorem continue_off {p H d r s t : ℕ} (input : InputPlan p H d r s)
    (output : OutputPlan p H d r s) (bs : Network p H d r) (st : FeedbackPrefix.State bs t)
    (k : ℕ) (quiet : ∀ j < k,
      let s := Prefill.continueRun bs st j
      LayerQuiet input bs s.caches s.hidden) :
    Prefill.continueRun (extendNetwork input output bs) (extendState input output bs st) k =
      extendState input output bs (Prefill.continueRun bs st k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Prefill.continueRun]
    rw [ih (fun j hj => quiet j (by omega)), advance_off _ _ _ _ (quiet k (by omega))]

/-- Predicate on the actual cache and external prompt row used at every
prefill position. -/
def PromptQuiet {p H d r s : ℕ} (input : InputPlan p H d r s)
    (bs : Network p H d r) (seed : Phys p) : (n : ℕ) → (Fin n → Phys p) → Prop
  | 0, _ => True
  | n+1, x =>
    let raw := Prefill.prefill bs seed (fun j : Fin n => x j.castSucc)
    PromptQuiet input bs seed n (fun j => x j.castSucc) ∧
      LayerQuiet input bs raw.caches (x (Fin.last n))

theorem prefill_off {p H d r s n : ℕ} (input : InputPlan p H d r s)
    (output : OutputPlan p H d r s) (bs : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (quiet : PromptQuiet input bs seed n x) :
    Prefill.prefill (extendNetwork input output bs) seed x =
      extendState input output bs (Prefill.prefill bs seed x) := by
  induction n with
  | zero =>
    change (⟨seed, empty (extendNetwork input output bs)⟩ : FeedbackPrefix.State _ 0) =
      ⟨seed, extendCaches input output bs (empty bs)⟩
    congr 1
    induction bs with
    | nil => rfl
    | cons B bs ih => exact Prod.ext rfl (ih trivial)
  | succ n ih =>
    obtain ⟨prior, row⟩ := quiet
    simp only [Prefill.prefill]
    rw [ih _ prior]
    unfold extendState
    rw [pass_off input output bs _ _ row]

end Coconut.F4FixedFeedbackSchedule.GuardedBlock

namespace Coconut.F4FixedFeedbackSchedule.PhaseNeurons

open FiniteCircuit EncodedParserGates GuardedBlock
open scoped BigOperators
noncomputable section

abbrev UnitIndex (p : ℕ) : Type := GateUnit PUnit (Fin p)
abbrev width (p : ℕ) := Fintype.card (UnitIndex p)

private def layer {p : ℕ} (c φ : Fin p) (δ : Fin p → Fin p → ℚ) : Layer (Fin p) (UnitIndex p) :=
  gateLayer c (fun _ => φ) (fun _ => δ)

def input {p : ℕ} (c φ : Fin p) (δ : Fin p → Fin p → ℚ) :
    Matrix (Fin (width p)) (PhysicalIndex p) ℚ :=
  fun j => Sum.elim ((layer c φ δ).reluInput ((Fintype.equivFin _).symm j)) (fun _ => 0)

def output {p : ℕ} (c φ : Fin p) (δ : Fin p → Fin p → ℚ) :
    Matrix (PhysicalIndex p) (Fin (width p)) ℚ :=
  let row := fun i j => (layer c φ δ).reluOutput i ((Fintype.equivFin _).symm j)
  Sum.elim row (-row)

private theorem input_pair {p : ℕ} (c φ : Fin p) (δ : Fin p → Fin p → ℚ) (v : Vec p)
    (j : Fin (width p)) :
    qmul (input c φ δ) (pair v) j = dot ((layer c φ δ).reluInput ((Fintype.equivFin _).symm j)) v := by
  simp [qmul, input, pair, Fintype.sum_sum_type, dot]

private theorem correction {p : ℕ} (c φ : Fin p) (δ : Fin p → Fin p → ℚ) (v : Vec p)
    (hc : v c = 1) (i : Fin p) :
    dot ((layer c φ δ).reluOutput i) (fun j => relu (dot ((layer c φ δ).reluInput j) v)) =
      gate 5 (dot (δ i) v) (v φ) := by
  apply add_left_cancel (a := v i)
  have he := gateLayer_eval c (fun _ : PUnit => φ) (fun _ => δ) v hc i
  simpa [layer, evalLayer, gateLayer] using he

private theorem correction_pair {p : ℕ} (c φ : Fin p) (δ : Fin p → Fin p → ℚ) (v : Vec p)
    (hc : v c = 1) :
    qmul (output c φ δ) (fun j => relu (qmul (input c φ δ) (pair v) j)) =
      pair (fun i => gate 5 (dot (δ i) v) (v φ)) := by
  let t := fun j => relu (dot ((layer c φ δ).reluInput j) v)
  have hr (i : Fin p) :
      dot (fun j => (layer c φ δ).reluOutput i ((Fintype.equivFin _).symm j))
        (fun j => t ((Fintype.equivFin _).symm j)) = gate 5 (dot (δ i) v) (v φ) :=
    (dot_reindex _ _ _).trans (correction c φ δ v hc i)
  simp only [input_pair]
  funext i
  cases i with
  | inl i => exact hr i
  | inr i =>
    change dot (-(fun j => (layer c φ δ).reluOutput i ((Fintype.equivFin _).symm j)))
      (fun j => t ((Fintype.equivFin _).symm j)) = -_
    rw [dot_neg, hr]

/-- The actual added FFN channels compute a homogeneous paired correction. -/
theorem scaled_correction {p : ℕ} (c φ : Fin p) (δ : Fin p → Fin p → ℚ)
    (v : Vec p) (hc : v c = 1) {a : ℝ} (ha : 0 < a) :
    qmul (output c φ δ) (fun j => relu (qmul (input c φ δ) (a • pair v) j)) =
      a • pair (fun i => gate 5 (dot (δ i) v) (v φ)) := by
  rw [qmul_smul]
  change qmul (output c φ δ) (fun j => relu (a * _)) = _
  simp only [relu_mul ha.le]
  rw [← correction_pair c φ δ v hc]
  exact qmul_smul _ _ _

/-- At phase zero both the physical block output and its native KV history
are literally the original ones. The bounded differences are tested after
the original attention residual and first normalization. -/
theorem step_off {p H d r t : ℕ} (B : AttentionBlock.Parameters p H d r)
    (c φ : Fin p) (δ : Fin p → Fin p → ℚ) (past : AttentionBlock.History H t d)
    (x : Phys p) (v : Vec p) {a : ℝ} (ha : 0 < a)
    (hz : attended B past x = a • pair v) (hc : v c = 1) (hoff : v φ = 0)
    (hb : ∀ i, |dot (δ i) v| ≤ 5) :
    AttentionBlock.step (withNeurons B (input c φ δ) (output c φ δ)) past x =
      AttentionBlock.step B past x := by
  apply Prod.ext
  · change layerNorm B.eps (attended B past x +
        AttentionBlock.feedForward (withNeurons B (input c φ δ) (output c φ δ)) (attended B past x)) =
      layerNorm B.eps (attended B past x + AttentionBlock.feedForward B (attended B past x))
    rw [feedForward_withNeurons, hz, scaled_correction c φ δ v hc ha]
    have hzero : (fun i => gate 5 (dot (δ i) v) (v φ)) = 0 := by
      funext i
      rw [hoff]
      exact gate_zero (hb i)
    rw [hzero, show pair (0 : Vec p) = 0 by funext i; cases i <;> simp [pair], smul_zero, add_zero]
  · rfl

/-- At phase one, include the paired correction before the host's original
second normalization, and return its native cache updates. -/
theorem step_on {p H d r t : ℕ} (B : AttentionBlock.Parameters p H d r)
    (c φ : Fin p) (δ : Fin p → Fin p → ℚ) (past : AttentionBlock.History H t d)
    (x : Phys p) (v : Vec p) {a : ℝ} (ha : 0 < a)
    (hz : attended B past x = a • pair v) (hc : v c = 1) (hon : v φ = 1) :
    let z := attended B past x
    AttentionBlock.step (withNeurons B (input c φ δ) (output c φ δ)) past x =
      (layerNorm B.eps (z + (AttentionBlock.feedForward B z + a • pair (fun i => dot (δ i) v))),
        AttentionBlock.write B past x) := by
  apply Prod.ext
  · change layerNorm B.eps (attended B past x +
        AttentionBlock.feedForward (withNeurons B (input c φ δ) (output c φ δ)) (attended B past x)) = _
    rw [feedForward_withNeurons, hz, scaled_correction c φ δ v hc ha]
    simp [hon, gate_one]
  · rfl

end
end Coconut.F4FixedFeedbackSchedule.PhaseNeurons

namespace Coconut.F4FixedFeedbackSchedule.AppendPrefix

open CausalNetwork

variable {p H d r n : ℕ}

/-- Split the per-layer caches at the boundary between two lists of blocks. -/
def splitCaches (tail : Network p H d r) :
    (bs : Network p H d r) → Caches (bs ++ tail) n → Caches bs n × Caches tail n
  | [], cs => (PUnit.unit, cs)
  | _ :: bs, cs =>
    let rest := splitCaches tail bs cs.2
    ((cs.1, rest.1), rest.2)

/-- The actual incremental suffix consumes the final physical output of the
prefix, while prefix blocks write exactly their stand-alone caches. -/
theorem pass_append (bs tail : Network p H d r) (cs : Caches (bs ++ tail) n) (x : Phys p) :
    let all := pass (bs ++ tail) cs x
    let parts := splitCaches tail bs cs
    let front := pass bs parts.1 x
    let back := pass tail parts.2 front.1
    all.1 = back.1 ∧ splitCaches tail bs all.2 = (front.2, back.2) := by
  induction bs generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons B bs ih =>
    obtain ⟨hout, hcs⟩ := ih cs.2 (AttentionBlock.step B cs.1 x).1
    refine ⟨hout, ?_⟩
    exact congrArg (fun t => (((AttentionBlock.step B cs.1 x).2, t.1), t.2)) hcs

def prefixIndex (bs tail : Network p H d r) (i : Fin bs.length) : Fin (bs ++ tail).length :=
  ⟨i.val, by rw [List.length_append]; omega⟩

theorem prefix_layer (bs tail : Network p H d r) (i : Fin bs.length) :
    (bs ++ tail).get (prefixIndex bs tail i) = bs.get i := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons b bs ih => exact Fin.cases rfl (fun j => ih j) i

theorem prefix_cacheAt (bs tail : Network p H d r) (cs : Caches (bs ++ tail) n)
    (i : Fin bs.length) :
    cacheAt (bs ++ tail) cs (prefixIndex bs tail i) =
      cacheAt bs (splitCaches tail bs cs).1 i := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons b bs ih => exact Fin.cases rfl (fun j => ih cs.2 j) i

theorem prefix_passInput (bs tail : Network p H d r) (cs : Caches (bs ++ tail) n)
    (x : Phys p) (i : Fin bs.length) :
    passInput (bs ++ tail) cs x (prefixIndex bs tail i) =
      passInput bs (splitCaches tail bs cs).1 x i := by
  induction bs generalizing x with
  | nil => exact Fin.elim0 i
  | cons b bs ih =>
    exact Fin.cases rfl (fun j => ih cs.2 (AttentionBlock.step b cs.1 x).1 j) i

/-- Each original head reads the same attention value on the shared input. -/
theorem prefix_attention (bs tail : Network p H d r) (cs : Caches (bs ++ tail) n)
    (x : Phys p) (i : Fin bs.length) (a : Fin H) :
    let j := prefixIndex bs tail i
    attention (layerHead (bs ++ tail) j a) (cacheAt (bs ++ tail) cs j a)
        (passInput (bs ++ tail) cs x j) =
      attention (layerHead bs i a) (cacheAt bs (splitCaches tail bs cs).1 i a)
        (passInput bs (splitCaches tail bs cs).1 x i) := by
  dsimp only [layerHead]
  rw [prefix_layer, prefix_cacheAt, prefix_passInput]

/-- The whole old-layer step, including its own rational output projection,
both normalizations and new head entries, agrees physically. -/
theorem prefix_step (bs tail : Network p H d r) (cs : Caches (bs ++ tail) n)
    (x : Phys p) (i : Fin bs.length) :
    let j := prefixIndex bs tail i
    AttentionBlock.step ((bs ++ tail).get j) (cacheAt (bs ++ tail) cs j)
        (passInput (bs ++ tail) cs x j) =
      AttentionBlock.step (bs.get i) (cacheAt bs (splitCaches tail bs cs).1 i)
        (passInput bs (splitCaches tail bs cs).1 x i) := by
  dsimp only
  rw [prefix_layer, prefix_cacheAt, prefix_passInput]

theorem history_append (bs tail : Network p H d r) (x : AttentionPrefix.Stream p) :
    splitCaches tail bs (history (bs ++ tail) x n) =
      (history bs x n, history tail (full bs x) n) := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    exact congrArg (fun t => ((AttentionBlock.history b x n, t.1), t.2))
      (ih (AttentionBlock.full b x))

theorem batch_append (bs tail : Network p H d r) (x : Fin n → Phys p) :
    batch (bs ++ tail) x = batch tail (batch bs x) := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => exact ih (prefixLayer b x)

theorem prefill_cacheAt (bs tail : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (i : Fin bs.length) (a : Fin H) (j : Fin n) :
    cacheAt (bs ++ tail) (Prefill.prefill (bs ++ tail) seed x).caches
        (prefixIndex bs tail i) a j =
      cacheAt bs (Prefill.prefill bs seed x).caches i a j := by
  rw [prefix_cacheAt, Prefill.prefill_caches, Prefill.prefill_caches, history_append]

theorem first_feedback_input (bs tail : Network p H d r) (seed : Phys p)
    (x : Fin (n + 1) → Phys p) :
    (Prefill.continueRun (bs ++ tail) (Prefill.prefill (bs ++ tail) seed x) 0).hidden =
      batch tail (batch bs x) (Fin.last n) := by
  rw [Prefill.nonempty_first_input, batch_append]

/-- The old layers always see the actual generated stream of the extended network. -/
theorem continue_replays_prefix (bs tail : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (k : ℕ) :
    (splitCaches tail bs
      (Prefill.continueRun (bs ++ tail) (Prefill.prefill (bs ++ tail) seed x) k).caches).1 =
    accumulated bs (Prefill.combined (bs ++ tail) seed x) (n + k) := by
  rw [Prefill.continue_caches, history_append, accumulated_eq]

/-- Equality of previous physical feedback inputs suffices to recover the
prefix network's own closed-loop cache, for every old layer and head. -/
theorem continue_prefix_of_hidden_eq (bs tail : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (k : ℕ)
    (h : ∀ j < k,
      (Prefill.continueRun (bs ++ tail) (Prefill.prefill (bs ++ tail) seed x) j).hidden =
      (Prefill.continueRun bs (Prefill.prefill bs seed x) j).hidden) :
    (splitCaches tail bs
      (Prefill.continueRun (bs ++ tail) (Prefill.prefill (bs ++ tail) seed x) k).caches).1 =
      (Prefill.continueRun bs (Prefill.prefill bs seed x) k).caches := by
  rw [continue_replays_prefix, accumulated_eq, Prefill.continue_caches]
  apply history_causal
  intro j hj
  by_cases hjn : j < n
  · simp [Prefill.combined, hjn]
  · simpa [Prefill.combined, hjn] using h (j - n) (by omega)

end Coconut.F4FixedFeedbackSchedule.AppendPrefix

namespace Coconut.F4FixedFeedbackSchedule.InactiveScale

noncomputable section

private theorem fixed_iff {f c E A B : ℝ} (hf : 0 < f) (hc : 0 < c)
    (h : f⁻¹ ^ 2 = A * E + B * c⁻¹ ^ 2) :
    f = c ↔ A * (c^2 * E) + B = 1 := by
  have hi : f⁻¹ ^ 2 = c⁻¹ ^ 2 ↔ f = c := by
    rw [sq_eq_sq_iff_abs_eq_abs, abs_of_pos (inv_pos.mpr hf), abs_of_pos (inv_pos.mpr hc), inv_inj]
  rw [← hi, h]
  field_simp [hc.ne']


private theorem smul_pair_inj {p : ℕ} {v : Vec p} {i : Fin p} (hi : v i = 1) (a c : ℝ) :
    a • pair v = c • pair v ↔ a = c := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have eq := congrFun h (.inl i)
  change a * v i = c * v i at eq
  simpa [hi] using eq

/-- For a logical identity, a physical fixed point requires one prescribed
variance. This also applies to an inactive branch of a nonidentity matrix. -/
theorem inactive_scale_iff {p r : ℕ} (g : Groups.Group p r) {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K) {c : ℝ} (hc : 0 < c) (v : Vec p)
    (hid : source g.A g.C g.D v = v) :
    nextScale eps K g.A g.C g.D c v = c ↔
      (1 + (eps : ℝ)/(K : ℝ)^2) * (c^2 * energy v) + (eps : ℝ)^2/(K : ℝ)^2 = 1 := by
  apply fixed_iff (nextScale_pos heps hK _ _ _ hc v) hc
  rw [nextScale_inverse_square heps hK _ _ _ hc v, hid]
  ring

theorem inactive_block_iff {p r : ℕ} (hp : 0 < p) (g : Groups.Group p r) {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K) {c : ℝ} (hc : 0 < c) (v : Vec p) {i : Fin p}
    (hi : v i = 1) (hid : source g.A g.C g.D v = v) :
    computationBlock eps K g.A g.C g.D (c • pair v) = c • pair v ↔
      (1 + (eps : ℝ)/(K : ℝ)^2) * (c^2 * energy v) + (eps : ℝ)^2/(K : ℝ)^2 = 1 := by
  rw [computationBlock_pair hp heps hK _ _ _ hc, hid, smul_pair_inj hi, inactive_scale_iff g heps hK hc v hid]

theorem eps_one_gain_one :
    computationBlock 1 1 (1 : Matrix (Fin 1) (Fin 1) ℚ) (0 : Matrix (Fin 0) (Fin 1) ℚ) 0
      (pair (fun _ : Fin 1 => (1:ℝ))) ≠ pair (fun _ : Fin 1 => (1:ℝ)) := by
  let g : Groups.Group 1 0 := ⟨1,0,0⟩
  let v : Vec 1 := fun _ => 1
  have iff := inactive_block_iff (by decide : 0 < 1) g (by decide : (0:ℚ)<1) (by decide : (0:ℚ)<1)
    (by norm_num : (0:ℝ)<1) v (i:=0) rfl (BosProtocol.source_identity _)
  simpa [g, v, energy] using not_congr iff

/-- Different blocks may have different positive rational gains. -/
structure Layer (p r : ℕ) where
  g : Groups.Group p r
  gain : ℚ
  pos : 0 < gain

def suffix {p r : ℕ} (eps : ℚ) : List (Layer p r) → Phys p → Phys p
  | [], x => x
  | l :: ls, x => suffix eps ls (computationBlock eps l.gain l.g.A l.g.C l.g.D x)

def coefficients {p r : ℕ} (eps : ℚ) : List (Layer p r) → ℝ × ℝ
  | [] => (0,1)
  | l :: ls =>
    let ab := coefficients eps ls
    (ab.1 + ab.2 * (1 + (eps:ℝ)/(l.gain:ℝ)^2), ab.2 * ((eps:ℝ)^2/(l.gain:ℝ)^2))

private theorem coefficients_pos {p r : ℕ} {eps : ℚ} (heps : 0 < eps) (ls : List (Layer p r)) :
    0 ≤ (coefficients eps ls).1 ∧ 0 < (coefficients eps ls).2 ∧
      (ls ≠ [] → 0 < (coefficients eps ls).1) := by
  induction ls with
  | nil => norm_num [coefficients]
  | cons l ls ih =>
    obtain ⟨ha, hb, _⟩ := ih
    have hε : (0:ℝ) < eps := by exact_mod_cast heps
    have hg : (0:ℝ) < l.gain := by exact_mod_cast l.pos
    dsimp only [coefficients]
    have hpos : 0 < (coefficients eps ls).1 +
        (coefficients eps ls).2 * (1 + (eps:ℝ)/(l.gain:ℝ)^2) :=
      add_pos_of_nonneg_of_pos ha (mul_pos hb (by positivity))
    exact ⟨hpos.le, by positivity, fun _ => hpos⟩

def inactiveOn {p r : ℕ} (ls : List (Layer p r)) (v : Vec p) : Prop :=
  ∀ l ∈ ls, source l.g.A l.g.C l.g.D v = v

/-- The physical suffix follows the same ray, with an exact affine recurrence
on the inverse squared carrier. -/
theorem suffix_scale {p r : ℕ} (hp : 0 < p) {eps : ℚ} (heps : 0 < eps) (ls : List (Layer p r))
    {c : ℝ} (hc : 0 < c) (v : Vec p) (hid : inactiveOn ls v) :
    ∃ f : ℝ, 0 < f ∧ suffix eps ls (c • pair v) = f • pair v ∧
      f⁻¹^2 = (coefficients eps ls).1 * energy v + (coefficients eps ls).2 * c⁻¹^2 := by
  induction ls generalizing c with
  | nil => exact ⟨c,hc,rfl,by simp [coefficients]⟩
  | cons l ls ih =>
    have hi := hid l (List.mem_cons_self)
    let k := nextScale eps l.gain l.g.A l.g.C l.g.D c v
    obtain ⟨f,hf,hout,he⟩ := ih (c:=k) (nextScale_pos heps l.pos _ _ _ hc v)
      (fun j hj => hid j (List.mem_cons_of_mem _ hj))
    have hk : k⁻¹^2 = energy v + (eps:ℝ)/(l.gain:ℝ)^2*(energy v + (eps:ℝ)*c⁻¹^2) := by
      rw [show k = nextScale eps l.gain l.g.A l.g.C l.g.D c v from rfl,
        nextScale_inverse_square heps l.pos _ _ _ hc v, hi]
    refine ⟨f,hf,?_,?_⟩
    · rw [suffix, computationBlock_pair hp heps l.pos _ _ _ hc v, hi]
      exact hout
    · rw [he,hk]
      dsimp only [coefficients]
      ring

theorem suffix_fixed_iff {p r : ℕ} (hp : 0 < p) {eps : ℚ} (heps : 0 < eps)
    (ls : List (Layer p r)) {c : ℝ} (hc : 0 < c) (v : Vec p) {i : Fin p} (hi : v i = 1)
    (hid : inactiveOn ls v) :
    suffix eps ls (c • pair v) = c • pair v ↔
      (coefficients eps ls).1 * (c^2 * energy v) + (coefficients eps ls).2 = 1 := by
  obtain ⟨f,hf,hout,he⟩ := suffix_scale hp heps ls hc v hid
  rw [hout, smul_pair_inj hi, fixed_iff hf hc he]

theorem two_variances_obstruction {p r : ℕ} (hp : 0 < p) {eps : ℚ} (heps : 0 < eps)
    (ls : List (Layer p r)) (hne : ls ≠ []) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (v w : Vec p) {i j : Fin p} (hv : v i = 1) (hw : w j = 1)
    (hiv : inactiveOn ls v) (hiw : inactiveOn ls w) (hdiff : c^2 * energy v ≠ d^2 * energy w) :
    ¬ (suffix eps ls (c • pair v) = c • pair v ∧ suffix eps ls (d • pair w) = d • pair w) := by
  rw [suffix_fixed_iff hp heps ls hc v hv hiv, suffix_fixed_iff hp heps ls hd w hw hiw]
  intro ⟨h, h'⟩
  apply hdiff
  apply mul_left_cancel₀ ((coefficients_pos heps ls).2.2 hne).ne'
  linarith only [h,h']

private theorem scaled_energies_ne {c d v w A B : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hB : 0 < B) (hvw : v ≠ w) (h0 : c⁻¹^2 = A*v+B) (h1 : d⁻¹^2 = A*w+B) :
    c^2*v ≠ d^2*w := by
  intro h
  have cross : v * d⁻¹^2 = w * c⁻¹^2 := by
    field_simp [hc.ne', hd.ne']
    linarith only [h]
  rw [h0,h1] at cross
  apply hvw
  apply mul_right_cancel₀ hB.ne'
  linarith only [cross]

/-- The first native reader actually produces two distinct physical variances
at BOS and the next prompt position. -/
theorem raw_variances_ne {p : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K) (t : BosProtocol.Token) :
    (BosBounds.kappa p eps K 0)^2 * energy (BosBounds.profile L .bos 0) ≠
      (BosBounds.kappa p eps K 1)^2 * energy (BosBounds.profile L t 1) := by
  rw [BosBounds.profile_energy, BosBounds.profile_energy]
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by have := L.room; omega)
  have hε : (0:ℝ) < eps := by exact_mod_cast heps
  have hg : (0:ℝ) < K := by exact_mod_cast hK
  apply scaled_energies_ne (BosBounds.kappa_pos heps hK 0) (BosBounds.kappa_pos heps hK 1)
    (A:=1+(eps:ℝ)/(K:ℝ)^2) (B:=(eps:ℝ)^2/(K:ℝ)^2) (by positivity)
  · apply ne_of_lt
    apply (div_lt_div_iff_of_pos_right hp).mpr
    rw [BosRead.fingerprint_zero]
    nlinarith only [sq_pos_of_pos (BosRead.fingerprint_pos (by decide : 0<1))]
  · rw [BosBounds.kappa_inverse_square heps hK 0]
    ring
  · rw [BosBounds.kappa_inverse_square heps hK 1]
    ring

end
end Coconut.F4FixedFeedbackSchedule.InactiveScale

namespace Coconut.F4FixedFeedbackSchedule.GuardedList

open FiniteCircuit EncodedParserGates
noncomputable section

inductive Slot (k : ℕ)
  | saved (i : Fin k) | work (i : Fin k) | carrier | phase
  deriving Fintype, DecidableEq

abbrev width (k : ℕ) := Fintype.card (Slot k)
def order (k : ℕ) := Fintype.equivFin (Slot k)

def work (k : ℕ) : Fin k ↪ Fin (width k) where
  toFun i := order k (.work i)
  inj' _ _ h := Slot.work.inj ((order k).injective h)

def pack {k : ℕ} (x w : Vec k) (f : ℝ) : Vec (width k) :=
  fun j => match (order k).symm j with
    | .saved i => x i | .work i => w i | .carrier => 1 | .phase => f

/-- The entry moves each active value from the saved bank to the work bank.
The phase and the unit carrier pass through in their own coordinates. -/
private def delta (k : ℕ) (j : Fin (width k)) : Fin (width k) → ℚ :=
  match (order k).symm j with
  | .saved i => -basis (order k (.saved i))
  | .work i => basis (order k (.saved i))
  | _ => 0

abbrev gateWidth (k : ℕ) := Fintype.card (GateUnit PUnit.{1} (Fin (width k)))

private def entryLayer (k : ℕ) := gateLayer (order k .carrier)
  (fun _ : PUnit.{1} => order k .phase) (fun _ => delta k)

def entry (k : ℕ) : Groups.Group (width k) (gateWidth k) :=
  Circuit.compileLayer (lower (Equiv.refl _) (Fintype.equivFin _) (entryLayer k))

private theorem entry_eval {k : ℕ} (x : Vec k) (f : ℝ) (j : Fin (width k)) :
    Groups.eval (entry k) (pack x 0 f) j =
      pack x 0 f j + gate 5 (dot (delta k j) (pack x 0 f)) f := by
  have he := congrFun (lower_eval (Equiv.refl (Fin (width k))) (Fintype.equivFin _)
    (entryLayer k) (pack x 0 f)) j
  change Circuit.evalLayer (lower (Equiv.refl _) (Fintype.equivFin _) (entryLayer k))
    (pack x 0 f) j = evalLayer (entryLayer k) (pack x 0 f) j at he
  unfold entry
  rw [Circuit.compileLayer_eval, he]
  have hc : pack x 0 f (order k .carrier) = 1 := by simp [pack]
  simp [entryLayer, gateLayer_eval _ _ _ _ hc, pack]

private theorem entry_off {k : ℕ} (x : Vec k) (hb : ∀ i, |x i| ≤ 5) :
    Groups.eval (entry k) (pack x 0 0) = pack x 0 0 := by
  funext j
  rw [entry_eval, gate_zero, add_zero]
  obtain ⟨s, rfl⟩ := (order k).surjective j
  cases s <;> simp [delta, pack, hb]

private theorem entry_on {k : ℕ} (x : Vec k) :
    Groups.eval (entry k) (pack x 0 1) = pack 0 x 1 := by
  funext j
  obtain ⟨s, rfl⟩ := (order k).surjective j
  cases s <;> simp [entry_eval, gate_one, delta, pack]

private def exitRow {k : ℕ} (j : Fin (width k)) : Fin (width k) → ℚ :=
  match (order k).symm j with
  | .saved i => basis j + basis (order k (.work i))
  | .work _ => 0
  | _ => basis j

/-- Recombine both banks linearly, clearing the work coordinates. -/
def exitGroup (k r : ℕ) : Groups.Group (width k) r where
  A := exitRow
  C := 0
  D := 0

private theorem exit_eval {k r : ℕ} (x w : Vec k) (f : ℝ) :
    Groups.eval (exitGroup k r) (pack x w f) = pack (x + w) 0 f := by
  funext j
  change dot (exitRow j) (pack x w f) + dot 0 _ = _
  obtain ⟨s, rfl⟩ := (order k).surjective j
  cases s <;> simp [exitRow, pack]

set_option backward.isDefEq.respectTransparency false in
private theorem work_run {k r s : ℕ} (e : Fin r ↪ Fin s)
    (gs : List (Groups.Group k r)) (x w : Vec k) (f : ℝ) :
    Groups.run (extendGroups (work k) e gs) (pack x w f) =
      pack x (Groups.run gs w) f := by
  funext j
  obtain ⟨slot, rfl⟩ := (order k).surjective j
  cases slot with
  | work i =>
    simpa [work, pack] using congrFun (extendGroups_reads (work k) e gs (pack x w f)) i
  | saved i | carrier | phase =>
    rw [extendGroups_keeps _ _ _ _ _ (by simp [work])]
    simp [pack]

private theorem run_zero {k r : ℕ} (gs : List (Groups.Group k r)) :
    Groups.run gs 0 = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h : Groups.eval g 0 = 0 := by
      funext i
      change dot (g.A i) 0 + dot (g.D i) (fun j => relu (dot (g.C j) 0)) = 0
      simp [dot, relu]
    simpa only [Groups.run, h] using ih

/-- A fixed entry, the original groups embedded on the work bank, and a fixed
exit. All three parts use the same ambient coordinate and neuron dimensions. -/
def guarded {k r : ℕ} (gs : List (Groups.Group k r)) :
    List (Groups.Group (width k) (gateWidth k + r)) :=
  extendGroup (Function.Embedding.refl _) (Fin.castAddEmb r) (entry k) ::
    (extendGroups (work k) (Fin.natAddEmb (gateWidth k)) gs ++ [exitGroup k _])

private theorem guarded_eval {k r : ℕ} (gs : List (Groups.Group k r)) (x : Vec k) (f : ℝ) :
    Groups.run (guarded gs) (pack x 0 f) =
      Groups.eval (exitGroup k (gateWidth k + r))
        (Groups.run (extendGroups (work k) (Fin.natAddEmb (gateWidth k)) gs)
          (Groups.eval (entry k) (pack x 0 f))) := by
  unfold guarded
  simp only [Groups.run, Groups.run_append]
  have he (v : Vec (width k)) :
      Groups.eval (extendGroup (Function.Embedding.refl _) (Fin.castAddEmb r) (entry k)) v =
        Groups.eval (entry k) v := funext (extendGroup_reads _ _ _ _)
  rw [he]

theorem guarded_off {k r : ℕ} (gs : List (Groups.Group k r)) (x : Vec k)
    (hb : ∀ i, |x i| ≤ 5) :
    Groups.run (guarded gs) (pack x 0 0) = pack x 0 0 := by
  rw [guarded_eval, entry_off x hb, work_run, run_zero, exit_eval, add_zero]

theorem guarded_on {k r : ℕ} (gs : List (Groups.Group k r)) (x : Vec k) :
    Groups.run (guarded gs) (pack x 0 1) = pack (Groups.run gs x) 0 1 := by
  rw [guarded_eval, entry_on, work_run, exit_eval, zero_add]

theorem each_group_off {k r : ℕ} (gs : List (Groups.Group k r)) (x : Vec k)
    (hb : ∀ i, |x i| ≤ 5) (g : Groups.Group (width k) (gateWidth k + r))
    (hg : g ∈ guarded gs) :
    Groups.eval g (pack x 0 0) = pack x 0 0 := by
  simp only [guarded, List.mem_cons, List.mem_append, extendGroups, List.mem_map,
    List.not_mem_nil, or_false] at hg
  rcases hg with rfl | ⟨b, _, rfl⟩ | rfl
  · funext j
    exact (extendGroup_reads (Function.Embedding.refl _) _ _ _ j).trans (congrFun (entry_off x hb) j)
  · change Groups.run (extendGroups (work k) (Fin.natAddEmb (gateWidth k)) [b]) _ = _
    rw [work_run, run_zero]
  · rw [exit_eval, add_zero]

abbrev guardedJoined (p : ℕ) := guarded (Joined.groups p)

theorem guardedJoined_length (p : ℕ) : (guardedJoined p).length = 16 := rfl

theorem joined_off (p : ℕ) (x : Vec (Joined.width p)) (hb : ∀ i, |x i| ≤ 5) :
    Groups.run (guardedJoined p) (pack x 0 0) = pack x 0 0 :=
  guarded_off _ _ hb

theorem joined_on (p : ℕ) (x : Vec (Joined.width p)) :
    Groups.run (guardedJoined p) (pack x 0 1) = pack (Groups.run (Joined.groups p) x) 0 1 :=
  guarded_on _ _

end
end Coconut.F4FixedFeedbackSchedule.GuardedList

namespace Coconut.F4FixedFeedbackSchedule.NativeReaders

open CausalNetwork

/-- The caller's literal BOS and EOS blocks, at the FFN width of the common tail. -/
def withTail {p r : ℕ} (L : SampleSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (tail : Network p 2 p r) : Network p 2 p r :=
  BosRead.parameters L.base.base.reader.base eps K heps ::
    ReaderPadding.initial L.base.base eps K c heps :: tail

/-- On any externally supplied prompt, the actual two reader histories
agree with those of the original caller, also when the FFN width changes. -/
theorem prefill_readers_eq {p r t : ℕ} (L : SampleSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (old : List (Groups.Group p 2)) (tail : Network p 2 p r)
    (seed : Phys p) (prompt : Fin t → Phys p) :
    let initial := Prefill.prefill (BootSampleNetwork.withTail L eps K c heps old) seed prompt
    let joined := Prefill.prefill (withTail L eps K c heps tail) seed prompt
    initial.caches.1 = joined.caches.1 ∧ initial.caches.2.1 = joined.caches.2.1 := by
  dsimp only
  rw [Prefill.prefill_caches, Prefill.prefill_caches]
  refine ⟨rfl, ?_⟩
  let stream := AttentionPrefix.extend prompt
  have same : AttentionBlock.full (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps) stream =
      AttentionBlock.full (BosRead.parameters (r := r) L.base.base.reader.base eps K heps) stream := by
    funext n
    exact ReaderPadding.bos_full_extra _ _ _ _ _ _
  change AttentionBlock.history (ReaderPadding.initial (r := 2) L.base.base eps K c heps)
      (AttentionBlock.full (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps) stream) t =
    AttentionBlock.history (ReaderPadding.initial (r := r) L.base.base eps K c heps)
      (AttentionBlock.full (BosRead.parameters (r := r) L.base.base.reader.base eps K heps) stream) t
  rw [same]
  rfl

/-- During a computation pass, the two live readers cancel their output
projections. Their LNs set the indicated scale at the input to the actual
remaining network. This identifies both the hidden and the entire tail cache. -/
theorem native_readers_then_tail {p r t : ℕ} (L : SampleSlots.Layout p)
    (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K) (tail : Network p 2 p r)
    (past : Caches (withTail L eps K c heps tail) t)
    (histories : past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0)
    (v : Vec p) (ready : Initialization.Ready L.base.base v)
    (quiet : v (SampleSlots.reg L 9) = 0) {a : ℝ} (ha : 0 < a) :
    let actual := pass (withTail L eps K c heps tail) past (a • pair v)
    (actual.1, actual.2.2.2) =
      pass tail past.2.2
        (BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v • pair v) := by
  have raw : BosRead.raw L.base.base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw _ _ (Initialization.ready_smul _ _ v ready)
  change pass tail past.2.2
    (AttentionBlock.step (ReaderPadding.initial (r := r) L.base.base eps K c heps) past.2.1
      (AttentionBlock.step (BosRead.parameters (r := r) L.base.base.reader.base eps K heps)
        past.1 (a • pair v)).1).1 = _
  rw [BosProtocol.inactive_paired L.base.base.reader.base eps K heps hK _ ha v histories.1 raw,
    ReaderPadding.initial_step_zero,
    ReadoutFeedback.inactive_initialized L.base.base eps K c heps hK _ histories.2 v ready quiet
      (BosProtocol.gainScale_pos heps hK ha v)]

/-- The live query-producing heads have identical K/V matrices within each
reader. An arbitrary hidden and arbitrary tail therefore preserve equality
of each reader's two native histories. -/
theorem pass_reader_heads {p r t : ℕ} (L : SampleSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (tail : Network p 2 p r) (past : Caches (withTail L eps K c heps tail) t)
    (histories : past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0) (x : Phys p) :
    let out := (pass (withTail L eps K c heps tail) past x).2
    out.1 1 = out.1 0 ∧ out.2.1 1 = out.2.1 0 := by
  refine ⟨BosProtocol.write_equal (r := r) L.base.base.reader.base eps K heps _ _ histories.1, ?_⟩
  exact EosRead.write_equal L.base.base.reader eps K heps _ _ _ _ _ histories.2

/-- This equality is available at every actual feedback position, including
after an active read and for a tail with nonzero attention projections. -/
theorem reached_reader_heads {p r n : ℕ} (L : SampleSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (tail : Network p 2 p r) (seed : Phys p) (prompt : Fin n → Phys p) (k : ℕ) :
    let bs := withTail L eps K c heps tail
    let s := Prefill.continueRun bs (Prefill.prefill bs seed prompt) k
    s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0 := by
  dsimp only
  rw [Prefill.continue_caches]
  exact ⟨rfl, rfl⟩

end Coconut.F4FixedFeedbackSchedule.NativeReaders

namespace Coconut.F4FixedFeedbackSchedule.NativeReaders

open CausalNetwork

def calculation {p r : ℕ} (L : SampleSlots.Layout p) (hp : 0 < p) (eps K c : ℚ)
    (heps : 0 < eps) (heads : Fin 2 → Head p p) (gs : List (Groups.Group p r)) :
    Network p 2 p r :=
  withTail L eps K c heps (MultiHeadPhysical.network hp (by decide) eps K heps heads gs)

/-- The live native readers and a fixed group suffix execute in a single pass
on their own caches. The reader projection cancels in the calculation
phase. The output still carries the two real reader scales and all suffix
scales, which are available for the next physical pass. -/
theorem calculation_pass {p r t : ℕ} (L : SampleSlots.Layout p) (hp : 0 < p)
    (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K) (heads : Fin 2 → Head p p)
    (gs : List (Groups.Group p r)) (past : Caches (calculation L hp eps K c heps heads gs) t)
    (histories : past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0)
    (v : Vec p) (ready : Initialization.Ready L.base.base v)
    (quiet : v (SampleSlots.reg L 9) = 0) {a : ℝ} (ha : 0 < a) :
    let front := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v
    let result := pass (calculation L hp eps K c heps heads gs) past (a • pair v)
    result.1 = Groups.runScale eps K gs front v • pair (Groups.run gs v) := by
  let tail := MultiHeadPhysical.network hp (by decide : 0 < 2) eps K heps heads gs
  have eq := congrArg Prod.fst
    (native_readers_then_tail L eps K c heps hK tail past histories v ready quiet ha)
  have hf := BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ha v) v
  change (pass (withTail L eps K c heps tail) past (a • pair v)).1 =
    (pass tail past.2.2 (BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v • pair v)).1 at eq
  change (pass (withTail L eps K c heps tail) past (a • pair v)).1 =
    Groups.runScale eps K gs _ v • pair (Groups.run gs v)
  rw [eq]
  exact MultiHeadPhysical.pass_pair hp (by decide) eps K heps heads hK gs _ hf v

end Coconut.F4FixedFeedbackSchedule.NativeReaders

namespace Coconut.F4FixedFeedbackSchedule.NativeReaders

open CausalNetwork

abbrev jointWidth (q : ℕ) := GuardedList.width (Joined.width q)
abbrev jointNeurons (q : ℕ) := GuardedList.gateWidth (Joined.width q) + Joined.neurons q

noncomputable def guardedCalculation {q : ℕ} (L : SampleSlots.Layout (jointWidth q)) (hp : 0 < jointWidth q)
    (eps K c : ℚ) (heps : 0 < eps) (heads : Fin 2 → Head (jointWidth q) (jointWidth q)) :
    Network (jointWidth q) 2 (jointWidth q) (jointNeurons q) :=
  calculation L hp eps K c heps heads (GuardedList.guardedJoined q)

set_option maxHeartbeats 700000 in
/-- Both live native readers and the fixed computation stage use one
physical pass, with the actual positive amplitude in its result. -/
theorem guarded_calculation_pass {q t : ℕ} (L : SampleSlots.Layout (jointWidth q))
    (hp : 0 < jointWidth q) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (heads : Fin 2 → Head (jointWidth q) (jointWidth q))
    (past : Caches (guardedCalculation L hp eps K c heps heads) t)
    (histories : past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0)
    (x : Vec (Joined.width q)) (run : Bool)
    (hbound : run = false → ∀ i, |x i| ≤ 5)
    (ready : Initialization.Ready L.base.base (GuardedList.pack x 0 (if run then 1 else 0)))
    (quiet : GuardedList.pack x 0 (if run then 1 else 0) (SampleSlots.reg L 9) = 0)
    {a : ℝ} (ha : 0 < a) :
    ∃ a' : ℝ, 0 < a' ∧
      (pass (guardedCalculation L hp eps K c heps heads) past
        (a • pair (GuardedList.pack x 0 (if run then 1 else 0)))).1 =
        a' • pair (GuardedList.pack (if run then Groups.run (Joined.groups q) x else x)
          0 (if run then 1 else 0)) := by
  let v := GuardedList.pack x 0 (if run then 1 else 0)
  have hx := calculation_pass L hp eps K c heps hK heads (GuardedList.guardedJoined q)
    past histories v ready quiet ha
  have hs := BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ha v) v
  refine ⟨_, Groups.runScale_pos eps K heps hK (GuardedList.guardedJoined q) hs v, hx.trans ?_⟩
  have hgroup : Groups.run (GuardedList.guardedJoined q) v =
      GuardedList.pack (if run then Groups.run (Joined.groups q) x else x) 0 (if run then 1 else 0) := by
    cases run
    · exact GuardedList.joined_off q x (hbound rfl)
    · exact GuardedList.joined_on q x
  rw [hgroup]

end Coconut.F4FixedFeedbackSchedule.NativeReaders

namespace Coconut.F4FixedFeedbackSchedule.AppendCalibration

open CausalNetwork

def gains {p r : ℕ} (K : ℚ) (hK : 0 < K) (gs : List (Groups.Group p r)) :
    List (InactiveScale.Layer p r) :=
  gs.map (fun g => ⟨g, K, hK⟩)

theorem suffix_gains {p r : ℕ} (eps K : ℚ) (hK : 0 < K)
    (gs : List (Groups.Group p r)) (z : Phys p) :
    InactiveScale.suffix eps (gains K hK gs) z = Groups.runBlocks eps K gs z := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih => exact ih _

/-- The first feedback token is the old prefix's final physical output after
traversing all appended blocks. Even when each appended block is logically
inactive, the extra suffix preserves that input exactly only at this
inverse-square fixed point. The comparison includes the entire real vector. -/
theorem first_feedback_fixed_iff {p H d r n : ℕ} (hp : 0 < p) (hH : 0 < H) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (heads : Fin H → Head p d)
    (bs : Network p H d r) (gs : List (Groups.Group p r)) (seed : Phys p)
    (prompt : Fin (n+1) → Phys p) (v : Vec p) {a : ℝ} (ha : 0 < a)
    {i : Fin p} (hi : v i = 1) (hpair : batch bs prompt (Fin.last n) = a • pair v)
    (hoff : InactiveScale.inactiveOn (gains K hK gs) v) :
    let tail := MultiHeadPhysical.network hp hH eps K heps heads gs
    let net := bs ++ tail
    (Prefill.prefill net seed prompt).hidden = (Prefill.prefill bs seed prompt).hidden ↔
      (InactiveScale.coefficients eps (gains K hK gs)).1 * (a^2 * energy v) +
        (InactiveScale.coefficients eps (gains K hK gs)).2 = 1 := by
  let tail := MultiHeadPhysical.network hp hH eps K heps heads gs
  change (Prefill.prefill (bs ++ tail) seed prompt).hidden = (Prefill.prefill bs seed prompt).hidden ↔ _
  have later := AppendPrefix.first_feedback_input bs tail seed prompt
  change (Prefill.prefill (bs ++ tail) seed prompt).hidden = _ at later
  have old := Prefill.nonempty_first_input bs seed prompt
  change (Prefill.prefill bs seed prompt).hidden = _ at old
  rw [later, old, ← finite_prefix_equivalence, output,
    MultiHeadPhysical.pass_output hp hH eps K heps heads gs]
  rw [AttentionPrefix.extend_at, hpair, ← suffix_gains eps K hK gs]
  exact InactiveScale.suffix_fixed_iff hp heps _ ha v hi hoff

end Coconut.F4FixedFeedbackSchedule.AppendCalibration

namespace Coconut.F4FixedFeedbackSchedule.SelectGroup

open FiniteCircuit
noncomputable section

abbrev Channels (p r s : ℕ) := (Fin r ⊕ Fin s) ⊕ (Fin p ⊕ Fin p)
abbrev neurons (p r s : ℕ) := Fintype.card (Channels p r s)

theorem neuron_count (p r s : ℕ) : neurons p r s = r + s + 2*p := by
  simp [neurons, Channels, two_mul]

variable {p r s : ℕ}

private def inputRows (old : Groups.Group p r) (new : Groups.Group p s)
    (c f : Fin p) (M : ℚ) : Channels p r s → Fin p → ℚ :=
  let off := M • (basis f - basis c)
  Sum.elim (Sum.elim (fun j => old.C j - M • basis f) (fun j => new.C j + off))
    (Sum.elim (fun i => (new.A i - old.A i) + off)
      (fun i => -(new.A i - old.A i) + off))

private def outputRows (old : Groups.Group p r) (new : Groups.Group p s)
    (i : Fin p) : Channels p r s → ℚ :=
  Sum.elim (Sum.elim (old.D i) (new.D i)) (Sum.elim (basis i) (-basis i))

/-- One group uses the old linear map as its baseline. The gated linear
difference and the two sets of nonlinear channels select the new map. -/
def select (old : Groups.Group p r) (new : Groups.Group p s)
    (c f : Fin p) (M : ℚ) : Groups.Group p (neurons p r s) where
  A := old.A
  C j := inputRows old new c f M ((Fintype.equivFin _).symm j)
  D i j := outputRows old new i ((Fintype.equivFin _).symm j)

private theorem dot_elim {α β : Type*} [Fintype α] [Fintype β]
    (a : α → ℚ) (b : β → ℚ) (y : α ⊕ β → ℝ) :
    dot (Sum.elim a b) y = dot a (fun i => y (.inl i)) + dot b (fun i => y (.inr i)) := by
  simp [dot, Fintype.sum_sum_type]

theorem select_eval (old : Groups.Group p r) (new : Groups.Group p s)
    (c f : Fin p) (M : ℚ) (v : Vec p) (i : Fin p) :
    let shift := (M : ℝ) * (v f - v c)
    let diff := dot (new.A i - old.A i) v
    Groups.eval (select old new c f M) v i =
      dot (old.A i) v +
        (dot (old.D i) (fun j => relu (dot (old.C j) v - M * v f)) +
          dot (new.D i) (fun j => relu (dot (new.C j) v + shift)) +
          (relu (diff + shift) - relu (-diff + shift))) := by
  change dot (old.A i) v + dot ((select old new c f M).D i)
    (fun j => relu (dot ((select old new c f M).C j) v)) = _
  rw [show dot ((select old new c f M).D i) (fun j => relu (dot ((select old new c f M).C j) v)) =
      dot (outputRows old new i) (fun j => relu (dot (inputRows old new c f M j) v)) from
    dot_reindex (Fintype.equivFin (Channels p r s)) (outputRows old new i)
      (fun j => relu (dot (inputRows old new c f M j) v))]
  simp [outputRows, dot_elim, inputRows, sub_eq_add_neg, mul_add]

theorem select_off (old : Groups.Group p r) (new : Groups.Group p s)
    (c f : Fin p) (M : ℚ) (v : Vec p) (hc : v c = 1) (hf : v f = 0)
    (hnew : ∀ j, dot (new.C j) v ≤ M) (hd : ∀ i, |dot (new.A i - old.A i) v| ≤ M) :
    Groups.eval (select old new c f M) v = Groups.eval old v := by
  funext i
  rw [select_eval]
  have hn (j) : relu (dot (new.C j) v + M * (v f - v c)) = 0 := by
    rw [hf, hc]
    apply relu_of_nonpos
    linarith [hnew j]
  have hpm := abs_le.mp (hd i)
  have hplus : relu (dot (new.A i - old.A i) v + M * (v f - v c)) = 0 := by
    rw [hf, hc]
    apply relu_of_nonpos
    linarith
  have hminus : relu (-dot (new.A i - old.A i) v + M * (v f - v c)) = 0 := by
    rw [hf, hc]
    apply relu_of_nonpos
    linarith
  simp only [hn, hplus, hminus]
  simp only [hf, mul_zero, sub_zero]
  change dot (old.A i) v + (dot (old.D i) _ + dot (new.D i) (fun _ => 0) + 0) =
    dot (old.A i) v + dot (old.D i) _
  simp [dot, qmul]

theorem select_on (old : Groups.Group p r) (new : Groups.Group p s)
    (c f : Fin p) (M : ℚ) (v : Vec p) (hc : v c = 1) (hf : v f = 1)
    (hold : ∀ j, dot (old.C j) v ≤ M) :
    Groups.eval (select old new c f M) v = Groups.eval new v := by
  funext i
  rw [select_eval]
  have hz (j) : relu (dot (old.C j) v - M * v f) = 0 := by
    rw [hf, mul_one]
    exact relu_of_nonpos (sub_nonpos.mpr (hold j))
  simp only [hz]
  simp only [hf, hc, sub_self, mul_zero, add_zero, relu_sub_neg, dot_sub]
  change dot (old.A i) v + (dot (old.D i) (fun _ => 0) + dot (new.D i) _ +
    (dot (new.A i) v - dot (old.A i) v)) = dot (new.A i) v + dot (new.D i) _
  simp [dot, qmul]
  ring

/-- A single rational guard covers both branches on the given coordinate box. -/
def boxBudget (old : Groups.Group p r) (new : Groups.Group p s) (R : ℚ) : ℚ :=
  (GroupBudget.matrixBudget old.C + GroupBudget.matrixBudget new.C +
    GroupBudget.matrixBudget (new.A - old.A)) * R

private theorem bounds (old : Groups.Group p r) (new : Groups.Group p s)
    (R : ℚ) (hR : 0 ≤ R) (v : Vec p) (hv : ScaleBounds.Bounded (R : ℝ) v) :
    (∀ j, dot (old.C j) v ≤ boxBudget old new R) ∧
    (∀ j, dot (new.C j) v ≤ boxBudget old new R) ∧
    (∀ i, |dot (new.A i - old.A i) v| ≤ boxBudget old new R) := by
  have hR' : 0 ≤ (R : ℝ) := by exact_mod_cast hR
  have up (a b c : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      (a : ℝ) * R ≤ ((a+b+c)*R : ℚ) ∧ (b : ℝ) * R ≤ ((a+b+c)*R : ℚ) ∧
      (c : ℝ) * R ≤ ((a+b+c)*R : ℚ) := by
    push_cast
    have h₁ : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    have h₂ : 0 ≤ (b : ℝ) := by exact_mod_cast hb
    have h₃ : 0 ≤ (c : ℝ) := by exact_mod_cast hc
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) hR',
      mul_le_mul_of_nonneg_right (by linarith) hR', mul_le_mul_of_nonneg_right (by linarith) hR'⟩
  obtain ⟨u,w,z⟩ := up _ _ _ (GroupBudget.matrixBudget_nonneg old.C)
    (GroupBudget.matrixBudget_nonneg new.C) (GroupBudget.matrixBudget_nonneg (new.A - old.A))
  refine ⟨fun j => (le_abs_self _).trans ((GroupBudget.matrix_bound old.C hR' v hv j).trans u),
    fun j => (le_abs_self _).trans ((GroupBudget.matrix_bound new.C hR' v hv j).trans w),
    fun i => (GroupBudget.matrix_bound (new.A - old.A) hR' v hv i).trans z⟩

theorem select_off_box (old : Groups.Group p r) (new : Groups.Group p s)
    (c f : Fin p) (R : ℚ) (hR : 0 ≤ R) (v : Vec p)
    (hv : ScaleBounds.Bounded (R : ℝ) v) (hc : v c = 1) (hf : v f = 0) :
    Groups.eval (select old new c f (boxBudget old new R)) v = Groups.eval old v :=
  select_off _ _ _ _ _ _ hc hf (bounds old new R hR v hv).2.1 (bounds old new R hR v hv).2.2

theorem select_on_box (old : Groups.Group p r) (new : Groups.Group p s)
    (c f : Fin p) (R : ℚ) (hR : 0 ≤ R) (v : Vec p)
    (hv : ScaleBounds.Bounded (R : ℝ) v) (hc : v c = 1) (hf : v f = 1) :
    Groups.eval (select old new c f (boxBudget old new R)) v = Groups.eval new v :=
  select_on _ _ _ _ _ _ hc hf (bounds old new R hR v hv).1

/-- On paired inputs an equal group result also gives the identical overall
physical amplitude after the two original POST-LNs, even across FFN widths. -/
theorem block_eq_of_eval (g : Groups.Group p r) (h : Groups.Group p s) (hp : 0 < p)
    (eps K : ℚ) (he : 0 < eps) (hk : 0 < K) (v : Vec p) {a : ℝ}
    (ha : 0 < a) (hh : Groups.eval g v = Groups.eval h v) :
    computationBlock eps K g.A g.C g.D (a • pair v) =
      computationBlock eps K h.A h.C h.D (a • pair v) := by
  change source g.A g.C g.D v = source h.A h.C h.D v at hh
  rw [computationBlock_pair hp he hk _ _ _ ha, computationBlock_pair hp he hk _ _ _ ha]
  simp only [nextScale, hh]

end
end Coconut.F4FixedFeedbackSchedule.SelectGroup

namespace Coconut.F4FixedFeedbackSchedule.NativeLayerPlan

open F4ReturnInitPC FiniteCircuit

noncomputable section

/-- The original rational tail, including its final guarded INIT write. -/
def original {p : ℕ} (L : ReturnSlots.Layout p) (θ : ℚ) (next : Fin 15) :=
  groups L θ (guardBudget L θ) next

/-- A single bank already present in the deployed network has two sites
per original persistent coordinate. Leave both reading blocks in place. -/
theorem original_depth {p : ℕ} (L : ReturnSlots.Layout p) (θ : ℚ) (next : Fin 15) :
    2 * ReturnSlots.width L ≤ (original L θ next).length := by
  have hr := ReturnOrdinary.fixed_groups L θ
  simp only [original, groups, mergePrefix, DispatchMergeCommit.selectedPrefix,
    DispatchMergeFront.body, ReturnBudget.body, List.length_append, List.length_singleton]
  omega

theorem sixteen_slots {p : ℕ} (L : ReturnSlots.Layout p) (θ : ℚ) (next : Fin 15) :
    16 ≤ (original L θ next).length := by
  have hw := (ReadySlots.bounds (ReturnSlots.rl L)).2.2.2.2
  change NoPELayout.analogStart (ReturnSlots.nl L) + 40 ≤ ReturnSlots.width L at hw
  have hd := original_depth L θ next
  omega

def idle (p r : ℕ) : Groups.Group p r :=
  ⟨FiniteCircuit.basis, 0, 0⟩

theorem idle_eval {p r : ℕ} (v : Vec p) : Groups.eval (idle p r) v = v := by
  funext i
  change dot (FiniteCircuit.basis i) v + dot 0 _ = v i
  simp

theorem idle_run {p r : ℕ} (n : ℕ) (v : Vec p) :
    Groups.run (List.replicate n (idle p r)) v = v := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, Groups.run, idle_eval, ih]

def padded {p r : ℕ} (depth : ℕ) (program : List (Groups.Group p r)) :=
  List.replicate (depth - program.length) (idle p r) ++ program

theorem padded_length {p r : ℕ} (depth : ℕ) (program : List (Groups.Group p r))
    (fits : program.length ≤ depth) : (padded depth program).length = depth := by
  simp [padded, Nat.sub_add_cancel fits]

theorem padded_run {p r : ℕ} (depth : ℕ) (program : List (Groups.Group p r)) (v : Vec p) :
    Groups.run (padded depth program) v = Groups.run program v := by
  unfold padded
  rw [Groups.run_append, idle_run]

/-- Each instruction occupies one existing physical layer. Remaining sites
perform the logical identity on the calculation branch. -/
def plan {p r : ℕ} (L : ReturnSlots.Layout p) (θ : ℚ) (next : Fin 15)
    (program : List (Groups.Group p r)) :=
  let orig := original L θ next
  orig.zip (padded orig.length program)

theorem plan_columns {p r : ℕ} (L : ReturnSlots.Layout p) (θ : ℚ) (next : Fin 15)
    (program : List (Groups.Group p r)) (fits : program.length ≤ (original L θ next).length) :
    (plan L θ next program).map Prod.fst = original L θ next ∧
    (plan L θ next program).map Prod.snd = padded (original L θ next).length program := by
  have h := padded_length _ _ fits
  exact ⟨List.map_fst_zip h.ge, List.map_snd_zip h.le⟩

theorem plan_length {p r : ℕ} (L : ReturnSlots.Layout p) (θ : ℚ) (next : Fin 15)
    (program : List (Groups.Group p r)) (fits : program.length ≤ (original L θ next).length) :
    (plan L θ next program).length = (original L θ next).length := by
  simpa only [List.length_map] using congrArg List.length (plan_columns L θ next program fits).1

abbrev Site (p r : ℕ) := Groups.Group p 2 × Groups.Group p r

def compile {p r : ℕ} (c f : Fin p) (R : ℚ) (site : Site p r) :=
  SelectGroup.select site.1 site.2 c f (SelectGroup.boxBudget site.1 site.2 R)

/-- Conditions on inputs to successive layers of the named reference column.
The final output may change the phase, including when the last site commits. -/
def Along {p r : ℕ} (P : Vec p → Prop) : List (Groups.Group p r) → Vec p → Prop
  | [], _ => True
  | g :: rest, v => P v ∧ Along P rest (Groups.eval g v)

def port {p : ℕ} (c f : Fin p) (R : ℚ) (flag : ℝ) (v : Vec p) : Prop :=
  v c = 1 ∧ v f = flag ∧ ScaleBounds.Bounded (R : ℝ) v

theorem along_of_prefixes {p r : ℕ} (P : Vec p → Prop) (gs : List (Groups.Group p r))
    (v : Vec p) (h : ∀ n < gs.length, P (Groups.run (gs.take n) v)) : Along P gs v := by
  induction gs generalizing v with
  | nil => trivial
  | cons g gs ih =>
    refine ⟨h 0 (by simp), ih (Groups.eval g v) ?_⟩
    intro n hn
    exact h (n+1) (Nat.succ_lt_succ hn)

/-- Compute the guard radius from the compiled weights once. Inside a unit
input box only the two port equalities need to be tracked through the pass. -/
theorem trace_of_box {p r : ℕ} (gs : List (Groups.Group p r)) (v : Vec p)
    (hv : WaitClock.Box v) (c f : Fin p) (flag : ℝ) (R : ℚ) (hR : GroupBudget.radius gs ≤ R)
    (ports : ∀ n < gs.length, let w := Groups.run (gs.take n) v
      w c = 1 ∧ w f = flag) : Along (port c f R flag) gs v := by
  apply along_of_prefixes
  intro n hn
  refine ⟨(ports n hn).1, (ports n hn).2, ?_⟩
  intro i
  exact (GroupBudget.prefix_bound gs v hv n i).trans (by exact_mod_cast hR)

private theorem runBlocks_column {p r s w : ℕ}
    (built : Site p r → Groups.Group p w) (ref : Site p r → Groups.Group p s)
    (P : Vec p → Prop) (h : ∀ z v, P v → Groups.eval (built z) v = Groups.eval (ref z) v)
    (hp : 0 < p) (eps K : ℚ) (he : 0 < eps) (hK : 0 < K) (sites : List (Site p r))
    (v : Vec p) (trace : Along P (sites.map ref) v) {a : ℝ} (ha : 0 < a) :
    Groups.runBlocks eps K (sites.map built) (a • pair v) =
      Groups.runBlocks eps K (sites.map ref) (a • pair v) := by
  induction sites generalizing a v with
  | nil => rfl
  | cons z rest ih =>
    have eq := SelectGroup.block_eq_of_eval (built z) (ref z) hp eps K he hK v ha (h z v trace.1)
    simp only [List.map_cons, Groups.runBlocks]
    rw [eq, computationBlock_pair hp he hK _ _ _ ha]
    exact ih _ trace.2 (nextScale_pos he hK _ _ _ ha v)

theorem off_runBlocks {p r : ℕ} (L : ReturnSlots.Layout p) (θ : ℚ) (next : Fin 15)
    (program : List (Groups.Group p r)) (fits : program.length ≤ (original L θ next).length)
    (c f : Fin p) (R eps K : ℚ) (hR : 0 ≤ R) (he : 0 < eps) (hK : 0 < K)
    (v : Vec p) (trace : Along (port c f R 0) (original L θ next) v) {a : ℝ} (ha : 0 < a) :
    Groups.runBlocks eps K ((plan L θ next program).map (compile c f R)) (a • pair v) =
      Groups.runBlocks eps K (original L θ next) (a • pair v) := by
  have col := (plan_columns L θ next program fits).1
  rw [← col] at trace ⊢
  exact runBlocks_column _ Prod.fst _ (fun z w hw =>
    SelectGroup.select_off_box z.1 z.2 c f R hR w hw.2.2 hw.1 hw.2.1)
    (by have := L.room; omega) eps K he hK _ v trace ha

theorem on_runBlocks {p r : ℕ} (L : ReturnSlots.Layout p) (θ : ℚ) (next : Fin 15)
    (program : List (Groups.Group p r)) (fits : program.length ≤ (original L θ next).length)
    (c f : Fin p) (R eps K : ℚ) (hR : 0 ≤ R) (he : 0 < eps) (hK : 0 < K)
    (v : Vec p) (trace : Along (port c f R 1) (padded (original L θ next).length program) v)
    {a : ℝ} (ha : 0 < a) :
    Groups.runBlocks eps K ((plan L θ next program).map (compile c f R)) (a • pair v) =
      Groups.runBlocks eps K (padded (original L θ next).length program) (a • pair v) := by
  have col := (plan_columns L θ next program fits).2
  rw [← col] at trace ⊢
  exact runBlocks_column _ Prod.snd _ (fun z w hw =>
    SelectGroup.select_on_box z.1 z.2 c f R hR w hw.2.2 hw.1 hw.2.1)
    (by have := L.room; omega) eps K he hK _ v trace ha

/-- The real first two reading layers and their original heads are retained.
The remaining layers still have two copies of the original zero K/V head. -/
def network {p r : ℕ} (L : ReturnSlots.Layout p) (eps K scalar θ : ℚ) (next : Fin 15)
    (he : 0 < eps) (program : List (Groups.Group p r)) (c f : Fin p) (R : ℚ) :=
  NativeReaders.calculation (ReturnSlots.sl L) (by have := L.room; omega) eps K scalar he
    (fun _ => BootNetwork.zeroHead (ReturnSlots.sl L).base)
    ((plan L θ next program).map (compile c f R))

theorem depth_eq {p r : ℕ} (L : ReturnSlots.Layout p) (eps K scalar θ : ℚ) (next : Fin 15)
    (he : 0 < eps) (program : List (Groups.Group p r)) (c f : Fin p) (R : ℚ)
    (fits : program.length ≤ (original L θ next).length) :
    (network L eps K scalar θ next he program c f R).length =
      (F4ReturnInitPC.compiledNetwork L eps K scalar θ next he).length := by
  simp only [network, NativeReaders.calculation, NativeReaders.withTail, MultiHeadPhysical.network,
    F4ReturnInitPC.compiledNetwork, F4ReturnInitPC.network, BootSampleNetwork.withTail,
    BootNetwork.tail, List.length_cons, List.length_map, plan_length L θ next program fits]
  rfl

/-- Both native projections remain live on the original prompt, even when
the arithmetic FFN uses a different number of neurons. -/
noncomputable def front {p t : ℕ} (L : SampleSlots.Layout p) (eps K scalar : ℚ)
    (he : 0 < eps) (bos eos : AttentionBlock.History 2 t p) (x : Phys p) : Phys p :=
  (AttentionBlock.step (Initialization.parameters L.base.base eps K scalar he) eos
    (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.reader.base eps K he) bos x).1).1

private theorem reader_pass {p r t : ℕ} (L : SampleSlots.Layout p) (eps K scalar : ℚ)
    (he : 0 < eps) (tail : CausalNetwork.Network p 2 p r)
    (past : CausalNetwork.Caches (NativeReaders.withTail L eps K scalar he tail) t) (x : Phys p) :
    (CausalNetwork.pass (NativeReaders.withTail L eps K scalar he tail) past x).1 =
      (CausalNetwork.pass tail past.2.2 (front L eps K scalar he past.1 past.2.1 x)).1 := by
  change (CausalNetwork.pass tail past.2.2
    (AttentionBlock.step (ReaderPadding.initial (r := r) L.base.base eps K scalar he) past.2.1
      (AttentionBlock.step (BosRead.parameters (r := r) L.base.base.reader.base eps K he)
        past.1 x).1).1).1 = _
  rw [ReaderPadding.bos_step_extra (s := 2), ReaderPadding.initial_step_zero]
  rfl

/-- A common physical input and equal histories of the two active readers
suffice for one exact old-mode output. Each suffix uses its own full cache. -/
theorem caller_off_pass {p r t : ℕ} (L : ReturnSlots.Layout p) (eps K scalar θ : ℚ)
    (next : Fin 15) (he : 0 < eps) (hk : 0 < K) (program : List (Groups.Group p r))
    (fits : program.length ≤ (original L θ next).length) (c f : Fin p) (R : ℚ) (hR : 0 ≤ R)
    (old : CausalNetwork.Caches (F4ReturnInitPC.compiledNetwork L eps K scalar θ next he) t)
    (cur : CausalNetwork.Caches (network L eps K scalar θ next he program c f R) t)
    (hb : cur.1 = old.1) (hs : cur.2.1 = old.2.1) (x : Phys p) (v : Vec p)
    {a : ℝ} (ha : 0 < a)
    (reached : front (ReturnSlots.sl L) eps K scalar he old.1 old.2.1 x = a • pair v)
    (trace : Along (port c f R 0) (original L θ next) v) :
    (CausalNetwork.pass (network L eps K scalar θ next he program c f R) cur x).1 =
      (CausalNetwork.pass (F4ReturnInitPC.compiledNetwork L eps K scalar θ next he) old x).1 := by
  let sl := ReturnSlots.sl L
  let hp : 0 < p := by have := L.room; omega
  let heads := fun _ : Fin 2 => BootNetwork.zeroHead sl.base
  let sel := (plan L θ next program).map (compile c f R)
  let nt := MultiHeadPhysical.network hp (by decide : 0 < 2) eps K he heads sel
  let ot := BootNetwork.tail sl.base eps K he (original L θ next)
  have eq : front sl eps K scalar he cur.1 cur.2.1 x = a • pair v :=
    (congrArg₂ (fun b s => front sl eps K scalar he b s x) hb hs).trans reached
  have current := (reader_pass sl eps K scalar he nt cur x).trans
    ((MultiHeadPhysical.pass_output hp (by decide : 0 < 2) eps K he heads sel cur.2.2 _).trans
      (congrArg (Groups.runBlocks eps K sel) eq))
  have previous := (reader_pass sl eps K scalar he ot old x).trans
    ((BootNetwork.tail_pass sl.base eps K he (original L θ next) old.2.2 _).trans
      (congrArg (Groups.runBlocks eps K (original L θ next)) reached))
  exact current.trans ((off_runBlocks L θ next program fits c f R eps K hR he hk v trace ha).trans
    previous.symm)

/-- Keep the physical scale generated by every native layer, including
all logical identity sites before the first active calculation group. -/
theorem caller_on_pass {p r t : ℕ} (L : ReturnSlots.Layout p) (eps K scalar θ : ℚ)
    (next : Fin 15) (he : 0 < eps) (hk : 0 < K) (program : List (Groups.Group p r))
    (fits : program.length ≤ (original L θ next).length) (c f : Fin p) (R : ℚ) (hR : 0 ≤ R)
    (cur : CausalNetwork.Caches (network L eps K scalar θ next he program c f R) t)
    (x : Phys p) (v : Vec p) {a : ℝ} (ha : 0 < a)
    (reached : front (ReturnSlots.sl L) eps K scalar he cur.1 cur.2.1 x = a • pair v)
    (trace : Along (port c f R 1) (padded (original L θ next).length program) v) :
    (CausalNetwork.pass (network L eps K scalar θ next he program c f R) cur x).1 =
      Groups.runScale eps K (padded (original L θ next).length program) a v •
        pair (Groups.run program v) := by
  let sl := ReturnSlots.sl L
  let hp : 0 < p := by have := L.room; omega
  let heads := fun _ : Fin 2 => BootNetwork.zeroHead sl.base
  let sel := (plan L θ next program).map (compile c f R)
  let nt := MultiHeadPhysical.network hp (by decide : 0 < 2) eps K he heads sel
  change (CausalNetwork.pass (NativeReaders.withTail sl eps K scalar he nt) cur x).1 = _
  erw [reader_pass, reached, MultiHeadPhysical.pass_output hp (by decide : 0 < 2) eps K he heads,
    on_runBlocks L θ next program fits c f R eps K hR he hk v trace ha,
    Groups.runBlocks_pair hp eps K he hk _ ha v, padded_run]

theorem front_quiet {p t : ℕ} (L : SampleSlots.Layout p) (eps K scalar : ℚ)
    (he : 0 < eps) (hk : 0 < K) (bos eos : AttentionBlock.History 2 t p)
    (hbos : bos 1 = bos 0) (heos : eos 1 = eos 0) (v : Vec p)
    (ready : Initialization.Ready L.base.base v) (quiet : v (SampleSlots.reg L 9) = 0)
    {a : ℝ} (ha : 0 < a) :
    front L eps K scalar he bos eos (a • pair v) =
      BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v • pair v := by
  have raw : BosRead.raw L.base.base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw _ _ (Initialization.ready_smul _ _ v ready)
  unfold front
  rw [BosProtocol.inactive_paired _ eps K he hk _ ha v hbos raw,
    ReadoutFeedback.inactive_initialized _ eps K scalar he hk _ heos v ready quiet
      (BosProtocol.gainScale_pos he hk ha v)]

/-- Iterate the physical network from a single state. Conditions refer to
the logical orbit and to the two native reader histories at the first pass. -/
theorem caller_run {p r t : ℕ} (L : ReturnSlots.Layout p) (eps K scalar θ : ℚ)
    (next : Fin 15) (he : 0 < eps) (hk : 0 < K) (program : List (Groups.Group p r))
    (fits : program.length ≤ (original L θ next).length) (c f : Fin p) (R : ℚ) (hR : 0 ≤ R)
    (initial : FeedbackPrefix.State (network L eps K scalar θ next he program c f R) t)
    (hh : initial.caches.1 1 = initial.caches.1 0 ∧ initial.caches.2.1 1 = initial.caches.2.1 0)
    (v : Vec p) {a : ℝ} (ha : 0 < a) (entry : initial.hidden = a • pair v) (k : ℕ)
    (domain : ∀ j < k, let z := (Groups.run program)^[j] v
      Initialization.Ready (ReturnSlots.sl L).base.base z ∧
      z (SampleSlots.reg (ReturnSlots.sl L) 9) = 0 ∧
      Along (port c f R 1) (padded (original L θ next).length program) z) :
    let reached := Prefill.continueRun (network L eps K scalar θ next he program c f R) initial k
    (∃ b : ℝ, 0 < b ∧ reached.hidden = b • pair ((Groups.run program)^[k] v)) ∧
      reached.caches.1 1 = reached.caches.1 0 ∧ reached.caches.2.1 1 = reached.caches.2.1 0 := by
  let bs := network L eps K scalar θ next he program c f R
  induction k with
  | zero => exact ⟨⟨a, ha, entry⟩, hh⟩
  | succ k ih =>
    obtain ⟨⟨b, hb, hhidden⟩, hheads⟩ := ih (fun j hj => domain j (by omega))
    let cur := Prefill.continueRun bs initial k
    let z := (Groups.run program)^[k] v
    change cur.hidden = b • pair z at hhidden
    have hz := domain k (Nat.lt_succ_self k)
    let sc := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K b z) z
    have hsc : 0 < sc := BosProtocol.gainScale_pos he hk (BosProtocol.gainScale_pos he hk hb z) z
    have front_eq : front (ReturnSlots.sl L) eps K scalar he cur.caches.1 cur.caches.2.1 cur.hidden =
        sc • pair z := by
      rw [hhidden]
      exact front_quiet _ eps K scalar he hk _ _ hheads.1 hheads.2 z hz.1 hz.2.1 hb
    have hout := caller_on_pass L eps K scalar θ next he hk program fits c f R hR cur.caches
      cur.hidden z hsc front_eq hz.2.2
    refine ⟨⟨_, Groups.runScale_pos eps K he hk (padded (original L θ next).length program) hsc z, ?_⟩, ?_⟩
    · change (CausalNetwork.pass bs cur.caches cur.hidden).1 = _
      simpa only [Function.iterate_succ_apply'] using hout
    · exact NativeReaders.pass_reader_heads (ReturnSlots.sl L) eps K scalar he _ cur.caches hheads cur.hidden

/-- Old K/V stay frozen, and every new entry is written at the physical
input of its own layer and head, including both nonzero reader projections. -/
theorem caller_run_cache {p r t : ℕ} (L : ReturnSlots.Layout p) (eps K scalar θ : ℚ)
    (next : Fin 15) (he : 0 < eps) (program : List (Groups.Group p r))
    (c f : Fin p) (R : ℚ)
    (initial : FeedbackPrefix.State (network L eps K scalar θ next he program c f R) t) (k : ℕ) :
    let bs := network L eps K scalar θ next he program c f R
    ∀ (i : Fin bs.length) (h : Fin 2),
      (∀ j : Fin t, CausalNetwork.cacheAt bs (Prefill.continueRun bs initial k).caches i h (j.castAdd k) =
        CausalNetwork.cacheAt bs initial.caches i h j) ∧
      CausalNetwork.cacheAt bs (Prefill.continueRun bs initial (k+1)).caches i h (Fin.last (t+k)) =
        bornKV (CausalNetwork.layerHead bs i h) (CausalNetwork.passInput bs
          (Prefill.continueRun bs initial k).caches (Prefill.continueRun bs initial k).hidden i) := by
  intro bs i h
  exact ⟨Physical.continue_frozen bs initial k i h, Physical.continue_current bs initial k i h⟩

end
end Coconut.F4FixedFeedbackSchedule.NativeLayerPlan

namespace Coconut.F4FixedFeedbackSchedule.CallerBank

open FiniteCircuit F4SquareProductGates
noncomputable section

abbrev BankWidth := Joined.width 0

/-- The separate names are realized by a single injection into the caller's
physical width. The budget locations read the caller's existing digit stacks. -/
inductive Port
  | carrier | x | y | obsA | obsB | bits (length : Bool) | run | retire
  | pc (i : Fin 15) | bank (i : Fin BankWidth)
  deriving DecidableEq

abbrev Layout (p : ℕ) := Port ↪ Fin p

def bank {p : ℕ} (L : Layout p) : Fin BankWidth ↪ Fin p where
  toFun i := L (.bank i)
  inj' _ _ h := Port.bank.inj (L.injective h)

def noneKept : Vec 0 := Fin.elim0

private def arithOrder : Slot 0 ≃ Fin (Width 0) := Fintype.equivFin _

private def entryArithmetic {p : ℕ} (L : Layout p) : Slot 0 → Fin p → ℚ
  | .reg .carrier => basis (L .carrier)
  | .reg .x => basis (L .x)
  | .reg .y => basis (L .y)
  | .pc .ordinary => basis (L .carrier)
  | _ => 0

private def entryDigit {p : ℕ} (L : Layout p) (isLength : Bool) :
    BinaryPhysical.Slot → Fin p → ℚ
  | .reg .carrier => basis (L .carrier)
  | .reg .digits => basis (L (.bits isLength))
  | .reg (.pc i) => if i = 0 then basis (L .carrier) else 0
  | _ => 0

private def entryRow {p : ℕ} (L : Layout p) (i : Fin BankWidth) : Fin p → ℚ :=
  match (Joined.order 0).symm i with
  | .inl j => entryArithmetic L (arithOrder.symm j)
  | .inr (.inl (b, j)) => entryDigit L b (BinaryPhysical.index.symm j)
  | .inr (.inr false) => basis (L .carrier)
  | .inr (.inr true) => 0

def enterGroup {p r : ℕ} (L : Layout p) : Groups.Group p r where
  A i :=
    if h : ∃ j, bank L j = i then entryRow L h.choose
    else basis i
  C := 0
  D := 0

theorem enterGroup_bank {p r : ℕ} (L : Layout p) (v : Vec p) (i : Fin BankWidth) :
    Groups.eval (enterGroup (r := r) L) v (bank L i) = dot (entryRow L i) v := by
  have he : ∃ j, bank L j = bank L i := ⟨i, rfl⟩
  have hi := (bank L).injective he.choose_spec
  simp [Groups.eval, source, enterGroup, qmul, dot]

theorem enterGroup_keeps {p r : ℕ} (L : Layout p) (v : Vec p) (i : Fin p)
    (hi : ∀ j, bank L j ≠ i) : Groups.eval (enterGroup (r := r) L) v i = v i := by
  have hn : ¬ ∃ j, bank L j = i := fun ⟨j, hj⟩ => hi j hj
  change dot ((enterGroup (r := r) L).A i) v +
    dot ((enterGroup (r := r) L).D i) (fun j => relu (qmul (enterGroup (r := r) L).C v j)) = _
  rw [show (enterGroup (r := r) L).A i = basis i by simp only [enterGroup, dif_neg hn]]
  change dot (basis i) v + dot (0 : Fin r → ℚ) _ = v i
  simp

theorem enter_reads {p r : ℕ} (L : Layout p) (v : Vec p) (u rounds : ℕ)
    (hc : v (L .carrier) = 1)
    (hu : v (L (.bits false)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary u))
    (hl : v (L (.bits true)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary rounds)) :
    (fun i => Groups.eval (enterGroup (r := r) L) v (bank L i)) =
      Joined.start u rounds (v (L .x)) (v (L .y)) noneKept := by
  funext i
  rw [enterGroup_bank]
  unfold entryRow Joined.start Joined.statePack Joined.pack
  cases h : (Joined.order 0).symm i with
  | inl j =>
    obtain ⟨k, rfl⟩ := arithOrder.surjective j
    change dot (entryArithmetic L (arithOrder.symm (arithOrder k))) v =
      encoded (Joined.waiting _ _) noneKept (location k)
    rw [arithOrder.symm_apply_apply, encoded_coordinate]
    cases k with
    | reg q => cases q <;> simp [entryArithmetic, render, hc, State.read, Joined.waiting, entry,
        squarePrecision, productPrecision, SeedCounter.code, SeedCounter.word, Stack.encode]
    | pc q => cases q <;> simp [entryArithmetic, render, hc, Joined.waiting]
    | work q => simp [entryArithmetic, render]
    | flag q => simp [entryArithmetic, render]
    | kept bad => exact bad.elim0
  | inr side =>
    rcases side with ⟨length, j⟩ | b
    · obtain ⟨k, rfl⟩ := BinaryPhysical.index.surjective j
      cases length <;>
        simp only [BinaryPhysical.index.symm_apply_apply] <;>
        change dot (entryDigit L _ k) v = FiniteCircuit.encode BinaryPhysical.index
          (BinaryPhysical.render (binaryStart _)) (BinaryPhysical.index k) <;>
        simp only [FiniteCircuit.encode, BinaryPhysical.index.symm_apply_apply] <;>
        cases k <;> rename_i q <;>
        first
        | cases (q : BinaryPhysical.Reg) <;>
            simp [entryDigit, BinaryPhysical.render, BinaryPhysical.read, BinaryPhysical.pcIndex,
              binaryStart, BinaryInput.start, hc, hu, hl, eq_comm] <;>
            split <;> simp_all
        | simp [entryDigit, BinaryPhysical.render]
    · cases b <;> simp [hc]

def arithmeticPort {p : ℕ} (L : Layout p) (s : Slot 0) : Fin p :=
  bank L (Joined.arithmetic 0 (location s))

def pendingPort {p : ℕ} (L : Layout p) : Fin p := bank L (Joined.latch 0 false)

/-- Ordinary is already set during the binary loading phase. The pending
latch must also have been consumed before a return can be sent to the caller. -/
def retirementGroup {p : ℕ} (L : Layout p) : Groups.Group p 1 where
  A i := if i = L .retire then 0 else basis i
  C _ := basis (arithmeticPort L (.pc .ordinary)) - basis (pendingPort L)
  D i _ := if i = L .retire then 1 else 0

theorem retirement_eval {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) :
    Groups.eval (retirementGroup L) v i =
      if i = L .retire then relu (v (arithmeticPort L (.pc .ordinary)) - v (pendingPort L))
      else v i := by
  change dot ((retirementGroup L).A i) v +
    dot ((retirementGroup L).D i) (fun j => relu (dot ((retirementGroup L).C j) v)) = _
  by_cases he : i = L .retire
  · simp only [retirementGroup, if_pos he, dot_zero, zero_add, dot_sub, dot_basis]
    simp [dot]
  · simp only [retirementGroup, if_neg he, dot_basis]
    simp [dot]

theorem retirement_waits {p : ℕ} (L : Layout p) (v : Vec p)
    (hp : v (pendingPort L) = 1) (ho : v (arithmeticPort L (.pc .ordinary)) ≤ 1) :
    Groups.eval (retirementGroup L) v (L .retire) = 0 := by
  rw [retirement_eval, if_pos rfl, hp, relu_of_nonpos (sub_nonpos.mpr ho)]

theorem retirement_returns {p : ℕ} (L : Layout p) (v : Vec p)
    (hp : v (pendingPort L) = 0) (ho : v (arithmeticPort L (.pc .ordinary)) = 1) :
    Groups.eval (retirementGroup L) v (L .retire) = 1 := by
  rw [retirement_eval, if_pos rfl, hp, ho, sub_zero, relu_of_nonneg (by norm_num)]

private def returnRow {p : ℕ} (L : Layout p) (next : Fin 15) (i : Fin p) : Fin p → ℚ :=
  if i = L .x then basis (arithmeticPort L (.reg .x))
  else if i = L .y then basis (arithmeticPort L (.reg .y))
  else if i = L .run ∨ i = L .retire ∨ (∃ j, bank L j = i) then 0
  else if h : ∃ j, L (.pc j) = i then
    if h.choose = next then basis (L .carrier) else 0
  else basis i

/-- The coordinate writes of the retired branch. The PC is re-encoded in
the caller's original 15 slots, and temporary arithmetic registers clear. -/
def returnGroup {p r : ℕ} (L : Layout p) (next : Fin 15) : Groups.Group p r :=
  ⟨returnRow L next, 0, 0⟩

private theorem return_eval {p r : ℕ} (L : Layout p) (next : Fin 15) (v : Vec p) (i : Fin p) :
    Groups.eval (returnGroup (r := r) L next) v i = dot (returnRow L next i) v := by
  change dot (returnRow L next i) v + dot 0 (fun j : Fin r => relu (qmul 0 v j)) = _
  simp

theorem return_reads {p r : ℕ} (L : Layout p) (next : Fin 15) (v : Vec p) :
    let out := Groups.eval (returnGroup (r := r) L next) v
    out (L .x) = v (arithmeticPort L (.reg .x)) ∧
    out (L .y) = v (arithmeticPort L (.reg .y)) ∧
    out (L .run) = 0 ∧ out (L .retire) = 0 := by
  simp [return_eval, returnRow, L.injective.eq_iff]

theorem return_pc {p r : ℕ} (L : Layout p) (next q : Fin 15) (v : Vec p) :
    Groups.eval (returnGroup (r := r) L next) v (L (.pc q)) =
      if q = next then v (L .carrier) else 0 := by
  have he : ∃ j, L (.pc j) = L (.pc q) := ⟨q, rfl⟩
  have h : he.choose = q := Port.pc.inj (L.injective he.choose_spec)
  have hn : ¬ ∃ j, bank L j = L (.pc q) := fun ⟨j, eq⟩ =>
    Port.noConfusion (L.injective eq)
  have hro : ¬ (L (.pc q) = L .run ∨ L (.pc q) = L .retire ∨ ∃ j, bank L j = L (.pc q)) := by
    rintro (h | h | h)
    · exact Port.noConfusion (L.injective h)
    · exact Port.noConfusion (L.injective h)
    · exact hn h
  rw [return_eval]
  simp only [returnRow, if_neg (show L (.pc q) ≠ L .x from by simp [L.injective.eq_iff]),
    if_neg (show L (.pc q) ≠ L .y from by simp [L.injective.eq_iff]), if_neg hro, dif_pos he, h]
  split <;> simp

theorem return_keeps {p r : ℕ} (L : Layout p) (next : Fin 15) (v : Vec p) (i : Fin p)
    (hx : i ≠ L .x) (hy : i ≠ L .y) (hr : i ≠ L .run) (ht : i ≠ L .retire)
    (hp : ∀ j, i ≠ L (.pc j)) (hb : ∀ j, i ≠ bank L j) :
    Groups.eval (returnGroup (r := r) L next) v i = v i := by
  have hn : ¬ ∃ j, bank L j = i := fun ⟨j,h⟩ => hb j h.symm
  have hnp : ¬ ∃ j, L (.pc j) = i := fun ⟨j,h⟩ => hp j h.symm
  simp [return_eval, returnRow, hx, hy, hr, ht, hn, hnp]

set_option backward.isDefEq.respectTransparency false in
theorem return_keeps_record {p r : ℕ} (L : Layout p) (next : Fin 15) (v : Vec p) :
    let out := Groups.eval (returnGroup (r := r) L next) v
    out (L .obsA) = v (L .obsA) ∧ out (L .obsB) = v (L .obsB) ∧
      (∀ b, out (L (.bits b)) = v (L (.bits b))) := by
  refine ⟨?_, ?_, ?_⟩
  · apply return_keeps <;> simp [bank, L.injective.eq_iff]
  · apply return_keeps <;> simp [bank, L.injective.eq_iff]
  · intro b
    apply return_keeps <;> simp [bank, L.injective.eq_iff]

set_option backward.isDefEq.respectTransparency false in
theorem return_clears_bank {p r : ℕ} (L : Layout p) (next : Fin 15)
    (v : Vec p) (j : Fin BankWidth) :
    Groups.eval (returnGroup (r := r) L next) v (bank L j) = 0 := by
  have he : ∃ i, bank L i = bank L j := ⟨j, rfl⟩
  simp only [return_eval, returnRow, if_neg (show bank L j ≠ L .x by
    simp [bank, L.injective.eq_iff]), if_neg (show bank L j ≠ L .y by
    simp [bank, L.injective.eq_iff]), if_pos (Or.inr (Or.inr he)), dot_zero]

def arithmeticGroups {p : ℕ} (L : Layout p) : List (Groups.Group p (Joined.neurons 0)) :=
  extendGroups (bank L) (Function.Embedding.refl _) (Joined.groups 0)

theorem arithmetic_preserves {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p)
    (j : ℕ) (hi : ∀ k, bank L k ≠ i) :
    ((Groups.run (arithmeticGroups L))^[j]) v i = v i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', arithmeticGroups, extendGroups_keeps _ _ _ _ _ hi]
    exact ih

theorem arithmetic_restrict {p : ℕ} (L : Layout p) (v : Vec p) (j : ℕ) :
    (fun i => ((Groups.run (arithmeticGroups L))^[j]) v (bank L i)) =
      ((Groups.run (Joined.groups 0))^[j]) (fun i => v (bank L i)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rw [arithmeticGroups, extendGroups_reads]
    change Groups.run (Joined.groups 0)
      (fun i => ((Groups.run (arithmeticGroups L))^[j]) v (bank L i)) = _
    rw [ih, Function.iterate_succ_apply']

theorem arithmetic_exit {p : ℕ} (L : Layout p) (v : Vec p) (u rounds : ℕ)
    (hx : v (L .x) ∈ Set.Icc 0 1) (hy : v (L .y) ∈ Set.Icc 0 1)
    (hc : v (L .carrier) = 1)
    (hu : v (L (.bits false)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary u))
    (hl : v (L (.bits true)) = EncodedConstantParser.bitStack
      (ConstantParserPrefixCost.binary rounds)) :
    (fun i => ((Groups.run (arithmeticGroups L))^[Joined.totalPasses u rounds])
        (Groups.eval (enterGroup (r := Joined.neurons 0) L) v) (bank L i)) =
      Joined.running u rounds noneKept (Joined.outputState u rounds (v (L .x)) (v (L .y))) := by
  rw [arithmetic_restrict, enter_reads L v u rounds hc hu hl]
  exact Joined.run_groups u rounds _ _ hx hy noneKept

theorem running_port {p : ℕ} (L : Layout p) (v : Vec p) (u rounds : ℕ) (s : State)
    (h : (fun i => v (bank L i)) = Joined.running u rounds noneKept s) (i : Slot 0) :
    v (arithmeticPort L i) = render s noneKept i := by
  have hr := congrFun h (Joined.arithmetic 0 (location i))
  simpa only [arithmeticPort, Joined.running, Joined.statePack, Joined.pack_arithmetic,
    encoded_coordinate] using hr

theorem running_pending {p : ℕ} (L : Layout p) (v : Vec p) (u rounds : ℕ) (s : State)
    (h : (fun i => v (bank L i)) = Joined.running u rounds noneKept s) :
    v (pendingPort L) = 0 := by
  have hr := congrFun h (Joined.latch 0 false)
  simpa only [pendingPort, Joined.running, Joined.statePack, Joined.pack_pending] using hr

theorem return_from_joined {p r : ℕ} (L : Layout p) (next : Fin 15) (v : Vec p)
    (u rounds : ℕ) (x y : ℝ)
    (h : (fun i => v (bank L i)) = Joined.running u rounds noneKept (Joined.outputState u rounds x y)) :
    let out := Groups.eval (returnGroup (r := r) L next) v
    let expected := repeatedResult u rounds x y
    out (L .x) = expected.1 ∧ out (L .y) = expected.2 ∧
    out (L .run) = 0 ∧ out (L .retire) = 0 ∧
    (∀ q, out (L (.pc q)) = if q = next then v (L .carrier) else 0) := by
  obtain ⟨hx, hy, hr, ht⟩ := return_reads (r := r) L next v
  refine ⟨hx.trans ?_, hy.trans ?_, hr, ht, fun q => return_pc L next q v⟩ <;>
    rw [running_port L v u rounds _ h] <;> rfl

/-- The arithmetic countdown counts transitions, including the final
ordinary transition. The unchanged ordinary state has countdown zero. -/
def remainingPasses (s : State) : ℕ :=
  let base := s.rounds * (s.squareBudget + 2 * s.productBudget + 5)
  match s.stage with
  | .loop => base + 1
  | .square => base + s.remaining + 2*s.productBudget + 5
  | .plus => base + s.remaining + s.productBudget + 4
  | .minus => base + s.remaining + 3
  | .writeback => base + 2
  | .ordinary => 0

theorem remaining_zero (s : State) : remainingPasses s = 0 ↔ s.stage = .ordinary := by
  rcases s with ⟨stage, n, k, m, rem, x, y, w, sq, plus, product⟩
  cases stage <;> simp [remainingPasses]

theorem remaining_step (s : State) : remainingPasses (step s) = remainingPasses s - 1 := by
  cases s
  rename_i stage n k m rem x y w sq plus product
  cases stage <;>
    simp only [step, action, remainingPasses, applyRow, clipResult] <;>
    (try split_ifs) <;> simp_all [Nat.sub_mul] <;>
    first
    | omega
    | have hn : 0 < n := by omega
      have hle : k + 2*m + 5 ≤ n * (k + 2*m + 5) := Nat.le_mul_of_pos_left _ hn
      omega

theorem remaining_after (s : State) (j : ℕ) :
    remainingPasses ((step^[j]) s) = remainingPasses s - j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', remaining_step, ih]; omega

theorem first_ordinary (u rounds : ℕ) (x y : ℝ) (j : ℕ) :
    ((step^[j]) (entry u rounds x y)).stage = .ordinary ↔ rounds * roundSteps u + 1 ≤ j := by
  rw [← remaining_zero, remaining_after, Nat.sub_eq_zero_iff_le]
  rfl

private theorem arithmetic_chain_prefix {k : ℕ} {s z : State} (path : Chain k s z)
    (u rounds j : ℕ) (hj : j ≤ k) :
    ((Groups.run (Joined.groups 0))^[j]) (Joined.running u rounds noneKept s) =
      Joined.running u rounds noneKept ((step^[j]) s) := by
  induction path generalizing j with
  | nil s =>
    have hz : j = 0 := by omega
    subst j
    rfl
  | cons hv path ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Function.iterate_succ_apply, Joined.arithmetic_pass _ _ _ _ hv,
        Function.iterate_succ_apply, ih j (by omega)]

/-- The test uses the actual bank after a pass. A waiting ordinary flag
cannot retire while the pending bit is still set. -/
theorem retirement_clock {p : ℕ} (L : Layout p) (v : Vec p) (u rounds j : ℕ)
    (hx : v (L .x) ∈ Set.Icc 0 1) (hy : v (L .y) ∈ Set.Icc 0 1)
    (hinit : (fun i => v (bank L i)) = Joined.start u rounds (v (L .x)) (v (L .y)) noneKept)
    (hj : j ≤ Joined.totalPasses u rounds) :
    let w := ((Groups.run (arithmeticGroups L))^[j]) v
    Groups.eval (retirementGroup L) w (L .retire) =
      if j = Joined.totalPasses u rounds then 1 else 0 := by
  intro w
  have hr := arithmetic_restrict L v j
  rw [hinit] at hr
  by_cases hscan : j ≤ binaryPairTicks u rounds
  · rw [Joined.load_prefix _ _ _ _ hx hy _ _ hscan] at hr
    have hp := congrFun hr (Joined.latch 0 false)
    have ho := congrFun hr (Joined.arithmetic 0 (location (.pc .ordinary)))
    have he : j ≠ Joined.totalPasses u rounds := by unfold Joined.totalPasses; omega
    rw [if_neg he]
    apply retirement_waits
    · simpa only [w, pendingPort, Joined.statePack, Joined.pack_pending] using hp
    · have hval : w (arithmeticPort L (.pc .ordinary)) = 1 := by
        simpa [w, arithmeticPort, Joined.statePack, Joined.pack_arithmetic, encoded_coordinate,
          render, Joined.waiting] using ho
      exact hval.le
  · have hsub : j = (j - (binaryPairTicks u rounds + 1)) + (binaryPairTicks u rounds + 1) :=
      by omega
    have hlen : j - (binaryPairTicks u rounds + 1) ≤ rounds * roundSteps u + 1 := by
      unfold Joined.totalPasses at hj
      omega
    let s := (step^[j - (binaryPairTicks u rounds + 1)]) (entry u rounds (v (L .x)) (v (L .y)))
    have hrun : (fun i => w (bank L i)) = Joined.running u rounds noneKept s := by
      conv_rhs at hr => rw [hsub, Function.iterate_add_apply, Joined.run_to_handoff _ _ _ _ hx hy,
        arithmetic_chain_prefix (exitChain u rounds _ _ hx hy) _ _ _ hlen]
      exact hr
    have hp := running_pending L w u rounds s hrun
    have ho := running_port L w u rounds s hrun (.pc .ordinary)
    have hs : s.stage = .ordinary ↔ j = Joined.totalPasses u rounds := by
      rw [show s.stage = _ ↔ rounds * roundSteps u + 1 ≤ j - (binaryPairTicks u rounds + 1)
        from first_ordinary u rounds _ _ _]
      unfold Joined.totalPasses at *
      omega
    rw [retirement_eval, if_pos rfl, hp, sub_zero, ho]
    by_cases h : j = Joined.totalPasses u rounds
    · simp [render, h, hs.mpr h, relu_of_nonneg]
    · simp [render, h, mt hs.mp h, relu_of_nonneg]

end

end Coconut.F4FixedFeedbackSchedule.CallerBank

namespace Coconut.F4FixedFeedbackSchedule.NativePorts

open ReturnSlots DivisionConsumer

abbrev Port := Fin 24 ⊕ (Fin 15 ⊕ Fin 6)

def address {p : ℕ} (L : Layout p) : Port → Fin p :=
  Sum.elim (ReturnSource.reg (pl L)) (Sum.elim (F4ReturnInitPC.pc L) (DivisionConsumer.slot L))

private theorem pc_range {p : ℕ} (L : Layout p) (j : Fin 15) :
    24 ≤ (F4ReturnInitPC.pc L j).val ∧
      (F4ReturnInitPC.pc L j).val < NoPELayout.digitalStart (nl L) :=
  ReadySlots.control_range (rl L) _

private theorem pc_ne_div {p : ℕ} (L : Layout p) (i : Fin 15) (j : Fin 6) :
    F4ReturnInitPC.pc L i ≠ DivisionConsumer.slot L j := by
  intro h
  have hi := (pc_range L i).2
  have he := congrArg Fin.val h
  change (F4ReturnInitPC.pc L i).val = NoPELayout.analogStart (nl L) + (10+j.val) at he
  unfold NoPELayout.analogStart NoPELayout.shadowStart at he
  omega

private theorem reg_ne_pc {p : ℕ} (L : Layout p) (i : Fin 24) (j : Fin 15) :
    ReturnSource.reg (pl L) i ≠ F4ReturnInitPC.pc L j := by
  intro h
  have hp := (pc_range L j).1
  have hi := i.isLt
  have he : i.val = (F4ReturnInitPC.pc L j).val := congrArg Fin.val h
  omega

theorem address_injective {p : ℕ} (L : Layout p) : Function.Injective (address L) := by
  rintro (i|i|i) (j|j|j) h
  · have he := congrArg (fun a : Fin p => a.val) h
    exact congrArg Sum.inl (Fin.ext he)
  · exact False.elim (reg_ne_pc L i j h)
  · exact False.elim (DivisionConsumer.public_ne_slot L i j h)
  · exact False.elim (reg_ne_pc L j i h.symm)
  · exact congrArg (fun t => Sum.inr (Sum.inl t)) ((PrepareSlots.pc_inj (pl L) i j).mp h)
  · exact False.elim (pc_ne_div L i j h)
  · exact False.elim (DivisionConsumer.public_ne_slot L j i h.symm)
  · exact False.elim (pc_ne_div L j i h.symm)
  · exact congrArg (fun t => Sum.inr (Sum.inr t)) ((DivisionConsumer.slot_inj L i j).mp h)

def frozenPorts {p : ℕ} (L : Layout p) : Port ↪ Fin p := ⟨address L, address_injective L⟩

theorem divisions {p : ℕ} (L : Layout p) :
    frozenPorts L (.inl 0) = h L ∧ frozenPorts L (.inl 19) = obsA L ∧
    frozenPorts L (.inl 20) = obsB L ∧ frozenPorts L (.inr (.inr 0)) = x L ∧
    frozenPorts L (.inr (.inr 1)) = y L ∧
    frozenPorts L (.inr (.inl 10)) = F4ReturnInitPC.pc L F4ReturnInitPC.ratioPC :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def spareStart {p : ℕ} (L : Layout p) := 4 * width L + 17

/-- Any extra space supplied after the last native return correction bank. -/
def spare {p k : ℕ} (L : Layout p) (room : spareStart L + k ≤ p) : Fin k ↪ Fin p where
  toFun j := ⟨spareStart L + j.val, by have := j.isLt; omega⟩
  inj' i j he := by
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val he)

theorem address_before {p : ℕ} (L : Layout p) (j : Port) : (address L j).val < width L := by
  rcases j with j|j|j
  · exact ReturnSource.reg_before (pl L) j
  · exact PrepareSlots.pc_before (pl L) j
  · exact (NoPELayout.analog_range (nl L) _).2

theorem before_spare {p k : ℕ} (L : Layout p) (room : spareStart L + k ≤ p) (i : Fin p)
    (hi : i.val < spareStart L) (j : Fin k) : i ≠ spare L room j := by
  intro he
  have hh : i.val = spareStart L + j.val := congrArg Fin.val he
  omega

theorem ports_ne_spare {p k : ℕ} (L : Layout p) (room : spareStart L + k ≤ p)
    (i : Port) (j : Fin k) : frozenPorts L i ≠ spare L room j := by
  apply before_spare
  have hi := address_before L i
  change (address L i).val < 4 * width L + 17
  omega

theorem returnWork_ne_spare {p k : ℕ} (L : Layout p) (room : spareStart L + k ≤ p)
    (i : Index L) (j : Fin k) : ReturnSlots.work L i ≠ spare L room j := by
  apply before_spare
  rw [ReturnSlots.work_index]
  have := i.isLt
  unfold ReturnSlots.start spareStart
  omega

theorem port_ne_digital {p : ℕ} (L : Layout p) (i : Port) (j : Fin (nl L).digitalCount) :
    frozenPorts L i ≠ NoPELayout.digital (nl L) j := by
  have low := (NoPELayout.digital_range (nl L) j).1
  rcases i with i|i|i
  · intro he
    have hv : i.val = (NoPELayout.digital (nl L) j).val := congrArg (fun a : Fin p => a.val) he
    have hi := i.isLt
    have h32 : 32 ≤ NoPELayout.digitalStart (nl L) := Initialization.constant_large _
    omega
  · intro he
    have hv : (F4ReturnInitPC.pc L i).val = (NoPELayout.digital (nl L) j).val :=
      congrArg (fun a : Fin p => a.val) he
    have hi := (pc_range L i).2
    omega
  · exact Ne.symm (NoPELayout.digital_ne_analog (nl L) j _)

theorem digital_ne_spare {p k : ℕ} (L : Layout p) (room : spareStart L + k ≤ p)
    (i : Fin (nl L).digitalCount) (j : Fin k) : NoPELayout.digital (nl L) i ≠ spare L room j := by
  apply before_spare
  have hi := (NoPELayout.digital_range (nl L) i).2
  change (NoPELayout.digital (nl L) i).val < 4 * NoPELayout.workStart (nl L) + 17
  unfold NoPELayout.workStart NoPELayout.analogStart
  omega

/-- The caller chooses the two digital record addresses and supplies enough
room beyond the complete return bank. This map only allocates coordinates. -/
def combined {p k : ℕ} (L : Layout p) (room : spareStart L + k ≤ p)
    (records : Bool ↪ Fin (nl L).digitalCount) : Port ⊕ (Bool ⊕ Fin k) ↪ Fin p where
  toFun := Sum.elim (frozenPorts L)
    (Sum.elim (fun b => NoPELayout.digital (nl L) (records b)) (spare L room))
  inj' := by
    rintro (i|i|i) (j|j|j) h
    · exact congrArg Sum.inl ((frozenPorts L).injective h)
    · exact False.elim (port_ne_digital L i (records j) h)
    · exact False.elim (ports_ne_spare L room i j h)
    · exact False.elim (port_ne_digital L j (records i) h.symm)
    · exact congrArg (fun b => Sum.inr (Sum.inl b))
        (records.injective (NoPELayout.digital_injective (nl L) h))
    · exact False.elim (digital_ne_spare L room (records i) j h)
    · exact False.elim (ports_ne_spare L room j i h.symm)
    · exact False.elim (digital_ne_spare L room (records j) i h.symm)
    · exact congrArg (fun t => Sum.inr (Sum.inr t)) ((spare L room).injective h)

theorem ready_iff {p : ℕ} (L : Layout p) (v : Vec p) :
    Initialization.Ready (nl L).base v ↔
      (∀ j : Fin 24, 1 ≤ j.val → j.val ≤ 5 → v (frozenPorts L (.inl j)) = 0) ∧
      v (frozenPorts L (.inl 6)) = v (frozenPorts L (.inl 0)) := by
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨fun j h1 h5 => ha (frozenPorts L (.inl j)) ⟨h1, h5⟩, hb⟩
  · rintro ⟨ha, hb⟩
    refine ⟨?_, hb⟩
    intro i hi
    exact ha ⟨i.val, by omega⟩ hi.1 hi.2

theorem quiet_iff {p : ℕ} (L : Layout p) (v : Vec p) :
    v (SampleSlots.reg (sl L) 9) = 0 ↔ v (frozenPorts L (.inl 9)) = 0 := Iff.rfl

abbrev spareCount := 2 + CallerBank.BankWidth
abbrev CallerIndex := Port ⊕ (Bool ⊕ Fin spareCount)

private def index : CallerBank.Port → CallerIndex
  | .carrier => .inl (.inl 0)
  | .x => .inl (.inr (.inr 0))
  | .y => .inl (.inr (.inr 1))
  | .obsA => .inl (.inl 19)
  | .obsB => .inl (.inl 20)
  | .bits b => .inr (.inl b)
  | .run => .inr (.inr (finSumFinEquiv (.inl (0 : Fin 2))))
  | .retire => .inr (.inr (finSumFinEquiv (.inl (1 : Fin 2))))
  | .pc j => .inl (.inr (.inl j))
  | .bank j => .inr (.inr (finSumFinEquiv (.inr j)))

private def decode : CallerIndex → CallerBank.Port
  | .inl (.inl j) => if j = 19 then .obsA else if j = 20 then .obsB else .carrier
  | .inl (.inr (.inl j)) => .pc j
  | .inl (.inr (.inr j)) => if j = 0 then .x else .y
  | .inr (.inl b) => .bits b
  | .inr (.inr j) =>
    match (finSumFinEquiv.symm j : Fin 2 ⊕ Fin CallerBank.BankWidth) with
    | .inl f => if f = 0 then .run else .retire
    | .inr i => .bank i

private theorem index_left_inverse : Function.LeftInverse decode index := by
  intro j
  cases j <;> simp [index, decode]

def callerLayout {p : ℕ} (L : Layout p) (room : spareStart L + spareCount ≤ p)
    (records : Bool ↪ Fin (nl L).digitalCount) : CallerBank.Layout p :=
  (⟨index, index_left_inverse.injective⟩ : CallerBank.Port ↪ CallerIndex).trans
    (combined L room records)

theorem caller_ports {p : ℕ} (L : Layout p) (room : spareStart L + spareCount ≤ p)
    (records : Bool ↪ Fin (nl L).digitalCount) :
    let b := callerLayout L room records
    b .carrier = h L ∧ b .x = x L ∧ b .y = y L ∧
    b .obsA = obsA L ∧ b .obsB = obsB L ∧
    (∀ j, b (.pc j) = F4ReturnInitPC.pc L j) ∧
    (∀ t, b (.bits t) = NoPELayout.digital (nl L) (records t)) ∧
    b .run = spare L room (finSumFinEquiv (.inl (0 : Fin 2))) ∧
    b .retire = spare L room (finSumFinEquiv (.inl (1 : Fin 2))) ∧
    (∀ j, b (.bank j) = spare L room (finSumFinEquiv (.inr j))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩

theorem caller_ne_low {p : ℕ} (L : Layout p) (room : spareStart L + spareCount ≤ p)
    (records : Bool ↪ Fin (nl L).digitalCount) (i : CallerBank.Port)
    (j : Fin 24) (hj₁ : 1 ≤ j.val) (hj₂ : j.val ≤ 9) :
    callerLayout L room records i ≠ frozenPorts L (.inl j) := by
  change combined L room records (index i) ≠ combined L room records (.inl (.inl j))
  apply (combined L room records).injective.ne
  cases i <;> simp [index, Fin.ext_iff] <;> omega

end Coconut.F4FixedFeedbackSchedule.NativePorts

namespace Coconut.F4RatioReadback

open F4FixedFeedbackSchedule F4RealRatioLoop F4SquareProductGates F4ClippedRatio FiniteCircuit
noncomputable section

private def squareSlots {p : ℕ} (L : RoundLayout p) : SquareLayout p :=
  (⟨![0,3,7,14,15,16], by decide⟩ : Fin 6 ↪ Fin 17).trans L

private def productSlots {p : ℕ} (L : RoundLayout p) : ProductLayout p :=
  (⟨![0,4,8,7,13,9,10,11,12,14,15,16], by decide⟩ : Fin 12 ↪ Fin 17).trans L

/-- Exact value of the saved product, after copying Z and clearing round scratch. -/
theorem product_slot {p : ℕ} (L : RoundLayout p) (ks km : ℕ) (v : Vec p)
    (hc : v (L 0) = 1) (hx : v (L 3) ∈ Set.Icc 0 1) (hy : v (L 4) ∈ Set.Icc 0 1) :
    let x := v (L 3)
    let y := v (L 4)
    Groups.run (f4RoundGroups L ks km) v (L 6) =
      (squareTrace (plusArg x y) km).f - (squareTrace (minusArg x y) km).f := by
  let sq := Groups.run (squareGroups (squareSlots L) ks) v
  let saved := Groups.eval (copyGroup (L 5) (L 7)) sq
  let shifted := Groups.eval (writeGroup (L 8) ((1/2:ℚ) • (basis (L 0) + basis (L 3)))) saved
  let prod := Groups.run (mulGroups (productSlots L) km) shifted
  let committed := Groups.eval (copyGroup (L 6) (L 7)) prod
  have early (i : Fin 17) (h : i.val ≤ 4) : saved (L i) = v (L i) := by
    have ne (j : Fin 17) (hj : 4 < j.val) : L i ≠ L j := by
      rintro he
      have := L.injective he
      omega
    rw [show saved (L i) = sq (L i) from copy_keeps _ _ _ _ (ne 5 (by decide))]
    exact square_run_keeps (squareSlots L) ks v _ (ne 7 (by decide)) (ne 14 (by decide))
      (ne 15 (by decide)) (ne 16 (by decide))
  have h0 : shifted (L 0) = 1 := by
    dsimp only [shifted]
    rw [writeGroup_eval, if_neg (L.injective.ne (by decide)), early 0 (by decide), hc]
  have h4 : shifted (L 4) = v (L 4) := by
    dsimp only [shifted]
    rw [writeGroup_eval, if_neg (L.injective.ne (by decide)), early 4 (by decide)]
  have h8 : shifted (L 8) = (1 + v (L 3))/2 := by
    simp [shifted, writeGroup_eval, early 0 (by decide), early 3 (by decide), hc]
    ring
  have hs : |shifted (L 4)| ≤ 1 := by rw [h4, abs_of_nonneg hy.1]; exact hy.2
  have hv : |shifted (L 8)| ≤ 1 := by rw [h8,abs_le]; constructor <;> linarith [hx.1,hx.2]
  have hp := (mul_twoSquares_spec (productSlots L) km shifted h0 hs hv).2.1
  change prod (L 7) = (squareTrace (|shifted (L 4) + shifted (L 8)|/2) km).f -
    (squareTrace (|shifted (L 4) - shifted (L 8)|/2) km).f at hp
  rw [h4,h8,abs_of_nonneg (show 0 ≤ v (L 4)+(1+v (L 3))/2 by linarith [hy.1,hx.1])] at hp
  dsimp only
  rw [minusArg_eq]
  refine Eq.trans ?_ hp
  simp only [f4RoundGroups, Groups.run_append, Groups.run]
  let erase := (Finset.univ.filter (fun j : Fin 17 => 8 ≤ j.val)).map L
  change dot (if L 6 ∈ erase then (0 : Fin p → ℚ) else basis (L 6)) committed +
    dot (0 : Fin 4 → ℚ) _ = _
  have h : L 6 ∉ erase := by simp [erase]
  rw [if_neg h, dot_basis, dot_zero, add_zero]
  exact copy_writes _ _ _

private theorem clip_agrees (z : ℝ) : clip z = clip01 z := by
  unfold clip01
  rcases le_total z 0 with hz | hz
  · rw [clip_of_nonpos hz, max_eq_left hz, min_eq_right (by norm_num)]
  rw [max_eq_right hz]
  rcases le_total 1 z with h | h
  · rw [clip_of_one_le h, min_eq_left h]
  · rw [clip, relu_of_nonneg hz, relu_of_nonpos (sub_nonpos.mpr h), sub_zero, min_eq_right h]

theorem roundResult_ports {p : ℕ} (L : RoundLayout p) (u : ℕ) (v : Vec p)
    (hc : v (L 0) = 1) (hx : v (L 3) ∈ Set.Icc 0 1) (hy : v (L 4) ∈ Set.Icc 0 1) :
    (realRound L u v (L 3), realRound L u v (L 4)) = roundResult u (v (L 3)) (v (L 4)) := by
  obtain ⟨ex, ey, _⟩ := realRound_spec L u v hc hx hy
  have hS := (f4_round_spec L (squarePrecision u) (productPrecision u) v hc hx hy).2.2.2.1
  rw [ex, ey, hS, product_slot L _ _ _ hc hx hy]
  simp only [roundResult, clip_agrees]

private theorem loop_succ {p : ℕ} (L : RoundLayout p) (u j : ℕ) (v : Vec p) :
    realLoop L u (j+1) v = realLoop L u j (realRound L u v) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (realRound L u) ih

theorem repeatedResult_ports {p : ℕ} (L : RoundLayout p) (u j : ℕ) (v : Vec p)
    (hc : v (L 0) = 1) (hx : v (L 3) ∈ Set.Icc 0 1) (hy : v (L 4) ∈ Set.Icc 0 1) :
    (realLoop L u j v (L 3), realLoop L u j v (L 4)) = repeatedResult u j (v (L 3)) (v (L 4)) := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    obtain ⟨_, _, keep, _, hx', hy', _⟩ := realRound_spec L u v hc hx hy
    have eq := roundResult_ports L u v hc hx hy
    rw [loop_succ, ih _ ((keep 0 (by decide)).trans hc) hx' hy', repeatedResult,
      ← eq]

/-- The actual dyadic reciprocal truncation is in range, including the
direct single-sample branch. -/
theorem truncatedStart_bounds (n u : ℕ) (hn : 0 < n) (A : ℝ) (hA : A ∈ Set.Icc 0 1) :
    truncatedStart n u A ∈ Set.Icc 0 1 ∧ |truncatedStart n u A - A/n| ≤ dyadic u := by
  by_cases he : n = 1
  · subst n
    simpa [truncatedStart, dyadic] using
      (show A ∈ Set.Icc (0:ℝ) 1 ∧ 0 ≤ 1/(2:ℝ)^u from ⟨hA, by positivity⟩)
  let q := 2^u / n
  let r := 2^u % n
  let g := (2:ℝ)^u
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hg : 0 < g := by dsimp [g]; positivity
  have hdiv : (q:ℝ) * n + r = g := by
    dsimp only [q,r,g]
    exact_mod_cast Nat.div_add_mod' (2^u) n
  have hr : (r:ℝ) < n := by exact_mod_cast Nat.mod_lt (2^u) hn
  have hq : (q:ℝ)/g ≤ 1/(n:ℝ) := by
    rw [div_le_div_iff₀ hg hn']
    linarith only [hdiv,Nat.cast_nonneg (α:=ℝ) r]
  have rem : 1/(n:ℝ) - (q:ℝ)/g ≤ 1/g := by
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hn' hg]
    nlinarith only [hdiv,hr.le]
  rw [truncatedStart, if_neg he]
  change A*((q:ℝ)/g) ∈ Set.Icc 0 1 ∧ |A*((q:ℝ)/g)-A/n| ≤ 1/g
  refine ⟨⟨mul_nonneg hA.1 (div_nonneg (Nat.cast_nonneg q) hg.le), ?_⟩, ?_⟩
  · simpa only [one_mul] using mul_le_mul hA.2 (hq.trans (div_le_self zero_le_one hn1))
      (div_nonneg (Nat.cast_nonneg q) hg.le) zero_le_one
  · rw [show A*((q:ℝ)/g)-A/n = -(A*(1/(n:ℝ)-(q:ℝ)/g)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg hA.1 (sub_nonneg.mpr hq))]
    simpa only [one_mul] using mul_le_mul hA.2 rem (sub_nonneg.mpr hq) zero_le_one

/-- The scheduler's normalized result for the actual real saved readings and
paper-authorized truncated reciprocal, including the direct n=1 branch. -/
theorem repeatedResult_ratio (n b t : ℕ) (A B : ℝ) (hn : 0 < n)
    (hA : A ∈ Set.Icc 0 1) (hB : B ∈ Set.Icc 0 1) (hAnchor : dyadic b ≤ B)
    (hTarget : A/((n:ℝ)*B) ∈ Set.Icc 0 (1/2)) :
    let u := workBits n b t
    let y := (repeatedResult u (rounds b t) (1-B) (truncatedStart n u A)).2
    y ∈ Set.Icc 0 1 ∧ |y - A/((n:ℝ)*B)| < dyadic t := by
  intro u y
  let L := Function.Embedding.refl (Fin 17)
  let v : Vec 17 := fun i => if i=0 then 1 else if i=3 then 1-B
    else if i=4 then truncatedStart n u A else 0
  have h0 : v (L 0) = 1 := rfl
  have hx : v (L 3) = 1-B := rfl
  have hy : v (L 4) = truncatedStart n u A := rfl
  have hclean (i : Fin 17) (h : 5 ≤ i.val) : v (L i) = 0 := by
    have neq (j : Fin 17) (hj : j.val < 5) : i ≠ j := by intro he; subst j; omega
    simp [v,L,neq 0 (by decide),neq 3 (by decide),neq 4 (by decide)]
  have hxb : v (L 3) ∈ Set.Icc 0 1 := hx ▸ (show 1-B ∈ Set.Icc 0 1 from
    ⟨sub_nonneg.mpr hB.2, sub_le_self 1 hB.1⟩)
  obtain ⟨hyb, herr⟩ := truncatedStart_bounds n u hn A hA
  have hBn : 0 < B := lt_of_lt_of_le (by unfold dyadic; positivity) hAnchor
  have hxerr : |v (L 3) - exactX B 0| ≤ dyadic u := by simp only [hx,exactX_zero,sub_self,abs_zero]; unfold dyadic; positivity
  have hyerr : |v (L 4) - exactY B (A/((n:ℝ)*B)) 0| ≤ dyadic u := by
    rw [hy, exactY_zero n A B hn hBn]
    exact herr
  obtain ⟨_, _, _, hfinal, _, herror⟩ := realLoop_spec L u v B _ hB hTarget h0 hxb hyb hclean
    hxerr hyerr (rounds b t)
  have hout : realLoop L u (rounds b t) v (L 4) = y :=
    congrArg Prod.snd (repeatedResult_ports L u (rounds b t) v h0 hxb hyb)
  exact ⟨hout ▸ hfinal, hout ▸ finish_error n b t hB hAnchor hTarget herror⟩

/-- The ordinary readback sees the covered F.4 result at the same physical
carrier as the preserved caller registers. -/
theorem joined_y_ratio {p : ℕ} (n b t : ℕ) (A B : ℝ) (hn : 0 < n)
    (hA : A ∈ Set.Icc 0 1) (hB : B ∈ Set.Icc 0 1) (hAnchor : dyadic b ≤ B)
    (hTarget : A/((n:ℝ)*B) ∈ Set.Icc 0 (1/2)) (kept : Vec p) {a : ℝ} (ha : 0 < a) :
    let u := workBits n b t
    let m := rounds b t
    let z := a • pair (Joined.running u m kept (Joined.outputState u m (1-B) (truncatedStart n u A)))
    let y := Joined.readArithmetic z (.reg .y)
    y ∈ Set.Icc 0 1 ∧ |y - A/((n:ℝ)*B)| < dyadic t := by
  dsimp only
  rw [(Joined.ordinary_readback _ _ _ _ kept ha).2.2.1]
  exact repeatedResult_ratio n b t A B hn hA hB hAnchor hTarget

end
end Coconut.F4RatioReadback

namespace Coconut.F4FixedFeedbackSchedule.CallerProgram

open FiniteCircuit F4SquareProductGates
open CallerBank
noncomputable section

abbrev Neurons (p : ℕ) := Joined.neurons 0 + 1 + SelectGroup.neurons p 0 0

private def widen {p r : ℕ} (h : r ≤ Neurons p) (g : Groups.Group p r) :
    Groups.Group p (Neurons p) :=
  extendGroup (Function.Embedding.refl _) ⟨Fin.castLE h, Fin.castLE_injective h⟩ g

private theorem widen_eval {p r : ℕ} (h : r ≤ Neurons p) (g : Groups.Group p r) (v : Vec p) :
    Groups.eval (widen h g) v = Groups.eval g v := by
  funext i
  exact extendGroup_reads (Function.Embedding.refl _)
    ⟨Fin.castLE h, Fin.castLE_injective h⟩ g v i

private theorem widen_run {p r : ℕ} (h : r ≤ Neurons p) (gs : List (Groups.Group p r)) (v : Vec p) :
    Groups.run (gs.map (widen h)) v = Groups.run gs v := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih => simp [Groups.run, widen_eval, ih]

def commit {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) :=
  let a := NativeLayerPlan.idle p 0
  let b := returnGroup (r := 0) L next
  SelectGroup.select a b (L .carrier) (L .retire) (SelectGroup.boxBudget a b R)

/-- A single pass advances the bank, tests it, then conditionally writes
the caller's registers. No instruction or layer count depends on u or L. -/
def program {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) :
    List (Groups.Group p (Neurons p)) :=
  (arithmeticGroups L).map (widen (by unfold Neurons; omega)) ++
    [widen (by unfold Neurons; omega) (retirementGroup L),
     widen (by unfold Neurons; omega) (commit L next R)]

theorem program_length {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) :
    (program L next R).length = 16 := by
  simp only [program, List.length_append, List.length_map, arithmeticGroups,
    extendGroups, List.length_cons, List.length_nil]
  rfl

theorem program_eval {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) (v : Vec p) :
    Groups.run (program L next R) v =
      Groups.eval (commit L next R)
        (Groups.eval (retirementGroup L) (Groups.run (arithmeticGroups L) v)) := by
  simp [program, Groups.run_append, Groups.run, widen_eval, widen_run]

theorem commit_off {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) (hR : 0 ≤ R) (v : Vec p)
    (hbox : ScaleBounds.Bounded (R : ℝ) v)
    (hc : v (L .carrier) = 1) (ht : v (L .retire) = 0) :
    Groups.eval (commit L next R) v = v := by
  rw [commit, SelectGroup.select_off_box _ _ _ _ _ hR _ hbox hc ht, NativeLayerPlan.idle_eval]

theorem commit_on {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) (hR : 0 ≤ R) (v : Vec p)
    (hbox : ScaleBounds.Bounded (R : ℝ) v)
    (hc : v (L .carrier) = 1) (ht : v (L .retire) = 1) :
    Groups.eval (commit L next R) v = Groups.eval (returnGroup (r := 0) L next) v := by
  exact SelectGroup.select_on_box _ _ _ _ _ hR _ hbox hc ht

def tested {p : ℕ} (L : Layout p) (v : Vec p) (j : ℕ) : Vec p :=
  Groups.eval (retirementGroup L) (((Groups.run (arithmeticGroups L))^[j]) v)

private theorem body_after {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) (v : Vec p) (j : ℕ) :
    Groups.run (program L next R) (((Groups.run (arithmeticGroups L))^[j]) v) =
      Groups.eval (commit L next R) (tested L v (j+1)) :=
  (program_eval L next R _).trans
    (congrArg (fun z => Groups.eval (commit L next R) (Groups.eval (retirementGroup L) z))
      (Function.iterate_succ_apply' (Groups.run (arithmeticGroups L)) j v).symm)

private theorem tested_keeps {p : ℕ} (L : Layout p) (v : Vec p) (j : ℕ) (i : Fin p)
    (hi : i ≠ L .retire) : tested L v j i = ((Groups.run (arithmeticGroups L))^[j]) v i := by
  rw [tested, retirement_eval, if_neg hi]

set_option backward.isDefEq.respectTransparency false in
private theorem tested_carrier {p : ℕ} (L : Layout p) (v : Vec p) (j : ℕ) :
    tested L v j (L .carrier) = v (L .carrier) := by
  rw [tested_keeps _ _ _ _ (by simp [L.injective.eq_iff])]
  apply arithmetic_preserves
  simp [bank, L.injective.eq_iff]

set_option backward.isDefEq.respectTransparency false in
private theorem test_bank {p : ℕ} (L : Layout p) (v : Vec p) (j : ℕ) :
    (fun i => tested L v j (bank L i)) = (fun i => ((Groups.run (arithmeticGroups L))^[j]) v (bank L i)) := by
  funext i
  apply tested_keeps
  simp [bank, L.injective.eq_iff]

set_option backward.isDefEq.respectTransparency false in
theorem run_before_commit {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) (hR : 0 ≤ R)
    (v : Vec p) (u rounds : ℕ) (hx : v (L .x) ∈ Set.Icc 0 1) (hy : v (L .y) ∈ Set.Icc 0 1)
    (hc : v (L .carrier) = 1) (ht : v (L .retire) = 0)
    (hinit : (fun i => v (bank L i)) = Joined.start u rounds (v (L .x)) (v (L .y)) noneKept)
    (hbox : ∀ i, 0 < i → i < Joined.totalPasses u rounds → ScaleBounds.Bounded (R : ℝ) (tested L v i))
    (j : ℕ) (hj : j < Joined.totalPasses u rounds) :
    ((Groups.run (program L next R))^[j]) v = ((Groups.run (arithmeticGroups L))^[j]) v := by
  induction j with
  | zero => simp only [Function.iterate_zero_apply]
  | succ j ih =>
    refine (Function.iterate_succ_apply' (Groups.run (program L next R)) j v).trans ?_
    refine (congrArg (Groups.run (program L next R)) (ih (by omega))).trans ?_
    refine (body_after L next R v j).trans ?_
    have htj : tested L v (j+1) (L .retire) = 0 := by
      exact (retirement_clock L v u rounds (j+1) hx hy hinit hj.le).trans
        (if_neg (ne_of_lt hj))
    refine (commit_off L next R hR _ (hbox _ (Nat.succ_pos _) hj)
      ((tested_carrier L v _).trans hc) htj).trans ?_
    funext i
    by_cases hi : i = L .retire
    · subst i
      rw [htj, arithmetic_preserves L v (L .retire) (j+1) (by simp [bank, L.injective.eq_iff]), ht]
    · exact tested_keeps L v _ i hi

theorem run_commit {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) (hR : 0 ≤ R)
    (v : Vec p) (u rounds : ℕ) (hx : v (L .x) ∈ Set.Icc 0 1) (hy : v (L .y) ∈ Set.Icc 0 1)
    (hc : v (L .carrier) = 1) (ht : v (L .retire) = 0)
    (hinit : (fun i => v (bank L i)) = Joined.start u rounds (v (L .x)) (v (L .y)) noneKept)
    (hbox : ∀ i, 0 < i → i ≤ Joined.totalPasses u rounds → ScaleBounds.Bounded (R : ℝ) (tested L v i)) :
    ((Groups.run (program L next R))^[Joined.totalPasses u rounds]) v =
      Groups.eval (returnGroup (r := 0) L next) (tested L v (Joined.totalPasses u rounds)) := by
  let k := Joined.totalPasses u rounds
  have hk : 0 < k := by dsimp [k, Joined.totalPasses]; omega
  have hs : k - 1 + 1 = k := by omega
  have hpre := run_before_commit L next R hR v u rounds hx hy hc ht hinit
    (fun i hp hlt => hbox i hp hlt.le) (k-1) (by omega)
  have hlast : ((Groups.run (program L next R))^[k-1+1]) v =
      Groups.eval (commit L next R) (tested L v (k-1+1)) := by
    exact (Function.iterate_succ_apply' (Groups.run (program L next R)) (k-1) v).trans
      ((congrArg (Groups.run (program L next R)) hpre).trans (body_after L next R v (k-1)))
  rw [hs] at hlast
  change ((Groups.run (program L next R))^[k]) v = _
  exact hlast.trans (commit_on L next R hR _ (hbox k hk le_rfl) ((tested_carrier L v k).trans hc)
    ((retirement_clock L v u rounds k hx hy hinit le_rfl).trans (if_pos rfl)))

set_option backward.isDefEq.respectTransparency false in
theorem run_reads {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) (hR : 0 ≤ R)
    (v : Vec p) (u rounds : ℕ) (hx : v (L .x) ∈ Set.Icc 0 1) (hy : v (L .y) ∈ Set.Icc 0 1)
    (hc : v (L .carrier) = 1) (ht : v (L .retire) = 0)
    (hinit : (fun i => v (bank L i)) = Joined.start u rounds (v (L .x)) (v (L .y)) noneKept)
    (hbox : ∀ i, 0 < i → i ≤ Joined.totalPasses u rounds → ScaleBounds.Bounded (R : ℝ) (tested L v i)) :
    let out := ((Groups.run (program L next R))^[Joined.totalPasses u rounds]) v
    let expected := repeatedResult u rounds (v (L .x)) (v (L .y))
    out (L .x) = expected.1 ∧ out (L .y) = expected.2 ∧
      out (L .run) = 0 ∧ out (L .retire) = 0 ∧ (∀ q, out (L (.pc q)) = if q = next then 1 else 0) ∧
      out (L .carrier) = 1 ∧ out (L .obsA) = v (L .obsA) ∧ out (L .obsB) = v (L .obsB) := by
  let j := Joined.totalPasses u rounds
  let w := tested L v j
  have hbank : (fun i => w (bank L i)) =
      Joined.running u rounds noneKept (Joined.outputState u rounds (v (L .x)) (v (L .y))) := by
    dsimp only [w]
    rw [test_bank, arithmetic_restrict, hinit]
    exact Joined.run_groups u rounds _ _ hx hy noneKept
  dsimp only
  rw [run_commit L next R hR v u rounds hx hy hc ht hinit hbox]
  obtain ⟨ox, oy, orm, ot, opc⟩ := return_from_joined (r := 0) L next w _ _ _ _ hbank
  obtain ⟨oa, ob, _⟩ := return_keeps_record (r := 0) L next w
  have port_keeps (b : Port) (hr : b ≠ .retire) (hb : ∀ i, Port.bank i ≠ b) :
      w (L b) = v (L b) := by
    dsimp only [w]
    rw [tested_keeps L v j (L b) (by simpa [L.injective.eq_iff] using hr)]
    exact arithmetic_preserves L v _ j (by simpa [bank, L.injective.eq_iff] using hb)
  have hcarrier : w (L .carrier) = 1 := (tested_carrier L v j).trans hc
  have oc : Groups.eval (returnGroup (r := 0) L next) w (L .carrier) = w (L .carrier) := by
    apply return_keeps <;> simp [bank, L.injective.eq_iff]
  refine ⟨ox, oy, orm, ot, ?_, oc.trans hcarrier, oa.trans ?_, ob.trans ?_⟩
  · intro q
    rw [opc, hcarrier]
  · exact port_keeps .obsA (by decide) (by simp)
  · exact port_keeps .obsB (by decide) (by simp)

end

end Coconut.F4FixedFeedbackSchedule.CallerProgram

namespace Coconut.F4FixedFeedbackSchedule.CallerInstall

open FiniteCircuit F4SquareProductGates CallerBank
noncomputable section

/-- One affine update installs the current caller data and consumes its arm bit. -/
def copyGroup {p : ℕ} (L : Layout p) : Groups.Group p 0 where
  A i := if i = L .retire then 0 else (enterGroup (r := 0) L).A i
  C := 0
  D := 0

theorem copy_eval {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) :
    Groups.eval (copyGroup L) v i = if i = L .retire then 0
      else Groups.eval (enterGroup (r := 0) L) v i := by
  change dot (if i = L .retire then 0 else (enterGroup (r := 0) L).A i) v +
    dot (0 : Fin 0 → ℚ) _ = if _ then 0 else dot _ v + dot (0 : Fin 0 → ℚ) _
  simp only [dot_zero, add_zero]
  split <;> simp_all only [dot_zero]

@[simp] theorem copy_clears {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.eval (copyGroup L) v (L .retire) = 0 := by simp [copy_eval]

theorem copy_keeps {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p)
    (ht : i ≠ L .retire) (hb : ∀ j, bank L j ≠ i) : Groups.eval (copyGroup L) v i = v i := by
  rw [copy_eval, if_neg ht, enterGroup_keeps _ _ _ hb]

set_option backward.isDefEq.respectTransparency false in
theorem copy_port {p : ℕ} (L : Layout p) (v : Vec p) (q : Port)
    (hr : q ≠ .retire) (hb : ∀ j, Port.bank j ≠ q) : Groups.eval (copyGroup L) v (L q) = v (L q) :=
  copy_keeps L v _ (by simpa [L.injective.eq_iff] using hr)
    (by simpa [bank, L.injective.eq_iff] using hb)

set_option backward.isDefEq.respectTransparency false in
theorem copy_reads {p : ℕ} (L : Layout p) (v : Vec p) (u rounds : ℕ)
    (hc : v (L .carrier) = 1)
    (hu : v (L (.bits false)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary u))
    (hl : v (L (.bits true)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary rounds)) :
    (fun i => Groups.eval (copyGroup L) v (bank L i)) =
      Joined.start u rounds (v (L .x)) (v (L .y)) noneKept := by
  rw [← enter_reads (r := 0) L v u rounds hc hu hl]
  funext i
  rw [copy_eval, if_neg (by simp [bank, L.injective.eq_iff])]

theorem copied_start {p : ℕ} (L : Layout p) (v : Vec p) (u rounds : ℕ)
    (hc : v (L .carrier) = 1)
    (hu : v (L (.bits false)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary u))
    (hl : v (L (.bits true)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary rounds)) :
    let w := Groups.eval (copyGroup L) v
    (fun i => w (bank L i)) = Joined.start u rounds (w (L .x)) (w (L .y)) noneKept := by
  dsimp only
  rw [copy_port L v .x (by decide) (by simp), copy_port L v .y (by decide) (by simp)]
  exact copy_reads L v u rounds hc hu hl

def guarded {p : ℕ} (L : Layout p) (R : ℚ) :=
  let old := NativeLayerPlan.idle p 0
  let new := copyGroup L
  SelectGroup.select old new (L .carrier) (L .retire) (SelectGroup.boxBudget old new R)

theorem guarded_off {p : ℕ} (L : Layout p) (R : ℚ) (hR : 0 ≤ R) (v : Vec p)
    (hv : ScaleBounds.Bounded (R : ℝ) v) (hc : v (L .carrier) = 1) (ht : v (L .retire) = 0) :
    Groups.eval (guarded L R) v = v := by
  rw [guarded, SelectGroup.select_off_box _ _ _ _ _ hR _ hv hc ht, NativeLayerPlan.idle_eval]

theorem guarded_on {p : ℕ} (L : Layout p) (R : ℚ) (v : Vec p)
    (hc : v (L .carrier) = 1) (ht : v (L .retire) = 1) :
    Groups.eval (guarded L R) v = Groups.eval (copyGroup L) v :=
  SelectGroup.select_on _ _ _ _ _ _ hc ht (fun j => j.elim0)

def installGroup {p : ℕ} (L : Layout p) (R : ℚ) : Groups.Group p (CallerProgram.Neurons p) :=
  let h : SelectGroup.neurons p 0 0 ≤ CallerProgram.Neurons p := by unfold CallerProgram.Neurons; omega
  extendGroup (Function.Embedding.refl _) ⟨Fin.castLE h, Fin.castLE_injective h⟩ (guarded L R)

theorem install_eval {p : ℕ} (L : Layout p) (R : ℚ) (v : Vec p) :
    Groups.eval (installGroup L R) v = Groups.eval (guarded L R) v := by
  have h : SelectGroup.neurons p 0 0 ≤ CallerProgram.Neurons p := by unfold CallerProgram.Neurons; omega
  funext i
  exact extendGroup_reads (Function.Embedding.refl _)
    ⟨Fin.castLE h, Fin.castLE_injective h⟩ (guarded L R) v i

/-- Each pass executes one fixed installation site before the ordinary caller body. -/
def program {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) :=
  installGroup L R :: CallerProgram.program L next R

theorem program_length {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) :
    (program L next R).length = 17 := by simp [program, CallerProgram.program_length]

theorem program_fits {p : ℕ} (L : ReturnSlots.Layout p) (F : Layout p) (θ : ℚ)
    (next : Fin 15) (R : ℚ) : (program F next R).length ≤ (NativeLayerPlan.original L θ next).length := by
  rw [program_length]
  have hw := (ReadySlots.bounds (ReturnSlots.rl L)).2.2.2.2
  change NoPELayout.analogStart (ReturnSlots.nl L) + 40 ≤ ReturnSlots.width L at hw
  have hd := NativeLayerPlan.original_depth L θ next
  omega

private theorem pass_cons {p r : ℕ} (g : Groups.Group p r) (gs : List (Groups.Group p r))
    (v w : Vec p) (h : Groups.eval g v = w) : Groups.run (g :: gs) v = Groups.run gs w := by
  rw [Groups.run, h]

theorem pass_armed {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) (v : Vec p)
    (hc : v (L .carrier) = 1) (ht : v (L .retire) = 1) :
    Groups.run (program L next R) v =
      Groups.run (CallerProgram.program L next R) (Groups.eval (copyGroup L) v) := by
  unfold program
  exact pass_cons _ _ _ _ ((install_eval L R v).trans (guarded_on L R v hc ht))

theorem pass_disarmed {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) (hR : 0 ≤ R) (v : Vec p)
    (hv : ScaleBounds.Bounded (R : ℝ) v) (hc : v (L .carrier) = 1) (ht : v (L .retire) = 0) :
    Groups.run (program L next R) v = Groups.run (CallerProgram.program L next R) v := by
  unfold program
  exact pass_cons _ _ _ _ ((install_eval L R v).trans (guarded_off L R hR v hv hc ht))

private theorem iterate_armed {α : Type*} (f g : α → α) (v w : α) (n : ℕ) (hn : 0 < n)
    (first : f v = g w) (later : ∀ j, 0 < j → j < n → f (g^[j] w) = g (g^[j] w)) :
    f^[n] v = g^[n] w := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa only [Function.iterate_one] using! first
    | succ k =>
      rw [Function.iterate_succ_apply' f (k+1) v, Function.iterate_succ_apply' g (k+1) w,
        ih (Nat.succ_pos _) (fun j hp hj => later j hp (by omega))]
      exact later (k+1) (Nat.succ_pos _) (Nat.lt_succ_self _)

set_option backward.isDefEq.respectTransparency false in
/-- The first pass installs the bank and already executes the first arithmetic step.
All later passes up to the return use the very same body; the retirement clock
and selector bounds of that body suffice to prove installation stays disabled. -/
theorem run_eq {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) (hR : 0 ≤ R)
    (v : Vec p) (u rounds : ℕ) (hx : v (L .x) ∈ Set.Icc 0 1) (hy : v (L .y) ∈ Set.Icc 0 1)
    (hc : v (L .carrier) = 1) (ht : v (L .retire) = 1)
    (hu : v (L (.bits false)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary u))
    (hl : v (L (.bits true)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary rounds))
    (hbox : ∀ i, 0 < i → i ≤ Joined.totalPasses u rounds → ScaleBounds.Bounded (R : ℝ)
      (CallerProgram.tested L (Groups.eval (copyGroup L) v) i))
    (n : ℕ) (hn : 0 < n) (hn' : n ≤ Joined.totalPasses u rounds) :
    ((Groups.run (program L next R))^[n]) v =
      ((Groups.run (CallerProgram.program L next R))^[n]) (Groups.eval (copyGroup L) v) := by
  let w := Groups.eval (copyGroup L) v
  have hxc : w (L .x) = v (L .x) := copy_port L v .x (by decide) (by simp)
  have hyc : w (L .y) = v (L .y) := copy_port L v .y (by decide) (by simp)
  have hcc : w (L .carrier) = 1 := (copy_port L v .carrier (by decide) (by simp)).trans hc
  have hwx : w (L .x) ∈ Set.Icc 0 1 := by simpa only [hxc] using hx
  have hwy : w (L .y) ∈ Set.Icc 0 1 := by simpa only [hyc] using hy
  have hwi : (fun i => w (bank L i)) = Joined.start u rounds (w (L .x)) (w (L .y)) noneKept := by
    exact copied_start L v u rounds hc hu hl
  have hwz : w (L .retire) = 0 := copy_clears _ _
  apply iterate_armed (Groups.run (program L next R)) (Groups.run (CallerProgram.program L next R))
    v w n hn (pass_armed L next R v hc ht)
  intro j hjpos hjn
  have hj := hjn.trans_le hn'
  have hpre := CallerProgram.run_before_commit L next R hR w u rounds hwx hwy hcc hwz hwi
    (fun i hp hi => hbox i hp hi.le) j hj
  let a := ((Groups.run (arithmeticGroups L))^[j]) w
  have ac : a (L .carrier) = 1 := (arithmetic_preserves L w _ j (by simp [bank, L.injective.eq_iff])).trans hcc
  have az : a (L .retire) = 0 := (arithmetic_preserves L w _ j (by simp [bank, L.injective.eq_iff])).trans hwz
  have testzero : CallerProgram.tested L w j (L .retire) = 0 := by
    exact (retirement_clock L w u rounds j hwx hwy hwi hj.le).trans (if_neg (ne_of_lt hj))
  have measured : CallerProgram.tested L w j = a := by
    funext i
    by_cases hi : i = L .retire
    · subst i; exact testzero.trans az.symm
    · exact (retirement_eval L a i).trans (if_neg hi)
  have hbound : ScaleBounds.Bounded (R : ℝ) a := measured ▸ hbox j hjpos hj.le
  exact (congrArg (Groups.run (program L next R)) hpre).trans
    ((pass_disarmed L next R hR a hbound ac az).trans
      (congrArg (Groups.run (CallerProgram.program L next R)) hpre).symm)

theorem run_reads {p : ℕ} (L : Layout p) (next : Fin 15) (R : ℚ) (hR : 0 ≤ R)
    (v : Vec p) (u rounds : ℕ) (hx : v (L .x) ∈ Set.Icc 0 1) (hy : v (L .y) ∈ Set.Icc 0 1)
    (hc : v (L .carrier) = 1) (ht : v (L .retire) = 1)
    (hu : v (L (.bits false)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary u))
    (hl : v (L (.bits true)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary rounds))
    (hbox : ∀ i, 0 < i → i ≤ Joined.totalPasses u rounds → ScaleBounds.Bounded (R : ℝ)
      (CallerProgram.tested L (Groups.eval (copyGroup L) v) i)) :
    let out := ((Groups.run (program L next R))^[Joined.totalPasses u rounds]) v
    let expected := repeatedResult u rounds (v (L .x)) (v (L .y))
    out (L .x) = expected.1 ∧ out (L .y) = expected.2 ∧ out (L .run) = 0 ∧ out (L .retire) = 0 ∧
      (∀ q, out (L (.pc q)) = if q = next then 1 else 0) ∧ out (L .carrier) = 1 ∧
      out (L .obsA) = v (L .obsA) ∧ out (L .obsB) = v (L .obsB) := by
  let w := Groups.eval (copyGroup L) v
  have hxc : w (L .x) = v (L .x) := copy_port L v .x (by decide) (by simp)
  have hyc : w (L .y) = v (L .y) := copy_port L v .y (by decide) (by simp)
  have hcc : w (L .carrier) = 1 := (copy_port L v .carrier (by decide) (by simp)).trans hc
  have hoa : w (L .obsA) = v (L .obsA) := copy_port L v .obsA (by decide) (by simp)
  have hob : w (L .obsB) = v (L .obsB) := copy_port L v .obsB (by decide) (by simp)
  have hout := CallerProgram.run_reads L next R hR w u rounds (hxc ▸ hx) (hyc ▸ hy) hcc
    (copy_clears L v) (copied_start L v u rounds hc hu hl) hbox
  dsimp only at hout ⊢
  rw [run_eq L next R hR v u rounds hx hy hc ht hu hl hbox _ (by unfold Joined.totalPasses; omega) le_rfl]
  simpa only [hxc, hyc, hoa, hob] using hout

end

end Coconut.F4FixedFeedbackSchedule.CallerInstall

namespace Coconut.F4FixedFeedbackSchedule.PhysicalCaller

open FiniteCircuit CausalNetwork
open CallerBank
noncomputable section

/-- The untouched initialization branch and the committing arithmetic branch
carry their own fixed successor addresses. -/
def network {p : ℕ} (L : ReturnSlots.Layout p) (F : Layout p)
    (eps K scalar θ : ℚ) (initNext next : Fin 15) (he : 0 < eps) (inner outer : ℚ) :=
  NativeLayerPlan.network L eps K scalar θ initNext he
    (CallerInstall.program F next inner) (F .carrier) (F .run) outer

private theorem fits {p : ℕ} (L : ReturnSlots.Layout p) (F : Layout p)
    (θ : ℚ) (initNext next : Fin 15) (inner : ℚ) :
    (CallerInstall.program F next inner).length ≤ (NativeLayerPlan.original L θ initNext).length := by
  have h := CallerInstall.program_fits L F θ initNext inner
  rw [CallerInstall.program_length] at h ⊢
  exact h

theorem network_depth {p : ℕ} (L : ReturnSlots.Layout p) (F : Layout p)
    (eps K scalar θ : ℚ) (initNext next : Fin 15) (he : 0 < eps) (inner outer : ℚ) :
    (network L F eps K scalar θ initNext next he inner outer).length =
      (F4ReturnInitPC.compiledNetwork L eps K scalar θ initNext he).length :=
  NativeLayerPlan.depth_eq L eps K scalar θ initNext he _ _ _ outer
    (fits L F θ initNext next inner)

theorem network_cache {p t : ℕ} (L : ReturnSlots.Layout p) (F : Layout p)
    (eps K scalar θ : ℚ) (initNext next : Fin 15) (he : 0 < eps) (inner outer : ℚ)
    (initial : FeedbackPrefix.State (network L F eps K scalar θ initNext next he inner outer) t)
    (k : ℕ) :
    let bs := network L F eps K scalar θ initNext next he inner outer
    ∀ (i : Fin bs.length) (h : Fin 2),
      (∀ j : Fin t, cacheAt bs (Prefill.continueRun bs initial k).caches i h (j.castAdd k) =
        cacheAt bs initial.caches i h j) ∧
      cacheAt bs (Prefill.continueRun bs initial (k+1)).caches i h (Fin.last (t+k)) =
        bornKV (layerHead bs i h) (passInput bs
          (Prefill.continueRun bs initial k).caches (Prefill.continueRun bs initial k).hidden i) :=
  NativeLayerPlan.caller_run_cache L eps K scalar θ initNext he _ _ _ outer initial k

def read {p : ℕ} (F : Layout p) (h : Phys p) (b : Port) : ℝ :=
  h (.inl (F b)) / h (.inl (F .carrier))

theorem read_scaled {p : ℕ} (F : Layout p) (v : Vec p) (hc : v (F .carrier) = 1)
    {a : ℝ} (ha : 0 < a) (b : Port) : read F (a • pair v) b = v (F b) := by
  simp only [read, Pi.smul_apply, smul_eq_mul, pair_inl, hc, mul_one]
  exact mul_div_cancel_left₀ (v (F b)) ha.ne'

/-- Conditions at the starts and internal layers of the armed orbit.
They involve the actual native reader guards and an explicit rational
matrix budget. The state entering native execution is supplied once. -/
def Domain {p : ℕ} (L : ReturnSlots.Layout p) (F : Layout p) (θ : ℚ)
    (initNext next : Fin 15) (inner outer : ℚ) (v : Vec p) (k : ℕ) : Prop :=
  ∀ j < k, let z := (Groups.run (CallerInstall.program F next inner))^[j] v
    Initialization.Ready (ReturnSlots.sl L).base.base z ∧
    z (SampleSlots.reg (ReturnSlots.sl L) 9) = 0 ∧
    NativeLayerPlan.Along (NativeLayerPlan.port (F .carrier) (F .run) outer 1)
      (NativeLayerPlan.padded (NativeLayerPlan.original L θ initNext).length
        (CallerInstall.program F next inner)) z

set_option backward.isDefEq.respectTransparency false in
/-- For the native port map, the arithmetic bank never changes the
low coordinates on which the BOS and EOS queries depend. -/
theorem native_quiet_prefix {p : ℕ} (L : ReturnSlots.Layout p)
    (room : NativePorts.spareStart L + NativePorts.spareCount ≤ p)
    (records : Bool ↪ Fin (ReturnSlots.nl L).digitalCount) (v : Vec p)
    (ready : Initialization.Ready (ReturnSlots.sl L).base.base v)
    (quiet : v (SampleSlots.reg (ReturnSlots.sl L) 9) = 0) (j : ℕ) :
    let F := NativePorts.callerLayout L room records
    let z := (Groups.run (arithmeticGroups F))^[j] v
    Initialization.Ready (ReturnSlots.sl L).base.base z ∧
      z (SampleSlots.reg (ReturnSlots.sl L) 9) = 0 := by
  intro F z
  have keep (i : Fin 24) (hi : 1 ≤ i.val) (hi' : i.val ≤ 9) :
      z (NativePorts.frozenPorts L (.inl i)) = v (NativePorts.frozenPorts L (.inl i)) := by
    apply arithmetic_preserves
    intro k
    exact NativePorts.caller_ne_low L room records (.bank k) i hi hi'
  have carrier : z (F .carrier) = v (F .carrier) := by
    apply arithmetic_preserves
    simp [bank, F.injective.eq_iff]
  have h0 : F .carrier = NativePorts.frozenPorts L (.inl 0) := rfl
  rw [h0] at carrier
  have ready' := (NativePorts.ready_iff L v).mp ready
  refine ⟨(NativePorts.ready_iff L z).mpr ⟨?_, ?_⟩, ?_⟩
  · intro i hi h5
    exact (keep i hi (by omega)).trans (ready'.1 i hi h5)
  · rw [keep 6 (by decide) (by decide), ready'.2, carrier]
  · exact (NativePorts.quiet_iff L z).mpr
      ((keep 9 (by decide) (by decide)).trans ((NativePorts.quiet_iff L v).mp quiet))

/-- From an armed call on the active native network, use the actual
hidden and cache at each subsequent pass, including the commitment pass.
The two words are consumed on the tape layout and need no host loop. -/
theorem run_ratio {p t : ℕ} (L : ReturnSlots.Layout p) (F : Layout p)
    (eps K scalar θ : ℚ) (initNext next : Fin 15) (he : 0 < eps) (hk : 0 < K)
    (inner outer : ℚ) (hi : 0 ≤ inner) (ho : 0 ≤ outer)
    (initial : FeedbackPrefix.State (network L F eps K scalar θ initNext next he inner outer) t)
    (hh : initial.caches.1 1 = initial.caches.1 0 ∧ initial.caches.2.1 1 = initial.caches.2.1 0)
    (v : Vec p) {a : ℝ} (ha : 0 < a) (entry : initial.hidden = a • pair v)
    (n b precision : ℕ) (hn : 0 < n)
    (hA : v (F .obsA) ∈ Set.Icc 0 1) (hB : v (F .obsB) ∈ Set.Icc 0 1)
    (hAnchor : F4ClippedRatio.dyadic b ≤ v (F .obsB))
    (hTarget : v (F .obsA) / ((n : ℝ)*v (F .obsB)) ∈ Set.Icc 0 (1/2))
    (hc : v (F .carrier) = 1) (ht : v (F .retire) = 1)
    (hx : v (F .x) = 1 - v (F .obsB))
    (hy : v (F .y) = F4RealRatioLoop.truncatedStart n (F4ClippedRatio.workBits n b precision) (v (F .obsA)))
    (hu : v (F (.bits false)) = EncodedConstantParser.bitStack
      (ConstantParserPrefixCost.binary (F4ClippedRatio.workBits n b precision)))
    (hl : v (F (.bits true)) = EncodedConstantParser.bitStack
      (ConstantParserPrefixCost.binary (F4ClippedRatio.rounds b precision)))
    (letDomain :
      let k := Joined.totalPasses (F4ClippedRatio.workBits n b precision) (F4ClippedRatio.rounds b precision)
      Domain L F θ initNext next inner outer v k ∧
        ∀ i, 0 < i → i ≤ k → ScaleBounds.Bounded (inner : ℝ)
          (CallerProgram.tested F (Groups.eval (CallerInstall.copyGroup F) v) i)) :
    let k := Joined.totalPasses (F4ClippedRatio.workBits n b precision) (F4ClippedRatio.rounds b precision)
    let reached := Prefill.continueRun (network L F eps K scalar θ initNext next he inner outer) initial k
    let y := read F reached.hidden .y
    y ∈ Set.Icc 0 1 ∧ |y - v (F .obsA) / ((n : ℝ)*v (F .obsB))| < F4ClippedRatio.dyadic precision ∧
      read F reached.hidden .run = 0 ∧ read F reached.hidden .retire = 0 ∧
      (∀ q, read F reached.hidden (.pc q) = if q = next then 1 else 0) ∧
      read F reached.hidden .obsA = v (F .obsA) ∧ read F reached.hidden .obsB = v (F .obsB) ∧
      read F reached.hidden .x = (repeatedResult (F4ClippedRatio.workBits n b precision)
        (F4ClippedRatio.rounds b precision) (v (F .x)) (v (F .y))).1 := by
  intro k reached y
  let u := F4ClippedRatio.workBits n b precision
  let m := F4ClippedRatio.rounds b precision
  have hxb : v (F .x) ∈ Set.Icc 0 1 :=
    hx ▸ ⟨sub_nonneg.mpr hB.2, sub_le_self 1 hB.1⟩
  have hyb : v (F .y) ∈ Set.Icc 0 1 :=
    hy ▸ (F4RatioReadback.truncatedStart_bounds n u hn (v (F .obsA)) hA).1
  obtain ⟨hd, hb⟩ := letDomain
  obtain ⟨⟨d, hpos, hfinal⟩, _⟩ :=
    NativeLayerPlan.caller_run L eps K scalar θ initNext he hk (CallerInstall.program F next inner)
      (fits L F θ initNext next inner) (F .carrier) (F .run) outer ho initial hh v ha entry k hd
  obtain ⟨hnextX, hval, hmode, hret, hpc, hcarrier, hobsA, hobsB⟩ :=
    CallerInstall.run_reads F next inner hi v u m hxb hyb hc ht hu hl hb
  have normalized (z : Port) :
      read F reached.hidden z = ((Groups.run (CallerInstall.program F next inner))^[k]) v (F z) := by
    exact (congrArg (fun hidden => read F hidden z) hfinal).trans (read_scaled F _ hcarrier hpos z)
  have hnum := F4RatioReadback.repeatedResult_ratio n b precision (v (F .obsA))
    (v (F .obsB)) hn hA hB hAnchor hTarget
  have hy' : y = (repeatedResult u m (1-v (F .obsB))
      (F4RealRatioLoop.truncatedStart n u (v (F .obsA)))).2 := by
    exact (normalized _).trans (hval.trans (by rw [hx, hy]))
  exact ⟨hy' ▸ hnum.1, hy' ▸ hnum.2, (normalized _).trans hmode, (normalized _).trans hret,
    fun q => (normalized _).trans (hpc q), (normalized _).trans hobsA, (normalized _).trans hobsB,
    (normalized _).trans hnextX⟩

end

end Coconut.F4FixedFeedbackSchedule.PhysicalCaller
