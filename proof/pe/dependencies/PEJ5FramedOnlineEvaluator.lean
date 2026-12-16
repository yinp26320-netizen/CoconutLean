import PEJ5FramedRowAndCache
import PEJ11RowOffset
import PEJ6OnlineTrajectoryError

/-! Execute successive J.5 positions from fraction tapes and live cache
terminators. The positional offset is added at the entrance to the row. -/
namespace CoconutDecember.PEJ5FramedOnlineEvaluator

open scoped BigOperators
open I4 I10 J5
open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord encodeRational wordCells)
open PEJ3AffineToBirthCache (Arithmetic HiddenRead RationalRead readHidden
  readRational readHidden_framed readRational_framed denominatorWork affineCoordinate
  affineCoordinate_spec)
open PEJ5FramedRowAndCache (Traffic BuiltTape HiddenAt CacheAt ExtendsCache RowTapes
  emit emit_framed fractionOf fractionOf_positive fractionOf_value emitHidden emitHidden_rep
  layerPlan)
open PEJ5KVOnline (OnBirthGrid)

inductive Input (Token : Type) where
  | raw (token : Token)
  | feedback

inductive Position where
  | none
  | geometric (base coefficient : ℚ)

def Position.pe : Position → Bool
  | .none => false
  | .geometric .. => true

def Position.Valid : Position → Prop
  | .none => True
  | .geometric B C => 1 < B ∧ 0 < C

/-- The scheduler is zero-based. The logarithm and row both use paper position n+1. -/
def Position.offset : Position → ℕ → ℕ → ℕ → ℕ → Option ℚ
  | .none, _, _, _, _ => some 0
  | .geometric B C, a, k0, len, n =>
    PEJ11RowOffset.rowOffset B C (rowPrecision a k0 len (n+1)) (n+1)

structure PositionWork where
  /-- Number of candidate indices tested by the integer tail gate. -/
  tailChecks : ℕ
  /-- Number of summands in the returned J.11 series. -/
  seriesTerms : ℕ
  deriving Repr, DecidableEq

def PositionWork.plus (a b : PositionWork) : PositionWork :=
  ⟨a.tailChecks + b.tailChecks, a.seriesTerms + b.seriesTerms⟩

structure PositionResult where
  offset : ℚ
  work : PositionWork
  deriving Repr, DecidableEq

/-- Expose the order from the same J.11 search used to build the returned
offset. At order R the first-stop scan has tested indices 0 through R. -/
def Position.evaluate : Position → ℕ → ℕ → ℕ → ℕ → Option PositionResult
  | .none, _, _, _, _ => some ⟨0, ⟨0, 0⟩⟩
  | .geometric B C, a, k0, len, n =>
    let i := n+1
    let bits := peLogBits (rowPrecision a k0 len i) i C
    (PEJ11FirstStop.firstStop B bits).map fun order =>
      let z := PELogSeries.argument B
      let p := PEJ11ProductSum.productSum z.num.toNat z.den order
      let log := (p.1 : ℚ) / (p.2 : ℚ)
      ⟨-(((i-1 : ℕ) : ℚ) * log), ⟨order+1, order⟩⟩

theorem Position.evaluate_offset (mode : Position) (a k0 len n : ℕ) :
    (mode.evaluate a k0 len n).map PositionResult.offset = mode.offset a k0 len n := by
  cases mode with
  | none => rfl
  | geometric B C =>
    simp [Position.evaluate, Position.offset, PEJ11RowOffset.rowOffset,
      PEJ11CertifiedReturn.certifiedReturn, Option.map_map, Function.comp_def]

theorem Position.evaluate_geometric_work (B C : ℚ) (a k0 len n : ℕ) (hB : 1 < B) :
    let mode := Position.geometric B C
    let bits := peLogBits (rowPrecision a k0 len (n+1)) (n+1) C
    let order := PELogSeries.terms B hB bits
    ∃ out, mode.evaluate a k0 len n = some out ∧ out.work = ⟨order+1, order⟩ := by
  dsimp only
  simp only [Position.evaluate, PEJ11FirstStop.firstStop_eq_terms B hB, Option.map_some]
  exact ⟨_, rfl, rfl⟩

def Position.referenceOffset (mode : Position) (a k0 len n : ℕ) : ℚ :=
  (mode.offset a k0 len n).getD 0

theorem Position.offset_eq_reference (mode : Position) (a k0 len n : ℕ)
    (h : mode.Valid) :
    mode.offset a k0 len n = some (mode.referenceOffset a k0 len n) := by
  cases mode with
  | none => rfl
  | geometric B C =>
    obtain ⟨c, hc, _⟩ := PEJ11RowOffset.rowOffset_spec B C _ _ h.1 h.2
    change (Position.geometric B C).offset a k0 len n = some c at hc
    simp [Position.referenceOffset, hc]

def Input.toMode {Token : Type} {d : ℕ} (embed : Token → Fin d → ℚ) :
    Input Token → PEJ6OnlineTrajectoryError.Mode d
  | .raw tok => .raw (embed tok)
  | .feedback => .feedback

def referenceInput {Token : Type} {d : ℕ} (embed : Token → Fin d → ℚ)
    (input : Input Token) (offset : ℚ) : PEJ5KVOnline.Input d :=
  PEJ6OnlineTrajectoryError.numericInput (input.toMode embed) offset

structure Prepared where
  tape : BuiltTape
  work : Traffic

private def readWork {d : ℕ} (r : HiddenRead d) : Traffic :=
  ⟨r.moves + 1, 0, r.moves, r.denominatorScans⟩

private def scalarReadWork (r : RationalRead) : Traffic :=
  ⟨r.moves, 0, r.moves, r.denominatorScans⟩

/-- The input and scalar here are words obtained by reading their live tapes. -/
private def shiftCoordinate (x offset : RationalWord) : Arithmetic :=
  affineCoordinate (d := 1) (fun _ => fractionOf 1) (fun _ => x) offset

private theorem shiftCoordinate_spec (x offset : RationalWord)
    (hx : 0 < value x.denominator) (hc : 0 < value offset.denominator) :
    0 < value (shiftCoordinate x offset).word.denominator ∧
      (shiftCoordinate x offset).word.getValue = x.getValue + offset.getValue := by
  simpa [shiftCoordinate, fractionOf_value, Fin.sum_univ_one] using
    affineCoordinate_spec (d := 1) (fun _ => fractionOf 1) (fun _ => x) offset
      (fun _ => fractionOf_positive 1) (fun _ => hx) hc

private def writeShifted {d : ℕ} (loaded : HiddenRead d)
    (offsetTape : BuiltTape) (scalar : RationalRead) : Prepared :=
  let coords := fun i => shiftCoordinate (loaded.input i) scalar.word
  let output := emit (wordCells (fun i => (coords i).word) ++ [Cell.endRows])
  let arithmetic : Traffic := ⟨0, 0, 0, ∑ i, (coords i).scans⟩
  ⟨output, (readWork loaded).plus
    (offsetTape.traffic.plus ((scalarReadWork scalar).plus (arithmetic.plus output.traffic)))⟩

/-- Read the vector and the single shared signed offset, then emit the exact
fraction words produced by bit arithmetic, without decoding the sum first. -/
def shiftInput (d : ℕ) (source : Cursor) (offset : ℚ) : Option Prepared := do
  let loaded ← readHidden d source
  match loaded.after.right with
  | .endRows :: _ =>
    let offsetTape := emit (encodeRational (fractionOf offset))
    let scalar ← readRational offsetTape.input
    return writeShifted loaded offsetTape scalar
  | _ => none

private theorem shiftInput_returns_words {d : ℕ} (words : Fin d → RationalWord)
    (offset : ℚ) (past tail : List Cell) (hp : ∀ i, 0 < value (words i).denominator) :
  let cells := wordCells words
  let loaded : HiddenRead d := ⟨words, ⟨cells.reverse ++ past, Cell.endRows :: tail⟩,
    cells.length, denominatorWork words⟩
  let scalar := fractionOf offset
  let tape := emit (encodeRational scalar)
  let cursor : RationalRead :=
    ⟨scalar, ⟨(encodeRational scalar).reverse, []⟩,
      (encodeRational scalar).length, scalar.denominator.length⟩
  shiftInput d ⟨past, cells ++ Cell.endRows :: tail⟩ offset =
    some (writeShifted loaded tape cursor) := by
  intro cells loaded scalar tape cursor
  have hread : readHidden d ⟨past, cells ++ Cell.endRows :: tail⟩ = some loaded :=
    readHidden_framed words hp past (Cell.endRows :: tail)
  have hscalar : readRational tape.input = some cursor := by
    simpa [tape, cursor, emit_framed] using
      (readRational_framed scalar (fractionOf_positive offset) [] [])
  unfold shiftInput
  rw [show readHidden d ⟨past, wordCells words ++ Cell.endRows :: tail⟩ = some loaded from hread]
  change (readRational (emit (encodeRational (fractionOf offset))).input).bind _ = _
  rw [show readRational (emit (encodeRational (fractionOf offset))).input =
    some cursor from hscalar]
  rfl

theorem shiftInput_framed {d : ℕ} (source : Cursor) (x : Fin d → ℚ) (offset : ℚ)
    (hx : HiddenAt source x) :
    ∃ out, shiftInput d source offset = some out ∧
      HiddenAt out.tape.input (fun i => x i + offset) := by
  obtain ⟨words, past, tail, hs, hp, hv⟩ := hx
  subst source
  let scalar := fractionOf offset
  let shifted := fun i => (shiftCoordinate (words i) scalar).word
  have hword := fun i => shiftCoordinate_spec (words i) scalar (hp i) (fractionOf_positive offset)
  refine ⟨_, shiftInput_returns_words words offset past tail hp, shifted, [], [], ?_,
    fun i => (hword i).1, fun i => ?_⟩
  · simp [writeShifted, emit_framed, shifted, scalar]
  · rw [(hword i).2, hv i, fractionOf_value]

/-- The live vector scan includes one stationary read of its end marker.
The scalar is written, rewound and read. The output is written and rewound. -/
theorem shiftInput_counts {d : ℕ} (words : Fin d → RationalWord) (offset : ℚ)
    (past tail : List Cell) (hp : ∀ i, 0 < value (words i).denominator) :
    let source := wordCells words
    let scalar := fractionOf offset
    let shifted := fun i => shiftCoordinate (words i) scalar
    let output := wordCells (fun i => (shifted i).word) ++ [Cell.endRows]
    let S := (encodeRational scalar).length
    ∃ out, shiftInput d ⟨past, source ++ Cell.endRows :: tail⟩ offset = some out ∧
      out.tape = ⟨⟨[], output⟩, output.length, output.length⟩ ∧
      out.work =
        ⟨source.length + 1 + S, S + output.length, source.length + 3*S + 2*output.length,
          denominatorWork words + scalar.denominator.length + ∑ i, (shifted i).scans⟩ := by
  dsimp only
  refine ⟨_, shiftInput_returns_words words offset past tail hp, ?_, ?_⟩
  · simp [writeShifted, emit_framed]
  · simp [writeShifted, emit_framed, readWork, scalarReadWork, BuiltTape.traffic, Traffic.plus]
    omega

/-- Raw symbols select a fixed finite embedding table before writing its
frame. Feedback uses the previous output's physical cursor directly. -/
def prepareInput {Token : Type} {d : ℕ} (embed : Token → Fin d → ℚ)
    (input : Input Token) (offset : ℚ) (previous : Option Cursor) : Option Prepared :=
  match input with
  | .raw token =>
    let raw := emitHidden (embed token)
    (shiftInput d raw.input offset).map (fun out => ⟨out.tape, raw.traffic.plus out.work⟩)
  | .feedback => previous.bind (fun source => shiftInput d source offset)

theorem prepareInput_framed {Token : Type} {d : ℕ} (embed : Token → Fin d → ℚ)
    (input : Input Token) (offset : ℚ) {previous : Option Cursor}
    {last : Option (Fin d → ℚ)} (h : Option.Rel HiddenAt previous last) :
    Option.Rel (fun out x => HiddenAt out.tape.input x) (prepareInput embed input offset previous)
      ((referenceInput embed input offset).prepare last) := by
  cases input with
  | raw token =>
    obtain ⟨out, hr, hv⟩ :=
      shiftInput_framed (emitHidden (embed token)).input (embed token) offset
        (emitHidden_rep (embed token))
    simp only [prepareInput, hr, Option.map_some, referenceInput, Input.toMode,
      PEJ6OnlineTrajectoryError.numericInput, PEJ5KVOnline.Input.prepare]
    exact .some hv
  | feedback =>
    cases h with
    | none => exact .none
    | @some source x hh =>
      obtain ⟨out, hr, hv⟩ := shiftInput_framed source x offset hh
      simp only [prepareInput, Option.bind_some, hr, referenceInput, Input.toMode,
        PEJ6OnlineTrajectoryError.numericInput, PEJ5KVOnline.Input.prepare, Option.map_some]
      exact .some hv

/-- Cursors are retained directly. Traffic includes the entry tapes and the
row's reported work. Position counters track iterations, while the integer
arithmetic of the position series and the unmetered rational row operators
retain their existing cost boundaries. -/
structure State {d L : ℕ} (net : Fin L → LayerWeights d) (n : ℕ) where
  caches : RowTapes net
  hidden : Option Cursor
  work : Traffic
  positionWork : PositionWork

def StateAt {d L n : ℕ} {net : Fin L → LayerWeights d}
    (actual : State net n) (reference : PEJ5KVOnline.State net n) : Prop :=
  Option.Rel HiddenAt actual.hidden reference.hidden ∧
    ∀ j h, CacheAt (actual.caches j h) (reference.cache j h) (reference.birth j h)

/-- Initialize a separate one-cell terminator tape for every head. -/
def empty {d L : ℕ} (net : Fin L → LayerWeights d) : State net 0 :=
  let terminator := emit [Cell.endRows]
  let count := ∑ j, (net j).headCount
  ⟨fun _ _ => terminator.input, none,
    ⟨0, count * terminator.writes, count * (terminator.writes + terminator.rewind), 0⟩, ⟨0, 0⟩⟩

theorem empty_framed {d L : ℕ} (net : Fin L → LayerWeights d) :
    StateAt (empty net) (PEJ5KVOnline.empty net) := by
  refine ⟨.none, fun j h => ⟨Fin.elim0, [], ?_, fun i => Fin.elim0 i⟩⟩
  simp [empty, emit_framed, PEJ3CacheValueProjection.cacheCells]

theorem stateAt_onGrid {d L n : ℕ} {net : Fin L → LayerWeights d}
    {actual : State net n} {reference : PEJ5KVOnline.State net n} (h : StateAt actual reference) :
    OnBirthGrid reference :=
  fun j k => (h.2 j k).onGrid

private theorem relateBind {α β γ δ : Type} {r : α → β → Prop} {s : γ → δ → Prop}
    {left : Option α} {right : Option β} {f : α → Option γ} {g : β → Option δ}
    (rel : Option.Rel r left right)
    (next : ∀ x y, r x y → Option.Rel s (f x) (g y)) :
    Option.Rel s (left.bind f) (right.bind g) := by
  cases rel with
  | none => exact .none
  | some h => exact next _ _ h

private theorem relateWeaken {α β : Type} {r s : α → β → Prop}
    {left : Option α} {right : Option β} (rel : Option.Rel r left right)
    (weaken : ∀ x y, r x y → s x y) : Option.Rel s left right := by
  cases rel with
  | none => exact .none
  | some h => exact .some (weaken _ _ h)

private theorem relateSome {α β : Type} {r : α → β → Prop}
    {left : Option α} {y : β} (rel : Option.Rel r left (some y)) :
    ∃ x, left = some x ∧ r x y := by
  cases rel with
  | some h => exact ⟨_, rfl, h⟩

section Online

variable {Token : Type} {d L : ℕ} (net : Fin L → LayerWeights d)
  (radii : ℕ → Fin L → ℚ) (bias : (j : Fin L) → LayerBiases (net j))
  (eps : ℚ) (mode : Position) (a k0 len dmax : ℕ) (embed : Token → Fin d → ℚ)

private def finish {n : ℕ} (prev : State net n) (prepared : Prepared)
    (row : PEJ5FramedRowAndCache.Prefix net L le_rfl) (position : PositionResult) :
    State net (n+1) :=
  ⟨row.caches, some row.hidden, prev.work.plus (prepared.work.plus row.work),
    prev.positionWork.plus position.work⟩

/-- The saved hidden and every cache are cursors returned by the invoked row.
Keeping these live cursors moves no tape heads and copies no frame cells. -/
def step {n : ℕ} (prev : State net n) (input : Input Token) : Option (State net (n+1)) := do
  let position ← mode.evaluate a k0 len n
  let prepared ← prepareInput embed input position.offset prev.hidden
  let row ← PEJ5FramedRowAndCache.runRow net (radii n) bias eps mode.pe
    a k0 len dmax n prev.caches prepared.tape.input
  return finish net prev prepared row position

theorem step_framed {n : ℕ} (prev : State net n) (input : Input Token)
    {reference : PEJ5KVOnline.State net n} (h : StateAt prev reference)
    (position : PositionResult) (hoff : mode.evaluate a k0 len n = some position) :
    Option.Rel (fun actual expected => StateAt actual expected ∧
        ∀ j k, ExtendsCache (prev.caches j k) (actual.caches j k))
      (step net radii bias eps mode a k0 len dmax embed prev input)
      (PEJ5KVOnline.step (radii n) bias eps mode.pe a k0 len dmax reference
        (referenceInput embed input position.offset)) := by
  rw [PEJ5KVOnline.step_eq_reference _ _ _ _ _ _ _ _ _ _ (stateAt_onGrid h)]
  unfold step PEJ5KVOnline.referenceStep
  simp only [hoff, bind, Option.bind_some]
  refine relateBind (prepareInput_framed embed input position.offset h.1) ?_
  intro prepared x hx
  obtain ⟨row, hr, hh, hc⟩ := PEJ5FramedRowAndCache.runPrefix_framed net (radii n)
    bias eps mode.pe a k0 len dmax n prev.caches reference.cache reference.birth
    prepared.tape.input x hx h.2 L le_rfl
  change PEJ5FramedRowAndCache.runRow net (radii n) bias eps mode.pe a k0 len dmax n
    prev.caches prepared.tape.input = some row at hr
  simp only [hr, Option.bind_some, pure]
  exact .some ⟨⟨.some hh, fun j k => (hc j k).1⟩, fun j k => (hc j k).2⟩

/-- Each prefix is a single chain of real calls, with no historical cache encoding. -/
def runOnline (inputs : ℕ → Input Token) : (n : ℕ) → Option (State net n)
  | 0 => some (empty net)
  | n+1 => do
    let prev ← runOnline inputs n
    step net radii bias eps mode a k0 len dmax embed prev (inputs n)

def referenceInputs (inputs : ℕ → Input Token) (i : ℕ) : PEJ5KVOnline.Input d :=
  referenceInput embed (inputs i) (mode.referenceOffset a k0 len i)

theorem runOnline_eq_reference (inputs : ℕ → Input Token) (valid : mode.Valid) (n : ℕ) :
    Option.Rel StateAt (runOnline net radii bias eps mode a k0 len dmax embed inputs n)
      (PEJ5KVOnline.runOnline net radii bias eps mode.pe a k0 len dmax
        (referenceInputs mode a k0 len embed inputs) n) := by
  induction n with
  | zero => exact .some (empty_framed net)
  | succ n ih =>
    simp only [runOnline, PEJ5KVOnline.runOnline, bind]
    refine relateBind ih ?_
    intro prev reference h
    have well := (mode.evaluate_offset a k0 len n).trans
      (mode.offset_eq_reference a k0 len n valid)
    obtain ⟨position, hp, hv⟩ := Option.map_eq_some_iff.mp well
    have hs := step_framed net radii bias eps mode a k0 len dmax embed prev (inputs n)
      h position hp
    rw [hv] at hs
    exact relateWeaken hs (fun _ _ rep => rep.1)


theorem step_uses_actual {n : ℕ} (prev : State net n) (input : Input Token)
    {out : State net (n+1)}
    (hr : step net radii bias eps mode a k0 len dmax embed prev input = some out) :
    ∃ position prepared row, mode.evaluate a k0 len n = some position ∧
      prepareInput embed input position.offset prev.hidden = some prepared ∧
      PEJ5FramedRowAndCache.runRow net (radii n) bias eps mode.pe a k0 len dmax n
        prev.caches prepared.tape.input = some row ∧
      out.hidden = some row.hidden ∧ out.caches = row.caches ∧
      out.work = prev.work.plus (prepared.work.plus row.work) ∧
      out.positionWork = prev.positionWork.plus position.work := by
  unfold step at hr
  obtain ⟨position, ho, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨prepared, hp, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨row, hh, hr⟩ := Option.bind_eq_some_iff.mp hr
  change some (finish net prev prepared row position) = some out at hr
  cases Option.some.inj hr
  exact ⟨position, prepared, row, ho, hp, hh, rfl, rfl, rfl, rfl⟩

theorem runOnline_of_reference (inputs : ℕ → Input Token) (valid : mode.Valid)
    (n : ℕ) (ref : PEJ5KVOnline.State net n)
    (hr : PEJ5KVOnline.runOnline net radii bias eps mode.pe a k0 len dmax
      (referenceInputs mode a k0 len embed inputs) n = some ref) :
    ∃ out, runOnline net radii bias eps mode a k0 len dmax embed inputs n = some out ∧
      StateAt out ref := by
  have h := runOnline_eq_reference net radii bias eps mode a k0 len dmax embed inputs valid n
  rw [hr] at h
  exact relateSome h



private theorem relateSomeLeft {α β : Type} {r : α → β → Prop}
    {x : α} {right : Option β} (rel : Option.Rel r (some x) right) :
    ∃ y, right = some y ∧ r x y := by
  cases rel with
  | some h => exact ⟨_, rfl, h⟩

private theorem extendsTrans {a b c : Cursor}
    (ab : ExtendsCache a b) (bc : ExtendsCache b c) : ExtendsCache a c := by
  obtain ⟨r₁, hl₁, hr₁⟩ := ab
  obtain ⟨r₂, hl₂, hr₂⟩ := bc
  refine ⟨r₁ ++ r₂, ?_, ?_⟩
  · simp [hl₂, hl₁, List.reverse_append, List.append_assoc]
  · simp only [hr₂, hr₁, List.tail_cons, List.drop_drop, List.length_append]

theorem runOnline_preserves_cache_cells (inputs : ℕ → Input Token) (valid : mode.Valid)
    {s t : ℕ} (hst : s ≤ t) {before : State net s} {after : State net t}
    (hb : runOnline net radii bias eps mode a k0 len dmax embed inputs s = some before)
    (ha : runOnline net radii bias eps mode a k0 len dmax embed inputs t = some after) :
    ∀ j h, ExtendsCache (before.caches j h) (after.caches j h) := by
  intro j h
  induction t, hst using Nat.le_induction with
  | base =>
    have heq := Option.some.inj (ha.symm.trans hb)
    subst after
    have hrel := runOnline_eq_reference net radii bias eps mode a k0 len dmax embed inputs valid s
    rw [hb] at hrel
    obtain ⟨_, _, rep⟩ := relateSomeLeft hrel
    obtain ⟨_, tail, hcursor, _⟩ := rep.2 j h
    refine ⟨[], by simp, ?_⟩
    rw [hcursor]
    rfl
  | succ t hst ih =>
    change (runOnline net radii bias eps mode a k0 len dmax embed inputs t).bind
      (fun prev => step net radii bias eps mode a k0 len dmax embed prev (inputs t)) = some after at ha
    obtain ⟨prev, hp, hs⟩ := Option.bind_eq_some_iff.mp ha
    have hrel := runOnline_eq_reference net radii bias eps mode a k0 len dmax embed inputs valid t
    rw [hp] at hrel
    obtain ⟨_, _, rep⟩ := relateSomeLeft hrel
    obtain ⟨position, prepared, row, hposition, hprepared, hrow, hhidden, hcache, hwork, hpos⟩ :=
      step_uses_actual net radii bias eps mode a k0 len dmax embed prev (inputs t) hs
    have hstep := step_framed net radii bias eps mode a k0 len dmax embed prev (inputs t)
      rep position hposition
    rw [hs] at hstep
    obtain ⟨_, _, _, ext⟩ := relateSomeLeft hstep
    exact extendsTrans (ih hp) (ext j h)

theorem runOnline_preserves_births (inputs : ℕ → Input Token) (valid : mode.Valid)
    {s t : ℕ} (hst : s ≤ t) {before : State net s} {after : State net t}
    (hb : runOnline net radii bias eps mode a k0 len dmax embed inputs s = some before)
    (ha : runOnline net radii bias eps mode a k0 len dmax embed inputs t = some after) :
    ∃ bs : PEJ5KVOnline.State net s, ∃ as : PEJ5KVOnline.State net t,
      StateAt before bs ∧ StateAt after as ∧ ∀ j h (i : Fin s),
        as.cache j h (i.castLE hst) = bs.cache j h i ∧
        as.birth j h (i.castLE hst) = bs.birth j h i := by
  have hs := runOnline_eq_reference net radii bias eps mode a k0 len dmax embed inputs valid s
  have ht := runOnline_eq_reference net radii bias eps mode a k0 len dmax embed inputs valid t
  rw [hb] at hs
  rw [ha] at ht
  obtain ⟨bs, hbs, rbs⟩ := relateSomeLeft hs
  obtain ⟨as, has, ras⟩ := relateSomeLeft ht
  refine ⟨bs, as, rbs, ras, ?_⟩
  exact PEJ5KVSavedError.runOnline_cache_persists net radii bias eps mode.pe a k0 len dmax
    (referenceInputs mode a k0 len embed inputs) hst hbs has

open PEJ6OnlineTrajectoryError (Program GainFits WindowRadii positionError RecordClose
  RealState numericRun idealRun)

noncomputable def Position.exactOffset (mode : Position) (n : ℕ) : ℝ :=
  match mode with
  | .none => 0
  | .geometric B _ => -((n : ℝ) * Real.log (B : ℝ))

noncomputable def trajectoryProgram (inputs : ℕ → Input Token) : Program net where
  radii := radii
  bias := bias
  eps := eps
  pe := mode.pe
  a := a
  k0 := k0
  len := len
  dmax := dmax
  mode i := (inputs i).toMode embed
  offset := mode.referenceOffset a k0 len
  exactOffset := mode.exactOffset

theorem runOnline_trajectory_error [NeZero d] (inputs : ℕ → Input Token) (valid : mode.Valid)
    (first : ∃ token, inputs 0 = .raw token) {N : ℕ} {K η : ℝ}
    (hK : 1 ≤ K) (hη : 0 ≤ η) (heps : 0 < eps) (hmax : d ≤ dmax)
    (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ dmax)
    (hgain : ∀ i < N, GainFits net eps (radii i) K)
    (hradii : WindowRadii (trajectoryProgram net radii bias eps mode a k0 len dmax embed inputs) N)
    (hshift : ∀ i < N, K *
      positionError (trajectoryProgram net radii bias eps mode a k0 len dmax embed inputs) i ≤
        if mode.pe then (rowUnit (rowPrecision a k0 len (i+1)) : ℝ) / 2 else 0)
    (hbudget : ∀ i < N, (rowUnit (rowPrecision a k0 len (i+1)) : ℝ) ≤ η)
    (i : ℕ) (hi : i ≤ N) :
    let p := trajectoryProgram net radii bias eps mode a k0 len dmax embed inputs
    ∃ (out : State net i) (num : PEJ5KVOnline.State net i) (ideal : RealState net i),
      runOnline net radii bias eps mode a k0 len dmax embed inputs i = some out ∧
      StateAt out num ∧ numericRun p i = some num ∧
      idealRun p i = some ideal ∧ RecordClose ((N : ℝ) * K^N * η) num ideal := by
  let p := trajectoryProgram net radii bias eps mode a k0 len dmax embed inputs
  have hfirst : ∃ x, p.mode 0 = .raw x := by
    obtain ⟨tok, htok⟩ := first
    exact ⟨embed tok, by simp [p, trajectoryProgram, htok, Input.toMode]⟩
  obtain ⟨num, ideal, hnum, hideal, hclose⟩ :=
    PEJ6OnlineTrajectoryError.runOnline_trajectory_error p hfirst hK hη heps hmax hwidth
      hkmax hvmax hgain hradii hshift hbudget i hi
  obtain ⟨out, hrun, hrep⟩ := runOnline_of_reference net radii bias eps mode a k0 len dmax
    embed inputs valid i num hnum
  exact ⟨out, num, ideal, hrun, hrep, hnum, hideal, hclose⟩

end Online

section Checks

private def testInput : ℕ → Input Bool
  | 0 => .raw true
  | _+1 => .feedback

private def testEmbedding (token : Bool) : Fin 2 → ℚ :=
  if token then ![1/4, -1/4] else ![0, 0]

private def noLayers : Fin 0 → LayerWeights 2 := Fin.elim0

private def testRun (position : Position) (inputs : ℕ → Input Bool) (n : ℕ) :=
  runOnline noLayers (fun _ => Fin.elim0) (fun j => Fin.elim0 j)
    16 position 1 1 0 2 testEmbedding inputs n

private def observe {n : ℕ} (result : Option (State noLayers n)) :
    Option (List ℚ × PositionWork) := do
  let data ← result
  let front ← data.hidden
  let hidden ← readHidden 2 front
  return (List.ofFn fun i => (hidden.input i).getValue, data.positionWork)

#guard observe (testRun .none testInput 3) == some ([1/4, -1/4], ⟨0, 0⟩)

#guard
  (observe (testRun (.geometric (3/2) (1/32)) testInput 3)).any
    (fun (hidden, pos) => hidden == [-19/20, -29/20] && 0 < pos.seriesTerms)

#guard (testRun .none (fun _ => .feedback) 1).isNone

end Checks

#print axioms Position.evaluate_offset
#print axioms Position.evaluate_geometric_work
#print axioms Position.offset_eq_reference
#print axioms shiftInput_framed
#print axioms shiftInput_counts
#print axioms prepareInput_framed
#print axioms empty_framed
#print axioms stateAt_onGrid
#print axioms step_framed
#print axioms runOnline_eq_reference
#print axioms step_uses_actual
#print axioms runOnline_of_reference
#print axioms runOnline_preserves_cache_cells
#print axioms runOnline_preserves_births
#print axioms runOnline_trajectory_error

end CoconutDecember.PEJ5FramedOnlineEvaluator
