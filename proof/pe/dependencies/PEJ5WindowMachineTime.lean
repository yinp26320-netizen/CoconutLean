import PEJ5FramedOnlineEvaluator
import PEJ6StandardOnlineTrajectory
import PEObservation
import PEJ3FramedHeadBitTime
import PEJ3145R8Handoffs
import Mathlib.Computability.TuringMachine.Computable
import Batteries.Tactic.OpenPrivate
import PEJ3BitMultiply
import PEJ3SignedCompare
import PEJ3TapeCompare
import PEJ3WeightEncode
import RowBudget
import PEJ3ScaleBits

/-! A finite replay of the prescribed evaluator from raw inputs.

The fixed window machine parses the literal input, initializes each cache,
and clears its tapes before returning one answer symbol. The integration
theorem uses local row simulations and uniform live-stack bounds. The
following list records the operations to be accounted for in those row
simulations.

* Read the physical input length, preserve a running row index, and write
  the scheduled precision and the position input frames. Encode the
  remaining model constants and normalize fraction words.
* Execute the J.11 tail test and product sum, multiply by the position
  and reduce the fraction.
* Write current K/V frames, scan the inclusive cache, and charge frame
  handling and rewinds.
* Execute the rational key dot products, absolute sum and upper
  square-root bisection in scaleFromCache.
* Connect the measured framed head to a fixed transition function,
  including the Horner stream, accumulators and division.
* Compute output affine maps, residuals, FFN, both normalizations and grid
  rounding.
* Execute the stored-frame scan and its signed cross products.

The position iteration and register bounds and the threshold bit-scan
bound are inputs to these local simulation proofs. -/

namespace CoconutDecember.PEJ5WindowMachineTime

open I4 J5
open PEJ5FramedRowAndCache (Traffic HiddenAt)
open PEJ5FramedOnlineEvaluator (Position Input)

inductive PositionalEncoding where
  | none
  | geometric (base : ℚ)

structure Recognizer {d L : ℕ} (net : Fin L → LayerWeights d) where
  embedding : Fin 4 → Fin d → ℚ
  bias : (j : Fin L) → LayerBiases (net j)
  eps : ℚ
  a : ℕ
  k0 : ℕ
  dmax : ℕ
  encoding : PositionalEncoding
  coordinate : Fin d
  threshold : ℚ

/-- Token indices of the embedding table: BOS, 0, 1, EOS. -/
def prompt (w : List Bool) : List (Fin 4) :=
  0 :: (w.map (fun b => if b then 2 else 1) ++ [3])

def eosRow (w : List Bool) : ℕ := w.length + 2

def windowLength (w : List Bool) (H : ℕ) : ℕ := eosRow w + H

theorem prompt_length (w : List Bool) : (prompt w).length = eosRow w := by
  simp [prompt, eosRow, Nat.add_left_comm, Nat.add_comm]

def rawAt (w : List Bool) (i : ℕ) : Option (Fin 4) := (prompt w)[i]?

def events (w : List Bool) (i : ℕ) : Input (Fin 4) :=
  match rawAt w i with
  | some tok => .raw tok
  | none => .feedback

theorem events_bos (w : List Bool) : events w 0 = .raw 0 := rfl

theorem events_eos (w : List Bool) : events w (w.length+1) = .raw 3 := by
  simp [events, rawAt, prompt]

theorem events_feedback (w : List Bool) {i : ℕ} (hi : eosRow w ≤ i) :
    events w i = .feedback := by
  have hnone : (prompt w)[i]? = none := List.getElem?_eq_none (by rwa [prompt_length])
  simp [events, rawAt, hnone]

def standardModel {d L : ℕ} {net : Fin L → LayerWeights d} (cfg : Recognizer net)
    (w : List Bool) : PEJ6StandardOnlineTrajectory.StandardModel net 4 where
  embedding := cfg.embedding
  rows := rawAt w
  bias := cfg.bias
  eps := cfg.eps
  a := cfg.a
  k0 := cfg.k0
  len := w.length
  dmax := cfg.dmax

def position {d L : ℕ} {net : Fin L → LayerWeights d} (cfg : Recognizer net)
    (w : List Bool) : Position :=
  match cfg.encoding with
  | .none => .none
  | .geometric B => .geometric B (PEJ6CertifiedPositionWindow.positionCoefficient net cfg.eps
      (PEJ6StandardOnlineTrajectory.standardBaseline (standardModel cfg w) B))

def radii {d L : ℕ} {net : Fin L → LayerWeights d} (cfg : Recognizer net)
    (w : List Bool) : ℕ → Fin L → ℚ :=
  match cfg.encoding with
  | .none => fun _ => noPERadius cfg.embedding
  | .geometric B => PEJ6StandardOnlineTrajectory.standardRadius (standardModel cfg w) B

def Recognizer.Valid {d L : ℕ} {net : Fin L → LayerWeights d} (cfg : Recognizer net) : Prop :=
  match cfg.encoding with
  | .none => True
  | .geometric B => 1 < B

theorem position_valid {d L : ℕ} {net : Fin L → LayerWeights d} (cfg : Recognizer net)
    (w : List Bool) (valid : cfg.Valid) : (position cfg w).Valid := by
  cases h : cfg.encoding with
  | none => simp [position, h, Position.Valid]
  | geometric B =>
    have hB : 1 < B := by simpa only [Recognizer.Valid, h] using valid
    simp only [position, h, Position.Valid]
    exact ⟨hB, by exact_mod_cast PEJ6CertifiedPositionWindow.positionCoefficient_pos net cfg.eps _⟩

def Q {d L : ℕ} {net : Fin L → LayerWeights d} (cfg : Recognizer net)
    (w : List Bool) (H : ℕ) : ℕ := rowPrecision cfg.a cfg.k0 w.length (windowLength w H)

theorem rowPrecision_le_Q {d L : ℕ} {net : Fin L → LayerWeights d} (cfg : Recognizer net)
    (w : List Bool) (H : ℕ) {i : ℕ} (hi : i ≤ windowLength w H) :
    rowPrecision cfg.a cfg.k0 w.length i ≤ Q cfg w H := by
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem Q_le {d L : ℕ} {net : Fin L → LayerWeights d} (cfg : Recognizer net)
    (w : List Bool) (H : ℕ) : Q cfg w H ≤ cfg.a * (2 * windowLength w H + 2)^cfg.k0 := by
  unfold Q rowPrecision
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [windowLength, eosRow]
  omega

theorem Q_eq_sup {d L : ℕ} {net : Fin L → LayerWeights d} (cfg : Recognizer net)
    (w : List Bool) (H : ℕ) :
    (Finset.range (windowLength w H)).sup
      (fun i => rowPrecision cfg.a cfg.k0 w.length (i+1)) = Q cfg w H := by
  let J := windowLength w H
  have hj : 0 < J := by dsimp [J, windowLength, eosRow]; omega
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    exact rowPrecision_le_Q cfg w H (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
  · have h := Finset.le_sup (f := fun i => rowPrecision cfg.a cfg.k0 w.length (i+1))
      (Finset.mem_range.mpr (by omega : J-1 < J))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ J)] at h
    exact h

open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul mulScans mul_value mul_length_le mul_scans_le)
open PEJ3BirthValueTape (SignedWord decodeSigned)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3AffineToBirthCache (HiddenRead readHidden readHidden_framed denominatorWork)
open PEJ5FramedRowAndCache (fractionOf fractionOf_value fractionOf_positive)

private def cross (a : SignedWord) (b : List Bool) : SignedWord :=
  (a.1, mul a.2 b)

private theorem cross_value (a : SignedWord) (b : List Bool) :
    PEJ3SignedSubtract.decode (cross a b).1 (cross a b).2 = decodeSigned a * (value b : ℤ) := by
  rcases a with ⟨s, bits⟩
  cases s <;> simp [cross, PEJ3SignedSubtract.decode, decodeSigned, PEJ3BitDivision.signedWord,
    mul_value]

/-- Form both signed products once and reuse the resulting words for the comparison and
its logical scan counter. The multiplication counters follow the existing bit primitives. -/
private def thresholdComparison (threshold current : RationalWord) : Bool × ℕ :=
  let left := cross threshold.numerator current.denominator
  let right := cross current.numerator threshold.denominator
  (PEJ3SignedCompare.le left right,
    mulScans threshold.numerator.2 current.denominator +
    mulScans current.numerator.2 threshold.denominator + PEJ3SignedCompare.scans left right)

def thresholdScans (threshold current : RationalWord) : ℕ := (thresholdComparison threshold current).2

def thresholdLE (threshold current : RationalWord) : Bool := (thresholdComparison threshold current).1

theorem thresholdLE_spec (threshold current : RationalWord)
    (ht : 0 < value threshold.denominator) (hc : 0 < value current.denominator) :
    thresholdLE threshold current = true ↔ threshold.getValue ≤ current.getValue := by
  change PEJ3SignedCompare.le _ _ = true ↔ _
  rw [PEJ3SignedCompare.le_iff, cross_value, cross_value]
  have ht' : (0 : ℚ) < value threshold.denominator := by exact_mod_cast ht
  have hc' : (0 : ℚ) < value current.denominator := by exact_mod_cast hc
  rw [RationalWord.getValue, RationalWord.getValue, div_le_div_iff₀ ht' hc']
  exact_mod_cast Iff.rfl

theorem thresholdScans_le (threshold current : RationalWord) (width : ℕ)
    (htn : threshold.numerator.2.length ≤ width) (htd : threshold.denominator.length ≤ width)
    (hcn : current.numerator.2.length ≤ width) (hcd : current.denominator.length ≤ width) :
    thresholdScans threshold current ≤ 2 * (width * (3*width+4)) + 3*width+1 := by
  have factor (a b : List Bool) (ha : a.length ≤ width) (hb : b.length ≤ width) :
      mulScans a b ≤ width * (3*width+4) :=
    (mul_scans_le a b).trans (Nat.mul_le_mul hb (by omega))
  have hl := (mul_length_le threshold.numerator.2 current.denominator)
  have hr := (mul_length_le current.numerator.2 threshold.denominator)
  have hs := factor _ _ htn hcd
  have ht := factor _ _ hcn htd
  simp only [thresholdScans, thresholdComparison, PEJ3SignedCompare.scans_eq, cross]
  omega

structure Observation where
  accepted : Bool
  after : Cursor
  work : Traffic
  deriving DecidableEq, Repr

abbrev ThresholdResult := Observation
def Observation.hit (r : Observation) := r.accepted

/-- The fixed threshold is supplied as a positive-denominator constant word. The terminator
peek is charged but not consumed, leaving the source tape at its terminator. -/
def compareHidden {d : ℕ} (lane : Fin d) (threshold : RationalWord) (source : Cursor) :
    Option ThresholdResult := do
  let r ← readHidden d source
  match r.after.right with
  | Cell.endRows :: _ =>
    let comparison := thresholdComparison threshold (r.input lane)
    return ⟨comparison.1, r.after, ⟨r.moves+1, 0, r.moves, r.denominatorScans + comparison.2⟩⟩
  | _ => none

theorem compareHidden_words {d : ℕ} (lane : Fin d) (threshold : RationalWord)
    (input : Fin d → RationalWord) (hp : ∀ i, 0 < value (input i).denominator)
    (past tail : List Cell) :
    let cells := wordCells input
    compareHidden lane threshold ⟨past, cells ++ Cell.endRows :: tail⟩ =
      some ⟨thresholdLE threshold (input lane), ⟨cells.reverse ++ past, Cell.endRows :: tail⟩,
        ⟨cells.length+1,0,cells.length,denominatorWork input + thresholdScans threshold (input lane)⟩⟩ := by
  simp only [compareHidden, readHidden_framed input hp, bind, Option.bind, pure, thresholdLE,
    thresholdScans]

theorem compareHidden_framed {d : ℕ} (lane : Fin d) (threshold : RationalWord) (source : Cursor)
    (x : Fin d → ℚ) (hx : HiddenAt source x) (hp : 0 < value threshold.denominator) :
    ∃ out, compareHidden lane threshold source = some out ∧
      (out.hit = true ↔ threshold.getValue ≤ x lane) := by
  obtain ⟨words, past, tail, hs, hden, hv⟩ := hx
  subst source
  exact ⟨_, compareHidden_words lane threshold words hden past tail,
    (thresholdLE_spec threshold (words lane) hp (hden lane)).trans (by rw [hv lane])⟩

/-- The threshold word is fixed with the recognizer. -/
def observe {d : ℕ} (lane : Fin d) (threshold : ℚ) (source : Cursor) : Option Observation :=
  compareHidden lane (fractionOf threshold) source

theorem observe_framed {d : ℕ} (lane : Fin d) (threshold : ℚ) (source : Cursor)
    (x : Fin d → ℚ) (hx : HiddenAt source x) :
    ∃ out, observe lane threshold source = some out ∧
      out.accepted = decide (threshold ≤ x lane) := by
  obtain ⟨out, hr, hh⟩ := compareHidden_framed lane (fractionOf threshold) source x hx
    (fractionOf_positive threshold)
  rw [fractionOf_value] at hh
  refine ⟨out, hr, ?_⟩
  apply Bool.eq_iff_iff.mpr
  simpa only [Observation.hit, decide_eq_true_iff] using hh

section Window

variable {d L : ℕ} {net : Fin L → LayerWeights d} (cfg : Recognizer net) (w : List Bool)

def reference (i : ℕ) : Option (PEJ5KVOnline.State net i) :=
  let pos := position cfg w
  PEJ5KVOnline.runOnline net (radii cfg w) cfg.bias cfg.eps pos.pe cfg.a cfg.k0 w.length cfg.dmax
    (PEJ5FramedOnlineEvaluator.referenceInputs pos cfg.a cfg.k0 w.length cfg.embedding (events w)) i

theorem reference_has_hidden (i : ℕ) :
    ∃ ref x, reference cfg w (i+1) = some ref ∧ ref.hidden = some x := by
  apply PEJ5KVOnline.runOnline_has_hidden (x := fun j =>
    cfg.embedding 0 j + (position cfg w).referenceOffset cfg.a cfg.k0 w.length 0)
  simp only [PEJ5FramedOnlineEvaluator.referenceInputs, PEJ5FramedOnlineEvaluator.referenceInput,
    events_bos, PEJ5FramedOnlineEvaluator.Input.toMode, PEJ6OnlineTrajectoryError.numericInput]

def ReferenceHit (i : ℕ) : Prop :=
  ∃ ref x, reference cfg w i = some ref ∧ ref.hidden = some x ∧
    cfg.threshold ≤ x cfg.coordinate

def SeenThrough (i : ℕ) : Prop :=
  ∃ j, eosRow w ≤ j ∧ j ≤ i ∧ ReferenceHit cfg w j

private theorem seen_next (i : ℕ) :
    SeenThrough cfg w (i+1) ↔ SeenThrough cfg w i ∨ (eosRow w ≤ i+1 ∧ ReferenceHit cfg w (i+1)) := by
  constructor
  · rintro ⟨j, hj, hj', hh⟩
    by_cases he : j = i+1
    · subst j
      exact .inr ⟨hj, hh⟩
    · exact .inl ⟨j, hj, by omega, hh⟩
  · rintro (⟨j, hj, hj', hh⟩ | ⟨hj, hh⟩)
    · exact ⟨j, hj, hj'.trans (Nat.le_succ _), hh⟩
    · exact ⟨i+1, hj, le_rfl, hh⟩

structure Prefix {d L : ℕ} (net : Fin L → LayerWeights d) (i : ℕ) where
  live : PEJ5FramedOnlineEvaluator.State net i
  accepted : Bool
  observations : ℕ
  observationWork : Traffic

def Prefix.traffic {d L i : ℕ} {net : Fin L → LayerWeights d} (state : Prefix net i) : Traffic :=
  state.live.work.plus state.observationWork

def start : Prefix net 0 :=
  ⟨PEJ5FramedOnlineEvaluator.empty net, false, 0, ⟨0, 0, 0, 0⟩⟩

private theorem relSome {α β : Type} {r : α → β → Prop} {left : Option α} {y : β}
    (rel : Option.Rel r left (some y)) :
    ∃ x, left = some x ∧ r x y := by
  cases rel with
  | some h => exact ⟨_, rfl, h⟩

private theorem referenceHit_of_hidden (i : ℕ) {ref : PEJ5KVOnline.State net i}
    {x : Fin d → ℚ} (href : reference cfg w i = some ref) (hx : ref.hidden = some x) :
    ReferenceHit cfg w i ↔ cfg.threshold ≤ x cfg.coordinate := by
  constructor
  · rintro ⟨ref', x', hrun, hy, hit⟩
    have h := Option.some.inj (href.symm.trans hrun)
    subst ref'
    have h := Option.some.inj (hx.symm.trans hy)
    subst x'
    exact hit
  · exact fun hit => ⟨ref, x, href, hx, hit⟩
def step {i : ℕ} (previous : Prefix net i) : Option (Prefix net (i+1)) := do
  let live ← PEJ5FramedOnlineEvaluator.step net (radii cfg w) cfg.bias cfg.eps (position cfg w)
    cfg.a cfg.k0 w.length cfg.dmax cfg.embedding previous.live (events w i)
  if eosRow w ≤ i+1 then
    let source ← live.hidden
    let seen ← observe cfg.coordinate cfg.threshold source
    return ⟨live, previous.accepted || seen.accepted, previous.observations + 1,
      previous.observationWork.plus seen.work⟩
  else
    return ⟨live, previous.accepted, previous.observations, previous.observationWork⟩

/-- The comparison count and returned state refer to the entire prefix,
including rows after the first successful comparison. -/
def runPrefix : (i : ℕ) → Option (Prefix net i)
  | 0 => some start
  | i+1 => do
    let previous ← runPrefix i
    step cfg w previous

def runWindow (H : ℕ) : Option (Prefix net (windowLength w H)) :=
  runPrefix cfg w (windowLength w H)

theorem runPrefix_spec (valid : cfg.Valid) (i : ℕ) :
    ∃ out ref, runPrefix cfg w i = some out ∧ reference cfg w i = some ref ∧
      PEJ5FramedOnlineEvaluator.StateAt out.live ref ∧
      (out.accepted = true ↔ SeenThrough cfg w i) ∧
      out.observations = i+1 - eosRow w := by
  induction i with
  | zero =>
    refine ⟨start, PEJ5KVOnline.empty net, rfl, rfl,
      PEJ5FramedOnlineEvaluator.empty_framed net, ?_, ?_⟩
    · constructor
      · intro h
        cases h
      · rintro ⟨j, hj, hj', _⟩
        unfold eosRow at hj
        omega
    · simp [start, eosRow]
  | succ i ih =>
    obtain ⟨previous, before, hp, hb, hrep, hh, hcount⟩ := ih
    obtain ⟨curr, x, hc, hx⟩ := reference_has_hidden cfg w i
    let pos := position cfg w
    have hoff := (pos.evaluate_offset cfg.a cfg.k0 w.length i).trans
      (pos.offset_eq_reference cfg.a cfg.k0 w.length i (position_valid cfg w valid))
    obtain ⟨actualOffset, hpos, hvalue⟩ := Option.map_eq_some_iff.mp hoff
    have hs := PEJ5FramedOnlineEvaluator.step_framed net (radii cfg w) cfg.bias cfg.eps pos
      cfg.a cfg.k0 w.length cfg.dmax cfg.embedding previous.live (events w i) hrep actualOffset hpos
    rw [hvalue] at hs
    have hr : PEJ5KVOnline.step (radii cfg w i) cfg.bias cfg.eps pos.pe cfg.a cfg.k0 w.length cfg.dmax
        before (PEJ5FramedOnlineEvaluator.referenceInput cfg.embedding (events w i)
          (pos.referenceOffset cfg.a cfg.k0 w.length i)) = some curr := by
      have hbind := hc
      unfold reference at hb hbind
      change (PEJ5KVOnline.runOnline net (radii cfg w) cfg.bias cfg.eps pos.pe cfg.a cfg.k0
        w.length cfg.dmax (PEJ5FramedOnlineEvaluator.referenceInputs pos cfg.a cfg.k0
          w.length cfg.embedding (events w)) i).bind _ = some curr at hbind
      rw [hb] at hbind
      exact hbind
    rw [hr] at hs
    obtain ⟨live, hl, hLive, _⟩ := relSome hs
    dsimp only [pos] at hl
    by_cases watch : eosRow w ≤ i+1
    · have hhidden := hLive.1
      rw [hx] at hhidden
      obtain ⟨source, hsource, hframe⟩ := relSome hhidden
      obtain ⟨obs, ho, hv⟩ := observe_framed cfg.coordinate cfg.threshold source x hframe
      refine ⟨⟨live, previous.accepted || obs.accepted, previous.observations+1,
        previous.observationWork.plus obs.work⟩, curr, ?_, hc, hLive, ?_, ?_⟩
      · simp only [runPrefix, hp, bind, Option.bind_some, step, hl, if_pos watch,
          hsource, ho, pure]
      · simp only [Bool.or_eq_true, hv, decide_eq_true_eq, seen_next, watch, true_and, hh,
          referenceHit_of_hidden cfg w _ hc hx]
      · dsimp only
        omega
    · refine ⟨⟨live, previous.accepted, previous.observations, previous.observationWork⟩,
        curr, ?_, hc, hLive, ?_, ?_⟩
      · simp only [runPrefix, hp, bind, Option.bind_some, step, hl, if_neg watch, pure]
      · simpa only [seen_next, watch, false_and, or_false] using hh
      · dsimp only
        omega

theorem runWindow_accepts_iff (valid : cfg.Valid) (H : ℕ) :
    ∃ out ref, runWindow cfg w H = some out ∧ reference cfg w (windowLength w H) = some ref ∧
      PEJ5FramedOnlineEvaluator.StateAt out.live ref ∧ out.observations = H+1 ∧
      (out.accepted = true ↔ ∃ s ≤ H, ReferenceHit cfg w (eosRow w+s)) := by
  obtain ⟨out, ref, ho, hr, hrep, hacc, hn⟩ := runPrefix_spec cfg w valid (windowLength w H)
  refine ⟨out, ref, ho, hr, hrep, ?_, hacc.trans ?_⟩
  · unfold windowLength at hn
    omega
  · unfold SeenThrough windowLength
    constructor
    · rintro ⟨j, hlow, hhigh, h⟩
      exact ⟨j-eosRow w, by omega, by rwa [Nat.add_sub_of_le hlow]⟩
    · rintro ⟨s, hs, ht⟩
      exact ⟨eosRow w+s, by omega, by omega, ht⟩

def finiteWindowHit (H : ℕ) : Bool :=
  ((runWindow cfg w H).map Prefix.accepted).getD false

theorem finiteWindowHit_iff (valid : cfg.Valid) (H : ℕ) :
    finiteWindowHit cfg w H = true ↔ ∃ s ≤ H, ReferenceHit cfg w (eosRow w+s) := by
  obtain ⟨out, _, h, _, _, _, ha⟩ := runWindow_accepts_iff cfg w valid H
  simpa only [finiteWindowHit, h, Option.map_some, Option.getD_some] using ha

theorem finiteWindowHit_mono (valid : cfg.Valid) {H K : ℕ} (hHK : H ≤ K)
    (hit : finiteWindowHit cfg w H = true) : finiteWindowHit cfg w K = true := by
  obtain ⟨s, hs, h⟩ := (finiteWindowHit_iff cfg w valid H).1 hit
  exact (finiteWindowHit_iff cfg w valid K).2 ⟨s, hs.trans hHK, h⟩

private theorem step_live {i : ℕ} {before : Prefix net i} {after : Prefix net (i+1)}
    (h : step cfg w before = some after) :
    PEJ5FramedOnlineEvaluator.step net (radii cfg w) cfg.bias cfg.eps (position cfg w)
      cfg.a cfg.k0 w.length cfg.dmax cfg.embedding before.live (events w i) = some after.live := by
  unfold step at h
  obtain ⟨live, hl, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨source, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨seen, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact hl
  · cases Option.some.inj h
    exact hl

theorem runPrefix_same_online (valid : cfg.Valid) (i : ℕ) :
    (runPrefix cfg w i).map Prefix.live =
      PEJ5FramedOnlineEvaluator.runOnline net (radii cfg w) cfg.bias cfg.eps (position cfg w)
        cfg.a cfg.k0 w.length cfg.dmax cfg.embedding (events w) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨after, _, ha, _, _, _, _⟩ := runPrefix_spec cfg w valid (i+1)
    obtain ⟨before, _, hb, _, _, _, _⟩ := runPrefix_spec cfg w valid i
    have hstep : step cfg w before = some after := by
      simpa only [runPrefix, hb, bind, Option.bind_some] using ha
    simp only [hb, Option.map_some] at ih
    simp only [ha, Option.map_some, PEJ5FramedOnlineEvaluator.runOnline, ← ih, bind,
      Option.bind_some, step_live cfg w hstep]

theorem runPrefix_cache_preserved (valid : cfg.Valid) {s t : ℕ} (hst : s ≤ t)
    {before : Prefix net s} {after : Prefix net t}
    (hb : runPrefix cfg w s = some before) (ha : runPrefix cfg w t = some after) :
    ∀ j k, PEJ5FramedRowAndCache.ExtendsCache (before.live.caches j k) (after.live.caches j k) := by
  have hs := (runPrefix_same_online cfg w valid s).symm
  have ht := (runPrefix_same_online cfg w valid t).symm
  simp only [hb, Option.map_some] at hs
  simp only [ha, Option.map_some] at ht
  exact PEJ5FramedOnlineEvaluator.runOnline_preserves_cache_cells net (radii cfg w) cfg.bias
    cfg.eps (position cfg w) cfg.a cfg.k0 w.length cfg.dmax cfg.embedding (events w)
    (position_valid cfg w valid) hst hs ht

end Window

section StandardTrajectory

open PEJ6CertifiedPositionWindow (WindowModel windowRowPrecision certifiedWindow_log
  certifiedWindow_logBits certifiedWindow_log_returns positionCoefficient)
open PEJ6StandardOnlineTrajectory (standardBaseline standardMode standardOffset runStandardOnline)

variable {d L : ℕ} {net : Fin L → LayerWeights d} (cfg : Recognizer net) (w : List Bool)

private def offsetModel (B : ℚ) : WindowModel net :=
  ⟨cfg.bias, cfg.eps, standardBaseline (standardModel cfg w) B, cfg.a, cfg.k0,
    w.length, cfg.dmax, standardMode (standardModel cfg w)⟩

theorem referenceOffset_eq_standard (B : ℚ) (hB : 1 < B)
    (hgeom : cfg.encoding = .geometric B) (i : ℕ) :
    (position cfg w).referenceOffset cfg.a cfg.k0 w.length i =
      standardOffset (standardModel cfg w) B hB i := by
  let model := offsetModel cfg w B
  have h := certifiedWindow_log_returns model B hB (i+1) i
  change PEJ11CertifiedReturn.certifiedReturn B
    (peLogBits (rowPrecision cfg.a cfg.k0 w.length (i+1)) (i+1)
      (positionCoefficient net cfg.eps (standardBaseline (standardModel cfg w) B))) =
        some (certifiedWindow_log model B hB (i+1) i) at h
  simp only [Position.referenceOffset, position, hgeom, Position.offset, PEJ11RowOffset.rowOffset,
    h, Option.map_some, Option.getD_some, Nat.add_sub_cancel]
  rfl

theorem reference_eq_standard (B : ℚ) (hB : 1 < B) (hgeom : cfg.encoding = .geometric B) (i : ℕ) :
    reference cfg w i = runStandardOnline (standardModel cfg w) B hB i := by
  unfold reference runStandardOnline
  have hInputs : PEJ5FramedOnlineEvaluator.referenceInputs (position cfg w) cfg.a cfg.k0
      w.length cfg.embedding (events w) = fun k =>
        PEJ6OnlineTrajectoryError.numericInput (standardMode (standardModel cfg w) k)
          (standardOffset (standardModel cfg w) B hB k) := by
    funext k
    unfold PEJ5FramedOnlineEvaluator.referenceInputs PEJ5FramedOnlineEvaluator.referenceInput
    rw [referenceOffset_eq_standard cfg w B hB hgeom]
    cases h : rawAt w k <;>
      simp [events, standardMode, standardModel, h, PEJ5FramedOnlineEvaluator.Input.toMode]
  dsimp only
  rw [hInputs]
  simp only [radii, hgeom, position, Position.pe, standardModel]

end StandardTrajectory

namespace MachineCost

/-- The partition labels actual microsteps; different phases may interleave. -/
inductive Phase where
  | inputSchedule | positionArithmetic | cacheIO | scalePlanning
  | head | layerTail | threshold
  deriving DecidableEq

structure Counts where
  inputSchedule : Nat := 0
  positionArithmetic : Nat := 0
  cacheIO : Nat := 0
  scalePlanning : Nat := 0
  head : Nat := 0
  layerTail : Nat := 0
  threshold : Nat := 0
  deriving DecidableEq, Repr

def Counts.total (c : Counts) :=
  c.inputSchedule + c.positionArithmetic + c.cacheIO + c.scalePlanning +
    c.head + c.layerTail + c.threshold

def Counts.tick (c : Counts) : Phase → Counts
  | .inputSchedule => {c with inputSchedule := c.inputSchedule + 1}
  | .positionArithmetic => {c with positionArithmetic := c.positionArithmetic + 1}
  | .cacheIO => {c with cacheIO := c.cacheIO + 1}
  | .scalePlanning => {c with scalePlanning := c.scalePlanning + 1}
  | .head => {c with head := c.head + 1}
  | .layerTail => {c with layerTail := c.layerTail + 1}
  | .threshold => {c with threshold := c.threshold + 1}

def tally (labels : Nat → Phase) : Nat → Counts
  | 0 => {}
  | n+1 => (tally labels n).tick (labels n)

theorem tally_total (labels : Nat → Phase) (t : Nat) : (tally labels t).total = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have inc (c : Counts) (ph : Phase) : (c.tick ph).total = c.total+1 := by
      cases ph <;> simp only [Counts.tick, Counts.total] <;> omega
    rw [tally, inc, ih]

def Counts.Fits (c b : Counts) : Prop :=
  c.inputSchedule ≤ b.inputSchedule ∧ c.positionArithmetic ≤ b.positionArithmetic ∧
    c.cacheIO ≤ b.cacheIO ∧ c.scalePlanning ≤ b.scalePlanning ∧ c.head ≤ b.head ∧
    c.layerTail ≤ b.layerTail ∧ c.threshold ≤ b.threshold

theorem Counts.total_le {c b : Counts} (h : c.Fits b) : c.total ≤ b.total := by
  rcases h with ⟨a,b,c,d,e,f,g⟩
  unfold Counts.total
  omega

/-- A segment of an actual transition function, stopped at its output configuration. -/
def Runs {Cfg : Type} (step : Cfg → Option Cfg) (src dst : Cfg) (ticks : Nat) : Prop :=
  (fun x : Option Cfg => x.bind step)^[ticks] (some src) = some dst

/-- Charge the outgoing transition using the phase of its actual source
configuration. A successful segment has a live configuration at every
charged index. -/
def phaseAt {Cfg : Type} (step : Cfg → Option Cfg) (classify : Cfg → Phase)
    (src : Cfg) (i : ℕ) : Phase :=
  (((fun x : Option Cfg => x.bind step)^[i] (some src)).map classify).getD .inputSchedule

theorem runs_live_prefix {Cfg : Type} (step : Cfg → Option Cfg) {src dst : Cfg}
    {t i : ℕ} (h : Runs step src dst t) (hi : i ≤ t) :
    ∃ state, (fun x : Option Cfg => x.bind step)^[i] (some src) = some state := by
  let next := fun x : Option Cfg => x.bind step
  have dead (n : ℕ) : next^[n] none = none := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply', ih, next, Option.bind_none]
  change ∃ state, next^[i] (some src) = some state
  cases hnow : next^[i] (some src) with
  | some state => exact ⟨state, rfl⟩
  | none =>
    change next^[t] (some src) = some dst at h
    rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply, hnow, dead] at h
    contradiction

theorem fixed_majorant (a k J Q C e : Nat) (hk : 1 ≤ k) (hQ : Q ≤ a * (2*J+2)^k) :
    J * (C * (J+Q+1)^e) ≤ C * (1+a*2^k)^e * (J+1)^(1+k*e) := by
  have hJ : J+1 ≤ (J+1)^k := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < J+1) hk
  have hpow : (2*J+2)^k = 2^k * (J+1)^k := by
    rw [show 2*J+2=2*(J+1) by omega, Nat.mul_pow]
  rw [hpow, ← Nat.mul_assoc] at hQ
  have hbase : J+Q+1 ≤ (1+a*2^k)*(J+1)^k := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc
    _ ≤ (J+1) * (C * ((1+a*2^k)*(J+1)^k)^e) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase e))
    _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add, Nat.pow_one]; ring

end MachineCost

private theorem prefix_step_of_runs {d L : ℕ} {net : Fin L → LayerWeights d}
    (cfg : Recognizer net) (w : List Bool) {i : ℕ} {before : Prefix net i}
    {after : Prefix net (i+1)} (hb : runPrefix cfg w i = some before)
    (ha : runPrefix cfg w (i+1) = some after) : step cfg w before = some after := by
  simpa only [runPrefix, hb, bind, Option.bind_some] using ha

section MachineReplay

open MachineCost

variable {d L : ℕ} {net : Fin L → LayerWeights d} (cfg : Recognizer net) (w : List Bool)
  (H : ℕ) {MachineCfg : Type} (tick : MachineCfg → Option MachineCfg)
  (classify : MachineCfg → Phase) (represents : {i : ℕ} → Prefix net i → MachineCfg → Prop)
  (rowBudget : Counts)

theorem runWindow_bitTime_le (valid : cfg.Valid) (entry : MachineCfg)
    (hentry : represents (start (net := net)) entry)
    (hrow : ∀ i < windowLength w H, ∀ (before : Prefix net i) (after : Prefix net (i+1)) src,
      step cfg w before = some after → represents before src →
      ∃ dst ticks, Runs tick src dst ticks ∧ represents after dst ∧
        (tally (phaseAt tick classify src) ticks).Fits rowBudget) :
    ∃ out dst ticks, runWindow cfg w H = some out ∧ represents out dst ∧
      Runs tick entry dst ticks ∧ ticks ≤ windowLength w H * rowBudget.total := by
  have bounded (i : ℕ) (hi : i ≤ windowLength w H) :
      ∃ out dst ticks, runPrefix cfg w i = some out ∧ represents out dst ∧
        Runs tick entry dst ticks ∧ ticks ≤ i * rowBudget.total := by
    induction i with
    | zero => exact ⟨start, entry, 0, rfl, hentry, rfl, by simp⟩
    | succ i ih =>
      obtain ⟨before, src, pre, hb, hsrc, hpre, hbnd⟩ := ih (by omega)
      obtain ⟨after, _, ha, _, _, _, _⟩ := runPrefix_spec cfg w valid (i+1)
      obtain ⟨dst, time, hs, hdst, hc⟩ :=
        hrow i (by omega) before after src (prefix_step_of_runs cfg w hb ha) hsrc
      have ht : time ≤ rowBudget.total := by
        rw [← tally_total (phaseAt tick classify src) time]
        exact Counts.total_le hc
      refine ⟨after, dst, time+pre, ha, hdst, ?_, ?_⟩
      · unfold Runs at hpre hs ⊢
        rw [Function.iterate_add_apply, hpre]
        exact hs
      · simpa only [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add ht hbnd
  exact bounded (windowLength w H) le_rfl

end MachineReplay

section HeadEntry

open PEJ5FramedRowAndCache (HeadResult HeadPrepared ScaleResult prepareHead runHead
  scaleFromCache scoreFrames)
open PEJ3ScoreTape (encodeWord)
open PEJ3FramedHeadBitTime (Agrees runFromCacheEndAt runFromCacheEndAt_spec)

/-- The measured framed head starts from the cache, numerators, denominator
factors and scale of the very invocation inside the row. This identifies the
handoff without adding a second head call to the executor. -/
theorem runHead_measured_entry {d : ℕ} (W : HeadWeights d) (bits n : ℕ) (τ V : ℚ)
    (words : Fin d → RationalWord) (src target : Cursor) {out : HeadResult W.qkDim W.valueDim}
    (h : runHead W bits n τ V words src = some out) :
    ∃ (p : HeadPrepared W.qkDim W.valueDim) (s : ScaleResult) (back : ℕ)
        (r : PEJ3FramedCompleteHead.Result W.valueDim),
      prepareHead W bits words src = some p ∧
      scaleFromCache n W.valueDim τ V p.query p.appended.appended.tape = some s ∧
      out.cache = r.cacheAfter ∧ out.readout = r.readout ∧
      let f := scoreFrames p.query s.scale
      let b := J3.exponentialBits (n+1) τ V
      let grid := List.replicate (vectorBits W.valueDim τ) ()
      PEJ3FramedCompleteHead.runFromCacheEnd n W.qkDim W.valueDim τ V s.cacheAfter
        f.numerators.input f.factors.input f.scaleNumerator.input = some (back, r) ∧
      ∃ report, runFromCacheEndAt n W.qkDim W.valueDim b (6*b+2)
          ⟨[], encodeWord (false, PEJ3WeightEncode.encode b)⟩ grid s.cacheAfter
          f.numerators.input f.factors.input f.scaleNumerator.input target = some (back, report) ∧
        Agrees grid report r := by
  unfold runHead at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  obtain ⟨⟨back, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  obtain ⟨report, hreport, hagree, _⟩ := runFromCacheEndAt_spec n W.qkDim W.valueDim τ V
    s.cacheAfter (scoreFrames p.query s.scale).numerators.input
    (scoreFrames p.query s.scale).factors.input (scoreFrames p.query s.scale).scaleNumerator.input
    target back r hr
  exact ⟨p, s, back, r, hp, hs, rfl, rfl, hr, report, hreport, hagree⟩

end HeadEntry

section FixedMachine

open MachineCost

variable {d L : ℕ} {net : Fin L → LayerWeights d}

/-- The raw word, a separator, and the little-endian binary deadline. -/
def windowInput (w : List Bool) (H : ℕ) : List (Option Bool) :=
  w.map some ++ [none] ++ H.bits.map some

theorem windowInput_length (w : List Bool) (H : ℕ) :
    (windowInput w H).length = w.length + 1 + H.bits.length := by
  simp [windowInput]
  omega

/-- Conditional fixed-machine form of Theorem 5. The row premise is about
the actual transition function and the same returned Lean row. The phase
labels account for input and precision, position arithmetic, cache I/O,
scale planning, attention, layer tail, and observation. Output encoding
and cleanup are charged as a separate final segment. -/
private theorem fixed_window_poly (cfg : Recognizer net) (valid : cfg.Valid) (hk : 1 ≤ cfg.k0)
    (tm : Turing.FinTM2) (input : Option Bool ↪ tm.Γ tm.k₀)
    (output : Bool ↪ tm.Γ tm.k₁) (w : List Bool) (H C e : ℕ)
    (classify : tm.Cfg → Phase) (represents : {i : ℕ} → Prefix net i → tm.Cfg → Prop)
    (rowBudget : Counts)
    (hentry : represents (start (net := net)) (Turing.initList tm ((windowInput w H).map input)))
    (hrow : ∀ i < windowLength w H, ∀ (before : Prefix net i) (after : Prefix net (i+1)) src,
      step cfg w before = some after → represents before src →
      ∃ dst ticks, Runs tm.step src dst ticks ∧
        represents after dst ∧ (tally (phaseAt tm.step classify src) ticks).Fits rowBudget)
    (hfinish : ∀ (out : Prefix net (windowLength w H)) src, represents out src →
      ∃ ticks ≤ rowBudget.total,
        Runs tm.step src (Turing.haltList tm [output out.accepted]) ticks)
    (hbudget : rowBudget.total ≤ C * (windowLength w H + Q cfg w H + 1)^e) :
    Nonempty (Turing.TM2OutputsInTime tm ((windowInput w H).map input)
      (some [output (finiteWindowHit cfg w H)])
      ((2*C) * (1+cfg.a*2^cfg.k0)^e * (windowLength w H + 1)^(1+cfg.k0*e))) := by
  let J := windowLength w H
  obtain ⟨out, src, elapsed, hrun, hr, ht, hb⟩ := runWindow_bitTime_le cfg w H tm.step
    classify represents rowBudget valid _ hentry hrow
  obtain ⟨last, hl, hs⟩ := hfinish out src hr
  have hbout : finiteWindowHit cfg w H = out.accepted := by
    simp [finiteWindowHit, hrun]
  rw [hbout]
  refine ⟨⟨⟨last+elapsed, ?_⟩, ?_⟩⟩
  · change (fun x : Option tm.Cfg => x.bind tm.step)^[last+elapsed]
        (some (Turing.initList tm ((windowInput w H).map input))) =
          some (Turing.haltList tm [output out.accepted])
    unfold Runs at ht hs
    rw [Function.iterate_add_apply, ht]
    exact hs
  · have hj : 1 ≤ J := by dsimp [J, windowLength, eosRow]; omega
    calc
      last+elapsed ≤ rowBudget.total + J * rowBudget.total := Nat.add_le_add hl hb
      _ = (J+1) * rowBudget.total := by rw [Nat.succ_mul, Nat.add_comm]
      _ ≤ (2*J) * rowBudget.total := Nat.mul_le_mul_right _ (by omega)
      _ = J * (2*rowBudget.total) := by ring
      _ ≤ J * ((2*C) * (J + Q cfg w H + 1)^e) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hbudget)
      _ ≤ _ := fixed_majorant cfg.a cfg.k0 J (Q cfg w H) (2*C) e hk (Q_le cfg w H)

/-- The machine, encodings, stage classifier and polynomial constants
are shared by all words and deadlines. The local simulation premises
express the remaining compiler and primitive cost obligations. -/
theorem fixed_recognizer_poly (cfg : Recognizer net) (valid : cfg.Valid) (hk : 1 ≤ cfg.k0)
    (tm : Turing.FinTM2) (_finiteAlphabets : ∀ k, Finite (tm.Γ k))
    (input : Option Bool ↪ tm.Γ tm.k₀) (output : Bool ↪ tm.Γ tm.k₁)
    (classify : tm.Cfg → Phase) (C e : ℕ)
    (represents : (w : List Bool) → (H : ℕ) → {i : ℕ} → Prefix net i → tm.Cfg → Prop)
    (rowBudget : List Bool → ℕ → Counts)
    (hentry : ∀ w H, represents w H (start (net := net)) (Turing.initList tm ((windowInput w H).map input)))
    (hrow : ∀ (w : List Bool) (H : ℕ) (i : ℕ), i < windowLength w H →
      ∀ (before : Prefix net i) (after : Prefix net (i+1)) src,
        step cfg w before = some after → represents w H before src →
        ∃ dst ticks, Runs tm.step src dst ticks ∧ represents w H after dst ∧
          (tally (phaseAt tm.step classify src) ticks).Fits (rowBudget w H))
    (hfinish : ∀ w H (out : Prefix net (windowLength w H)) src, represents w H out src →
      ∃ ticks ≤ (rowBudget w H).total, Runs tm.step src (Turing.haltList tm [output out.accepted]) ticks)
    (hbudget : ∀ w H, (rowBudget w H).total ≤ C * (windowLength w H + Q cfg w H + 1)^e) :
    ∀ w H, Nonempty (Turing.TM2OutputsInTime tm ((windowInput w H).map input)
      (some [output (finiteWindowHit cfg w H)])
      ((2*C) * (1+cfg.a*2^cfg.k0)^e * (windowLength w H + 1)^(1+cfg.k0*e))) := by
  intro w H
  exact fixed_window_poly cfg valid hk tm input output w H C e classify (represents w H)
    (rowBudget w H) (hentry w H) (hrow w H) (hfinish w H) (hbudget w H)

end FixedMachine

section PositionBudget

open PEJ6CertifiedPositionWindow (positionCoefficient positionCoefficient_pos windowLogBits_le)

theorem geometric_position_iterations {d L : ℕ} {net : Fin L → LayerWeights d}
    (cfg : Recognizer net) (w : List Bool) (H : ℕ) (B : ℚ) (hB : 1 < B)
    (hm : cfg.encoding = .geometric B) (i : ℕ) (hi : i < windowLength w H) :
    let C := positionCoefficient net cfg.eps
      (PEJ6StandardOnlineTrajectory.standardBaseline (standardModel cfg w) B)
    let cap := PELogSeries.termCap B
      (Q cfg w H + (Nat.clog 2 (2*C) + 3*Nat.clog 2 (windowLength w H+1)))
    ∃ actual, (position cfg w).evaluate cfg.a cfg.k0 w.length i = some actual ∧
      actual.work.tailChecks = actual.work.seriesTerms + 1 ∧
      actual.work.seriesTerms ≤ cap ∧
      ∀ k ≤ actual.work.seriesTerms,
        let z := PELogSeries.argument B
        let p := PEJ11ProductSum.productSum z.num.toNat z.den k
        let width := PEJ11ProductSum.stepBits z.den cap * cap + 1
        p.1 < 2^width ∧ p.2 < 2^width := by
  let C := positionCoefficient net cfg.eps
    (PEJ6StandardOnlineTrajectory.standardBaseline (standardModel cfg w) B)
  let q := rowPrecision cfg.a cfg.k0 w.length (i+1)
  let b := peLogBits q (i+1) (C : ℚ)
  have hC : 0 < C := positionCoefficient_pos net cfg.eps _
  have hq : q ≤ Q cfg w H := rowPrecision_le_Q cfg w H (Nat.succ_le_of_lt hi)
  have hb : b ≤ q + (Nat.clog 2 (2*C) + 3*Nat.clog 2 (i+2)) :=
    windowLogBits_le q (i+1) C hC
  have hlog : Nat.clog 2 (i+2) ≤ Nat.clog 2 (windowLength w H+1) :=
    Nat.clog_mono_right _ (by omega)
  have hcap : PELogSeries.terms B hB b ≤
      PELogSeries.termCap B
        (Q cfg w H + (Nat.clog 2 (2*C) + 3*Nat.clog 2 (windowLength w H+1))) :=
    (PELogSeries.terms_le_cap B hB b).trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨actual, hr, hw⟩ := Position.evaluate_geometric_work B C cfg.a cfg.k0 w.length i hB
  have hpos : position cfg w = .geometric B C := by simp [position, hm, C]
  dsimp only
  rw [hpos]
  have hterms : actual.work.seriesTerms ≤ PELogSeries.termCap B
      (Q cfg w H + (Nat.clog 2 (2*C) + 3*Nat.clog 2 (windowLength w H+1))) := by
    simpa only [hw] using hcap
  refine ⟨actual, hr, by rw [hw], hterms, ?_⟩
  intro k hk
  let z := PELogSeries.argument B
  obtain ⟨hz, hlt⟩ := PELogSeries.argument_bounds B hB
  have hn : 0 ≤ z.num := Rat.num_nonneg.mpr hz.le
  have hquot : (z.num.toNat : ℚ) / (z.den : ℚ) = z := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Rat.num_div_den]
  have hv : (0 : ℚ) < z.den := by exact_mod_cast z.den_pos
  have huv : z.num.toNat < z.den := by
    exact_mod_cast (show (z.num.toNat : ℚ) < z.den from
      (div_lt_iff₀ hv).mp (hquot.trans_lt hlt) |>.trans_eq (one_mul _))
  exact PEJ11ProductSum.productSum_width z.num.toNat z.den _ k huv.le (hk.trans hterms)

end PositionBudget

section Checks

private def noLayers : Fin 0 → LayerWeights 1 := Fin.elim0

private def test (mode : PositionalEncoding) (threshold : ℚ) : Recognizer noLayers where
  embedding token _ := if token.val = 0 then 9 else if token.val = 1 then 3 else 1/2
  bias := fun j => Fin.elim0 j
  eps := 1
  a := 1
  k0 := 1
  dmax := 1
  encoding := mode
  coordinate := 0
  threshold := threshold

#guard windowInput [] 0 == [none]
#guard finiteWindowHit (test .none (1/2)) [] 0
#guard !finiteWindowHit (test .none 1) [false] 0
#guard (runWindow (test .none (1/2)) [false] 2).any
  (fun out => out.accepted && out.observations == 3 && 0 < out.observationWork.chargedReads)
#guard (runWindow (test (.geometric (33/31)) (-1)) [] 1).any
  (fun out => out.accepted && out.observations == 2 && 0 < out.live.positionWork.tailChecks)

end Checks

#print axioms thresholdLE_spec
#print axioms thresholdScans_le
#print axioms compareHidden_words
#print axioms compareHidden_framed
#print axioms observe_framed
#print axioms Q_eq_sup
#print axioms Q_le
#print axioms reference_eq_standard
#print axioms runPrefix_same_online
#print axioms runPrefix_cache_preserved
#print axioms runWindow_accepts_iff
#print axioms runHead_measured_entry
#print axioms runWindow_bitTime_le
#print axioms fixed_recognizer_poly
#print axioms geometric_position_iterations
#print axioms finiteWindowHit_mono

/-- Connect the generic coordinate observer to the fixed layout used by
the geometric construction, using the decoded rows of the same replay. -/
theorem finiteWindowHit_eq_observation {p L : ℕ} {net : Fin L → LayerWeights (p+p)}
    (cfg : Recognizer net) (w : List Bool) (valid : cfg.Valid) (H : ℕ)
    (layout : PECleanup.Layout p) (lane : cfg.coordinate = Fin.castAdd p layout.accept)
    (y : ℕ → Fin (p+p) → ℚ)
    (decoded : ∀ s ≤ H, ∃ ref, reference cfg w (eosRow w+s) = some ref ∧
      ref.hidden = some (y (eosRow w+s))) :
    finiteWindowHit cfg w H = PEObservation.acceptsThrough layout y w.length H cfg.threshold := by
  apply Bool.eq_iff_iff.mpr
  rw [finiteWindowHit_iff cfg w valid, PEObservation.acceptsThrough_iff]
  constructor
  · rintro ⟨s, hs, hit⟩
    obtain ⟨ref, hr, hx⟩ := decoded s hs
    have ht := (referenceHit_of_hidden cfg w _ hr hx).1 hit
    exact ⟨s, hs, by simpa only [lane, eosRow, PEObservation.readout] using ht⟩
  · rintro ⟨s, hs, hit⟩
    obtain ⟨ref, hr, hx⟩ := decoded s hs
    exact ⟨s, hs, (referenceHit_of_hidden cfg w _ hr hx).2
      (by simpa only [lane, eosRow, PEObservation.readout] using hit)⟩

#print axioms finiteWindowHit_eq_observation

section PositionFraction

open PEJ6CertifiedPositionWindow (positionCoefficient)

/-- The reduced scalar actually returned by the J.11 evaluator fits the
unreduced signed numerator and positive denominator. The same order of
the real call determines the product-sum registers in this bound. -/
theorem geometric_position_fraction {d L : ℕ} {net : Fin L → LayerWeights d}
    (cfg : Recognizer net) (w : List Bool) (B : ℚ) (hB : 1 < B)
    (hm : cfg.encoding = .geometric B) (i : ℕ) {actual : PEJ5FramedOnlineEvaluator.PositionResult}
    (h : (position cfg w).evaluate cfg.a cfg.k0 w.length i = some actual) :
    let z := PELogSeries.argument B
    let p := PEJ11ProductSum.productSum z.num.toNat z.den actual.work.seriesTerms
    0 < p.2 ∧ actual.offset = mkRat (-(i*p.1 : ℕ) : ℤ) p.2 ∧
      actual.offset.num.natAbs ≤ i*p.1 ∧ actual.offset.den ≤ p.2 := by
  let C := positionCoefficient net cfg.eps
    (PEJ6StandardOnlineTrajectory.standardBaseline (standardModel cfg w) B)
  let b := peLogBits (rowPrecision cfg.a cfg.k0 w.length (i+1)) (i+1) (C : ℚ)
  let order := PELogSeries.terms B hB b
  let z := PELogSeries.argument B
  let p := PEJ11ProductSum.productSum z.num.toNat z.den order
  have hcalc : (position cfg w).evaluate cfg.a cfg.k0 w.length i =
      some ⟨-((i : ℚ)*((p.1 : ℚ)/(p.2 : ℚ))), ⟨order+1, order⟩⟩ := by
    simp [position, hm, Position.evaluate, PEJ11FirstStop.firstStop_eq_terms B hB, C, b, order, z, p]
  cases Option.some.inj (hcalc.symm.trans h)
  change 0 < p.2 ∧ -((i : ℚ)*((p.1 : ℚ)/(p.2 : ℚ))) = mkRat (-(i*p.1 : ℕ) : ℤ) p.2 ∧ _ ∧ _
  have hden : 0 < p.2 := (PEJ11ProductSum.productSum_value _ _ _ z.den_pos).1
  have hrat : -((i : ℚ)*((p.1 : ℚ)/(p.2 : ℚ))) = mkRat (-(i*p.1 : ℕ) : ℤ) p.2 := by
    rw [Rat.mkRat_eq_div]
    push_cast
    ring
  refine ⟨hden, hrat, ?_, ?_⟩
  · rw [hrat, Rat.num_mkRat, if_neg hden.ne']
    have hw : (-(↑(i*p.1) : ℤ)).natAbs = i*p.1 := by
      exact Int.natAbs_neg (↑(i*p.1) : ℤ)
    exact (Int.natAbs_ediv_le_natAbs _ _).trans_eq hw
  · rw [hrat, Rat.den_mkRat, if_neg hden.ne']
    exact Nat.div_le_self _ _

end PositionFraction

#print axioms geometric_position_fraction

end CoconutDecember.PEJ5WindowMachineTime

namespace CoconutDecember.PEJ5WindowMachineTime.EntryMachine

open Turing
open PEJ5WindowMachineTime.MachineCost (Runs)

inductive Port where
  | input | temporary | word | deadline
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.input, .temporary, .word, .deadline}, fun tag => by cases tag <;> decide⟩

inductive PC where
  | word | restoreWord | deadline | restoreDeadline
  deriving DecidableEq

instance : Fintype PC :=
  ⟨{.word, .restoreWord, .deadline, .restoreDeadline}, fun tag => by cases tag <;> decide⟩

abbrev Symbol := Option Bool
abbrev Ports (A : Type) := Port ⊕ A
abbrev Labels (L : Type) := PC ⊕ L
abbrev Register (S : Type) := Option Symbol × S
abbrev Stmt (A L S : Type) := TM2.Stmt (fun _ : Ports A => Symbol) (Labels L) (Register S)
abbrev Config (A L S : Type) := TM2.Cfg (fun _ : Ports A => Symbol) (Labels L) (Register S)

variable {A L S : Type}

private def jump (l : Labels L) : Stmt A L S :=
  .load (fun s => (none,s.2)) (.goto (fun _ => l))

private def copyBit (destination : Port) (again : PC) : Stmt A L S :=
  .push (.inl destination) (fun s => s.1.getD none) (jump (.inl again))

/-- A transition pops a single source cell and pushes at most one destination
cell. The first none-tag is the separator. A missing separator or a repeated
separator sends control to the caller's malformed-input label. -/
def instruction (ready reject : L) : PC → Stmt A L S
  | .word =>
    .pop (.inl .input) (fun s c => (c,s.2)) <|
      .branch (fun s => s.1.isSome)
        (.branch (fun s => s.1.join.isSome) (copyBit .temporary .word)
          (jump (.inl .restoreWord)))
        (jump (.inr reject))
  | .restoreWord =>
    .pop (.inl .temporary) (fun s c => (c,s.2)) <|
      .branch (fun s => s.1.isSome) (copyBit .word .restoreWord) (jump (.inl .deadline))
  | .deadline =>
    .pop (.inl .input) (fun s c => (c,s.2)) <|
      .branch (fun s => s.1.isSome)
        (.branch (fun s => s.1.join.isSome) (copyBit .temporary .deadline) (jump (.inr reject)))
        (jump (.inl .restoreDeadline))
  | .restoreDeadline =>
    .pop (.inl .temporary) (fun s c => (c,s.2)) <|
      .branch (fun s => s.1.isSome) (copyBit .deadline .restoreDeadline) (jump (.inr ready))

def program (ready reject : L) (next : L → Stmt A L S) : Labels L → Stmt A L S :=
  Sum.elim (instruction ready reject) next

def tapeContents (raw tmp w h : List Symbol) (more : A → List Symbol) : Ports A → List Symbol
  | .inl .input => raw
  | .inl .temporary => tmp
  | .inl .word => w
  | .inl .deadline => h
  | .inr a => more a

def config (l : Labels L) (s : S) (raw tmp w h : List Symbol) (more : A → List Symbol) :
    Config A L S := ⟨some l, (none,s), tapeContents raw tmp w h more⟩

variable [DecidableEq A]

private theorem put_input (raw tmp w h xs : List Symbol) (more : A → List Symbol) :
    Function.update (tapeContents raw tmp w h more) (.inl .input) xs = tapeContents xs tmp w h more := by
  funext k
  rcases k with p | a
  · cases p <;> simp [tapeContents, Function.update]
  · simp [tapeContents, Function.update]

private theorem put_tmp (raw tmp w h xs : List Symbol) (more : A → List Symbol) :
    Function.update (tapeContents raw tmp w h more) (.inl .temporary) xs = tapeContents raw xs w h more := by
  funext k
  rcases k with p | a
  · cases p <;> simp [tapeContents, Function.update]
  · simp [tapeContents, Function.update]

private theorem put_word (raw tmp w h xs : List Symbol) (more : A → List Symbol) :
    Function.update (tapeContents raw tmp w h more) (.inl .word) xs = tapeContents raw tmp xs h more := by
  funext k
  rcases k with p | a
  · cases p <;> simp [tapeContents, Function.update]
  · simp [tapeContents, Function.update]

private theorem put_deadline (raw tmp w h xs : List Symbol) (more : A → List Symbol) :
    Function.update (tapeContents raw tmp w h more) (.inl .deadline) xs = tapeContents raw tmp w xs more := by
  funext k
  rcases k with p | a
  · cases p <;> simp [tapeContents, Function.update]
  · simp [tapeContents, Function.update]

private theorem runs_then {X : Type} (step : X → Option X) {x y z : X} {a b : Nat}
    (h₁ : Runs step x y a) (h₂ : Runs step y z b) : Runs step x z (b+a) := by
  unfold Runs at *
  rw [Function.iterate_add_apply, h₁]
  exact h₂

private theorem runs_one {X : Type} (step : X → Option X) {x y : X}
    (h : step x = some y) : Runs step x y 1 := h

/-- Read one source cell. A payload `none` is copied just like either Boolean;
the additional outer option distinguishes the empty stack. -/
def reverseInstruction (source target : Ports A) (again done : Labels L) : Stmt A L S :=
  .pop source (fun saved cell => (cell,saved.2)) <|
    .branch (fun saved => saved.1.isSome)
      (.push target (fun saved => saved.1.getD none) (jump again))
      (jump done)

/-- Replace two designated tapes of an otherwise arbitrary workspace. -/
def transferStacks (source target : Ports A) (base : Ports A → List Symbol)
    (xs ys : List Symbol) : Ports A → List Symbol :=
  Function.update (Function.update base source xs) target ys

private theorem transfer_get_source (source target : Ports A) (hd : source ≠ target)
    (base : Ports A → List Symbol) (xs ys : List Symbol) :
    transferStacks source target base xs ys source = xs := by
  simp [transferStacks, hd]

private theorem transfer_get_target (source target : Ports A)
    (base : Ports A → List Symbol) (xs ys : List Symbol) :
    transferStacks source target base xs ys target = ys := by
  simp [transferStacks]

private theorem transfer_put_source (source target : Ports A) (hd : source ≠ target)
    (base : Ports A → List Symbol) (xs ys zs : List Symbol) :
    Function.update (transferStacks source target base xs ys) source zs =
      transferStacks source target base zs ys := by
  funext k
  by_cases hs : k = source <;> by_cases ht : k = target <;> simp_all [transferStacks]

private theorem transfer_put_target (source target : Ports A)
    (base : Ports A → List Symbol) (xs ys zs : List Symbol) :
    Function.update (transferStacks source target base xs ys) target zs =
      transferStacks source target base xs zs := by
  simp [transferStacks]

def transferConfig (source target : Ports A) (label : Labels L) (s : S)
    (base : Ports A → List Symbol) (xs ys : List Symbol) : Config A L S :=
  ⟨some label,(none,s),transferStacks source target base xs ys⟩

/-- Each populated source cell transfers in one step. The final empty-stack
test jumps to `done` and contributes one step. The data register and all
unrelated stacks are preserved. -/
theorem reverseRuns (table : Labels L → Stmt A L S) (source target : Ports A)
    (again done : Labels L) (hd : source ≠ target)
    (hcode : table again = reverseInstruction source target again done)
    (s : S) (base : Ports A → List Symbol) (xs ys : List Symbol) :
    Runs (TM2.step table) (transferConfig source target again s base xs ys)
      (transferConfig source target done s base [] (xs.reverse ++ ys)) (xs.length+1) := by
  induction xs generalizing ys with
  | nil =>
    apply runs_one
    simp [transferConfig, TM2.step, hcode, reverseInstruction, TM2.stepAux, jump,
      transfer_get_source source target hd, transfer_put_source source target hd]
  | cons x xs ih =>
    have one : TM2.step table (transferConfig source target again s base (x::xs) ys) =
        some (transferConfig source target again s base xs (x::ys)) := by
      simp [transferConfig, TM2.step, hcode, reverseInstruction, TM2.stepAux, jump,
        transfer_get_source source target hd, transfer_put_source source target hd,
        transfer_get_target, transfer_put_target]
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      runs_then _ (runs_one _ one) (ih (x::ys))


section Parsing

variable (ready reject : L) (next : L → Stmt A L S) (s : S) (more : A → List Symbol)

private abbrev tick := TM2.step (program ready reject next)

private theorem word_bit (b : Bool) (raw tmp w h : List Symbol) :
    tick ready reject next (config (.inl .word) s (some b::raw) tmp w h more) =
      some (config (.inl .word) s raw (some b::tmp) w h more) := by
  simp [tick, config, program, instruction, TM2.stepAux, copyBit, jump, Option.join, Option.bind,
    tapeContents, put_input, put_tmp]

private theorem word_sep (raw tmp w h : List Symbol) :
    tick ready reject next (config (.inl .word) s (none::raw) tmp w h more) =
      some (config (.inl .restoreWord) s raw tmp w h more) := by
  simp [tick, config, program, instruction, TM2.stepAux, copyBit, jump, Option.join, Option.bind,
    tapeContents, put_input, put_tmp]

private theorem word_restore_bit (b : Symbol) (raw tmp w h : List Symbol) :
    tick ready reject next (config (.inl .restoreWord) s raw (b::tmp) w h more) =
      some (config (.inl .restoreWord) s raw tmp (b::w) h more) := by
  simp [tick, config, program, instruction, TM2.stepAux, copyBit, jump,
    tapeContents, put_tmp, put_word]

private theorem word_restore_end (raw w h : List Symbol) :
    tick ready reject next (config (.inl .restoreWord) s raw [] w h more) =
      some (config (.inl .deadline) s raw [] w h more) := by
  simp [tick, config, program, instruction, TM2.stepAux, copyBit, jump,
    tapeContents, put_tmp, put_word]

private theorem deadline_bit (b : Bool) (raw tmp w h : List Symbol) :
    tick ready reject next (config (.inl .deadline) s (some b::raw) tmp w h more) =
      some (config (.inl .deadline) s raw (some b::tmp) w h more) := by
  simp [tick, config, program, instruction, TM2.stepAux, copyBit, jump, Option.join, Option.bind,
    tapeContents, put_input, put_tmp]

private theorem deadline_end (tmp w h : List Symbol) :
    tick ready reject next (config (.inl .deadline) s [] tmp w h more) =
      some (config (.inl .restoreDeadline) s [] tmp w h more) := by
  simp [tick, config, program, instruction, TM2.stepAux, copyBit, jump, Option.join, Option.bind,
    tapeContents, put_input, put_tmp]

private theorem deadline_restore_bit (b : Symbol) (raw tmp w h : List Symbol) :
    tick ready reject next (config (.inl .restoreDeadline) s raw (b::tmp) w h more) =
      some (config (.inl .restoreDeadline) s raw tmp w (b::h) more) := by
  simp [tick, config, program, instruction, TM2.stepAux, copyBit, jump,
    tapeContents, put_tmp, put_deadline]

private theorem deadline_restore_end (raw w h : List Symbol) :
    tick ready reject next (config (.inl .restoreDeadline) s raw [] w h more) =
      some (config (.inr ready) s raw [] w h more) := by
  simp [tick, config, program, instruction, TM2.stepAux, copyBit, jump,
    tapeContents, put_tmp, put_deadline]

private theorem word_scan (ws : List Bool) (raw tmp w h : List Symbol) :
    Runs (tick ready reject next)
      (config (.inl .word) s (ws.map some ++ none::raw) tmp w h more)
      (config (.inl .restoreWord) s raw (ws.reverse.map some ++ tmp) w h more) (ws.length+1) := by
  induction ws generalizing tmp with
  | nil => exact runs_one _ (word_sep ready reject next s more raw tmp w h)
  | cons b bs ih =>
    have first := runs_one _ (word_bit ready reject next s more b (bs.map some ++ none::raw) tmp w h)
    have rest := ih (some b :: tmp)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using runs_then _ first rest

theorem word_restore (bits : List Symbol) (raw w h : List Symbol) :
    Runs (tick ready reject next)
      (config (.inl .restoreWord) s raw bits w h more)
      (config (.inl .deadline) s raw [] (bits.reverse ++ w) h more) (bits.length+1) := by
  induction bits generalizing w with
  | nil => exact runs_one _ (word_restore_end ready reject next s more raw w h)
  | cons b bs ih =>
    have first := runs_one _ (word_restore_bit ready reject next s more b raw bs w h)
    have rest := ih (b :: w)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using runs_then _ first rest

private theorem deadline_scan (hs : List Bool) (tmp w h : List Symbol) :
    Runs (tick ready reject next)
      (config (.inl .deadline) s (hs.map some) tmp w h more)
      (config (.inl .restoreDeadline) s [] (hs.reverse.map some ++ tmp) w h more) (hs.length+1) := by
  induction hs generalizing tmp with
  | nil => exact runs_one _ (deadline_end ready reject next s more tmp w h)
  | cons b bs ih =>
    have first := runs_one _ (deadline_bit ready reject next s more b (bs.map some) tmp w h)
    have rest := ih (some b :: tmp)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using runs_then _ first rest

theorem deadline_restore (bits : List Symbol) (raw w h : List Symbol) :
    Runs (tick ready reject next)
      (config (.inl .restoreDeadline) s raw bits w h more)
      (config (.inr ready) s raw [] w (bits.reverse ++ h) more) (bits.length+1) := by
  induction bits generalizing h with
  | nil => exact runs_one _ (deadline_restore_end ready reject next s more raw w h)
  | cons b bs ih =>
    have first := runs_one _ (deadline_restore_bit ready reject next s more b raw bs w h)
    have rest := ih (b :: h)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using runs_then _ first rest

/-- Parse an arbitrary deadline bit stream, preserving every bit. The input and
temporary stacks are exhausted, and the caller's additional stacks and
saved register are preserved. -/
theorem parse_wire (ws hs : List Bool) :
    Runs (TM2.step (program ready reject next))
      (config (.inl .word) s (ws.map some ++ none::hs.map some) [] [] [] more)
      (config (.inr ready) s [] [] (ws.map some) (hs.map some) more)
      (2*(ws.length+hs.length)+4) := by
  have a := word_scan ready reject next s more ws (hs.map some) [] [] []
  have b := word_restore ready reject next s more (ws.reverse.map some) (hs.map some) [] []
  have c := deadline_scan ready reject next s more hs [] (ws.map some) []
  have d := deadline_restore ready reject next s more (hs.reverse.map some) [] (ws.map some) []
  simp only [List.append_nil, List.length_map, List.length_reverse, ← List.map_reverse,
    List.reverse_reverse] at a b c d
  convert runs_then _ a (runs_then _ b (runs_then _ c d)) using 1
  omega

end Parsing

variable [Fintype A] [Fintype L] [Fintype S]

/-- A fixed stack machine with the four parsing labels and the caller's
continuation table. The output stack is one of the continuation stacks. -/
def machine (ready reject : L) (next : L → Stmt A L S) (out : A) (initial : S) : FinTM2 where
  K := Ports A
  kDecidableEq := inferInstanceAs (DecidableEq (Port ⊕ A))
  k₀ := .inl .input
  k₁ := .inr out
  Γ _ := Symbol
  Λ := Labels L
  main := .inl .word
  σ := Register S
  initialState := (none,initial)
  m := program ready reject next

theorem initial_eq (ready reject : L) (next : L → Stmt A L S) (out : A) (initial : S) (raw : List Symbol) :
    initList (machine ready reject next out initial) raw =
      config (.inl .word) initial raw [] [] [] (fun _ => []) := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  rcases k with p | a
  · cases p <;> simp [machine, tapeContents]
    rfl
  · simp [machine, tapeContents]

theorem machine_step (ready reject : L) (next : L → Stmt A L S) (out : A) (initial : S) :
    (machine ready reject next out initial).step = TM2.step (program ready reject next) := by
  unfold FinTM2.step
  congr 1

theorem windowMachine_entry (ready reject : L) (next : L → Stmt A L S) (out : A) (initial : S)
    (w : List Bool) (H : Nat) :
    let tm := machine ready reject next out initial
    Runs tm.step (initList tm (windowInput w H))
      (config (.inr ready) initial [] [] (w.map some) (H.bits.map some) (fun _ => []))
      (2*(w.length+H.bits.length)+4) := by
  dsimp only
  rw [initial_eq, machine_step]
  change Runs (TM2.step (program ready reject next))
    (config (.inl .word) initial (windowInput w H) [] [] [] (fun _ => []))
    (config (.inr ready) initial [] [] (w.map some) (H.bits.map some) (fun _ => [])) _
  simp only [windowInput, List.append_assoc, List.singleton_append]
  exact parse_wire ready reject next initial (fun _ => []) w H.bits

section Test

private def testMachine := machine true false (fun _ : Bool => .halt) () ()

private def inspectWire (raw : List Symbol) (ticks : Nat) :
    Option (Option (Labels Bool) × List Symbol × List Symbol × List Symbol × List Symbol) := do
  let state ← (fun x : Option testMachine.Cfg => x.bind testMachine.step)^[ticks]
    (some (Turing.initList testMachine raw))
  return (state.l,state.stk (.inl .input),state.stk (.inl .temporary),
    state.stk (.inl .word),state.stk (.inl .deadline))

#guard inspectWire (windowInput [] 0) 4 == some (some (.inr true),[],[],[],[])
#guard inspectWire (windowInput [true,false] 6) 14 ==
  some (some (.inr true),[],[],[some true,some false],[some false,some true,some true])
#guard inspectWire [some false,none,some true,some false,some false] 12 ==
  some (some (.inr true),[],[],[some false],[some true,some false,some false])
#guard (inspectWire [] 1).map Prod.fst == some (some (.inr false))
#guard (inspectWire [none,none] 3).map Prod.fst == some (some (.inr false))

end Test

#print axioms reverseRuns
#print axioms parse_wire
#print axioms initial_eq
#print axioms machine_step
#print axioms windowMachine_entry

end CoconutDecember.PEJ5WindowMachineTime.EntryMachine

namespace CoconutDecember.PEJ5WindowMachineTime.EntryMachine.RawEvent

open Turing
open PEJ5WindowMachineTime
open PEJ5WindowMachineTime.MachineCost (Runs)

variable {A L S : Type}

/-- Two little-endian tagged cells are used for each of the four fixed
embedding-table indices. -/
def tokenCode (token : Fin 4) : List Symbol :=
  [some (token.val.testBit 0), some (token.val.testBit 1)]

def bitToken (b : Bool) : Fin 4 := if b then 2 else 1

theorem tokenCode_bit (b : Bool) : tokenCode (bitToken b) = [some (!b),some b] := by
  cases b <;> rfl

theorem tokenCode_bos : tokenCode 0 = [some false,some false] := rfl

theorem tokenCode_eos : tokenCode 3 = [some true,some true] := rfl

/-- Consume at most two old event cells and install the low bit followed
by the high bit. The source bit register is cleared at the jump. -/
private def install (event : A) (lo hi : Register S → Bool) (go : Labels L) : Stmt A L S :=
  .pop (.inr event) (fun s _ => s) <| .pop (.inr event) (fun s _ => s) <|
    .push (.inr event) (fun s => some (hi s)) <| .push (.inr event) (fun s => some (lo s)) <|
      .load (fun s => (none,s.2)) (.goto (fun _ => go))

/-- The outer pop option detects end-of-input. A separator in the parsed
word is malformed and branches to the caller's failure label. -/
def instruction (event : A) (bitNext eosNext reject : Labels L) : Stmt A L S :=
  .pop (.inl .word) (fun saved head => (head,saved.2)) <|
    .branch (fun saved => saved.1.isSome)
      (.branch (fun saved => saved.1.join.isSome)
        (install event (fun saved => !saved.1.join.getD false)
          (fun saved => saved.1.join.getD false) bitNext)
        (.load (fun saved => (none,saved.2)) (.goto (fun _ => reject))))
      (install event (fun _ => true) (fun _ => true) eosNext)

variable [DecidableEq A]

section Execution

variable (table : Labels L → Stmt A L S) (event : A) (atPC bitNext eosNext reject : Labels L)
  (hcode : table atPC = instruction event bitNext eosNext reject)

private theorem drop_pair {α : Type} (xs : List α) : xs.drop 2 = xs.tail.tail := by
  cases xs with
  | nil => rfl
  | cons x xs => cases xs <;> rfl

include hcode

/-- Emit the input-bit token while preserving every other stack, including
the parsed deadline and existing caches. -/
theorem step_bit (s : S) (base : Ports A → List Symbol) (b : Bool) (remaining : List Symbol)
    (hw : base (.inl .word) = some b :: remaining) :
    TM2.step table ⟨some atPC,(none,s),base⟩ =
      some ⟨some bitNext,(none,s),Function.update (Function.update base (.inl .word) remaining)
        (.inr event) (tokenCode (bitToken b) ++ (base (.inr event)).drop 2)⟩ := by
  rw [tokenCode_bit]
  cases b <;> simp [TM2.step, hcode, instruction, install, TM2.stepAux, hw, Option.join,
    drop_pair, Function.update_self]

/-- End-of-input is inspected in place, and the newly written token is
EOS for both an empty and a nonempty prompt. -/
theorem step_eos (s : S) (base : Ports A → List Symbol) (hw : base (.inl .word) = []) :
    TM2.step table ⟨some atPC,(none,s),base⟩ =
      some ⟨some eosNext,(none,s),Function.update base (.inr event)
        (tokenCode 3 ++ (base (.inr event)).drop 2)⟩ := by
  have same : Function.update base (.inl .word) [] = base := by
    rw [← hw]
    exact Function.update_eq_self _ _
  simp [TM2.step, hcode, instruction, install, TM2.stepAux, hw, same,
    tokenCode_eos, drop_pair, Function.update_self]

theorem step_malformed (s : S) (base : Ports A → List Symbol) (remaining : List Symbol)
    (hw : base (.inl .word) = none :: remaining) :
    TM2.step table ⟨some atPC,(none,s),base⟩ =
      some ⟨some reject,(none,s),Function.update base (.inl .word) remaining⟩ := by
  simp [TM2.step, hcode, instruction, TM2.stepAux, hw, Option.join]

end Execution

private theorem runs_head {X : Type} (f : X → Option X) {x y z : X} {n : Nat}
    (first : f x = some y) (rest : Runs f y z n) : Runs f x z (n+1) := by
  unfold Runs at *
  rw [Function.iterate_succ_apply]
  simpa only [Option.bind_some, first] using rest

/-- When the caller elects to rescan immediately, the same control table
reads all pending raw bits and reaches the EOS continuation after exactly
one transition per remaining token, including EOS. The event buffer may
already contain the BOS event. -/
theorem run_word (table : Labels L → Stmt A L S) (event : A) (scan eosNext reject : Labels L)
    (hcode : table scan = instruction event scan eosNext reject)
    (s : S) (w : List Bool) (base : Ports A → List Symbol) (hw : base (.inl .word) = w.map some) :
    Runs (TM2.step table) ⟨some scan,(none,s),base⟩
      ⟨some eosNext,(none,s),Function.update (Function.update base (.inl .word) [])
        (.inr event) (tokenCode 3 ++ (base (.inr event)).drop 2)⟩ (w.length+1) := by
  induction w generalizing base with
  | nil =>
    have same : Function.update base (.inl .word) [] = base := by
      rw [show [] = base (.inl .word) from hw.symm]
      exact Function.update_eq_self _ _
    rw [same]
    exact step_eos table event scan scan eosNext reject hcode s base hw
  | cons b rest ih =>
    let after := Function.update (Function.update base (.inl .word) (rest.map some))
      (.inr event) (tokenCode (bitToken b) ++ (base (.inr event)).drop 2)
    have hw' : after (.inl .word) = rest.map some := by simp [after, Function.update]
    have continuation := ih after hw'
    have endStacks : Function.update (Function.update after (.inl .word) [])
        (.inr event) (tokenCode 3 ++ (after (.inr event)).drop 2) =
      Function.update (Function.update base (.inl .word) []) (.inr event)
        (tokenCode 3 ++ (base (.inr event)).drop 2) := by
      funext k
      rcases k with p | a
      · cases p <;> simp [after, Function.update, tokenCode_bit]
      · by_cases he : a = event <;> simp [after, Function.update, he, tokenCode_bit]
    rw [endStacks] at continuation
    exact runs_head _ (step_bit table event scan scan eosNext reject hcode s base b _ hw) continuation


theorem reference_bit (used rest : List Bool) (b : Bool) :
    events (used ++ b::rest) (used.length+1) = .raw (bitToken b) := by
  simp [events, rawAt, prompt, bitToken, List.map_append, List.append_assoc]

section Checks

private def demoTable (pc : Fin 3) : Stmt Unit (Fin 3) Unit :=
  if pc = 0 then instruction () (.inr 0) (.inr 1) (.inr 2) else .halt

private def demo (w : List Bool) (H further : Nat) :
    Option (Option (Labels (Fin 3)) × List Symbol × List Symbol × List Symbol) := do
  let tm := machine (0 : Fin 3) 2 demoTable () ()
  let clock := 2*(w.length+H.bits.length)+4+further
  let state ← (fun x : Option tm.Cfg => x.bind tm.step)^[clock]
    (some (Turing.initList tm (windowInput w H)))
  return (state.l,state.stk (.inl .word),state.stk (.inr ()),state.stk (.inl .deadline))

#guard demo [] 0 1 == some (some (.inr 1),[],[some true,some true],[])
#guard demo [false,true] 6 1 ==
  some (some (.inr 0),[some true],[some true,some false],[some false,some true,some true])
#guard demo [false,true] 6 2 ==
  some (some (.inr 0),[],[some false,some true],[some false,some true,some true])
#guard demo [false,true] 6 3 ==
  some (some (.inr 1),[],[some true,some true],[some false,some true,some true])

end Checks

#print axioms step_bit
#print axioms step_eos
#print axioms step_malformed
#print axioms reference_bit
#print axioms run_word

end CoconutDecember.PEJ5WindowMachineTime.EntryMachine.RawEvent

namespace CoconutDecember.PEJ5WindowMachineTime.FixedExit

open Turing
open MachineCost (Runs)
attribute [local instance] FinTM2.kFin

/-- Each iteration peeks a fixed list of stacks. On its first nonempty stack
it pops one symbol and dispatches to the same exit label. At the end of the
list it pushes the answer, restores the initial finite state and halts. -/
def scan {K Λ σ : Type} {Γ : K → Type} (out : K) (answer : Γ out) (label : Λ)
    (initial : σ) (mark : Bool → σ) (seen : σ → Bool) :
    List K → TM2.Stmt Γ Λ σ
  | [] => .push out (fun _ => answer) (.load (fun _ => initial) .halt)
  | k :: ks =>
    .peek k (fun _ a => mark a.isSome)
      (.branch seen (.pop k (fun v _ => v) (.goto (fun _ => label)))
        (scan out answer label initial mark seen ks))

private def firstLive {K : Type} {Γ : K → Type} (s : (k : K) → List (Γ k)) : List K → Option K
  | [] => none
  | k :: ks => if (s k).isEmpty then firstLive s ks else some k

private theorem scan_eval {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (out : K) (answer : Γ out) (label : Λ) (initial : σ)
    (mark : Bool → σ) (seen : σ → Bool) (hm : ∀ b, seen (mark b) = b)
    (ks : List K) (v : σ) (s : (k : K) → List (Γ k)) :
    TM2.stepAux (scan out answer label initial mark seen ks) v s =
    match firstLive s ks with
    | some k => ⟨some label, mark true, Function.update s k (s k).tail⟩
    | none => ⟨none, initial, Function.update s out (answer :: s out)⟩ := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih =>
    cases hk : s k with
    | nil => simpa [scan, firstLive, hk, hm] using ih (mark false)
    | cons a t => simp [scan, firstLive, hk, hm]

private theorem firstLive_empty {K : Type} {Γ : K → Type} (s : (k : K) → List (Γ k)) (ks : List K)
    (h : firstLive s ks = none) : ∀ k ∈ ks, s k = [] := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    cases hk : s k with
    | nil =>
      simp only [firstLive, hk, List.isEmpty_nil, if_true] at h
      simpa [hk] using ih h
    | cons a t => simp [firstLive, hk] at h

private theorem firstLive_nonempty {K : Type} {Γ : K → Type} (s : (k : K) → List (Γ k)) (ks : List K)
    {k : K} (h : firstLive s ks = some k) : s k ≠ [] := by
  induction ks with
  | nil => simp [firstLive] at h
  | cons j js ih =>
    cases hj : s j with
    | nil => exact ih (by simpa [firstLive, hj] using h)
    | cons a t =>
      have he : j = k := by simpa [firstLive, hj] using h
      subst j
      simp [hj]

/-- Number of symbols on all stacks, including stale cells on the output stack. -/
def liveCells {K : Type} {Γ : K → Type} [Fintype K] (s : (k : K) → List (Γ k)) : Nat :=
  ∑ k, (s k).length

private theorem pop_cells {K : Type} {Γ : K → Type} [Fintype K] [DecidableEq K]
    (s : (k : K) → List (Γ k)) (k : K) (hk : s k ≠ []) :
    liveCells (Function.update s k (s k).tail) + 1 = liveCells s := by
  unfold liveCells
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
    ← Finset.sum_erase_add _ (fun i => (s i).length) (Finset.mem_univ k)]
  have erase : (∑ i ∈ Finset.univ.erase k, (Function.update s k (s k).tail i).length) =
      ∑ i ∈ Finset.univ.erase k, (s i).length := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [erase, Function.update_self]
  cases h : s k with
  | nil => exact (hk h).elim
  | cons a t => simp [Nat.add_assoc]

/-- Install this statement at each of the two answer labels of the host. -/
def program (tm : FinTM2) (order : List tm.K) (exit : Bool → tm.Λ)
    (mark : Bool → tm.σ) (seen : tm.σ → Bool) (encode : Bool → tm.Γ tm.k₁)
    (answer : Bool) : tm.Stmt :=
  scan tm.k₁ (encode answer) (exit answer) tm.initialState mark seen order

private theorem runs_prepend {C : Type} {tick : C → Option C} {a b c : C} {n : Nat}
    (h : tick a = some b) (r : Runs tick b c n) : Runs tick a c (n + 1) := by
  unfold Runs at *
  rw [Function.iterate_succ_apply]
  change (fun x : Option C => x.bind tick)^[n] (tick a) = some c
  rw [h]
  exact r

/-- This exact exit works on the host machine itself. The finite list
`order` covers every stack. Any prior state and payload stacks are allowed. -/
theorem runs_haltList (tm : FinTM2) (order : List tm.K) (cover : ∀ k, k ∈ order)
    (exit : Bool → tm.Λ) (mark : Bool → tm.σ) (seen : tm.σ → Bool)
    (hm : ∀ b, seen (mark b) = b) (encode : Bool → tm.Γ tm.k₁)
    (installed : ∀ b, tm.m (exit b) = program tm order exit mark seen encode b)
    (b : Bool) (v : tm.σ) (s : (k : tm.K) → List (tm.Γ k)) :
    Runs tm.step ⟨some (exit b), v, s⟩ (haltList tm [encode b]) (liveCells s + 1) := by
  have step := scan_eval tm.k₁ (encode b) (exit b) tm.initialState mark seen hm order v s
  change TM2.stepAux (program tm order exit mark seen encode b) v s = _ at step
  rw [← installed] at step
  cases hf : firstLive s order with
  | none =>
    have he : ∀ k, s k = [] := fun k => firstLive_empty s order hf k (cover k)
    simp only [hf] at step
    have ht : liveCells s = 0 := by simp [liveCells, he]
    rw [ht]
    change some (TM2.stepAux (tm.m (exit b)) v s) = some _
    rw [step]
    congr 1
    unfold haltList
    congr 1
    funext k
    by_cases h : k = tm.k₁
    · subst k
      simp [he]
    · simp [h, he]
  | some k =>
    let t := Function.update s k (s k).tail
    have hcells : liveCells t + 1 = liveCells s :=
      pop_cells s k (firstLive_nonempty s order hf)
    have hnext : tm.step ⟨some (exit b), v, s⟩ = some ⟨some (exit b), mark true, t⟩ := by
      change some (TM2.stepAux (tm.m (exit b)) v s) = some _
      rw [step, hf]
    have rest := runs_haltList tm order cover exit mark seen hm encode installed b (mark true) t
    rw [← hcells]
    exact runs_prepend hnext rest
termination_by liveCells s
decreasing_by
  exact Nat.lt_of_succ_le (pop_cells s k (firstLive_nonempty s order hf)).le

section Machine

variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ]
    (input output : K) [Fintype (Γ input)] (main : Λ) (initial : σ)
    (order : List K) (mark : Bool → σ) (seen : σ → Bool) (encode : Bool → Γ output)
    (body : Λ → TM2.Stmt Γ (Λ ⊕ Bool) σ)

/-- The host and exit are labels of a single machine. An ordinary statement
can call the exit with `.goto (fun state => .inr (accepted state))`. -/
def machine : FinTM2 where
  K := K
  k₀ := input
  k₁ := output
  Γ := Γ
  Λ := Λ ⊕ Bool
  main := .inl main
  σ := σ
  initialState := initial
  m
    | .inl l => body l
    | .inr b => scan output (encode b) (.inr b) initial mark seen order

local notation "M" => machine input output main initial order mark seen encode body

/-- Once the host enters its answer label, the same fixed transition function
reaches the literal output configuration in one tick per old symbol plus one. -/
theorem machine_exit (cover : ∀ k, k ∈ order) (hm : ∀ b, seen (mark b) = b)
    (b : Bool) (v : σ) (s : (k : K) → List (Γ k)) :
    Runs (FinTM2.step M) ⟨some (.inr b), v, s⟩ (haltList M [encode b]) (liveCells s + 1) :=
  runs_haltList M order cover Sum.inr mark seen hm encode (fun _ => rfl) b v s

end Machine

end CoconutDecember.PEJ5WindowMachineTime.FixedExit

namespace CoconutDecember.PEJ5WindowMachineTime.FeedbackSchedule

open Turing EntryMachine
open MachineCost (Runs)

variable {A L S : Type}

/-- Called only after an observation, beginning with EOS. A true payload
buys one more feedback row. Empty stops. All other payloads are malformed. -/
def instruction (counter : Ports A) (feedback reject : Labels L)
    (exit : Bool → Labels L) (accepted : S → Bool) : Stmt A L S :=
  .pop counter (fun s c => (c, s.2))
    (.branch (fun s => s.1.isNone)
      (.load (fun s => (none, s.2)) (.goto (fun s => exit (accepted s.2))))
      (.branch (fun s => s.1 == some (some true))
        (.load (fun s => (none, s.2)) (.goto (fun _ => feedback)))
        (.load (fun s => (none, s.2)) (.goto (fun _ => reject)))))

variable [DecidableEq A]

/-- Install the countdown over an unchanged base of arbitrary live stacks. -/
def frame (counter : Ports A) (base : Ports A → List Symbol) (cells : List Symbol) :
    Ports A → List Symbol :=
  Function.update base counter cells

def atLabel (counter : Ports A) (label : Labels L) (state : S)
    (base : Ports A → List Symbol) (cells : List Symbol) : Config A L S :=
  ⟨some label, (none, state), frame counter base cells⟩

def markers (h : Nat) : List Symbol := List.replicate h (some true)

private theorem thenRuns {C : Type} {tick : C → Option C} {x y z : C} {a b : Nat}
    (hx : Runs tick x y a) (hy : Runs tick y z b) : Runs tick x z (a+b) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, hx]
  exact hy

section
variable (table : Labels L → Stmt A L S) (counter : Ports A)
    (gate feedback reject : Labels L) (exit : Bool → Labels L) (accepted : S → Bool)
    (code : table gate = instruction counter feedback reject exit accepted)
include code

theorem gate_empty (state : S) (base : Ports A → List Symbol) :
    TM2.step table (atLabel counter gate state base (markers 0)) =
      some (atLabel counter (exit (accepted state)) state base []) := by
  simp [markers, atLabel, frame, code, instruction, TM2.stepAux]

theorem gate_feedback (h : Nat) (state : S) (base : Ports A → List Symbol) :
    TM2.step table (atLabel counter gate state base (markers (h+1))) =
      some (atLabel counter feedback state base (markers h)) := by
  simp [markers, List.replicate_succ, atLabel, frame, code, instruction, TM2.stepAux]

theorem gate_reject (bad : Symbol) (hb : bad ≠ some true) (tail : List Symbol)
    (state : S) (base : Ports A → List Symbol) :
    TM2.step table (atLabel counter gate state base (bad :: tail)) =
      some (atLabel counter reject state base tail) := by
  rcases bad with _ | b
  · simp [atLabel, frame, code, instruction, TM2.stepAux]
  · cases b <;> simp_all [atLabel, frame, instruction, TM2.stepAux]

/-- Compose exactly H actual feedback-and-observe segments after EOS with
the gate's H+1 ticks. `state 0` is the already-observed EOS register.
Each segment may change arbitrary data stacks and the acceptance register. -/
theorem gate_interleaved (H : Nat) (state : Nat → S)
    (base : Nat → Ports A → List Symbol) (cost : Nat → Nat)
    (rows : ∀ i < H, Runs (TM2.step table)
      (atLabel counter feedback (state i) (base i) (markers (H - (i+1))))
      (atLabel counter gate (state (i+1)) (base (i+1)) (markers (H - (i+1))))
      (cost i)) :
    Runs (TM2.step table)
      (atLabel counter gate (state 0) (base 0) (markers H))
      (atLabel counter (exit (accepted (state H))) (state H) (base H) [])
      (H + 1 + ∑ i ∈ Finset.range H, cost i) := by
  have prefixes (i : Nat) (hi : i ≤ H) : Runs (TM2.step table)
      (atLabel counter gate (state 0) (base 0) (markers H))
      (atLabel counter gate (state i) (base i) (markers (H-i)))
      (i + ∑ j ∈ Finset.range i, cost j) := by
    induction i with
    | zero => simp [Runs]
    | succ i ih =>
      have hlt : i < H := by omega
      have prev := ih (by omega)
      have one : Runs (TM2.step table)
          (atLabel counter gate (state i) (base i) (markers (H - i)))
          (atLabel counter feedback (state i) (base i) (markers (H - (i+1)))) 1 := by
        rw [show H - i = (H - (i+1)) + 1 by omega]
        exact gate_feedback table counter gate feedback reject exit accepted code _ _ _
      have joined := thenRuns (thenRuns prev one) (rows i hlt)
      rw [Finset.sum_range_succ]
      convert joined using 1
      omega
  have done := prefixes H le_rfl
  simp only [Nat.sub_self] at done
  have finish : Runs (TM2.step table)
      (atLabel counter gate (state H) (base H) (markers 0))
      (atLabel counter (exit (accepted (state H))) (state H) (base H) []) 1 :=
    gate_empty table counter gate feedback reject exit accepted code _ _
  convert thenRuns done finish using 1
  omega

end

end CoconutDecember.PEJ5WindowMachineTime.FeedbackSchedule

namespace CoconutDecember.PEJ5WindowMachineTime.ScheduleChecks

open Turing EntryMachine

abbrev A := Fin 4
abbrev L := Fin 5
abbrev S := Bool
abbrev K := Ports A

def budget : K := .inr 0
def cache : K := .inr 1
def output : K := .inr 2
def hits : K := .inr 3
def gate : Labels L := .inr 0
def feedback : Labels L := .inr 1
def reject : Labels L := .inr 2
def exitPC (b : Bool) : Labels L := .inr (if b then 4 else 3)
def order : List K :=
  [.inl .input, .inl .temporary, .inl .word, .inl .deadline, budget, cache, output, hits]

def body (l : L) : Stmt A L S :=
  if l = 0 then FeedbackSchedule.instruction budget feedback reject exitPC id
  else if l = 1 then
    .pop hits (fun s c => (none, s.2 || c == some (some true)))
      (.push cache (fun _ => some false) (.goto (fun _ => gate)))
  else if l = 2 then .halt
  else FixedExit.scan output (some (decide (l=4))) (.inr l) (none,false)
    (fun flag => (none,flag)) Prod.snd order

def tm : FinTM2 := EntryMachine.machine (0 : L) 2 body 2 false

def start (h : Nat) (flags : List Bool) (eos : Bool) :
    Config A L S :=
  let data : K → List Symbol := fun k =>
    if k = hits then flags.map some
    else if k = cache then [some true, none]
    else if k = output then [some false, none, some false]
    else if k = (.inl .word) then [none]
    else []
  FeedbackSchedule.atLabel budget gate eos data (FeedbackSchedule.markers h)

def run (n : Nat) (c : Config A L S) : Option (Config A L S) :=
  (fun x : Option (Config A L S) => x.bind tm.step)^[n] (some c)

def check (flags : List Bool) (eos : Bool) : Bool := Id.run do
  let h := flags.length
  let c := start h flags eos
  let some emitter := run (2*h+1) c | return false
  let expected := eos || flags.any id
  let some done := run (h+7) emitter | return false
  return emitter.l == some (exitPC expected) && emitter.var == (none,expected) &&
    emitter.stk cache == List.replicate h (some false) ++ [some true, none] &&
    emitter.stk output == [some false, none, some false] && (emitter.stk budget).isEmpty &&
    (emitter.stk hits).isEmpty && emitter.stk (.inl .word) == [none] &&
    done.var == (none,false) && done.l.isNone &&
    order.all (fun k => done.stk k == if k = output then [some expected] else [])

def patterns : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (patterns n).flatMap (fun p => [false::p, true::p])

def cases := (List.range 6).flatMap patterns

#guard cases.length = 63
#guard cases.all (fun p => check p false && check p true)

def bad (sym : Symbol) (saved : Bool) : Bool := Id.run do
  let initial := FeedbackSchedule.atLabel budget gate saved (fun _ => [none]) [sym, some true]
  let some next := run 1 initial | return false
  return next.l == some reject && next.var == (none,saved) && next.stk budget == [some true]
    && next.stk cache == [none]

#guard [false,true].all (fun e => bad none e && bad (some false) e)

#print axioms FeedbackSchedule.gate_empty
#print axioms FeedbackSchedule.gate_feedback
#print axioms FeedbackSchedule.gate_reject
#print axioms FeedbackSchedule.gate_interleaved

end CoconutDecember.PEJ5WindowMachineTime.ScheduleChecks

namespace CoconutDecember.PEJ5WindowMachineTime.StoredFrames

open Turing TM2 MachineCost
open PEJ3ScoreTape (Cell)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open Function (update)

abbrev Symbols (K : Type) : K → Type := fun _ => Option Bool
abbrev Register (β : Type) := Option (Option Bool) × β

/-- In a well-framed signed word the first bit is the sign.
The separator is a distinct symbol from either bit. -/
def wire (cells : List Cell) : List (Option Bool) :=
  cells.map fun
    | .sign b | .bit b => some b
    | _ => none

def signedBody (word : Bool × List Bool) : List Bool := word.1 :: word.2

def storage {d : ℕ} (words : Fin d → RationalWord) : List (Option Bool) :=
  wire (wordCells words ++ [Cell.endRows])


/-- A canonical tape sign and its little-endian magnitude are transported
as ordinary bit cells, followed by one delimiter. -/
theorem wire_word (w : Bool × List Bool) :
    wire (PEJ3ScoreTape.encodeWord w) = (signedBody w).map some ++ [none] := by
  simp [wire, PEJ3ScoreTape.encodeWord, signedBody, List.map_map, Function.comp_def]

theorem wire_rational (w : RationalWord) :
    wire (PEJ3CacheRoundCodes.encodeRational w) =
      (signedBody w.numerator).map some ++
      none :: (signedBody (false, w.denominator)).map some ++ [none] := by
  simpa [PEJ3CacheRoundCodes.encodeRational, wire, List.append_assoc] using
    congrArg₂ (· ++ ·) (wire_word w.numerator) (wire_word (false, w.denominator))

theorem storage_lane {d : ℕ} (words : Fin d → RationalWord) (lane : Fin d) :
    let left := ((List.ofFn words).take lane.val).flatMap
      (wire ∘ PEJ3CacheRoundCodes.encodeRational)
    let right := ((List.ofFn words).drop (lane.val+1)).flatMap
      (wire ∘ PEJ3CacheRoundCodes.encodeRational) ++ [none]
    storage words = left ++ wire (PEJ3CacheRoundCodes.encodeRational (words lane)) ++ right := by
  have takeDrop := List.take_append_drop lane.val (List.ofFn words)
  have h : lane.val < (List.ofFn words).length := by simpa only [List.length_ofFn] using lane.isLt
  have thisDrop :
      (List.ofFn words).drop lane.val = words lane :: (List.ofFn words).drop (lane.val+1) := by
    rw [List.drop_eq_getElem_cons h]
    simp
  change wire (wordCells words ++ [Cell.endRows]) = _
  rw [wordCells]
  conv_lhs => rw [← takeDrop, thisDrop]
  simp [wire, List.map_flatMap, List.append_assoc, Function.comp_def]

private def receive {β : Type} (r : Register β) (x : Option (Option Bool)) : Register β :=
  (x, r.2)

private def again {K Λ β : Type} (label : Λ) : Stmt (Symbols K) Λ (Register β) :=
  .load (fun r => (none, r.2)) (.goto (fun _ => label))

/-- Advance one cell of a framed field and save the traversed cell.
When selected, append its sign and bits to the operand's scratch stack. -/
def fieldInstruction {K Λ β : Type} (source backup operand : K) (loop next : Λ)
    (capture : Bool) : Stmt (Symbols K) Λ (Register β) :=
  .pop source receive
    (.branch (fun r => r.1.isSome)
      (.push backup (fun r => r.1.getD none)
        (.branch (fun r => r.1.join.isSome)
          (if capture then .push operand (fun r => r.1.join) (again loop) else again loop)
          (again next)))
      .halt)

def tapes {K : Type} [DecidableEq K] (source backup operand : K)
    (base : K → List (Option Bool)) (input saved out : List (Option Bool)) :
    K → List (Option Bool) :=
  update (update (update base source input) backup saved) operand out

def atField {K Λ β : Type} [DecidableEq K] (source backup operand : K)
    (base : K → List (Option Bool)) (label : Λ) (host : β)
    (input saved out : List (Option Bool)) : Cfg (Symbols K) Λ (Register β) :=
  ⟨some label, (none, host), tapes source backup operand base input saved out⟩

private theorem prefixOne {α : Type} (next : α → Option α) {a b c : α} {n : ℕ}
    (first : next a = some b) (rest : Runs next b c n) : Runs next a c (n+1) := by
  unfold Runs at rest ⊢
  rw [Function.iterate_add_apply, Function.iterate_one]
  change (fun x : Option α => x.bind next)^[n] (next a) = some c
  rw [first, rest]

section Field

variable {K Λ β : Type} [DecidableEq K] (source backup operand : K) (loop next : Λ)
  (capture : Bool) (program : Λ → Stmt (Symbols K) Λ (Register β))

theorem copyField_exact (sourceBackup : source ≠ backup) (sourceOperand : source ≠ operand)
    (backupOperand : backup ≠ operand)
    (code : program loop = fieldInstruction source backup operand loop next capture)
    (base : K → List (Option Bool)) (host : β) (bits : List Bool)
    (tail saved old : List (Option Bool)) :
    let payload := bits.map some
    Runs (TM2.step program)
      (atField source backup operand base loop host (payload ++ none :: tail) saved old)
      (atField source backup operand base next host tail (none :: payload.reverse ++ saved)
        (if capture then payload.reverse ++ old else old))
      (bits.length+1) := by
  induction bits generalizing saved old with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.reverse_nil, ite_self]
    change TM2.step program (atField source backup operand base loop host (none::tail) saved old) =
      some (atField source backup operand base next host tail (none::saved) old)
    simp [atField, code, fieldInstruction, receive, again, tapes, sourceBackup, sourceOperand,
      backupOperand, Function.update_comm sourceBackup.symm, Function.update_comm sourceOperand.symm,
      Function.update_comm backupOperand.symm]
  | cons b bits ih =>
    have first : TM2.step program
        (atField source backup operand base loop host ((b::bits).map some ++ none :: tail) saved old) =
        some (atField source backup operand base loop host (bits.map some ++ none :: tail) (some b::saved)
          (if capture then some b::old else old)) := by
      cases capture <;>
        simp_all [atField, fieldInstruction, receive, again, tapes, Function.update_comm sourceBackup.symm,
          Function.update_comm sourceOperand.symm, Function.update_comm backupOperand.symm]
    have rest := ih (some b::saved) (if capture then some b::old else old)
    cases capture <;> simpa [List.reverse_cons, List.append_assoc] using
      prefixOne (TM2.step program) first rest

end Field


/-- The denominator has an explicit nonnegative sign cell on tape. -/
def rationalFields (w : RationalWord) : List (List Bool) :=
  [signedBody w.numerator, signedBody (false, w.denominator)]

def fieldCells (bits : List Bool) : List (Option Bool) := bits.map some ++ [none]

def fieldsCells (fields : List (List Bool)) : List (Option Bool) :=
  fields.flatMap fieldCells

def selected (capture : ℕ → Bool) : ℕ → List (List Bool) → List (Option Bool)
  | _, [] => []
  | i, bits :: fields => (if capture i then bits.map some else []) ++ selected capture (i+1) fields

theorem storage_fields {d : ℕ} (words : Fin d → RationalWord) :
    storage words = fieldsCells ((List.ofFn words).flatMap rationalFields) ++ [none] := by
  unfold storage wordCells
  generalize List.ofFn words = xs
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    change wire ((PEJ3CacheRoundCodes.encodeRational w ++ ws.flatMap
      PEJ3CacheRoundCodes.encodeRational) ++ [Cell.endRows]) = _
    have front : wire (PEJ3CacheRoundCodes.encodeRational w) =
        fieldsCells (rationalFields w) := by
      rw [wire_rational]
      simp [fieldsCells, rationalFields, fieldCells, List.append_assoc]
    have distribute (xs ys : List Cell) : wire (xs ++ ys) = wire xs ++ wire ys :=
      List.map_append
    change _ = fieldsCells (rationalFields w ++ ws.flatMap rationalFields) ++ [none]
    simp only [distribute, front, List.append_assoc] at ⊢
    rw [← distribute, ih]
    simp [fieldsCells, List.append_assoc]

private theorem chain {α : Type} (trans : α → Option α)
    {a b c : α} {n m : ℕ} (first : Runs trans a b n) (rest : Runs trans b c m) :
    Runs trans a c (m+n) := by
  unfold Runs at *
  rw [Function.iterate_add_apply, first]
  exact rest

/-- Scan any prescribed number of already framed fields, charging the
stop after each word. The row terminator and later cells are left in place.
The read backup includes the original signs, bits and stops for reversal. -/
theorem scanFields_exact {K Λ β : Type} [DecidableEq K] (source backup operand : K)
    (sb : source ≠ backup) (so : source ≠ operand) (bo : backup ≠ operand)
    (label : ℕ → Λ) (capture : ℕ → Bool)
    (program : Λ → Stmt (Symbols K) Λ (Register β))
    (base : K → List (Option Bool)) (host : β) (fields : List (List Bool)) (i : ℕ)
    (code : ∀ j, i ≤ j → j < i+fields.length → program (label j) =
      fieldInstruction source backup operand (label j) (label (j+1)) (capture j))
    (tail saved old : List (Option Bool)) :
    Runs (TM2.step program)
      (atField source backup operand base (label i) host (fieldsCells fields ++ tail) saved old)
      (atField source backup operand base (label (i+fields.length)) host tail
        ((fieldsCells fields).reverse ++ saved) ((selected capture i fields).reverse ++ old))
      (fieldsCells fields).length := by
  induction fields generalizing i saved old with
  | nil => simp [fieldsCells, selected, Runs]
  | cons bits rest ih =>
    have first := copyField_exact source backup operand (label i) (label (i+1)) (capture i)
      program sb so bo (code i (Nat.le_refl _) (by simp)) base host bits (fieldsCells rest ++ tail) saved old
    have first' : Runs (TM2.step program)
        (atField source backup operand base (label i) host
          (fieldsCells (bits::rest) ++ tail) saved old)
        (atField source backup operand base (label (i+1)) host (fieldsCells rest ++ tail)
          (none :: (bits.map some).reverse ++ saved)
          (if capture i then (bits.map some).reverse ++ old else old)) (bits.length+1) := by
      simpa [fieldsCells, fieldCells, List.append_assoc] using first
    have run := chain (TM2.step program) first' (ih (i+1)
      (fun j hj hlast => code j (by omega) (by simp; omega))
      (none :: (bits.map some).reverse ++ saved)
      (if capture i then (bits.map some).reverse ++ old else old))
    have index : i+1+rest.length = i + (bits::rest).length := by simp; omega
    cases hc : capture i <;> simpa [index, hc, selected, fieldsCells, fieldCells, List.append_assoc,
      List.reverse_append, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run

/-- Installed at the first field of the actual hidden-state tape. Its final
cursor is at the row terminator. This specializes the timed scan to the
same rational words used by the row's semantic representation. -/
theorem scanStored_exact {K Λ β : Type} {d : ℕ} [DecidableEq K] (source backup operand : K)
    (sb : source ≠ backup) (so : source ≠ operand) (bo : backup ≠ operand)
    (label : ℕ → Λ) (capture : ℕ → Bool)
    (program : Λ → Stmt (Symbols K) Λ (Register β))
    (base : K → List (Option Bool)) (host : β) (words : Fin d → RationalWord)
    (code : ∀ j < ((List.ofFn words).flatMap rationalFields).length, program (label j) =
      fieldInstruction source backup operand (label j) (label (j+1)) (capture j))
    (tail saved old : List (Option Bool)) :
    let fields := (List.ofFn words).flatMap rationalFields
    Runs (TM2.step program)
      (atField source backup operand base (label 0) host (storage words ++ tail) saved old)
      (atField source backup operand base (label fields.length) host (none::tail)
        ((fieldsCells fields).reverse ++ saved) ((selected capture 0 fields).reverse ++ old))
      (fieldsCells fields).length := by
  rw [storage_fields]
  simpa [List.append_assoc] using
    scanFields_exact source backup operand sb so bo label capture program base host
      ((List.ofFn words).flatMap rationalFields) 0 (fun j _ hj => code j (by simpa using hj)) (none::tail) saved old


/-- Each traversed frame cell is replayed to its original stack, including
signed zero, padding and field separators. Any suffix is retained. -/
theorem scanStored_restore {A L S : Type} {d : ℕ} [DecidableEq A]
    (source backup operand : EntryMachine.Ports A)
    (sb : source ≠ backup) (so : source ≠ operand) (bo : backup ≠ operand)
    (label : ℕ → EntryMachine.Labels L) (resume : EntryMachine.Labels L)
    (capture : ℕ → Bool) (program : EntryMachine.Labels L → EntryMachine.Stmt A L S)
    (base : EntryMachine.Ports A → List (Option Bool)) (host : S) (words : Fin d → RationalWord)
    (tail old : List (Option Bool))
    (code : ∀ j < ((List.ofFn words).flatMap rationalFields).length, program (label j) =
      fieldInstruction source backup operand (label j) (label (j+1)) (capture j))
    (rewindCode : let done := label ((List.ofFn words).flatMap rationalFields).length
      program done = EntryMachine.reverseInstruction backup source done resume) :
    let fields := (List.ofFn words).flatMap rationalFields
    Runs (TM2.step program)
      (atField source backup operand base (label 0) host (storage words ++ tail) [] old)
      (atField source backup operand base resume host (storage words ++ tail) []
        ((selected capture 0 fields).reverse ++ old))
      (2*(fieldsCells fields).length+1) := by
  let fields := (List.ofFn words).flatMap rationalFields
  let captured := (selected capture 0 fields).reverse ++ old
  have stackEquality (input saved : List (Option Bool)) :
      tapes source backup operand base input saved captured =
        EntryMachine.transferStacks backup source (update base operand captured) saved input := by
    funext k
    by_cases s : k = source <;> by_cases b : k = backup <;> by_cases o : k = operand <;>
      simp_all [tapes, EntryMachine.transferStacks, Function.update]
  have forward := scanStored_exact source backup operand sb so bo label capture program base host
    words code tail [] old
  have reverse := EntryMachine.reverseRuns program backup source (label fields.length) resume
    sb.symm rewindCode host (update base operand captured) (fieldsCells fields).reverse (none::tail)
  have back : Runs (TM2.step program)
      (atField source backup operand base (label fields.length) host (none::tail)
        (fieldsCells fields).reverse captured)
      (atField source backup operand base resume host (storage words ++ tail) [] captured)
      ((fieldsCells fields).length+1) := by
    simpa [atField, EntryMachine.transferConfig, stackEquality, storage_fields, fields, List.append_assoc]
      using reverse
  change Runs (TM2.step program) _ (atField source backup operand base resume host
    (storage words ++ tail) [] captured) (2*(fieldsCells fields).length+1)
  convert chain (TM2.step program) (by simpa [fields, captured] using forward) back using 1
  dsimp [fields]
  omega


private theorem selected_prior (i j : ℕ) (h : j < i) (fields : List (List Bool)) :
    selected (fun k => decide (k = j)) i fields = [] := by
  induction fields generalizing i with
  | nil => rfl
  | cons bits fields ih =>
    have ne : i ≠ j := by omega
    simp [selected, ne, ih (i+1) (by omega)]

private theorem selected_at (i skip : ℕ) (fields : List (List Bool)) :
    selected (fun k => decide (k = i+skip)) i fields = (fields[skip]?.getD []).map some := by
  induction fields generalizing i skip with
  | nil => simp [selected]
  | cons bits fields ih =>
    cases skip with
    | zero =>
      simpa [selected] using congrArg ((bits.map some) ++ ·)
        (selected_prior (i+1) i (by omega) fields)
    | succ skip =>
      have ne : i ≠ i+(skip+1) := by omega
      simpa [selected, ne, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (i+1) skip

private theorem fields_length (xs : List RationalWord) :
    (xs.flatMap rationalFields).length = 2*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp [rationalFields, ih]
    omega

private theorem fields_lane {d : ℕ} (words : Fin d → RationalWord) (lane : Fin d) :
    let fs := (List.ofFn words).flatMap rationalFields
    fs[2*lane.val]? = some (signedBody (words lane).numerator) ∧
    fs[2*lane.val+1]? = some (signedBody (false, (words lane).denominator)) := by
  let xs := List.ofFn words
  have inRange : lane.val < xs.length := by simp [xs]
  have tailEq : xs.drop lane.val = words lane :: xs.drop (lane.val+1) := by
    rw [List.drop_eq_getElem_cons inRange]
    simp [xs]
  have split : xs = xs.take lane.val ++ words lane :: xs.drop (lane.val+1) :=
    (List.take_append_drop lane.val xs).symm.trans (congrArg (xs.take lane.val ++ ·) tailEq)
  have width : ((xs.take lane.val).flatMap rationalFields).length = 2*lane.val := by
    rw [fields_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt inRange)]
  change (xs.flatMap rationalFields)[2*lane.val]? = _ ∧
    (xs.flatMap rationalFields)[2*lane.val+1]? = _
  have joined : xs.flatMap rationalFields =
      (xs.take lane.val).flatMap rationalFields ++
      rationalFields (words lane) ++ (xs.drop (lane.val+1)).flatMap rationalFields := by
    conv_lhs => rw [split]
    simp [List.append_assoc]
  rw [joined, List.append_assoc]
  constructor <;>
    rw [List.getElem?_append_right (by simp only [width]; omega)] <;> simp [width, rationalFields]

/-- Selecting one of a fixed coordinate's two fields returns exactly the
stored digits, retaining the explicit sign and any high zeros. -/
theorem selectedLane_exact {d : ℕ} (words : Fin d → RationalWord) (lane : Fin d) :
    let fs := (List.ofFn words).flatMap rationalFields
    selected (fun k => decide (k = 2*lane.val)) 0 fs =
      (signedBody (words lane).numerator).map some ∧
    selected (fun k => decide (k = 2*lane.val+1)) 0 fs =
      (signedBody (false, (words lane).denominator)).map some := by
  have h := fields_lane words lane
  refine ⟨?_, ?_⟩
  · simpa [h.1] using selected_at 0 (2*lane.val) ((List.ofFn words).flatMap rationalFields)
  · simpa [h.2] using selected_at 0 (2*lane.val+1) ((List.ofFn words).flatMap rationalFields)

end CoconutDecember.PEJ5WindowMachineTime.StoredFrames

namespace CoconutDecember.PEJ5WindowMachineTime.ObservationMachine

open Turing TM2 MachineCost
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (Cell)
open PEJ3BirthValueTape (SignedWord)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open private State initial advance select Meaning advance_meaning select_eq from PEJ3TapeCompare
open private State.mk State.leftLe State.rightLe State.nonzero from PEJ3TapeCompare

private abbrev Flags := Bool × Bool × Bool

private def packed (s : State) : Flags := (State.leftLe s, State.rightLe s, State.nonzero s)
private def unpacked (f : Flags) : State := State.mk f.1 f.2.1 f.2.2
private theorem unpacked_packed (s : State) : unpacked (packed s) = s := by cases s; rfl

/-- Finite scratch registers. The host register is carried unchanged
until the signed comparison has decided the observation. -/
structure Registers where
  leftNegative : Bool
  rightNegative : Bool
  flags : Bool × Bool × Bool
  leftBit : Option Bool
  rightBit : Option Bool
  deriving DecidableEq, Repr

instance : Fintype Registers :=
  Fintype.ofEquiv (Bool × Bool × Flags × Option Bool × Option Bool)
    ⟨fun (a, b, flags, x, y) => ⟨a, b, flags, x, y⟩,
      fun r => (r.leftNegative, r.rightNegative, r.flags, r.leftBit, r.rightBit),
      by rintro ⟨a, b, flags, x, y⟩; rfl,
      by rintro ⟨a, b, flags, x, y⟩; rfl⟩

def reset : Registers := ⟨false, false, (true, true, false), none, none⟩

private def between (left right : Bool) (s : State) : Registers :=
  ⟨left, right, packed s, none, none⟩

abbrev Symbols (K : Type) : K → Type := fun _ => Option Bool

private def loadLeft {β : Type} (v : Registers × β) (b : Option (Option Bool)) :
    Registers × β :=
  ({v.1 with leftBit := b.join}, v.2)

private def loadRight {β : Type} (v : Registers × β) (b : Option (Option Bool)) :
    Registers × β :=
  ({v.1 with rightBit := b.join}, v.2)

private def updateFlags {β : Type} (v : Registers × β) : Registers × β :=
  (between v.1.leftNegative v.1.rightNegative
    (advance (unpacked v.1.flags) (v.1.leftBit.getD false) (v.1.rightBit.getD false)), v.2)

/-- One jump reads the sign of each prepared product. -/
def loadSigns {K Λ β : Type} (left right : K) (loop : Λ) :
    Stmt (Symbols K) Λ (Registers × β) :=
  .pop left loadLeft (.pop right loadRight
    (.load (fun r => (between (r.1.leftBit.getD false) (r.1.rightBit.getD false) initial, r.2))
      (.goto (fun _ => loop))))

/-- Consume the cross-product magnitudes one pair of bits per jump.
When one stack ends its absent bits are zero. -/
def compareBits {K Λ β : Type} (left right : K) (loop resume : Λ) (record : β → Bool → β) :
    Stmt (Symbols K) Λ (Registers × β) :=
  .pop left loadLeft (.pop right loadRight
    (.branch (fun r => r.1.leftBit.isNone && r.1.rightBit.isNone)
      (.load (fun r => (reset, record r.2
        (select r.1.leftNegative r.1.rightNegative (unpacked r.1.flags)))) (.goto (fun _ => resume)))
      (.load updateFlags (.goto (fun _ => loop)))))

open Function (update)

section Scan

variable {K Λ β : Type} [DecidableEq K] (left right : K) (loop resume : Λ)
  (record : β → Bool → β) (program : Λ → Stmt (Symbols K) Λ (Registers × β))

/-- Encode two scratch words while retaining all other stacks. -/
def productStacks (base : K → List (Option Bool)) (xs ys : List Bool) :
    K → List (Option Bool) := update (update base left (xs.map some)) right (ys.map some)

private def atLoop (base : K → List (Option Bool)) (xs ys : List Bool)
    (xNeg yNeg : Bool) (flags : State) (host : β) :
    Cfg (Symbols K) Λ (Registers × β) :=
  ⟨some loop, (between xNeg yNeg flags, host), productStacks left right base xs ys⟩

private def atResume (base : K → List (Option Bool)) (host : β) :
    Cfg (Symbols K) Λ (Registers × β) :=
  ⟨some resume, (reset, host), productStacks left right base [] []⟩

private theorem prepend_run {α : Type} (next : α → Option α) {a b c : α} {n : ℕ}
    (first : next a = some b) (rest : Runs next b c n) :
    Runs next a c (n+1) := by
  unfold Runs at rest ⊢
  rw [Function.iterate_add_apply, Function.iterate_one]
  change (fun x : Option α => x.bind next)^[n] (next a) = some c
  rw [first, rest]

private theorem terminal_tick (apart : left ≠ right)
    (code : program loop = compareBits left right loop resume record)
    (base : K → List (Option Bool)) (xNeg yNeg : Bool) (flags : State) (host : β) :
    TM2.step program (atLoop left right loop base [] [] xNeg yNeg flags host) =
      some (atResume left right resume base (record host (select xNeg yNeg flags))) := by
  simp [atLoop, atResume, code, compareBits, loadLeft, loadRight, between, productStacks, apart,
    Function.update_comm apart.symm, unpacked_packed]

private theorem bit_tick (apart : left ≠ right)
    (code : program loop = compareBits left right loop resume record)
    (base : K → List (Option Bool)) (xNeg yNeg : Bool) (flags : State) (host : β)
    (xs ys : List Bool) (more : xs ≠ [] ∨ ys ≠ []) :
    TM2.step program (atLoop left right loop base xs ys xNeg yNeg flags host) =
      some (atLoop left right loop base xs.tail ys.tail xNeg yNeg
        (advance flags (xs.headD false) (ys.headD false)) host) := by
  cases xs <;> cases ys <;>
    simp_all [atLoop, compareBits, loadLeft, loadRight, between, updateFlags,
      productStacks, Function.update_comm apart.symm, unpacked_packed]

private theorem scan_ticks (apart : left ≠ right)
    (code : program loop = compareBits left right loop resume record)
    (base : K → List (Option Bool)) (xNeg yNeg : Bool) (host : β)
    (xs ys : List Bool) (flags : State) :
    ∃ final, Meaning flags final (value xs) (value ys) ∧
      Runs (TM2.step program) (atLoop left right loop base xs ys xNeg yNeg flags host)
        (atResume left right resume base (record host (select xNeg yNeg final)))
        (max xs.length ys.length+1) := by
  induction xs generalizing ys flags with
  | nil =>
    induction ys generalizing flags with
    | nil =>
      refine ⟨flags, by simp [Meaning, value], ?_⟩
      have halt := terminal_tick left right loop resume record program apart code base xNeg yNeg
        flags host
      exact halt
    | cons b ys ih =>
      obtain ⟨final, hm, hr⟩ := ih (advance flags false b)
      refine ⟨final, ?_, ?_⟩
      · simpa [value, PEJ3BitSubtract.digit] using
          advance_meaning flags final false b 0 (value ys) hm
      · have first := bit_tick left right loop resume record program apart code base xNeg yNeg
          flags host [] (b::ys) (.inr (by simp))
        simpa using prepend_run (TM2.step program) first hr
  | cons a xs ih =>
    cases ys with
    | nil =>
      obtain ⟨final, hm, hr⟩ := ih [] (advance flags a false)
      refine ⟨final, ?_, ?_⟩
      · simpa [value, PEJ3BitSubtract.digit] using
          advance_meaning flags final a false (value xs) 0 hm
      · have first := bit_tick left right loop resume record program apart code base xNeg yNeg
          flags host (a::xs) [] (.inl (by simp))
        simpa using prepend_run (TM2.step program) first hr
    | cons b ys =>
      obtain ⟨final, hm, hr⟩ := ih ys (advance flags a b)
      refine ⟨final, advance_meaning flags final a b (value xs) (value ys) hm, ?_⟩
      have first := bit_tick left right loop resume record program apart code base xNeg yNeg
        flags host (a::xs) (b::ys) (.inl (by simp))
      simpa [Nat.succ_max_succ] using prepend_run (TM2.step program) first hr

/-- The fixed comparison leaves both scratch stacks empty and retains all
other stacks. Its result is the existing exact signed-word comparison. -/
theorem preparedProducts_exact (apart : left ≠ right) (entry : Λ)
    (loadCode : program entry = loadSigns left right loop)
    (loopCode : program loop = compareBits left right loop resume record)
    (base : K → List (Option Bool)) (x y : Bool × List Bool) (host : β) :
    Runs (TM2.step program)
      ⟨some entry, (reset, host), productStacks left right base (x.1::x.2) (y.1::y.2)⟩
      ⟨some resume, (reset, record host (PEJ3SignedCompare.le x y)),
        productStacks left right base [] []⟩
      (max x.2.length y.2.length+2) := by
  obtain ⟨xNeg, xs⟩ := x
  obtain ⟨yNeg, ys⟩ := y
  have first :
      TM2.step program ⟨some entry, (reset, host),
        productStacks left right base (xNeg::xs) (yNeg::ys)⟩ =
          some (atLoop left right loop base xs ys xNeg yNeg initial host) := by
    simp [loadCode, loadSigns, productStacks, atLoop, loadLeft, loadRight, reset, apart,
      Function.update_comm apart.symm]
  obtain ⟨final, hm, hr⟩ := scan_ticks left right loop resume record program apart loopCode
    base xNeg yNeg host xs ys initial
  rw [select_eq xNeg yNeg xs ys final hm] at hr
  simpa [atResume] using prepend_run (TM2.step program) first hr

/-- The signed comparator finishes with the Boolean of the actual R2
stored observation. The entry stacks carry the two product words;
producing those stacks is a separate numeric segment. -/
theorem observedProducts_exact {d : ℕ} (lane : Fin d) (threshold : RationalWord)
    (words : Fin d → RationalWord) (positive : ∀ i, 0 < value (words i).denominator)
    (past tail : List Cell) (receipt : Observation)
    (actual : compareHidden lane threshold
      ⟨past, wordCells words ++ Cell.endRows :: tail⟩ = some receipt)
    (apart : left ≠ right) (entry : Λ)
    (loadCode : program entry = loadSigns left right loop)
    (loopCode : program loop = compareBits left right loop resume record)
    (base : K → List (Option Bool)) (host : β) :
    let x : SignedWord := (threshold.numerator.1,
      PEJ3BitMultiply.mul threshold.numerator.2 (words lane).denominator)
    let y : SignedWord := ((words lane).numerator.1,
      PEJ3BitMultiply.mul (words lane).numerator.2 threshold.denominator)
    Runs (TM2.step program)
      ⟨some entry, (reset, host), productStacks left right base (x.1::x.2) (y.1::y.2)⟩
      ⟨some resume, (reset, record host receipt.accepted), productStacks left right base [] []⟩
      (max x.2.length y.2.length+2) := by
  rw [compareHidden_words lane threshold words positive past tail] at actual
  cases Option.some.inj actual
  exact preparedProducts_exact left right loop resume record program apart entry loadCode loopCode
    base _ _ host

end Scan

private def exampleCode : Fin 3 → Stmt (Symbols (Fin 2)) (Fin 3) (Registers × Bool) :=
  fun l => if l = 0 then loadSigns 0 1 1 else if l = 1 then
    compareBits 0 1 1 2 (· || ·) else .halt

private def exampleMachine : Turing.FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ := Symbols (Fin 2)
  Λ := Fin 3
  main := 0
  σ := Registers × Bool
  initialState := (reset, false)
  m := exampleCode

private def testProducts (x y : SignedWord) (previous : Bool) : Option Bool :=
  let start : exampleMachine.Cfg := ⟨some (0 : Fin 3), (reset, previous),
    productStacks (0 : Fin 2) (1 : Fin 2) (fun _ => []) (x.1::x.2) (y.1::y.2)⟩
  let n := max x.2.length y.2.length+2
  ((fun s : Option exampleMachine.Cfg => s.bind exampleMachine.step)^[n] (some start)).map
    (fun s => s.var.2)

#guard testProducts (true, [true,false]) (true, [true]) false == some true
#guard testProducts (false, [true,true]) (false, [false,true]) false == some false
#guard testProducts (false, []) (true, [false,false]) false == some true
#guard testProducts (false, [true,true]) (false, [false,true]) true == some true

#print axioms preparedProducts_exact
#print axioms observedProducts_exact

end CoconutDecember.PEJ5WindowMachineTime.ObservationMachine

namespace CoconutDecember.PEJ5UnaryPrecision

open Turing PEJ3BitSubtract

/-- Binary input, a borrow stack, and unary output all have the two-symbol alphabet. -/
private abbrev Addr := Option Bool
private abbrev Stmt := TM2.Stmt (fun _ : Addr => Bool) Addr (Option Bool)
private def jump (l : Addr) : Stmt := .load (fun _ => none) (.goto (fun _ => l))

/-- Labels are borrow, restore, and clear. Every invocation tests one popped symbol. -/
private def program : Addr → Stmt
  | none =>
      .pop none (fun _ c => c) (.branch Option.isSome
        (.branch (fun c => c.getD false)
          (.push none (fun _ => false) (.push (some true) (fun _ => true) (jump (some false))))
          (.push (some false) (fun _ => true) (jump none)))
        (jump (some true)))
  | some false =>
      .pop (some false) (fun _ c => c) (.branch Option.isSome
        (.push none (fun _ => true) (jump (some false))) (jump none))
  | some true =>
      .pop (some false) (fun _ c => c) (.branch Option.isSome
        (jump (some true)) (.load (fun _ => none) .halt))

def unaryMachine : FinTM2 where
  K := Addr
  k₀ := none
  k₁ := some true
  Γ := fun _ => Bool
  Λ := Addr
  main := none
  σ := Option Bool
  initialState := none
  m := program

private def stackState (x p y : List Bool) : Addr → List Bool
  | none => x
  | some false => p
  | some true => y

private def cfg (l : Option Addr) (x : List Bool) (p : Nat) (y : List Bool) : unaryMachine.Cfg :=
  ⟨l, none, stackState x (List.replicate p true) y⟩
private abbrev borrow := cfg (some none)
private abbrev restore := cfg (some (some false))
private abbrev clear := cfg (some (some true))
private def dead (y : List Bool) := cfg none [] 0 y

private abbrev tick (x : Option unaryMachine.Cfg) := x.bind unaryMachine.step
private abbrev Run (x y : unaryMachine.Cfg) (t : Nat) := tick^[t] (some x) = some y

private theorem initial (x : List Bool) : initList unaryMachine x = borrow x 0 [] := by
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some b => cases b <;> rfl
private theorem terminal (y : List Bool) : dead y = haltList unaryMachine y := by
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some b => cases b <;> rfl

private theorem borrowZero (x y : List Bool) (p : Nat) :
    Run (borrow (false::x) p y) (borrow x (p+1) y) 1 := by
  simp only [Run, Function.iterate_one, tick, Option.bind_some]
  apply congrArg some
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some b => cases b <;> rfl
private theorem borrowOne (x y : List Bool) (p : Nat) :
    Run (borrow (true::x) p y) (restore (false::x) p (true::y)) 1 := by
  simp only [Run, Function.iterate_one, tick, Option.bind_some]
  apply congrArg some
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some b => cases b <;> rfl
private theorem borrowEmpty (y : List Bool) (p : Nat) :
    Run (borrow [] p y) (clear [] p y) 1 := by
  simp only [Run, Function.iterate_one, tick, Option.bind_some]
  apply congrArg some
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some b => cases b <;> rfl
private theorem restoreOne (x y : List Bool) (p : Nat) :
    Run (restore x (p+1) y) (restore (true::x) p y) 1 := by
  simp only [Run, Function.iterate_one, tick, Option.bind_some]
  apply congrArg some
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some b => cases b <;> rfl
private theorem restoreEmpty (x y : List Bool) :
    Run (restore x 0 y) (borrow x 0 y) 1 := by
  simp only [Run, Function.iterate_one, tick, Option.bind_some]
  apply congrArg some
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some b => cases b <;> rfl
private theorem clearOne (y : List Bool) (p : Nat) :
    Run (clear [] (p+1) y) (clear [] p y) 1 := by
  simp only [Run, Function.iterate_one, tick, Option.bind_some]
  apply congrArg some
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some b => cases b <;> rfl
private theorem clearEmpty (y : List Bool) :
    Run (clear [] 0 y) (dead y) 1 := by
  simp only [Run, Function.iterate_one, tick, Option.bind_some]
  apply congrArg some
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some b => cases b <;> rfl

private theorem chain {u v w : unaryMachine.Cfg} {a b : Nat} (h : Run u v a) (g : Run v w b) :
    Run u w (a+b) := by
  change tick^[a+b] _ = _
  rw [Nat.add_comm, Function.iterate_add_apply, h, g]

private theorem borrowZeros (k : Nat) (x y : List Bool) (p : Nat) :
    Run (borrow (List.replicate k false ++ x) p y) (borrow x (k+p) y) k := by
  induction k generalizing p with
  | zero => simp only [List.replicate_zero, List.nil_append, Nat.zero_add]; rfl
  | succ k ih =>
    have h := chain (borrowZero (List.replicate k false ++ x) y p) (ih (p+1))
    simpa only [List.replicate_succ, List.cons_append, Nat.succ_add, Nat.add_succ,
      Nat.one_add, Nat.zero_add] using h

private theorem restoreOnes (k : Nat) (x y : List Bool) :
    Run (restore x k y) (borrow (List.replicate k true ++ x) 0 y) (k+1) := by
  induction k generalizing x with
  | zero => exact restoreEmpty x y
  | succ k ih =>
    have h := chain (restoreOne x y k) (ih (true::x))
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append,
      Nat.one_add] using h

private theorem clearOnes (k : Nat) (y : List Bool) :
    Run (clear [] k y) (dead y) (k+1) := by
  induction k with
  | zero => exact clearEmpty y
  | succ k ih => simpa only [Nat.one_add] using chain (clearOne y k) ih

private theorem zeroValue (k : Nat) : value (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, value, digit, ih]

private theorem decrease (k : Nat) (hi : List Bool) :
    value (List.replicate k true ++ false :: hi) + 1 =
      value (List.replicate k false ++ true :: hi) := by
  induction k with
  | zero => simp [value, digit]; omega
  | succ k ih => simp only [List.replicate_succ, List.cons_append, value, digit]; omega

private theorem shape (x : List Bool) :
    x = List.replicate x.length false ∨ ∃ k hi, x = List.replicate k false ++ true :: hi := by
  induction x with
  | nil => exact Or.inl rfl
  | cons b x ih =>
    cases b with
    | true => exact Or.inr ⟨0,x,rfl⟩
    | false =>
      rcases ih with h | ⟨k, hi, h⟩
      · exact Or.inl (congrArg (false :: ·) h)
      · exact Or.inr ⟨k+1, hi, congrArg (false :: ·) h⟩

private theorem replay (q : Nat) (x y : List Bool) (hx : value x = q) :
    ∃ t ≤ (q+1) * (2*x.length+2),
      Run (borrow x 0 y) (dead (List.replicate q true ++ y)) t := by
  induction q generalizing x y with
  | zero =>
    rcases shape x with h | ⟨k, hi, hx'⟩
    · have ha := borrowZeros x.length [] y 0
      have h' : Run (borrow x 0 y) (borrow [] x.length y) x.length := by
        simpa only [List.append_nil, Nat.add_zero, ← h] using ha
      have hb := chain (borrowEmpty y x.length) (clearOnes x.length y)
      exact ⟨_, by simp; omega, chain h' hb⟩
    · rw [hx'] at hx
      have hd := decrease k hi
      omega
  | succ q ih =>
    rcases shape x with h | ⟨k, hi, rfl⟩
    · have hzero := congrArg value h
      rw [zeroValue] at hzero
      omega
    · let new := List.replicate k true ++ false::hi
      have hn : value new = q := by have := decrease k hi; dsimp [new]; omega
      have ha := borrowZeros k (true::hi) y 0
      rw [Nat.add_zero] at ha
      have hb := chain (borrowOne hi y k) (restoreOnes k (false::hi) (true::y))
      obtain ⟨t, ht, hrun⟩ := ih new (true::y) hn
      refine ⟨k+(1+(k+1))+t, ?_, ?_⟩
      · simp only [new, List.length_append, List.length_replicate, List.length_cons] at ht ⊢
        rw [Nat.succ_mul]
        omega
      · simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using
          chain (chain ha hb) hrun

/-- Every binary word, including padded zero, is consumed. No scratch remains.
The running time counts actual steps of the same fixed three-stack machine. -/
theorem binary_unary_time (word : List Bool) :
    Nonempty (TM2OutputsInTime unaryMachine word (some (List.replicate (value word) true))
      ((value word+1)*(2*word.length+2))) := by
  obtain ⟨t, ht, run⟩ := replay (value word) word [] rfl
  rw [List.append_nil] at run
  refine ⟨⟨⟨t, ?_⟩, ht⟩⟩
  change tick^[t] (some (initList unaryMachine word)) =
    some (haltList unaryMachine (List.replicate (value word) true))
  rw [initial]
  exact run.trans (congrArg some (terminal (List.replicate (value word) true)))

/-- The row index here is zero-based. The output is the actual unary argument
required by the position update. The binary precision word is the input. -/
theorem rowPrecision_unary_time (a k n i : Nat) :
    let q := J5.rowPrecision a k n (i+1)
    let word := PEJ3WeightEncode.encode q
    Nonempty (TM2OutputsInTime unaryMachine word (some (List.replicate q true))
      ((q+1)*(2*word.length+2))) := by
  dsimp only
  simpa only [PEJ3WeightEncode.encode_value] using
    binary_unary_time (PEJ3WeightEncode.encode (J5.rowPrecision a k n (i+1)))

private def endsAt (word : List Bool) (steps q : Nat) : Bool :=
  match tick^[steps] (some (initList unaryMachine word)) with
  | none => false
  | some c => c.l.isNone && c.var.isNone && (c.stk none).isEmpty &&
      (c.stk (some false)).isEmpty && (show List Bool from c.stk (some true)) == List.replicate q true

#guard endsAt [] 2 0
#guard endsAt [false, false, false] 8 0
#guard endsAt [false, false, true] 22 4
#guard !endsAt [false, false, true] 21 4

#print axioms binary_unary_time
#print axioms rowPrecision_unary_time
end CoconutDecember.PEJ5UnaryPrecision

namespace CoconutDecember.PEJ5ThresholdConstMul

open Turing PEJ3BitSubtract

private def low (s : Nat) : Bool := decide (s % 2 = 1)

private theorem low_balance (s : Nat) : digit (low s) + 2*(s/2) = s := by
  unfold low
  by_cases h : s%2=1
  · simp only [h, decide_true, digit]; omega
  · simp only [decide_eq_false h, digit]; omega

private def total (C : Nat) (u : Fin (C+1)) (b : Bool) := u.val + if b then C else 0
private def carry (C : Nat) (u : Fin (C+1)) (b : Bool) : Fin (C+1) :=
  ⟨total C u b / 2, by
    have := u.isLt
    cases b <;> simp only [total, Bool.false_eq_true, if_false, if_true] <;> omega⟩

private def encodePart (C : Nat) : List Bool → Fin (C+1) → List Bool × Fin (C+1)
  | [], u => ([],u)
  | b::bs, u =>
    let tail := encodePart C bs (carry C u b)
    (low (total C u b) :: tail.1, tail.2)

private def drain (n : Nat) : List Bool :=
  if h : n = 0 then [] else low n :: drain (n/2)
termination_by n
decreasing_by omega

private theorem drain_value (n : Nat) : value (drain n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [drain]
    split
    · subst n; rfl
    · rw [value, ih (n/2) (by omega)]
      exact low_balance n

private theorem drain_length (n : Nat) : (drain n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [drain]
    split
    · simp
    · simp only [List.length_cons]
      have := ih (n/2) (by omega)
      omega

/-- Packed digits may include high padding zeros. Their decoded magnitude is exact. -/
def productWord (C : Nat) (bs : List Bool) : List Bool :=
  let p := encodePart C bs 0
  p.1 ++ drain p.2.val

private theorem encodePart_length (C : Nat) (xs : List Bool) (u : Fin (C+1)) :
    (encodePart C xs u).1.length = xs.length := by
  induction xs generalizing u with
  | nil => rfl
  | cons b bs ih => simp only [encodePart, List.length_cons, ih]

private theorem encodePart_value (C : Nat) (xs : List Bool) (u : Fin (C+1)) :
    let p := encodePart C xs u
    value (p.1 ++ drain p.2.val) = C*value xs + u.val := by
  induction xs generalizing u with
  | nil => simp [encodePart, value, drain_value]
  | cons b bs ih =>
    simp only [encodePart, List.cons_append, value, ih]
    calc
      digit (low (total C u b)) + 2 * (C * value bs + (carry C u b).val) =
        C * (2 * value bs) + (digit (low (total C u b)) + 2*(total C u b / 2)) := by
          unfold carry; ring
      _ = C * (2 * value bs) + total C u b := by rw [low_balance]
      _ = _ := by cases b <;> simp [digit,total,Nat.mul_add]; omega

theorem productWord_value (C : Nat) (xs : List Bool) :
    value (productWord C xs) = C*value xs := by
  simpa only [productWord, Fin.val_zero, Nat.add_zero] using encodePart_value C xs 0

theorem productWord_length_le (C : Nat) (xs : List Bool) :
    (productWord C xs).length ≤ xs.length+C := by
  simp only [productWord, List.length_append, encodePart_length]
  exact Nat.add_le_add_left ((drain_length _).trans (Nat.le_of_lt_succ (encodePart C xs 0).2.isLt)) _

private abbrev Addr := Option Bool
private abbrev St (C : Nat) := Fin (C+1) × Option Bool
private abbrev S (C : Nat) := TM2.Stmt (fun _ : Addr => Bool) Addr (St C)

private def branchCode (C : Nat) : Addr → S C
  | none =>
    .pop none (fun s b => (s.1,b)) (.branch (fun s => s.2.isSome)
      (.push (some false) (fun s => low (total C s.1 (s.2.getD false)))
      (.load (fun s => (carry C s.1 (s.2.getD false),none)) (.goto (fun _ => none))))
      (.goto (fun _ => some false)))
  | some false =>
    .branch (fun s => decide (0 < s.1.val))
      (.push (some false) (fun s => low s.1.val)
      (.load (fun s => (carry C s.1 false,none)) (.goto (fun _ => some false))))
      (.goto (fun _ => some true))
  | some true =>
    .pop (some false) (fun s b => (s.1,b)) (.branch (fun s => s.2.isSome)
      (.push (some true) (fun s => s.2.getD false)
        (.load (fun _ => (0,none)) (.goto (fun _ => some true))))
      (.load (fun _ => (0,none)) .halt))

/-- Finite control stores only a carry between zero and the fixed constant C
and one optional symbol. No stack contents are converted to host integers. -/
def machine (C : Nat) : FinTM2 where
  K := Addr
  k₀ := none
  k₁ := some true
  Γ := fun _ => Bool
  Λ := Addr
  main := none
  σ := St C
  initialState := (0,none)
  m := branchCode C

private def stackState (x p y : List Bool) : Addr → List Bool
  | none => x
  | some false => p
  | some true => y

private def cfg (C : Nat) (l : Option Addr) (u : Fin (C+1)) (x p y : List Bool) : (machine C).Cfg :=
  ⟨l,(u,none),stackState x p y⟩
private abbrev read (C : Nat) := cfg C (some none)
private abbrev flush (C : Nat) := cfg C (some (some false))
private abbrev copy (C : Nat) := cfg C (some (some true)) 0 []
private def stopped (C : Nat) (y : List Bool) := cfg C none 0 [] [] y

private abbrev tick (C : Nat) (s : Option (machine C).Cfg) := s.bind (machine C).step
private abbrev Run (C : Nat) (s t : (machine C).Cfg) (n : Nat) := (tick C)^[n] (some s) = some t

private theorem chain {C : Nat} {s t u : (machine C).Cfg} {a b : Nat}
    (h : Run C s t a) (g : Run C t u b) : Run C s u (a+b) := by
  change (tick C)^[a+b] _ = _
  rw [Nat.add_comm,Function.iterate_add_apply,h,g]

private theorem initial (C : Nat) (x : List Bool) : initList (machine C) x = read C 0 x [] [] := by
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some b => cases b <;> rfl
private theorem terminal (C : Nat) (y : List Bool) : stopped C y = haltList (machine C) y := by
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some b => cases b <;> rfl

private theorem readOne (C : Nat) (b : Bool) (xs p y : List Bool) (u : Fin (C+1)) :
    Run C (read C u (b::xs) p y) (read C (carry C u b) xs (low (total C u b)::p) y) 1 := by
  simp only [Run, Function.iterate_one,tick,Option.bind_some]
  apply congrArg some
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some v => cases v <;> rfl
private theorem readDone (C : Nat) (p y : List Bool) (u : Fin (C+1)) :
    Run C (read C u [] p y) (flush C u [] p y) 1 := by
  simp only [Run, Function.iterate_one,tick,Option.bind_some]
  apply congrArg some
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some v => cases v <;> rfl

private theorem copyOne (C : Nat) (b : Bool) (p y : List Bool) :
    Run C (copy C (b::p) y) (copy C p (b::y)) 1 := by
  simp only [Run, Function.iterate_one,tick,Option.bind_some]
  apply congrArg some
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some v => cases v <;> rfl
private theorem copyDone (C : Nat) (y : List Bool) :
    Run C (copy C [] y) (stopped C y) 1 := by
  simp only [Run, Function.iterate_one,tick,Option.bind_some]
  apply congrArg some
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some v => cases v <;> rfl

private theorem flushOne (C : Nat) (p y : List Bool) (u : Fin (C+1)) (hu : 0 < u.val) :
    Run C (flush C u [] p y) (flush C (carry C u false) [] (low u.val::p) y) 1 := by
  simp only [Run,Function.iterate_one,tick,Option.bind_some]
  change some (cond (decide (0 < u.val)) _ _) = _
  rw [decide_eq_true hu]
  apply congrArg some
  apply congrArg (fun s => Turing.TM2.Cfg.mk _ _ s)
  funext k
  cases k with
  | none => rfl
  | some v => cases v <;> rfl

private theorem flushZero (C : Nat) (p y : List Bool) :
    Run C (flush C 0 [] p y) (copy C p y) 1 := by rfl

private theorem readSteps (C : Nat) (xs p y : List Bool) (u : Fin (C+1)) :
    let a := encodePart C xs u
    Run C (read C u xs p y) (read C a.2 [] (a.1.reverse ++ p) y) xs.length := by
  induction xs generalizing u p with
  | nil => rfl
  | cons b xs ih =>
    have h := chain (readOne C b xs p y u) (ih (low (total C u b)::p) (carry C u b))
    simpa only [encodePart,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.one_add] using h

private theorem flushSteps (C : Nat) (u : Fin (C+1)) (p y : List Bool) :
    Run C (flush C u [] p y) (copy C ((drain u.val).reverse ++ p) y)
      ((drain u.val).length+1) := by
  induction hv : u.val using Nat.strong_induction_on generalizing u p with
  | h n ih =>
    by_cases hn : n=0
    · have hz : u=0 := Fin.ext (hv.trans hn)
      subst u
      rw [hn]
      have he : drain 0 = [] := by rw [drain, dif_pos rfl]
      rw [he]
      exact flushZero C p y
    · have hd : (carry C u false).val = n/2 := by simp [carry,total,hv]
      have aux := ih (n/2) (by omega) (carry C u false) (low u.val :: p) hd
      have h := chain (flushOne C p y u (by omega)) aux
      have he : drain n = low n :: drain (n/2) := by rw [drain, dif_neg hn]
      rw [he]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,
        List.length_cons,Nat.one_add,hv] using h

private theorem copySteps (C : Nat) (p y : List Bool) :
    Run C (copy C p y) (stopped C (p.reverse ++ y)) (p.length+1) := by
  induction p generalizing y with
  | nil => exact copyDone C y
  | cons b p ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.one_add] using chain (copyOne C b p y) (ih (b::y))

/-- Count the steps of the finite machine for constant C: each input bit
and each emitted carry bit is processed once and reversed once. -/
theorem product_time (C : Nat) (xs : List Bool) :
    Nonempty (TM2OutputsInTime (machine C) xs (some (productWord C xs))
      (2*xs.length + 2*C + 3)) := by
  let a := encodePart C xs 0
  have hr := readSteps C xs [] [] 0
  change Run C _ (read C a.2 [] (a.1.reverse ++ []) []) xs.length at hr
  rw [List.append_nil] at hr
  have hf := flushSteps C a.2 a.1.reverse []
  have h := chain (chain (chain hr (readDone C a.1.reverse [] a.2)) hf)
    (copySteps C ((drain a.2.val).reverse ++ a.1.reverse) [])
  simp only [List.reverse_append,List.reverse_reverse,List.append_nil] at h
  let time := xs.length + 1 + ((drain a.2.val).length+1) +
    (((drain a.2.val).reverse ++ a.1.reverse).length+1)
  refine ⟨⟨⟨time, ?_⟩, ?_⟩⟩
  · change (tick C)^[time] (some (initList (machine C) xs)) =
      some (haltList (machine C) (productWord C xs))
    rw [initial]
    exact h.trans (congrArg some (terminal C (productWord C xs)))
  · have hw : a.1.length = xs.length := encodePart_length C xs 0
    have hd := drain_length a.2.val
    have hu := a.2.isLt
    simp only [time,List.length_append,List.length_reverse,hw]
    omega

/-- Replacing either cross-product word by the finite transducer's output
preserves the inclusive Boolean comparison even for padded or negative zero. -/
theorem cross_comparison (s t : Bool) (p d x y : List Bool) :
    PEJ3SignedCompare.le (s, productWord (value p) y) (t, productWord (value d) x) =
      PEJ3SignedCompare.le (s, PEJ3BitMultiply.mul p y) (t, PEJ3BitMultiply.mul x d) := by
  apply Bool.eq_iff_iff.mpr
  rw [PEJ3SignedCompare.le_iff,PEJ3SignedCompare.le_iff]
  simp only [PEJ3SignedSubtract.decode,productWord_value,PEJ3BitMultiply.mul_value]
  rw [Nat.mul_comm (value d) (value x)]

private def endsAt (C : Nat) (xs : List Bool) (steps : Nat) : Bool :=
  match (tick C)^[steps] (some (initList (machine C) xs)) with
  | none => false
  | some c => c.l.isNone && (c.stk none).isEmpty && (c.stk (some false)).isEmpty &&
      (show List Bool from c.stk (some true)) == productWord C xs

#guard endsAt 0 [true,false,true] 9
#guard endsAt 3 [true,true] 11
#guard !endsAt 3 [true,true] 10
#guard value (productWord 3 [true,true]) == 9

#print axioms product_time
#print axioms productWord_value
#print axioms productWord_length_le
#print axioms cross_comparison
end CoconutDecember.PEJ5ThresholdConstMul

namespace CoconutDecember.PEJ5InlineBool
open Turing

variable {K H Λ Δ σ η β : Type}

/-- The symbol `none` is available to other routines on the host. A private
Boolean stack uses only `some false` and `some true`. -/
def liftStmt (port : K ↪ H) (label : Λ ↪ Δ) (ret : Δ) (reg : η ≃ β × σ) :
    TM2.Stmt (fun _ : K => Bool) Λ σ → TM2.Stmt (fun _ : H => Option Bool) Δ η
  | .push k f p => .push (port k) (fun v => some (f (reg v).2)) (liftStmt port label ret reg p)
  | .peek k f p => .peek (port k)
      (fun v a => reg.symm ((reg v).1, f (reg v).2 a.join)) (liftStmt port label ret reg p)
  | .pop k f p => .pop (port k)
      (fun v a => reg.symm ((reg v).1, f (reg v).2 a.join)) (liftStmt port label ret reg p)
  | .load f p => .load (fun v => reg.symm ((reg v).1, f (reg v).2)) (liftStmt port label ret reg p)
  | .branch f p q => .branch (fun v => f (reg v).2)
      (liftStmt port label ret reg p) (liftStmt port label ret reg q)
  | .goto f => .goto (fun v => label (f (reg v).2))
  | .halt => .goto (fun _ => ret)

def pc (label : Λ ↪ Δ) (ret : Δ) : Option Λ → Δ
  | some l => label l
  | none => ret

def Banks (port : K ↪ H) (frame : H → List (Option Bool)) (cs : K → List Bool)
    (hs : H → List (Option Bool)) : Prop :=
  (∀ k, hs (port k) = (cs k).map some) ∧
  ∀ h, (∀ k, port k ≠ h) → hs h = frame h

def Linked (port : K ↪ H) (label : Λ ↪ Δ) (ret : Δ) (reg : η ≃ β × σ)
    (saved : β) (frame : H → List (Option Bool))
    (c : TM2.Cfg (fun _ : K => Bool) Λ σ) (h : TM2.Cfg (fun _ : H => Option Bool) Δ η) : Prop :=
  h.l = some (pc label ret c.l) ∧ h.var = reg.symm (saved,c.var) ∧ Banks port frame c.stk h.stk

variable [DecidableEq K] [DecidableEq H]

private theorem writeBanks (port : K ↪ H) {frame cs hs} (h : Banks port frame cs hs)
    (k : K) (xs : List Bool) :
    Banks port frame (Function.update cs k xs) (Function.update hs (port k) (xs.map some)) := by
  constructor
  · intro j
    by_cases e : j = k
    · subst j
      simp
    · have e' : port j ≠ port k := fun h => e (port.injective h)
      simpa only [Function.update_of_ne e, Function.update_of_ne e'] using h.1 j
  · intro j hj
    simpa only [Function.update_of_ne (Ne.symm (hj k))] using h.2 j hj

private theorem readHead {xs : List Bool} {ys : List (Option Bool)} (h : ys = xs.map some) :
    ys.head?.join = xs.head? := by
  subst ys
  cases xs <;> rfl

private theorem readTail {xs : List Bool} {ys : List (Option Bool)} (h : ys = xs.map some) :
    ys.tail = xs.tail.map some := by
  subst ys
  cases xs <;> rfl

theorem lift_stmt_correct (port : K ↪ H) (label : Λ ↪ Δ) (ret : Δ) (reg : η ≃ β × σ)
    (saved : β) (frame : H → List (Option Bool)) (q : TM2.Stmt (fun _ : K => Bool) Λ σ)
    (v : σ) (cs : K → List Bool) (hs : H → List (Option Bool)) (h : Banks port frame cs hs) :
    Linked port label ret reg saved frame (TM2.stepAux q v cs)
      (TM2.stepAux (liftStmt port label ret reg q) (reg.symm (saved,v)) hs) := by
  induction q generalizing v cs hs with
  | push k f p ih =>
    simp only [liftStmt, TM2.stepAux, Equiv.apply_symm_apply]
    rw [h.1 k]
    exact ih _ _ _ (writeBanks port h k (f v :: cs k))
  | peek k f p ih =>
    simp only [liftStmt, TM2.stepAux, Equiv.apply_symm_apply, readHead (h.1 k)]
    exact ih _ _ _ h
  | pop k f p ih =>
    simp only [liftStmt, TM2.stepAux, Equiv.apply_symm_apply, readHead (h.1 k), readTail (h.1 k)]
    exact ih _ _ _ (writeBanks port h k (cs k).tail)
  | load f p ih =>
    simp only [liftStmt, TM2.stepAux, Equiv.apply_symm_apply]
    exact ih _ _ _ h
  | branch f p q hp hq =>
    cases e : f v <;> simp only [liftStmt, TM2.stepAux, Equiv.apply_symm_apply, e,
      Bool.cond_false, Bool.cond_true]
    · exact hq _ _ _ h
    · exact hp _ _ _ h
  | goto f =>
    exact ⟨by simp [pc, liftStmt, TM2.stepAux], rfl, h⟩
  | halt => exact ⟨rfl,rfl,h⟩

section Program
variable (port : K ↪ H) (label : Λ ↪ Δ) (ret : Δ) (reg : η ≃ β × σ)
    (child : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (host : Δ → TM2.Stmt (fun _ : H => Option Bool) Δ η)
    (code : ∀ l, host (label l) = liftStmt port label ret reg (child l))
    (saved : β) (frame : H → List (Option Bool))
include code

theorem lift_step {x y z}
    (h : Linked port label ret reg saved frame x y) (hz : TM2.step child x = some z) :
    ∃ w, TM2.step host y = some w ∧ Linked port label ret reg saved frame z w := by
  obtain ⟨l,v,cs⟩ := x
  cases l with
  | none => cases hz
  | some l =>
    change some (TM2.stepAux (child l) v cs) = some z at hz
    cases Option.some.inj hz
    obtain ⟨lh,r,hs⟩ := y
    obtain ⟨hp,hr,hb⟩ := h
    change lh = some (label l) at hp
    change r = reg.symm (saved,v) at hr
    subst lh
    subst r
    refine ⟨_, ?_, lift_stmt_correct port label ret reg saved frame (child l) v cs hs hb⟩
    simp only [TM2.step, code]

/-- The host makes precisely the same number of transitions up to and
including the transition that returns to the caller. -/
theorem lift_trace {x y} (h : Linked port label ret reg saved frame x y) (n : Nat) {z}
    (hz : (fun c => Option.bind c (TM2.step child))^[n] (some x) = some z) :
    ∃ w, (fun c => Option.bind c (TM2.step host))^[n] (some y) = some w ∧
      Linked port label ret reg saved frame z w := by
  induction n generalizing z with
  | zero =>
    cases Option.some.inj hz
    exact ⟨y,rfl,h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hz
    cases hp : (fun c => Option.bind c (TM2.step child))^[n] (some x) with
    | none => rw [hp] at hz; cases hz
    | some p =>
      rw [hp] at hz
      obtain ⟨q,hq,hr⟩ := ih hp
      obtain ⟨w,hw,hs⟩ := lift_step port label ret reg child host code saved frame hr hz
      exact ⟨w, by rw [Function.iterate_succ_apply', hq]; exact hw, hs⟩

end Program

omit [DecidableEq K] [DecidableEq H] in
theorem atReturn_iff (port : K ↪ H) (label : Λ ↪ Δ) (ret : Δ) (reg : η ≃ β × σ)
    (saved : β) (frame : H → List (Option Bool)) (fresh : ∀ l, label l ≠ ret) {x y}
    (h : Linked port label ret reg saved frame x y) : y.l = some ret ↔ x.l = none := by
  rw [h.1]
  cases e : x.l with
  | none => simp [pc]
  | some l => simp [pc, fresh l]

#print axioms lift_step
#print axioms lift_trace
#print axioms atReturn_iff
end CoconutDecember.PEJ5InlineBool

namespace CoconutDecember.PEJ5InlineBool
open Turing
open PEJ5UnaryPrecision (unaryMachine)
open PEJ5ThresholdConstMul (machine productWord)

abbrev ChildAddr := Option Bool
abbrev HostPC (ρ : Type) := ChildAddr ⊕ (ChildAddr ⊕ ρ)
abbrev HostReg (β : Type) (C : Nat) := β × (Fin (C+1) × ChildAddr)
abbrev HostStmt (H ρ β : Type) (C : Nat) := TM2.Stmt (fun _ : H => Option Bool) (HostPC ρ) (HostReg β C)

variable {H ρ β : Type}

def unaryPC : ChildAddr ↪ HostPC ρ := ⟨Sum.inl, Sum.inl_injective⟩
def mulPC : ChildAddr ↪ HostPC ρ :=
  ⟨fun x => .inr (.inl x), fun _ _ e => Sum.inl.inj (Sum.inr.inj e)⟩
def callerPC (r : ρ) : HostPC ρ := .inr (.inr r)

def unaryReg (β : Type) (C : Nat) : HostReg β C ≃ (β × Fin (C+1)) × ChildAddr :=
  (Equiv.prodAssoc _ _ _).symm

/-- The two children can use different three-port selections of the same
host stack bank. The caller supplies its code and each return label. -/
def hostCode (C : Nat) (pu pm : ChildAddr ↪ H) (ru rm : HostPC ρ)
    (rest : ρ → HostStmt H ρ β C) : HostPC ρ → HostStmt H ρ β C
  | .inl l => liftStmt pu unaryPC ru (unaryReg β C) (unaryMachine.m l)
  | .inr (.inl l) => liftStmt pm mulPC rm (Equiv.refl _) ((machine C).m l)
  | .inr (.inr r) => rest r

section FiniteHost
variable [DecidableEq H] [Fintype H] [Fintype ρ] [Fintype β]
    (C : Nat) (pu pm : ChildAddr ↪ H) (ru rm : HostPC ρ)
    (rest : ρ → HostStmt H ρ β C) (initial : β)

/-- One finite machine, with a caller-chosen continuation and finite caller register. -/
def sharedMachine : FinTM2 where
  K := H
  k₀ := pu none
  k₁ := pm (some true)
  Γ := fun _ => Option Bool
  Λ := HostPC ρ
  main := unaryPC none
  σ := HostReg β C
  initialState := (initial,0,none)
  m := hostCode C pu pm ru rm rest

local notation "M" => sharedMachine C pu pm ru rm rest initial

theorem unary_call (input : List Bool) (saved : β × Fin (C+1)) (frame : H → List (Option Bool))
    (start : (M).Cfg)
    (entry : Linked pu unaryPC ru (unaryReg β C) saved frame (initList unaryMachine input) start) :
    let q := PEJ3BitSubtract.value input
    ∃ stop : (M).Cfg, Nonempty (StateTransition.EvalsToInTime (M).step start (some stop)
      ((q+1)*(2*input.length+2))) ∧
      Linked pu unaryPC ru (unaryReg β C) saved frame (haltList unaryMachine (List.replicate q true)) stop := by
  obtain ⟨r⟩ := PEJ5UnaryPrecision.binary_unary_time input
  obtain ⟨stop,run,hs⟩ := lift_trace pu unaryPC ru (unaryReg β C) unaryMachine.m (M).m
    (fun _ => rfl) saved frame entry r.steps (z := haltList unaryMachine
      (List.replicate (PEJ3BitSubtract.value input) true)) r.evals_in_steps
  exact ⟨stop, ⟨⟨⟨r.steps,run⟩,r.steps_le_m⟩⟩, hs⟩

theorem mul_call (input : List Bool) (saved : β) (frame : H → List (Option Bool))
    (start : (M).Cfg)
    (entry : Linked pm mulPC rm (Equiv.refl _) saved frame (initList (machine C) input) start) :
    ∃ stop : (M).Cfg, Nonempty (StateTransition.EvalsToInTime (M).step start (some stop)
      (2*input.length+2*C+3)) ∧
      Linked pm mulPC rm (Equiv.refl _) saved frame (haltList (machine C) (productWord C input)) stop := by
  obtain ⟨r⟩ := PEJ5ThresholdConstMul.product_time C input
  obtain ⟨stop,run,hs⟩ := lift_trace pm mulPC rm (Equiv.refl _) (machine C).m (M).m
    (fun _ => rfl) saved frame entry r.steps (z := haltList (machine C) (productWord C input)) r.evals_in_steps
  exact ⟨stop, ⟨⟨⟨r.steps,run⟩,r.steps_le_m⟩⟩, hs⟩

end FiniteHost

private def testPort : ChildAddr ↪ Option ChildAddr := ⟨some, fun _ _ e => Option.some.inj e⟩
private def testMachine : FinTM2 :=
  sharedMachine 3 testPort testPort (callerPC false) (callerPC true) (fun _ => .halt) false
private def testFrame : List (Option Bool) := [none, some true, none]

private def testEntry (pc : HostPC Bool) (word : List Bool) (carry : Fin 4) : testMachine.Cfg :=
  ⟨some pc, (true,carry,none), fun
    | none => testFrame
    | some none => word.map some
    | some (some _) => []⟩

private def returns (n : Nat) (start : testMachine.Cfg) (ret : Bool) (carry : Fin 4)
    (word : List Bool) : Bool :=
  match (fun c => Option.bind c testMachine.step)^[n] (some start) with
  | none => false
  | some c =>
    (show Option (HostPC Bool) from c.l) == some (callerPC ret) &&
    (show HostReg Bool 3 from c.var) == (true,carry,none) &&
    (show List (Option Bool) from c.stk none) == testFrame &&
    (c.stk (testPort none)).isEmpty && (c.stk (testPort (some false))).isEmpty &&
    (show List (Option Bool) from c.stk (testPort (some true))) == word.map some

-- The unary call preserves a nonzero inactive carry. Both calls preserve the
-- unrelated stack containing delimiter symbols. The caller label is reached
-- on the exact standalone return transition.
#guard returns 22 (testEntry (unaryPC none) [false,false,true] 2) false 2 (List.replicate 4 true)
#guard !returns 21 (testEntry (unaryPC none) [false,false,true] 2) false 2 (List.replicate 4 true)
#guard returns 11 (testEntry (mulPC none) [true,true] 0) true 0 [true,false,false,true]
#guard !returns 10 (testEntry (mulPC none) [true,true] 0) true 0 [true,false,false,true]

#print axioms unary_call
#print axioms mul_call
end CoconutDecember.PEJ5InlineBool

namespace CoconutDecember.PEJ5WindowMachineTime

open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ5ThresholdConstMul (machine productWord product_time cross_comparison)

theorem threshold_cross_machines (threshold current : RationalWord) :
    let C₁ := value threshold.numerator.2
    let C₂ := value threshold.denominator
    let left := productWord C₁ current.denominator
    let right := productWord C₂ current.numerator.2
    Nonempty (Turing.TM2OutputsInTime (machine C₁) current.denominator (some left)
      (2*current.denominator.length + 2*C₁ + 3)) ∧
    Nonempty (Turing.TM2OutputsInTime (machine C₂) current.numerator.2 (some right)
      (2*current.numerator.2.length + 2*C₂ + 3)) ∧
    PEJ3SignedCompare.le (threshold.numerator.1,left) (current.numerator.1,right) =
      thresholdLE threshold current :=
  ⟨product_time _ _, product_time _ _,
    cross_comparison threshold.numerator.1 current.numerator.1 threshold.numerator.2
      threshold.denominator current.numerator.2 current.denominator⟩

theorem row_unary_time_window {d L : Nat} {net : Fin L → I4.LayerWeights d}
    (cfg : Recognizer net) (w : List Bool) (H i : Nat) (hi : i < windowLength w H) :
    let q := J5.rowPrecision cfg.a cfg.k0 w.length (i+1)
    Nonempty (Turing.TM2OutputsInTime PEJ5UnaryPrecision.unaryMachine
      (PEJ3WeightEncode.encode q) (some (List.replicate q true)) ((Q cfg w H+1)*(2*(Q cfg w H+1)+2))) := by
  let q := J5.rowPrecision cfg.a cfg.k0 w.length (i+1)
  have hq : q ≤ Q cfg w H := rowPrecision_le_Q cfg w H hi
  have hw : (PEJ3WeightEncode.encode q).length ≤ Q cfg w H + 1 := by
    rw [← PEJ3WeightEncode.encode_scans]
    exact PEJ3WeightEncode.encode_scans_le (hq.trans Nat.lt_two_pow_self.le)
  obtain ⟨r⟩ := PEJ5UnaryPrecision.rowPrecision_unary_time cfg.a cfg.k0 w.length i
  refine ⟨⟨r.toEvalsTo, r.steps_le_m.trans ?_⟩⟩
  change (q+1)*(2*(PEJ3WeightEncode.encode q).length+2) ≤ _
  exact Nat.mul_le_mul (Nat.add_le_add_right hq 1) (by omega)

#print axioms threshold_cross_machines
#print axioms row_unary_time_window
end CoconutDecember.PEJ5WindowMachineTime

namespace CoconutDecember.PEJ5WindowMachineTime.ObservationMachine

open Turing TM2 MachineCost
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (Cell Cursor)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ5FramedRowAndCache (HiddenAt fractionOf fractionOf_value fractionOf_positive)
open PEJ5ThresholdConstMul (productWord cross_comparison)

def leftMagnitude (threshold current : RationalWord) : List Bool :=
  productWord (value threshold.numerator.2) current.denominator

def rightMagnitude (threshold current : RationalWord) : List Bool :=
  productWord (value threshold.denominator) current.numerator.2

/-- The left sign is fixed with the threshold. The right sign is read from
the row's saved sign stack while both multiplier outputs are already in place. -/
def attachProductSigns {K Λ β : Type} (left right sign : K) (entry : Λ) (negative : Bool) :
    Stmt (Symbols K) Λ (Registers × β) :=
  .pop sign (fun r s => ({r.1 with rightBit := s.join}, r.2))
    (.push left (fun _ => some negative)
      (.push right (fun r => r.1.rightBit)
        (.load (fun r => (reset,r.2)) (.goto (fun _ => entry)))))

section Sticky
variable {K Λ : Type} [DecidableEq K] (left right sign : K) (attach entry loop resume : Λ)
  (program : Λ → Stmt (Symbols K) Λ (Registers × Bool))

def outputStacks (base : K → List (Option Bool)) (threshold current : RationalWord) :
    K → List (Option Bool) :=
  productStacks left right (Function.update base sign (some current.numerator.1 :: base sign))
    (leftMagnitude threshold current) (rightMagnitude threshold current)

/-- The tick count includes reading the saved sign, adding both sign headers,
consuming the returned magnitude words, and recording the sticky bit. -/
def stickyProductRun (base : K → List (Option Bool)) (threshold current : RationalWord)
    (old result : Bool) : Prop :=
  Runs (TM2.step program)
    ⟨some attach, (reset,old), outputStacks left right sign base threshold current⟩
    ⟨some resume, (reset,result), productStacks left right base [] []⟩
    (max (leftMagnitude threshold current).length (rightMagnitude threshold current).length + 3)

private theorem sign_tick (lr : left ≠ right) (ls : left ≠ sign) (rs : right ≠ sign)
    (base : K → List (Option Bool)) (threshold current : RationalWord) (old : Bool)
    (code : program attach = attachProductSigns left right sign entry threshold.numerator.1) :
    TM2.step program ⟨some attach, (reset,old), outputStacks left right sign base threshold current⟩ =
      some ⟨some entry, (reset,old), productStacks left right base
        (threshold.numerator.1 :: leftMagnitude threshold current)
        (current.numerator.1 :: rightMagnitude threshold current)⟩ := by
  simp only [TM2.step, code, attachProductSigns, TM2.stepAux, outputStacks, productStacks]
  apply congrArg some
  apply congrArg (fun bank => TM2.Cfg.mk _ _ bank)
  funext k
  have sl := Ne.symm ls
  have sr := Ne.symm rs
  by_cases h₁ : k = right <;> by_cases h₂ : k = left <;> by_cases h₃ : k = sign <;>
    simp_all [Function.update]

theorem returnedProducts_sticky (lr : left ≠ right) (ls : left ≠ sign) (rs : right ≠ sign)
    (base : K → List (Option Bool)) (threshold current : RationalWord) (old : Bool)
    (signCode : program attach = attachProductSigns left right sign entry threshold.numerator.1)
    (loadCode : program entry = loadSigns left right loop)
    (loopCode : program loop = compareBits left right loop resume (· || ·)) :
    stickyProductRun left right sign attach resume program base threshold current old
      (old || thresholdLE threshold current) := by
  have first := sign_tick left right sign attach entry program lr ls rs base threshold current old signCode
  have scan := preparedProducts_exact left right loop resume (· || ·) program lr entry loadCode loopCode base
    (threshold.numerator.1, leftMagnitude threshold current)
    (current.numerator.1, rightMagnitude threshold current) old
  have correct : PEJ3SignedCompare.le (threshold.numerator.1, leftMagnitude threshold current)
      (current.numerator.1, rightMagnitude threshold current) = thresholdLE threshold current :=
    cross_comparison threshold.numerator.1 current.numerator.1 threshold.numerator.2
      threshold.denominator current.numerator.2 current.denominator
  rw [correct] at scan
  unfold stickyProductRun Runs
  rw [show max (leftMagnitude threshold current).length (rightMagnitude threshold current).length + 3 =
    (max (leftMagnitude threshold current).length (rightMagnitude threshold current).length + 2) + 1 by omega,
    Function.iterate_add_apply, Function.iterate_one]
  change (fun c => Option.bind c (TM2.step program))^[max (leftMagnitude threshold current).length
    (rightMagnitude threshold current).length + 2] (TM2.step program
      ⟨some attach, (reset,old), outputStacks left right sign base threshold current⟩) = _
  rw [first]
  exact scan

/-- For an actual returned frame there is one comparison receipt, with its
original terminator and logical row traffic. The physical sticky-bit segment
uses the words on that same frame and includes equality at the threshold. -/
theorem returnedHidden_sticky {d : ℕ} (lane : Fin d) (threshold : ℚ)
    (source : Cursor) (x : Fin d → ℚ) (hx : HiddenAt source x)
    (lr : left ≠ right) (ls : left ≠ sign) (rs : right ≠ sign)
    (base : K → List (Option Bool)) (old : Bool)
    (signCode : program attach = attachProductSigns left right sign entry (fractionOf threshold).numerator.1)
    (loadCode : program entry = loadSigns left right loop)
    (loopCode : program loop = compareBits left right loop resume (· || ·)) :
    ∃ (words : Fin d → RationalWord) (past tail : List Cell) (receipt : Observation),
      source = ⟨past, wordCells words ++ Cell.endRows :: tail⟩ ∧
      (∀ i, (words i).getValue = x i) ∧ observe lane threshold source = some receipt ∧
      receipt.after = ⟨(wordCells words).reverse ++ past, Cell.endRows :: tail⟩ ∧
      receipt.work = ⟨(wordCells words).length + 1, 0, (wordCells words).length,
        PEJ3AffineToBirthCache.denominatorWork words + thresholdScans (fractionOf threshold) (words lane)⟩ ∧
      receipt.accepted = decide (threshold ≤ x lane) ∧
      stickyProductRun left right sign attach resume program base (fractionOf threshold)
        (words lane) old (old || receipt.accepted) := by
  obtain ⟨words,past,tail,rfl,hden,hval⟩ := hx
  have phys := returnedProducts_sticky left right sign attach entry loop resume program lr ls rs
    base (fractionOf threshold) (words lane) old signCode loadCode loopCode
  refine ⟨words,past,tail,_,rfl,hval,compareHidden_words lane (fractionOf threshold) words hden past tail,
    rfl,rfl,?_,phys⟩
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_iff, fractionOf_value, hval] using
    thresholdLE_spec (fractionOf threshold) (words lane) (fractionOf_positive _) (hden lane)

end Sticky

/-- Sum of the two multiplication time allowances and the exact comparator
ticks. The constants depend only on the fixed threshold. -/
theorem returnedProducts_work_le (threshold current : RationalWord) (width : ℕ)
    (hn : current.numerator.2.length ≤ width) (hd : current.denominator.length ≤ width) :
    let a := value threshold.numerator.2
    let b := value threshold.denominator
    (2*current.denominator.length+2*a+3) + (2*current.numerator.2.length+2*b+3) +
      (max (leftMagnitude threshold current).length (rightMagnitude threshold current).length + 3) ≤
      5*width + 3*(a+b) + 9 := by
  dsimp only [leftMagnitude, rightMagnitude]
  have hl := PEJ5ThresholdConstMul.productWord_length_le (value threshold.numerator.2) current.denominator
  have hr := PEJ5ThresholdConstMul.productWord_length_le (value threshold.denominator) current.numerator.2
  omega

private def checkProgram (negative : Bool) (l : Fin 4) :
    Stmt (Symbols (Fin 4)) (Fin 4) (Registers × Bool) :=
  if l = 0 then attachProductSigns 0 1 2 1 negative
  else if l = 1 then loadSigns 0 1 2
  else if l = 2 then compareBits 0 1 2 3 (· || ·)
  else .halt

private def checkSticky (threshold current : RationalWord) (old expected : Bool) : Bool :=
  let base : Fin 4 → List (Option Bool) := fun _ => [none, some false, none]
  let start : Cfg (Symbols (Fin 4)) (Fin 4) (Registers × Bool) :=
    ⟨some 0, (reset,old), outputStacks 0 1 2 base threshold current⟩
  let n := max (leftMagnitude threshold current).length (rightMagnitude threshold current).length + 3
  match (fun c => Option.bind c (TM2.step (checkProgram threshold.numerator.1)))^[n] (some start) with
  | none => false
  | some c => c.l == some 3 && c.var == (reset,expected) &&
    (c.stk 0).isEmpty && (c.stk 1).isEmpty && c.stk 2 == base 2 && c.stk 3 == base 3

-- 1/2 = 2/4 with padding on both input fields, and signed zero.
#guard checkSticky ⟨(false,[true]),[false,true]⟩ ⟨(false,[false,true,false]),[false,false,true,false]⟩ false true
#guard checkSticky ⟨(false,[]),[true]⟩ ⟨(true,[false,false]),[true,false]⟩ false true
-- 3 exceeds −2, with and without a previous acceptance.
#guard checkSticky ⟨(false,[true,true]),[true]⟩ ⟨(true,[false,true]),[true]⟩ false false
#guard checkSticky ⟨(false,[true,true]),[true]⟩ ⟨(true,[false,true]),[true]⟩ true true

#print axioms returnedProducts_sticky
#print axioms returnedHidden_sticky
#print axioms returnedProducts_work_le
end CoconutDecember.PEJ5WindowMachineTime.ObservationMachine

namespace CoconutDecember.PEJ5WindowMachineTime.FixedWindow

open Turing MachineCost
open EntryMachine (Ports Labels Register Stmt Config Symbol)
open Function (update)

abbrev Control (L : Type) := Unit ⊕ (L ⊕ Bool)

def setup : Control L := .inl ()
def row (label : L) : Control L := .inr (.inl label)
def answer (b : Bool) : Control L := .inr (.inr b)

def rowLabel (label : L) : Labels (Control L) := .inr (row label)
def exitLabel (b : Bool) : Labels (Control L) := .inr (answer b)

private def mark (initial : S) (b : Bool) : Register S := (some (some b), initial)
private def seen (v : Register S) : Bool := v.1.join.getD false

private def seedStmt {A L S : Type} (first : L) : List A → Stmt A (Control L) S
  | [] => .goto (fun _ => rowLabel first)
  | c::cs => .push (.inr c) (fun _ => none) (seedStmt first cs)

def seedPayload {A : Type} [DecidableEq A] :
    List A → (A → List Symbol) → A → List Symbol
  | [], payload => payload
  | c::cs, payload => seedPayload cs (update payload c (none :: payload c))

/-- The BOS tag is the two-bit little-endian encoding of token zero.
Only the designated cache slots receive an empty-record marker. -/
def bootPayload {A : Type} [DecidableEq A] (event : A) (caches : List A) :
    A → List Symbol :=
  seedPayload caches (update (fun _ => []) event [some false, some false])

def instruction {A L S : Type} (event out : A) (first : L) (initial : S)
    (caches : List A) (order : List (Ports A)) (body : L → Stmt A (Control L) S) :
    Control L → Stmt A (Control L) S
  | .inl () => .push (.inr event) (fun _ => some false)
      (.push (.inr event) (fun _ => some false) (seedStmt first caches))
  | .inr (.inl l) => body l
  | .inr (.inr b) => FixedExit.scan (.inr out) (some b) (exitLabel b)
      (none, initial) (mark initial) seen order

section Machine

variable {A L S : Type} [DecidableEq A] [Fintype A] [Fintype L] [Fintype S]
  (event out : A) (first : L) (initial : S) (caches : List A) (order : List (Ports A))
  (body : L → Stmt A (Control L) S)

/-- The parser, cache initialization, row code and clearing exit are all
labels of one fixed machine. -/
def machine : FinTM2 :=
  EntryMachine.machine setup (answer false)
    (instruction event out first initial caches order body) out initial

def booted (w : List Bool) (H : ℕ) : Config A (Control L) S :=
  EntryMachine.config (rowLabel first) initial [] [] (w.map some) (H.bits.map some)
    (bootPayload event caches)

def inputTicks (w : List Bool) (H : ℕ) : ℕ := 2*(w.length+H.bits.length)+5

end Machine

private theorem update_extra {A : Type} [DecidableEq A]
    (raw scratch w h : List Symbol) (more : A → List Symbol) (slot : A) (xs : List Symbol) :
    update (EntryMachine.tapeContents raw scratch w h more) (.inr slot) xs =
      EntryMachine.tapeContents raw scratch w h (update more slot xs) := by
  funext k
  rcases k with p | a
  · cases p <;> simp [EntryMachine.tapeContents]
  · by_cases same : a = slot <;> simp [EntryMachine.tapeContents, same]

private theorem tape_extra {A : Type} (raw scratch w h : List Symbol)
    (more : A → List Symbol) (slot : A) :
    EntryMachine.tapeContents raw scratch w h more (.inr slot) = more slot := rfl

private theorem seedEval {A L S : Type} [DecidableEq A] (first : L) (initial : S)
    (caches : List A) (w h : List Symbol) (more : A → List Symbol) :
    TM2.stepAux (seedStmt first caches) (none, initial)
      (EntryMachine.tapeContents [] [] w h more) =
      EntryMachine.config (rowLabel first) initial [] [] w h (seedPayload caches more) := by
  induction caches generalizing more with
  | nil => rfl
  | cons c cs ih =>
    simpa [seedStmt, seedPayload, update_extra, tape_extra] using (ih (update more c (none :: more c)))

private theorem seedTick {A L S : Type} [DecidableEq A] [Fintype A] [Fintype L] [Fintype S]
    (event out : A) (first : L) (initial : S) (caches : List A) (order : List (Ports A))
    (body : L → Stmt A (Control L) S) (w : List Bool) (H : ℕ) :
    (machine event out first initial caches order body).step
      (EntryMachine.config (.inr setup) initial [] [] (w.map some) (H.bits.map some) (fun _ => [])) =
      some (booted event first initial caches w H) := by
  change some (TM2.stepAux (instruction event out first initial caches order body setup)
    (none, initial) (EntryMachine.tapeContents [] [] (w.map some) (H.bits.map some) (fun _ => []))) =
    some (booted event first initial caches w H)
  simpa [instruction, setup, booted, bootPayload, update_extra, tape_extra] using
    congrArg some (seedEval first initial caches (w.map some) (H.bits.map some)
      (update (fun _ => []) event [some false, some false]))

private theorem joinRuns {σ : Type} (tick : σ → Option σ) {a b c : σ} {n m : ℕ}
    (first : Runs tick a b n) (rest : Runs tick b c m) : Runs tick a c (m+n) := by
  unfold Runs at first rest ⊢
  rw [Function.iterate_add_apply, first]
  exact rest

section Endpoints

variable {A L S : Type} [DecidableEq A] [Fintype A] [Fintype L] [Fintype S]
  (event out : A) (first : L) (initial : S) (caches : List A) (order : List (Ports A))
  (body : L → Stmt A (Control L) S)

local notation "M" => machine event out first initial caches order body

/-- From the literal input to BOS and the empty cache frames of the same
machine, with the input parsing and initialization both charged. -/
theorem windowMachine_entry (w : List Bool) (H : ℕ) :
    Runs (M).step (initList M (windowInput w H)) (booted event first initial caches w H)
      (inputTicks w H) := by
  have entry := EntryMachine.windowMachine_entry setup (answer false)
    (instruction event out first initial caches order body) out initial w H
  dsimp only at entry
  change Runs (M).step (initList M (windowInput w H))
    (EntryMachine.config (.inr setup) initial [] [] (w.map some) (H.bits.map some) (fun _ => []))
    (2*(w.length+H.bits.length)+4) at entry
  have single : Runs (M).step
      (EntryMachine.config (.inr setup) initial [] [] (w.map some) (H.bits.map some) (fun _ => []))
      (booted event first initial caches w H) 1 :=
    seedTick event out first initial caches order body w H
  convert joinRuns (M).step entry single using 1
  unfold inputTicks
  omega

/-- A single answer cell remains after all old stack symbols are removed. -/
theorem windowMachine_finish (cover : ∀ k, k ∈ order) (hit : Bool) (src : (M).Cfg)
    (label : src.l = some (exitLabel hit)) :
    Runs (M).step src (haltList M [some hit]) (FixedExit.liveCells (K := Ports A) src.stk+1) := by
  have installed (b : Bool) :
      (M).m (exitLabel b) =
        FixedExit.program M order exitLabel (mark initial) seen (fun b => some b) b := rfl
  obtain ⟨l, v, tapes⟩ := src
  change l = some (exitLabel hit) at label
  subst l
  exact FixedExit.runs_haltList M order cover exitLabel (mark initial) seen (fun _ => rfl)
    (fun b => some b) installed hit v tapes

theorem inputTicks_le (w : List Bool) (H : ℕ) :
    inputTicks w H ≤ 2*windowLength w H+1 := by
  have bits : H.bits.length ≤ H := by
    rw [Nat.size_eq_bits_len, Nat.size_le]
    exact Nat.lt_two_pow_self
  unfold inputTicks windowLength eosRow
  omega

/-- Compose the literal input transition sequence, each row of the
existing window, and the literal clearing exit on one machine. -/
theorem windowMachine_time {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (valid : cfg.Valid) (w : List Bool) (H : ℕ)
    (cover : ∀ k, k ∈ order) (classify : (M).Cfg → Phase)
    (represents : {i : ℕ} → Prefix net i → (M).Cfg → Prop)
    (rowBudget : Counts) (cleanupBudget : ℕ)
    (bootRep : represents (start (net := net)) (booted event first initial caches w H))
    (rowRuns : ∀ i < windowLength w H, ∀ (before : Prefix net i) (after : Prefix net (i+1)) src,
      step cfg w before = some after → represents before src →
      ∃ dst ticks, Runs (M).step src dst ticks ∧ represents after dst ∧
        (tally (phaseAt (M).step classify src) ticks).Fits rowBudget)
    (returnRep : ∀ (out : Prefix net (windowLength w H)) src, represents out src →
      src.l = some (exitLabel out.accepted) ∧ FixedExit.liveCells (K := Ports A) src.stk ≤ cleanupBudget) :
    Nonempty (TM2OutputsInTime M (windowInput w H) (some [some (finiteWindowHit cfg w H)])
      (inputTicks w H + windowLength w H*rowBudget.total + cleanupBudget+1)) := by
  obtain ⟨result, src, n, running, stored, middle, bound⟩ :=
    runWindow_bitTime_le cfg w H (M).step classify represents rowBudget valid _ bootRep rowRuns
  obtain ⟨label, cleanup⟩ := returnRep result src stored
  have firstRun := windowMachine_entry event out first initial caches order body w H
  have lastRun := windowMachine_finish event out first initial caches order body cover
    result.accepted src label
  have actual : finiteWindowHit cfg w H = result.accepted := by
    simp [finiteWindowHit, running]
  rw [actual]
  refine ⟨⟨⟨FixedExit.liveCells (K := Ports A) src.stk+1 + (n+inputTicks w H), ?_⟩, ?_⟩⟩
  · exact joinRuns (M).step (joinRuns (M).step firstRun middle) lastRun
  · change FixedExit.liveCells (K := Ports A) src.stk+1 + (n+inputTicks w H) ≤ _
    omega

end Endpoints

end CoconutDecember.PEJ5WindowMachineTime.FixedWindow

namespace CoconutDecember.PEJ5WindowMachineTime.FixedWindow

open EntryMachine (Symbol)
open PEJ3ScoreTape (Cell Cursor)
open PEJ5FramedRowAndCache (CacheAt)

variable {A : Type} [DecidableEq A]

private theorem seedPayload_at (caches : List A) (distinct : caches.Nodup)
    (old : A → List Symbol) (slot : A) :
    seedPayload caches old slot = if slot ∈ caches then none :: old slot else old slot := by
  induction caches generalizing old with
  | nil => simp [seedPayload]
  | cons c cs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    rw [seedPayload, ih rest]
    by_cases same : slot = c
    · subst slot
      simp [fresh]
    · simp [same, Function.update]

/-- Exact contents of every auxiliary stack after initialization. -/
theorem bootPayload_lookup (event : A) (caches : List A)
    (distinct : caches.Nodup) (disjoint : event ∉ caches) (slot : A) :
    bootPayload event caches slot =
      if slot = event then [some false,some false] else if slot ∈ caches then [none] else [] := by
  rw [bootPayload, seedPayload_at caches distinct]
  by_cases same : slot = event
  · subst slot
    simp [disjoint]
  · by_cases member : slot ∈ caches <;> simp [same, member, Function.update]

theorem bootPayload_cache (event : A) (caches : List A) (distinct : caches.Nodup)
    (disjoint : event ∉ caches) {slot : A} (member : slot ∈ caches) :
    bootPayload event caches slot = [none] := by
  have different : slot ≠ event := fun h => disjoint (h ▸ member)
  simp [bootPayload_lookup event caches distinct disjoint, different, member]

/-- The record body excludes the terminal cell. The live empty cache cursor
starts at the endRows cell, whose representation is one separator symbol. -/
theorem emptyCache_wire (k v : Nat) :
    PEJ3CacheValueProjection.cacheCells ([] : List (PEJ3CacheValueProjection.CacheRow k v)) = [] ∧
    StoredFrames.wire (PEJ3CacheValueProjection.cacheCells
      ([] : List (PEJ3CacheValueProjection.CacheRow k v)) ++ [Cell.endRows]) = [none] := by
  exact ⟨rfl, rfl⟩

theorem start_cache_cursor {d D : Nat} (net : Fin D → I4.LayerWeights d)
    (j : Fin D) (h : Fin (net j).headCount) :
    (start (net := net)).live.caches j h = (⟨[],[Cell.endRows]⟩ : Cursor) := by
  simp [start, PEJ5FramedOnlineEvaluator.empty, PEJ5FramedRowAndCache.emit_framed]

abbrev HeadIndex {d D : Nat} (net : Fin D → I4.LayerWeights d) :=
  (j : Fin D) × Fin (net j).headCount

section Enumerate

omit [DecidableEq A]

/-- Enumerate one extra stack per actual layer and head, in their Fin order,
including layers with no heads. -/
def headPorts {d D : Nat} (net : Fin D → I4.LayerWeights d) (slot : HeadIndex net ↪ A) : List A :=
  ((List.finRange D).sigma (fun j => List.finRange (net j).headCount)).map slot

theorem headPorts_nodup {d D : Nat} (net : Fin D → I4.LayerWeights d) (slot : HeadIndex net ↪ A) :
    (headPorts net slot).Nodup :=
  ((List.nodup_finRange D).sigma fun j => List.nodup_finRange (net j).headCount).map slot.injective

theorem headPorts_mem {d D : Nat} (net : Fin D → I4.LayerWeights d) (slot : HeadIndex net ↪ A)
    (head : HeadIndex net) : slot head ∈ headPorts net slot := by
  obtain ⟨j,h⟩ := head
  apply List.mem_map_of_mem
  exact List.mem_sigma.mpr ⟨List.mem_finRange j,List.mem_finRange h⟩

theorem mem_headPorts_iff {d D : Nat} (net : Fin D → I4.LayerWeights d) (slot : HeadIndex net ↪ A)
    (a : A) : a ∈ headPorts net slot ↔ ∃ head, slot head = a := by
  constructor
  · intro hin
    obtain ⟨head, _, he⟩ := List.mem_map.mp hin
    exact ⟨head, he⟩
  · rintro ⟨head,rfl⟩
    exact headPorts_mem net slot head


end Enumerate

/-- An injection assigns distinct stacks to the actual layers and heads.
The first machine state carries the BOS event, the input word and deadline.
Every designated cache agrees with the right side of its precise start
cursor. The left side is empty, and its reference record set is empty. -/
theorem booted_start_fields {d D : Nat} (net : Fin D → I4.LayerWeights d)
    (event : A) (caches : List A) (distinct : caches.Nodup) (disjoint : event ∉ caches)
    (cacheSlot : HeadIndex net ↪ A) (covers : ∀ head, cacheSlot head ∈ caches)
    {L S : Type} (first : L) (initial : S) (w : List Bool) (H : Nat) :
    let before := booted event first initial caches w H
    let initialPrefix := start (net := net)
    before.l = some (rowLabel first) ∧
    before.stk (.inl .word) = w.map some ∧ before.stk (.inl .deadline) = H.bits.map some ∧
    before.stk (.inr event) = [some false,some false] ∧
    initialPrefix.live.hidden = none ∧ initialPrefix.accepted = false ∧ initialPrefix.observations = 0 ∧
    (∀ j h, let cur := initialPrefix.live.caches j h
      cur.left = [] ∧ before.stk (.inr (cacheSlot ⟨j,h⟩)) = StoredFrames.wire cur.right ∧
      CacheAt cur ((PEJ5KVOnline.empty net).cache j h) ((PEJ5KVOnline.empty net).birth j h)) ∧
    (∀ a, a ≠ event → a ∉ caches → before.stk (.inr a) = []) := by
  dsimp only
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,?_,?_⟩
  · change bootPayload event caches event = _
    simp [bootPayload_lookup event caches distinct disjoint]
  · intro j h
    have represented := (PEJ5FramedOnlineEvaluator.empty_framed net).2 j h
    refine ⟨?_,?_,represented⟩
    · rw [start_cache_cursor]
    · change bootPayload event caches (cacheSlot ⟨j,h⟩) = _
      rw [bootPayload_cache event caches distinct disjoint (covers ⟨j,h⟩), start_cache_cursor]
      rfl
  · intro a notEvent notCache
    change bootPayload event caches a = _
    simp [bootPayload_lookup event caches distinct disjoint, notEvent, notCache]

#guard bootPayload (0 : Fin 4) [1,3] 0 == [some false,some false]
#guard bootPayload (0 : Fin 4) [1,3] 1 == [none]
#guard bootPayload (0 : Fin 4) [1,3] 2 == []
#guard bootPayload (0 : Fin 4) [1,3] 3 == [none]

#print axioms headPorts_nodup
#print axioms headPorts_mem
#print axioms mem_headPorts_iff
#print axioms bootPayload_lookup
#print axioms bootPayload_cache
#print axioms emptyCache_wire
#print axioms start_cache_cursor
#print axioms booted_start_fields

end CoconutDecember.PEJ5WindowMachineTime.FixedWindow

namespace CoconutDecember.PEJ5WindowMachineTime.FixedWindow

theorem include_input_cleanup (J q C e input row clean : ℕ) (hJ : 1 ≤ J)
    (hi : input ≤ 2*J+1) (hr : row ≤ C*(J+q+1)^e) (hc : clean ≤ C*(J+q+1)^e) :
    input + J*row + clean + 1 ≤ J*((2*C+4)*(J+q+1)^e) := by
  let p := (J+q+1)^e
  have hp : 1 ≤ p := pow_pos (by omega : 0 < J+q+1) e
  have rowBound : J*row ≤ J*(C*p) := Nat.mul_le_mul_left J hr
  have cleanBound : clean ≤ J*(C*p) :=
    hc.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (C*p) hJ)
  have rawBound : 4*J ≤ (4*J)*p := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (4*J) hp
  change input + J*row + clean + 1 ≤ J*((2*C+4)*p)
  rw [show J*((2*C+4)*p) = J*(C*p) + J*(C*p) + (4*J)*p by ring]
  omega

end CoconutDecember.PEJ5WindowMachineTime.FixedWindow

namespace CoconutDecember.PEJ5WindowMachineTime.FixedWindow

open Turing MachineCost
open EntryMachine (Ports Stmt)

section
variable {A L S : Type} [DecidableEq A] [Fintype A] [Fintype L] [Fintype S]
  (event out : A) (first : L) (initial : S) (caches : List A) (order : List (Ports A))
  (body : L → Stmt A (Control L) S)

local notation "M" => machine event out first initial caches order body

/-- For a fixed recognizer and a fixed table of instructions, uniform row
and live-stack bounds give polynomial time on every word and deadline.
The run starts on the literal encoded input and halts with one answer cell. -/
theorem windowMachine_poly {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (valid : cfg.Valid) (hk : 1 ≤ cfg.k0)
    (cover : ∀ k, k ∈ order) (classify : (M).Cfg → Phase) (C e : Nat)
    (represents : (w : List Bool) → (H : Nat) → {i : Nat} → Prefix net i → (M).Cfg → Prop)
    (rowBudget : List Bool → Nat → Counts) (cleanupBudget : List Bool → Nat → Nat)
    (bootRep : ∀ w H, represents w H (start (net := net)) (booted event first initial caches w H))
    (rowRuns : ∀ w H i, i < windowLength w H →
      ∀ (before : Prefix net i) (after : Prefix net (i+1)) src,
        step cfg w before = some after → represents w H before src →
        ∃ dst ticks, Runs (M).step src dst ticks ∧ represents w H after dst ∧
          (tally (phaseAt (M).step classify src) ticks).Fits (rowBudget w H))
    (returnRep : ∀ w H (result : Prefix net (windowLength w H)) src, represents w H result src →
      src.l = some (exitLabel result.accepted) ∧ FixedExit.liveCells (K := Ports A) src.stk ≤ cleanupBudget w H)
    (rowCap : ∀ w H, (rowBudget w H).total ≤ C*(windowLength w H + Q cfg w H + 1)^e)
    (cleanupCap : ∀ w H, cleanupBudget w H ≤ C*(windowLength w H + Q cfg w H + 1)^e) :
    ∀ w H, Nonempty (TM2OutputsInTime M (windowInput w H) (some [some (finiteWindowHit cfg w H)])
      ((2*C+4)*(1+cfg.a*2^cfg.k0)^e * (windowLength w H + 1)^(1+cfg.k0*e))) := by
  intro w H
  obtain ⟨actual⟩ := windowMachine_time event out first initial caches order body cfg valid w H
    cover classify (represents w H) (rowBudget w H) (cleanupBudget w H)
    (bootRep w H) (rowRuns w H) (returnRep w H)
  have hJ : 1 ≤ windowLength w H := by simp only [windowLength, eosRow]; omega
  have allCosts := include_input_cleanup (windowLength w H) (Q cfg w H) C e
    (inputTicks w H) (rowBudget w H).total (cleanupBudget w H) hJ (inputTicks_le w H)
    (rowCap w H) (cleanupCap w H)
  have poly := fixed_majorant cfg.a cfg.k0 (windowLength w H) (Q cfg w H)
    (2*C+4) e hk (Q_le cfg w H)
  exact ⟨⟨actual.toEvalsTo, actual.steps_le_m.trans (allCosts.trans poly)⟩⟩

end
end CoconutDecember.PEJ5WindowMachineTime.FixedWindow

namespace CoconutDecember.PEJ5WindowMachineTime.FeedbackSchedule

open Turing EntryMachine
open MachineCost (Runs)
open PEJ5UnaryPrecision (unaryMachine)
open PEJ5InlineBool (Linked Banks liftStmt lift_trace)

theorem deadline_value (H : Nat) : PEJ3BitSubtract.value H.bits = H := by
  induction H using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    cases b <;> simp [PEJ3BitSubtract.value, PEJ3BitSubtract.digit, ih, Nat.bit]
    omega

/-- Read the parser's deadline stack and borrow its now-empty temporary stack.
The unary output goes into a distinct caller-owned slot. -/
def deadlinePorts {A : Type} (slot : A) : Option Bool ↪ Ports A where
  toFun
    | none => .inl .deadline
    | some false => .inl .temporary
    | some true => .inr slot
  inj' := by
    rintro (_ | (_ | _)) (_ | (_ | _)) h <;> simp_all

@[simp] private theorem inputPort {A : Type} (slot : A) :
    deadlinePorts slot none = Sum.inl Port.deadline := rfl
@[simp] private theorem borrowPort {A : Type} (slot : A) :
    deadlinePorts slot (some false) = Sum.inl Port.temporary := rfl
@[simp] private theorem countPort {A : Type} (slot : A) :
    deadlinePorts slot (some true) = Sum.inr slot := rfl

private theorem start_bank (w : List Bool) (j : Option Bool) :
    (initList unaryMachine w).stk j = (match j with | none => w | some _ => []) := by
  cases j <;> rfl

private theorem end_bank (xs : List Bool) (j : Option Bool) :
    (haltList unaryMachine xs).stk j = (if j = some true then xs else []) := by
  rcases j with _ | (_ | _) <;> rfl

/-- Convert the original parsed bits on the host itself. The result describes
every stack: the raw word and all unrelated cache frames are intact, the
binary and scratch stacks are empty, and the scheduler receives H markers. -/
theorem parsed_deadline {A L S β : Type} [DecidableEq A]
    (slot : A) (label : Option Bool ↪ Labels L) (ret : Labels L)
    (reg : Register S ≃ β × Option Bool) (table : Labels L → Stmt A L S)
    (code : ∀ l, table (label l) =
      liftStmt (deadlinePorts slot) label ret reg (unaryMachine.m l))
    (s : S) (saved : β) (registers : reg (none,s) = (saved,none))
    (w : List Bool) (H : Nat) (more : A → List Symbol) (available : more slot = []) :
    ∃ t ≤ (H+1)*(2*H.bits.length+2), Runs (TM2.step table)
      (config (label none) s [] [] (w.map some) (H.bits.map some) more)
      (config ret s [] [] (w.map some) [] (Function.update more slot (markers H))) t := by
  let base := tapeContents [] [] (w.map some) (H.bits.map some) more
  let start := config (label none) s [] [] (w.map some) (H.bits.map some) more
  have init : Linked (deadlinePorts slot) label ret reg saved base
      (initList unaryMachine H.bits) start := by
    refine ⟨rfl, (reg.symm_apply_eq.mpr registers.symm).symm, ?_, ?_⟩
    · intro j
      rw [start_bank]
      rcases j with _ | (_ | _)
      · rfl
      · rfl
      · exact available
    · intro _ _
      rfl
  obtain ⟨r⟩ := PEJ5UnaryPrecision.binary_unary_time H.bits
  obtain ⟨stop, run, finish⟩ := lift_trace (deadlinePorts slot) label ret reg unaryMachine.m table
    code saved base init r.steps
    (z := haltList unaryMachine (List.replicate (PEJ3BitSubtract.value H.bits) true))
    r.evals_in_steps
  rw [deadline_value] at finish
  obtain ⟨pc, regStop, banks, other⟩ := finish
  change stop.l = some ret at pc
  change stop.var = reg.symm (saved, none) at regStop
  have hs : stop.var = (none,s) := regStop.trans (reg.symm_apply_eq.mpr registers.symm)
  have takeChild (j : Option Bool) : stop.stk (deadlinePorts slot j) =
      (if j = some true then List.replicate H true else []).map some := by
    rw [← end_bank]
    exact banks j
  have tapes : stop.stk = tapeContents [] [] (w.map some) []
      (Function.update more slot (markers H)) := by
    funext k
    rcases k with p | a
    · cases p with
      | input =>
        exact other _ (by rintro (_ | (_ | _)) <;> simp)
      | word =>
        exact other _ (by rintro (_ | (_ | _)) <;> simp)
      | temporary => simpa [tapeContents] using takeChild (some false)
      | deadline => simpa [tapeContents] using takeChild none
    · by_cases eq : a = slot
      · subst a
        simpa [tapeContents, markers] using takeChild (some true)
      · have h := other (.inr a) (by rintro (_ | (_ | _)) <;> simp [Ne.symm eq])
        simpa [base, tapeContents, eq] using h
  have target : stop = config ret s [] [] (w.map some) [] (Function.update more slot (markers H)) := by
    cases stop
    congr
  refine ⟨r.steps, ?_, ?_⟩
  · simpa only [deadline_value] using r.steps_le_m
  · rw [← target]
    exact run

end CoconutDecember.PEJ5WindowMachineTime.FeedbackSchedule

namespace CoconutDecember.PEJ5WindowMachineTime.FixedWindow

open Turing EntryMachine
open MachineCost (Runs)
open FeedbackSchedule (deadlinePorts markers)
open PEJ5UnaryPrecision (unaryMachine)

variable {A L S β : Type} [DecidableEq A] [Fintype A] [Fintype L] [Fintype S]
    (event out : A) (first : L) (initial : S) (caches : List A) (order : List (Ports A))
    (body : L → Stmt A (Control L) S)

local notation "M" => machine event out first initial caches order body

/-- The unary stage can be the first ordinary instruction of the same fixed
machine after BOS and cache creation. The start is the literal input. -/
theorem windowMachine_deadline (slot : A) (label : Option Bool ↪ Labels (Control L))
    (ret : Labels (Control L)) (reg : Register S ≃ β × Option Bool) (saved : β)
    (firstPC : rowLabel first = label none) (ready : reg (none,initial) = (saved,none))
    (available : bootPayload event caches slot = [])
    (code : ∀ l, (M).m (label l) =
      PEJ5InlineBool.liftStmt (deadlinePorts slot) label ret reg (unaryMachine.m l))
    (w : List Bool) (H : Nat) :
    ∃ t ≤ inputTicks w H + (H+1)*(2*H.bits.length+2), Runs (M).step
      (initList M (windowInput w H))
      (config ret initial [] [] (w.map some) []
        (Function.update (bootPayload event caches) slot (markers H))) t := by
  let table : Labels (Control L) → Stmt A (Control L) S :=
    EntryMachine.program setup (answer false) (instruction event out first initial caches order body)
  have tableCode : ∀ l, table (label l) =
      PEJ5InlineBool.liftStmt (deadlinePorts slot) label ret reg (unaryMachine.m l) := code
  obtain ⟨n, bound, unary⟩ := FeedbackSchedule.parsed_deadline slot label ret reg table tableCode
    initial saved ready w H (bootPayload event caches) available
  have entry := windowMachine_entry event out first initial caches order body w H
  have oneMachine : (M).step = TM2.step table := EntryMachine.machine_step _ _ _ _ _
  rw [oneMachine] at entry ⊢
  unfold booted at entry
  rw [firstPC] at entry
  refine ⟨n+inputTicks w H, by omega, ?_⟩
  unfold Runs at entry unary ⊢
  rw [Function.iterate_add_apply, entry]
  exact unary

end CoconutDecember.PEJ5WindowMachineTime.FixedWindow

namespace CoconutDecember.PEJ5WindowMachineTime.DeadlineChecks

open Turing EntryMachine
open PEJ5UnaryPrecision (unaryMachine)

abbrev A := Fin 4
abbrev L := Option Bool ⊕ Bool
abbrev S := Bool × Option Bool
abbrev PC := Labels (FixedWindow.Control L)
abbrev Live := Config A (FixedWindow.Control L) S
abbrev K := Ports A

def cache : A := 1
def slot : A := 2
def child : Option Bool ↪ PC :=
  ⟨fun l => FixedWindow.rowLabel (.inl l), fun _ _ e => Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj e)))⟩
def ret : PC := FixedWindow.rowLabel (.inr false)
def again : PC := FixedWindow.rowLabel (.inr true)
def reg : Register S ≃ (Option Symbol × Bool) × Option Bool := (Equiv.prodAssoc _ _ _).symm
def order : List K :=
  [.inl .input, .inl .temporary, .inl .word, .inl .deadline, .inr 0, .inr 1, .inr 2, .inr 3]

def code : L → Stmt A (FixedWindow.Control L) S
  | .inl l => PEJ5InlineBool.liftStmt (FeedbackSchedule.deadlinePorts slot)
      child ret reg (unaryMachine.m l)
  | .inr false => FeedbackSchedule.instruction (.inr slot) again
      (FixedWindow.exitLabel false) FixedWindow.exitLabel Prod.fst
  | .inr true => .push (.inr cache) (fun _ => some true) (.goto (fun _ => ret))

def host (b : Bool) : FinTM2 :=
  FixedWindow.machine 0 3 (.inl none) (b,none) [cache] order code

def seek (b : Bool) (stop : PC) : Nat → Live → Option (Nat × Live)
  | fuel, live => if live.l == some stop then some (0,live) else
    match fuel with
    | 0 => none
    | n+1 => do
      let next ← (host b).step live
      let (t, last) ← seek b stop n next
      return (t+1,last)

def check (w : List Bool) (h : Nat) (b : Bool) : Bool := Id.run do
  let tBoot := FixedWindow.inputTicks w h
  let limit := tBoot + (h+1)*(2*h.bits.length+2)
  let some (t,ready) := seek b ret limit (initList (host b) (windowInput w h)) | return false
  let some (s,emit) := seek b (FixedWindow.exitLabel b) (2*h+1) ready | return false
  return decide (t ≤ limit) && (h != 0 || t == tBoot+2) && (h != 4 || t == tBoot+22) &&
    ready.var == (none,(b,none)) && ready.stk (.inl .word) == w.map some &&
    ready.stk (.inr cache) == [none] && ready.stk (.inr 0) == [some false,some false] &&
    (ready.stk (.inl .deadline)).isEmpty && (ready.stk (.inl .temporary)).isEmpty &&
    ready.stk (.inr slot) == List.replicate h (some true) && s == 2*h+1 &&
    emit.stk (.inr cache) == List.replicate h (some true) ++ [none] &&
    emit.stk (.inl .word) == w.map some && (emit.stk (.inr slot)).isEmpty

def checks := do
  let w ← [[], [true], [false,true,false]]
  let h ← List.range 17
  let b ← [false,true]
  return check w h b

#guard checks.length = 102
#guard checks.all id
#print axioms FeedbackSchedule.deadline_value
#print axioms FeedbackSchedule.parsed_deadline
#print axioms FixedWindow.windowMachine_deadline

end CoconutDecember.PEJ5WindowMachineTime.DeadlineChecks

namespace CoconutDecember.PEJ5WindowMachineTime

open PEJ5FramedOnlineEvaluator (Position)

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}

-- Only the row precision uses the input length; the positional parameters
-- stored in the finite instruction table depend on the recognizer.
theorem position_fixed (cfg : Recognizer net) (w : List Bool) :
    position cfg w = position cfg [] := by
  cases mode : cfg.encoding <;> rfl

theorem radii_fixed (cfg : Recognizer net) (w : List Bool) (i : ℕ) :
    radii cfg w i = radii cfg [] i := by
  cases mode : cfg.encoding <;> rfl

theorem position_noPE (cfg : Recognizer net) (mode : cfg.encoding = .none)
    (w : List Bool) (i : ℕ) :
    (position cfg w).evaluate cfg.a cfg.k0 w.length i = some ⟨0, ⟨0, 0⟩⟩ := by
  simp [position, mode, Position.evaluate]

theorem finiteWindowHit_zero_iff (cfg : Recognizer net) (w : List Bool)
    (valid : cfg.Valid) :
    finiteWindowHit cfg w 0 = true ↔ ReferenceHit cfg w (eosRow w) := by
  rw [finiteWindowHit_iff cfg w valid]
  simp


namespace FixedWindow

/-- Budget the literal parsing, unary deadline conversion, and one
feedback-gate transition per continued row plus its final empty test. -/
theorem deadlineControl_le (w : List Bool) (H : ℕ) :
    inputTicks w H + (H+1)*(2*H.bits.length+2) + (H+1) ≤
      4*(windowLength w H+1)^2 := by
  let J := windowLength w H
  have hH : H ≤ J := by simp [J, windowLength]
  have bits : H.bits.length ≤ H := by
    rw [Nat.size_eq_bits_len, Nat.size_le]
    exact Nat.lt_two_pow_self
  have transfer : (H+1)*(2*H.bits.length+2) ≤ (J+1)*(2*(J+1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have schedule := inputTicks_le w H
  change _ ≤ 4*(J+1)^2
  have sumControl : inputTicks w H + (H+1) ≤ 2*(J+1)^2 := by
    have schedule' : inputTicks w H ≤ 2*J+1 := schedule
    have spare : 2 ≤ J := by simp [J, windowLength, eosRow]; omega
    have big : 2*(J+1) ≤ (J+1)^2 := by
      rw [pow_two]
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left (J+1) (by omega : 2 ≤ J+1)
    omega
  have same : (J+1)*(2*(J+1)) = 2*(J+1)^2 := by ring
  rw [same] at transfer
  omega

end FixedWindow

end CoconutDecember.PEJ5WindowMachineTime

namespace CoconutDecember.PEJ5WindowMachineTime.RawEmbedding

open Turing TM2
open PEJ5FramedRowAndCache (fractionOf emitHidden HiddenAt)
open PEJ5FramedOnlineEvaluator (referenceInput)
open EntryMachine.RawEvent (tokenCode)

abbrev Symbol := Option Bool
abbrev Register (S : Type) := Option Symbol × S
abbrev Instruction (K Λ S : Type) := Stmt (fun _ : K => Symbol) Λ (Register S)

/-- This instruction sequence is compiled from one fixed table row. No
transition traverses an input-dependent list in the control register. -/
private def literal {K Λ S : Type} (out : K) :
    List Symbol → Instruction K Λ S → Instruction K Λ S
  | [], cont => cont
  | c::cs, cont => literal out cs (.push out (fun _ => c) cont)

private theorem literal_exec {K Λ S : Type} [DecidableEq K] (out : K) (cells : List Symbol)
    (cont : Instruction K Λ S) (v : Register S) (bank : K → List Symbol) :
    TM2.stepAux (literal out cells cont) v bank =
      TM2.stepAux cont v (Function.update bank out (cells ++ bank out)) := by
  induction cells generalizing cont with
  | nil => simp [literal]
  | cons c cs ih => simp [literal, ih, TM2.stepAux]

private def emitRow {K Λ S : Type} (out : K) (cont : Λ) (cells : List Symbol) : Instruction K Λ S :=
  literal out cells (.load (fun v => (none,v.2)) (.goto (fun _ => cont)))

private def reject {K Λ S : Type} (bad : Λ) : Instruction K Λ S :=
  .load (fun v => (none,v.2)) (.goto (fun _ => bad))

private def rowNumber (lo hi : Bool) : Fin 4 :=
  match lo,hi with
  | false,false => 0
  | true,false => 1
  | false,true => 2
  | true,true => 3

private def chooseHigh {K Λ S : Type} (event out : K) (next bad : Λ)
    (rows : Fin 4 → List Symbol) (lo : Bool) : Instruction K Λ S :=
  .peek event (fun v c => (c,v.2))
    (.push event (fun _ => some lo)
      (.branch (fun v => v.1.join.isSome)
        (.branch (fun v => v.1.join.getD false)
          (emitRow out next (rows (rowNumber lo true)))
          (emitRow out next (rows (rowNumber lo false)))) (reject bad)))

/-- Inspect the two tagged event bits, restore the original event and push
the selected constant frame onto the output stack. -/
def instruction {K Λ S : Type} (event out : K) (next bad : Λ) (rows : Fin 4 → List Symbol) :
    Instruction K Λ S :=
  .pop event (fun v c => (c,v.2))
    (.branch (fun v => v.1.join.isSome)
      (.branch (fun v => v.1.join.getD false)
        (chooseHigh event out next bad rows true) (chooseHigh event out next bad rows false))
      (reject bad))

def table {d : ℕ} (embed : Fin 4 → Fin d → ℚ) (token : Fin 4) : List Symbol :=
  StoredFrames.storage (fun i => fractionOf (embed token i))

variable {K Λ S : Type} [DecidableEq K]

private theorem step_bits (event out : K) (different : event ≠ out) (atPC next bad : Λ)
    (rows : Fin 4 → List Symbol) (program : Λ → Instruction K Λ S)
    (code : program atPC = instruction event out next bad rows)
    (lo hi : Bool) (tail : List Symbol) (s : S) (base : K → List Symbol) :
    let bank := Function.update base event (some lo :: some hi :: tail)
    TM2.step program ⟨some atPC,(none,s),bank⟩ = some ⟨some next,(none,s),
      Function.update bank out (rows (rowNumber lo hi) ++ base out)⟩ := by
  have oe := Ne.symm different
  cases lo <;> cases hi <;>
    simp [code, instruction, chooseHigh, emitRow, literal_exec, oe, TM2.step, TM2.stepAux]

/-- One TM2 transition writes exactly one fixed table entry. Its finite
statement contains one output push per literal cell; that count is fixed by
the recognizer. The exact bank equality preserves all other payload. -/
theorem raw_step {d L : ℕ} {net : Fin L → I4.LayerWeights d} (cfg : Recognizer net)
    (event out : K) (different : event ≠ out) (atPC next bad : Λ)
    (program : Λ → Instruction K Λ S)
    (code : program atPC = instruction event out next bad (table cfg.embedding))
    (token : Fin 4) (tail : List Symbol) (s : S) (bank : K → List Symbol)
    (tag : bank event = tokenCode token ++ tail) (empty : bank out = []) :
    TM2.step program ⟨some atPC,(none,s),bank⟩ =
      some ⟨some next,(none,s),Function.update bank out (table cfg.embedding token)⟩ := by
  have token_eq : rowNumber (token.val.testBit 0) (token.val.testBit 1) = token := by
    fin_cases token <;> rfl
  have h := step_bits event out different atPC next bad (table cfg.embedding) program code
    (token.val.testBit 0) (token.val.testBit 1) tail s bank
  have restored : Function.update bank event
      (some (token.val.testBit 0) :: some (token.val.testBit 1) :: tail) = bank := by
    change Function.update bank event (tokenCode token ++ tail) = bank
    rw [← tag, Function.update_eq_self]
  simpa only [restored,token_eq,empty,List.append_nil] using h

theorem table_raw_frame {d : ℕ} (embed : Fin 4 → Fin d → ℚ) (token : Fin 4) :
    table embed token = StoredFrames.wire (emitHidden (embed token)).input.right ∧
      HiddenAt (emitHidden (embed token)).input (embed token) := by
  exact ⟨by simp [table, StoredFrames.storage, emitHidden, PEJ5FramedRowAndCache.emit_framed],
    PEJ5FramedRowAndCache.emitHidden_rep _⟩

theorem raw_nope_input {d L : ℕ} {net : Fin L → I4.LayerWeights d} (cfg : Recognizer net)
    (w : List Bool) (i : ℕ) (token : Fin 4) (raw : rawAt w i = some token)
    (nope : cfg.encoding = .none) :
    PEJ5FramedOnlineEvaluator.referenceInputs (position cfg w) cfg.a cfg.k0 w.length cfg.embedding (events w) i =
      PEJ5KVOnline.Input.raw (cfg.embedding token) := by
  simp [PEJ5FramedOnlineEvaluator.referenceInputs, position, nope, events, raw,
    PEJ5FramedOnlineEvaluator.Position.referenceOffset, PEJ5FramedOnlineEvaluator.Position.offset,
    referenceInput, PEJ5FramedOnlineEvaluator.Input.toMode, PEJ6OnlineTrajectoryError.numericInput]

/-- The evaluator's zero-offset raw branch receives the same decoded
embedding, even when its arithmetic emits a different fraction encoding. -/
theorem raw_nope_prepared {d L : ℕ} {net : Fin L → I4.LayerWeights d} (cfg : Recognizer net)
    (w : List Bool) (i : ℕ) (token : Fin 4) (raw : rawAt w i = some token)
    (nope : cfg.encoding = .none) (previous : Option PEJ3ScoreTape.Cursor) :
    (position cfg w).evaluate cfg.a cfg.k0 w.length i = some ⟨0,⟨0,0⟩⟩ ∧
      ∃ p, PEJ5FramedOnlineEvaluator.prepareInput cfg.embedding (events w i) 0 previous = some p ∧
        HiddenAt p.tape.input (cfg.embedding token) := by
  obtain ⟨out, h, hv⟩ := PEJ5FramedOnlineEvaluator.shiftInput_framed
    (emitHidden (cfg.embedding token)).input (cfg.embedding token) 0
    (PEJ5FramedRowAndCache.emitHidden_rep _)
  refine ⟨by simp [position, nope, PEJ5FramedOnlineEvaluator.Position.evaluate],
    ⟨out.tape, (emitHidden (cfg.embedding token)).traffic.plus out.work⟩, ?_, ?_⟩
  · simp [PEJ5FramedOnlineEvaluator.prepareInput, events, raw, h]
  · simpa only [add_zero] using hv

private def testEmbedding (token : Fin 4) (_ : Fin 1) : ℚ :=
  if token = 0 then 0 else if token = 1 then 1/2 else if token = 2 then -3/2 else 5

private def testProgram (l : Fin 3) : Instruction (Fin 4) (Fin 3) Bool :=
  if l = 0 then instruction 0 1 1 2 (table testEmbedding) else .halt

private def checkToken (token : Fin 4) : Bool :=
  let eventTail : List Symbol := [none,some true]
  let original : Fin 4 → List Symbol := fun k =>
    if k = 0 then tokenCode token ++ eventTail else if k = 1 then [] else [none,some false]
  let start : Cfg (fun _ : Fin 4 => Symbol) (Fin 3) (Register Bool) := ⟨some 0,(none,true),original⟩
  match TM2.step testProgram start with
  | none => false
  | some stop => stop.l == some 1 && stop.var == (none,true) &&
      stop.stk 1 == table testEmbedding token && stop.stk 0 == original 0 &&
      stop.stk 2 == original 2 && stop.stk 3 == original 3

#guard checkToken 0
#guard checkToken 1
#guard checkToken 2
#guard checkToken 3

#print axioms raw_step
#print axioms table_raw_frame
#print axioms raw_nope_input
#print axioms raw_nope_prepared
end CoconutDecember.PEJ5WindowMachineTime.RawEmbedding

namespace CoconutDecember.PEJ5WindowMachineTime.CacheSpace

open Turing
open EntryMachine (Ports Stmt)
open MachineCost (Runs)
open PEJ3ScoreTape (Cell encodeRows_length)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)

/-- A cleanup tick removes exactly one existing symbol, before the final
answer tick. A bound on every live stack therefore bounds the literal exit. -/
theorem cleanup_le {K : Type} {Γ : K → Type} [Fintype K]
    (tapes : (k : K) → List (Γ k)) (W : Nat) (width : ∀ k, (tapes k).length ≤ W) :
    FixedExit.liveCells tapes + 1 ≤ 1 + Fintype.card K * W := by
  have h : FixedExit.liveCells tapes ≤ ∑ _ : K, W := Finset.sum_le_sum (fun k _ => width k)
  simpa [Nat.add_comm, Nat.mul_comm] using Nat.add_le_add_left h 1

section Finish
variable {A L S : Type} [DecidableEq A] [Fintype A] [Fintype L] [Fintype S]
    (event out : A) (first : L) (initial : S) (caches : List A) (order : List (Ports A))
    (body : L → Stmt A (FixedWindow.Control L) S)

local notation "M" => FixedWindow.machine event out first initial caches order body

theorem finish_le (cover : ∀ k, k ∈ order) (b : Bool) (src : (M).Cfg)
    (label : src.l = some (FixedWindow.exitLabel b)) (W : Nat)
    (width : ∀ k : Ports A, (src.stk k).length ≤ W) :
    ∃ t ≤ 1 + Fintype.card (Ports A)*W, Runs (M).step src (haltList M [some b]) t :=
  ⟨FixedExit.liveCells (K := Ports A) src.stk+1, cleanup_le (K := Ports A) src.stk W width,
   FixedWindow.windowMachine_finish event out first initial caches order body cover b src label⟩
end Finish

/-- One unary birth delimiter is followed by a sign and a stop on every
key and value coordinate, including coordinates with an empty magnitude. -/
theorem record_length {k v : Nat} (r : CacheRow k v) :
    (encodeRecord r).length = r.birth+1 +
      (∑ i, ((r.keys i).2.length+2)) + (∑ i, ((r.values i).2.length+2)) := by
  simp [encodeRecord, PEJ3BirthValueTape.encodeBirth, encodeRows_length,
    List.map_ofFn, List.sum_ofFn, Function.comp_def]
  omega

theorem record_length_le {k v : Nat} (r : CacheRow k v) (birth key value : Nat)
    (hb : r.birth ≤ birth) (hk : ∀ i, (r.keys i).2.length ≤ key)
    (hv : ∀ i, (r.values i).2.length ≤ value) :
    (encodeRecord r).length ≤ birth+1 + k*(key+2) + v*(value+2) := by
  rw [record_length]
  have keys : (∑ i, ((r.keys i).2.length+2)) ≤ ∑ _ : Fin k, (key+2) :=
    Finset.sum_le_sum (fun i _ => Nat.add_le_add_right (hk i) 2)
  have vals : (∑ i, ((r.values i).2.length+2)) ≤ ∑ _ : Fin v, (value+2) :=
    Finset.sum_le_sum (fun i _ => Nat.add_le_add_right (hv i) 2)
  simpa using Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hb 1) keys) vals

/-- Every encoded record contributes its own physical length. The final
end marker and any preserved stale suffix are charged separately. -/
theorem cache_stack_le {k v : Nat} (rows : List (CacheRow k v)) (tail : List Cell) (J B : Nat)
    (count : rows.length ≤ J) (size : ∀ r ∈ rows, (encodeRecord r).length ≤ B) :
    (cacheCells rows ++ Cell.endRows :: tail).length ≤ J*B+1+tail.length := by
  have data (rs : List (CacheRow k v)) (h : ∀ r ∈ rs, (encodeRecord r).length ≤ B) :
      (cacheCells rs).length ≤ rs.length * B := by
    induction rs with
    | nil => simp [cacheCells]
    | cons r rs ih =>
      change (encodeRecord r ++ cacheCells rs).length ≤ (rs.length+1)*B
      rw [List.length_append, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))) (h r (by simp))
  have bound := (data rows size).trans (Nat.mul_le_mul_right B count)
  simp only [List.length_append, List.length_cons]
  omega

/-- For fixed head dimensions, a uniform Q bound on births and magnitudes
gives an explicit cache length linear in the number of rows and in Q+2.
A one-symbol-per-cell host encoding keeps the same length. -/
theorem cache_wire_le {k v : Nat} {α : Type} (symbol : Cell → α)
    (rows : List (CacheRow k v)) (tail : List Cell) (J q : Nat) (count : rows.length ≤ J)
    (birth : ∀ r ∈ rows, r.birth ≤ q)
    (keys : ∀ r ∈ rows, ∀ i, (r.keys i).2.length ≤ q)
    (vals : ∀ r ∈ rows, ∀ i, (r.values i).2.length ≤ q) :
    ((cacheCells rows ++ Cell.endRows :: tail).map symbol).length ≤
      J*((k+v+1)*(q+2)) + 1 + tail.length := by
  rw [List.length_map]
  apply cache_stack_le rows tail J ((k+v+1)*(q+2)) count
  intro r hr
  have h := record_length_le r q q q (birth r hr) (keys r hr) (vals r hr)
  calc
    _ ≤ q+1 + k*(q+2) + v*(q+2) := h
    _ ≤ q+2 + k*(q+2) + v*(q+2) := by omega
    _ = (k+v+1)*(q+2) := by ring

end CoconutDecember.PEJ5WindowMachineTime.CacheSpace

namespace CoconutDecember.PEJ5WindowMachineTime.CacheBoundChecks

open PEJ3ScoreTape PEJ3CacheValueProjection

private def row (birth a b c : Nat) : CacheRow 2 1 where
  birth := birth
  keys i := if i = 0 then (true,List.replicate a false) else (false,List.replicate b true)
  values _ := (true,List.replicate c true)

private def checks : List Bool := do
  let birth ← [0,1,4]
  let a ← [0,2]
  let b ← [0,3]
  let c ← [0,1,4]
  let stale ← [0,1,6]
  let r := row birth a b c
  let second := row 1 1 0 2
  let suffix := List.replicate stale Cell.stop
  let raw := cacheCells [r,second] ++ Cell.endRows :: suffix
  let R := birth + a + b + c + 7
  let cap := max R 11
  let q := max 2 (max birth (max a (max b c)))
  return (encodeRecord r).length == R && (encodeRecord second).length == 11 &&
    raw.length == R+11+1+stale && decide (raw.length ≤ 2*cap+1+stale) &&
    decide (raw.length ≤ 2*(4*(q+2))+1+stale)

#guard checks.length = 108
#guard checks.all id
#guard (encodeRecord (⟨0,Fin.elim0,Fin.elim0⟩ : CacheRow 0 0)).length = 1
#guard (cacheCells ([] : List (CacheRow 0 0)) ++ [Cell.endRows,Cell.stop]).length = 2
#print axioms CacheSpace.cleanup_le
#print axioms CacheSpace.finish_le
#print axioms CacheSpace.record_length
#print axioms CacheSpace.record_length_le
#print axioms CacheSpace.cache_stack_le
#print axioms CacheSpace.cache_wire_le

end CoconutDecember.PEJ5WindowMachineTime.CacheBoundChecks

namespace CoconutDecember.PEJ5WindowMachineTime.CacheSpace

open PEJ3ScoreTape (Cell Cursor)

/-- Use two physical stacks for each cache cursor. One contains the reversed
left prefix, the other starts at the current cell and includes its suffix. -/
def holds (cur : Cursor) (left right : List (Option Bool)) : Prop :=
  left = StoredFrames.wire cur.left ∧ right = StoredFrames.wire cur.right

/-- Relate the actual old row words and unused tail to the stack encoding
needed by the row simulation. This uses the two cursor representations. -/
theorem cache_extension_wire {before after : Cursor}
    (extension : PEJ5FramedRowAndCache.ExtendsCache before after)
    {left right left' right' : List (Option Bool)}
    (old : holds before left right) (new : holds after left' right') :
    ∃ record : List (Option Bool),
      left' = record.reverse ++ left ∧ right' = none :: right.tail.drop record.length := by
  obtain ⟨record, hl, hr⟩ := extension
  refine ⟨StoredFrames.wire record, ?_, ?_⟩
  · rw [new.1, hl, old.1]
    simp [StoredFrames.wire]
  · rw [new.2, hr, old.2]
    simp [StoredFrames.wire]

theorem window_prefix_cache_extension {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (w : List Bool) (valid : cfg.Valid) {s t : ℕ} (hst : s ≤ t)
    {before : Prefix net s} {after : Prefix net t}
    (hb : runPrefix cfg w s = some before) (ha : runPrefix cfg w t = some after)
    (j : Fin D) (k : Fin (net j).headCount)
    {left right left' right' : List (Option Bool)}
    (old : holds (before.live.caches j k) left right)
    (new : holds (after.live.caches j k) left' right') :
    ∃ record : List (Option Bool),
      left' = record.reverse ++ left ∧ right' = none :: right.tail.drop record.length :=
  cache_extension_wire (runPrefix_cache_preserved cfg w valid hst hb ha j k) old new

end CoconutDecember.PEJ5WindowMachineTime.CacheSpace

namespace CoconutDecember.PEJ5WindowMachineTime.BinaryRegister

open EntryMachine (Ports Labels Symbol Register Config Stmt)
open Turing TM2 MachineCost
open PEJ3ScoreSignEncode (increment)
open PEJ3WeightEncode (encode)
private theorem increment_encode (n : Nat) : (increment (encode n)).1 = encode (n+1) := by
  have h := PEJ3ScoreSignEncode.negSucc_payload_spec PEJ3BitSubtract.value rfl
    (fun b bs => by cases b <;> rfl) n (encode n)
    (PEJ3WeightEncode.encode_value n) (PEJ3WeightEncode.encode_canonical n)
  exact congrArg Prod.snd (h.2.2.2.2 _ (PEJ3WeightEncode.encode_canonical _)
    (PEJ3WeightEncode.encode_value _))

def carryLength : List Bool → ℕ
  | true::bits => carryLength bits+1
  | _ => 0

theorem carryLength_le (bits : List Bool) : carryLength bits ≤ bits.length := by
  induction bits with
  | nil => rfl
  | cons b s ih => cases b <;> simp [carryLength, ih]

private def remember {S : Type} (s : Register S) (x : Option Symbol) : Register S := (x,s.2)

private def jump {A L S : Type} (label : Labels L) : Stmt A L S :=
  .load (fun r => (none,r.2)) (.goto (fun _ => label))

/-- Ripple through the existing little-endian bits, saving one zero for
each carry. The halt branch rejects an unexpected delimiter. -/
def scanInstruction {A L S : Type} (counter scratch : Ports A) (scan rewind : Labels L) :
    Stmt A L S :=
  .pop counter remember
    (.branch (fun r => r.1 == some (some true))
      (.push scratch (fun _ => some false) (jump scan))
      (.branch (fun r => match r.1 with | some none => false | _ => true)
        (.push counter (fun _ => some true) (jump rewind))
        .halt))

section Run
variable {A L S : Type} [DecidableEq A] (counter scratch : Ports A)
  (scan rewind done : Labels L) (table : Labels L → Stmt A L S)

private theorem chain {α : Type} (step : α → Option α)
    {a b c : α} {n m : ℕ} (front : Runs step a b n) (back : Runs step b c m) :
    Runs step a c (m+n) := by
  unfold Runs at *
  rw [Function.iterate_add_apply, front]
  exact back

/-- The carry scan and the reversal run on the same installed table. Unrelated stacks retain their full contents. -/
theorem bump_runs (apart : counter ≠ scratch)
    (scanCode : table scan = scanInstruction counter scratch scan rewind)
    (rewindCode : table rewind = EntryMachine.reverseInstruction scratch counter rewind done)
    (host : S) (base : Ports A → List Symbol) (bits : List Bool) :
    Runs (TM2.step table)
      (EntryMachine.transferConfig counter scratch scan host base (bits.map some) [])
      (EntryMachine.transferConfig counter scratch done host base ((increment bits).1.map some) [])
      (2*carryLength bits+2) := by
  let atStart (l : Labels L) (b s : List Symbol) :=
    EntryMachine.transferConfig counter scratch l host base b s
  have transfer (l : Labels L) (b s : List Symbol) :
      EntryMachine.transferConfig scratch counter l host base s b = atStart l b s := by
    unfold atStart EntryMachine.transferConfig EntryMachine.transferStacks
    rw [Function.update_comm apart.symm]
  have split :
      ∀ (bs : List Bool) (saved : List Symbol),
        ∃ front : List Bool,
          Runs (TM2.step table) (atStart scan (bs.map some) saved)
            (atStart rewind (front.map some) (List.replicate (carryLength bs) (some false) ++ saved))
            (carryLength bs+1) ∧
          List.replicate (carryLength bs) false ++ front = (increment bs).1 := by
    intro bs
    induction bs with
    | nil =>
      intro saved
      refine ⟨[true], ?_, rfl⟩
      change TM2.step table (atStart scan [] saved) = some (atStart rewind [some true] saved)
      simp [atStart, EntryMachine.transferConfig, EntryMachine.transferStacks, scanCode,
        scanInstruction, remember, jump, apart, Function.update_comm apart.symm]
    | cons bit rest ih =>
      intro saved
      cases bit with
      | false =>
        refine ⟨true::rest, ?_, rfl⟩
        change TM2.step table (atStart scan (some false::rest.map some) saved) =
          some (atStart rewind (some true::rest.map some) saved)
        simp [atStart, EntryMachine.transferConfig, EntryMachine.transferStacks, scanCode,
          scanInstruction, remember, jump, apart, Function.update_comm apart.symm]
      | true =>
        have single : Runs (TM2.step table) (atStart scan ((true::rest).map some) saved)
            (atStart scan (rest.map some) (some false::saved)) 1 := by
          change TM2.step table (atStart scan (some true::rest.map some) saved) =
            some (atStart scan (rest.map some) (some false::saved))
          simp [atStart, EntryMachine.transferConfig, EntryMachine.transferStacks, scanCode,
            scanInstruction, remember, jump, apart, Function.update_comm apart.symm]
        obtain ⟨front, ran, hfront⟩ := ih (some false::saved)
        refine ⟨front, ?_, ?_⟩
        · simpa [carryLength, Nat.add_assoc, List.replicate_succ', List.append_assoc] using
            chain (TM2.step table) single ran
        · simp [carryLength, increment, List.replicate_succ, hfront]
  obtain ⟨front, scanned, hfront⟩ := split bits []
  simp only [List.append_nil] at scanned
  have restore := EntryMachine.reverseRuns table scratch counter rewind done apart.symm rewindCode host
    base (List.replicate (carryLength bits) (some false)) (front.map some)
  rw [transfer, transfer] at restore
  have words : (List.replicate (carryLength bits) (some false)) ++ front.map some =
      (increment bits).1.map some := by
    simpa using congrArg (List.map some) hfront
  simp only [List.reverse_replicate, words, List.length_replicate] at restore
  change Runs (TM2.step table) (atStart scan (bits.map some) []) (atStart done ((increment bits).1.map some) []) _
  convert chain (TM2.step table) scanned restore using 1
  omega


/-- Starting with the row index already on the counter stack, the next
row receives its canonical little-endian index within a linear bit bound. -/
theorem rowIndex_succ (apart : counter ≠ scratch)
    (scanCode : table scan = scanInstruction counter scratch scan rewind)
    (rewindCode : table rewind = EntryMachine.reverseInstruction scratch counter rewind done)
    (host : S) (base : Ports A → List Symbol) (i W : ℕ) (width : i ≤ 2^W) :
    ∃ t ≤ 2*W+4, Runs (TM2.step table)
      (EntryMachine.transferConfig counter scratch scan host base ((encode i).map some) [])
      (EntryMachine.transferConfig counter scratch done host base ((encode (i+1)).map some) []) t := by
  have run := bump_runs counter scratch scan rewind done table apart scanCode rewindCode host base
    (encode i)
  rw [increment_encode i] at run
  have h := carryLength_le (encode i)
  have hwidth := PEJ3WeightEncode.encode_scans_le width
  rw [PEJ3WeightEncode.encode_scans] at hwidth
  exact ⟨_, by omega, run⟩

end Run
end CoconutDecember.PEJ5WindowMachineTime.BinaryRegister

namespace CoconutDecember.PEJ5WindowMachineTime.FeedbackCopy

open Turing TM2 MachineCost StoredFrames
open PEJ3CacheRoundCodes (RationalWord)

/-- The framed source still holds its terminator. Peek it and place the
identical terminator in front of the destination's existing tail. -/
def seed {K Λ β : Type} (source dest : K) (next : Λ) :
    Stmt (Symbols K) Λ (StoredFrames.Register β) :=
  .peek source (fun s x => (x,s.2)) <|
    .branch (fun s => s.1 == some none)
      (.push dest (fun _ => none) (.load (fun s => (none,s.2)) (.goto (fun _ => next))))
      .halt

/-- Drain the read backup into both the original stack and its feedback copy.
The outer option tests exhaustion; an inner none is a cell to be replayed. -/
def replay {K Λ β : Type} (source backup dest : K) (again done : Λ) :
    Stmt (Symbols K) Λ (StoredFrames.Register β) :=
  .pop backup (fun s x => (x,s.2)) <|
    .branch (fun s => s.1.isSome)
      (.push source (fun s => s.1.getD none)
        (.push dest (fun s => s.1.getD none)
          (.load (fun s => (none,s.2)) (.goto (fun _ => again)))))
      (.load (fun s => (none,s.2)) (.goto (fun _ => done)))

private theorem compose {X : Type} (f : X → Option X) {x y z : X} {a b : ℕ}
    (h₁ : Runs f x y a) (h₂ : Runs f y z b) : Runs f x z (b+a) := by
  unfold Runs at *
  rw [Function.iterate_add_apply, h₁]
  exact h₂

private theorem one {X : Type} (f : X → Option X) {x y : X}
    (h : f x = some y) : Runs f x y 1 := h

section

variable {K Λ β : Type} [DecidableEq K] (source backup dest : K)
  (sb : source ≠ backup) (sd : source ≠ dest) (bd : backup ≠ dest)
  (program : Λ → Stmt (Symbols K) Λ (StoredFrames.Register β))
  (base : K → List (Option Bool)) (host : β)

include sb sd bd in
theorem replay_exact (again done : Λ)
    (code : program again = replay source backup dest again done)
    (saved original target : List (Option Bool)) :
    Runs (TM2.step program)
      (atField source backup dest base again host original saved target)
      (atField source backup dest base done host (saved.reverse ++ original) []
        (saved.reverse ++ target)) (saved.length+1) := by
  induction saved generalizing original target with
  | nil =>
    apply one
    simp [atField, tapes, code, replay, sb, sd, bd, Function.update_comm sb.symm,
      Function.update_comm sd.symm, Function.update_comm bd.symm]
  | cons x xs ih =>
    have first : Runs (TM2.step program)
        (atField source backup dest base again host original (x::xs) target)
        (atField source backup dest base again host (x::original) xs (x::target)) 1 := by
      apply one
      simp [atField, tapes, code, replay, sb, sd, bd, Function.update_comm sb.symm,
        Function.update_comm sd.symm, Function.update_comm bd.symm]
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      compose (TM2.step program) first (ih (x::original) (x::target))

private theorem selected_empty (i : ℕ) (fields : List (List Bool)) :
    selected (fun _ => false) i fields = [] := by
  induction fields generalizing i with
  | nil => rfl
  | cons b bs ih => simp [selected, ih]

private theorem field_count (ws : List RationalWord) :
    (ws.flatMap rationalFields).length = 2*ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [rationalFields, ih]; omega

include sb sd bd in
/-- A feedback boundary copies precisely one encoded hidden row onto the raw
input stack and restores the previous hidden stack. Both tails and every
other stack are arbitrary. The counted labels depend only on fixed width d. -/
theorem feedbackCopy_exact {d : ℕ}
    (field : ℕ → Λ) (back done : Λ) (words : Fin d → RationalWord)
    (code : ∀ j < 2*d, program (field j) =
      fieldInstruction source backup dest (field j) (field (j+1)) false)
    (markCode : program (field (2*d)) = seed source dest back)
    (backCode : program back = replay source backup dest back done)
    (tail old : List (Option Bool)) :
    Runs (TM2.step program)
      (atField source backup dest base (field 0) host (storage words ++ tail) [] old)
      (atField source backup dest base done host (storage words ++ tail) [] (storage words ++ old))
      (2*(storage words).length) := by
  let fs := (List.ofFn words).flatMap rationalFields
  let payload := fieldsCells fs
  have count : fs.length = 2*d := by simp only [fs, field_count, List.length_ofFn]
  have framed : storage words = payload ++ [none] := storage_fields words
  have scan : Runs (TM2.step program)
      (atField source backup dest base (field 0) host (storage words ++ tail) [] old)
      (atField source backup dest base (field (2*d)) host (none::tail) payload.reverse old)
      payload.length := by
    have h := scanStored_exact source backup dest sb sd bd field (fun _ => false)
      program base host words (fun j hj => code j (count ▸ hj)) tail [] old
    simpa only [← count, List.append_nil, selected_empty, List.reverse_nil, List.nil_append]
      using h
  have mark : Runs (TM2.step program)
      (atField source backup dest base (field (2*d)) host (none::tail) payload.reverse old)
      (atField source backup dest base back host (none::tail) payload.reverse (none::old)) 1 := by
    apply one
    simp [atField, tapes, markCode, seed, sb, sd]
  have finish := replay_exact source backup dest sb sd bd program base host back done backCode
    payload.reverse (none::tail) (none::old)
  have h := compose (TM2.step program) (compose (TM2.step program) scan mark) finish
  simp [framed, List.append_assoc] at h ⊢
  convert h using 1
  omega

end

abbrev PC (d : ℕ) := Fin (2*d+1) ⊕ Bool

def fieldLabel (d i : ℕ) : PC d :=
  .inl ⟨min i (2*d), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- The installed finite controller has one label per field, plus a terminal
marker label, a reverse-replay label, and an exit. -/
def controller {K β : Type} (d : ℕ) (source backup dest : K) :
    PC d → Stmt (Symbols K) (PC d) (StoredFrames.Register β)
  | .inl i =>
    if i.val < 2*d then
      fieldInstruction source backup dest (.inl i) (fieldLabel d (i.val+1)) false
    else seed source dest (.inr false)
  | .inr false => replay source backup dest (.inr false) (.inr true)
  | .inr true => .halt

/-- Complete finite construction for a fixed hidden dimension. -/
theorem controller_exact {K β : Type} [DecidableEq K] {d : ℕ}
    (source backup dest : K) (sb : source ≠ backup) (sd : source ≠ dest) (bd : backup ≠ dest)
    (base : K → List (Option Bool)) (host : β) (words : Fin d → RationalWord)
    (tail old : List (Option Bool)) :
    Runs (TM2.step (controller d source backup dest))
      (atField source backup dest base (fieldLabel d 0) host (storage words ++ tail) [] old)
      (atField source backup dest base (.inr true) host (storage words ++ tail) [] (storage words ++ old))
      (2*(storage words).length) := by
  apply feedbackCopy_exact source backup dest sb sd bd _ base host (fieldLabel d) (.inr false) _ words
  · intro j hj
    simp [controller, fieldLabel, Nat.min_eq_left (Nat.le_of_lt hj), hj]
  · simp [controller, fieldLabel]
  · rfl

/-- From the row evaluator's actual represented hidden cursor the copy
produces a represented input cursor for the same coordinates. The
destination's cursor past and trailing cells are freely chosen. -/
theorem controller_hidden {K β : Type} [DecidableEq K] {d : ℕ}
    (source backup dest : K) (sb : source ≠ backup) (sd : source ≠ dest) (bd : backup ≠ dest)
    (base : K → List (Option Bool)) (host : β)
    {previous : PEJ3ScoreTape.Cursor} {x : Fin d → ℚ}
    (h : PEJ5FramedRowAndCache.HiddenAt previous x)
    (destPast destTail : List PEJ3ScoreTape.Cell) :
    ∃ (copy : PEJ3ScoreTape.Cursor) (words : Fin d → RationalWord),
      PEJ5FramedRowAndCache.HiddenAt copy x ∧ copy.left = destPast ∧
      copy.right = PEJ3CacheRoundCodes.wordCells words ++ PEJ3ScoreTape.Cell.endRows :: destTail ∧
      Runs (TM2.step (controller d source backup dest))
        (atField source backup dest base (fieldLabel d 0) host (wire previous.right) [] (wire destTail))
        (atField source backup dest base (.inr true) host (wire previous.right) [] (wire copy.right))
        (2*(storage words).length) := by
  rcases h with ⟨words, past, tail, rfl, positive, values⟩
  refine ⟨⟨destPast, _⟩, words, ⟨words, destPast, destTail, rfl, positive, values⟩, rfl, rfl, ?_⟩
  simpa [wire, storage] using
    controller_exact source backup dest sb sd bd base host words (wire tail) (wire destTail)

end CoconutDecember.PEJ5WindowMachineTime.FeedbackCopy

namespace CoconutDecember.PEJ5WindowMachineTime.FeedbackCopy

open Turing MachineCost StoredFrames PEJ5FramedOnlineEvaluator
open PEJ5FramedRowAndCache (HiddenAt)
open PEJ3ScoreTape (Cursor Cell)
open PEJ3CacheRoundCodes (RationalWord)

/-- At an actual scheduled post-EOS event, the copied hidden row supplies
exactly the vector consumed by the reference NoPE feedback preparation. -/
theorem scheduled_noPE_copy {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K β : Type} [DecidableEq K] (source backup dest : K)
    (sb : source ≠ backup) (sd : source ≠ dest) (bd : backup ≠ dest)
    (base : K → List (Option Bool)) (host : β)
    (cfg : Recognizer net) (noPE : cfg.encoding = .none)
    (w : List Bool) (i : ℕ) (post : eosRow w ≤ i)
    {previous : Cursor} {x : Fin d → ℚ} (hidden : HiddenAt previous x)
    (destPast destTail : List Cell) :
    ∃ (pos : PositionResult) (prepared : Prepared) (copy : Cursor) (words : Fin d → RationalWord),
      (position cfg w).evaluate cfg.a cfg.k0 w.length i = some pos ∧
      pos = ⟨0, ⟨0, 0⟩⟩ ∧
      prepareInput cfg.embedding (events w i) pos.offset (some previous) = some prepared ∧
      (referenceInput cfg.embedding (events w i) pos.offset).prepare (some x) = some x ∧
      HiddenAt prepared.tape.input x ∧ HiddenAt copy x ∧
      Runs (TM2.step (controller d source backup dest))
        (atField source backup dest base (fieldLabel d 0) host (wire previous.right) [] (wire destTail))
        (atField source backup dest base (.inr true) host (wire previous.right) [] (wire copy.right))
        (2*(storage words).length) := by
  obtain ⟨copy, words, live, _, _, run⟩ :=
    controller_hidden source backup dest sb sd bd base host hidden destPast destTail
  obtain ⟨prepared, returned, represented⟩ := shiftInput_framed previous x 0 hidden
  refine ⟨⟨0, ⟨0, 0⟩⟩, prepared, copy, words, position_noPE cfg noPE w i, rfl, ?_, ?_,
    ?_, live, run⟩
  · simpa only [events_feedback w post, prepareInput, Option.bind_some] using returned
  · simp [events_feedback w post, referenceInput, Input.toMode, PEJ6OnlineTrajectoryError.numericInput,
      PEJ5KVOnline.Input.prepare]
  · simpa only [add_zero] using represented

/-- For geometric PE the scheduled preparation consumes the actual reduced
scalar returned by J.11. Its order controls the product sum and receipt. -/
theorem scheduled_geometric_prepare {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (B : ℚ) (hB : 1 < B) (geo : cfg.encoding = .geometric B)
    (w : List Bool) (H i : ℕ) (post : eosRow w ≤ i) (inside : i < windowLength w H)
    {source : Cursor} {x : Fin d → ℚ} (hidden : HiddenAt source x) :
    ∃ (pos : PositionResult) (prepared : Prepared),
      let z := PELogSeries.argument B
      let p := PEJ11ProductSum.productSum z.num.toNat z.den pos.work.seriesTerms
      (position cfg w).evaluate cfg.a cfg.k0 w.length i = some pos ∧
      pos.work.tailChecks = pos.work.seriesTerms+1 ∧ 0 < p.2 ∧
      pos.offset = mkRat (-(i*p.1 : ℕ) : ℤ) p.2 ∧
      prepareInput cfg.embedding (events w i) pos.offset (some source) = some prepared ∧
      (referenceInput cfg.embedding (events w i) pos.offset).prepare (some x) =
        some (fun j => x j + pos.offset) ∧
      HiddenAt prepared.tape.input (fun j => x j + pos.offset) := by
  obtain ⟨pos, ok, count, _, _⟩ := geometric_position_iterations cfg w H B hB geo i inside
  obtain ⟨den, fraction, _, _⟩ := geometric_position_fraction cfg w B hB geo i ok
  obtain ⟨prepared, returned, represented⟩ := shiftInput_framed source x pos.offset hidden
  refine ⟨pos, prepared, ok, count, den, fraction, ?_, ?_, represented⟩
  · simpa only [events_feedback w post, prepareInput, Option.bind_some] using returned
  · rw [events_feedback w post]
    rfl

end CoconutDecember.PEJ5WindowMachineTime.FeedbackCopy

#print axioms CoconutDecember.PEJ5WindowMachineTime.FeedbackCopy.scheduled_noPE_copy
#print axioms CoconutDecember.PEJ5WindowMachineTime.FeedbackCopy.scheduled_geometric_prepare

namespace CoconutDecember.PEJ5WindowMachineTime.StoredFrames

open Turing TM2 MachineCost EntryMachine
open PEJ3CacheRoundCodes (RationalWord)
open Function (update)

/-- The sign and magnitude of a selected operand return in little-endian
tape order. This pass reads the actual row and restores its entire frame
before transferring the operand into the caller's stack. -/
theorem readLane_exact {A L S : Type} {d : ℕ} [DecidableEq A]
    (source backup operand target : Ports A)
    (sb : source ≠ backup) (so : source ≠ operand) (bo : backup ≠ operand)
    (st : source ≠ target) (bt : backup ≠ target) (ot : operand ≠ target)
    (label : ℕ → Labels L) (collectDone resume : Labels L)
    (program : Labels L → EntryMachine.Stmt A L S) (host : S)
    (base : Ports A → List Symbol) (words : Fin d → RationalWord)
    (lane : Fin d) (denominator : Bool) (tail : List Symbol)
    (scanCode : ∀ j < ((List.ofFn words).flatMap rationalFields).length, program (label j) =
      fieldInstruction source backup operand (label j) (label (j+1))
        (decide (j = 2*lane.val + if denominator then 1 else 0)))
    (rewindCode : let stop := label ((List.ofFn words).flatMap rationalFields).length
      program stop = reverseInstruction backup source stop collectDone)
    (transferCode : program collectDone = reverseInstruction operand target collectDone resume) :
    let fields := (List.ofFn words).flatMap rationalFields
    let out := if denominator then signedBody (false,(words lane).denominator)
      else signedBody (words lane).numerator
    Runs (TM2.step program)
      (atField source backup operand base (label 0) host (storage words ++ tail) [] [])
      (atField source backup operand (update base target (out.map some ++ base target))
        resume host (storage words ++ tail) [] [])
      (2*(fieldsCells fields).length + out.length + 2) := by
  let fields := (List.ofFn words).flatMap rationalFields
  let out := if denominator then signedBody (false,(words lane).denominator)
    else signedBody (words lane).numerator
  let wireInput := storage words ++ tail
  let updated := update (update base source wireInput) backup []
  have picked : selected (fun j => decide (j = 2*lane.val + if denominator then 1 else 0)) 0 fields =
      out.map some := by
    cases denominator with
    | false => simpa [fields,out] using (selectedLane_exact words lane).1
    | true => simpa [fields,out] using (selectedLane_exact words lane).2
  have forward := scanStored_restore source backup operand sb so bo label collectDone
    (fun j => decide (j = 2*lane.val + if denominator then 1 else 0)) program base host
    words tail [] scanCode rewindCode
  simp only [fields, picked, List.append_nil] at forward
  have back := reverseRuns program operand target collectDone resume ot transferCode host
     updated (out.map some).reverse (base target)
  have moveStart :
      transferConfig operand target collectDone host updated (out.map some).reverse (base target) =
        atField source backup operand base collectDone host wireInput [] (out.map some).reverse := by
    simp only [transferConfig, atField, transferStacks, tapes]
    congr 1
    funext k
    by_cases hs : k = source <;> by_cases hb : k = backup <;> by_cases ho : k = operand <;>
      by_cases ht : k = target <;> simp_all [updated]
  have moveEnd :
      transferConfig operand target resume host updated [] (out.map some ++ base target) =
        atField source backup operand (update base target (out.map some ++ base target))
          resume host wireInput [] [] := by
    simp only [transferConfig, atField, transferStacks, tapes]
    congr 1
    funext k
    by_cases hs : k = source <;> by_cases hb : k = backup <;> by_cases ho : k = operand <;>
      by_cases ht : k = target <;> simp_all [updated]
  simp only [List.reverse_reverse, List.length_reverse, List.length_map, moveStart, moveEnd] at back
  change Runs (TM2.step program) _ (atField source backup operand _ resume host wireInput [] [])
    (2*(fieldsCells fields).length + out.length + 2)
  have before : Runs (TM2.step program)
      (atField source backup operand base (label 0) host wireInput [] [])
      (atField source backup operand base collectDone host wireInput [] (out.map some).reverse)
      (2*(fieldsCells fields).length+1) := by
    change Runs (TM2.step program)
      (atField source backup operand base (label 0) host wireInput [] [])
      (atField source backup operand base collectDone host wireInput [] (out.map some).reverse)
      (2*(fieldsCells ((List.ofFn words).flatMap rationalFields)).length+1)
    exact forward
  unfold Runs at before back ⊢
  rw [show 2*(fieldsCells fields).length + out.length + 2 =
    (out.length+1) + (2*(fieldsCells fields).length+1) by omega,
    Function.iterate_add_apply, before]
  exact back

end CoconutDecember.PEJ5WindowMachineTime.StoredFrames

namespace CoconutDecember.PEJ5WindowMachineTime.CacheAppend

open Turing
open MachineCost (Runs)
open StoredFrames (Symbols Register atField tapes wire)
open PEJ3ScoreTape (Cell)
open PEJ3CacheValueProjection (CacheRow encodeRecord)
open PEJ3CacheBirthWrite (appendAtEnd appendAtEnd_framed)

/-- Each transition either overwrites one cached cell and advances, or
overwrites the next cached cell with the terminal marker and returns.
The outer option distinguishes an empty source from a payload separator. -/
def instruction {K Λ β : Type} (source left right : K) (loop ret : Λ) :
    TM2.Stmt (Symbols K) Λ (Register β) :=
  .pop source (fun s c => (c,s.2))
    (.pop right (fun s _ => s)
      (.branch (fun s => s.1.isSome)
        (.push left (fun s => s.1.getD none)
          (.load (fun s => (none,s.2)) (.goto (fun _ => loop))))
        (.push right (fun _ => none)
          (.load (fun s => (none,s.2)) (.goto (fun _ => ret))))))

section
variable {K Λ β : Type} [DecidableEq K] (source left right : K) (loop ret : Λ)
    (table : Λ → TM2.Stmt (Symbols K) Λ (Register β))
    (sl : source ≠ left) (sr : source ≠ right) (lr : left ≠ right)
    (code : table loop = instruction source left right loop ret)
include sl sr lr code

theorem append_cells (base : K → List (Option Bool)) (s : β)
    (src past future : List (Option Bool)) :
    Runs (TM2.step table) (atField source left right base loop s src past future)
      (atField source left right base ret s [] (src.reverse ++ past)
        (none :: future.drop (src.length+1))) (src.length+1) := by
  induction src generalizing past future with
  | nil =>
    change TM2.step table (atField source left right base loop s [] past future) = some _
    simp [atField, tapes, code, instruction, sl, sr, lr, Function.update_comm sl.symm,
      Function.update_comm sr.symm, Function.update_comm lr.symm]
  | cons h xs ih =>
    have one : TM2.step table (atField source left right base loop s (h::xs) past future) =
        some (atField source left right base loop s xs (h::past) future.tail) := by
      simp [atField, tapes, code, instruction, sl, sr, lr, Function.update_comm sl.symm,
        Function.update_comm sr.symm, Function.update_comm lr.symm]
    have rest := ih (h::past) future.tail
    rw [← List.drop_one, List.drop_drop] at rest
    unfold Runs at rest ⊢
    rw [Function.iterate_succ_apply]
    change (fun x => Option.bind x (TM2.step table))^[xs.length+1]
      (TM2.step table (atField source left right base loop s (h::xs) past future)) = some _
    rw [one]
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using rest

end

section Fixed
open EntryMachine (Ports Labels Stmt)
variable {A L S : Type} [DecidableEq A] [Fintype A] [Fintype L] [Fintype S]
    (event out : A) (first : L) (initial : S) (caches : List A) (order : List (Ports A))
    (body : L → Stmt A (FixedWindow.Control L) S)

local notation "M" => FixedWindow.machine event out first initial caches order body

/-- The host's exact post-call cursor agrees with the semantic cache append,
including the unmodified old left prefix and the residual stale right tail. -/
theorem append_record {k v : Nat} (r : CacheRow k v) (past tail : List Cell)
    (source left right : Ports A) (loop ret : Labels (FixedWindow.Control L))
    (sl : source ≠ left) (sr : source ≠ right) (lr : left ≠ right)
    (code : (M).m loop = instruction source left right loop ret)
    (base : Ports A → List (Option Bool)) (s : S) :
    ∃ result, appendAtEnd r ⟨past, Cell.endRows :: tail⟩ = some result ∧
      result.writes = (encodeRecord r).length+1 ∧ Runs (M).step
        (atField source left right base loop s (wire (encodeRecord r)) (wire past)
          (wire (Cell.endRows :: tail)))
        (atField source left right base ret s [] (wire result.tape.left)
          (wire result.tape.right)) result.writes := by
  let table : Labels (FixedWindow.Control L) → Stmt A (FixedWindow.Control L) S :=
    EntryMachine.program FixedWindow.setup (FixedWindow.answer false)
      (FixedWindow.instruction event out first initial caches order body)
  have actual := append_cells source left right loop ret table sl sr lr code base s
    (wire (encodeRecord r)) (wire past) (wire (Cell.endRows :: tail))
  refine ⟨_, appendAtEnd_framed r past tail, rfl, ?_⟩
  have stepEq : (M).step = TM2.step table := EntryMachine.machine_step _ _ _ _ _
  rw [stepEq]
  change Runs (Cfg := EntryMachine.Config A (FixedWindow.Control L) S) (TM2.step table)
    (atField source left right base loop s (wire (encodeRecord r)) (wire past)
      (wire (Cell.endRows :: tail)))
    (atField source left right base ret s [] (wire ((encodeRecord r).reverse ++ past))
      (wire (Cell.endRows :: tail.drop (encodeRecord r).length))) ((encodeRecord r).length+1)
  simpa [wire, List.map_reverse, List.map_drop] using actual

end Fixed
end CoconutDecember.PEJ5WindowMachineTime.CacheAppend

namespace CoconutDecember.PEJ5WindowMachineTime.CacheAppendChecks

open Turing EntryMachine PEJ3ScoreTape PEJ3CacheValueProjection
open StoredFrames (wire atField)

abbrev A := Fin 4
abbrev K := Ports A
abbrev PC := Labels (FixedWindow.Control Bool)
abbrev Cfg := Config A (FixedWindow.Control Bool) Bool

def source : K := .inr 0
def left : K := .inr 1
def right : K := .inr 2
def loop : PC := FixedWindow.rowLabel false
def ret : PC := FixedWindow.rowLabel true
def base (_ : K) : List Symbol := [none,some true,none]

def body (b : Bool) : Stmt A (FixedWindow.Control Bool) Bool :=
  if b then .halt else CacheAppend.instruction source left right loop ret
def machine : FinTM2 := FixedWindow.machine 0 3 false false [] [] body

def stepN (n : Nat) (c : Cfg) : Option Cfg :=
  (fun x : Option Cfg => x.bind machine.step)^[n] (some c)

def check (src olderBytes suffix : List Symbol) (b : Bool) : Bool := Id.run do
  let start := atField source left right base loop b src olderBytes (none::suffix)
  let some before := stepN src.length start | return false
  let some out := machine.step before | return false
  let out : Cfg := out
  return before.l == some loop && before.var == (none,b) && (before.stk source).isEmpty &&
    out.l == some ret && out.var == (none,b) && (out.stk source).isEmpty &&
    out.stk left == src.reverse ++ olderBytes && out.stk right == none :: suffix.drop src.length &&
    out.stk (.inr 3) == base (.inr 3) && out.stk (.inl .word) == base (.inl .word)

def record (birth a b : Nat) (neg : Bool) : CacheRow 1 1 :=
  ⟨birth, fun _ => (neg,List.replicate a false), fun _ => (!neg,List.replicate b true)⟩

def checks : List Bool := do
  let h ← [0,3]
  let a ← [0,2]
  let b ← [0,1,4]
  let neg ← [false,true]
  let t ← [0,1,3,11,18]
  let stale := (List.range t).map (fun j => if j % 2 == 0 then Cell.stop else Cell.bit false)
  let previous := (cacheCells [record 2 0 1 true]).reverse
  let r := record h a b neg
  let expected := h+1+(a+2)+(b+2)
  let ref := PEJ3CacheBirthWrite.appendAtEnd r ⟨previous,.endRows :: stale⟩
  return match ref with
  | none => false
  | some out =>
    out.writes == expected+1 && wire out.tape.left == (wire (encodeRecord r)).reverse ++ wire previous &&
      wire out.tape.right == none :: (wire stale).drop expected &&
      check (wire (encodeRecord r)) (wire previous) (wire stale) neg

#guard checks.length = 120
#guard checks.all id
#guard check [] [some false] [none,some true] true
#guard check [none,none,none] [none] [] false
#print axioms CacheAppend.append_cells
#print axioms CacheAppend.append_record

end CoconutDecember.PEJ5WindowMachineTime.CacheAppendChecks

namespace CoconutDecember.PEJ5WindowMachineTime.FeedbackCopyChecks

open Turing
open CoconutDecember
open PEJ5WindowMachineTime.FeedbackCopy
open PEJ5WindowMachineTime.StoredFrames

private def checkCopy {d : ℕ} (w : Fin d → PEJ3CacheRoundCodes.RationalWord) : Bool :=
  let buffer := storage w
  let tail := [none, some true, none]
  let destTail := [some true, some false, none]
  let rest := [none, none, some true]
  let base := fun (_ : Fin 4) => rest
  let ctrl := controller (β := Unit) d (0 : Fin 4) 1 2
  let start := atField (0 : Fin 4) 1 2 base (fieldLabel d 0) () (buffer ++ tail) [] destTail
  let next := fun (s : Option _) => s.bind (TM2.step ctrl)
  let read := next^[2*buffer.length] (some start)
  let prior := next^[2*buffer.length-1] (some start)
  match read, prior with
  | some c, some p => c.l == some (.inr true) && p.l != some (.inr true) &&
      c.stk 0 == buffer ++ tail && c.stk 1 == [] && c.stk 2 == buffer ++ destTail &&
      c.stk 3 == rest && c.var.1 == none
  | _, _ => false

#guard checkCopy (d := 0) Fin.elim0
#guard checkCopy (d := 2) ![⟨(true,[false,true,false]),[true,false]⟩, ⟨(false,[]),[true]⟩]
#print axioms PEJ5WindowMachineTime.FeedbackCopy.feedbackCopy_exact
#print axioms PEJ5WindowMachineTime.FeedbackCopy.controller_exact
#print axioms PEJ5WindowMachineTime.FeedbackCopy.controller_hidden

end CoconutDecember.PEJ5WindowMachineTime.FeedbackCopyChecks

namespace CoconutDecember.PEJ5WindowMachineTime.SequentialProducts

open Turing TM2 MachineCost PEJ5InlineBool
open PEJ5ThresholdConstMul (machine productWord product_time)

abbrev Addr := Option Bool
abbrev Carry (C : ℕ) := Fin (C+1) × Option Bool
abbrev Register (β : Type) (C D : ℕ) := (β × Carry D) × Carry C
abbrev Symbols (K : Type) : K → Type := fun _ => Option Bool
abbrev Program (K Λ β : Type) (C D : ℕ) := Λ → Stmt (Symbols K) Λ (Register β C D)

def rightView (β : Type) (C D : ℕ) : Register β C D ≃ (β × Carry C) × Carry D where
  toFun v := ((v.1.1,v.2),v.1.2)
  invFun v := ((v.1.1,v.2),v.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def loaded {K : Type} (p : Addr ↪ K) (input : List Bool) (bank : K → List (Option Bool)) : Prop :=
  bank (p none) = input.map some ∧ bank (p (some false)) = [] ∧ bank (p (some true)) = []

def finished {K : Type} (p : Addr ↪ K) (result : List Bool) (bank : K → List (Option Bool)) : Prop :=
  bank (p none) = [] ∧ bank (p (some false)) = [] ∧ bank (p (some true)) = result.map some

private theorem loaded_at {K : Type} (C : ℕ) (p : Addr ↪ K) (word : List Bool) {bank}
    (ready : loaded p word bank) (k : Addr) :
    bank (p k) = ((initList (machine C) word).stk k).map some := by
  cases k with
  | none => exact ready.1
  | some b => cases b with
    | false => exact ready.2.1
    | true => exact ready.2.2

private theorem finished_of {K : Type} (C : ℕ) (p : Addr ↪ K) (word : List Bool) {bank}
    (h : ∀ k, bank (p k) = ((haltList (machine C) word).stk k).map some) : finished p word bank :=
  ⟨h none,h (some false),h (some true)⟩

def start {K Λ β : Type} (C D : ℕ) (label : Addr ↪ Λ) (saved : β)
    (bank : K → List (Option Bool)) : Cfg (Symbols K) Λ (Register β C D) :=
  ⟨some (label none), ((saved,0,none),0,none), bank⟩

abbrev Labels (ρ : Type) := Addr ⊕ (Addr ⊕ ρ)

def leftLabel {ρ : Type} : Addr ↪ Labels ρ := ⟨Sum.inl, Sum.inl_injective⟩
def rightLabel {ρ : Type} : Addr ↪ Labels ρ :=
  ⟨fun k => .inr (.inl k),fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩

/-- A common finite controller whose two code equations in `sequence`
hold by reflexivity. The remaining labels can hold caller or observer code. -/
def controller {K ρ β : Type} (C D : ℕ) (lp rp : Addr ↪ K) (resume : ρ)
    (rest : ρ → Stmt (Symbols K) (Labels ρ) (Register β C D)) : Program K (Labels ρ) β C D
  | .inl l => liftStmt lp leftLabel (rightLabel none) (Equiv.refl _) ((machine C).m l)
  | .inr (.inl l) => liftStmt rp rightLabel (.inr (.inr resume)) (rightView β C D) ((machine D).m l)
  | .inr (.inr l) => rest l

def fixedMachine {K ρ β : Type} [DecidableEq K] [Fintype K] [Fintype ρ] [Fintype β]
    (C D : ℕ) (lp rp : Addr ↪ K) (resume : ρ) (initial : β)
    (rest : ρ → Stmt (Symbols K) (Labels ρ) (Register β C D)) : FinTM2 where
  K := K
  k₀ := lp none
  k₁ := rp (some true)
  Γ := Symbols K
  Λ := Labels ρ
  main := leftLabel none
  σ := Register β C D
  initialState := ((initial,0,none),0,none)
  m := controller C D lp rp resume rest

private theorem chain {X : Type} (f : X → Option X) {x y z : X} {a b : ℕ}
    (h : Runs f x y a) (g : Runs f y z b) : Runs f x z (a+b) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply,h,g]

/-- Both handoffs use the actual host step. The first return points directly
at the second multiplier's main label. All six local tapes are specified at
the final continuation; every unrelated stack and the caller's register survive. -/
theorem sequence {K Λ β : Type} [DecidableEq K] (C D : ℕ)
    (lp rp : Addr ↪ K) (ll rl : Addr ↪ Λ) (cont : Λ) (host : Program K Λ β C D)
    (leftCode : ∀ l, host (ll l) = liftStmt lp ll (rl none) (Equiv.refl _) ((machine C).m l))
    (rightCode : ∀ l, host (rl l) = liftStmt rp rl cont (rightView β C D) ((machine D).m l))
    (apart : ∀ i j, lp i ≠ rp j) (saved : β) (bank : K → List (Option Bool)) (x y : List Bool)
    (hx : loaded lp x bank) (hy : loaded rp y bank) :
    ∃ (m n : ℕ) (mid stop : Cfg (Symbols K) Λ (Register β C D)),
      m ≤ 2*x.length+2*C+3 ∧ n ≤ 2*y.length+2*D+3 ∧
      Runs (TM2.step host) (start C D ll saved bank) mid m ∧ mid.l = some (rl none) ∧
      Runs (TM2.step host) mid stop n ∧
      Runs (TM2.step host) (start C D ll saved bank) stop (m+n) ∧
      stop.l = some cont ∧ stop.var = ((saved,0,none),0,none) ∧
      finished lp (productWord C x) stop.stk ∧ finished rp (productWord D y) stop.stk ∧
      ∀ k, (∀ i, lp i ≠ k) → (∀ i, rp i ≠ k) → stop.stk k = bank k := by
  obtain ⟨a⟩ := product_time C x
  obtain ⟨b⟩ := product_time D y
  have initial : Linked lp ll (rl none) (Equiv.refl _) (saved,((0,none) : Carry D)) bank
      (initList (machine C) x) (start C D ll saved bank) :=
    ⟨rfl,rfl,loaded_at C lp x hx,fun _ _ => rfl⟩
  obtain ⟨mid,runA,linkA⟩ := lift_trace lp ll (rl none) (Equiv.refl _) (machine C).m host leftCode
    (saved,((0,none) : Carry D)) bank initial a.steps (z := haltList (machine C) (productWord C x)) a.evals_in_steps
  have entry : Linked rp rl cont (rightView β C D) (saved,((0,none) : Carry C)) mid.stk
      (initList (machine D) y) mid := by
    refine ⟨linkA.1,linkA.2.1,?_,fun _ _ => rfl⟩
    intro j
    exact (linkA.2.2.2 (rp j) (fun i => apart i j)).trans (loaded_at D rp y hy j)
  obtain ⟨stop,runB,linkB⟩ := lift_trace rp rl cont (rightView β C D) (machine D).m host rightCode
    (saved,((0,none) : Carry C)) mid.stk entry b.steps (z := haltList (machine D) (productWord D y)) b.evals_in_steps
  refine ⟨a.steps,b.steps,mid,stop,a.steps_le_m,b.steps_le_m,runA,linkA.1,runB,?_,linkB.1,linkB.2.1,
    finished_of C lp (productWord C x) ?_,finished_of D rp (productWord D y) linkB.2.2.1,?_⟩
  · exact chain (TM2.step host) runA runB
  · intro i
    exact (linkB.2.2.2 (lp i) (fun j => Ne.symm (apart i j))).trans (linkA.2.2.1 i)
  · intro k leftOutside rightOutside
    exact (linkB.2.2.2 k rightOutside).trans (linkA.2.2.2 k leftOutside)

/-- Identify the actual two returned tapes and saved sign with the signed
observation block's entry stack bank. The observer's ambient frame simply
removes the consumed sign. -/
theorem comparator_entry {K : Type} [DecidableEq K] (lp rp : Addr ↪ K) (sign : K)
    (threshold current : PEJ3CacheRoundCodes.RationalWord) (bank : K → List (Option Bool))
    (tail : List (Option Bool))
    (left : finished lp (ObservationMachine.leftMagnitude threshold current) bank)
    (right : finished rp (ObservationMachine.rightMagnitude threshold current) bank)
    (signBit : bank sign = some current.numerator.1 :: tail) :
    ObservationMachine.outputStacks (lp (some true)) (rp (some true)) sign
      (Function.update bank sign tail) threshold current = bank := by
  unfold ObservationMachine.outputStacks ObservationMachine.productStacks
  rw [Function.update_self, Function.update_idem, ← signBit, Function.update_eq_self,
    ← left.2.2, Function.update_eq_self, ← right.2.2, Function.update_eq_self]

open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord)

/-- On these same fixed machine labels the first product becomes part of
the second multiplication's ambient frame. The returned bank is exactly
the one required by the observation block. -/
theorem threshold_run {K ρ β : Type} [DecidableEq K] [Fintype K] [Fintype ρ] [Fintype β]
    (threshold current : RationalWord) (lp rp : Addr ↪ K) (resume : ρ) (saved : β)
    (rest : ρ → Stmt (Symbols K) (Labels ρ) (Register β (value threshold.numerator.2)
      (value threshold.denominator))) (apart : ∀ i j, lp i ≠ rp j)
    (sign : K) (outL : ∀ i, lp i ≠ sign) (outR : ∀ i, rp i ≠ sign)
    (bank : K → List (Option Bool)) (tail : List (Option Bool))
    (bit : bank sign = some current.numerator.1 :: tail)
    (hl : loaded lp current.denominator bank) (hr : loaded rp current.numerator.2 bank) :
    let C := value threshold.numerator.2
    let D := value threshold.denominator
    let M := fixedMachine C D lp rp resume saved rest
    ∃ (time : ℕ) (stop : M.Cfg),
      time ≤ (2*current.denominator.length+2*C+3) + (2*current.numerator.2.length+2*D+3) ∧
      Runs M.step (start C D leftLabel saved bank) stop time ∧
      stop.l = some (.inr (.inr resume)) ∧ stop.var = ((saved,0,none),0,none) ∧
      stop.stk = ObservationMachine.outputStacks (lp (some true)) (rp (some true)) sign
        (Function.update stop.stk sign tail) threshold current ∧
      (∀ k, (∀ i, lp i ≠ k) → (∀ i, rp i ≠ k) → stop.stk k = bank k) := by
  dsimp only
  obtain ⟨m,n,mid,stop,hm,hn,_,_,_,run,pc,reg,fl,fr,keep⟩ :=
    sequence (value threshold.numerator.2) (value threshold.denominator) lp rp leftLabel rightLabel
      (.inr (.inr resume)) (controller _ _ lp rp resume rest) (fun _ => rfl) (fun _ => rfl)
      apart saved bank current.denominator current.numerator.2 hl hr
  exact ⟨m+n,stop,Nat.add_le_add hm hn,run,pc,reg,
    (comparator_entry lp rp sign threshold current stop.stk tail fl fr ((keep sign outL outR).trans bit)).symm,keep⟩

#print axioms sequence
#print axioms comparator_entry
#print axioms threshold_run
end CoconutDecember.PEJ5WindowMachineTime.SequentialProducts

namespace CoconutDecember.PEJ5WindowMachineTime.LengthMachine

open Turing EntryMachine
open StoredFrames (atField tapes)
open MachineCost (Runs)
open FeedbackSchedule (markers)
open Function (update)

variable {A L S : Type}

/-- Restore each saved raw cell and emit one unary length marker. The
outer option from pop distinguishes the empty scratch stack. -/
def restoreCount (source backup counter : Ports A) (again done : Labels L) : Stmt A L S :=
  .pop backup (fun s x => (x,s.2)) <|
    .branch (fun s => s.1.isSome)
      (.push source (fun s => s.1.getD none)
        (.push counter (fun _ => some true)
          (.load (fun s => (none,s.2)) (.goto (fun _ => again)))))
      (.load (fun s => (none,s.2)) (.goto (fun _ => done)))

private theorem one {X : Type} (tick : X → Option X) {a b : X}
    (h : tick a = some b) : Runs tick a b 1 := h

private theorem chain {X : Type} (tick : X → Option X) {a b c : X} {m n : ℕ}
    (h₁ : Runs tick a b m) (h₂ : Runs tick b c n) : Runs tick a c (n+m) := by
  unfold Runs at *
  rw [Function.iterate_add_apply, h₁]
  exact h₂

section

variable [DecidableEq A] (source backup counter : Ports A)
    (sb : source ≠ backup) (sc : source ≠ counter) (bc : backup ≠ counter)
    (table : Labels L → Stmt A L S) (base : Ports A → List Symbol) (s : S)

include sb sc bc in
theorem restore_exact (again done : Labels L) (code : table again = restoreCount source backup counter again done)
    (saved raw old : List Symbol) :
    Runs (TM2.step table)
      (atField source backup counter base again s raw saved old)
      (atField source backup counter base done s (saved.reverse ++ raw) [] (markers saved.length ++ old))
      (saved.length+1) := by
  induction saved generalizing raw old with
  | nil =>
    apply one
    simp [atField, tapes, code, restoreCount, markers, sb, sc, bc,
      Function.update_comm sb.symm, Function.update_comm sc.symm, Function.update_comm bc.symm]
  | cons x xs ih =>
    have first : Runs (TM2.step table)
        (atField source backup counter base again s raw (x::xs) old)
        (atField source backup counter base again s (x::raw) xs (some true::old)) 1 := by
      apply one
      simp [atField, tapes, code, restoreCount, sb, sc, bc,
        Function.update_comm sb.symm, Function.update_comm sc.symm, Function.update_comm bc.symm]
    have stepMarkers : markers (xs.length+1) = markers xs.length ++ [some true] := by
      simp [markers, List.replicate_succ']
    simpa [stepMarkers, List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      chain (TM2.step table) first (ih (x::raw) (some true::old))

include sb sc bc in
/-- Two installed labels count a parsed word without consuming it.
Any pre-existing counter suffix, other stacks and the caller register survive. -/
theorem parsed_exact (scan restore done : Labels L)
    (scanCode : table scan = reverseInstruction source backup scan restore)
    (restoreCode : table restore = restoreCount source backup counter restore done)
    (w : List Bool) (old : List Symbol) :
    Runs (TM2.step table)
      (atField source backup counter base scan s (w.map some) [] old)
      (atField source backup counter base done s (w.map some) [] (markers w.length ++ old))
      (2*w.length+2) := by
  have stacksEq (xs ys : List Symbol) :
      tapes source backup counter base xs ys old =
        transferStacks source backup (update base counter old) xs ys := by
    funext k
    by_cases a : k = source <;> by_cases b : k = backup <;> by_cases c : k = counter <;>
      simp_all [tapes, transferStacks, update]
  have scanRun : Runs (TM2.step table)
      (atField source backup counter base scan s (w.map some) [] old)
      (atField source backup counter base restore s [] (w.map some).reverse old) (w.length+1) := by
    simpa [atField, stacksEq, transferConfig] using
      reverseRuns table source backup scan restore sb scanCode s (update base counter old) (w.map some) []
  have restoreRun := restore_exact source backup counter sb sc bc table base s restore done restoreCode
    (w.map some).reverse [] old
  have whole := chain (TM2.step table) scanRun restoreRun
  simpa [two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using whole

end

open FixedWindow (Control rowLabel bootPayload inputTicks)

section Literal

variable [DecidableEq A] [Fintype A] [Fintype L] [Fintype S]
    (event out : A) (first : L) (initial : S) (caches : List A) (order : List (Ports A))
    (body : L → Stmt A (Control L) S)

local notation "M" => FixedWindow.machine event out first initial caches order body

/-- From the literal encoded pair to dispatch on the same finite machine.
The binary deadline and the parsed raw word are unchanged at dispatch. -/
theorem windowMachine_inputLength (slot : A) (back dispatch : L)
    (available : bootPayload event caches slot = [])
    (scanCode : body first = reverseInstruction (.inl .word) (.inl .temporary)
      (rowLabel first) (rowLabel back))
    (restoreCode : body back = restoreCount (.inl .word) (.inl .temporary) (.inr slot)
      (rowLabel back) (rowLabel dispatch))
    (w : List Bool) (H : ℕ) :
    Runs (M).step (initList M (windowInput w H))
      (config (rowLabel dispatch) initial [] [] (w.map some) (H.bits.map some)
        (update (bootPayload event caches) slot (markers w.length)))
      (inputTicks w H + 2*w.length + 2) := by
  let table : Labels (Control L) → Stmt A (Control L) S :=
    program FixedWindow.setup (FixedWindow.answer false)
      (FixedWindow.instruction event out first initial caches order body)
  let raw := w.map some
  let deadline := H.bits.map some
  let more := bootPayload event caches
  let base : Ports A → List Symbol := tapeContents [] [] raw deadline more
  have view (marks : List Symbol) :
      tapes (.inl .word) (.inl .temporary) (.inr slot) base raw [] marks =
        tapeContents [] [] raw deadline (update more slot marks) := by
    funext k
    rcases k with p | a
    · cases p <;> simp [tapes, base, tapeContents, update]
    · by_cases same : a = slot <;> simp [tapes, base, tapeContents, update, same]
  have empty : update more slot [] = more := by
    rw [show ([] : List Symbol) = more slot from available.symm, Function.update_eq_self]
  have scan : table (rowLabel first) = _ := scanCode
  have backCode : table (rowLabel back) = _ := restoreCode
  have counted := parsed_exact (.inl .word) (.inl .temporary) (.inr slot) (by simp)
    (by simp) (by simp) table base initial (rowLabel first) (rowLabel back) (rowLabel dispatch)
    scan backCode w []
  have after : Runs (TM2.step table) (FixedWindow.booted event first initial caches w H)
      (config (rowLabel dispatch) initial [] [] raw deadline (update more slot (markers w.length)))
      (2*w.length+2) := by
    simp only [List.append_nil] at counted
    change Runs (TM2.step table)
      (atField (.inl .word) (.inl .temporary) (.inr slot) base (rowLabel first) initial raw [] [])
      (atField (.inl .word) (.inl .temporary) (.inr slot) base (rowLabel dispatch) initial raw []
        (markers w.length)) (2*w.length+2) at counted
    unfold atField at counted
    rw [view, view, empty] at counted
    exact counted
  have lit := FixedWindow.windowMachine_entry event out first initial caches order body w H
  have same : (M).step = TM2.step table := machine_step _ _ _ _ _
  rw [same] at lit ⊢
  rw [show inputTicks w H + 2*w.length + 2 = (2*w.length+2) + inputTicks w H by omega]
  exact chain (TM2.step table) lit after

end Literal

namespace Checks

private def body (l : Fin 3) : Stmt (Fin 4) (Control (Fin 3)) Bool :=
  if l = 0 then reverseInstruction (.inl .word) (.inl .temporary) (rowLabel 0) (rowLabel 1)
  else if l = 1 then restoreCount (.inl .word) (.inl .temporary) (.inr 2) (rowLabel 1) (rowLabel 2)
  else .halt

private def test (w : List Bool) (h : ℕ) : Bool := Id.run do
  let m := FixedWindow.machine 0 3 0 true [1] [] body
  let first : Config (Fin 4) (Control (Fin 3)) Bool := initList m (windowInput w h)
  let t := inputTicks w h + 2*w.length + 2
  let next : Option (Config (Fin 4) (Control (Fin 3)) Bool) →
      Option (Config (Fin 4) (Control (Fin 3)) Bool) := fun q => Option.bind q m.step
  let some final := next^[t] (some first) | return false
  let some prior := next^[t-1] (some first) | return false
  return final.l == some (rowLabel 2) && prior.l != some (rowLabel 2) &&
    final.stk (.inl .word) == w.map some && final.stk (.inl .deadline) == h.bits.map some &&
    final.stk (.inl .temporary) == [] && final.stk (.inl .input) == [] &&
    final.stk (.inr 0) == [some false,some false] && final.stk (.inr 1) == [none] &&
    final.stk (.inr 2) == markers w.length && final.stk (.inr 3) == [] && final.var == (none,true)

#guard ([[], [false], [true], [false,false], [false,true,false,true]] : List (List Bool)).all
  (fun w => ([0,1,4,13] : List ℕ).all (test w))

end Checks

#print axioms restore_exact
#print axioms parsed_exact
#print axioms windowMachine_inputLength

end CoconutDecember.PEJ5WindowMachineTime.LengthMachine

namespace CoconutDecember.PEJ5WindowMachineTime.UnaryProduct

open Turing
open MachineCost (Runs)
open EntryMachine (Ports Labels Symbol Stmt Config reverseInstruction)
open FeedbackSchedule (markers)

variable {A L S : Type}

/-- Consume one marked factor cell, or return when the factor is exhausted. -/
def outerInstruction (factor : Ports A) (copy done : Labels L) : Stmt A L S :=
  FeedbackSchedule.instruction factor copy done (fun _ => done) (fun _ => false)

variable [DecidableEq A]

/-- Ports 0–3 hold the remaining factor, preserved base, temporary, and
output respectively. All other stacks are taken unchanged from `ambient`. -/
def config (port : Fin 4 ↪ Ports A) (label : Labels L) (host : S)
    (ambient : Ports A → List Symbol) (f b tmp o : Nat) : Config A L S :=
  StoredFrames.atField (port 1) (port 2) (port 3)
    (Function.update ambient (port 0) (markers f)) label host (markers b) (markers tmp) (markers o)

private theorem factorLayout (port : Fin 4 ↪ Ports A) (label : Labels L) (host : S)
    (ambient : Ports A → List Symbol) (f b t o : Nat) :
    FeedbackSchedule.atLabel (port 0) label host
      (StoredFrames.tapes (port 1) (port 2) (port 3) ambient (markers b) (markers t) (markers o))
      (markers f) = config port label host ambient f b t o := by
  unfold FeedbackSchedule.atLabel FeedbackSchedule.frame config StoredFrames.atField StoredFrames.tapes
  congr 1
  funext j
  by_cases h0 : j = port 0 <;> by_cases h1 : j = port 1 <;>
    by_cases h2 : j = port 2 <;> by_cases h3 : j = port 3 <;>
    simp_all [Function.update]

private theorem copyLayout (port : Fin 4 ↪ Ports A) (label : Labels L) (host : S)
    (ambient : Ports A → List Symbol) (f b t o : Nat) :
    EntryMachine.transferConfig (port 1) (port 2) label host
      (Function.update (Function.update ambient (port 0) (markers f)) (port 3) (markers o))
      (markers b) (markers t) = config port label host ambient f b t o := by
  unfold EntryMachine.transferConfig EntryMachine.transferStacks config StoredFrames.atField StoredFrames.tapes
  congr 1
  funext j
  by_cases h1 : j = port 1 <;> by_cases h2 : j = port 2 <;>
    by_cases h3 : j = port 3 <;> simp_all [Function.update]

private theorem join {X : Type} {step : X → Option X} {a b c : X} {m n : Nat}
    (h : Runs step a b m) (g : Runs step b c n) : Runs step a c (m+n) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h]
  exact g

/-- Each factor marker triggers a scan and a restoring replay of the base.
The replay returns the full base and prepends the same number of output
markers. The last outer instruction detects the exhausted factor. -/
theorem run_exact (port : Fin 4 ↪ Ports A) (outer copy restore done : Labels L)
    (table : Labels L → Stmt A L S)
    (outerCode : table outer = outerInstruction (port 0) copy done)
    (copyCode : table copy = reverseInstruction (port 1) (port 2) copy restore)
    (restoreCode : table restore = FeedbackCopy.replay (port 1) (port 2) (port 3) restore outer)
    (host : S) (ambient : Ports A → List Symbol) (F B O : Nat) :
    Runs (TM2.step table) (config port outer host ambient F B 0 O)
      (config port done host ambient 0 B 0 (O+F*B)) (F*(2*B+3)+1) := by
  have n12 : port 1 ≠ port 2 := fun eq => (by decide : (1 : Fin 4) ≠ 2) (port.injective eq)
  have n13 : port 1 ≠ port 3 := fun eq => (by decide : (1 : Fin 4) ≠ 3) (port.injective eq)
  have n23 : port 2 ≠ port 3 := fun eq => (by decide : (2 : Fin 4) ≠ 3) (port.injective eq)
  induction F generalizing O with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add]
    rw [← factorLayout, ← factorLayout]
    exact FeedbackSchedule.gate_empty table (port 0) outer copy done (fun _ => done) (fun _ => false)
      outerCode _ _
  | succ f ih =>
    have gate : Runs (TM2.step table) (config port outer host ambient (f+1) B 0 O)
        (config port copy host ambient f B 0 O) 1 := by
      rw [← factorLayout, ← factorLayout]
      exact FeedbackSchedule.gate_feedback table (port 0) outer copy done (fun _ => done) (fun _ => false)
        outerCode _ _ _
    have copied : Runs (TM2.step table) (config port copy host ambient f B 0 O)
        (config port restore host ambient f 0 B O) (B+1) := by
      rw [← copyLayout, ← copyLayout]
      simpa [markers] using EntryMachine.reverseRuns table (port 1) (port 2) copy restore n12
        copyCode host (Function.update (Function.update ambient (port 0) (markers f)) (port 3) (markers O))
        (markers B) []
    have restored : Runs (TM2.step table) (config port restore host ambient f 0 B O)
        (config port outer host ambient f B 0 (B+O)) (B+1) := by
      have split : markers (B+O) = markers B ++ markers O := List.replicate_add B O (some true)
      rw [config, config, split]
      simpa only [markers, List.replicate_zero, List.reverse_replicate, List.append_nil,
        List.length_replicate] using
        FeedbackCopy.replay_exact (port 1) (port 2) (port 3) n12 n13 n23 table
          (Function.update ambient (port 0) (markers f)) host restore outer restoreCode
          (markers B) [] (markers O)
    have result := join (join (join gate copied) restored) (ih (B+O))
    rw [show O+(f+1)*B=B+O+f*B by ring,
        show (f+1)*(2*B+3)+1 = 1+(B+1)+(B+1)+(f*(2*B+3)+1) by ring]
    exact result

end CoconutDecember.PEJ5WindowMachineTime.UnaryProduct

namespace CoconutDecember.PEJ5WindowMachineTime.UnaryToBinary

open Turing TM2 MachineCost
open EntryMachine (Ports Labels Symbol Register Config Stmt)
open BinaryRegister (carryLength)
open PEJ3ScoreSignEncode (increment)
open PEJ3WeightEncode (encode)

private def jump {A L S : Type} (pc : Labels L) : Stmt A L S :=
  .load (fun r => (none,r.2)) (.goto (fun _ => pc))

/-- Each true unary cell starts one increment. Exhaustion returns directly
to the caller. A delimiter or false unary cell takes the halt branch. -/
def gateInstruction {A L S : Type} (source : Ports A) (scan done : Labels L) : Stmt A L S :=
  .pop source (fun r c => (c,r.2))
    (.branch (fun r => r.1.isNone) (jump done)
      (.branch (fun r => r.1 == some (some true)) (jump scan) .halt))

private theorem carry_balance (bits : List Bool) :
    carryLength bits + (increment bits).1.count true = bits.count true + 1 := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    cases b <;> simp [carryLength, increment] at *
    omega

private theorem chain {X : Type} (f : X → Option X) {x y z : X} {a b : ℕ}
    (h : Runs f x y a) (g : Runs f y z b) : Runs f x z (a+b) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h, g]

private theorem one {X : Type} (f : X → Option X) {x y : X}
    (h : f x = some y) : Runs f x y 1 := h

section Run
variable {A L S : Type} [DecidableEq A] (source counter scratch : Ports A)
    (gate scan rewind done : Labels L) (table : Labels L → Stmt A L S)

/-- A whole stack bank with the three private ports selected. -/
def config (pc : Labels L) (host : S) (base : Ports A → List Symbol) (q i : ℕ) : Config A L S :=
  EntryMachine.transferConfig counter scratch pc host
    (Function.update base source (List.replicate q (some true))) ((encode i).map some) []

private theorem gate_tick (sc : source ≠ counter) (ss : source ≠ scratch)
    (code : table gate = gateInstruction source scan done)
    (host : S) (base : Ports A → List Symbol) (q i : ℕ) :
    TM2.step table (config source counter scratch gate host base q i) =
      some (config source counter scratch (if q = 0 then done else scan) host base (q-1) i) := by
  cases q <;>
    simp [config, EntryMachine.transferConfig, EntryMachine.transferStacks, code,
      gateInstruction, jump, List.replicate_succ, sc, ss,
      Function.update_comm sc.symm, Function.update_comm ss.symm]

/-- The initial numeric value and the remaining length index a proof of
the physical run. The running control carries only the most recent cell. -/
theorem accumulate (sc : source ≠ counter) (ss : source ≠ scratch) (cs : counter ≠ scratch)
    (gateCode : table gate = gateInstruction source scan done)
    (scanCode : table scan = BinaryRegister.scanInstruction counter scratch scan rewind)
    (rewindCode : table rewind = EntryMachine.reverseInstruction scratch counter rewind gate)
    (host : S) (base : Ports A → List Symbol) (q i : ℕ) :
    ∃ t, Runs (TM2.step table) (config source counter scratch gate host base q i)
      (config source counter scratch done host base 0 (i+q)) t ∧
      t + 2*(encode (i+q)).count true = 5*q+1 + 2*(encode i).count true := by
  induction q generalizing i with
  | zero =>
    simp only [Nat.add_zero]
    refine ⟨1, ?_, by omega⟩
    apply one
    exact gate_tick source counter scratch gate scan done table sc ss gateCode host base 0 i
  | succ q ih =>
    have step1 : Runs (TM2.step table) (config source counter scratch gate host base (q+1) i)
        (config source counter scratch scan host base q i) 1 := by
      apply one
      simpa using gate_tick source counter scratch gate scan done table sc ss gateCode host base (q+1) i
    have step2 := BinaryRegister.bump_runs counter scratch scan rewind gate table cs scanCode rewindCode
      host (Function.update base source (List.replicate q (some true))) (encode i)
    have encoded : (increment (encode i)).1 = encode (i+1) := by
      have h := PEJ3ScoreSignEncode.negSucc_payload_spec PEJ3BitSubtract.value rfl
        (fun b bs => by cases b <;> rfl) i (encode i) (PEJ3WeightEncode.encode_value i)
        (PEJ3WeightEncode.encode_canonical i)
      exact congrArg Prod.snd (h.2.2.2.2 _ (PEJ3WeightEncode.encode_canonical _) (PEJ3WeightEncode.encode_value _))
    rw [encoded] at step2
    obtain ⟨t,run,hcost⟩ := ih (i+1)
    have hnext : i+1+q = i+(q+1) := by omega
    rw [hnext] at run hcost
    refine ⟨1+(2*carryLength (encode i)+2)+t, chain (TM2.step table) (chain _ step1 step2) run, ?_⟩
    have hbits := carry_balance (encode i)
    rw [encoded] at hbits
    omega

/-- Canonical little-endian output, empty source and carry, unchanged
remaining stacks. For zero the only tick tests the empty unary stack. -/
theorem run_exact (sc : source ≠ counter) (ss : source ≠ scratch) (cs : counter ≠ scratch)
    (gateCode : table gate = gateInstruction source scan done)
    (scanCode : table scan = BinaryRegister.scanInstruction counter scratch scan rewind)
    (rewindCode : table rewind = EntryMachine.reverseInstruction scratch counter rewind gate)
    (host : S) (base : Ports A → List Symbol) (q : ℕ) :
    ∃ t, Runs (TM2.step table) (config source counter scratch gate host base q 0)
      (config source counter scratch done host base 0 q) t ∧
      t + 2*(encode q).count true = 5*q+1 ∧ t ≤ 5*q+1 := by
  obtain ⟨t,run,cost⟩ := accumulate source counter scratch gate scan rewind done table sc ss cs
    gateCode scanCode rewindCode host base q 0
  simp only [Nat.zero_add, PEJ3WeightEncode.encode_zero, List.count_nil, Nat.mul_zero, Nat.add_zero] at run cost
  exact ⟨t,run,cost,by omega⟩

/-- Installed-call form: consume the current live unary tape, replacing it
and the initially empty output. The carry scratch and every other stack are
identical to the entry bank. -/
theorem run_loaded (sc : source ≠ counter) (ss : source ≠ scratch) (cs : counter ≠ scratch)
    (gateCode : table gate = gateInstruction source scan done)
    (scanCode : table scan = BinaryRegister.scanInstruction counter scratch scan rewind)
    (rewindCode : table rewind = EntryMachine.reverseInstruction scratch counter rewind gate)
    (host : S) (bank : Ports A → List Symbol) (q : ℕ)
    (input : bank source = List.replicate q (some true))
    (outputEmpty : bank counter = []) (scratchEmpty : bank scratch = []) :
    ∃ t, Runs (TM2.step table) ⟨some gate,(none,host),bank⟩
      ⟨some done,(none,host),Function.update (Function.update bank source []) counter (q.bits.map some)⟩ t ∧
      t + 2*q.bits.count true = 5*q+1 ∧ t ≤ 5*q+1 := by
  obtain ⟨t,run,cost,bound⟩ := run_exact source counter scratch gate scan rewind done table sc ss cs
    gateCode scanCode rewindCode host bank q
  have before : config source counter scratch gate host bank q 0 = ⟨some gate,(none,host),bank⟩ := by
    unfold config EntryMachine.transferConfig EntryMachine.transferStacks
    rw [← input, Function.update_eq_self]
    change TM2.Cfg.mk _ _ (Function.update (Function.update bank counter []) scratch []) = _
    rw [← outputEmpty, Function.update_eq_self]
    rw [outputEmpty, ← scratchEmpty, Function.update_eq_self]
  have after : config source counter scratch done host bank 0 q =
      ⟨some done,(none,host),Function.update (Function.update bank source []) counter (q.bits.map some)⟩ := by
    unfold config EntryMachine.transferConfig EntryMachine.transferStacks
    congr 1
    change Function.update (Function.update (Function.update bank source []) counter (q.bits.map some)) scratch [] = _
    let finalBank := Function.update (Function.update bank source []) counter (q.bits.map some)
    change Function.update finalBank scratch [] = finalBank
    have clean : finalBank scratch = [] := by simpa [finalBank, cs.symm, ss.symm] using scratchEmpty
    rw [← clean, Function.update_eq_self]
  rw [before,after] at run
  exact ⟨t,run,cost,bound⟩

end Run

theorem encode_eq_bits (q : ℕ) : encode q = q.bits := rfl

private def src : Ports (Fin 3) := .inr 0
private def dst : Ports (Fin 3) := .inr 1
private def tmp : Ports (Fin 3) := .inr 2

private def testCode (l : Fin 4) : EntryMachine.Stmt (Fin 3) (Fin 4) Bool :=
  if l = 0 then gateInstruction src (.inr 1) (.inr 3)
  else if l = 1 then BinaryRegister.scanInstruction dst tmp (.inr 1) (.inr 2)
  else if l = 2 then EntryMachine.reverseInstruction tmp dst (.inr 2) (.inr 0)
  else .halt

private def testMachine := EntryMachine.machine 0 3 testCode 1 true

private def testRun (q ticks : ℕ) : Bool :=
  let orig : Ports (Fin 3) → List Symbol := fun _ => [none,some false]
  let initial := config src dst tmp (.inr (0 : Fin 4)) true orig q 0
  match (fun c => Option.bind c testMachine.step)^[ticks] (some initial) with
  | none => false
  | some c =>
    let endCfg : Config (Fin 3) (Fin 4) Bool := c
    endCfg.l == some (.inr 3) && endCfg.var == (none,true) &&
      (endCfg.stk src).isEmpty && (endCfg.stk tmp).isEmpty && endCfg.stk dst == q.bits.map some &&
      endCfg.stk (.inl .word) == orig (.inl .word) && endCfg.stk (.inl .deadline) == orig (.inl .deadline)

-- Empty input, a single increment, and carries across three trailing units.
#guard testRun 0 1
#guard testRun 1 4
#guard testRun 7 30
#guard testRun 8 39
#guard !testRun 8 38

#print axioms accumulate
#print axioms run_exact
#print axioms run_loaded
#print axioms encode_eq_bits
end CoconutDecember.PEJ5WindowMachineTime.UnaryToBinary

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

/-- For one fixed recognizer the coefficient and exponent are constants. -/
def schedulerCoefficient (a k : ℕ) : ℕ :=
  k*(9*2^k+2)+(3*a+3)*2^k+5

def schedulerAllowance (a k J Q : ℕ) : ℕ :=
  let B := 2*(J+1)
  let P := B^k
  k*(P*(3*B+3)+2) + P*(3*a+3) + 5*Q+4

/-- All four parameters may vanish. The extra power of the window scale
pays for the unary multiplicand traversed by a power stage. -/
theorem schedulerAllowance_le (a k J Q : ℕ) :
    schedulerAllowance a k J Q ≤ schedulerCoefficient a k * (J+Q+1)^(k+1) := by
  let S := J+Q+1
  let B := 2*(J+1)
  let P := B^k
  let E := S^(k+1)
  have hs : 1 ≤ S := by dsimp [S]; omega
  have hb : B ≤ 2*S := by dsimp [B,S]; omega
  have hp : P ≤ 2^k*S^k := by simpa only [P, mul_pow] using Nat.pow_le_pow_left hb k
  have he : S ≤ E := by
    change S ≤ S^(k+1)
    simpa only [pow_one] using Nat.pow_le_pow_right hs (by omega : 1 ≤ k+1)
  have grow : S^k ≤ E := Nat.pow_le_pow_right hs (Nat.le_succ k)
  have major : P*(3*B+3) ≤ (9*2^k)*E := calc
    _ ≤ (2^k*S^k)*(9*S) := Nat.mul_le_mul hp (by omega)
    _ = _ := by dsimp only [E]; rw [pow_succ S]; ring
  have stage : P*(3*B+3)+2 ≤ (9*2^k+2)*E := by
    rw [Nat.add_mul]
    omega
  have scale : P*(3*a+3) ≤ ((3*a+3)*2^k)*E := calc
    _ ≤ (2^k*E)*(3*a+3) :=
      Nat.mul_le_mul_right _ (hp.trans (Nat.mul_le_mul_left _ grow))
    _ = _ := by ring
  have unary : 5*Q+4 ≤ 5*E := by dsimp [S] at he; omega
  change k*(P*(3*B+3)+2)+P*(3*a+3)+5*Q+4 ≤ _*E
  calc
    _ = k*(P*(3*B+3)+2)+P*(3*a+3)+(5*Q+4) := by omega
    _ ≤ k*((9*2^k+2)*E)+(((3*a+3)*2^k)*E)+(5*E) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ stage) scale) unary
    _ = _ := by unfold schedulerCoefficient; ring

/-- The optional row-index update has allowance 2J+5 when the caller uses
J as its binary width bound. -/
theorem scheduler_with_index_le (a k J Q : ℕ) :
    schedulerAllowance a k J Q + (2*J+5) ≤ (schedulerCoefficient a k+5)*(J+Q+1)^(k+1) := by
  have h := schedulerAllowance_le a k J Q
  have he : J+Q+1 ≤ (J+Q+1)^(k+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ J+Q+1) (by omega : 1 ≤ k+1)
  rw [Nat.add_mul]
  omega

/-- Summing the measured times of J rows takes one further power of the
window scale. Each time bound can be supplied by its row execution proof. -/
theorem scheduler_window_le (a k J Q : ℕ) (ticks : Fin J → ℕ)
    (perRow : ∀ i, ticks i ≤ schedulerAllowance a k J Q + (2*J+5)) :
    ∑ i, ticks i ≤ (schedulerCoefficient a k+5)*(J+Q+1)^(k+2) := by
  let S := J+Q+1
  let C := schedulerCoefficient a k+5
  calc
    ∑ i, ticks i ≤ ∑ _i : Fin J, C*S^(k+1) :=
      Finset.sum_le_sum (fun i _ => (perRow i).trans (scheduler_with_index_le a k J Q))
    _ = J*(C*S^(k+1)) := by simp
    _ ≤ S*(C*S^(k+1)) := Nat.mul_le_mul_right _ (by dsimp [S]; omega)
    _ = C*S^(k+2) := by rw [pow_succ S (k+1)]; ring

#guard schedulerAllowance 0 0 0 0 == 7
#guard schedulerCoefficient 0 0 == 8
#print axioms schedulerAllowance_le
#print axioms scheduler_with_index_le
#print axioms scheduler_window_le
end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

namespace CoconutDecember.PEJ5WindowMachineTime.ClearPrecision
open Turing TM2 MachineCost
open EntryMachine (Ports Labels Symbol Config)
open PEJ3WeightEncode (encode)

/-- The outer option from pop tests physical exhaustion. A delimiter inside
the word is a real cell and is removed together with the bits. -/
def instruction {A L S : Type} (port : Ports A) (again next : Labels L) :
    EntryMachine.Stmt A L S :=
  let jump (pc : Labels L) : EntryMachine.Stmt A L S :=
    .load (fun r => (none,r.2)) (.goto (fun _ => pc))
  .pop port (fun r c => (c,r.2)) (.branch (fun r => r.1.isSome) (jump again) (jump next))

private theorem chain {X : Type} (f : X → Option X) {x y z : X} {a b : ℕ}
    (h : Runs f x y a) (g : Runs f y z b) : Runs f x z (a+b) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply,h,g]

section Clear
variable {A L S : Type} [DecidableEq A] (port : Ports A) (again next : Labels L)
    (table : Labels L → EntryMachine.Stmt A L S) (code : table again = instruction port again next)

include code in
private theorem clearWord (host : S) (bank : Ports A → List Symbol) (xs : List Symbol) :
    Runs (TM2.step table) ⟨some again,(none,host),Function.update bank port xs⟩
      ⟨some next,(none,host),Function.update bank port []⟩ (xs.length+1) := by
  induction xs with
  | nil =>
    simp [Runs,TM2.step, code, instruction]
  | cons x xs ih =>
    have first : Runs (TM2.step table)
        ⟨some again,(none,host),Function.update bank port (x::xs)⟩
        ⟨some again,(none,host),Function.update bank port xs⟩ 1 := by
      simp [Runs,TM2.step, code, instruction]
    simpa only [List.length_cons, Nat.one_add] using chain (TM2.step table) first ih

include code in
/-- Clear a caller-selected live stack in its length plus one ticks.
The complete bank equality preserves all other stacks. -/
theorem clear_exact (host : S) (bank : Ports A → List Symbol) :
    Runs (TM2.step table) ⟨some again,(none,host),bank⟩
      ⟨some next,(none,host),Function.update bank port []⟩ ((bank port).length+1) := by
  simpa only [Function.update_eq_self] using clearWord port again next table code host bank (bank port)
end Clear

/-- The final empty test of the clearing loop jumps to the first row-index
increment instruction. The receipt combines both segments on that same table. -/
theorem clear_then {A L S : Type} [DecidableEq A] (oldQ index scratch : Ports A)
    (distinctQI : oldQ ≠ index) (distinctQS : oldQ ≠ scratch) (distinctIS : index ≠ scratch)
    (again scan rewind done : Labels L) (table : Labels L → EntryMachine.Stmt A L S)
    (clearCode : table again = instruction oldQ again scan)
    (scanCode : table scan = BinaryRegister.scanInstruction index scratch scan rewind)
    (rewindCode : table rewind = EntryMachine.reverseInstruction scratch index rewind done)
    (host : S) (bank : Ports A → List Symbol) (i W : ℕ) (width : i ≤ 2^W)
    (row : bank index = (encode i).map some) (empty : bank scratch = []) :
    ∃ n ≤ 2*W+4, Runs (TM2.step table) ⟨some again,(none,host),bank⟩
      ⟨some done,(none,host),Function.update (Function.update bank oldQ []) index ((encode (i+1)).map some)⟩
      ((bank oldQ).length+1+n) := by
  let cleared := Function.update bank oldQ []
  have hindex : cleared index = (encode i).map some := by simpa [cleared,distinctQI.symm] using row
  have hscratch : cleared scratch = [] := by simpa [cleared,distinctQS.symm] using empty
  have entry : EntryMachine.transferStacks index scratch cleared ((encode i).map some) [] = cleared := by
    unfold EntryMachine.transferStacks
    rw [← hindex, Function.update_eq_self, ← hscratch, Function.update_eq_self]
  let finalBank := Function.update cleared index ((encode (i+1)).map some)
  have clean : finalBank scratch = [] := by simpa [finalBank,distinctIS.symm] using hscratch
  have exit : EntryMachine.transferStacks index scratch cleared ((encode (i+1)).map some) [] = finalBank := by
    change Function.update finalBank scratch [] = finalBank
    rw [← clean, Function.update_eq_self]
  obtain ⟨n,hn,run⟩ := BinaryRegister.rowIndex_succ index scratch scan rewind done table
    distinctIS scanCode rewindCode host cleared i W width
  simp only [EntryMachine.transferConfig,entry,exit] at run
  exact ⟨n,hn,chain (TM2.step table) (clear_exact oldQ again scan table clearCode host bank) run⟩

/-- A live old precision word for q ≤ Q takes at most Q+1 clearing ticks,
including the final empty test. -/
theorem old_precision_cost {A : Type} (port : Ports A) (bank : Ports A → List Symbol)
    (q Q : ℕ) (old : bank port = (encode q).map some) (bounded : q ≤ Q) :
    (bank port).length+1 ≤ Q+1 := by
  have width : q.bits.length ≤ q := by
    rw [Nat.size_eq_bits_len, Nat.size_le]
    exact Nat.lt_two_pow_self
  rw [old, List.length_map]
  exact Nat.add_le_add_right (width.trans bounded) 1

private def codeCheck (l : Fin 4) : EntryMachine.Stmt (Fin 3) (Fin 4) Bool :=
  if l = 0 then instruction (.inr 0) (.inr 0) (.inr 1)
  else if l = 1 then BinaryRegister.scanInstruction (.inr 1) (.inr 2) (.inr 1) (.inr 2)
  else if l = 2 then EntryMachine.reverseInstruction (.inr 2) (.inr 1) (.inr 2) (.inr 3)
  else .halt

private def testMachine := EntryMachine.machine 0 3 codeCheck 1 true

private def testReturn (previous : List Symbol) (i ticks : ℕ) : Bool :=
  let bank : Ports (Fin 3) → List Symbol := fun k =>
    if k = .inr 0 then previous else if k = .inr 1 then i.bits.map some
    else if k = .inr 2 then [] else [none,some false]
  let start : Config (Fin 3) (Fin 4) Bool := ⟨some (.inr 0),(none,true),bank⟩
  match (fun c => Option.bind c testMachine.step)^[ticks] (some start) with
  | none => false
  | some c =>
    let out : Config (Fin 3) (Fin 4) Bool := c
    out.l == some (.inr 3) && out.var == (none,true) && (out.stk (.inr 0)).isEmpty &&
      (out.stk (.inr 2)).isEmpty && out.stk (.inr 1) == (i+1).bits.map some &&
      out.stk (.inl .deadline) == bank (.inl .deadline)

#guard testReturn [] 0 3
#guard testReturn [none,some false,some true] 3 10
#guard !testReturn [none,some false,some true] 3 9
#print axioms clear_exact
#print axioms clear_then
#print axioms old_precision_cost
end CoconutDecember.PEJ5WindowMachineTime.ClearPrecision

namespace CoconutDecember.PEJ5WindowMachineTime.MachineCost

/-- Addition of all seven phase budgets. -/
def Counts.plus (a b : Counts) : Counts :=
  ⟨a.inputSchedule + b.inputSchedule, a.positionArithmetic + b.positionArithmetic,
    a.cacheIO + b.cacheIO, a.scalePlanning + b.scalePlanning, a.head + b.head,
    a.layerTail + b.layerTail, a.threshold + b.threshold⟩

@[simp] theorem Counts.plus_zero (a : Counts) : a.plus {} = a := by cases a; rfl

theorem Counts.total_plus (a b : Counts) : (a.plus b).total = a.total+b.total := by
  simp only [Counts.plus, Counts.total]
  omega

private theorem Counts.plus_tick_right (a b : Counts) (p : Phase) :
    a.plus (b.tick p) = (a.plus b).tick p := by
  cases p <;> simp [Counts.plus, Counts.tick, Nat.add_assoc]

theorem Counts.Fits.plus {a b u v : Counts} (first : a.Fits u) (second : b.Fits v) :
    (a.plus b).Fits (u.plus v) := by
  rcases first with ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩
  rcases second with ⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇⟩
  exact ⟨Nat.add_le_add a₁ b₁, Nat.add_le_add a₂ b₂, Nat.add_le_add a₃ b₃,
    Nat.add_le_add a₄ b₄, Nat.add_le_add a₅ b₅, Nat.add_le_add a₆ b₆, Nat.add_le_add a₇ b₇⟩

theorem Counts.Fits.trans {a b c : Counts} (ab : a.Fits b) (bc : b.Fits c) : a.Fits c := by
  rcases ab with ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩
  rcases bc with ⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇⟩
  exact ⟨a₁.trans b₁, a₂.trans b₂, a₃.trans b₃, a₄.trans b₄, a₅.trans b₅,
    a₆.trans b₆, a₇.trans b₇⟩

variable {Cfg : Type}

theorem Runs.thenRun {tick : Cfg → Option Cfg} {src mid dst : Cfg} {m n : ℕ}
    (first : Runs tick src mid m) (second : Runs tick mid dst n) :
    Runs tick src dst (m+n) := by
  unfold Runs at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, first]
  exact second

/-- The phase of an outgoing transition after a real prefix is exactly
the phase seen from the intermediate machine configuration. -/
theorem phaseAt_shift (tick : Cfg → Option Cfg) (classify : Cfg → Phase)
    {src mid : Cfg} {m : ℕ} (first : Runs tick src mid m) (j : ℕ) :
    phaseAt tick classify src (m+j) = phaseAt tick classify mid j := by
  unfold Runs at first
  unfold phaseAt
  rw [Nat.add_comm m j, Function.iterate_add_apply, first]

/-- Exact componentwise split at a reachable machine boundary. -/
theorem tally_then (tick : Cfg → Option Cfg) (classify : Cfg → Phase)
    {src mid : Cfg} {m : ℕ} (first : Runs tick src mid m) (n : ℕ) :
    tally (phaseAt tick classify src) (m+n) =
      (tally (phaseAt tick classify src) m).plus (tally (phaseAt tick classify mid) n) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [Nat.add_succ, tally, ih, phaseAt_shift tick classify first n, tally, Counts.plus_tick_right]

theorem tally_then_fits (tick : Cfg → Option Cfg) (classify : Cfg → Phase)
    {src mid : Cfg} {m n : ℕ} {a b : Counts} (first : Runs tick src mid m)
    (ha : (tally (phaseAt tick classify src) m).Fits a)
    (hb : (tally (phaseAt tick classify mid) n).Fits b) :
    (tally (phaseAt tick classify src) (m+n)).Fits (a.plus b) := by
  rw [tally_then tick classify first]
  exact ha.plus hb

def Counts.inputOnly (n : ℕ) : Counts := {inputSchedule := n}

private theorem tally_inputOnly (labels : ℕ → Phase) (m : ℕ)
    (h : ∀ j < m, labels j = .inputSchedule) : tally labels m = Counts.inputOnly m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tally, ih (fun j hj => h j (by omega)), h m (by omega)]
    rfl

/-- It suffices to classify the actual live source of each prefix tick.
No phase need be specified for configurations the scheduler never reaches. -/
theorem tally_inputSchedule {tick : Cfg → Option Cfg} {classify : Cfg → Phase}
    {src mid : Cfg} {m : ℕ} (first : Runs tick src mid m)
    (classes : ∀ j < m, ∀ live, Runs tick src live j → classify live = .inputSchedule) :
    tally (phaseAt tick classify src) m = Counts.inputOnly m := by
  apply tally_inputOnly
  intro j hj
  obtain ⟨live, ok⟩ := runs_live_prefix tick first (Nat.le_of_lt hj)
  simp [phaseAt, ok, classes j hj live ok]

/-- A scheduler prefix and a remaining row execution discharge the actual
per-row interface of FixedWindow.windowMachine_poly. The ready relation
describes the state at their common machine boundary. -/
theorem rowRuns_of_schedule_then {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (tick : Cfg → Option Cfg) (classify : Cfg → Phase)
    (represents ready : (w : List Bool) → (H : ℕ) → {i : ℕ} → Prefix net i → Cfg → Prop)
    (scheduleBound : List Bool → ℕ → ℕ) (remaining rowBudget : List Bool → ℕ → Counts)
    (room : ∀ w H, ((Counts.inputOnly (scheduleBound w H)).plus (remaining w H)).Fits (rowBudget w H))
    (schedule : ∀ w H i, i < windowLength w H →
      ∀ (before : Prefix net i) (after : Prefix net (i+1)) src,
        step cfg w before = some after → represents w H before src →
        ∃ mid m, Runs tick src mid m ∧ ready w H before mid ∧ m ≤ scheduleBound w H ∧
          ∀ j < m, ∀ live, Runs tick src live j → classify live = .inputSchedule)
    (rest : ∀ w H i, i < windowLength w H →
      ∀ (before : Prefix net i) (after : Prefix net (i+1)) mid,
        step cfg w before = some after → ready w H before mid →
        ∃ dst n, Runs tick mid dst n ∧ represents w H after dst ∧
          (tally (phaseAt tick classify mid) n).Fits (remaining w H)) :
    ∀ w H i, i < windowLength w H →
      ∀ (before : Prefix net i) (after : Prefix net (i+1)) src,
        step cfg w before = some after → represents w H before src →
        ∃ dst ticks, Runs tick src dst ticks ∧ represents w H after dst ∧
          (tally (phaseAt tick classify src) ticks).Fits (rowBudget w H) := by
  intro w H i hi before after src row represented
  obtain ⟨mid, m, first, hm, bound, labels⟩ := schedule w H i hi before after src row represented
  obtain ⟨dst, n, second, fitted, body⟩ := rest w H i hi before after mid row hm
  refine ⟨dst, m+n, first.thenRun second, fitted, ?_⟩
  have charge : (tally (phaseAt tick classify src) m).Fits (Counts.inputOnly (scheduleBound w H)) := by
    rw [tally_inputSchedule first labels]
    exact ⟨bound, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  exact (tally_then_fits tick classify first charge body).trans (room w H)

#print axioms phaseAt_shift
#print axioms tally_then
#print axioms Counts.Fits.plus
#print axioms tally_then_fits
#print axioms tally_inputSchedule
#print axioms rowRuns_of_schedule_then

end CoconutDecember.PEJ5WindowMachineTime.MachineCost

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

open Turing TM2 MachineCost
open EntryMachine (Ports Labels Register Config Symbol transferConfig transferStacks)
open FeedbackSchedule (markers)
open PEJ3WeightEncode (encode)
open Function (update)

theorem thenRun {α : Type} (tick : α → Option α) {first middle last : α} {n m : ℕ}
    (h : Runs tick first middle n) (k : Runs tick middle last m) :
    Runs tick first last (n+m) := by
  unfold Runs at *
  rw [Nat.add_comm n m, Function.iterate_add_apply, h]
  exact k

/-- A fixed number of unary marks is compiled into one finite statement. -/
def pushMarks {A L S : Type} (port : Ports A) :
    ℕ → EntryMachine.Stmt A L S → EntryMachine.Stmt A L S
  | 0, next => next
  | n+1, next => .push port (fun _ => some true) (pushMarks port n next)

theorem pushMarks_eval {A L S : Type} [DecidableEq A] (port : Ports A) (n : ℕ)
    (next : EntryMachine.Stmt A L S) (state : Register S) (tapes : Ports A → List Symbol) :
    stepAux (pushMarks port n next) state tapes =
      stepAux next state (update tapes port (markers n ++ tapes port)) := by
  induction n generalizing tapes with
  | zero => simp [pushMarks, markers, Function.update_eq_self]
  | succ n ih =>
    rw [pushMarks, stepAux, ih, Function.update_self, Function.update_idem]
    simp [markers, List.replicate_succ', List.append_assoc]

def setupInstruction {A L S : Type} (base coefficient : Ports A) (a : ℕ)
    (next : Labels L) : EntryMachine.Stmt A L S :=
  pushMarks coefficient a (pushMarks base 3 (.goto (fun _ => next)))

/-- On the first row the persistent base becomes n+3, with zero-based index
zero. The coefficient a is part of the fixed recognizer's instruction table. -/
theorem setup_after_length {A L S : Type} [DecidableEq A] (base coefficient : Ports A)
    (apart : base ≠ coefficient) (entry next : Labels L)
    (program : Labels L → EntryMachine.Stmt A L S)
    (code : program entry = setupInstruction base coefficient a next)
    (context : Ports A → List Symbol) (host : S) (n : ℕ) :
    Runs (TM2.step program)
      ⟨some entry, (none,host), update (update context coefficient []) base (markers n)⟩
      ⟨some next, (none,host), update (update context coefficient (markers a)) base
        (markers (n+3))⟩ 1 := by
  simp only [Runs, Function.iterate_one, Option.bind_some]
  simp only [TM2.step, code, setupInstruction, pushMarks_eval, stepAux]
  have order : update (update context coefficient []) base (markers n) coefficient = [] := by
    simp [apart.symm]
  have join : markers 3 ++ markers n = markers (n+3) := by
    unfold markers
    rw [← List.replicate_add, Nat.add_comm]
  simp only [order, List.append_nil, Function.update_of_ne apart, Function.update_self, join]
  apply congrArg some
  congr 1
  funext p
  by_cases h : p = base <;> by_cases k : p = coefficient <;> simp_all [Function.update]

def advanceInstruction {A L S : Type} (base : Ports A) (scan : Labels L) :
    EntryMachine.Stmt A L S :=
  pushMarks base 1 (.goto (fun _ => scan))

/-- Both clocks advance on the installed window program. The unary base is
increased once and the binary row number advances from i to i+1. -/
theorem next_row {A L S : Type} [DecidableEq A] (base index spill : Ports A)
    (bi : base ≠ index) (bs : base ≠ spill) (ds : index ≠ spill)
    (entry scan rewind resume : Labels L) (program : Labels L → EntryMachine.Stmt A L S)
    (prep : program entry = advanceInstruction base scan)
    (scanCode : program scan = BinaryRegister.scanInstruction index spill scan rewind)
    (rewindCode : program rewind = EntryMachine.reverseInstruction spill index rewind resume)
    (bank : Ports A → List Symbol) (host : S) (n i W : ℕ) (width : i ≤ 2^W) :
    ∃ ticks ≤ 2*W+5, Runs (TM2.step program)
      (transferConfig index spill entry host (update bank base (markers (n+i+3)))
        ((encode i).map some) [])
      (transferConfig index spill resume host (update bank base (markers (n+(i+1)+3)))
        ((encode (i+1)).map some) []) ticks := by
  let m := markers (n+i+3)
  let m' := markers (n+(i+1)+3)
  let raw := (encode i).map some
  have increment : some true :: m = m' := by
    have index : n+(i+1)+3 = (n+i+3)+1 := by omega
    simp [m,m',index,markers,List.replicate_succ]
  have one : Runs (TM2.step program)
      (transferConfig index spill entry host (update bank base m) raw [])
      (transferConfig index spill scan host (update bank base m') raw []) 1 := by
    simp only [Runs, Function.iterate_one, Option.bind_some]
    simp [TM2.step, prep, advanceInstruction, pushMarks, stepAux, transferConfig, transferStacks,
      bi, bs, Function.update_comm bi.symm, Function.update_comm bs.symm, increment]
  obtain ⟨t,bound,run⟩ := BinaryRegister.rowIndex_succ index spill scan rewind resume program ds
    scanCode rewindCode host (update bank base m') i W width
  exact ⟨1+t, by omega, thenRun _ one run⟩

theorem base_le_window (w : List Bool) (H i : ℕ) (hi : i < windowLength w H) :
    w.length+i+3 ≤ 2*(windowLength w H+1) := by
  dsimp [windowLength,eosRow] at *
  omega

theorem base_precision {d D : ℕ} {net : Fin D → I4.LayerWeights d} (cfg : Recognizer net)
    (w : List Bool) (i : ℕ) :
    cfg.a * (w.length+i+3)^cfg.k0 = J5.rowPrecision cfg.a cfg.k0 w.length (i+1) := by
  unfold J5.rowPrecision
  congr 2

end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

open Turing TM2 MachineCost
open EntryMachine (Ports Labels Config Symbol transferConfig transferStacks)
open FeedbackSchedule (markers)
open Function (update)

inductive MulPC where
  | outer | copy | restore | rotate
  deriving DecidableEq, Repr

instance : Fintype MulPC :=
  ⟨{.outer,.copy,.restore,.rotate}, fun pc => by cases pc <;> decide⟩

/-- The fourth instruction transfers the product back to the now-empty
factor stack. All repetitions can therefore use the same four ports. -/
def mulInstruction {A L S : Type} (port : Fin 4 ↪ Ports A) (label : MulPC → Labels L)
    (done : Labels L) : MulPC → EntryMachine.Stmt A L S
  | .outer => UnaryProduct.outerInstruction (port 0) (label .copy) (label .rotate)
  | .copy => EntryMachine.reverseInstruction (port 1) (port 2) (label .copy) (label .restore)
  | .restore => FeedbackCopy.replay (port 1) (port 2) (port 3) (label .restore) (label .outer)
  | .rotate => EntryMachine.reverseInstruction (port 3) (port 0) (label .rotate) done

def mulTicks (factor base : ℕ) : ℕ :=
  factor*(2*base+3)+1 + (factor*base+1)

theorem mulCycle {A L S : Type} [DecidableEq A] (port : Fin 4 ↪ Ports A)
    (label : MulPC → Labels L) (done : Labels L)
    (table : Labels L → EntryMachine.Stmt A L S)
    (code : ∀ pc, table (label pc) = mulInstruction port label done pc)
    (host : S) (bank : Ports A → List Symbol) (factor base : ℕ) :
    Runs (TM2.step table) (UnaryProduct.config port (label .outer) host bank factor base 0 0)
      (UnaryProduct.config port done host bank (factor*base) base 0 0)
      (mulTicks factor base) := by
  let ambient := update (update bank (port 1) (markers base)) (port 2) []
  have layout (q : Labels L) (f p : ℕ) :
      transferConfig (port 3) (port 0) q host ambient (markers p) (markers f) =
        UnaryProduct.config port q host bank f base 0 p := by
    unfold transferConfig transferStacks UnaryProduct.config StoredFrames.atField StoredFrames.tapes
    congr 1
    funext j
    by_cases h0 : j = port 0 <;> by_cases h1 : j = port 1 <;> by_cases h2 : j = port 2 <;>
      by_cases h3 : j = port 3 <;> simp_all [ambient, markers, Function.update]
  have hport : port 3 ≠ port 0 := fun h => (by decide : (3 : Fin 4) ≠ 0) (port.injective h)
  have produce := UnaryProduct.run_exact port (label .outer) (label .copy) (label .restore)
    (label .rotate) table (code .outer) (code .copy) (code .restore) host bank factor base 0
  rw [Nat.zero_add] at produce
  have returnRun := EntryMachine.reverseRuns table (port 3) (port 0) (label .rotate) done
    hport (code .rotate) host ambient (markers (factor*base)) (markers 0)
  have rev (n : ℕ) : (markers n).reverse = markers n := by simp [markers]
  rw [rev, show markers 0 = [] by rfl, List.append_nil] at returnRun
  have before := layout (label .rotate) 0 (factor*base)
  have after := layout done (factor*base) 0
  simp only [show markers 0 = [] by rfl] at before after
  rw [before, after] at returnRun
  simp only [markers, List.length_replicate] at returnRun
  exact thenRun _ produce returnRun

def powerTicks (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => powerTicks base j + mulTicks (base^j) base

/-- Each stage is an installed instance of the same multiplication program.
The stage index in the finite instruction table is fixed by the model. -/
theorem powerRuns {A L S : Type} [DecidableEq A] (port : Fin 4 ↪ Ports A)
    (label : ℕ → MulPC → Labels L) (table : Labels L → EntryMachine.Stmt A L S)
    (host : S) (bank : Ports A → List Symbol) (base k : ℕ)
    (code : ∀ j < k, ∀ pc, table (label j pc) =
      mulInstruction port (label j) (label (j+1) .outer) pc) :
    Runs (TM2.step table) (UnaryProduct.config port (label 0 .outer) host bank 1 base 0 0)
      (UnaryProduct.config port (label k .outer) host bank (base^k) base 0 0)
      (powerTicks base k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have first := ih (fun j hj => code j (Nat.lt_succ_of_lt hj))
    have last := mulCycle port (label k) (label (k+1) .outer) table
      (code k (Nat.lt_succ_self k)) host bank (base^k) base
    simpa only [powerTicks, pow_succ] using thenRun _ first last

theorem mulTicks_le {f b F B : ℕ} (hf : f ≤ F) (hb : b ≤ B) :
    mulTicks f b ≤ F*(3*B+3)+2 := by
  unfold mulTicks
  have main : f*(2*b+3) ≤ F*(2*B+3) := Nat.mul_le_mul hf (by omega)
  have moves : f*b ≤ F*B := Nat.mul_le_mul hf hb
  calc
    _ ≤ (F*(2*B+3)+1)+(F*B+1) := by omega
    _ = _ := by ring

theorem powerTicks_le {b B : ℕ} (hb : b ≤ B) (positive : 1 ≤ B) (k : ℕ) :
    powerTicks b k ≤ k*(B^k*(3*B+3)+2) := by
  induction k with
  | zero => simp [powerTicks]
  | succ k ih =>
    have power : B^k ≤ B^(k+1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have previous : k*(B^k*(3*B+3)+2) ≤ k*(B^(k+1)*(3*B+3)+2) := by
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ power) _)
    have next := mulTicks_le ((Nat.pow_le_pow_left hb k).trans power) hb
    rw [powerTicks, Nat.succ_mul]
    exact Nat.add_le_add (ih.trans previous) next

end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

open Turing TM2 MachineCost
open EntryMachine (Ports Labels Config Symbol)
open FeedbackSchedule (markers)
open PEJ3WeightEncode (encode encode_value)
open Function (update)

def ordinaryPorts {K : Type} (ports : Fin 7 ↪ K) : Fin 4 ↪ K :=
  ⟨fun j => ports j.castSucc.castSucc.castSucc,
    fun _ _ h => Fin.ext (congrArg (fun j : Fin 7 => j.val) (ports.injective h))⟩

private def coefficientSlots : Fin 4 ↪ Fin 7 :=
  ⟨![0,4,2,3], by decide⟩

def coefficientPorts {K : Type} (ports : Fin 7 ↪ K) : Fin 4 ↪ K :=
  coefficientSlots.trans ports

@[simp] theorem ordinary_zero {K : Type} (p : Fin 7 ↪ K) : ordinaryPorts p 0 = p 0 := rfl
@[simp] theorem ordinary_one {K : Type} (p : Fin 7 ↪ K) : ordinaryPorts p 1 = p 1 := rfl
@[simp] theorem ordinary_two {K : Type} (p : Fin 7 ↪ K) : ordinaryPorts p 2 = p 2 := rfl
@[simp] theorem ordinary_three {K : Type} (p : Fin 7 ↪ K) : ordinaryPorts p 3 = p 3 := rfl

@[simp] theorem coefficient_zero {K : Type} (p : Fin 7 ↪ K) : coefficientPorts p 0 = p 0 := rfl
@[simp] theorem coefficient_one {K : Type} (p : Fin 7 ↪ K) : coefficientPorts p 1 = p 4 := rfl
@[simp] theorem coefficient_two {K : Type} (p : Fin 7 ↪ K) : coefficientPorts p 2 = p 2 := rfl
@[simp] theorem coefficient_three {K : Type} (p : Fin 7 ↪ K) : coefficientPorts p 3 = p 3 := rfl

/-- Ports 0–6 hold the factor, persistent base, spill, product, coefficient,
binary precision and binary position. Other ports belong to the row evaluator. -/
def atRow {A L S : Type} [DecidableEq A] (ports : Fin 7 ↪ Ports A)
    (label : Labels L) (host : S) (ambient : Ports A → List Symbol)
    (factor base a i : ℕ) : Config A L S :=
  UnaryProduct.config (ordinaryPorts ports) label host
    (update (update (update ambient (ports 4) (markers a)) (ports 5) []) (ports 6)
      ((encode i).map some)) factor base 0 0

private theorem atCoefficient {A L S : Type} [DecidableEq A] (ports : Fin 7 ↪ Ports A)
    (label : Labels L) (host : S) (ambient : Ports A → List Symbol)
    (factor base a i : ℕ) :
    UnaryProduct.config (coefficientPorts ports) label host
      (update (update (update ambient (ports 1) (markers base)) (ports 5) []) (ports 6)
        ((encode i).map some)) factor a 0 0 = atRow ports label host ambient factor base a i := by
  unfold atRow UnaryProduct.config StoredFrames.atField StoredFrames.tapes
  congr 1
  funext j
  by_cases h1 : j = ports 1 <;> by_cases h4 : j = ports 4 <;>
    simp_all [Function.update_apply]

def startPrecision {A L S : Type} (source : Ports A) (next : Labels L) : EntryMachine.Stmt A L S :=
  pushMarks source 1 (.goto (fun _ => next))

theorem seedFactor {A L S : Type} [DecidableEq A] (ports : Fin 7 ↪ Ports A)
    (entry next : Labels L) (table : Labels L → EntryMachine.Stmt A L S)
    (code : table entry = startPrecision (ports 0) next)
    (host : S) (bank : Ports A → List Symbol) (b a i : ℕ) :
    Runs (TM2.step table) (atRow ports entry host bank 0 b a i)
      (atRow ports next host bank 1 b a i) 1 := by
  simp only [Runs, Function.iterate_one, Option.bind_some, TM2.step, atRow,
    UnaryProduct.config, StoredFrames.atField, StoredFrames.tapes, code, startPrecision,
    pushMarks, stepAux]
  apply congrArg some
  congr 1
  funext p
  by_cases h : p = ports 0 <;> simp_all [Function.update_apply, markers]

/-- The literal returned stacks retain the base, coefficient and position. -/
def readyBank {A L S : Type} [DecidableEq A] (ports : Fin 7 ↪ Ports A) (ready : Labels L)
    (host : S) (ambient : Ports A → List Symbol) (b a i q : ℕ) : Config A L S :=
  ⟨some ready,(none,host),update (atRow ports ready host ambient 0 b a i).stk
    (ports 5) ((encode q).map some)⟩

theorem readyBank_words {A L S : Type} [DecidableEq A] (ports : Fin 7 ↪ Ports A) (ready : Labels L)
    (host : S) (ambient : Ports A → List Symbol) (b a i q : ℕ) :
    (readyBank ports ready host ambient b a i q).stk (ports 6) = (encode i).map some ∧
    (readyBank ports ready host ambient b a i q).stk (ports 5) = (encode q).map some := by
  simp [readyBank, atRow, UnaryProduct.config, StoredFrames.atField, StoredFrames.tapes]

theorem execute {A L S : Type} [DecidableEq A] (ports : Fin 7 ↪ Ports A)
    (entry toBinary scan rewind ready : Labels L) (label : ℕ → MulPC → Labels L)
    (table : Labels L → EntryMachine.Stmt A L S)
    (seedCode : table entry = startPrecision (ports 0) (label 0 .outer))
    (powerCode : ∀ j < k, ∀ pc, table (label j pc) =
      mulInstruction (ordinaryPorts ports) (label j) (label (j+1) .outer) pc)
    (coefCode : ∀ pc, table (label k pc) =
      mulInstruction (coefficientPorts ports) (label k) toBinary pc)
    (binaryCode : table toBinary = UnaryToBinary.gateInstruction (ports 0) scan ready)
    (scanCode : table scan = BinaryRegister.scanInstruction (ports 5) (ports 2) scan rewind)
    (rewindCode : table rewind = EntryMachine.reverseInstruction (ports 2) (ports 5) rewind toBinary)
    (host : S) (ambient : Ports A → List Symbol) (b a i : ℕ) :
    ∃ t ≤ 1 + powerTicks b k + mulTicks (b^k) a + (5*(a*b^k)+1),
      Runs (TM2.step table) (atRow ports entry host ambient 0 b a i)
        (readyBank ports ready host ambient b a i (a*b^k)) t := by
  let natStack := update (update (update ambient (ports 4) (markers a)) (ports 5) []) (ports 6)
      ((encode i).map some)
  let coeffStack := update (update (update ambient (ports 1) (markers b)) (ports 5) []) (ports 6)
      ((encode i).map some)
  have start := seedFactor ports entry (label 0 .outer) table seedCode host ambient b a i
  have toPow := powerRuns (ordinaryPorts ports) label table host natStack b k powerCode
  change Runs (TM2.step table) (atRow ports (label 0 .outer) host ambient 1 b a i)
    (atRow ports (label k .outer) host ambient (b^k) b a i) (powerTicks b k) at toPow
  have times := mulCycle (coefficientPorts ports) (label k) toBinary table
    coefCode host coeffStack (b^k) a
  change Runs (TM2.step table)
    (UnaryProduct.config (coefficientPorts ports) (label k .outer) host _ (b^k) a 0 0)
    (UnaryProduct.config (coefficientPorts ports) toBinary host _ (b^k*a) a 0 0) _ at times
  rw [atCoefficient, atCoefficient, Nat.mul_comm (b^k) a] at times
  let q := a*b^k
  let bank := (atRow ports toBinary host ambient q b a i).stk
  have sc : ports 0 ≠ ports 5 := fun h => (by decide : (0 : Fin 7) ≠ 5) (ports.injective h)
  have ss : ports 0 ≠ ports 2 := fun h => (by decide : (0 : Fin 7) ≠ 2) (ports.injective h)
  have cs : ports 5 ≠ ports 2 := fun h => (by decide : (5 : Fin 7) ≠ 2) (ports.injective h)
  have factor : bank (ports 0) = markers q := by
    simp [bank, atRow, UnaryProduct.config, StoredFrames.atField, StoredFrames.tapes]
  have clearBits : bank (ports 5) = [] := by
    simp [bank, atRow, UnaryProduct.config, StoredFrames.atField, StoredFrames.tapes]
  have clearSpill : bank (ports 2) = [] := by
    simp [bank, atRow, UnaryProduct.config, StoredFrames.atField, StoredFrames.tapes, markers]
  obtain ⟨t,physical,_,bound⟩ := UnaryToBinary.run_loaded (ports 0) (ports 5) (ports 2)
    toBinary scan rewind ready table sc ss cs binaryCode scanCode rewindCode host bank q factor
    clearBits clearSpill
  have cleared : update bank (ports 0) [] = (atRow ports ready host ambient 0 b a i).stk := by
    unfold bank atRow UnaryProduct.config StoredFrames.atField StoredFrames.tapes
    funext p
    by_cases h : p = ports 0 <;> simp_all [Function.update_apply, markers]
  have run : Runs (TM2.step table) (atRow ports toBinary host ambient q b a i)
      (readyBank ports ready host ambient b a i q) t := by
    change Runs (TM2.step table) ⟨some toBinary,(none,host),bank⟩ _ t
    simpa only [cleared, readyBank, ← UnaryToBinary.encode_eq_bits] using physical
  exact ⟨_, by omega, thenRun _ (thenRun _ (thenRun _ start toPow) times) run⟩

end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine.Installed

open Turing
open EntryMachine (Ports Labels Stmt Symbol)
open FixedWindow (Control rowLabel)
open MachineCost (Runs)

abbrev PC (k : ℕ) (Caller : Type) := (Fin (k+1) × MulPC) ⊕ (Fin 4 ⊕ Caller)

def stage {Caller : Type} (k j : ℕ) (pc : MulPC) : PC k Caller :=
  .inl (⟨min j k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, pc)

def control {k : ℕ} {Caller : Type} (i : Fin 4) : PC k Caller := .inr (.inl i)

def resume {k : ℕ} {Caller : Type} (c : Caller) : PC k Caller := .inr (.inr c)

/-- Each stage index is a finite program label, independent of the input.
Only the last stage uses the coefficient stack. Caller labels dispatch
to the supplied continuation table. -/
def codeAt {A Caller S : Type} (k : ℕ) (ports : Fin 7 ↪ Ports A) (ready : Caller)
    (callerCode : Caller → Stmt A (Control (PC k Caller)) S) :
    PC k Caller → Stmt A (Control (PC k Caller)) S
  | .inl (j, pc) =>
    if j.val < k then
      mulInstruction (ordinaryPorts ports) (fun s => rowLabel (stage k j.val s))
        (rowLabel (stage k (j.val+1) .outer)) pc
    else
      mulInstruction (coefficientPorts ports) (fun s => rowLabel (stage k j.val s))
        (rowLabel (control 1)) pc
  | .inr (.inl i) =>
    match i with
    | 0 => startPrecision (ports 0) (rowLabel (stage k 0 .outer))
    | 1 => UnaryToBinary.gateInstruction (ports 0) (rowLabel (control 2)) (rowLabel (resume ready))
    | 2 => BinaryRegister.scanInstruction (ports 5) (ports 2) (rowLabel (control 2)) (rowLabel (control 3))
    | 3 => EntryMachine.reverseInstruction (ports 2) (ports 5) (rowLabel (control 3)) (rowLabel (control 1))
  | .inr (.inr c) => callerCode c

theorem codeAt_power {A Caller S : Type} (k : ℕ) (ports : Fin 7 ↪ Ports A) (ready : Caller)
    (callerCode : Caller → Stmt A (Control (PC k Caller)) S) (j : ℕ) (hj : j < k) (pc : MulPC) :
    codeAt k ports ready callerCode (stage k j pc) =
      mulInstruction (ordinaryPorts ports) (fun s => rowLabel (stage k j s))
        (rowLabel (stage k (j+1) .outer)) pc := by
  simp [codeAt, stage, Nat.min_eq_left (Nat.le_of_lt hj), hj]

theorem codeAt_coefficient {A Caller S : Type} (k : ℕ) (ports : Fin 7 ↪ Ports A) (ready : Caller)
    (callerCode : Caller → Stmt A (Control (PC k Caller)) S) (pc : MulPC) :
    codeAt k ports ready callerCode (stage k k pc) =
      mulInstruction (coefficientPorts ports) (fun s => rowLabel (stage k k s))
        (rowLabel (control 1)) pc := by
  simp [codeAt, stage]

section

variable {A Caller S : Type} [DecidableEq A] (k : ℕ) (ports : Fin 7 ↪ Ports A)
  (ready : Caller) (callerCode : Caller → Stmt A (Control (PC k Caller)) S)

/-- The four dispatcher equations reduce definitionally. The two indexed
equations above cover every multiplication label, including k=0. -/
theorem execute_installed (table : Labels (Control (PC k Caller)) → Stmt A (Control (PC k Caller)) S)
    (installed : ∀ l, table (rowLabel l) = codeAt k ports ready callerCode l)
    (host : S) (ambient : Ports A → List Symbol) (b a i : ℕ) :
    ∃ t ≤ 1 + powerTicks b k + mulTicks (b^k) a + (5*(a*b^k)+1),
      Runs (TM2.step table) (atRow ports (rowLabel (control 0)) host ambient 0 b a i)
        (readyBank ports (rowLabel (resume ready)) host ambient b a i (a*b^k)) t := by
  apply execute (k := k) ports (rowLabel (control 0)) (rowLabel (control 1))
    (rowLabel (control 2)) (rowLabel (control 3)) (rowLabel (resume ready))
    (fun j pc => rowLabel (stage k j pc)) table
  · exact installed (control 0)
  · intro j hj pc
    exact (installed (stage k j pc)).trans (codeAt_power k ports ready callerCode j hj pc)
  · intro pc
    exact (installed (stage k k pc)).trans (codeAt_coefficient k ports ready callerCode pc)
  · exact installed (control 1)
  · exact installed (control 2)
  · exact installed (control 3)

variable [Fintype A] [Fintype Caller] [Fintype S]

/-- Execute the installed scheduler between two ordinary row labels of the
parser/row/exit machine, with the caller's original entry and stack layout. -/
theorem fixedWindow_execute (event out : A) (first : PC k Caller) (initial : S)
    (caches : List A) (order : List (Ports A))
    (host : S) (ambient : Ports A → List Symbol) (b a i : ℕ) :
    let machine := FixedWindow.machine event out first initial caches order (codeAt k ports ready callerCode)
    ∃ t ≤ 1 + powerTicks b k + mulTicks (b^k) a + (5*(a*b^k)+1),
      Runs machine.step (atRow ports (rowLabel (control 0)) host ambient 0 b a i)
        (readyBank ports (rowLabel (resume ready)) host ambient b a i (a*b^k)) t := by
  let table := EntryMachine.program FixedWindow.setup (FixedWindow.answer false)
    (FixedWindow.instruction event out first initial caches order (codeAt k ports ready callerCode))
  exact execute_installed k ports ready callerCode table (fun _ => rfl) host ambient b a i

end

#print axioms codeAt_power
#print axioms codeAt_coefficient
#print axioms execute_installed
#print axioms fixedWindow_execute

end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine.Installed

namespace CoconutDecember.PEJ5WindowMachineTime.SchedulerFrames

open Turing
open MachineCost (Runs)
open EntryMachine (Ports Labels Symbol Stmt reverseInstruction)
open StoredFrames (atField tapes)

variable {A L S : Type}

/-- Prepend a delimiter that will follow the copied little-endian payload. -/
def seed (dest : Ports A) (next : Labels L) : Stmt A L S :=
  .push dest (fun _ => none) (.goto (fun _ => next))

/-- The one installed final instruction pushes the nonnegative sign and,
when required by the consumer, the leading origin. -/
def pushHeader (dest : Ports A) (origin : Bool) (done : Labels L) : Stmt A L S :=
  .push dest (fun _ => some false)
    (if origin then .push dest (fun _ => none) (.goto (fun _ => done))
     else .goto (fun _ => done))

def pack (origin : Bool) (bits : List Bool) (suffix : List Symbol) : List Symbol :=
  let frame := some false :: ((bits.map some) ++ none :: suffix)
  if origin then none :: frame else frame

private theorem join {X : Type} {tick : X → Option X} {a b c : X} {m n : Nat}
    (h : Runs tick a b m) (g : Runs tick b c n) : Runs tick a c (m+n) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h]
  exact g

section
variable [DecidableEq A] (source scratch dest : Ports A)
    (entry drain replay header done : Labels L) (origin : Bool) (table : Labels L → Stmt A L S)

private theorem sourceLayout (sd : source ≠ dest) (td : scratch ≠ dest)
    (label : Labels L) (host : S) (ambient : Ports A → List Symbol) (src tmp dst : List Symbol) :
    EntryMachine.transferConfig source scratch label host (Function.update ambient dest dst) src tmp =
      atField source scratch dest ambient label host src tmp dst := by
  unfold EntryMachine.transferConfig EntryMachine.transferStacks atField tapes
  congr 1
  funext j
  by_cases h : j = dest <;> by_cases h' : j = source <;> by_cases h'' : j = scratch <;>
    simp_all [Function.update]

/-- The physical host preserves the input and all unrelated stacks. The
new target frame precedes its old suffix, even if the payload is empty or
contains leading or trailing zero bits. Both header variants cost the same
number of TM2 transitions. -/
theorem copy_exact (st : source ≠ scratch) (sd : source ≠ dest) (td : scratch ≠ dest)
    (entryCode : table entry = seed dest drain)
    (drainCode : table drain = reverseInstruction source scratch drain replay)
    (replayCode : table replay = FeedbackCopy.replay source scratch dest replay header)
    (headerCode : table header = pushHeader dest origin done) (host : S)
    (ambient : Ports A → List Symbol) (bits : List Bool) (suffix : List Symbol) :
    Runs (TM2.step table)
      (atField source scratch dest ambient entry host (bits.map some) [] suffix)
      (atField source scratch dest ambient done host (bits.map some) [] (pack origin bits suffix))
      (2*bits.length+4) := by
  have start : Runs (TM2.step table)
      (atField source scratch dest ambient entry host (bits.map some) [] suffix)
      (atField source scratch dest ambient drain host (bits.map some) [] (none::suffix)) 1 := by
    simp [Runs, atField, tapes, entryCode, seed]
  have scan := EntryMachine.reverseRuns table source scratch drain replay st drainCode host
    (Function.update ambient dest (none :: suffix)) (bits.map some) []
  simp only [sourceLayout source scratch dest sd td, List.append_nil, List.length_map] at scan
  have back := FeedbackCopy.replay_exact source scratch dest st sd td table ambient host replay
    header replayCode (bits.map some).reverse [] (none :: suffix)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_map] at back
  have finish : Runs (TM2.step table)
      (atField source scratch dest ambient header host (bits.map some) [] ((bits.map some) ++ none::suffix))
      (atField source scratch dest ambient done host (bits.map some) [] (pack origin bits suffix)) 1 := by
    cases origin <;> simp [Runs, atField, tapes, headerCode, pushHeader, pack]
  have result := join (join (join start scan) back) finish
  convert result using 1
  omega

/-- Start on the actual incoming bank. Only the target stack changes. -/
theorem copy_loaded (st : source ≠ scratch) (sd : source ≠ dest) (td : scratch ≠ dest)
    (entryCode : table entry = seed dest drain)
    (drainCode : table drain = reverseInstruction source scratch drain replay)
    (replayCode : table replay = FeedbackCopy.replay source scratch dest replay header)
    (headerCode : table header = pushHeader dest origin done) (host : S)
    (ambient : Ports A → List Symbol) (bits : List Bool)
    (loaded : ambient source = bits.map some) (empty : ambient scratch = []) :
    Runs (TM2.step table) ⟨some entry,(none,host),ambient⟩
      ⟨some done,(none,host),Function.update ambient dest (pack origin bits (ambient dest))⟩
      (2*bits.length+4) := by
  have run := copy_exact source scratch dest entry drain replay header done origin table
    st sd td entryCode drainCode replayCode headerCode host ambient bits (ambient dest)
  have loadedBank : Function.update (Function.update ambient source (bits.map some)) scratch [] =
      ambient := by rw [← loaded, Function.update_eq_self, ← empty, Function.update_eq_self]
  simpa only [atField, tapes, loadedBank, Function.update_eq_self] using run

end

/-- The four ordinary labels installed for one invocation, with a caller
supplied continuation. -/
structure Installed (source scratch dest : Ports A) (entry drain replay header done : Labels L)
    (origin : Bool) (table : Labels L → Stmt A L S) : Prop where
  first : table entry = seed dest drain
  scan : table drain = reverseInstruction source scratch drain replay
  restore : table replay = FeedbackCopy.replay source scratch dest replay header
  finish : table header = pushHeader dest origin done

/-- Ports 0 and 1 hold the row and precision. Ports 3 and 4 receive their
frames while both scans reuse port 2. Both runs use the same table and
the first returns at the actual entry label of the second. -/
theorem copy_pair [DecidableEq A] (p : Fin 5 ↪ Ports A)
    (ie idr ir ih qe qdr qr qh done : Labels L) (table : Labels L → Stmt A L S)
    (rowCode : Installed (p 0) (p 2) (p 3) ie idr ir ih qe true table)
    (precisionCode : Installed (p 1) (p 2) (p 4) qe qdr qr qh done false table)
    (host : S) (ambient : Ports A → List Symbol) (rowBits qBits : List Bool)
    (row : ambient (p 0) = rowBits.map some) (precision : ambient (p 1) = qBits.map some)
    (empty : ambient (p 2) = []) :
    Runs (TM2.step table) ⟨some ie,(none,host),ambient⟩
      ⟨some done,(none,host),Function.update
        (Function.update ambient (p 3) (pack true rowBits (ambient (p 3))))
        (p 4) (pack false qBits (ambient (p 4)))⟩
      (2*(rowBits.length+qBits.length)+8) := by
  have apart (i j : Fin 5) (h : i ≠ j) : p i ≠ p j := fun eq => h (p.injective eq)
  let after := Function.update ambient (p 3) (pack true rowBits (ambient (p 3)))
  have a := copy_loaded (p 0) (p 2) (p 3) ie idr ir ih qe true table
    (apart _ _ (by decide)) (apart _ _ (by decide)) (apart _ _ (by decide))
    rowCode.first rowCode.scan rowCode.restore rowCode.finish host ambient rowBits row empty
  have b := copy_loaded (p 1) (p 2) (p 4) qe qdr qr qh done false table
    (apart _ _ (by decide)) (apart _ _ (by decide)) (apart _ _ (by decide))
    precisionCode.first precisionCode.scan precisionCode.restore precisionCode.finish host after qBits
    (by simpa [after, apart 1 3 (by decide)] using precision)
    (by simpa [after, apart 2 3 (by decide)] using empty)
  have total := join a b
  rw [show 2*(rowBits.length+qBits.length)+8 =
    (2*rowBits.length+4)+(2*qBits.length+4) by omega]
  simpa only [after, Function.update_of_ne (apart 4 3 (by decide))] using total

end CoconutDecember.PEJ5WindowMachineTime.SchedulerFrames

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

/-- The allowance includes the installed factor seed, k multiplications
by the persistent base, the fixed coefficient, and conversion to bits. -/
theorem compute_bound {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (w : List Bool) (H i : ℕ) (hi : i < windowLength w H) :
    let b := w.length+i+3
    1 + powerTicks b cfg.k0 + mulTicks (b^cfg.k0) cfg.a + (5*(cfg.a*b^cfg.k0)+1) ≤
      schedulerAllowance cfg.a cfg.k0 (windowLength w H) (Q cfg w H) := by
  let b := w.length+i+3
  let j := windowLength w H
  let B := 2*(j+1)
  let p := B^cfg.k0
  have hb : b ≤ B := base_le_window w H i hi
  have hp : b^cfg.k0 ≤ p := Nat.pow_le_pow_left hb cfg.k0
  have positive : 1 ≤ B := by dsimp [B]; omega
  have tickPow := powerTicks_le hb positive cfg.k0
  have tickMul := mulTicks_le hp (Nat.le_refl cfg.a)
  have hq : cfg.a*b^cfg.k0 ≤ Q cfg w H :=
    (base_precision cfg w i).le.trans (rowPrecision_le_Q cfg w H (by omega))
  change powerTicks b cfg.k0 ≤ cfg.k0*(p*(3*B+3)+2) at tickPow
  change mulTicks (b^cfg.k0) cfg.a ≤ p*(3*cfg.a+3)+2 at tickMul
  change 1+powerTicks b cfg.k0+mulTicks (b^cfg.k0) cfg.a+(5*(cfg.a*b^cfg.k0)+1) ≤
    cfg.k0*(p*(3*B+3)+2) + p*(3*cfg.a+3) + 5*Q cfg w H + 4
  omega

theorem index_fits_window (w : List Bool) (H i : ℕ) (hi : i < windowLength w H) :
    i ≤ 2^(windowLength w H) :=
  (Nat.le_of_lt hi).trans (Nat.lt_two_pow_self (n := windowLength w H)).le

theorem index_width {i W : ℕ} (h : i ≤ 2^W) :
    (PEJ3WeightEncode.encode i).length ≤ W+1 := by
  rw [← PEJ3WeightEncode.encode_scans]
  exact PEJ3WeightEncode.encode_scans_le h

end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

open Turing TM2 MachineCost
open EntryMachine (Ports Labels Config Symbol transferConfig transferStacks)
open FeedbackSchedule (markers)
open PEJ3WeightEncode (encode)
open Function (update)

private theorem base_index_bank {A L S : Type} [DecidableEq A] (ports : Fin 7 ↪ Ports A)
    (pc : Labels L) (host : S) (ambient : Ports A → List Symbol) (b a i : ℕ) :
    transferConfig (ports 6) (ports 2) pc host
      (update (atRow ports pc host ambient 0 0 a 0).stk (ports 1) (markers b))
      ((encode i).map some) [] = atRow ports pc host ambient 0 b a i := by
  unfold transferConfig transferStacks atRow UnaryProduct.config StoredFrames.atField StoredFrames.tapes
  congr 1
  funext p
  by_cases b : p = ports 1 <;> by_cases j : p = ports 6 <;> by_cases t : p = ports 2 <;>
    simp_all [Function.update_apply, markers]

/-- Once the row consumer has finished, the old precision is cleared. The
persistent unary base and the binary position then advance together. -/
theorem consumeAndAdvance {A L S : Type} [DecidableEq A] (ports : Fin 7 ↪ Ports A)
    (old entry scan rewind resume : Labels L) (table : Labels L → EntryMachine.Stmt A L S)
    (clearCode : table old = ClearPrecision.instruction (ports 5) old entry)
    (entryCode : table entry = advanceInstruction (ports 1) scan)
    (scanCode : table scan = BinaryRegister.scanInstruction (ports 6) (ports 2) scan rewind)
    (rewindCode : table rewind = EntryMachine.reverseInstruction (ports 2) (ports 6) rewind resume)
    (host : S) (ambient : Ports A → List Symbol) (n a i q W : ℕ) (width : i ≤ 2^W) :
    ∃ t ≤ (encode q).length + 1 + (2*W+5),
      Runs (TM2.step table) (readyBank ports old host ambient (n+i+3) a i q)
        (atRow ports resume host ambient 0 (n+(i+1)+3) a (i+1)) t := by
  have ne (x y : Fin 7) (h : x ≠ y) : ports x ≠ ports y := fun e => h (ports.injective e)
  let bank := (atRow ports entry host ambient 0 0 a 0).stk
  have stepRun := ClearPrecision.clear_exact (ports 5) old entry table clearCode host
    (readyBank ports old host ambient (n+i+3) a i q).stk
  have empty : (atRow ports entry host ambient 0 (n+i+3) a i).stk (ports 5) = [] := by
    simp [atRow, UnaryProduct.config, StoredFrames.atField, StoredFrames.tapes]
  have changed : update (readyBank ports old host ambient (n+i+3) a i q).stk (ports 5) [] =
      (atRow ports entry host ambient 0 (n+i+3) a i).stk := by
    change update (update (atRow ports entry host ambient 0 (n+i+3) a i).stk
      (ports 5) ((encode q).map some)) (ports 5) [] = _
    rw [Function.update_idem, ← empty, Function.update_eq_self]
  have before : Runs (TM2.step table) (readyBank ports old host ambient (n+i+3) a i q)
      (atRow ports entry host ambient 0 (n+i+3) a i) ((encode q).length+1) := by
    have words := (readyBank_words ports old host ambient (n+i+3) a i q).2
    rw [words, List.length_map, changed] at stepRun
    exact stepRun
  obtain ⟨m,cap,stepNext⟩ := next_row (ports 1) (ports 6) (ports 2)
    (ne 1 6 (by decide)) (ne 1 2 (by decide)) (ne 6 2 (by decide))
    entry scan rewind resume table entryCode scanCode rewindCode bank host n i W width
  have after : Runs (TM2.step table) (atRow ports entry host ambient 0 (n+i+3) a i)
      (atRow ports resume host ambient 0 (n+(i+1)+3) a (i+1)) m := by
    rw [← base_index_bank ports entry, ← base_index_bank ports resume]
    exact stepNext
  exact ⟨(encode q).length+1+m,by omega,thenRun _ before after⟩

end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

open Turing MachineCost
open EntryMachine (Ports Labels Symbol Config tapeContents config reverseInstruction)
open FixedWindow (Control rowLabel bootPayload inputTicks)
open FeedbackSchedule (markers)
open Function (update)

private theorem payloadUpdate {A : Type} [DecidableEq A] (w h : List Symbol)
    (bank : A → List Symbol) (slot : A) (cells : List Symbol) :
    update (tapeContents [] [] w h bank) (.inr slot) cells =
      tapeContents [] [] w h (update bank slot cells) := by
  funext k
  rcases k with port | key
  · cases port <;> rfl
  · by_cases eq : key = slot <;> simp [tapeContents, update, eq]

section Literal
variable {A L S : Type} [DecidableEq A] [Fintype A] [Fintype L] [Fintype S]
    (event out : A) (first : L) (initial : S) (caches : List A) (order : List (Ports A))
    (body : L → EntryMachine.Stmt A (Control L) S)
local notation "M" => FixedWindow.machine event out first initial caches order body

/-- Literal raw input through the first precision-row dispatch on a single
fixed finite machine. The output bank keeps the parsed input and deadline
and all cache and event slots, updating only the two free precision slots. -/
theorem windowMachine_precisionBase (base coeff : A) (apart : base ≠ coeff)
    (back setup next : L) (a : ℕ)
    (baseFree : bootPayload event caches base = []) (coeffFree : bootPayload event caches coeff = [])
    (scanCode : body first = reverseInstruction (.inl .word) (.inl .temporary) (rowLabel first) (rowLabel back))
    (restoreCode : body back = LengthMachine.restoreCount (.inl .word) (.inl .temporary) (.inr base)
      (rowLabel back) (rowLabel setup))
    (setupCode : body setup = setupInstruction (.inr base) (.inr coeff) a (rowLabel next))
    (w : List Bool) (H : ℕ) :
    Runs (M).step (initList M (windowInput w H))
      (config (rowLabel next) initial [] [] (w.map some) (H.bits.map some)
        (update (update (bootPayload event caches) coeff (markers a)) base (markers (w.length+3))))
      (inputTicks w H+2*w.length+3) := by
  let table := EntryMachine.program FixedWindow.setup (FixedWindow.answer false)
    (FixedWindow.instruction event out first initial caches order body)
  have code : table (rowLabel setup) = setupInstruction (.inr base) (.inr coeff) a (rowLabel next) := setupCode
  have counted := LengthMachine.windowMachine_inputLength event out first initial caches order body base
    back setup baseFree scanCode restoreCode w H
  have prepared := setup_after_length (a := a) (.inr base) (.inr coeff) (Sum.inr_injective.ne apart)
    (rowLabel setup) (rowLabel next) table code
    (tapeContents [] [] (w.map some) (H.bits.map some) (bootPayload event caches)) initial w.length
  have coeffClean : update (bootPayload event caches) coeff [] = bootPayload event caches := by
    rw [← coeffFree, Function.update_eq_self]
  simp only [payloadUpdate,coeffClean] at prepared
  have same : (M).step = TM2.step table := EntryMachine.machine_step _ _ _ _ _
  rw [same] at counted ⊢
  rw [show inputTicks w H+2*w.length+3 = (inputTicks w H+2*w.length+2)+1 by omega]
  exact thenRun (TM2.step table) counted prepared
end Literal

namespace BootChecks

private def body (a : ℕ) (l : Fin 4) : EntryMachine.Stmt (Fin 5) (Control (Fin 4)) Bool :=
  if l = 0 then reverseInstruction (.inl .word) (.inl .temporary) (rowLabel 0) (rowLabel 1)
  else if l = 1 then LengthMachine.restoreCount (.inl .word) (.inl .temporary) (.inr 2)
    (rowLabel 1) (rowLabel 2)
  else if l = 2 then setupInstruction (.inr 2) (.inr 3) a (rowLabel 3)
  else .halt

private def check (w : List Bool) (H a : ℕ) : Bool := Id.run do
  let m := FixedWindow.machine 0 4 0 true [1] [] (body a)
  let start : Config (Fin 5) (Control (Fin 4)) Bool := initList m (windowInput w H)
  let tick := fun c : Option (Config (Fin 5) (Control (Fin 4)) Bool) => c.bind m.step
  let t := inputTicks w H+2*w.length+3
  let some endCfg := tick^[t] (some start) | return false
  let some prior := tick^[t-1] (some start) | return false
  return endCfg.l == some (rowLabel 3) && prior.l == some (rowLabel 2) &&
    endCfg.var == (none,true) && endCfg.stk (.inr 2) == markers (w.length+3) &&
    endCfg.stk (.inr 3) == markers a && endCfg.stk (.inl .word) == w.map some &&
    endCfg.stk (.inl .deadline) == H.bits.map some && (endCfg.stk (.inl .input)).isEmpty &&
    (endCfg.stk (.inl .temporary)).isEmpty && endCfg.stk (.inr 0) == [some false,some false] &&
    endCfg.stk (.inr 1) == [none] && (endCfg.stk (.inr 4)).isEmpty

#guard check [] 0 0
#guard check [false,true,false] 13 4
end BootChecks
#print axioms windowMachine_precisionBase
end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine
open Turing MachineCost
open EntryMachine (Ports Labels Symbol Config tapeContents reverseInstruction)
open FixedWindow (Control rowLabel bootPayload inputTicks)
open FeedbackSchedule (markers)
open Function (update)

def payloadPorts {A : Type} (slots : Fin 7 ↪ A) : Fin 7 ↪ Ports A :=
  slots.trans ⟨Sum.inr,Sum.inr_injective⟩

private theorem bootstrap_layout {A L S : Type} [DecidableEq A] (slots : Fin 7 ↪ A)
    (pc : Labels L) (host : S) (raw deadline : List Symbol) (payload : A → List Symbol)
    (free : ∀ i, payload (slots i) = []) (n a : ℕ) :
    EntryMachine.config pc host [] [] raw deadline
      (update (update payload (slots 4) (markers a)) (slots 1) (markers (n+3))) =
    atRow (payloadPorts slots) pc host (tapeContents [] [] raw deadline payload) 0 (n+3) a 0 := by
  unfold EntryMachine.config atRow UnaryProduct.config StoredFrames.atField StoredFrames.tapes
  congr 1
  funext k
  rcases k with p | v
  · cases p <;> rfl
  · by_cases owned : ∃ i : Fin 7, slots i = v
    · obtain ⟨i,rfl⟩ := owned
      fin_cases i <;> simp [payloadPorts, tapeContents, Function.update_apply, free, markers]
    · have outside : ∀ i, v ≠ slots i := fun i e => owned ⟨i,e.symm⟩
      simp [payloadPorts, tapeContents, outside]

section Literal
variable {A L S : Type} [DecidableEq A] [Fintype A] [Fintype L] [Fintype S]
    (event out : A) (first : L) (initial : S) (caches : List A) (order : List (Ports A))
    (body : L → EntryMachine.Stmt A (Control L) S)
local notation "M" => FixedWindow.machine event out first initial caches order body

/-- At dispatch the seven real scheduler slots have precisely its row-zero
layout; the surrounding ambient bank is the literal parsing and boot output. -/
theorem windowMachine_first_atRow (slots : Fin 7 ↪ A)
    (back setup next : L) (a : ℕ) (free : ∀ i, bootPayload event caches (slots i) = [])
    (scanCode : body first = reverseInstruction (.inl .word) (.inl .temporary) (rowLabel first) (rowLabel back))
    (restoreCode : body back = LengthMachine.restoreCount (.inl .word) (.inl .temporary) (.inr (slots 1))
      (rowLabel back) (rowLabel setup))
    (setupCode : body setup = setupInstruction (.inr (slots 1)) (.inr (slots 4)) a (rowLabel next))
    (w : List Bool) (H : ℕ) :
    Runs (M).step (initList M (windowInput w H))
      (atRow (payloadPorts slots) (rowLabel next) initial
        (tapeContents [] [] (w.map some) (H.bits.map some) (bootPayload event caches)) 0 (w.length+3) a 0)
      (inputTicks w H+2*w.length+3) := by
  have distinct : slots 1 ≠ slots 4 := fun e => (by decide : (1 : Fin 7) ≠ 4) (slots.injective e)
  rw [← bootstrap_layout slots (rowLabel next) initial (w.map some) (H.bits.map some)
    (bootPayload event caches) free]
  exact windowMachine_precisionBase event out first initial caches order body (slots 1) (slots 4)
    distinct back setup next a (free 1) (free 4) scanCode restoreCode setupCode w H
end Literal
#print axioms windowMachine_first_atRow
end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

open Turing TM2 MachineCost
open EntryMachine (Ports Labels Config Symbol)
open PEJ3WeightEncode (encode)
open FixedWindow (Control rowLabel)
open Function (update)

/-- Run the installed schedule for the actual row precision of this window
on the recognizer's finite instruction table. -/
theorem precisionOnWindow {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {A Caller S : Type} [DecidableEq A] [Fintype A] [Fintype Caller] [Fintype S]
    (cfg : Recognizer net) (ports : Fin 7 ↪ Ports A) (event out : A)
    (first : Installed.PC cfg.k0 Caller) (initial : S) (caches : List A) (order : List (Ports A))
    (ready : Caller)
    (callerCode : Caller → EntryMachine.Stmt A (Control (Installed.PC cfg.k0 Caller)) S)
    (host : S) (ambient : Ports A → List Symbol) (w : List Bool) (H i : ℕ)
    (hi : i < windowLength w H) :
    let machine := FixedWindow.machine event out first initial caches order
      (Installed.codeAt cfg.k0 ports ready callerCode)
    let b := w.length+i+3
    ∃ t ≤ schedulerAllowance cfg.a cfg.k0 (windowLength w H) (Q cfg w H),
      Runs machine.step (atRow ports (rowLabel (Installed.control 0)) host ambient 0 b cfg.a i)
        (readyBank ports (rowLabel (Installed.resume ready)) host ambient b cfg.a i
          (J5.rowPrecision cfg.a cfg.k0 w.length (i+1))) t := by
  dsimp only
  obtain ⟨t,work,run⟩ := Installed.fixedWindow_execute cfg.k0 ports ready callerCode
    event out first initial caches order host ambient (w.length+i+3) cfg.a i
  rw [base_precision cfg w i] at run
  exact ⟨t,work.trans (compute_bound cfg w H i hi),run⟩

/-- The two source stacks are the scheduler's literal outputs. Copies with
the required headers and preserved tails are made on the same table. -/
theorem frameForPosition {A L S : Type} [DecidableEq A]
    (ports : Fin 7 ↪ Ports A) (layout : Fin 5 ↪ Ports A)
    (atIndex : layout 0 = ports 6) (atPrecision : layout 1 = ports 5)
    (scratch : layout 2 = ports 2)
    (ie idr ir ih qe qdr qr qh done : Labels L) (table : Labels L → EntryMachine.Stmt A L S)
    (rowCode : SchedulerFrames.Installed (layout 0) (layout 2) (layout 3) ie idr ir ih qe true table)
    (precisionCode : SchedulerFrames.Installed (layout 1) (layout 2) (layout 4)
      qe qdr qr qh done false table)
    (host : S) (ambient : Ports A → List Symbol) (b a i q : ℕ) :
    let input := readyBank ports ie host ambient b a i q
    Runs (TM2.step table) input
      ⟨some done,(none,host),update
        (update input.stk (layout 3) (SchedulerFrames.pack true (encode i) (input.stk (layout 3))))
        (layout 4) (SchedulerFrames.pack false (encode q) (input.stk (layout 4)))⟩
      (2*((encode i).length+(encode q).length)+8) := by
  let input := readyBank ports ie host ambient b a i q
  have words := readyBank_words ports ie host ambient b a i q
  have index : input.stk (layout 0) = (encode i).map some := by rw [atIndex]; exact words.1
  have precision : input.stk (layout 1) = (encode q).map some := by rw [atPrecision]; exact words.2
  have vacant : input.stk (layout 2) = [] := by
    rw [scratch]
    simp [input, readyBank, atRow, UnaryProduct.config, StoredFrames.atField, StoredFrames.tapes,
      FeedbackSchedule.markers]
  exact SchedulerFrames.copy_pair layout ie idr ir ih qe qdr qr qh done table rowCode
    precisionCode host input.stk (encode i) (encode q) index precision vacant

/-- Charge the physical frame adapter by the actual bit lengths rather
than by the magnitude of the precision that it transports. -/
theorem positionFrame_cost_le {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (w : List Bool) (H i : ℕ) (hi : i < windowLength w H) :
    let q := J5.rowPrecision cfg.a cfg.k0 w.length (i+1)
    2*((encode i).length+(encode q).length)+8 ≤
      2*(windowLength w H+Q cfg w H)+12 := by
  let q := J5.rowPrecision cfg.a cfg.k0 w.length (i+1)
  have index := index_width (index_fits_window w H i hi)
  have precision : q ≤ Q cfg w H := rowPrecision_le_Q cfg w H (by omega)
  have pow : Q cfg w H < 2^(Q cfg w H) := Nat.lt_two_pow_self
  have bits := index_width (precision.trans pow.le)
  change 2*((encode i).length+(encode q).length)+8 ≤ _
  omega

end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

open Turing TM2 MachineCost EntryMachine
open FixedWindow (Control rowLabel bootPayload inputTicks)
open Function (update)

section Window

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {A Caller S : Type} [DecidableEq A] [Fintype A] [Fintype Caller] [Fintype S]
    (cfg : Recognizer net) (slots : Fin 7 ↪ A) (event out : A)
    (first : Installed.PC cfg.k0 Caller) (initial : S) (caches : List A) (order : List (Ports A))
    (ready : Caller)
    (callerCode : Caller → EntryMachine.Stmt A (Control (Installed.PC cfg.k0 Caller)) S)

local notation "PortsOf" => payloadPorts slots
local notation "Body" => Installed.codeAt cfg.k0 PortsOf ready callerCode
local notation "M" => FixedWindow.machine event out first initial caches order Body
local notation "Seed" => rowLabel (Installed.control 0)

theorem firstPrecision
    (back setup : Installed.PC cfg.k0 Caller)
    (free : ∀ j, bootPayload event caches (slots j) = [])
    (scanCode : Body first = reverseInstruction (.inl .word) (.inl .temporary) (rowLabel first) (rowLabel back))
    (restoreCode : Body back = LengthMachine.restoreCount (.inl .word) (.inl .temporary) (.inr (slots 1))
      (rowLabel back) (rowLabel setup))
    (setupCode : Body setup = setupInstruction (.inr (slots 1)) (.inr (slots 4)) cfg.a Seed)
    (w : List Bool) (H : ℕ) :
    let ambient := tapeContents [] [] (w.map some) (H.bits.map some) (bootPayload event caches)
    ∃ t ≤ inputTicks w H + 2*w.length+3 +
      schedulerAllowance cfg.a cfg.k0 (windowLength w H) (Q cfg w H),
      Runs (M).step (initList M (windowInput w H))
        (readyBank PortsOf (rowLabel (Installed.resume ready)) initial ambient (w.length+3) cfg.a 0
          (J5.rowPrecision cfg.a cfg.k0 w.length 1)) t := by
  dsimp only
  let ambient := tapeContents [] [] (w.map some) (H.bits.map some) (bootPayload event caches)
  have firstRun := windowMachine_first_atRow event out first initial caches order Body slots
    back setup (Installed.control 0) cfg.a free scanCode restoreCode setupCode w H
  have nonempty : 0 < windowLength w H := by unfold windowLength eosRow; omega
  obtain ⟨t,bound,run⟩ := precisionOnWindow cfg PortsOf event out first initial caches order
    ready callerCode initial ambient w H 0 nonempty
  exact ⟨_,by omega,thenRun (M).step firstRun run⟩

/-- All seven phase allowances may safely use the measured prefix cap.
This lets the caller keep its existing classification of the transitions. -/
def precisionBudget (n : ℕ) : Counts := ⟨n,n,n,n,n,n,n⟩

theorem precisionBudget_total (t : ℕ) : (precisionBudget t).total = 7*t := by
  simp only [precisionBudget, Counts.total]
  omega

private theorem tally_fits_precisionBudget (phase : ℕ → Phase) (steps budget : ℕ) (fit : steps ≤ budget) :
    (tally phase steps).Fits (precisionBudget budget) := by
  have h := tally_total phase steps
  unfold Counts.total at h
  change _ ≤ budget ∧ _ ≤ budget ∧ _ ≤ budget ∧ _ ≤ budget ∧ _ ≤ budget ∧ _ ≤ budget ∧ _ ≤ budget
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

omit [Fintype A] [Fintype Caller] [Fintype S] in
theorem precisionBudget_le (a k J Q : ℕ) :
    (precisionBudget (schedulerAllowance a k J Q)).total ≤
      7*schedulerCoefficient a k*(J+Q+1)^(k+1) := by
  rw [precisionBudget_total, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (schedulerAllowance_le a k J Q)

/-- Supply the scheduler prefix of the existing row-machine premise.
The continuation is stated at the literal returned scheduler bank. -/
theorem rowRuns_after_precision
    (w : List Bool) (H : ℕ) (classify : (M).Cfg → Phase)
    (represents : {i : ℕ} → Prefix net i → (M).Cfg → Prop)
    (restBudget : Counts)
    (sourceShape : ∀ i, i < windowLength w H → ∀ (prev : Prefix net i) src,
      represents prev src → ∃ (host : S) (ambient : Ports A → List Symbol),
        src = atRow PortsOf Seed host ambient 0 (w.length+i+3) cfg.a i)
    (rest : ∀ i, i < windowLength w H → ∀ (prev : Prefix net i)
      (after : Prefix net (i+1)) (host : S) (ambient : Ports A → List Symbol),
      step cfg w prev = some after →
      represents prev (atRow PortsOf Seed host ambient 0 (w.length+i+3) cfg.a i) →
      let mid := readyBank PortsOf (rowLabel (Installed.resume ready)) host ambient (w.length+i+3)
        cfg.a i (J5.rowPrecision cfg.a cfg.k0 w.length (i+1))
      ∃ dst m, Runs (M).step mid dst m ∧ represents after dst ∧
        (tally (phaseAt (M).step classify mid) m).Fits restBudget) :
    ∀ i, i < windowLength w H → ∀ (prev : Prefix net i) (after : Prefix net (i+1)) src,
      step cfg w prev = some after → represents prev src →
      ∃ dst t, Runs (M).step src dst t ∧ represents after dst ∧
        (tally (phaseAt (M).step classify src) t).Fits
          ((precisionBudget (schedulerAllowance cfg.a cfg.k0 (windowLength w H) (Q cfg w H))).plus
            restBudget) := by
  intro i hi prev after src spec represented
  obtain ⟨host,ambient,rfl⟩ := sourceShape i hi prev src represented
  obtain ⟨n,clock,scheduleRun⟩ := precisionOnWindow cfg PortsOf event out first initial caches order
    ready callerCode host ambient w H i hi
  obtain ⟨dst,m,suffix,returned,cost⟩ := rest i hi prev after host ambient spec represented
  exact ⟨dst,n+m,thenRun (M).step scheduleRun suffix,returned,
    tally_then_fits (M).step classify scheduleRun (tally_fits_precisionBudget _ _ _ clock) cost⟩

end Window
end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

namespace CoconutDecember.PEJ5WindowMachineTime.FixedWindow
open Turing MachineCost
open EntryMachine (Ports Labels Config tapeContents reverseInstruction)
open RowPrecisionMachine (payloadPorts atRow setupInstruction thenRun)

section
variable {A L S : Type} [DecidableEq A] [Fintype A] [Fintype L] [Fintype S]
    (event out : A) (first : L) (initial : S) (caches : List A) (order : List (Ports A))
    (body : L → EntryMachine.Stmt A (Control L) S)
local notation "M" => machine event out first initial caches order body

/-- A measured path from the raw input may go through additional installed
preparation code before row zero. Only the state reached by that path must
represent the window start. The exact preparation time is charged once. -/
theorem windowMachine_from_entry {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (valid : cfg.Valid) (w : List Bool) (H : ℕ)
    (cover : ∀ k, k ∈ order) (classify : (M).Cfg → Phase)
    (represents : {i : ℕ} → Prefix net i → (M).Cfg → Prop)
    (rowBudget : Counts) (cleanupBudget : ℕ) (entry : (M).Cfg) (entryTicks : ℕ)
    (entryRun : Runs (M).step (initList M (windowInput w H)) entry entryTicks)
    (entryRep : represents (start (net := net)) entry)
    (rowRuns : ∀ i < windowLength w H, ∀ (before : Prefix net i) (after : Prefix net (i+1)) src,
      step cfg w before = some after → represents before src →
      ∃ dst ticks, Runs (M).step src dst ticks ∧ represents after dst ∧
        (tally (phaseAt (M).step classify src) ticks).Fits rowBudget)
    (returnRep : ∀ (result : Prefix net (windowLength w H)) src, represents result src →
      src.l = some (exitLabel result.accepted) ∧ FixedExit.liveCells (K := Ports A) src.stk ≤ cleanupBudget) :
    Nonempty (TM2OutputsInTime M (windowInput w H) (some [some (finiteWindowHit cfg w H)])
      (entryTicks + windowLength w H*rowBudget.total + cleanupBudget + 1)) := by
  obtain ⟨result,src,t,computed,represented,rows,rowBound⟩ :=
    runWindow_bitTime_le cfg w H (M).step classify represents rowBudget valid entry entryRep rowRuns
  obtain ⟨exitPC,bound⟩ := returnRep result src represented
  have finished := windowMachine_finish event out first initial caches order body cover result.accepted src exitPC
  have hit : finiteWindowHit cfg w H = result.accepted := by simp [finiteWindowHit,computed]
  rw [hit]
  refine ⟨⟨⟨entryTicks+t+(FixedExit.liveCells (K := Ports A) src.stk+1), ?_⟩,?_⟩⟩
  · exact thenRun (M).step (thenRun (M).step entryRun rows) finished
  · change entryTicks+t+(FixedExit.liveCells (K := Ports A) src.stk+1) ≤ _
    omega

/-- Apply the literal parser, input-length conversion and row-zero precision
setup before the first row simulation, and use the fixed clearing exit after
the returned final row. -/
theorem windowMachine_time_from_first_atRow {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (valid : cfg.Valid) (w : List Bool) (H : ℕ)
    (slots : Fin 7 ↪ A) (back setup next : L) (free : ∀ i, bootPayload event caches (slots i) = [])
    (scanCode : body first = reverseInstruction (.inl .word) (.inl .temporary) (rowLabel first) (rowLabel back))
    (restoreCode : body back = LengthMachine.restoreCount (.inl .word) (.inl .temporary) (.inr (slots 1))
      (rowLabel back) (rowLabel setup))
    (setupCode : body setup = setupInstruction (.inr (slots 1)) (.inr (slots 4)) cfg.a (rowLabel next))
    (cover : ∀ k, k ∈ order) (classify : (M).Cfg → Phase)
    (represents : {i : ℕ} → Prefix net i → (M).Cfg → Prop)
    (rowBudget : Counts) (cleanupBudget : ℕ)
    (entryRep : represents (start (net := net))
      (atRow (payloadPorts slots) (rowLabel next) initial
        (tapeContents [] [] (w.map some) (H.bits.map some) (bootPayload event caches)) 0 (w.length+3) cfg.a 0))
    (rowRuns : ∀ i < windowLength w H, ∀ (before : Prefix net i) (after : Prefix net (i+1)) src,
      step cfg w before = some after → represents before src →
      ∃ dst ticks, Runs (M).step src dst ticks ∧ represents after dst ∧
        (tally (phaseAt (M).step classify src) ticks).Fits rowBudget)
    (returnRep : ∀ (result : Prefix net (windowLength w H)) src, represents result src →
      src.l = some (exitLabel result.accepted) ∧ FixedExit.liveCells (K := Ports A) src.stk ≤ cleanupBudget) :
    Nonempty (TM2OutputsInTime M (windowInput w H) (some [some (finiteWindowHit cfg w H)])
      ((inputTicks w H+2*w.length+3) + windowLength w H*rowBudget.total + cleanupBudget + 1)) := by
  have boot := RowPrecisionMachine.windowMachine_first_atRow event out first initial caches order body
    slots back setup next cfg.a free scanCode restoreCode setupCode w H
  exact windowMachine_from_entry event out first initial caches order body cfg valid w H cover classify
    represents rowBudget cleanupBudget _ _ boot entryRep rowRuns returnRep
end

/-- Exact entry time of the precision-prepared machine is linear in J
for both empty and nonempty prompts. -/
theorem precisionEntryTicks_le (w : List Bool) (H : ℕ) :
    inputTicks w H+2*w.length+3 ≤ 4*windowLength w H := by
  have h := inputTicks_le w H
  unfold windowLength eosRow at *
  omega

/-- Lift a concrete prepared-entry time receipt using window-uniform row
and exit caps. A constant precision exponent is covered by taking max 1 k. -/
theorem precisionEntry_polynomial {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (w : List Bool) (H row clean C e : ℕ)
    (hrow : row ≤ C*(windowLength w H+Q cfg w H+1)^e)
    (hclean : clean ≤ C*(windowLength w H+Q cfg w H+1)^e) :
    (inputTicks w H+2*w.length+3) + windowLength w H*row + clean + 1 ≤
      (2*C+5)*(1+cfg.a*2^(max 1 cfg.k0))^e * (windowLength w H+1)^(1+max 1 cfg.k0*e) := by
  let J := windowLength w H
  let q := Q cfg w H
  let p := (J+q+1)^e
  have jpos : 1 ≤ J := by dsimp [J,windowLength,eosRow]; omega
  have ppos : 1 ≤ p := pow_pos (by omega : 0 < J+q+1) e
  have hr : J*row ≤ J*(C*p) := Nat.mul_le_mul_left _ hrow
  have hc : clean ≤ J*(C*p) :=
    hclean.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (C*p) jpos)
  have init := precisionEntryTicks_le w H
  change inputTicks w H+2*w.length+3 ≤ 4*J at init
  have extra : 5*J ≤ (5*J)*p := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (5*J) ppos
  have all : (inputTicks w H+2*w.length+3)+J*row+clean+1 ≤ J*((2*C+5)*p) := by
    rw [show J*((2*C+5)*p) = J*(C*p) + J*(C*p) + (5*J)*p by ring]
    omega
  have qcap : q ≤ cfg.a*(2*J+2)^(max 1 cfg.k0) :=
    (Q_le cfg w H).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right 1 cfg.k0)))
  exact all.trans (fixed_majorant cfg.a (max 1 cfg.k0) J q (2*C+5) e (le_max_left _ _) qcap)

/-- Change just the time allowance of the prepared machine's actual
finite-window output receipt, retaining its input, output, and run witness. -/
theorem precisionEntry_polynomial_time {A L S : Type} [DecidableEq A] [Fintype A] [Fintype L] [Fintype S]
    {event out : A} {first : L} {initial : S} {caches : List A} {order : List (Ports A)}
    {body : L → EntryMachine.Stmt A (Control L) S} {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (w : List Bool) (H row clean C e : ℕ)
    (hrow : row ≤ C*(windowLength w H+Q cfg w H+1)^e)
    (hclean : clean ≤ C*(windowLength w H+Q cfg w H+1)^e) :
    let M := machine event out first initial caches order body
    Nonempty (TM2OutputsInTime M (windowInput w H) (some [some (finiteWindowHit cfg w H)])
        ((inputTicks w H+2*w.length+3) + windowLength w H*row + clean + 1)) →
      Nonempty (TM2OutputsInTime M (windowInput w H) (some [some (finiteWindowHit cfg w H)])
        ((2*C+5)*(1+cfg.a*2^(max 1 cfg.k0))^e * (windowLength w H+1)^(1+max 1 cfg.k0*e))) := by
  dsimp only
  rintro ⟨run⟩
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans (precisionEntry_polynomial cfg w H row clean C e hrow hclean)⟩⟩

#print axioms windowMachine_from_entry
#print axioms windowMachine_time_from_first_atRow
#print axioms precisionEntryTicks_le
#print axioms precisionEntry_polynomial
#print axioms precisionEntry_polynomial_time
end CoconutDecember.PEJ5WindowMachineTime.FixedWindow

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

open Turing TM2 MachineCost EntryMachine
open FixedWindow (Control rowLabel bootPayload inputTicks)

section Window

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {A Caller S : Type} [DecidableEq A] [Fintype A] [Fintype Caller] [Fintype S]
    (cfg : Recognizer net) (slots : Fin 7 ↪ A) (event out : A)
    (first : Installed.PC cfg.k0 Caller) (initial : S) (caches : List A) (order : List (Ports A))
    (ready : Caller)
    (callerCode : Caller → EntryMachine.Stmt A (Control (Installed.PC cfg.k0 Caller)) S)

local notation "PortsOf" => payloadPorts slots
local notation "Body" => Installed.codeAt cfg.k0 PortsOf ready callerCode
local notation "M" => FixedWindow.machine event out first initial caches order Body
local notation "Seed" => rowLabel (Installed.control 0)

/-- Polynomial window time with the raw-input startup and the per-row
precision computation on the fixed machine. The remaining simulation begins
at the actual continuation label carrying the two computed binary words. -/
theorem windowMachine_poly_after_precision
    (valid : cfg.Valid) (w : List Bool) (H : ℕ)
    (back setup : Installed.PC cfg.k0 Caller)
    (free : ∀ j, bootPayload event caches (slots j) = [])
    (scanCode : Body first = reverseInstruction (.inl .word) (.inl .temporary) (rowLabel first) (rowLabel back))
    (restoreCode : Body back = LengthMachine.restoreCount (.inl .word) (.inl .temporary) (.inr (slots 1))
      (rowLabel back) (rowLabel setup))
    (setupCode : Body setup = setupInstruction (.inr (slots 1)) (.inr (slots 4)) cfg.a Seed)
    (cover : ∀ k, k ∈ order) (classify : (M).Cfg → Phase)
    (represents : {i : ℕ} → Prefix net i → (M).Cfg → Prop)
    (restBudget : Counts) (cleanupBudget C e : ℕ) (degree : cfg.k0+1 ≤ e)
    (entryRep : represents (start (net := net)) (atRow PortsOf Seed initial
      (tapeContents [] [] (w.map some) (H.bits.map some) (bootPayload event caches)) 0 (w.length+3) cfg.a 0))
    (sourceShape : ∀ i, i < windowLength w H → ∀ (prev : Prefix net i) src,
      represents prev src → ∃ (host : S) (ambient : Ports A → List Symbol),
        src = atRow PortsOf Seed host ambient 0 (w.length+i+3) cfg.a i)
    (rest : ∀ i, i < windowLength w H → ∀ (prev : Prefix net i)
      (after : Prefix net (i+1)) (host : S) (ambient : Ports A → List Symbol),
      step cfg w prev = some after →
      represents prev (atRow PortsOf Seed host ambient 0 (w.length+i+3) cfg.a i) →
      let mid := readyBank PortsOf (rowLabel (Installed.resume ready)) host ambient (w.length+i+3)
        cfg.a i (J5.rowPrecision cfg.a cfg.k0 w.length (i+1))
      ∃ dst m, Runs (M).step mid dst m ∧ represents after dst ∧
        (tally (phaseAt (M).step classify mid) m).Fits restBudget)
    (returnRep : ∀ (result : Prefix net (windowLength w H)) src, represents result src →
      src.l = some (FixedWindow.exitLabel result.accepted) ∧
        FixedExit.liveCells (K := Ports A) src.stk ≤ cleanupBudget)
    (restCap : restBudget.total ≤ C*(windowLength w H+Q cfg w H+1)^e)
    (cleanupCap : cleanupBudget ≤ C*(windowLength w H+Q cfg w H+1)^e) :
    let total := 7*schedulerCoefficient cfg.a cfg.k0+C
    Nonempty (TM2OutputsInTime M (windowInput w H) (some [some (finiteWindowHit cfg w H)])
      ((2*total+5)*(1+cfg.a*2^(max 1 cfg.k0))^e *
        (windowLength w H+1)^(1+max 1 cfg.k0*e))) := by
  dsimp only
  let J := windowLength w H
  let prec := Q cfg w H
  let base := J+prec+1
  let own := 7*schedulerCoefficient cfg.a cfg.k0
  let budget := (precisionBudget (schedulerAllowance cfg.a cfg.k0 J prec)).plus restBudget
  have rows := rowRuns_after_precision cfg slots event out first initial caches order
    ready callerCode w H classify represents restBudget sourceShape rest
  have actual := FixedWindow.windowMachine_time_from_first_atRow event out first initial caches order
    Body cfg valid w H slots back setup (Installed.control 0) free scanCode restoreCode setupCode
    cover classify represents budget cleanupBudget entryRep rows returnRep
  have growth : base^(cfg.k0+1) ≤ base^e :=
    Nat.pow_le_pow_right (by dsimp [base]; omega) degree
  have two : budget.total ≤ (own+C)*base^e := by
    dsimp only [budget]
    rw [Counts.total_plus, Nat.add_mul]
    exact Nat.add_le_add ((precisionBudget_le cfg.a cfg.k0 J prec).trans
      (Nat.mul_le_mul_left own growth)) restCap
  have clean : cleanupBudget ≤ (own+C)*base^e := cleanupCap.trans
    (Nat.mul_le_mul_right _ (by omega))
  exact FixedWindow.precisionEntry_polynomial_time cfg w H budget.total cleanupBudget (own+C) e
    two clean actual

end Window
end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

namespace CoconutDecember.PEJ5WindowMachineTime.SchedulerFrames

open Turing TM2 MachineCost StoredFrames
open EntryMachine (Ports Labels Symbol transferConfig transferStacks)
open Function (update)

/-- Copy an operand for a consuming subroutine. The original operand,
temporary stack and all other banks are restored. -/
theorem copy_cells {A L S : Type} [DecidableEq A]
    (source scratch target : Ports A) (ss : source ≠ scratch)
    (st : source ≠ target) (tt : scratch ≠ target) (entry replay done : Labels L)
    (table : Labels L → EntryMachine.Stmt A L S)
    (drainCode : table entry = EntryMachine.reverseInstruction source scratch entry replay)
    (replayCode : table replay = FeedbackCopy.replay source scratch target replay done)
    (host : S) (bank : Ports A → List Symbol) (empty : bank scratch = []) :
    Runs (TM2.step table) ⟨some entry,(none,host),bank⟩
      ⟨some done,(none,host),update bank target (bank source ++ bank target)⟩
      (2*(bank source).length+2) := by
  let cells := bank source
  let suffix := bank target
  have before : transferConfig source scratch entry host bank cells [] = ⟨some entry,(none,host),bank⟩ := by
    unfold transferConfig transferStacks
    change TM2.Cfg.mk _ _ (update (update bank source (bank source)) scratch []) = _
    rw [Function.update_eq_self, ← empty, Function.update_eq_self]
  have transfer := EntryMachine.reverseRuns table source scratch entry replay ss drainCode
    host bank cells []
  rw [before, List.append_nil] at transfer
  have replayStage := FeedbackCopy.replay_exact source scratch target ss st tt table bank host
    replay done replayCode cells.reverse [] suffix
  have middle : transferConfig source scratch replay host bank [] cells.reverse =
      atField source scratch target bank replay host [] cells.reverse suffix := by
    unfold transferConfig transferStacks atField tapes
    congr 1
    funext p
    by_cases h : p = target <;> simp_all [suffix, Function.update_apply, st.symm, tt.symm]
  rw [← middle] at replayStage
  have after : atField source scratch target bank done host cells []
        (cells++suffix) =
      (⟨some done,(none,host),update bank target (cells++suffix)⟩ :
        EntryMachine.Config A L S) := by
    unfold atField tapes
    change TM2.Cfg.mk _ _ (update (update (update bank source (bank source)) scratch [])
      target (cells++suffix)) = _
    rw [Function.update_eq_self, ← empty, Function.update_eq_self]
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, after] at replayStage
  have whole := RowPrecisionMachine.thenRun (TM2.step table) transfer replayStage
  change Runs (TM2.step table) _ _ (2*cells.length+2)
  convert whole using 1
  omega

end CoconutDecember.PEJ5WindowMachineTime.SchedulerFrames

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine.BirthGuard

open Turing TM2 MachineCost
open EntryMachine (Ports Labels Symbol transferConfig transferStacks)
open FeedbackSchedule (markers)
open PEJ3WeightEncode (encode)
open Function (update)

def seed {A L S : Type} (source : Ports A) (g : ℕ) (gate : Labels L) : EntryMachine.Stmt A L S :=
  pushMarks source g (.goto (fun _ => gate))

/-- The fixed-model guard is compiled into one push statement. The
carry machine starts from the scheduler's actual q word on port 5. -/
theorem fromReady {A L S : Type} [DecidableEq A] (ports : Fin 7 ↪ Ports A)
    (entry gate scan rewind done : Labels L) (table : Labels L → EntryMachine.Stmt A L S)
    (g : ℕ) (seedCode : table entry = seed (ports 0) g gate)
    (gateCode : table gate = UnaryToBinary.gateInstruction (ports 0) scan done)
    (scanCode : table scan = BinaryRegister.scanInstruction (ports 5) (ports 2) scan rewind)
    (rewindCode : table rewind = EntryMachine.reverseInstruction (ports 2) (ports 5) rewind gate)
    (host : S) (ambient : Ports A → List Symbol) (b a i q : ℕ) :
    ∃ t, Runs (TM2.step table) (readyBank ports entry host ambient b a i q)
      (readyBank ports done host ambient b a i (q+g)) t ∧
      t + 2*(encode (q+g)).count true = 5*g+2 + 2*(encode q).count true := by
  let src := ports 0
  let dst := ports 5
  let tmp := ports 2
  have sd : src ≠ dst := fun h => (by decide : (0 : Fin 7) ≠ 5) (ports.injective h)
  have st : src ≠ tmp := fun h => (by decide : (0 : Fin 7) ≠ 2) (ports.injective h)
  have dt : dst ≠ tmp := fun h => (by decide : (5 : Fin 7) ≠ 2) (ports.injective h)
  let bank := (atRow ports entry host ambient 0 b a i).stk
  have hs : bank src = [] := by simp [bank, src, atRow, UnaryProduct.config,
    StoredFrames.atField, StoredFrames.tapes, markers]
  have ht : bank tmp = [] := by simp [bank, tmp, atRow, UnaryProduct.config,
    StoredFrames.atField, StoredFrames.tapes, markers]
  have shape (pc : Labels L) (v : ℕ) :
      UnaryToBinary.config src dst tmp pc host bank 0 v = readyBank ports pc host ambient b a i v := by
    change TM2.Cfg.mk (some pc) (none,host)
      (update (update (update bank src []) dst ((encode v).map some)) tmp []) =
        TM2.Cfg.mk (some pc) (none,host) (update bank dst ((encode v).map some))
    congr 1
    funext p
    by_cases h : p = src <;> by_cases j : p = tmp <;>
      simp_all [Function.update_apply, Ne.symm dt]
  have first : Runs (TM2.step table)
      (UnaryToBinary.config src dst tmp entry host bank 0 q)
      (UnaryToBinary.config src dst tmp gate host bank g q) 1 := by
    simp only [Runs, Function.iterate_one, Option.bind_some, UnaryToBinary.config, transferConfig,
      transferStacks, TM2.step, seedCode, seed, pushMarks_eval, stepAux]
    apply congrArg some
    congr 1
    funext p
    by_cases h : p = src <;> simp_all [src, dst, tmp, Function.update_apply, markers]
  obtain ⟨time, run, balance⟩ := UnaryToBinary.accumulate src dst tmp gate scan rewind done table
    sd st dt gateCode scanCode rewindCode host bank g q
  have path := thenRun _ first run
  rw [shape, shape] at path
  exact ⟨1+time, path, by omega⟩

/-- The two actual plan outputs factor through one fixed guard and a
fixed rational scale at every NoPE row. -/
theorem layerPlan_noPE {d D : ℕ} (net : Fin D → I4.LayerWeights d) (R : Fin D → ℚ)
    (j : Fin D) (eps : ℚ) (a k len dmax n : ℕ) :
    let C := I4.modelEvalConstant net eps R
    let M := I4.modelFactors net eps R
    let q := J5.rowPrecision a k len (n+1)
    PEJ5FramedRowAndCache.layerPlan net R j eps false a k len dmax n =
      (q+J5.noPEGuard dmax C M, ((1 / C / M j) / (2:ℚ)^q)) := by
  simp [PEJ5FramedRowAndCache.layerPlan, I10.headWritePlan, J5.noPEStorageBits,
    J5.noPEBudget, J5.rowUnit, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

abbrev After (Caller : Type) := Fin 4 ⊕ Caller

def pc {k : ℕ} {C : Type} (c : After C) : Labels (FixedWindow.Control (Installed.PC k (After C))) :=
  FixedWindow.rowLabel (Installed.resume c)

/-- Four continuation labels of the same precision machine seed, count,
and carry into its binary output. Other labels belong to the caller. -/
def afterCode {A C S : Type} (k : ℕ) (ports : Fin 7 ↪ Ports A) (g : ℕ) (ready : C)
    (caller : C → EntryMachine.Stmt A (FixedWindow.Control (Installed.PC k (After C))) S) :
    After C → EntryMachine.Stmt A (FixedWindow.Control (Installed.PC k (After C))) S
  | .inl 0 => seed (ports 0) g (pc (.inl 1))
  | .inl 1 => UnaryToBinary.gateInstruction (ports 0) (pc (.inl 2)) (pc (.inr ready))
  | .inl 2 => BinaryRegister.scanInstruction (ports 5) (ports 2) (pc (.inl 2)) (pc (.inl 3))
  | .inl 3 => EntryMachine.reverseInstruction (ports 2) (ports 5) (pc (.inl 3)) (pc (.inl 1))
  | .inr c => caller c

/-- Both segments share the same finite table. The returned word is the
actual birth grid selected by the framed layer at this row. -/
theorem fixedWindow_birthGrid {A C S : Type} [DecidableEq A] [Fintype A] [Fintype C] [Fintype S]
    {d D : ℕ} (net : Fin D → I4.LayerWeights d) (R : Fin D → ℚ) (j : Fin D) (eps : ℚ)
    (a k len dmax n : ℕ) (ports : Fin 7 ↪ Ports A) (ready : C)
    (caller : C → EntryMachine.Stmt A (FixedWindow.Control (Installed.PC k (After C))) S)
    (event out : A) (first : Installed.PC k (After C)) (initial : S) (caches : List A)
    (order : List (Ports A)) (host : S) (ambient : Ports A → List Symbol) :
    let g := J5.noPEGuard dmax (I4.modelEvalConstant net eps R) (I4.modelFactors net eps R)
    let b := len + (n+1) + 2
    let q := J5.rowPrecision a k len (n+1)
    let bits := (PEJ5FramedRowAndCache.layerPlan net R j eps false a k len dmax n).1
    let code := Installed.codeAt k ports (.inl 0) (afterCode k ports g ready caller)
    let m := FixedWindow.machine event out first initial caches order code
    ∃ u v, u ≤ 1 + powerTicks b k + mulTicks (b^k) a + (5*q+1) ∧
      v + 2*(encode bits).count true = 5*g+2+2*(encode q).count true ∧
      v ≤ 5*g+2+2*(encode q).length ∧
      Runs m.step (atRow ports (FixedWindow.rowLabel (Installed.control 0)) host ambient 0 b a n)
        (readyBank ports (pc (.inr ready)) host ambient b a n bits) (u+v) := by
  dsimp only
  let g := J5.noPEGuard dmax (I4.modelEvalConstant net eps R) (I4.modelFactors net eps R)
  let b := len + (n+1) + 2
  let q := J5.rowPrecision a k len (n+1)
  let code := Installed.codeAt k ports (.inl 0) (afterCode k ports g ready caller)
  let table := EntryMachine.program FixedWindow.setup (FixedWindow.answer false)
    (FixedWindow.instruction event out first initial caches order code)
  obtain ⟨u, bound, power⟩ := Installed.execute_installed k ports (.inl 0)
    (afterCode k ports g ready caller) table (fun _ => rfl) host ambient b a n
  obtain ⟨v, guardRun, clock⟩ := fromReady ports (pc (.inl 0)) (pc (.inl 1)) (pc (.inl 2))
    (pc (.inl 3)) (pc (.inr ready)) table g rfl rfl rfl rfl host ambient b a n q
  have count : (encode q).count true ≤ (encode q).length := List.count_le_length
  refine ⟨u, v, bound, clock, ?_, thenRun _ power guardRun⟩
  change v ≤ 5*g+2+2*(encode q).length
  omega

#print axioms fromReady
#print axioms layerPlan_noPE
#print axioms fixedWindow_birthGrid
end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine.BirthGuard

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine.BirthGuard

open Turing TM2 MachineCost
open EntryMachine (Ports Labels Symbol transferConfig transferStacks)
open FeedbackSchedule (markers)
open PEJ3WeightEncode (encode)
open Function (update)

/-- Increment an independently loaded copy of q. The destination is the only
changed stack in the returned workspace, so the original q can feed the
tolerance denominator after the birth grid has been computed. -/
theorem addLoaded {A L S : Type} [DecidableEq A] (src dst tmp : Ports A)
    (sd : src ≠ dst) (st : src ≠ tmp) (dt : dst ≠ tmp)
    (entry gate scan rewind done : Labels L) (table : Labels L → EntryMachine.Stmt A L S)
    (g : ℕ) (seedCode : table entry = seed src g gate)
    (gateCode : table gate = UnaryToBinary.gateInstruction src scan done)
    (scanCode : table scan = BinaryRegister.scanInstruction dst tmp scan rewind)
    (rewindCode : table rewind = EntryMachine.reverseInstruction tmp dst rewind gate)
    (host : S) (bank : Ports A → List Symbol) (q : ℕ)
    (hs : bank src = []) (ht : bank tmp = []) (hd : bank dst = (encode q).map some) :
    ∃ v, Runs (TM2.step table) ⟨some entry, (none,host), bank⟩
      ⟨some done, (none,host), update bank dst ((encode (q+g)).map some)⟩ v ∧
      v + 2*(encode (q+g)).count true = 5*g+2+2*(encode q).count true ∧
      v ≤ 5*g+2+2*(encode q).length := by
  have shape (pc : Labels L) (n : ℕ) :
      UnaryToBinary.config src dst tmp pc host bank 0 n =
        ⟨some pc, (none,host), update bank dst ((encode n).map some)⟩ := by
    unfold UnaryToBinary.config transferConfig transferStacks
    congr 1
    funext p
    by_cases h : p = src <;> by_cases j : p = tmp <;> simp_all [Function.update_apply, Ne.symm dt]
  have first : Runs (TM2.step table)
      (UnaryToBinary.config src dst tmp entry host bank 0 q)
      (UnaryToBinary.config src dst tmp gate host bank g q) 1 := by
    simp only [Runs, Function.iterate_one, Option.bind_some, UnaryToBinary.config, transferConfig,
      transferStacks, TM2.step, seedCode, seed, pushMarks_eval, stepAux]
    apply congrArg some
    congr 1
    funext p
    by_cases h : p = src <;> simp_all [Function.update_apply, markers]
  obtain ⟨t, body, balance⟩ := UnaryToBinary.accumulate src dst tmp gate scan rewind done table
    sd st dt gateCode scanCode rewindCode host bank g q
  have run := thenRun _ first body
  rw [shape, shape, ←hd, Function.update_eq_self] at run
  have width : (encode q).count true ≤ (encode q).length := List.count_le_length
  exact ⟨1+t, run, by omega, by omega⟩

#print axioms addLoaded
end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine.BirthGuard

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine.BirthGuard

open Turing TM2 MachineCost
open EntryMachine (Ports Labels Symbol)
open PEJ3WeightEncode (encode)
open Function (update)

/-- A head's birth grid is computed on a copy. The scheduler's original
precision word remains available for another head or the tolerance plan. -/
theorem fromReady_copy {A L S : Type} [DecidableEq A] (ports : Fin 7 ↪ Ports A) (target : Ports A)
    (separate : target ≠ ports 5) (factor : target ≠ ports 0) (scratch : target ≠ ports 2)
    (entry replay seedAt gate scan rewind done : Labels L)
    (table : Labels L → EntryMachine.Stmt A L S) (g : ℕ)
    (copyCode : table entry = EntryMachine.reverseInstruction (ports 5) (ports 2) entry replay)
    (replayCode : table replay = FeedbackCopy.replay (ports 5) (ports 2) target replay seedAt)
    (seedCode : table seedAt = seed (ports 0) g gate)
    (gateCode : table gate = UnaryToBinary.gateInstruction (ports 0) scan done)
    (scanCode : table scan = BinaryRegister.scanInstruction target (ports 2) scan rewind)
    (rewindCode : table rewind = EntryMachine.reverseInstruction (ports 2) target rewind gate)
    (host : S) (ambient : Ports A → List Symbol) (b a i q : ℕ)
    (vacant : (readyBank ports entry host ambient b a i q).stk target = []) :
    let input := readyBank ports entry host ambient b a i q
    ∃ t ≤ 5*g+4*(encode q).length+4, Runs (TM2.step table) input
      ⟨some done,(none,host),update input.stk target ((encode (q+g)).map some)⟩ t := by
  let input := readyBank ports entry host ambient b a i q
  let bank := input.stk
  let word := (encode q).map some
  let copied := update bank target word
  have ne (i j : Fin 7) (h : i ≠ j) : ports i ≠ ports j := fun e => h (ports.injective e)
  have hq : bank (ports 5) = word := (readyBank_words ports entry host ambient b a i q).2
  have ht : bank (ports 2) = [] := by
    simp [bank,input,readyBank,atRow,UnaryProduct.config,StoredFrames.atField,StoredFrames.tapes,
      FeedbackSchedule.markers]
  have h0 : bank (ports 0) = [] := by
    simp [bank,input,readyBank,atRow,UnaryProduct.config,StoredFrames.atField,StoredFrames.tapes,
      FeedbackSchedule.markers]
  have wrote := SchedulerFrames.copy_cells (ports 5) (ports 2) target (ne 5 2 (by decide))
    separate.symm scratch.symm entry replay seedAt table copyCode replayCode host bank ht
  have blank : bank target = [] := vacant
  rw [hq, blank, List.append_nil, show word.length = (encode q).length by simp [word]] at wrote
  obtain ⟨n,hadd,_,clock⟩ := addLoaded (ports 0) target (ports 2)
    factor.symm (ne 0 2 (by decide)) scratch seedAt gate scan rewind done table g seedCode gateCode
    scanCode rewindCode host copied q (by simpa [copied,factor.symm] using h0)
    (by simpa [copied,scratch.symm] using ht) (by simp [copied,word])
  simp only [copied, Function.update_idem] at hadd
  exact ⟨_,by omega,thenRun _ wrote hadd⟩

end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine.BirthGuard

namespace CoconutDecember.PEJ5WindowMachineTime.NoPEBudgetMachine

open Turing
open MachineCost (Runs)
open EntryMachine (Ports Labels Symbol Stmt transferConfig transferStacks)
open FeedbackSchedule (markers)
open PEJ3FramedHeadBitTime.Precision (shift shift_value)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ5FramedRowAndCache (fractionOf fractionOf_value fractionOf_positive)

variable {A L S : Type}

/-- Each unary marker prepends a low zero to the existing denominator.
An empty marker stack returns; any nonmarker payload halts the routine. -/
def instruction (counter den : Ports A) (loop done : Labels L) : Stmt A L S :=
  .pop counter (fun v x => (x,v.2))
    (.branch (fun v => v.1.isNone)
      (.load (fun v => (none,v.2)) (.goto (fun _ => done)))
      (.branch (fun v => v.1 == some (some true))
        (.push den (fun _ => some false) (.load (fun v => (none,v.2)) (.goto (fun _ => loop))))
        .halt))

section Host
variable [DecidableEq A] (counter den : Ports A) (loop done : Labels L)
    (table : Labels L → Stmt A L S) (apart : counter ≠ den)
    (code : table loop = instruction counter den loop done)
include apart code

theorem shift_exact (host : S) (ambient : Ports A → List Symbol) (q : Nat) (bits : List Bool) :
    Runs (TM2.step table) (transferConfig counter den loop host ambient (markers q) (bits.map some))
      (transferConfig counter den done host ambient [] ((shift q bits).map some)) (q+1) := by
  induction q generalizing bits with
  | zero =>
    simp [Runs, markers, shift, transferConfig, transferStacks, code, instruction, apart,
      Function.update_comm apart.symm]
  | succ q ih =>
    have first : TM2.step table (transferConfig counter den loop host ambient (markers (q+1))
        (bits.map some)) = some (transferConfig counter den loop host ambient (markers q)
          ((false::bits).map some)) := by
      simp [markers, List.replicate_succ, transferConfig, transferStacks, code, instruction,
        apart, Function.update_comm apart.symm]
    have rest := ih (false::bits)
    have shiftNext : shift q (false::bits) = shift (q+1) bits := by
      simp [shift, List.replicate_succ', List.append_assoc]
    rw [shiftNext] at rest
    unfold Runs at rest ⊢
    rw [Function.iterate_succ_apply]
    simp only [Option.bind_some, first]
    exact rest

theorem shift_loaded (host : S) (ambient : Ports A → List Symbol) (q : Nat) (bits : List Bool)
    (count : ambient counter = markers q) (raw : ambient den = bits.map some) :
    Runs (TM2.step table) ⟨some loop,(none,host),ambient⟩
      ⟨some done,(none,host),Function.update (Function.update ambient counter []) den
        ((shift q bits).map some)⟩ (q+1) := by
  have r := shift_exact counter den loop done table apart code host ambient q bits
  have initial : transferStacks counter den ambient (markers q) (bits.map some) = ambient := by
    rw [transferStacks, ← count, Function.update_eq_self, ← raw, Function.update_eq_self]
  unfold transferConfig at r
  rw [initial] at r
  exact r
end Host

/-- The numerator word is already present and can stay on its own stack. -/
def dyadicWord (q : Nat) (word : RationalWord) : RationalWord :=
  {word with denominator := shift q word.denominator}

theorem dyadic_value (q : Nat) (word : RationalWord) :
    (dyadicWord q word).getValue = word.getValue / (2 : ℚ)^q := by
  simp only [dyadicWord, RationalWord.getValue, shift_value, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, div_div]

theorem fixed_value (q : Nat) (C M : ℚ) :
    (dyadicWord q (fractionOf (1/C/M))).getValue = J5.noPEBudget q C M := by
  rw [dyadic_value, fractionOf_value]
  simp [J5.noPEBudget, J5.rowUnit, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The canonical fixed coefficient supplies a positive denominator.
The shifted record denotes the NoPE row budget and shares its numerator
with the preloaded coefficient, without a reduction to lowest terms. -/
theorem budget_loaded [DecidableEq A] (counter den : Ports A) (loop done : Labels L)
    (table : Labels L → Stmt A L S) (apart : counter ≠ den)
    (code : table loop = instruction counter den loop done)
    (host : S) (ambient : Ports A → List Symbol) (q : Nat) (C M : ℚ)
    (count : ambient counter = markers q)
    (raw : ambient den = (fractionOf (1/C/M)).denominator.map some) :
    let original := fractionOf (1/C/M)
    let result := dyadicWord q original
    Runs (TM2.step table) ⟨some loop,(none,host),ambient⟩
      ⟨some done,(none,host),Function.update (Function.update ambient counter []) den
        (result.denominator.map some)⟩ (q+1) ∧
    result.numerator = original.numerator ∧ 0 < value result.denominator ∧
    result.getValue = J5.noPEBudget q C M := by
  dsimp only
  refine ⟨shift_loaded counter den loop done table apart code host ambient q _ count raw,
    rfl, ?_, fixed_value q C M⟩
  rw [dyadicWord, shift_value]
  exact Nat.mul_pos (fractionOf_positive _) (pow_pos (by decide) _)

end CoconutDecember.PEJ5WindowMachineTime.NoPEBudgetMachine

namespace CoconutDecember.PEJ5WindowMachineTime.NoPEBudgetMachine

open Turing TM2 MachineCost PEJ5InlineBool
open EntryMachine (Ports Labels Register Config Symbol)
open PEJ5UnaryPrecision (unaryMachine binary_unary_time)
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode encode_value)
open PEJ5FramedRowAndCache (fractionOf)
open FeedbackSchedule (markers)

/-- The supplied precision copy is converted by the installed unary
subroutine. Its actual output stack supplies the low-zero loop, while an
outside precision stack and the caller's state are preserved. -/
theorem from_binary {A L S β : Type} [DecidableEq A]
    (ports : Option Bool ↪ Ports A) (labels : Option Bool ↪ Labels L)
    (program : Labels L → EntryMachine.Stmt A L S) (loop done : Labels L)
    (register : Register S ≃ β × Option Bool) (saved : β)
    (childCode : ∀ l, program (labels l) = liftStmt ports labels loop register (unaryMachine.m l))
    (den : Ports A) (unrelatedDen : ∀ p, ports p ≠ den)
    (keep : Ports A) (unrelatedKeep : ∀ p, ports p ≠ keep) (keepDen : keep ≠ den)
    (loopCode : program loop = instruction (ports (some true)) den loop done)
    (host : S) (restored : register.symm (saved,none) = (none,host))
    (ambient : Ports A → List Symbol) (q : ℕ) (C M : ℚ) (src : Config A L S)
    (initial : Linked ports labels loop register saved ambient
      (initList unaryMachine (encode q)) src)
    (denominator : ambient den = (fractionOf (1/C/M)).denominator.map some) :
    let out := dyadicWord q (fractionOf (1/C/M))
    ∃ dst ticks, Runs (TM2.step program) src dst ticks ∧
      ticks ≤ (q+1)*(2*(encode q).length+2)+(q+1) ∧
      dst.l = some done ∧ dst.var = (none,host) ∧
      dst.stk den = out.denominator.map some ∧ dst.stk keep = ambient keep ∧
      out.getValue = J5.noPEBudget q C M := by
  let original := fractionOf (1/C/M)
  let out := dyadicWord q original
  obtain ⟨cost⟩ : Nonempty (TM2OutputsInTime unaryMachine (encode q)
      (some (List.replicate q true)) ((q+1)*(2*(encode q).length+2))) := by
    simpa only [encode_value] using binary_unary_time (encode q)
  have childRun := cost.evals_in_steps
  have cap := cost.steps_le_m
  obtain ⟨middle,walk,receipt⟩ := lift_trace ports labels loop register unaryMachine.m program
    childCode saved ambient initial cost.steps childRun
  have midPC : middle.l = some loop := receipt.1
  have midHost : middle.var = (none,host) := receipt.2.1.trans restored
  have markerStack : middle.stk (ports (some true)) = markers q := by
    have payload : (haltList unaryMachine (List.replicate q true)).stk (some true) =
        List.replicate q true := rfl
    rw [receipt.2.2.1 (some true), payload]
    simp [markers]
  have denStack : middle.stk den = original.denominator.map some :=
    (receipt.2.2.2 den unrelatedDen).trans denominator
  have ⟨shift,_,_,correct⟩ := budget_loaded (ports (some true)) den loop done program
    (unrelatedDen (some true)) loopCode host middle.stk q C M markerStack denStack
  have identify : middle = ⟨some loop,(none,host),middle.stk⟩ := by
    cases middle
    simp_all
  let dst : Config A L S :=
    ⟨some done,(none,host),Function.update (Function.update middle.stk (ports (some true)) []) den
      (out.denominator.map some)⟩
  have back : Runs (TM2.step program) middle dst (q+1) := by
    have run : Runs (TM2.step program) ⟨some loop,(none,host),middle.stk⟩ dst (q+1) := shift
    simpa only [← identify] using run
  refine ⟨dst,cost.steps+(q+1),RowPrecisionMachine.thenRun _ walk back,by omega,rfl,rfl,?_,?_,correct⟩
  · change dst.stk den = out.denominator.map some
    simp only [dst, Function.update_self]
  · simpa [dst, keepDen, (unrelatedKeep (some true)).symm] using receipt.2.2.2 keep unrelatedKeep

end CoconutDecember.PEJ5WindowMachineTime.NoPEBudgetMachine

namespace CoconutDecember.PEJ5WindowMachineTime.HeadScoreHandoff

open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ5FramedRowAndCache (CacheAt HeadResult HeadPrepared ScaleResult fractionOf fractionOf_num
  fractionOf_den scoreFrames prepareHead scaleFromCache runHead)
open PEJ3FramedHeadBitTime
open PEJ3PhysicalHorner
open PEJ3FixedTape

/-- Use the exact row encodings kept by the inclusive append. Only the
newly emitted query factors, numerators and scale have empty surroundings. -/
def inputFor {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ) (stored : Fin (n+1) → I10.KV k d)
    (birth : Fin (n+1) → ℕ) (rows : Fin (n+1) → CacheRow k d) (tail : List Cell)
    (rep : ∀ j, PEJ3CacheBirthWrite.Represents (rows j) (birth j) (stored j)) :
    FramedInput n k d where
  query := q
  scale := scale
  stored := stored
  birth := birth
  rows := rows
  numerators i := (fractionOf (q i)).numerator
  denominators i := (fractionOf (q i)).denominator
  scaleNum := (fractionOf scale).numerator
  scaleDen := (fractionOf scale).denominator
  cacheTail := tail
  numPast := []
  numTail := []
  factorPast := []
  factorTail := []
  scalePast := []
  scaleTail := []
  represented := rep
  queryNum_value i := fractionOf_num (q i)
  queryDen_value i := fractionOf_den (q i)
  scaleNum_value := fractionOf_num scale
  scaleDen_value := fractionOf_den scale

def SameSources {n k d : ℕ} (q : Fin k → ℚ) (s : ScaleResult) (f : FramedInput n k d) : Prop :=
  f.query = q ∧ f.scale = s.scale ∧ f.cacheEnd = s.cacheAfter ∧
  f.nums = (scoreFrames q s.scale).numerators.input ∧
  f.factors = (scoreFrames q s.scale).factors.input ∧
  f.scaleCursor = (scoreFrames q s.scale).scaleNumerator.input

theorem inputFor_sources {n k d : ℕ} (q : Fin k → ℚ) (s : ScaleResult)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → ℕ)
    (rows : Fin (n+1) → CacheRow k d) (tail : List Cell)
    (rep : ∀ j, PEJ3CacheBirthWrite.Represents (rows j) (birth j) (stored j))
    (cache : s.cacheAfter = ⟨(cacheCells (List.ofFn rows)).reverse,Cell.endRows::tail⟩) :
    SameSources q s (inputFor q s.scale stored birth rows tail rep) := by
  obtain ⟨nums,factors,scalar⟩ := PEJ5FramedRowAndCache.scoreFrames_framed q s.scale
  refine ⟨rfl,rfl,cache.symm,?_,?_,?_⟩
  · rw [nums]; simp [FramedInput.nums,inputFor]
  · rw [factors]; simp [FramedInput.factors,inputFor]
  · rw [scalar]; simp [FramedInput.scaleCursor,inputFor]

theorem packet_of_cache {n k d : ℕ} (q : Fin k → ℚ) (s : ScaleResult)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → ℕ)
    (inclusive : CacheAt s.cacheAfter stored birth) :
    ∃ f : FramedInput n k d, SameSources q s f ∧ f.stored = stored ∧ f.birth = birth := by
  obtain ⟨rows,tail,cache,rep⟩ := inclusive
  exact ⟨inputFor q s.scale stored birth rows tail rep,
    inputFor_sources q s stored birth rows tail rep cache,rfl,rfl⟩

/-- The actual prepare/scale results from the head receipt identify the
current row even with a nonempty, stale suffix after the cache terminator. -/
theorem prepared_packet {d n : ℕ} (W : I4.HeadWeights d) (bits : ℕ) (τ V : ℚ)
    (hidden : Fin d → RationalWord) (x : Fin d → ℚ)
    (den : ∀ i, 0 < PEJ3BitSubtract.value (hidden i).denominator)
    (values : ∀ i, (hidden i).getValue = x i) (src : Cursor)
    (past : Fin n → I10.KV W.qkDim W.valueDim) (birth : Fin n → ℕ) (old : CacheAt src past birth)
    (p : HeadPrepared W.qkDim W.valueDim) (s : ScaleResult) (prepared : prepareHead W bits hidden src = some p)
    (scaled : scaleFromCache n W.valueDim τ V p.query p.appended.appended.tape = some s) :
    ∃ f : FramedInput n W.qkDim W.valueDim, SameSources p.query s f ∧
      f.cacheEnd = p.appended.appended.tape ∧ f.rows (Fin.last n) = p.appended.readback.row ∧
      f.stored = I10.writeCache bits past (I10.projectKV W x) ∧ f.birth = PEJ3BornWords.writeBirths bits birth ∧
      f.query = I10.projectQuery W x := by
  obtain ⟨older,tail,rfl,repOld⟩ := old
  obtain ⟨p',hp,qEq,cacheEq,rep⟩ := PEJ5FramedRowAndCache.prepareHead_framed W bits hidden x den values
    older birth past repOld tail
  obtain rfl : p' = p := Option.some.inj (hp.symm.trans prepared)
  let rows := Fin.snoc (α := fun _ => CacheRow W.qkDim W.valueDim) older p'.appended.readback.row
  let suffix := tail.drop (encodeRecord p'.appended.readback.row).length
  have hrows : List.ofFn rows = List.ofFn older ++ [p'.appended.readback.row] := by
    rw [List.ofFn_succ_last]; simp [rows]
  have parked : p'.appended.appended.tape = ⟨(cacheCells (List.ofFn rows)).reverse,Cell.endRows::suffix⟩ :=
    hrows.symm ▸ cacheEq
  let stored := I10.writeCache bits past (I10.projectKV W x)
  let born := PEJ3BornWords.writeBirths bits birth
  have realScale := PEJ5FramedRowAndCache.scaleFromCache_framed τ V p'.query rows born stored rep suffix
  rw [parked] at scaled
  have endEq : s.cacheAfter = ⟨(cacheCells (List.ofFn rows)).reverse,Cell.endRows::suffix⟩ :=
    congrArg ScaleResult.cacheAfter (Option.some.inj (scaled.symm.trans realScale))
  refine ⟨inputFor p'.query s.scale stored born rows suffix rep,
    inputFor_sources p'.query s stored born rows suffix rep endEq,parked.symm,?_,rfl,rfl,qEq⟩
  change rows (Fin.last n) = _
  simp [rows]

/-- Thread the four source cursors through the measured receipt of this
very call, retaining the reference readout and consumed final cache. -/
theorem runHead_same_packet {d n : ℕ} (W : I4.HeadWeights d) (bits : ℕ) (τ V : ℚ)
    (hidden : Fin d → RationalWord) (x : Fin d → ℚ)
    (den : ∀ i, 0 < PEJ3BitSubtract.value (hidden i).denominator)
    (values : ∀ i, (hidden i).getValue = x i) (src target : Cursor)
    (past : Fin n → I10.KV W.qkDim W.valueDim) (birth : Fin n → ℕ) (old : CacheAt src past birth)
    (out : HeadResult W.qkDim W.valueDim) (actual : runHead W bits n τ V hidden src = some out) :
    ∃ (p : HeadPrepared W.qkDim W.valueDim) (s : ScaleResult) (f : FramedInput n W.qkDim W.valueDim)
      (back : ℕ) (r : PEJ3FramedCompleteHead.Result W.valueDim),
      prepareHead W bits hidden src = some p ∧
      scaleFromCache n W.valueDim τ V p.query p.appended.appended.tape = some s ∧
      SameSources p.query s f ∧ f.cacheEnd = p.appended.appended.tape ∧
      f.rows (Fin.last n) = p.appended.readback.row ∧
      f.stored = I10.writeCache bits past (I10.projectKV W x) ∧ f.birth = PEJ3BornWords.writeBirths bits birth ∧
      f.query = I10.projectQuery W x ∧ out.cache = r.cacheAfter ∧ out.readout = r.readout ∧
      PEJ3FramedCompleteHead.runFromCacheEnd n W.qkDim W.valueDim τ V
        f.cacheEnd f.nums f.factors f.scaleCursor = some (back,r) ∧
      let b := J3.exponentialBits (n+1) τ V
      let grid := List.replicate (J5.vectorBits W.valueDim τ) ()
      ∃ report, runFromCacheEndAt n W.qkDim W.valueDim b (6*b+2)
          ⟨[],encodeWord (false,PEJ3WeightEncode.encode b)⟩ grid f.cacheEnd
          f.nums f.factors f.scaleCursor target = some (back,report) ∧ Agrees grid report r := by
  obtain ⟨p,s,back,r,hp,hs,hc,ho,rr,report,measured,agrees⟩ :=
    runHead_measured_entry W bits n τ V hidden src target actual
  obtain ⟨f,packet,endEq,current,stored,born,query⟩ :=
    prepared_packet W bits τ V hidden x den values src past birth old p s hp hs
  refine ⟨p,s,f,back,r,hp,hs,packet,endEq,current,stored,born,query,hc,ho,?_,report,?_,agrees⟩
  all_goals rw [packet.2.2.1,packet.2.2.2.1,packet.2.2.2.2.1,packet.2.2.2.2.2]
  · exact rr
  · exact measured

/-- Apply the frozen score producer directly to the source packet used by
J.5. Clocks, scratch origins, actual key/query widths and cleaned product
banks are the same hypotheses as the underlying front-end call. -/
theorem prepareScores_same {n k d : ℕ} (q : Fin k → ℚ) (s : ScaleResult) (f : FramedInput n k d)
    (same : SameSources q s f) (work : StreamedHead.Workspace) (banks : Product.Banks)
    (caps : StreamedHead.Limits) (W : ℕ)
    (birthClock : CacheBirthScan.clock (List.ofFn f.rows) ≤ caps.birthClock)
    (dotClock : DotTape.clockBound W ≤ caps.scoreProduct.length)
    (scaleClock : Product.ticksBound (3*W+k) f.scaleNum.2.length ≤ caps.scoreProduct.length)
    (selectionClock : caps.selectionClock =
      PEJ3FixedScoreSelection.cappedClock n (3*W+k+2*f.scaleNum.2.length+f.scoreGrid.commonBirth))
    (queryWidth : ∀ word ∈ Sources.queryWords f, word.2.length ≤ W)
    (keyWidth : ∀ i j, ((f.rows i).keys j).2.length ≤ W)
    (scaleOrigin : work.scaleScratch.right.head? = some Cell.origin)
    (alignedOrigin : work.alignedScratch.right.head? = some Cell.origin)
    (clean : ∀ i, PEJ3FixedStack.Physical.Represents (banks.read i) []) :
    let frames := scoreFrames q s.scale
    let cells := encodeRows (List.ofFn f.raw) ++ [Cell.endRows]
    ∃ out legacy,
      StreamedHead.prepareScores n k d caps s.cacheAfter frames.numerators.input
        frames.factors.input frames.scaleNumerator.input banks work = some out ∧
      out.births.cacheEnd = s.cacheAfter ∧ out.words.cacheEnd = s.cacheAfter ∧
      out.parameters.denominator.denominator = ⟨[],encodeWord (false,PEJ3WeightEncode.encode f.scoreGrid.denominator)⟩ ∧
      out.words.bank.raw = ⟨cells.reverse,work.rawTail.drop cells.length⟩ ∧
      PEJ3PhysicalFirstPass.run n ⟨[],encodeRows (List.ofFn f.raw) ++ Cell.endRows :: work.rawTail.drop cells.length⟩ =
        some legacy ∧ out.selection.source = legacy.source ∧ out.selection.candidate = legacy.candidate ∧
      out.words.dotAndScaleCharge ≤ (n+1) * ScoreRows.rowChargeBound k W f.scaleNum.2.length
        f.scoreGrid.commonBirth := by
  simpa only [same.2.2.1,same.2.2.2.1,same.2.2.2.2.1,same.2.2.2.2.2] using
    StreamedHead.prepareScores_framed f work banks caps W birthClock dotClock scaleClock selectionClock
      queryWidth keyWidth scaleOrigin alignedOrigin clean

/-- Single inclusive row with a padded stored key, a signed query and a
nonempty stale suffix. This checks the physical frames without rebuilding
the downstream score pass. -/
private def checkedInput : FramedInput 0 1 1 :=
  let row : CacheRow 1 1 := ⟨3,fun _ => (false,[true,false]),fun _ => (true,[true])⟩
  let stored : I10.KV 1 1 :=
    ⟨fun i => PEJ3CacheBirthWrite.decodeAt 3 (row.keys i),
      fun i => PEJ3CacheBirthWrite.decodeAt 3 (row.values i)⟩
  inputFor (fun _ => -3/2) (5/4) (fun _ => stored) (fun _ => 3) (fun _ => row)
    [.bit false,.origin] (fun _ => ⟨rfl,fun _ => rfl,fun _ => rfl⟩)

#guard checkedInput.cacheEnd.right == [.endRows,.bit false,.origin]
#guard checkedInput.nums == (scoreFrames (fun _ : Fin 1 => -3/2) (5/4)).numerators.input
#guard checkedInput.factors == (scoreFrames (fun _ : Fin 1 => -3/2) (5/4)).factors.input
#guard checkedInput.scaleCursor == (scoreFrames (fun _ : Fin 1 => -3/2) (5/4)).scaleNumerator.input
#print axioms inputFor_sources
#print axioms packet_of_cache
#print axioms prepared_packet
#print axioms runHead_same_packet
#print axioms prepareScores_same
end CoconutDecember.PEJ5WindowMachineTime.HeadScoreHandoff

namespace CoconutDecember.PEJ5WindowMachineTime.HeadScoreHandoff

open PEJ3ScoreTape (Cell encodeWord encodeRows)
open PEJ3ScoreDenominatorFrame (magnitudeCells)
open PEJ5FramedRowAndCache (ScaleResult scoreFrames)
open PEJ3FramedHeadBitTime PEJ3PhysicalHorner PEJ3FixedTape

/-- The physical factor fold receives the very factor tape emitted in the
row head. The two charges are those of its actual denominator calculation
and the score words produced using the returned product bank. -/
theorem physicalPrepareScores_same {n k d : ℕ} (q : Fin k → ℚ) (s : ScaleResult) (f : FramedInput n k d)
    (same : SameSources q s f) (work : PhysicalHead.Workspace) (banks : Product.Banks)
    (caps : PhysicalHead.Limits) (W : ℕ)
    (birthClock : CacheBirthScan.clock (List.ofFn f.rows) ≤ caps.head.birthClock)
    (factorsClock : Product.ticksBound (1+2*magnitudeCells (Sources.factorWords f))
      (magnitudeCells (Sources.factorWords f)) ≤ caps.factorProduct.length)
    (dotClock : DotTape.clockBound W ≤ caps.head.scoreProduct.length)
    (scaleClock : Product.ticksBound (3*W+k) f.scaleNum.2.length ≤ caps.head.scoreProduct.length)
    (selectionClock : caps.head.selectionClock =
      PEJ3FixedScoreSelection.cappedClock n (3*W+k+2*f.scaleNum.2.length+f.scoreGrid.commonBirth))
    (queryWidth : ∀ word ∈ Sources.queryWords f, word.2.length ≤ W)
    (keyWidth : ∀ i j, ((f.rows i).keys j).2.length ≤ W)
    (denominatorOrigin : work.denominatorScratch.right.head? = some Cell.origin)
    (scaleOrigin : work.head.scaleScratch.right.head? = some Cell.origin)
    (alignedOrigin : work.head.alignedScratch.right.head? = some Cell.origin)
    (clean : ∀ i, PEJ3FixedStack.Physical.Represents (banks.read i) []) :
    let frames := scoreFrames q s.scale
    let cells := encodeRows (List.ofFn f.raw) ++ [Cell.endRows]
    ∃ out, PhysicalHead.prepareScores n k d caps s.cacheAfter frames.numerators.input
        frames.factors.input frames.scaleNumerator.input banks work = some out ∧
      out.births.cacheEnd = s.cacheAfter ∧ out.words.cacheEnd = s.cacheAfter ∧
      out.parameters.denominator.denominator = ⟨[],encodeWord (false,PEJ3WeightEncode.encode f.scoreGrid.denominator)⟩ ∧
      out.parameters.commonBirth = f.scoreGrid.commonBirth ∧
      out.words.bank.raw = ⟨cells.reverse,work.head.rawTail.drop cells.length⟩ ∧
      out.parameters.denominatorCharge ≤ Sources.Physical.chargeBound (k+1)
        (magnitudeCells (Sources.factorWords f)) (encodeRows (Sources.factorWords f)).length
        (encodeWord (false,f.scaleDen)).length f.scoreGrid.commonBirth ∧
      out.words.dotAndScaleCharge ≤ (n+1) * ScoreRows.rowChargeBound k W f.scaleNum.2.length
        f.scoreGrid.commonBirth := by
  simpa only [same.2.2.1,same.2.2.2.1,same.2.2.2.2.1,same.2.2.2.2.2] using
    PhysicalHead.prepareScores_framed f work banks caps W birthClock factorsClock dotClock scaleClock
      selectionClock queryWidth keyWidth denominatorOrigin scaleOrigin alignedOrigin clean

#print axioms physicalPrepareScores_same
end CoconutDecember.PEJ5WindowMachineTime.HeadScoreHandoff

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleDot

open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows readWord readWord_frame)
open PEJ3BitSubtract (value)
open PEJ3BitAdd (add addScans add_spec)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3SourceLayoutCost (rewindToFront rewindToFront_spec)
open PEJ3FramedHeadBitTime

structure SumResult where
  bits : List Bool
  afterRows : Cursor
  moves : Nat
  addScans : Nat
  deriving DecidableEq, Repr

/-- The sign is skipped only after reading the complete signed frame. Add
its magnitude to the unsigned accumulator. At the declared end, check
the terminator without moving its head. -/
def sumRows : Nat → Cursor → List Bool → Option SumResult
  | 0, src, acc =>
    match src.right with
    | Cell.endRows :: _ => some ⟨acc,src,0,0⟩
    | _ => none
  | n+1, src, acc => do
    let (w, after, moves) ← readWord src
    let out ← sumRows n after (add acc w.2)
    return {out with moves := moves + out.moves, addScans := addScans acc w.2 + out.addScans}

theorem sumRows_framed (words : List SignedWord) (past tail : List Cell) (acc : List Bool)
    (W : Nat) (width : ∀ w ∈ words, w.2.length ≤ W) :
    ∃ out, sumRows words.length ⟨past,encodeRows words ++ Cell.endRows::tail⟩ acc = some out ∧
      out.afterRows = ⟨(encodeRows words).reverse ++ past, Cell.endRows::tail⟩ ∧
      out.moves = (encodeRows words).length ∧
      value out.bits = value acc + (words.map fun w => value w.2).sum ∧
      out.bits.length ≤ max acc.length W + words.length ∧
      out.addScans ≤ words.length*(max acc.length W + words.length) := by
  induction words generalizing acc past with
  | nil => exact ⟨⟨acc,⟨past,.endRows::tail⟩,0,0⟩, rfl,rfl,rfl, by simp, by simp, by simp⟩
  | cons w ws ih =>
    have hw := width w (by simp)
    have bound := add_spec acc w.2
    have ha : (add acc w.2).length ≤ max acc.length W + 1 :=
      bound.2.1.trans (Nat.add_le_add_right (max_le_max_left acc.length hw) 1)
    obtain ⟨out,run,pos,moves,val,sz,cost⟩ := ih
      ((encodeWord w).reverse ++ past) (add acc w.2) (fun x hx => width x (by simp [hx]))
    refine ⟨{out with
      moves := w.2.length+2+out.moves
      addScans := addScans acc w.2 + out.addScans}, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, PEJ3ScoreTape.encodeRows_cons, List.append_assoc, sumRows,
        readWord_frame, Option.bind_some, bind, run]
      rfl
    · simp [pos, List.reverse_append, List.append_assoc]
    · simp [moves]
    · simp only [List.map_cons, List.sum_cons, val, bound.1, Nat.add_assoc]
    · change out.bits.length ≤ _
      simp only [List.length_cons]
      omega
    · change addScans acc w.2 + out.addScans ≤ _
      have large : max (add acc w.2).length W + ws.length ≤ max acc.length W + (ws.length+1) := by omega
      have tailBound := cost.trans (Nat.mul_le_mul_left ws.length large)
      rw [List.length_cons, Nat.succ_mul, bound.2.2]
      omega

structure Result where
  numerator : List Bool
  denominator : List Bool
  rawAfter : Cursor
  denominatorAfter : Cursor
  rewindMoves : Nat
  rawMoves : Nat
  denominatorMoves : Nat
  addScans : Nat
  deriving DecidableEq, Repr

/-- The signed raw writer parks just after its terminator. Rewind its
returned cursor, consume the emitted frames, and read the actual common
denominator cursor. -/
def readAbsolute (count : Nat) (rawEnd denominator : Cursor) : Option Result := do
  let (front, rewind) := rewindToFront rawEnd
  let out ← sumRows count front []
  let (den, dpos, dmoves) ← readWord denominator
  if den.1 then none else
    return ⟨out.bits,den.2,out.afterRows,dpos,rewind,out.moves,dmoves,out.addScans⟩

theorem readAbsolute_framed (words : List SignedWord) (den : List Bool)
    (rawTail denPast denTail : List Cell) (W : Nat) (width : ∀ w ∈ words, w.2.length ≤ W) :
    let cells := encodeRows words ++ [Cell.endRows]
    let dframe := encodeWord (false,den)
    ∃ out, readAbsolute words.length ⟨cells.reverse,rawTail⟩ ⟨denPast,dframe++denTail⟩ = some out ∧
      value out.numerator = (words.map fun w => value w.2).sum ∧ out.denominator = den ∧
      out.rawAfter = ⟨(encodeRows words).reverse,Cell.endRows :: rawTail⟩ ∧
      out.denominatorAfter = ⟨dframe.reverse ++ denPast,denTail⟩ ∧
      out.rewindMoves = cells.length ∧ out.rawMoves = cells.length-1 ∧
      out.denominatorMoves = den.length+2 ∧ out.numerator.length ≤ W+words.length ∧
      out.addScans ≤ words.length*(W+words.length) := by
  dsimp only
  obtain ⟨sum,run,pos,moves,val,sz,cost⟩ := sumRows_framed words [] rawTail [] W width
  simp only [value, Nat.zero_add, List.append_nil, List.length_nil, Nat.zero_max] at pos val sz cost
  refine ⟨⟨sum.bits,den,sum.afterRows,⟨(encodeWord (false,den)).reverse++denPast,denTail⟩,
    (encodeRows words ++ [Cell.endRows]).length,sum.moves,den.length+2,sum.addScans⟩,
    ?_,val,rfl,pos,rfl,rfl,?_,rfl,sz,cost⟩
  · simp [readAbsolute, rewindToFront_spec, List.append_assoc, run, readWord_frame]
  · simp [moves]

private theorem raw_value_eq (z : ℤ) :
    ((value (PEJ3ScoreBitInput.encodeSigned z).2 : Nat) : ℚ) = |(z : ℚ)| := by
  simp [PEJ3ScoreBitInput.encodeSigned, PEJ3WeightEncode.encode_value]

theorem neutral_ratio {n k d : Nat} (f : FramedInput n k d) (unit : f.scale = 1) :
    (((List.ofFn f.raw).map (fun w => value w.2)).sum : ℚ) /
      (f.scoreGrid.denominator : ℚ) = J3.dotBound f.query f.stored := by
  have grid := PEJ3KeyDotToFirstPass.cache_onGrid_of_rep f.birth f.stored f.rows f.represented
  have positive : 0 < (f.scoreGrid.denominator : ℚ) := by
    exact_mod_cast PEJ3ScoreInput.scoreGrid_den_pos f.query f.scale f.stored f.birth
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, Nat.cast_sum, Finset.sum_div, J3.dotBound]
  apply Finset.sum_congr rfl
  intro j _
  change (value (PEJ3ScoreBitInput.encodeSigned (f.scoreGrid.raw j)).2 : ℚ) / _ = _
  rw [raw_value_eq]
  have h := PEJ3ScoreInput.scoreGrid_raw_div f.query f.scale f.stored f.birth grid j
  change (f.scoreGrid.raw j : ℚ) / (f.scoreGrid.denominator : ℚ) =
    f.scale * J3.rationalDot f.query (f.stored j).key at h
  rw [unit, one_mul] at h
  simpa [abs_div, abs_of_pos positive] using congrArg abs h

open PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3ScoreDenominatorFrame (magnitudeCells)
open PEJ3FixedStack.Physical (Represents)

def Result.ratio (out : Result) : ℚ :=
  (value out.numerator : ℚ) / (value out.denominator : ℚ)

/-- Run the already-installed physical score producer on the inclusive
cache, then read the exact two outputs returned by this invocation. -/
def fromCache (n k d : Nat) (caps : PhysicalHead.Limits)
    (cache nums factors scaleNum : Cursor) (banks : Product.Banks)
    (work : PhysicalHead.Workspace) : Option (PhysicalHead.First × Result) := do
  let first ← PhysicalHead.prepareScores n k d caps cache nums factors scaleNum banks work
  let out ← readAbsolute (n+1) first.words.bank.raw first.parameters.denominator.denominator
  return (first,out)

private theorem width_le_cells (words : List SignedWord) :
    ∀ w ∈ words, w.2.length ≤ (encodeRows words).length := by
  induction words with
  | nil => simp
  | cons x xs ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hm
    · simp
      omega
    · have h := ih w hm
      simp
      omega

def rawWidth {n k d : Nat} (f : FramedInput n k d) (W : Nat) : Nat :=
  3*W+k+2*f.scaleNum.2.length+f.scoreGrid.commonBirth

theorem rawWidths {n k d : Nat} (f : FramedInput n k d) (W : Nat)
    (hQuery : ∀ w ∈ Sources.queryWords f, w.2.length ≤ W)
    (hKey : ∀ i j, ((f.rows i).keys j).2.length ≤ W) :
    (∀ w ∈ List.ofFn f.raw, w.2.length ≤ rawWidth f W) ∧
      (encodeRows (List.ofFn f.raw)).length ≤ (n+1)*(rawWidth f W+2) := by
  have hk : ∀ row ∈ List.ofFn f.rows, ∀ j, (row.keys j).2.length ≤ W := by
    intro row h j
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact hKey i j
  have hw := ScoreRows.rawWords_width (List.ofFn f.rows) (Sources.queryWords f) f.scaleNum
    f.scoreGrid.commonBirth W List.length_ofFn hQuery hk
  rw [ScoreRows.rawWords_scoreGrid] at hw
  refine ⟨hw,?_⟩
  simpa only [List.length_ofFn] using
    PEJ3PhysicalCoeffSeek.encodeRows_length_le (List.ofFn f.raw) (rawWidth f W) hw

theorem fromCache_framed {n k d : Nat} (f : FramedInput n k d) (unit : f.scale = 1)
    (work : PhysicalHead.Workspace) (banks : Product.Banks) (caps : PhysicalHead.Limits) (W : Nat)
    (hBirthClock : CacheBirthScan.clock (List.ofFn f.rows) ≤ caps.head.birthClock)
    (hFactorsClock : Product.ticksBound (1+2*magnitudeCells (Sources.factorWords f))
      (magnitudeCells (Sources.factorWords f)) ≤ caps.factorProduct.length)
    (hDotClock : DotTape.clockBound W ≤ caps.head.scoreProduct.length)
    (hScaleClock : Product.ticksBound (3*W+k) f.scaleNum.2.length ≤ caps.head.scoreProduct.length)
    (hSelectionClock : caps.head.selectionClock =
      PEJ3FixedScoreSelection.cappedClock n (3*W+k+2*f.scaleNum.2.length+f.scoreGrid.commonBirth))
    (hQuery : ∀ w ∈ Sources.queryWords f, w.2.length ≤ W)
    (hKey : ∀ i j, ((f.rows i).keys j).2.length ≤ W)
    (hScratch : work.denominatorScratch.right.head? = some Cell.origin)
    (hScale : work.head.scaleScratch.right.head? = some Cell.origin)
    (hAligned : work.head.alignedScratch.right.head? = some Cell.origin)
    (hClean : ∀ i, Represents (banks.read i) []) :
    let body := encodeRows (List.ofFn f.raw)
    let cells := body ++ [Cell.endRows]
    let den := PEJ3WeightEncode.encode f.scoreGrid.denominator
    ∃ first out,
      fromCache n k d caps f.cacheEnd f.nums f.factors f.scaleCursor banks work = some (first,out) ∧
      first.births.cacheEnd = f.cacheEnd ∧ first.words.cacheEnd = f.cacheEnd ∧
      out.ratio = J3.dotBound f.query f.stored ∧ 0 < value out.denominator ∧
      out.rawAfter = ⟨body.reverse, Cell.endRows :: work.head.rawTail.drop cells.length⟩ ∧
      out.denominatorAfter = ⟨(encodeWord (false,den)).reverse,[]⟩ ∧
      out.rewindMoves = cells.length ∧ out.rawMoves = body.length ∧
      out.denominatorMoves = den.length + 2 ∧
      out.addScans ≤ (n+1)*(body.length+n+1) ∧
      first.parameters.denominatorCharge ≤ Sources.Physical.chargeBound (k+1)
        (magnitudeCells (Sources.factorWords f)) (encodeRows (Sources.factorWords f)).length
        (encodeWord (false,f.scaleDen)).length f.scoreGrid.commonBirth ∧
      first.words.dotAndScaleCharge ≤ (n+1) *
        ScoreRows.rowChargeBound k W f.scaleNum.2.length f.scoreGrid.commonBirth ∧
      out.denominator = den ∧ out.numerator.length ≤ rawWidth f W+(n+1) ∧
      out.addScans ≤ (n+1)*(rawWidth f W+(n+1)) := by
  dsimp only
  obtain ⟨first,hfirst,bend,wend,hden,_,hraw,dcost,wcost⟩ :=
    PhysicalHead.prepareScores_framed f work banks caps W hBirthClock hFactorsClock hDotClock
      hScaleClock hSelectionClock hQuery hKey hScratch hScale hAligned hClean
  let ws := List.ofFn f.raw
  let cells := encodeRows ws ++ [Cell.endRows]
  let R := min (encodeRows ws).length (rawWidth f W)
  have rawWidthBound := (rawWidths f W hQuery hKey).1
  have width (w) (hw : w ∈ ws) : w.2.length ≤ R :=
    le_min (width_le_cells ws w hw) (rawWidthBound w hw)
  have scan := readAbsolute_framed ws (PEJ3WeightEncode.encode f.scoreGrid.denominator)
    (work.head.rawTail.drop cells.length) [] [] R width
  obtain ⟨out,hr,num,den,rpos,dpos,rew,rm,dm,sz,adds⟩ := scan
  simp only [ws,List.length_ofFn,List.append_nil] at hr dpos adds sz
  have small : R ≤ rawWidth f W := min_le_right _ _
  refine ⟨first,out,?_,bend,wend,?_,?_,rpos,dpos,rew,?_,dm,?_,dcost,wcost,den,?_,?_⟩
  · have read : readAbsolute (n+1) first.words.bank.raw
        first.parameters.denominator.denominator = some out := by
      rw [hraw,hden]
      exact hr
    simp [fromCache,hfirst,read]
  · rw [Result.ratio,num,den,PEJ3WeightEncode.encode_value]
    exact neutral_ratio f unit
  · rw [den,PEJ3WeightEncode.encode_value]
    exact PEJ3ScoreInput.scoreGrid_den_pos f.query f.scale f.stored f.birth
  · simpa only [ws,List.length_append,List.length_singleton,Nat.add_sub_cancel] using rm
  · have hb : R ≤ (encodeRows (List.ofFn f.raw)).length := min_le_left _ _
    exact adds.trans (Nat.mul_le_mul_left _ (by omega))
  · omega
  · exact adds.trans (Nat.mul_le_mul_left _ (by omega))

/-- The physical absolute sum is the bound consumed by the existing
same-cache scale planner, including its source position and read costs. -/
theorem same_cache_scale {n k d : Nat} (f : FramedInput n k d) (out : Result)
    (ratio : out.ratio = J3.dotBound f.query f.stored) (τ V : ℚ) :
    PEJ5FramedRowAndCache.scaleFromCache n d τ V f.query f.cacheEnd =
      some ⟨J3.headScale k (J3.scoreTolerance τ V) out.ratio,f.cacheEnd,
        2*f.cells.length,f.cells.length+1⟩ := by
  rw [ratio]
  exact PEJ5FramedRowAndCache.scaleFromCache_framed τ V f.query f.rows f.birth f.stored
    f.represented f.cacheTail

open PEJ3FixedTape.Threshold (unsigned buffer placed)

structure Anchored where
  numerator : Cursor
  denominator : Cursor
  sourceAfter : Cursor
  numeratorWrites : Nat
  numeratorMoves : Nat
  denominatorWrites : Nat
  denominatorMoves : Nat
  deriving DecidableEq, Repr

/-- Deposit the accumulated magnitude, then copy the denominator from
the physical frame consumed by readAbsolute. Both multiplier operands
return to their reusable origin markers. -/
def anchorBound (out : Result) (numTarget denTarget : Cursor) : Option Anchored := do
  let start ← PEJ3ScratchStage.advanceOrigin numTarget
  let (written, nw) := Output.writeWord (false,out.numerator) start
  let (numerator, nb) ← PEJ3MaxTape.rewind written
  let (denFront, db) := rewindToFront out.denominatorAfter
  let den ← Drive.nextCoefficient denFront denTarget
  return ⟨numerator,den.coefficient,den.source,nw,1+nw+nb,den.frameCells,db+den.moves⟩

theorem anchorBound_framed (out : Result)
    (sameDen : out.denominatorAfter = ⟨(encodeWord (false,out.denominator)).reverse,[]⟩)
    (np nt dp dt : List Cell) :
    let N := out.numerator.length+2
    let D := out.denominator.length+2
    anchorBound out (buffer np nt) (buffer dp dt) =
      some ⟨placed out.numerator np nt, placed out.denominator dp dt,
        out.denominatorAfter,N,2*N+2,D,4*D+2⟩ := by
  dsimp only
  unfold anchorBound
  rw [sameDen]
  simp only [buffer,PEJ3ScratchStage.advanceOrigin_at, bind,Option.bind,Output.writeWord_spec]
  rw [PEJ3MaxTape.rewind_frame _ _ _ (PEJ3ScoreTape.origin_not_mem_encodeWord _)]
  dsimp only
  rw [rewindToFront_spec]
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse]
  have copy := Drive.nextCoefficient_framed (false,out.denominator) [] [] dp dt
  simp only [List.append_nil] at copy
  rw [copy]
  simp only [PEJ3ScoreTape.encodeWord_length,Drive.atOrigin,placed,Threshold.afterWrite,buffer,
    pure,Option.some.injEq,Anchored.mk.injEq,true_and]
  omega

def Result.word (out : Result) : PEJ3CacheRoundCodes.RationalWord :=
  ⟨(false,out.numerator),out.denominator⟩

@[simp] theorem word_value (out : Result) : out.word.getValue = out.ratio := by
  simp [Result.word,Result.ratio,PEJ3CacheRoundCodes.RationalWord.getValue,
    PEJ3BirthValueTape.decodeSigned,PEJ3BitDivision.signedWord]

end CoconutDecember.PEJ5WindowMachineTime.ScaleDot

namespace CoconutDecember.PEJ5WindowMachineTime.ScalePrecision

open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (value)
open PEJ3FixedTape.ThresholdSearch (Stride Stride.width fromOrigins fromOrigins_framed
  readCommitted tickBound)
open PEJ3FramedHeadBitTime.Precision (search search_width_spec)
open J3 J4 J5

/-- The power-of-two width used by the inherited scale search. -/
def exponent (τ V D : ℚ) : ℕ :=
  dyadicBits (scoreTolerance τ V / max 1 D)

theorem exponent_pos_input (τ V D : ℚ) (positive : 0 < τ) :
    0 < scoreTolerance τ V / max 1 D :=
  div_pos (scoreTolerance_pos τ V positive) (zero_lt_one.trans_le (le_max_left _ _))

theorem width_eq (τ V D : ℚ) :
    scaleWidth (scoreTolerance τ V) D = rowUnit (exponent τ V D) := rfl

/-- A physical match tests A ≤ B⋅2^i, including equality. This is the
exact stopping predicate for the dyadic error budget. -/
theorem exponent_le_iff (τ V D : ℚ) (positive : 0 < τ)
    (A B i : ℕ) (hA : 0 < A)
    (ratio : scoreTolerance τ V / max 1 D = (B : ℚ)/(A : ℚ)) :
    exponent τ V D ≤ i ↔ A ≤ B*2^i := by
  unfold exponent
  rw [dyadicBits_le_iff _ _ (exponent_pos_input τ V D positive), ratio]
  have ha : (0:ℚ) < A := Nat.cast_pos.mpr hA
  have h₂ : (0:ℚ) < 2^i := by positivity
  rw [div_le_div_iff₀ h₂ ha, one_mul]
  norm_cast

/-- Run the inherited factor threshold search on the caller's actual two
origin-framed products. The marked output is the precise width exponent. -/
theorem searchFromOrigins (τ V D : ℚ) (positive : 0 < τ)
    (target base : List Bool)
    (ht : 0 < value target) (hb : 0 < value base)
    (ratio : scoreTolerance τ V / max 1 D = (value base : ℚ)/(value target : ℚ))
    (cap : ℕ) (tp tt reserve bp bt op stale : List Cell)
    (hc : tickBound target.length base.length 1 target.length ≤ cap)
    (hr : target.length ≤ reserve.length+1) :
    let x : Cursor := ⟨tp,.origin::(PEJ3ScoreTape.encodeWord (false,target)++tt)⟩
    let y : Cursor := ⟨reserve++bp,.origin::(PEJ3ScoreTape.encodeWord (false,base)++bt)⟩
    let e := exponent τ V D
    ∃ observed read,
      fromOrigins cap .one x y ⟨.origin::op,stale⟩ = some observed ∧
      readCommitted observed.final.markers = some read ∧
      read.markers = List.replicate e () ∧
      read.front = ⟨.origin::op,List.replicate e (.bit true) ++ .stop::stale.drop (e+1)⟩ ∧
      observed.ticks ≤ tickBound target.length base.length 1 target.length ∧
      read.moves = 3*e+5 ∧ e ≤ target.length := by
  dsimp only
  obtain ⟨observed,read,found,exec,rescan,computed,same,front,clock,replay⟩ :=
    fromOrigins_framed .one target base cap tp tt reserve bp bt op stale hc
      (by simpa only [Stride.width, one_mul] using hr) hb
  obtain ⟨actual, foundSearch, length, _, _, ok, before, _⟩ :=
    search_width_spec target 1 base (by decide) hb
  have eq : actual = found := Option.some.inj (foundSearch.symm.trans computed)
  subst actual
  have fits := exponent_le_iff τ V D positive (value target) (value base) found.markers.length ht ratio
  have upper : exponent τ V D ≤ found.markers.length :=
    fits.mpr (by simpa only [one_mul] using ok)
  have lower : found.markers.length ≤ exponent τ V D := by
    by_contra! h
    have impossible := before (exponent τ V D) h
    rw [one_mul] at impossible
    exact (not_lt_of_ge ((exponent_le_iff τ V D positive (value target) (value base)
      (exponent τ V D) ht ratio).mp le_rfl)) impossible
  have size := le_antisymm lower upper
  have markerRep (xs : List Unit) : xs = List.replicate xs.length () := by
    induction xs with
    | nil => rfl
    | cons u rest ih =>
      cases u
      exact congrArg (List.cons ()) ih
  have markers := (markerRep found.markers).trans (congrArg (fun n => List.replicate n ()) size)
  refine ⟨observed,read,exec,rescan,same.trans markers,?_,clock,?_,?_⟩
  · exact front.trans (by rw [size])
  · exact replay.trans (by rw [size])
  · rw [← size]; exact length

theorem fuel_le_iff (d t f : ℕ) :
    bisectionFuel (rowUnit t) 1 ((d : ℚ)+1) ≤ f ↔ d*2^t ≤ 2^f := by
  have hδ : 0 < rowUnit t := by unfold rowUnit; positivity
  rw [bisectionFuel_le_iff _ _ _ _ hδ, add_sub_cancel_right, rowUnit,
      div_le_div_iff₀ (by positivity : (0:ℚ) < 2^f) (by positivity : (0:ℚ) < 2^t), one_mul]
  norm_cast

/-- For a positive fixed head dimension the width exponent only needs
a fixed number of additional bisections. -/
theorem fuel_eq (d t : ℕ) (hd : 0 < d) :
    bisectionFuel (rowUnit t) 1 ((d : ℚ)+1) = t+Nat.clog 2 d := by
  let f := bisectionFuel (rowUnit t) 1 ((d : ℚ)+1)
  have hclog : d ≤ 2^Nat.clog 2 d :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  have h₁ : f ≤ t+Nat.clog 2 d := by
    apply (fuel_le_iff d t _).2
    rw [pow_add, mul_comm ((2:ℕ)^t)]
    exact Nat.mul_le_mul_right _ hclog
  have represented : d*2^t ≤ 2^f := (fuel_le_iff d t f).1 le_rfl
  have within : 2^t ≤ 2^f :=
    (by simpa using Nat.mul_le_mul_right (2^t) hd : 2^t ≤ d*2^t).trans represented
  have small : t ≤ f := by
    by_contra! h
    exact (not_lt_of_ge within) (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le small
  have hcancel : d ≤ 2^s := by
    rw [hs, pow_add, mul_comm ((2:ℕ)^t)] at represented
    exact Nat.le_of_mul_le_mul_right represented (by positivity)
  have least : Nat.clog 2 d ≤ s :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 hcancel
  exact le_antisymm h₁ (by omega)

theorem scaleFuel_eq (d : ℕ) (τ V D : ℚ) (hd : 0 < d) :
    PEJ3ScaleBits.scaleFuel d (scoreTolerance τ V) D = exponent τ V D+Nat.clog 2 d := by
  rw [PEJ3ScaleBits.scaleFuel, width_eq]
  exact fuel_eq d _ hd

end CoconutDecember.PEJ5WindowMachineTime.ScalePrecision

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleProducts

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul mul_value mul_length_le)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3FramedHeadBitTime.Precision (rangeTop rangeTop_value rangeTop_width shift shift_value
  positiveNumerator)
open PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3FixedTape.Threshold (Context unsigned buffer placed atSign)
open J3

structure TripleResult where
  target : Cursor
  banks : Product.Banks
  ticks : ℕ

/-- Thread the real intermediate product and restored multiplier bank into
the second call. Both the scratch and final products start at their origins. -/
def multiplyThree (fuel : List Unit) (a b c scratch target : Cursor) (banks : Product.Banks) :
    Option TripleResult := do
  let (ab,t₁) ← Threshold.multiply fuel a b scratch banks
  let (abc,t₂) ← Threshold.multiply fuel ab.target c target ab.banks
  return ⟨abc.target,abc.banks,t₁+t₂⟩

theorem multiplyThree_framed (fuel : List Unit) (a b c : List Bool)
    (la lb lc scratch target : Context) (banks : Product.Banks)
    (hBank : ∀ i, PEJ3FixedStack.Physical.Represents (banks.read i) [])
    (h₁ : Product.ticksBound a.length b.length ≤ fuel.length)
    (h₂ : Product.ticksBound (mul a b).length c.length ≤ fuel.length) :
    ∃ out, multiplyThree fuel (unsigned a la.past la.tail) (unsigned b lb.past lb.tail)
      (unsigned c lc.past lc.tail) (buffer scratch.past scratch.tail)
      (buffer target.past target.tail) banks = some out ∧
      out.target = placed (mul (mul a b) c) target.past target.tail ∧
      (∀ i, PEJ3FixedStack.Physical.Represents (out.banks.read i) []) ∧
      out.ticks ≤ Product.ticksBound a.length b.length +
        Product.ticksBound (mul a b).length c.length := by
  obtain ⟨ab,t₁,hAb,_,_,_,hWord,hClean,hClock⟩ := Threshold.multiply_framed fuel a b
    la.past la.tail lb.past lb.tail scratch.past scratch.tail banks hBank h₁
  obtain ⟨abc,t₂,hAbc,_,_,_,hOut,hBank',hClock'⟩ := Threshold.multiply_framed fuel (mul a b) c
    scratch.past (scratch.tail.drop ((mul a b).length+2)) lc.past lc.tail
    target.past target.tail ab.banks hClean h₂
  refine ⟨⟨abc.target,abc.banks,t₁+t₂⟩,?_,hOut,hBank',Nat.add_le_add hClock hClock'⟩
  unfold multiplyThree
  rw [hAb]
  simp only [bind, Option.bind]
  rw [hWord]
  change (Threshold.multiply fuel (unsigned (mul a b) scratch.past
    (scratch.tail.drop ((mul a b).length+2))) _ _ _ >>= _) = _
  rw [hAbc]
  rfl

structure Inputs where
  tauNumerator : Cursor
  tauDenominator : Cursor
  rangeTop : Cursor
  rangeDenominator : Cursor
  dotTop : Cursor
  dotDenominator : Cursor

structure Work (α : Type) where
  firstTarget : α
  targetProduct : α
  target : α
  firstBase : α
  base : α

def Work.buffers (w : Work Context) : Work Cursor :=
  ⟨buffer w.firstTarget.past w.firstTarget.tail,buffer w.targetProduct.past w.targetProduct.tail,
    buffer w.target.past w.target.tail,buffer w.firstBase.past w.firstBase.tail,
    buffer w.base.past w.base.tail⟩

structure Result where
  target : Cursor
  base : Cursor
  banks : Product.Banks
  productTicks : ℕ
  shiftTraffic : PEJ3PhysicalPrimitive.Traffic

def form (fuel : List Unit) (input : Inputs) (work : Work Cursor) (bank : Product.Banks) :
    Option Result := do
  let lhs ← multiplyThree fuel input.tauDenominator input.rangeTop input.dotTop
    work.firstTarget work.targetProduct bank
  let rhs ← multiplyThree fuel input.tauNumerator input.rangeDenominator input.dotDenominator
    work.firstBase work.base lhs.banks
  let target ← Threshold.shiftFrame [(),(),()] lhs.target work.target
  return ⟨target.target,rhs.target,rhs.banks,lhs.ticks+rhs.ticks,target.traffic⟩

def targetProduct (τ V D : RationalWord) : List Bool :=
  mul (mul τ.denominator (rangeTop V)) (rangeTop D)

def targetBits (τ V D : RationalWord) : List Bool := shift 3 (targetProduct τ V D)

def baseBits (τ V D : RationalWord) : List Bool :=
  mul (mul τ.numerator.2 V.denominator) D.denominator

def fixedClock (W : ℕ) : ℕ := Product.ticksBound (3*W) W

def Fits (τ V D : RationalWord) (W : ℕ) : Prop :=
  τ.numerator.2.length ≤ W ∧ τ.denominator.length ≤ W ∧
    V.numerator.2.length ≤ W ∧ V.denominator.length ≤ W ∧
    D.numerator.2.length ≤ W ∧ D.denominator.length ≤ W

private theorem ticksBound_mono {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) :
    Product.ticksBound a b ≤ Product.ticksBound A B := by
  unfold Product.ticksBound
  gcongr

def framedInputs (τ V D : RationalWord) (l : Work Context) (dotDenominator : Context) :
    Inputs :=
  ⟨unsigned τ.numerator.2 l.firstTarget.past l.firstTarget.tail,
   unsigned τ.denominator l.targetProduct.past l.targetProduct.tail,
   unsigned (rangeTop V) l.target.past l.target.tail,
   unsigned V.denominator l.firstBase.past l.firstBase.tail,
   unsigned (rangeTop D) l.base.past l.base.tail,
   unsigned D.denominator dotDenominator.past dotDenominator.tail⟩

set_option maxHeartbeats 800000 in
theorem form_framed (fuel : List Unit) (τ V D : RationalWord)
    (layout : Work Context) (dotDenominator : Context) (work : Work Context)
    (banks : Product.Banks) (W : ℕ)
    (hBank : ∀ i, PEJ3FixedStack.Physical.Represents (banks.read i) [])
    (hWidth : Fits τ V D W) (hFuel : fixedClock W ≤ fuel.length) :
    ∃ out, form fuel (framedInputs τ V D layout dotDenominator) work.buffers banks = some out ∧
      out.target = placed (targetBits τ V D) work.target.past work.target.tail ∧
      out.base = placed (baseBits τ V D) work.base.past work.base.tail ∧
      (∀ i, PEJ3FixedStack.Physical.Represents (out.banks.read i) []) ∧
      out.productTicks ≤ 4*fixedClock W ∧
      out.shiftTraffic = ⟨3*(targetProduct τ V D).length+13,
        (targetProduct τ V D).length+5,4*(targetProduct τ V D).length+18⟩ ∧
      (targetBits τ V D).length ≤ 5*W+3 ∧ (baseBits τ V D).length ≤ 5*W := by
  obtain ⟨hτn,hτd,hVn,hVd,hDn,hDd⟩ := hWidth
  have hV := (rangeTop_width V).trans (max_le hVn hVd)
  have hD := (rangeTop_width D).trans (max_le hDn hDd)
  have h₁ := mul_length_le τ.denominator (rangeTop V)
  have h₂ := mul_length_le τ.numerator.2 V.denominator
  have hb {a b : List Bool} (ha : a.length ≤ 3*W) (hb : b.length ≤ W) :
      Product.ticksBound a.length b.length ≤ fixedClock W := ticksBound_mono ha hb
  have hTA : Product.ticksBound τ.denominator.length (rangeTop V).length ≤ fixedClock W :=
    hb (by omega) hV
  have hTB : Product.ticksBound (mul τ.denominator (rangeTop V)).length
      (rangeTop D).length ≤ fixedClock W := hb (by omega) hD
  have hBA : Product.ticksBound τ.numerator.2.length V.denominator.length ≤ fixedClock W :=
    hb (by omega) hVd
  have hBB : Product.ticksBound (mul τ.numerator.2 V.denominator).length
      D.denominator.length ≤ fixedClock W := hb (by omega) hDd
  obtain ⟨left,hLeft,hLt,hBankL,hLticks⟩ := multiplyThree_framed fuel τ.denominator (rangeTop V)
    (rangeTop D) layout.targetProduct layout.target layout.base work.firstTarget work.targetProduct
    banks hBank (hTA.trans hFuel) (hTB.trans hFuel)
  obtain ⟨right,hRight,hRt,hBankR,hRticks⟩ := multiplyThree_framed fuel τ.numerator.2 V.denominator
    D.denominator layout.firstTarget layout.firstBase dotDenominator work.firstBase work.base
    left.banks hBankL (hBA.trans hFuel) (hBB.trans hFuel)
  have hShift := Threshold.shiftFrame_framed [(),(),()] (targetProduct τ V D)
    work.targetProduct.past
    (work.targetProduct.tail.drop ((targetProduct τ V D).length+2)) work.target.past work.target.tail
  refine ⟨⟨placed (targetBits τ V D) work.target.past work.target.tail,right.target,right.banks,
    left.ticks+right.ticks,⟨_,_,_⟩⟩,?_,rfl,hRt,hBankR,(by change left.ticks+right.ticks ≤ _; omega),rfl,?_,?_⟩
  · unfold form
    simp only [framedInputs,Work.buffers,hLeft,bind,Option.bind,hRight,hLt]
    have hShiftPlaced : Threshold.shiftFrame [(),(),()]
        (placed (targetProduct τ V D) work.targetProduct.past work.targetProduct.tail)
        (buffer work.target.past work.target.tail) = _ := hShift
    rw [show mul (mul τ.denominator (rangeTop V)) (rangeTop D) = targetProduct τ V D from rfl]
    rw [hShiftPlaced]
    rfl
  · unfold targetBits shift
    simp only [List.length_append,List.length_replicate]
    have h := mul_length_le (mul τ.denominator (rangeTop V)) (rangeTop D)
    unfold targetProduct
    omega
  · unfold baseBits
    have h := mul_length_le (mul τ.numerator.2 V.denominator) D.denominator
    omega

theorem ratio (τ V D : RationalWord) (hτ : 0 < τ.getValue)
    (hτd : 0 < value τ.denominator) (hVd : 0 < value V.denominator)
    (hDd : 0 < value D.denominator) :
    0 < value (targetBits τ V D) ∧ 0 < value (baseBits τ V D) ∧
      scoreTolerance τ.getValue V.getValue / max 1 D.getValue =
      (value (baseBits τ V D) : ℚ)/(value (targetBits τ V D) : ℚ) := by
  have hτn := positiveNumerator τ hτd hτ
  have hV : 0 < value (rangeTop V) := by
    by_contra! h
    have he := rangeTop_value V hVd
    rw [Nat.eq_zero_of_le_zero h] at he
    simp at he
    exact (not_le_of_gt (by norm_num : (0:ℚ) < 1)) (he ▸ le_max_left _ _)
  have hD : 0 < value (rangeTop D) := by
    by_contra! h
    have he := rangeTop_value D hDd
    rw [Nat.eq_zero_of_le_zero h] at he
    simp at he
    exact (not_le_of_gt (by norm_num : (0:ℚ) < 1)) (he ▸ le_max_left _ _)
  unfold targetBits targetProduct baseBits
  rw [shift_value, mul_value, mul_value, mul_value, mul_value]
  refine ⟨by positivity,by have hp := hτn.2; positivity,?_⟩
  have hTau : τ.getValue = (value τ.numerator.2 : ℚ) / (value τ.denominator : ℚ) := by
    simp only [RationalWord.getValue,PEJ3BirthValueTape.decodeSigned,PEJ3BitDivision.signedWord,
      hτn.1,Bool.false_eq_true,if_false,Int.cast_natCast]
  have hτdq : (0:ℚ) < value τ.denominator := by exact_mod_cast hτd
  have hVdq : (0:ℚ) < value V.denominator := by exact_mod_cast hVd
  have hDdq : (0:ℚ) < value D.denominator := by exact_mod_cast hDd
  have hVq : (0:ℚ) < value (rangeTop V) := by exact_mod_cast hV
  have hDq : (0:ℚ) < value (rangeTop D) := by exact_mod_cast hD
  rw [scoreTolerance,hTau,rangeTop_value V hVd,rangeTop_value D hDd]
  push_cast
  field_simp

end CoconutDecember.PEJ5WindowMachineTime.ScaleProducts

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleSearch

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3FramedHeadBitTime.Precision (rangeTop rangeSelect)
open PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3FixedTape.Threshold (Context unsigned placed)
open PEJ3ScratchStage (advanceOrigin advanceOrigin_at)
open J3

structure ClampResult where
  selected : Cursor
  denominator : Cursor
  reads : ℕ
  moves : ℕ

/-- Restore both source heads after comparison. In the clamped case the
numerator of max(1,x) and its denominator are the same restored cursor. -/
def clamp (num den : Cursor) : Option ClampResult := do
  let d ← advanceOrigin den
  let n ← advanceOrigin num
  let out ← PEJ3TapeCompare.run d n
  let (den',backD) ← PEJ3MaxTape.rewind out.left
  let (num',backN) ← PEJ3MaxTape.rewind out.right
  return ⟨if out.le then num' else den',den',
    2+2*out.readsPerHead+backD+backN,2+out.leftMoves+out.rightMoves+backD+backN⟩

private theorem rewindCompared (s : Bool) (bits : List Bool) (past tail : List Cell) :
    PEJ3MaxTape.rewind
      ⟨(bits.map Cell.bit).reverse ++ .sign s :: .origin :: past,.stop :: tail⟩ =
    some (⟨past,.origin :: (encodeWord (s,bits) ++ tail)⟩,bits.length+2) := by
  let cells := .sign s :: bits.map Cell.bit
  have ho : Cell.origin ∉ cells := by simp [cells]
  have hr := PEJ3MaxTape.rewind_frame cells past (.stop::tail) ho
  simpa only [cells,List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,
    List.length_cons,List.length_map,encodeWord,Nat.add_assoc,List.nil_append] using hr

def ClampResult.framed (r : RationalWord) (lp ln : Context) : ClampResult :=
  let top := if rangeSelect r then lp else ln
  ⟨unsigned (rangeTop r) top.past top.tail,unsigned r.denominator ln.past ln.tail,
    2+2*(max r.denominator.length r.numerator.2.length+2)+
      (r.denominator.length+2)+(r.numerator.2.length+2),
    2+(r.denominator.length+1)+(r.numerator.2.length+1)+
      (r.denominator.length+2)+(r.numerator.2.length+2)⟩

theorem clamp_framed (r : RationalWord) (lp ln : Context) (hDen : 0 < value r.denominator) :
    clamp ⟨lp.past,.origin::(encodeWord r.numerator++lp.tail)⟩
      (unsigned r.denominator ln.past ln.tail) = some (ClampResult.framed r lp ln) := by
  rw [clamp,Threshold.unsigned,Threshold.buffer,advanceOrigin_at,advanceOrigin_at]
  simp only [bind,Option.bind]
  rcases r with ⟨⟨negative,bits⟩,den⟩
  rw [PEJ3TapeCompare.run_framed]
  dsimp only
  rw [rewindCompared]
  dsimp only
  rw [rewindCompared]
  simp only [pure,ClampResult.framed,Threshold.unsigned,Threshold.buffer]
  congr 2
  change (if rangeSelect ⟨(negative,bits),den⟩ then
    (⟨lp.past,.origin::(encodeWord (negative,bits)++lp.tail)⟩ : Cursor) else _) = _
  by_cases takeNum : rangeSelect ⟨(negative,bits),den⟩ = true
  · have hInt := (PEJ3SignedCompare.le_iff (false,den) (negative,bits)).1 takeNum
    have hSign : negative = false := by
      cases hh : negative
      · rfl
      · have hp : (0:ℤ) < (value den : ℤ) := by exact_mod_cast hDen
        simp only [PEJ3SignedSubtract.decode, hh, Bool.false_eq_true, if_false, if_true] at hInt
        omega
    subst negative
    simp only [rangeTop,takeNum,if_true]
  · simp only [Bool.eq_false_iff.mpr takeNum, if_false, rangeTop, Bool.false_eq_true]

structure Controls where
  searchCap : ℕ
  fuel : List Unit
  rangeNumerator : Cursor
  rangeDenominator : Cursor
  dotNumerator : Cursor
  dotDenominator : Cursor
  tauNumerator : Cursor
  tauDenominator : Cursor
  markers : Cursor

structure Result where
  range : ClampResult
  dot : ClampResult
  formed : ScaleProducts.Result
  threshold : ThresholdSearch.Observed
  markers : ThresholdSearch.MarkerRead

/-- The comparator, product formation and threshold search all consume
the actual cursor returned immediately before them. -/
def run (ctrl : Controls) (work : ScaleProducts.Work Cursor) (bank : Product.Banks) :
    Option Result := do
  let r ← clamp ctrl.rangeNumerator ctrl.rangeDenominator
  let d ← clamp ctrl.dotNumerator ctrl.dotDenominator
  let formed ← ScaleProducts.form ctrl.fuel
    ⟨ctrl.tauNumerator,ctrl.tauDenominator,r.selected,r.denominator,d.selected,d.denominator⟩
    work bank
  let thresh ← ThresholdSearch.fromOrigins ctrl.searchCap .one formed.target formed.base ctrl.markers
  let marks ← ThresholdSearch.readCommitted thresh.final.markers
  return ⟨r,d,formed,thresh,marks⟩

structure Layout where
  τn : Context
  τd : Context
  Vn : Context
  Vd : Context
  Dn : Context
  Dd : Context

def Layout.controls (l : Layout) (τ V D : RationalWord) (cap : ℕ) (fuel : List Unit)
    (marks : Cursor) : Controls :=
  ⟨cap,fuel,⟨l.Vn.past,.origin::(encodeWord V.numerator++l.Vn.tail)⟩,
    unsigned V.denominator l.Vd.past l.Vd.tail,
    ⟨l.Dn.past,.origin::(encodeWord D.numerator++l.Dn.tail)⟩,
    unsigned D.denominator l.Dd.past l.Dd.tail,
    unsigned τ.numerator.2 l.τn.past l.τn.tail,unsigned τ.denominator l.τd.past l.τd.tail,marks⟩

set_option maxHeartbeats 1000000 in
theorem run_framed (τ V D : RationalWord) (l : Layout) (work : ScaleProducts.Work Context)
    (banks : Product.Banks) (W cap : ℕ) (reserve bp op stale : List Cell) (fuel : List Unit)
    (hBank : ∀ i, PEJ3FixedStack.Physical.Represents (banks.read i) [])
    (hWidth : ScaleProducts.Fits τ V D W) (hFuel : ScaleProducts.fixedClock W ≤ fuel.length)
    (hτ : 0 < τ.getValue)
    (hτd : 0 < value τ.denominator) (hVd : 0 < value V.denominator)
    (hDd : 0 < value D.denominator)
    (hBase : work.base.past = reserve++bp)
    (hCap : ThresholdSearch.tickBound (5*W+3) (5*W) 1 (5*W+3) ≤ cap)
    (hReserve : 5*W+3 ≤ reserve.length+1) :
    let e := ScalePrecision.exponent τ.getValue V.getValue D.getValue
    ∃ out, run (l.controls τ V D cap fuel ⟨.origin::op,stale⟩) work.buffers banks = some out ∧
      out.markers.markers = List.replicate e () ∧
      out.markers.front = ⟨.origin::op,List.replicate e (.bit true) ++ .stop::stale.drop (e+1)⟩ ∧
      out.formed.productTicks ≤ 4*ScaleProducts.fixedClock W ∧
      out.threshold.ticks ≤ ThresholdSearch.tickBound (5*W+3) (5*W) 1 (5*W+3) ∧
      out.markers.moves = 3*e+5 ∧ e ≤ 5*W+3 := by
  let lV := if rangeSelect V then l.Vn else l.Vd
  let lD := if rangeSelect D then l.Dn else l.Dd
  let prodLayout : ScaleProducts.Work Context := ⟨l.τn,l.τd,lV,l.Vd,lD⟩
  obtain ⟨formed,hform,htout,hbout,_,hticks,_,htlen,hblen⟩ :=
    ScaleProducts.form_framed fuel τ V D prodLayout l.Dd work banks W hBank hWidth hFuel
  let target := ScaleProducts.targetBits τ V D
  let base := ScaleProducts.baseBits τ V D
  have tick :
      ThresholdSearch.tickBound target.length base.length 1 target.length ≤
      ThresholdSearch.tickBound (5*W+3) (5*W) 1 (5*W+3) := by
    unfold ThresholdSearch.tickBound
    gcongr
  obtain ⟨ht,hb,hratio⟩ := ScaleProducts.ratio τ V D hτ hτd hVd hDd
  obtain ⟨observed,read,hfound,hread,hmarks,hfront,hclock,hmoves,hwidth⟩ :=
    ScalePrecision.searchFromOrigins τ.getValue V.getValue D.getValue hτ target base ht hb hratio cap
      work.target.past (work.target.tail.drop (target.length+2)) reserve bp
      (work.base.tail.drop (base.length+2)) op stale (tick.trans hCap) (htlen.trans hReserve)
  have receive : ThresholdSearch.fromOrigins cap .one formed.target formed.base
      ⟨.origin::op,stale⟩ = some observed := by
    rw [htout,hbout,hBase]
    exact hfound
  let rv := clamp_framed V l.Vn l.Vd hVd
  let rd := clamp_framed D l.Dn l.Dd hDd
  refine ⟨⟨ClampResult.framed V l.Vn l.Vd,ClampResult.framed D l.Dn l.Dd,formed,observed,read⟩,?_,hmarks,hfront,hticks,hclock.trans tick,hmoves,hwidth.trans htlen⟩
  unfold run Layout.controls
  rw [rv,rd]
  simp only [bind,Option.bind]
  change (ScaleProducts.form fuel (ScaleProducts.framedInputs τ V D prodLayout l.Dd)
    work.buffers banks >>= _) = _
  rw [hform]
  simp only [bind,Option.bind,receive,hread,pure]

end CoconutDecember.PEJ5WindowMachineTime.ScaleSearch

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleRoot

open PEJ3BitSubtract (value digit)
open PEJ3BitAdd (add add_value addScans)
open PEJ3BitMultiply (mul mul_value mulScans)
open PEJ3FramedHeadBitTime.Precision (fits fits_iff)

abbrev Word := List Bool

def twice (x : Word) : Word := false :: x

@[simp] theorem value_twice (x : Word) : value (twice x) = 2 * value x := by simp [twice,value,digit]

def order (x y : Word) : Ordering :=
  if fits x y then if fits y x then .eq else .lt else .gt

theorem order_lt (x y : Word) (h : value x < value y) : order x y = .lt := by
  simp only [order, fits_iff, if_pos h.le, if_neg (Nat.not_le_of_lt h)]

theorem order_eq (x y : Word) (h : value x = value y) : order x y = .eq := by
  simp only [order, fits_iff, h, le_rfl, if_true]

theorem order_gt (x y : Word) (h : value y < value x) : order x y = .gt := by
  simp only [order, fits_iff, if_neg (Nat.not_le_of_lt h)]

structure Endpoint where
  top : Word
  grid : Word
  deriving Repr, DecidableEq

def number (x : Word) : ℚ := value x
def Endpoint.upper (s : Endpoint) : ℚ := number s.top / number s.grid

@[simp] theorem number_twice (x : Word) : number (twice x) = 2 * number x := by
  simp [number]

@[simp] theorem number_add (x y : Word) : number (add x y) = number x + number y := by
  simp [number,add_value]

@[simp] theorem number_mul (x y : Word) : number (mul x y) = number x * number y := by
  simp [number,mul_value]

/-- Each successful strict test consumes one marker. The target is A times the
square of the current grid denominator, so shifting two bits supplies the next
square's target. The two directions of the unsigned comparison include high
zero padding and retain the exact-midpoint exit. -/
def bisect : List Unit → Word → Word → Word → Word → Endpoint
  | [], _, upper, grid, _ => ⟨upper,grid⟩
  | _ :: ticks, lower, upper, grid, target =>
    let mid := add lower upper
    let next := twice (twice target)
    match order (mul mid mid) next with
    | .eq => ⟨mid,twice grid⟩
    | .lt => bisect ticks mid (twice upper) (twice grid) next
    | .gt => bisect ticks (twice lower) mid (twice grid) next

private theorem halves {L U δ : ℚ} {n : Nat}
    (notDone : ∀ i < n+1, δ < (U-L)/(2:ℚ)^i) :
    (∀ i < n, δ < (U-(L+U)/2)/(2:ℚ)^i) ∧
    (∀ i < n, δ < ((L+U)/2-L)/(2:ℚ)^i) := by
  constructor <;> intro i hi <;> have h := notDone (i+1) (Nat.succ_lt_succ hi) <;>
    rw [pow_succ, ← div_div] at h <;> convert h using 1 <;> ring

theorem bisect_upper (ticks : List Unit) (l u g r : Word) (A δ L U : ℚ)
    (hg : 0 < number g) (hl : number l / number g = L)
    (hu : number u / number g = U) (hr : number r = A * (number g)^2)
    (notDone : ∀ i < ticks.length, δ < (U-L)/(2:ℚ)^i) :
    (bisect ticks l u g r).upper = (J4.sqrtBracket A δ L U ticks.length).2 := by
  induction ticks generalizing l u g r L U with
  | nil => exact hu
  | cons tick ticks ih =>
    let m := add l u
    let sq := mul m m
    let target := twice (twice r)
    have hm : number m / number (twice g) = (L+U)/2 := by
      rw [← hl, ← hu, number_twice, ← add_div, div_div, mul_comm (number g) 2]
      simp [m]
    have hg' : 0 < number (twice g) := by rw [number_twice]; positivity
    have hr' : number target = A * (number (twice g))^2 := by
      simp [target,hr]; ring
    have halved (x : Word) : number (twice x) / number (twice g) = number x / number g := by
      rw [number_twice,number_twice]; ring
    have hsq : number sq = ((L+U)/2)^2 * (number (twice g))^2 := by
      have hm' := (div_eq_iff hg'.ne').1 hm
      rw [show number sq = number m * number m by simp [sq], hm']; ring
    have wireLT : value sq < value target ↔ ((L+U)/2)^2 < A := by

      have c : (number sq < number target) ↔ ((L+U)/2)^2 < A := by rw [hsq,hr',mul_lt_mul_iff_left₀ (sq_pos_of_pos hg')]
      simpa only [number,Nat.cast_lt] using c
    have wireEQ : value sq = value target ↔ ((L+U)/2)^2 = A := by
      have c : (number sq = number target) ↔ ((L+U)/2)^2 = A := by rw [hsq,hr',mul_left_inj' (pow_ne_zero 2 hg'.ne')]
      simpa only [number,Nat.cast_inj] using c
    have hs := halves notDone
    have hwide := notDone 0 (by simp)
    simp only [pow_zero,div_one] at hwide
    simp only [List.length_cons, J4.sqrtBracket,if_neg (not_le_of_gt hwide)]
    change (match order sq target with
      | .eq => (⟨m,twice g⟩ : Endpoint)
      | .lt => bisect ticks m (twice u) (twice g) target
      | .gt => bisect ticks (twice l) m (twice g) target).upper = _
    rcases lt_trichotomy (value sq) (value target) with h | h | h
    · have hlt := wireLT.mp h
      rw [order_lt _ _ h, if_neg (ne_of_lt hlt), if_pos hlt]
      exact ih _ _ _ _ _ _ hg' hm ((halved u).trans hu) hr' hs.1
    · have heq := wireEQ.mp h
      rw [order_eq _ _ h, if_pos heq]
      exact hm
    · have he : ¬ ((L+U)/2)^2 = A := fun hh => (ne_of_gt h) (wireEQ.mpr hh)
      have hn : ¬ ((L+U)/2)^2 < A := fun hh => (not_lt_of_gt h) (wireLT.mpr hh)
      rw [order_gt _ _ h, if_neg he, if_neg hn]
      exact ih _ _ _ _ _ _ hg' ((halved l).trans hl) hm hr' hs.2

def run (markers : List Unit) (d : Word) : Endpoint := bisect markers [true] (add d [true]) [true] d

theorem run_upper (markers : List Unit) (width : Word) (tol bound : ℚ)
    (hf : markers.length = PEJ3ScaleBits.scaleFuel (value width) tol bound) :
    (run markers width).upper = J3.scaleDen (value width) (J3.scaleWidth tol bound) := by
  let δ := J3.scaleWidth tol bound
  have hδ : 0 < δ := by dsimp [δ,J3.scaleWidth,J5.rowUnit]; positivity
  have hbefore (i : Nat) (hi : i < markers.length) :
      δ < (((value width : Nat) : ℚ)+1-1)/(2:ℚ)^i := by
    apply lt_of_not_ge
    intro h
    have small := (J4.bisectionFuel_le_iff δ 1 ((value width:ℚ)+1) i hδ).2 h
    change PEJ3ScaleBits.scaleFuel (value width) tol bound ≤ i at small
    omega
  have hu : number [true] = 1 := by decide
  have h := bisect_upper markers [true] (add width [true]) [true] width
    (value width) δ 1 ((value width : ℚ)+1) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
    (by rw [number_add,hu,div_one]; rfl) (by rw [hu]; simp [number]) hbefore
  simpa only [run, J3.scaleDen, hf, PEJ3ScaleBits.scaleFuel] using h

theorem run_reciprocal (markers : List Unit) (width : Word) (tol bound : ℚ)
    (hf : markers.length = PEJ3ScaleBits.scaleFuel (value width) tol bound) :
    number (run markers width).grid / number (run markers width).top =
      J3.headScale (value width) tol bound := by
  rw [J3.headScale, ← run_upper markers width tol bound hf, Endpoint.upper, one_div_div]

end CoconutDecember.PEJ5WindowMachineTime.ScaleRoot

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3BitAdd (add add_value)
open PEJ3BitMultiply (mul)
open PEJ3FixedTape
open PEJ3PhysicalHorner
open PEJ3FixedStack.Physical (Represents)
open PEJ3ScratchStage (advanceOrigin advanceOrigin_at)
open PEJ3FramedHeadBitTime.Precision (fits)
open PEJ3FixedTape.Threshold (unsigned placed buffer shiftFrame)
open PEJ3PhysicalPrimitive (Traffic)

/-- Untouched frame context can include arbitrary preceding and stale cells. -/
def Frame (bits : Word) (c : Cursor) : Prop := ∃ p t, c = unsigned bits p t
def Buffer (c : Cursor) : Prop := ∃ p t, c = buffer p t

theorem Frame.bufferOf {bits : Word} {c : Cursor} (h : Frame bits c) : Buffer c := by
  obtain ⟨p,t,rfl⟩ := h
  exact ⟨p,_,rfl⟩

def traffic (s : Traffic) := s.reads+s.writes+s.moves

private theorem rewind_after_compare (x : Word) (p t : List Cell) :
    PEJ3MaxTape.rewind ⟨(x.map Cell.bit).reverse ++ .sign false :: .origin :: p, .stop :: t⟩ =
      some (unsigned x p t, x.length+2) := by
  have h := PEJ3MaxTape.rewind_frame (.sign false :: x.map Cell.bit) p (.stop :: t) (by simp)
  simpa [unsigned,buffer,encodeWord,List.reverse_cons,List.append_assoc] using h

structure Comparison where
  left : Cursor
  right : Cursor
  le : Bool
  charge : Nat

def compareAt (left right : Cursor) : Option Comparison := do
  let x ← advanceOrigin left
  let y ← advanceOrigin right
  let comp ← PEJ3TapeCompare.run x y
  let (x,backX) ← PEJ3MaxTape.rewind comp.left
  let (y,backY) ← PEJ3MaxTape.rewind comp.right
  return ⟨x,y,comp.le,4+2*comp.readsPerHead+comp.leftMoves+comp.rightMoves+2*(backX+backY)⟩

theorem compareAt_framed (x y : Word) (p t q s : List Cell) :
    compareAt (unsigned x p t) (unsigned y q s) =
      some ⟨unsigned x p t,unsigned y q s,fits x y,
        4+2*(max x.length y.length+2)+(x.length+1)+(y.length+1)+2*((x.length+2)+(y.length+2))⟩ := by
  unfold compareAt
  simp only [unsigned,buffer,advanceOrigin_at,bind,Option.bind]
  rw [PEJ3TapeCompare.run_framed]
  dsimp only
  rw [rewind_after_compare]
  dsimp only
  rw [rewind_after_compare]
  rfl

structure Compared where
  square : Cursor
  target : Cursor
  branch : Ordering
  charge : Nat

/-- Two restored finite-state scans distinguish an exact midpoint from
both strict sides even for noncanonical magnitudes. -/
def orderAt (square target : Cursor) : Option Compared := do
  let first ← compareAt square target
  let other ← compareAt first.right first.left
  return ⟨other.right,other.left,if first.le then if other.le then .eq else .lt else .gt,
    first.charge+other.charge⟩

theorem orderAt_framed {x y : Word} {a b : Cursor} (ha : Frame x a) (hb : Frame y b) :
    ∃ out, orderAt a b = some out ∧ out.square = a ∧ out.target = b ∧
      out.branch = order x y ∧ out.charge ≤ 16*max x.length y.length+36 := by
  obtain ⟨p,t,rfl⟩ := ha
  obtain ⟨q,s,rfl⟩ := hb
  unfold orderAt
  rw [compareAt_framed]
  dsimp only [bind,Option.bind]
  rw [compareAt_framed]
  refine ⟨_,rfl,rfl,rfl,rfl,?_⟩
  dsimp only
  omega

theorem addAt_framed {l u : Word} {a b out : Cursor} (ha : Frame l a) (hb : Frame u b)
    (ho : Buffer out) :
    ∃ ret, Add.runAtOrigin a b out false false = some ret ∧
      ret.leftInput = a ∧ ret.rightInput = b ∧ Frame (add l u) ret.output ∧
      ret.entryReads+ret.entryWrites+ret.arithmetic.leftReads+ret.arithmetic.rightReads+
        ret.arithmetic.outputWrites+ret.totalMoves ≤ 9*max l.length u.length+31 := by
  obtain ⟨p,t,rfl⟩ := ha
  obtain ⟨q,s,rfl⟩ := hb
  obtain ⟨v,w,rfl⟩ := ho
  have h := Add.runAtOrigin_framed l u false false false false p t q s v w
  change Add.runAtOrigin (unsigned l p t) (unsigned u q s) (buffer v w) false false = _ at h
  refine ⟨_,h,rfl,rfl,⟨_,_,rfl⟩,?_⟩
  have hm := Add.runAtOrigin_moves_le l u false false false p t q s v w h
  dsimp only at hm ⊢
  have hw := PEJ3BitAdd.add_length_le l u
  change 5 + 1 + (max l.length u.length + 1) + (max l.length u.length + 1) +
    ((add l u).length + 1) + _ ≤ _
  omega

theorem shiftAt_framed (zs : List Unit) {x : Word} {a b : Cursor} (ha : Frame x a) (hb : Buffer b) :
    ∃ out, shiftFrame zs a b = some out ∧ out.source = a ∧
      Frame (List.replicate zs.length false ++ x) out.target ∧
      traffic out.traffic ≤ 8*x.length+4*zs.length+24 := by
  obtain ⟨p,t,rfl⟩ := ha
  obtain ⟨q,s,rfl⟩ := hb
  refine ⟨_,Threshold.shiftFrame_framed zs x p t q s,rfl,⟨q,_,rfl⟩,?_⟩
  dsimp [traffic]
  omega

theorem productAt_framed (fuel : List Unit) {x y : Word} {a b tgt : Cursor}
    {banks : Product.Banks} (ha : Frame x a) (hb : Frame y b) (ht : Buffer tgt)
    (hbanks : ∀ i, Represents (banks.read i) [])
    (hclock : Product.ticksBound x.length y.length ≤ fuel.length) :
    ∃ prod ticks, Threshold.multiply fuel a b tgt banks = some (prod,ticks) ∧
      prod.acc = a ∧ prod.score = b ∧ Frame (mul x y) prod.target ∧
      (∀ i, Represents (prod.banks.read i) []) ∧ ticks ≤ Product.ticksBound x.length y.length := by
  obtain ⟨p,t,rfl⟩ := ha
  obtain ⟨q,s,rfl⟩ := hb
  obtain ⟨v,w,rfl⟩ := ht
  obtain ⟨prod,ticks,h,_,h₁,h₂,h₃,h₄,h₅⟩ := Threshold.multiply_framed fuel x y p t q s v w banks hbanks hclock
  exact ⟨prod,ticks,h,h₁,h₂,⟨v,_,h₃⟩,h₄,h₅⟩

end CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitAdd (add)
open PEJ3BitMultiply (mul)
open PEJ3PhysicalHorner
open PEJ3FixedTape
open PEJ3FixedStack.Physical (Represents)
open PEJ3FixedTape.Threshold (shiftFrame multiply)

structure Tapes where
  lower : Cursor
  upper : Cursor
  grid : Cursor
  target : Cursor
  midpoint : Cursor
  copy : Cursor
  square : Cursor
  shiftedTarget : Cursor
  shiftedGrid : Cursor
  shiftedEnd : Cursor
  banks : Product.Banks

structure Ready (s : Tapes) (l u g r : Word) : Prop where
  lower : Frame l s.lower
  upper : Frame u s.upper
  grid : Frame g s.grid
  target : Frame r s.target
  midpoint : Buffer s.midpoint
  copy : Buffer s.copy
  square : Buffer s.square
  shiftedTarget : Buffer s.shiftedTarget
  shiftedGrid : Buffer s.shiftedGrid
  shiftedEnd : Buffer s.shiftedEnd
  clean : ∀ i, Represents (s.banks.read i) []

structure Next where
  tapes : Tapes
  branch : Ordering
  charge : Nat

def addCharge (a : Add.OriginResult) : Nat :=
  a.entryReads+a.entryWrites+a.arithmetic.leftReads+a.arithmetic.rightReads+
    a.arithmetic.outputWrites+a.totalMoves

/-- The ten live cursor roles are permuted at each branch. Multiplication
reads the freshly produced midpoint and its distinct copy, and the trial
comparison reads its returned square and the two-bit-shifted live target.
Every destination is recycled from a previous source or scratch buffer. -/
def step (clock : List Unit) (s : Tapes) : Option Next := do
  let a ← Add.runAtOrigin s.lower s.upper s.midpoint false false
  let c ← shiftFrame [] a.output s.copy
  let (p,ticks) ← multiply clock c.source c.target s.square s.banks
  let r ← shiftFrame [(),()] s.target s.shiftedTarget
  let g ← shiftFrame [()] s.grid s.shiftedGrid
  let cmp ← orderAt p.target r.target
  let right := cmp.branch = .lt
  let e ← shiftFrame [()] (if right then a.rightInput else a.leftInput) s.shiftedEnd
  let next : Tapes := ⟨if right then p.acc else e.target,if right then e.target else p.acc,
    g.target,cmp.target,if right then a.leftInput else a.rightInput,p.score,cmp.square,
    r.source,g.source,e.source,p.banks⟩
  return ⟨next,cmp.branch,addCharge a+traffic c.traffic+ticks+traffic r.traffic+
    traffic g.traffic+cmp.charge+traffic e.traffic+2⟩

def nextLower (o : Ordering) (l m : Word) := if o = .lt then m else twice l
def nextUpper (o : Ordering) (u m : Word) := if o = .lt then twice u else m

def stepBound (W : Nat) : Nat := Product.ticksBound (W+1) (W+1)+110*W+250

theorem step_framed (clock : List Unit) (s : Tapes) (l u g r : Word) (W : Nat)
    (hs : Ready s l u g r) (hl : l.length ≤ W) (hu : u.length ≤ W)
    (hg : g.length ≤ W) (hr : r.length ≤ W)
    (hclock : Product.ticksBound (W+1) (W+1) ≤ clock.length) :
    let m := add l u
    let next := twice (twice r)
    ∃ out, step clock s = some out ∧ out.branch = order (mul m m) next ∧
      Ready out.tapes (nextLower out.branch l m) (nextUpper out.branch u m) (twice g) next ∧
      out.charge ≤ stepBound W := by
  dsimp only
  let m := add l u
  let next := twice (twice r)
  have hm : m.length ≤ W+1 := (PEJ3BitAdd.add_length_le _ _).trans (Nat.succ_le_succ (max_le hl hu))
  have hsq : (mul m m).length ≤ 3*(W+1) := (PEJ3BitMultiply.mul_length_le _ _).trans (by omega)
  have hn : next.length ≤ W+2 := by simpa [next,twice] using hr
  obtain ⟨a,ha,hal,hau,ham,hac⟩ := addAt_framed hs.lower hs.upper hs.midpoint
  change Frame m a.output at ham
  change addCharge a ≤ _ at hac
  obtain ⟨c,hc,hcs,hct,hcc⟩ := shiftAt_framed [] ham hs.copy
  change Frame m c.target at hct
  have hca : Frame m c.source := hcs.symm ▸ ham
  have clockM := FactorProduct.ticksBound_mono hm hm
  obtain ⟨p,ticks,hp,hpa,hpb,hpt,hclean,hpc⟩ :=
    productAt_framed clock hca hct hs.square hs.clean (clockM.trans hclock)
  have hmid : Frame m p.acc := hpa.symm ▸ hca
  have hcopy : Buffer p.score := hpb.symm ▸ hct.bufferOf
  obtain ⟨rt,hrt,hrs,hrv,hrc⟩ := shiftAt_framed [(),()] hs.target hs.shiftedTarget
  change Frame next rt.target at hrv
  obtain ⟨gt,hgt,hgs,hgv,hgc⟩ := shiftAt_framed [()] hs.grid hs.shiftedGrid
  change Frame (twice g) gt.target at hgv
  obtain ⟨cmp,hcmp,hxs,hxt,hbr,hcmpc⟩ := orderAt_framed hpt hrv
  have hcTarget : Frame next cmp.target := hxt.symm ▸ hrv
  have hcSquare : Buffer cmp.square := hxs.symm ▸ hpt.bufferOf
  have hleft : Frame l a.leftInput := hal.symm ▸ hs.lower
  have hright : Frame u a.rightInput := hau.symm ▸ hs.upper
  let right := cmp.branch = .lt
  let endWord := if right then u else l
  have hSrc : Frame endWord (if right then a.rightInput else a.leftInput) := by
    by_cases h : right <;> simp [endWord,h,hright,hleft]
  have heWidth : endWord.length ≤ W := by by_cases h : right <;> simp [endWord,h,hl,hu]
  obtain ⟨e,he,hes,hev,hec⟩ := shiftAt_framed [()] hSrc hs.shiftedEnd
  change Frame (twice endWord) e.target at hev
  unfold step
  rw [ha]
  dsimp only [bind,Option.bind]
  rw [hc]
  dsimp only
  rw [hp]
  dsimp only
  rw [hrt]
  dsimp only
  rw [hgt]
  dsimp only
  rw [hcmp]
  dsimp only
  rw [he]
  refine ⟨_,rfl,hbr,?_,?_⟩
  · refine ⟨?_,?_,hgv,hcTarget,?_,hcopy,hcSquare,hrs.symm ▸ hs.target.bufferOf,
      hgs.symm ▸ hs.grid.bufferOf,hes.symm ▸ hSrc.bufferOf,hclean⟩
    · by_cases h : right
      · simpa [right] using (show Frame (nextLower cmp.branch l m)
          (if right then p.acc else e.target) by simpa [nextLower,← show right = (cmp.branch = .lt) from rfl,h] using hmid)
      · simpa [nextLower,right] using (show Frame (if right then m else twice l)
          (if right then p.acc else e.target) by simpa [endWord,h] using hev)
    · by_cases h : right
      · change Frame (if right then twice u else m) (if right then e.target else p.acc)
        simpa [endWord,h] using hev
      · change Frame (if right then twice u else m) (if right then e.target else p.acc)
        simpa [h] using hmid
    · change Buffer (if right then a.leftInput else a.rightInput)
      by_cases h : right <;> simp [h,hleft.bufferOf,hright.bufferOf]
  · change addCharge a + traffic c.traffic + ticks + traffic rt.traffic +
      traffic gt.traffic + cmp.charge + traffic e.traffic + 2 ≤ stepBound W
    simp only [List.length_cons,List.length_nil] at hcc hrc hgc hec
    unfold stepBound
    omega

end CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalHorner
open PEJ3FixedTape
open PEJ3FixedStack.Physical (Represents)
open PEJ3BitAdd (add)
open PEJ3BitMultiply (mul)
open PEJ3BitSubtract (value)

structure Finished where
  tapes : Tapes
  markers : Cursor
  used : Nat
  charge : Nat

/-- Only the current marker is inspected. Exact equality returns at the
next marker without touching the unused suffix. Each recursive return
reuses all ten live tapes and counts the child call's recorded traffic. -/
def walk (clock : List Unit) : List Cell → List Cell → Tapes → Option Finished
  | .stop :: rest, past, s => some ⟨s,⟨past,.stop::rest⟩,0,1⟩
  | .bit true :: rest, past, s => do
    let out ← step clock s
    let past' := .bit true :: past
    if out.branch = .eq then
      return ⟨out.tapes,⟨past',rest⟩,1,out.charge+3⟩
    let last ← walk clock rest past' out.tapes
    return {last with used := last.used+1, charge := out.charge+3+last.charge}
  | _, _, _ => none

def marks (n : Nat) (suffix : List Cell) := List.replicate n (Cell.bit true) ++ .stop :: suffix

private theorem stepBound_mono {a b : Nat} (h : a ≤ b) : stepBound a ≤ stepBound b := by
  unfold stepBound
  exact Nat.add_le_add_right (Nat.add_le_add
    (FactorProduct.ticksBound_mono (Nat.succ_le_succ h) (Nat.succ_le_succ h))
    (Nat.mul_le_mul_left _ h)) _

theorem walk_framed (clock fuel : List Unit) (s : Tapes) (l u g r : Word)
    (p tail : List Cell) (W : Nat) (hs : Ready s l u g r)
    (hl : l.length ≤ W) (hu : u.length ≤ W) (hg : g.length ≤ W) (hr : r.length ≤ W)
    (hc : Product.ticksBound (W+2*fuel.length+1) (W+2*fuel.length+1) ≤ clock.length) :
    ∃ out, walk clock (marks fuel.length tail) p s = some out ∧
      Frame (bisect fuel l u g r).top out.tapes.upper ∧ Frame (bisect fuel l u g r).grid out.tapes.grid ∧
      (∀ i, Represents (out.tapes.banks.read i) []) ∧ out.used ≤ fuel.length ∧
      out.markers = ⟨List.replicate out.used (.bit true) ++ p, marks (fuel.length-out.used) tail⟩ ∧
      out.charge ≤ fuel.length * (stepBound (W+2*fuel.length)+3)+1 := by
  induction fuel generalizing s l u g r p W with
  | nil => exact ⟨_,rfl,hs.upper,hs.grid,hs.clean,by simp,rfl,by simp⟩
  | cons tick fuel ih =>
    let m := add l u
    let next := twice (twice r)
    let direction := order (mul m m) next
    have hMono : W+1 ≤ W+2*(fuel.length+1)+1 := by omega
    obtain ⟨front,hf,he,ready,hcost⟩ := step_framed clock s l u g r W hs hl hu hg hr
      ((FactorProduct.ticksBound_mono hMono hMono).trans hc)
    change front.branch = direction at he
    change Ready front.tapes (nextLower front.branch l m) (nextUpper front.branch u m) (twice g) next at ready
    have hm : m.length ≤ W+2 := (PEJ3BitAdd.add_length_le _ _).trans (by omega)
    have hnl : (nextLower front.branch l m).length ≤ W+2 := by
      unfold nextLower
      split
      · exact hm
      · simp [twice]; omega
    have hnu : (nextUpper front.branch u m).length ≤ W+2 := by
      unfold nextUpper
      split
      · simp [twice]; omega
      · exact hm
    have hng : (twice g).length ≤ W+2 := by simp [twice]; omega
    have hnr : next.length ≤ W+2 := by simpa [next,twice] using hr
    have hW : W+2+2*fuel.length = W+2*(fuel.length+1) := by omega
    have hclock : Product.ticksBound (W+2+2*fuel.length+1) (W+2+2*fuel.length+1) ≤ clock.length := by
      simpa only [hW,List.length_cons] using hc
    have hfBound := hcost.trans (stepBound_mono (by omega : W ≤ W+2*(fuel.length+1)))
    have hp : marks (tick::fuel).length tail = .bit true :: marks fuel.length tail := by
      simp only [marks,List.length_cons,List.replicate_succ,List.cons_append]
    rw [hp,walk,hf]
    dsimp only [bind,Option.bind]
    by_cases hEq : front.branch = .eq
    · rw [if_pos hEq]
      have hd : direction = .eq := he.symm.trans hEq
      have hh : bisect (tick::fuel) l u g r = ⟨m,twice g⟩ := by
        change (match direction with | .eq => _ | .lt => _ | .gt => _) = _
        rw [hd]
      rw [hh]
      refine ⟨_,rfl,?_,ready.grid,ready.clean,by simp,by simp [marks],?_⟩
      · simpa only [hEq,nextUpper,reduceCtorEq,if_false] using ready.upper
      · change front.charge+3 ≤ (fuel.length+1)*(stepBound (W+2*(fuel.length+1))+3)+1
        rw [Nat.succ_mul]
        omega
    · rw [if_neg hEq]
      obtain ⟨out,ho,ht,hg',hclean,hused,hcur,hcost'⟩ :=
        ih front.tapes (nextLower front.branch l m) (nextUpper front.branch u m)
          (twice g) next (.bit true::p) (W+2) ready hnl hnu hng hnr hclock
      rw [ho]
      have hh : bisect (tick::fuel) l u g r =
          bisect fuel (nextLower front.branch l m) (nextUpper front.branch u m) (twice g) next := by
        change (match direction with | .eq => _ | .lt => _ | .gt => _) = _
        rw [← he]
        cases hb : front.branch with
        | lt => rfl
        | eq => exact False.elim (hEq hb)
        | gt => rfl
      rw [hh]
      refine ⟨_,rfl,ht,hg',hclean,Nat.succ_le_succ hused,?_,?_⟩
      · change out.markers = ⟨List.replicate (out.used+1) _ ++ p,marks ((fuel.length+1)-(out.used+1)) tail⟩
        simpa only [List.replicate_succ',List.append_assoc,List.singleton_append,Nat.add_sub_add_right] using hcur
      · change front.charge+3+out.charge ≤ (fuel.length+1)*(stepBound (W+2*(fuel.length+1))+3)+1
        rw [hW] at hcost'
        rw [Nat.succ_mul]
        omega

end CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3TapeWrite (writeCells)
open PEJ3ScratchStage (advanceOrigin advanceOrigin_at)
open PEJ3PhysicalHorner
open PEJ3FixedTape
open PEJ3FixedStack.Physical (Represents)
open PEJ3BitAdd (add)
open PEJ3BitSubtract (value)

/-- The constant's digits are fixed in the program. Each emitted cell is
written and the cursor rewinds to its own origin. -/
def emitConstant (bits : Word) (dst : Cursor) : Option (Cursor × Nat) := do
  let begun ← advanceOrigin dst
  let (endPos,steps) := writeCells (encodeWord (false,bits)) begun
  let (back,cost) ← PEJ3MaxTape.rewind endPos
  return (back,2+2*steps+2*cost)

theorem emitConstant_framed (bits : Word) (dst : Cursor) (h : Buffer dst) :
    ∃ target steps, emitConstant bits dst = some (target,steps) ∧
      Frame bits target ∧ steps = 4*bits.length+12 := by
  obtain ⟨p,t,rfl⟩ := h
  simp only [emitConstant,Threshold.buffer,advanceOrigin_at,bind,Option.bind,
    PEJ3TapeWrite.writeCells_spec,PEJ3MaxTape.rewind_frame _ _ _ (PEJ3ScoreTape.origin_not_mem_encodeWord _)]
  refine ⟨_,_,rfl,⟨p,_,rfl⟩,?_⟩
  simp only [PEJ3ScoreTape.encodeWord_length]
  omega

structure Initial (s : Tapes) (width : Word) : Prop where
  lower : Buffer s.lower
  upper : Buffer s.upper
  grid : Buffer s.grid
  target : Frame width s.target
  midpoint : Buffer s.midpoint
  copy : Buffer s.copy
  square : Buffer s.square
  shiftedTarget : Buffer s.shiftedTarget
  shiftedGrid : Buffer s.shiftedGrid
  shiftedEnd : Buffer s.shiftedEnd
  clean : ∀ i, Represents (s.banks.read i) []

def initTapes (s : Tapes) : Option (Tapes × Nat) := do
  let (one,c₁) ← emitConstant [true] s.lower
  let (unitGrid,c₂) ← emitConstant [true] s.grid
  let upper ← Add.runAtOrigin s.target one s.upper false false
  return ({s with lower := upper.rightInput, grid := unitGrid, upper := upper.output, target := upper.leftInput},
    c₁+c₂+addCharge upper)

theorem initTapes_framed (s : Tapes) (width : Word) (hs : Initial s width) :
    ∃ start charge, initTapes s = some (start,charge) ∧ Ready start [true] (add width [true]) [true] width ∧
      start.target = s.target ∧ charge ≤ 9*width.length+72 := by
  obtain ⟨one,c₁,h₁,f₁,cost₁⟩ := emitConstant_framed [true] s.lower hs.lower
  obtain ⟨unitGrid,c₂,h₂,f₂,cost₂⟩ := emitConstant_framed [true] s.grid hs.grid
  obtain ⟨u,hu,ht,hOne,hw,cost₃⟩ := addAt_framed hs.target f₁ hs.upper
  unfold initTapes
  rw [h₁]
  dsimp only [bind,Option.bind]
  rw [h₂]
  dsimp only
  rw [hu]
  refine ⟨_,_,rfl,⟨hOne.symm ▸ f₁,hw,f₂,ht.symm ▸ hs.target,hs.midpoint,hs.copy,
    hs.square,hs.shiftedTarget,hs.shiftedGrid,hs.shiftedEnd,hs.clean⟩,ht,?_⟩
  change addCharge u ≤ _ at cost₃
  simp only [List.length_cons,List.length_nil] at cost₁ cost₂ cost₃
  omega

def head (clock : List Unit) (markers : Cursor) (s : Tapes) : Option Finished := do
  let (started, setup) ← initTapes s
  let finish ← walk clock markers.right markers.left started
  return {finish with charge := setup+finish.charge}

private theorem bisect_positive (f : List Unit) (l u g r : Word)
    (hl : 0 < value l) (hu : 0 < value u) (hg : 0 < value g) :
    0 < value (bisect f l u g r).top ∧ 0 < value (bisect f l u g r).grid := by
  induction f generalizing l u g r with
  | nil => exact ⟨hu,hg⟩
  | cons tick fuel ih =>
    have hm : 0 < value (add l u) := by rw [PEJ3BitAdd.add_value]; omega
    have hg' : 0 < value (twice g) := by rw [value_twice]; omega
    cases hd : order (PEJ3BitMultiply.mul (add l u) (add l u)) (twice (twice r)) with
    | eq => simpa only [bisect,hd] using And.intro hm hg'
    | lt =>
      simp only [bisect,hd]
      exact ih _ _ _ _ hm (by rw [value_twice]; omega) hg'
    | gt =>
      simp only [bisect,hd]
      exact ih _ _ _ _ (by rw [value_twice]; omega) hm hg'

theorem head_framed (clock fuel : List Unit) (s : Tapes) (width : Word) (p t : List Cell)
    (tol bound : ℚ) (hs : Initial s width)
    (hf : fuel.length = PEJ3ScaleBits.scaleFuel (value width) tol bound)
    (hc : Product.ticksBound (width.length+2+2*fuel.length+1)
      (width.length+2+2*fuel.length+1) ≤ clock.length) :
    ∃ out num den, head clock ⟨p, marks fuel.length t⟩ s = some out ∧
      Frame num out.tapes.grid ∧ Frame den out.tapes.upper ∧ 0 < value num ∧ 0 < value den ∧
      number num / number den = J3.headScale (value width) tol bound ∧
      (∀ i, Represents (out.tapes.banks.read i) []) ∧ out.used ≤ fuel.length ∧
      out.markers = ⟨List.replicate out.used (.bit true) ++ p, marks (fuel.length-out.used) t⟩ ∧
      out.charge ≤ 9*width.length+72 + fuel.length*(stepBound (width.length+2+2*fuel.length)+3)+1 := by
  obtain ⟨start,cost,hinit,ready,_,costInit⟩ := initTapes_framed s width hs
  have hu : (add width [true]).length ≤ width.length+2 :=
    (PEJ3BitAdd.add_length_le _ _).trans (by simp)
  obtain ⟨out,ho,hDen,hNum,hclean,hused,hcur,hcost⟩ :=
    walk_framed clock fuel start [true] (add width [true]) [true] width p t (width.length+2)
      ready (by simp) hu (by simp) (by omega) hc
  have one : 0 < value [true] := by decide
  have uPos : 0 < value (add width [true]) := by rw [PEJ3BitAdd.add_value]; omega
  obtain ⟨hd,hn⟩ := bisect_positive fuel [true] (add width [true]) [true] width one uPos one
  unfold head
  rw [hinit]
  dsimp only [bind,Option.bind]
  rw [ho]
  exact ⟨_,_,_,rfl,hNum,hDen,hn,hd,run_reciprocal fuel width tol bound hf,hclean,hused,hcur,by dsimp only; omega⟩


end CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

open PEJ3ScoreTape (Cell Cursor)
open PEJ3ScratchStage (advanceOrigin advanceOrigin_at)
open PEJ3TapeWrite (writeCells writeRight writeCells_spec writeRight_spec)
open PEJ3FixedTape.Threshold (buffer)

def markCells (n : Nat) : List Cell := List.replicate n (.bit true) ++ [.stop]

private theorem marks_as (n : Nat) (t : List Cell) : marks n t = markCells n ++ t := by
  simp [marks,markCells,List.append_assoc]

private theorem mark_length (n : Nat) : (markCells n).length = n+1 := by simp [markCells]

private theorem no_origin (n : Nat) : Cell.origin ∉ markCells n := by simp [markCells]

def copyMarks : List Cell → List Cell → Cursor → Option (Cursor × Cursor × Nat)
  | .stop :: rest, past, dst => some (⟨.stop::past,rest⟩,writeRight .stop dst,1)
  | .bit true :: rest, past, dst => do
    let (s,t,n) ← copyMarks rest (.bit true::past) (writeRight (.bit true) dst)
    return (s,t,n+1)
  | _, _, _ => none

theorem copyMarks_framed (n : Nat) (p t q stale : List Cell) :
    copyMarks (marks n t) p ⟨q,stale⟩ =
      some (⟨(markCells n).reverse++p,t⟩,
        ⟨(markCells n).reverse++q,stale.drop (n+1)⟩,n+1) := by
  induction n generalizing p q stale with
  | zero => simp [copyMarks,marks,markCells,writeRight_spec]
  | succ n ih =>
    have hm : marks (n+1) t = .bit true::marks n t := by simp [marks,List.replicate_succ]
    have hw : markCells (n+1) = .bit true :: markCells n := by simp [markCells,List.replicate_succ]
    rw [hm,copyMarks,writeRight_spec,ih]
    simp only [hw,List.reverse_cons,List.append_assoc,List.singleton_append,List.drop_drop,
      pure,bind,Option.bind,Option.some.injEq,Prod.mk.injEq,Cursor.mk.injEq,true_and]
    simp [Nat.add_comm 1 (n+1)]

structure Expanded where
  original : Cursor
  fuel : Cursor
  charge : Nat
  deriving DecidableEq, Repr

/-- The finite program writes its fixed extra prefix to a separate tape,
then copies and restores the live threshold-search markers. The resulting
cursor points to the first actual mark, or to the stop on zero length. -/
def prependFuel (extra : Nat) (source destination : Cursor) : Option Expanded := do
  let dst ← advanceOrigin destination
  let (dst,fixedWrites) := writeCells (List.replicate extra (.bit true)) dst
  let (s,dst,copied) ← copyMarks source.right source.left dst
  let (original,backS) ← PEJ3MaxTape.rewind s
  let (newFuel,backD) ← PEJ3MaxTape.rewind dst
  let oldFront ← advanceOrigin original
  let newFront ← advanceOrigin newFuel
  return ⟨oldFront,newFront,6+2*fixedWrites+4*copied+2*backS+2*backD⟩

theorem prependFuel_framed (extra n : Nat) (p tail q stale : List Cell) :
    prependFuel extra ⟨.origin::p,marks n tail⟩ (buffer q stale) =
      some ⟨⟨.origin::p,marks n tail⟩,
        ⟨.origin::q,marks (n+extra) (stale.drop (n+extra+1))⟩, 4*extra+8*n+18⟩ := by
  let pre := List.replicate extra (Cell.bit true)
  let full := pre ++ markCells n
  have hfull : full = markCells (n+extra) := by
    simp only [full,pre,markCells,List.replicate_add]
    rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm extra n,List.replicate_add]
  have hstack : (markCells n).reverse ++ (pre.reverse ++ .origin :: q) = full.reverse ++ .origin::q := by
    simp [full,List.reverse_append,List.append_assoc]
  have hdrop : (stale.drop extra).drop (n+1) = stale.drop (n+extra+1) := by
    rw [List.drop_drop]
    congr 1
    omega
  unfold prependFuel
  simp only [buffer,advanceOrigin_at,writeCells_spec,List.length_replicate,bind,Option.bind]
  rw [copyMarks_framed]
  dsimp only
  change (PEJ3MaxTape.rewind ⟨(markCells n).reverse ++ .origin::p,tail⟩).bind _ = _
  rw [PEJ3MaxTape.rewind_frame _ _ _ (no_origin n)]
  change (PEJ3MaxTape.rewind
      ⟨(markCells n).reverse ++ (pre.reverse ++ .origin::q),(stale.drop extra).drop (n+1)⟩).bind _ = _
  rw [hstack,hfull,hdrop,PEJ3MaxTape.rewind_frame _ _ _ (no_origin _)]
  simp only [advanceOrigin_at,mark_length, ← marks_as,pure,Option.bind,Option.some.injEq,Expanded.mk.injEq,
    true_and]
  omega

#guard (prependFuel 2 ⟨[.origin],marks 3 [.endRows]⟩ (buffer [] [.endRows])).map
  (fun o => (o.original.right,o.fuel.right,o.charge)) =
    some (marks 3 [.endRows], marks 5 [], 50)
#guard (prependFuel 0 ⟨[.origin],marks 0 []⟩ (buffer [] [])).map (fun o => o.fuel.right) =
  some [.stop]
#guard (prependFuel 3 ⟨[.origin],[.bit false,.stop]⟩ (buffer [] [])).isNone


end CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (value)
open PEJ3PhysicalHorner
open PEJ3FixedTape
open PEJ3FixedStack.Physical (Represents)
open PEJ3FixedTape.Threshold (buffer unsigned)

structure SearchEnd where
  source : Cursor
  result : Finished
  charge : Nat

def fromSearch (extra : Nat) (clock : List Unit) (source markerBuffer : Cursor) (s : Tapes) :
    Option SearchEnd := do
  let expanded ← prependFuel extra source markerBuffer
  let result ← head clock expanded.fuel s
  return ⟨expanded.original,result,expanded.charge+result.charge⟩

/-- The first argument is the fixed head's compiled guard. Match the search
result's first true marker or stop, restore it, physically form F=n+extra
markers, and run the bracket on the actual emitted frame. -/
theorem fromSearch_framed (extra n : Nat) (clock : List Unit) (s : Tapes) (width : Word)
    (p tail q stale : List Cell) (tol bound : ℚ) (hs : Initial s width)
    (hf : n+extra = PEJ3ScaleBits.scaleFuel (value width) tol bound)
    (hc : Product.ticksBound (width.length+2+2*(n+extra)+1)
      (width.length+2+2*(n+extra)+1) ≤ clock.length) :
    ∃ out num den, fromSearch extra clock ⟨.origin::p,marks n tail⟩ (buffer q stale) s = some out ∧
      out.source = ⟨.origin::p,marks n tail⟩ ∧
      Frame num out.result.tapes.grid ∧ Frame den out.result.tapes.upper ∧
      0 < value num ∧ 0 < value den ∧ number num / number den = J3.headScale (value width) tol bound ∧
      (∀ i, Represents (out.result.tapes.banks.read i) []) ∧ out.result.used ≤ n+extra ∧
      out.result.markers = ⟨List.replicate out.result.used (.bit true) ++ .origin::q,
        marks (n+extra-out.result.used) (stale.drop (n+extra+1))⟩ ∧
      out.charge ≤ 4*extra+8*n+18 + (9*width.length+72 +
        (n+extra)*(stepBound (width.length+2+2*(n+extra))+3)+1) := by
  let fuel := List.replicate (n+extra) ()
  have hlen : fuel.length = n+extra := List.length_replicate
  obtain ⟨final,num,den,hEnd,hN,hD,hPN,hPD,hValue,hB,hUsed,hState,hCost⟩ :=
    head_framed clock fuel s width (.origin::q) (stale.drop (n+extra+1)) tol bound hs (hlen.trans hf)
      (by simpa only [hlen] using hc)
  simp only [hlen] at hEnd hUsed hState hCost
  unfold fromSearch
  rw [prependFuel_framed]
  dsimp only [bind,Option.bind]
  rw [hEnd]
  exact ⟨_,num,den,rfl,rfl,hN,hD,hPN,hPD,hValue,hB,hUsed,hState,Nat.add_le_add_left hCost _⟩

private def smoke (d extra n : Nat) : Option (List Bool × List Bool × Nat × Bool) := do
  let blank := buffer [.endRows] [.bit false,.stop,.endRows]
  let rad := unsigned (PEJ3WeightEncode.encode d) [.stop] [.endRows]
  let banks := Product.Banks.ofTapes (fun _ => PEJ3FixedStack.Physical.ofStack [])
  let s : Tapes := ⟨blank,blank,blank,rad,blank,blank,blank,blank,blank,blank,banks⟩
  let src : Cursor := ⟨[.origin],marks n [.endRows]⟩
  let result ← fromSearch extra (List.replicate 15000 ()) src blank s
  let (num,_,_) ← PEJ3MaxTape.load result.result.tapes.grid
  let (den,_,_) ← PEJ3MaxTape.load result.result.tapes.upper
  return (num.2,den.2,result.result.used,decide (result.source = src))

#guard (smoke 4 2 7).map (fun (n,d,k,p) => (value n,value d,k,p)) = some (4,8,2,true)
#guard (smoke 2 1 2).map (fun (n,d,k,p) => (value n,value d,k,p)) = some (8,12,3,true)
#guard (smoke 0 0 0).map (fun (n,d,k,p) => (value n,value d,k,p)) = some (1,1,0,true)


end CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3TapeWrite (writeRight writeRight_spec)
open PEJ3ScratchStage (advanceOrigin advanceOrigin_at)
open PEJ3BitSubtract (value digit)
open PEJ3FixedTape
open PEJ3FixedTape.Threshold (unsigned buffer)

def powerWord : Nat → Word
  | 0 => [true]
  | k+1 => twice (powerWord k)

theorem powerWord_value (k : Nat) : value (powerWord k) = 2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [powerWord,value_twice,ih,pow_succ']

theorem powerWord_length (k : Nat) : (powerWord k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [powerWord,twice,List.length_cons] using congrArg Nat.succ ih

def cancel : Word → Word → Word × Word
  | false::n, false::d => cancel n d
  | n,d => (n,d)

theorem cancel_lengths (n d : Word) :
    (cancel n d).1.length ≤ n.length ∧ (cancel n d).2.length ≤ d.length := by
  induction n generalizing d with
  | nil => simp [cancel]
  | cons b n ih =>
    cases b with
    | true => simp [cancel]
    | false =>
      cases d with
      | nil => simp [cancel]
      | cons t d =>
        cases t with
        | true => simp [cancel]
        | false => exact ⟨(ih d).1.trans (by simp),(ih d).2.trans (by simp)⟩

theorem cancel_value (n d : Word) :
    number (cancel n d).1 / number (cancel n d).2 = number n / number d := by
  induction n generalizing d with
  | nil => rfl
  | cons b n ih =>
    cases b with
    | true => rfl
    | false =>
      cases d with
      | nil => rfl
      | cons b d =>
        cases b with
        | true => rfl
        | false =>
          change number (cancel n d).1 / number (cancel n d).2 = number (twice n) / number (twice d)
          rw [ih,number_twice,number_twice]
          ring
theorem cancel_reduced (k : Nat) (d : Word) (hd : 0 < value d) :
    let p := cancel (powerWord k) d
    0 < value p.2 ∧ (value p.1).Coprime (value p.2) := by
  induction k generalizing d with
  | zero => exact ⟨hd,Nat.coprime_one_left _⟩
  | succ k ih =>
    cases d with
    | nil => exact False.elim (Nat.lt_irrefl 0 hd)
    | cons b d =>
      cases b with
      | false =>
        change 0 < value (twice d) at hd
        rw [value_twice] at hd
        exact ih d (by omega)
      | true =>
        refine ⟨hd,?_⟩
        change (value (powerWord (k+1))).Coprime (value (true::d))
        rw [powerWord_value]
        apply Nat.Coprime.pow_left
        exact Nat.coprime_two_left.mpr ⟨value d,by simp [value,digit]; omega⟩

def digits (c : Cursor) : Option Cursor := do
  let atSign ← advanceOrigin c
  match atSign.right with
  | .sign false::rest => return ⟨.sign false::atSign.left,rest⟩
  | _ => none

private def backOne (c : Cursor) : Option Cursor :=
  match c.left with
  | a :: past => some ⟨past,a::c.right⟩
  | [] => none

/-- Move the origin and unsigned sign exactly one cell to the right to
drop a known common low zero. The old prefix is outside the new frame. -/
def slide (atDigit : Cursor) : Option (Cursor × Nat) := do
  let atSign ← backOne atDigit
  let written := writeRight (.sign false) (writeRight .origin atSign)
  let (newOrigin,back) ← PEJ3MaxTape.rewind written
  return (newOrigin,5+2*back)

def atDigits (n : Word) (p t : List Cell) : Cursor :=
  ⟨.sign false::.origin::p,n.map Cell.bit ++ .stop::t⟩

theorem digits_framed (n : Word) (p t : List Cell) :
    digits (unsigned n p t) = some (atDigits n p t) := by
  simp [digits,unsigned,buffer,encodeWord,advanceOrigin_at,atDigits,List.append_assoc]

theorem rewind_digits (n : Word) (p t : List Cell) :
    PEJ3MaxTape.rewind (atDigits n p t) = some (unsigned n p t,2) := by
  have h := PEJ3MaxTape.rewind_frame [.sign false] p (n.map Cell.bit ++ .stop::t) (by simp)
  simpa [unsigned,buffer,encodeWord,atDigits,List.append_assoc] using h

theorem slide_framed (n : Word) (p t : List Cell) :
    slide (atDigits (false::n) p t) = some (unsigned n (.origin::p) t,9) := by
  unfold slide
  have hb : backOne (atDigits (false::n) p t) =
      some ⟨.origin::p,.sign false:: .bit false :: (n.map Cell.bit ++ .stop::t)⟩ := rfl
  rw [hb]
  dsimp only [bind,Option.bind]
  have hw : writeRight (.sign false) (writeRight .origin ⟨.origin::p,.sign false:: .bit false :: (n.map Cell.bit ++ .stop::t)⟩) = atDigits n (.origin::p) t := rfl
  rw [hw,rewind_digits]
  rfl

structure RawPair where
  num : Cursor
  den : Cursor
  charge : Nat

def cancelAt : Nat → Cursor → Cursor → Option RawPair
  | cap,n,d => do
    let x ← digits n
    let y ← digits d
    match x.right.head?, y.right.head? with
    | some (.bit false), some (.bit false) =>
      match cap with
      | 0 => none
      | k+1 =>
        let (n,moveN) ← slide x
        let (d,moveD) ← slide y
        let out ← cancelAt k n d
        return {out with charge := 10+moveN+moveD+out.charge}
    | _,_ =>
      let (n,backN) ← PEJ3MaxTape.rewind x
      let (d,backD) ← PEJ3MaxTape.rewind y
      return ⟨n,d,10+2*backN+2*backD⟩

theorem cancelAt_words (cap : Nat) (n d : Word) (p t q s : List Cell)
    (hc : n.length ≤ cap) :
    ∃ out, cancelAt cap (unsigned n p t) (unsigned d q s) = some out ∧
      Frame (cancel n d).1 out.num ∧ Frame (cancel n d).2 out.den ∧ out.charge ≤ 28*n.length+18 := by
  induction n generalizing cap d p q with
  | nil =>
    refine ⟨⟨unsigned [] p t,unsigned d q s,18⟩,?_,⟨p,t,rfl⟩,⟨q,s,rfl⟩,le_rfl⟩
    rw [cancelAt,digits_framed,digits_framed]
    change (PEJ3MaxTape.rewind (atDigits [] p t)).bind _ = _
    rw [rewind_digits]
    change (PEJ3MaxTape.rewind (atDigits d q s)).bind _ = _
    rw [rewind_digits]
    rfl
  | cons bit n ih =>
    have stop (a b : Word) (h :
        ((atDigits a p t).right.head? = some (.bit false) ∧
         (atDigits b q s).right.head? = some (.bit false)) → False) :
        cancelAt cap (unsigned a p t) (unsigned b q s) =
          some ⟨unsigned a p t,unsigned b q s,18⟩ := by
      rw [cancelAt,digits_framed,digits_framed]
      dsimp only [bind,Option.bind]
      split
      · rename_i hx hy
        exact False.elim (h ⟨hx,hy⟩)
      · rw [rewind_digits]
        dsimp only
        rw [rewind_digits]
        rfl
    cases bit with
    | true =>
      refine ⟨_,stop _ _ (by simp [atDigits]),⟨p,t,rfl⟩,⟨q,s,rfl⟩,by simp⟩
    | false =>
      cases d with
      | nil => exact ⟨_,stop _ _ (by simp [atDigits]),⟨p,t,rfl⟩,⟨q,s,rfl⟩,by simp⟩
      | cons b d =>
        cases b with
        | true => exact ⟨_,stop _ _ (by simp [atDigits]),⟨p,t,rfl⟩,⟨q,s,rfl⟩,by simp⟩
        | false =>
          cases cap with
          | zero => simp at hc
          | succ k =>
            obtain ⟨out,ho,hN,hD,hCost⟩ := ih k d (.origin::p) (.origin::q) (by simpa using hc)
            refine ⟨{out with charge := 10+9+9+out.charge},?_,hN,hD,?_⟩
            · have hx : (atDigits (false::n) p t).right.head? = some (.bit false) := rfl
              have hy : (atDigits (false::d) q s).right.head? = some (.bit false) := rfl
              rw [cancelAt,digits_framed,digits_framed]
              simp only [bind,Option.bind,hx,hy,slide_framed,ho,pure]
            · change 10+9+9+out.charge ≤ 28*(n.length+1)+18
              omega

end CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (value)
open PEJ3BitAdd (add)
open PEJ3BitMultiply (mul)
open PEJ3PhysicalHorner
open PEJ3FixedTape
open PEJ3WeightEncode (encode)
open PEJ3FixedTape.Threshold (buffer unsigned)
open PEJ5FramedRowAndCache (fractionOf)

theorem trimAt_framed (b : Word) (c : Cursor) (hf : Frame b c) :
    ∃ out, Trim.runAtOrigin c = some out ∧ Frame (encode (value b)) out.1 ∧
      traffic out.2 = 4*b.length+14 := by
  obtain ⟨p,t,rfl⟩ := hf
  obtain h := Trim.runAtOrigin_framed false b p t
  change Trim.runAtOrigin (unsigned b p t) = _ at h
  refine ⟨_,h,?_,?_⟩
  · rw [← PEJ3PhysicalTableBuild.trimBits_eq_encode]
    exact ⟨p,_,rfl⟩
  · dsimp only [traffic]
    omega

def canonicalize (cap : Nat) (num den : Cursor) : Option RawPair := do
  let raw ← cancelAt cap num den
  let (n,nCost) ← Trim.runAtOrigin raw.num
  let (d,dCost) ← Trim.runAtOrigin raw.den
  return ⟨n,d,raw.charge+traffic nCost+traffic dCost⟩

theorem canonicalize_framed (k cap : Nat) (d : Word) (num den : Cursor) (q : ℚ)
    (hn : Frame (powerWord k) num) (hd : Frame d den)
    (hpos : 0 < value d) (hr : number (powerWord k)/number d = q) (hc : k+1 ≤ cap) :
    ∃ out, canonicalize cap num den = some out ∧
      (fractionOf q).numerator.1 = false ∧ Frame (fractionOf q).numerator.2 out.num ∧
      Frame (fractionOf q).denominator out.den ∧ out.charge ≤ 32*(k+1)+4*d.length+46 := by
  obtain ⟨p,t,rfl⟩ := hn
  obtain ⟨s,tail,rfl⟩ := hd
  obtain ⟨raw,hw,hN,hD,hC⟩ := cancelAt_words cap (powerWord k) d p t s tail
    (by simpa only [powerWord_length] using hc)
  let pair := cancel (powerWord k) d
  obtain ⟨⟨n,nt⟩,hn,nFrame,nCost⟩ := trimAt_framed pair.1 raw.num hN
  obtain ⟨⟨d',dt⟩,hd,dFrame,dCost⟩ := trimAt_framed pair.2 raw.den hD
  obtain ⟨dpos,coprime⟩ := cancel_reduced k d hpos
  have hq : (value pair.1 : ℚ) / (value pair.2 : ℚ) = q := (cancel_value _ _).trans hr
  let a : ℤ := value pair.1
  let b : ℤ := value pair.2
  have hb : 0 < b := Int.natCast_pos.mpr dpos
  have hco : a.natAbs.Coprime b.natAbs := coprime
  have hnQ := Rat.num_div_eq_of_coprime hb hco
  have hdQ := Rat.den_div_eq_of_coprime hb hco
  have e : (a:ℚ)/(b:ℚ) = q := by simpa only [a,b,Int.cast_natCast] using hq
  rw [e] at hnQ hdQ
  have hQ : q.den = value pair.2 := Int.ofNat_inj.mp hdQ
  have hrQ : (fractionOf q).numerator = (false,encode (value pair.1)) := by
    simp [fractionOf,PEJ3ScoreBitInput.encodeSigned,hnQ,a]
  have hDq : (fractionOf q).denominator = encode (value pair.2) := by simp [fractionOf,hQ]
  have hlen := cancel_lengths (powerWord k) d
  rw [powerWord_length] at hC hlen
  change pair.1.length ≤ k+1 ∧ pair.2.length ≤ d.length at hlen
  unfold canonicalize
  rw [hw]
  dsimp only [bind,Option.bind]
  rw [hn]
  dsimp only
  rw [hd]
  refine ⟨_,rfl,by rw [hrQ],by simpa only [hrQ] using nFrame,by simpa only [hDq] using dFrame,?_⟩
  change raw.charge + traffic nt + traffic dt ≤ _
  change traffic nt = 4*pair.1.length+14 at nCost
  change traffic dt = 4*pair.2.length+14 at dCost
  omega

theorem bisect_sizes (f : List Unit) (l u r : Word) (W k : Nat) (hl : l.length ≤ W) (hu : u.length ≤ W) :
    let result := bisect f l u (powerWord k) r
    ∃ j ≤ f.length, result.grid = powerWord (k+j) ∧ result.top.length ≤ W+f.length := by
  induction f generalizing k W l u r with
  | nil => exact ⟨0,le_rfl,rfl,hu⟩
  | cons tick rest ih =>
    let m := add l u
    let next := twice (twice r)
    have hmid := (PEJ3BitAdd.add_length_le l u).trans (Nat.succ_le_succ (max_le hl hu))
    have h1 : (twice l).length ≤ W+1 := Nat.succ_le_succ hl
    have h2 : (twice u).length ≤ W+1 := Nat.succ_le_succ hu
    cases h : order (mul m m) next with
    | eq =>
      refine ⟨1,by simp,?_,?_⟩
      · simp only [bisect,show order (mul (add l u) (add l u)) (twice (twice r)) = .eq from h]
        rfl
      · simp only [bisect,show order (mul (add l u) (add l u)) (twice (twice r)) = .eq from h,List.length_cons]
        omega
    | lt =>
      obtain ⟨j,hj,he,hw⟩ := ih m (twice u) next (W+1) (k+1) hmid h2
      refine ⟨1+j,by simp only [List.length_cons]; omega,?_,?_⟩
      · simp only [bisect,show order (mul (add l u) (add l u)) (twice (twice r)) = .lt from h]
        rw [← Nat.add_assoc]
        exact he
      · simp only [bisect,show order (mul (add l u) (add l u)) (twice (twice r)) = .lt from h,List.length_cons]
        exact hw.trans (by omega)
    | gt =>
      obtain ⟨j,hj,he,hw⟩ := ih (twice l) m next (W+1) (k+1) h1 hmid
      refine ⟨1+j,by simp only [List.length_cons]; omega,?_,?_⟩
      · simp only [bisect,show order (mul (add l u) (add l u)) (twice (twice r)) = .gt from h]
        rw [← Nat.add_assoc]
        exact he
      · simp only [bisect,show order (mul (add l u) (add l u)) (twice (twice r)) = .gt from h,List.length_cons]
        exact hw.trans (by omega)

end CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (value)
open PEJ3BitAdd (add)
open PEJ3PhysicalHorner
open PEJ3FixedTape
open PEJ3FixedStack.Physical (Represents)
open PEJ3FixedTape.Threshold (buffer unsigned)
open PEJ5FramedRowAndCache (fractionOf)

theorem Frame.unique {a b : Word} {c : Cursor} (ha : Frame a c) (hb : Frame b c) : a = b := by
  have read {x : Word} (h : Frame x c) : PEJ3MaxTape.load c = some ((false,x),c,2*(x.length+3)) := by
    obtain ⟨p,t,rfl⟩ := h
    exact PEJ3MaxTape.load_frame _ _ _
  exact congrArg (fun v => v.1.2) (Option.some.inj ((read ha).symm.trans (read hb)))

theorem search_sizes (extra n : Nat) (clock : List Unit) (s : Tapes) (width : Word)
    (p tail q stale : List Cell) (hs : Initial s width)
    (hc : Product.ticksBound (width.length+2+2*(n+extra)+1)
      (width.length+2+2*(n+extra)+1) ≤ clock.length)
    {out : SearchEnd} (hrun : fromSearch extra clock ⟨.origin::p,marks n tail⟩ (buffer q stale) s = some out)
    {num den : Word} (hn : Frame num out.result.tapes.grid) (hd : Frame den out.result.tapes.upper) :
    ∃ k ≤ n+extra, num = powerWord k ∧ den.length ≤ width.length+2+(n+extra) := by
  let fuel := List.replicate (n+extra) ()
  have hlen : fuel.length = n+extra := List.length_replicate
  have hU : (add width [true]).length ≤ width.length+2 := (PEJ3BitAdd.add_length_le _ _).trans (by simp)
  obtain ⟨start,cost,hi,ready,_,_⟩ := initTapes_framed s width hs
  obtain ⟨fin,hr,hD,hN,_,_,_,_⟩ := walk_framed clock fuel start [true] (add width [true]) [true] width
    (.origin::q) (stale.drop (n+extra+1)) (width.length+2) ready (by simp) hU (by simp) (by omega)
    (by simpa only [hlen] using hc)
  obtain ⟨k,hk,hgrid,hden⟩ := bisect_sizes fuel [true] (add width [true]) width (width.length+2) 0 (by simp) hU
  simp only [hlen] at hr hk hden
  unfold fromSearch at hrun
  rw [prependFuel_framed] at hrun
  dsimp only [bind,Option.bind] at hrun
  unfold head at hrun
  rw [hi] at hrun
  dsimp only [bind,Option.bind] at hrun
  rw [hr] at hrun
  cases hrun
  have hnum := hn.unique hN
  have hDen := hd.unique hD
  simp only [powerWord,Nat.zero_add] at hgrid hden
  exact ⟨k,hk,hnum.trans hgrid,hDen ▸ hden⟩

/-- The final scale consumes the very numerator and denominator left by
the observed search and bracket, and replaces those two owned slots
with canonical outputs. The other workspace cursors are carried through. -/
def canonicalFromSearch (extra cap : Nat) (clock : List Unit) (source markerBuffer : Cursor)
    (s : Tapes) : Option SearchEnd := do
  let raw ← fromSearch extra clock source markerBuffer s
  let reduced ← canonicalize cap raw.result.tapes.grid raw.result.tapes.upper
  let tapes := {raw.result.tapes with grid := reduced.num, upper := reduced.den}
  let result := {raw.result with tapes := tapes, charge := raw.result.charge+reduced.charge}
  return ⟨raw.source,result,raw.charge+reduced.charge⟩

def canonicalBound (W n extra : Nat) : Nat :=
  let F := n+extra
  4*extra+8*n+18 + (9*W+72+F*(stepBound (W+2+2*F)+3)+1) + (32*(F+1)+4*(W+2+F)+46)

theorem canonicalFromSearch_framed (extra n cap : Nat) (clock : List Unit) (s : Tapes) (width : Word)
    (p tail q stale : List Cell) (tol bound : ℚ) (hs : Initial s width)
    (hf : n+extra = PEJ3ScaleBits.scaleFuel (value width) tol bound)
    (hc : Product.ticksBound (width.length+2+2*(n+extra)+1)
      (width.length+2+2*(n+extra)+1) ≤ clock.length) (hcap : n+extra+1 ≤ cap) :
    let scale := fractionOf (J3.headScale (value width) tol bound)
    ∃ out, canonicalFromSearch extra cap clock ⟨.origin::p,marks n tail⟩ (buffer q stale) s = some out ∧
      out.source = ⟨.origin::p,marks n tail⟩ ∧ scale.numerator.1 = false ∧
      Frame scale.numerator.2 out.result.tapes.grid ∧ Frame scale.denominator out.result.tapes.upper ∧
      (∀ i, Represents (out.result.tapes.banks.read i) []) ∧ out.result.used ≤ n+extra ∧
      out.result.markers = ⟨List.replicate out.result.used (.bit true) ++ .origin::q,
        marks (n+extra-out.result.used) (stale.drop (n+extra+1))⟩ ∧
      out.charge ≤ canonicalBound width.length n extra := by
  dsimp only
  obtain ⟨raw,num,den,hRaw,hSrc,hNum,hDen,_,hPos,hValue,hBanks,hUsed,hMark,hCost⟩ :=
    fromSearch_framed extra n clock s width p tail q stale tol bound hs hf hc
  obtain ⟨k,hk,hn,hWidth⟩ := search_sizes extra n clock s width p tail q stale hs hc hRaw hNum hDen
  rw [hn] at hNum hValue
  obtain ⟨canon,hCanon,hSign,hN,hD,hCharge⟩ :=
    canonicalize_framed k cap den _ _ _ hNum hDen hPos hValue (by omega)
  unfold canonicalFromSearch
  rw [hRaw]
  dsimp only [bind,Option.bind]
  rw [hCanon]
  refine ⟨_,rfl,hSrc,hSign,hN,hD,hBanks,hUsed,hMark,?_⟩
  change raw.charge + canon.charge ≤ _
  dsimp only [canonicalBound]
  omega

private def smokeCanonical (d extra n : Nat) : Option (Word × Word × Nat) := do
  let blank := buffer [.endRows] [.bit false,.stop,.endRows]
  let rad := unsigned (PEJ3WeightEncode.encode d ++ [false,false]) [.stop] [.endRows]
  let banks := Product.Banks.ofTapes (fun _ => PEJ3FixedStack.Physical.ofStack [])
  let s : Tapes := ⟨blank,blank,blank,rad,blank,blank,blank,blank,blank,blank,banks⟩
  let src : Cursor := ⟨[.origin],marks n [.endRows]⟩
  let result ← canonicalFromSearch extra (n+extra+1) (List.replicate 15000 ()) src blank s
  let (num,_,_) ← PEJ3MaxTape.load result.result.tapes.grid
  let (den,_,_) ← PEJ3MaxTape.load result.result.tapes.upper
  return (num.2,den.2,result.result.used)

#guard smokeCanonical 4 2 7 = some ([true],[false,true],2)
#guard smokeCanonical 2 1 2 = some ([false,true],[true,true],3)
#guard smokeCanonical 0 0 0 = some ([true],[true],0)
#guard smokeCanonical 3 2 0 = some ([false,false,true],[true,true,true],2)


end CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

open PEJ3PhysicalHorner
open PEJ3FixedTape

theorem canonicalBound_cubic (W n extra : Nat) :
    canonicalBound W n extra ≤ 2048*(W+n+extra+1)^3 := by
  dsimp only [canonicalBound,stepBound]
  rw [FactorProduct.ticksBound_eq]
  ring_nf
  omega

theorem rootClock_quadratic (W n extra : Nat) :
    Product.ticksBound (W+2+2*(n+extra)+1) (W+2+2*(n+extra)+1) ≤
      540*(W+n+extra+1)^2 := by
  rw [FactorProduct.ticksBound_eq]
  ring_nf
  omega


end CoconutDecember.PEJ5WindowMachineTime.ScaleRoot.Physical

namespace CoconutDecember.PEJ5WindowMachineTime.ScalePlan

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3FixedTape.Threshold (Context buffer)
open PEJ3PhysicalHorner
open ScaleRoot.Physical (SearchEnd Tapes Frame Initial marks canonicalFromSearch canonicalBound)

/-- The solver starts from this call's threshold output rather than
re-encoding the threshold result. The extra fuel is fixed by the head dimension. -/
theorem runRoot_framed (τ V D : ℚ) (d : List Bool) (hDim : 0 < value d) (init : Tapes)
    (hInit : Initial init d) (clock : List Unit)
    (sp st dp dt : List Cell) (input : Cursor)
    (hInput : input = ⟨.origin::sp,marks (ScalePrecision.exponent τ V D) st⟩)
    (clockFits :
      let F := ScalePrecision.exponent τ V D+Nat.clog 2 (value d)
      Product.ticksBound (d.length+2+2*F+1) (d.length+2+2*F+1) ≤ clock.length) :
    let e := ScalePrecision.exponent τ V D
    let c := Nat.clog 2 (value d)
    let F := e+c
    ∃ out num den, canonicalFromSearch c clock.length clock input (buffer dp dt) init = some out ∧
      Frame num out.result.tapes.grid ∧ Frame den out.result.tapes.upper ∧
      0 < value num ∧ 0 < value den ∧
      ScaleRoot.number num / ScaleRoot.number den = J3.headScale (value d) (J3.scoreTolerance τ V) D ∧
      (num,den) = ((PEJ5FramedRowAndCache.fractionOf
        (J3.headScale (value d) (J3.scoreTolerance τ V) D)).numerator.2,
        (PEJ5FramedRowAndCache.fractionOf (J3.headScale (value d) (J3.scoreTolerance τ V) D)).denominator) ∧
      out.source = input ∧ out.result.used ≤ F ∧ out.charge ≤ canonicalBound d.length e c := by
  dsimp only at clockFits ⊢
  rw [hInput]
  let e := ScalePrecision.exponent τ V D
  let c := Nat.clog 2 (value d)
  let F := e+c
  let q := J3.headScale (value d) (J3.scoreTolerance τ V) D
  let w := PEJ5FramedRowAndCache.fractionOf q
  have hGuard : F+1 ≤ clock.length := by
    apply Nat.le_trans _ clockFits
    unfold Product.ticksBound
    omega
  have hf : F = PEJ3ScaleBits.scaleFuel (value d) (J3.scoreTolerance τ V) D :=
    (ScalePrecision.scaleFuel_eq (value d) τ V D hDim).symm
  obtain ⟨out,hr,hs,sgn,hn,hd,_,hu,_,hc⟩ :=
    ScaleRoot.Physical.canonicalFromSearch_framed c e clock.length clock init d sp st dp dt
      (J3.scoreTolerance τ V) D hInit hf clockFits hGuard
  have sign : w.numerator.1 = false := sgn
  have ratio : ScaleRoot.number w.numerator.2 / ScaleRoot.number w.denominator = q := by
    have h := PEJ5FramedRowAndCache.fractionOf_value q
    change w.getValue = q at h
    simpa only [RationalWord.getValue,PEJ3BirthValueTape.decodeSigned,PEJ3BitDivision.signedWord,
      sign,Bool.false_eq_true,if_false,Int.cast_natCast,ScaleRoot.number] using h
  have hp : 0 < q := by
    obtain ⟨_,n,den,_,_,_,_,hpn,hpd,heq,_,_,_,_⟩ :=
      ScaleRoot.Physical.fromSearch_framed c e clock init d sp st dp dt
        (J3.scoreTolerance τ V) D hInit hf clockFits
    have nPos : (0:ℚ) < ScaleRoot.number n := by
      change (0:ℚ) < (value n : ℚ)
      exact_mod_cast hpn
    have dPos : (0:ℚ) < ScaleRoot.number den := by
      change (0:ℚ) < (value den : ℚ)
      exact_mod_cast hpd
    change ScaleRoot.number n / ScaleRoot.number den = q at heq
    rw [← heq]
    exact div_pos nPos dPos
  have denPos := PEJ5FramedRowAndCache.fractionOf_positive q
  have denPosQ : (0:ℚ) < ScaleRoot.number w.denominator := by
    change (0:ℚ) < (value w.denominator : ℚ)
    exact_mod_cast denPos
  have numPosQ : (0:ℚ) < ScaleRoot.number w.numerator.2 :=
    (div_pos_iff_of_pos_right denPosQ).1 (ratio.symm ▸ hp)
  have numPos : 0 < value w.numerator.2 := by
    change (0:ℚ) < (value w.numerator.2 : ℚ) at numPosQ
    exact_mod_cast numPosQ
  exact ⟨out,w.numerator.2,w.denominator,hr,hn,hd,numPos,denPos,ratio,rfl,hs,hu,hc⟩
/-- At the scale boundary the four control frames already belong to this
row. The other two operand cursors are written by the cache bound scan. -/
structure Control where
  tauNumerator : Cursor
  tauDenominator : Cursor
  rangeNumerator : Cursor
  rangeDenominator : Cursor
  markers : Cursor
  searchCap : ℕ
  factorFuel : List Unit

structure Workspace where
  dotNumerator : Cursor
  dotDenominator : Cursor
  products : ScaleProducts.Work Cursor
  expanded : Cursor
  root : Tapes

structure Result where
  bound : ScaleDot.Anchored
  search : ScaleSearch.Result
  root : SearchEnd

def run (extra : ℕ) (clock : List Unit) (ctrl : Control) (work : Workspace)
    (banks : Product.Banks) (dot : ScaleDot.Result) : Option Result := do
  let anchored ← ScaleDot.anchorBound dot work.dotNumerator work.dotDenominator
  let found ← ScaleSearch.run ⟨ctrl.searchCap,ctrl.factorFuel,ctrl.rangeNumerator,ctrl.rangeDenominator,
    anchored.numerator,anchored.denominator,ctrl.tauNumerator,ctrl.tauDenominator,ctrl.markers⟩
    work.products banks
  let root ← canonicalFromSearch extra clock.length clock found.markers.front work.expanded work.root
  return ⟨anchored,found,root⟩

abbrev Layout := ScaleSearch.Layout

def Layout.control (l : Layout) (τ V : RationalWord) (op stale : List Cell) (cap : ℕ)
    (fuel : List Unit) : Control :=
  ⟨PEJ3FixedTape.Threshold.unsigned τ.numerator.2 l.τn.past l.τn.tail,
    PEJ3FixedTape.Threshold.unsigned τ.denominator l.τd.past l.τd.tail,
    ⟨l.Vn.past,.origin::(encodeWord V.numerator++l.Vn.tail)⟩,
    PEJ3FixedTape.Threshold.unsigned V.denominator l.Vd.past l.Vd.tail,
    ⟨.origin::op,stale⟩,cap,fuel⟩

private theorem canonicalBound_mono (width extra : ℕ) {a b : ℕ} (hab : a ≤ b) :
    canonicalBound width a extra ≤ canonicalBound width b extra := by
  unfold canonicalBound ScaleRoot.Physical.stepBound Product.ticksBound
  dsimp only
  gcongr

set_option maxHeartbeats 1000000 in
theorem run_framed (τ V : RationalWord) (dot : ScaleDot.Result) (d : List Bool)
    (l : Layout) (prod : ScaleProducts.Work Context) (init : Tapes)
    (banks : Product.Banks) (W cap : ℕ) (reserve bp op stale fp ft : List Cell)
    (fuel clock : List Unit)
    (hBank : ∀ i, PEJ3FixedStack.Physical.Represents (banks.read i) [])
    (hDotTape : dot.denominatorAfter = ⟨(encodeWord (false,dot.denominator)).reverse,[]⟩)
    (hWidth : ScaleProducts.Fits τ V dot.word W) (hFuel : ScaleProducts.fixedClock W ≤ fuel.length)
    (hτ : 0 < τ.getValue) (hτd : 0 < value τ.denominator) (hVd : 0 < value V.denominator)
    (hDd : 0 < value dot.denominator)
    (hBase : prod.base.past = reserve++bp)
    (hCap : PEJ3FixedTape.ThresholdSearch.tickBound (5*W+3) (5*W) 1 (5*W+3) ≤ cap)
    (hReserve : 5*W+3 ≤ reserve.length+1) (hDim : 0 < value d) (hInit : Initial init d)
    (hClock :
      let F := 5*W+3+Nat.clog 2 (value d)
      Product.ticksBound (d.length+2+2*F+1) (d.length+2+2*F+1) ≤ clock.length) :
    let c := Nat.clog 2 (value d)
    let ctrl := Layout.control l τ V op stale cap fuel
    let work : Workspace := ⟨buffer l.Dn.past l.Dn.tail,buffer l.Dd.past l.Dd.tail,
      prod.buffers,buffer fp ft,init⟩
    ∃ out num den, run c clock ctrl work banks dot = some out ∧
      Frame num out.root.result.tapes.grid ∧ Frame den out.root.result.tapes.upper ∧
      0 < value num ∧ 0 < value den ∧
      ScaleRoot.number num / ScaleRoot.number den =
        J3.headScale (value d) (J3.scoreTolerance τ.getValue V.getValue) dot.ratio ∧
      (num,den) = ((PEJ5FramedRowAndCache.fractionOf
        (J3.headScale (value d) (J3.scoreTolerance τ.getValue V.getValue) dot.ratio)).numerator.2,
        (PEJ5FramedRowAndCache.fractionOf
          (J3.headScale (value d) (J3.scoreTolerance τ.getValue V.getValue) dot.ratio)).denominator) ∧
      out.bound.sourceAfter = dot.denominatorAfter ∧
      out.bound.numeratorMoves = 2*(dot.numerator.length+2)+2 ∧
      out.bound.denominatorMoves = 4*(dot.denominator.length+2)+2 ∧
      out.search.formed.productTicks ≤ 4*ScaleProducts.fixedClock W ∧
      out.search.threshold.ticks ≤ PEJ3FixedTape.ThresholdSearch.tickBound (5*W+3) (5*W) 1 (5*W+3) ∧
      out.search.markers.moves ≤ 3*(5*W+3)+5 ∧
      out.root.charge ≤ canonicalBound d.length (5*W+3) c := by
  dsimp only at hClock ⊢
  let ln := dot.numerator.length+2
  let ld := dot.denominator.length+2
  let anchor : ScaleDot.Anchored :=
    ⟨PEJ3FixedTape.Threshold.placed dot.numerator l.Dn.past l.Dn.tail,
      PEJ3FixedTape.Threshold.placed dot.denominator l.Dd.past l.Dd.tail,
      dot.denominatorAfter,ln,2*ln+2,ld,4*ld+2⟩
  let next : Layout :=
    ⟨l.τn,l.τd,l.Vn,l.Vd,⟨l.Dn.past,l.Dn.tail.drop ln⟩,⟨l.Dd.past,l.Dd.tail.drop ld⟩⟩
  have hAnchor : ScaleDot.anchorBound dot (buffer l.Dn.past l.Dn.tail) (buffer l.Dd.past l.Dd.tail) =
      some anchor := ScaleDot.anchorBound_framed dot hDotTape _ _ _ _
  obtain ⟨search,hSearch,_,hFront,hProduct,hTicks,hMoves,hExp⟩ :=
    ScaleSearch.run_framed τ V dot.word next prod banks W cap reserve bp op stale fuel hBank
      hWidth hFuel hτ hτd hVd hDd hBase hCap hReserve
  let e := ScalePrecision.exponent τ.getValue V.getValue dot.word.getValue
  let c := Nat.clog 2 (value d)
  let F := e+c
  let limit := 5*W+3+c
  have fBound : F ≤ limit := Nat.add_le_add_right hExp _
  have shortClock : Product.ticksBound (d.length+2+2*F+1) (d.length+2+2*F+1) ≤ clock.length := by
    apply Nat.le_trans _ hClock
    unfold Product.ticksBound
    gcongr
  obtain ⟨root,num,den,hRoot,hn,hd,hpn,hpd,hValue,hWords,_,_,hCharge⟩ :=
    runRoot_framed τ.getValue V.getValue dot.word.getValue d hDim init hInit clock
      op (stale.drop (e+1)) fp ft search.markers.front hFront shortClock
  have hCost := canonicalBound_mono d.length c hExp
  refine ⟨⟨anchor,search,root⟩,num,den,?_,hn,hd,hpn,hpd,?_,?_,rfl,rfl,rfl,hProduct,hTicks,
    (hMoves.le.trans (by omega)),hCharge.trans hCost⟩
  · unfold run
    dsimp only [bind,Option.bind]
    rw [hAnchor]
    change (ScaleSearch.run (next.controls τ V dot.word cap fuel ⟨.origin::op,stale⟩)
      prod.buffers banks >>= _) = _
    rw [hSearch]
    dsimp only [bind,Option.bind]
    rw [hRoot]
    rfl
  · simpa only [ScaleDot.word_value] using hValue
  · simpa only [ScaleDot.word_value] using hWords

end CoconutDecember.PEJ5WindowMachineTime.ScalePlan

namespace CoconutDecember.PEJ5WindowMachineTime.ScalePlan

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3FramedHeadBitTime PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3ScoreDenominatorFrame (magnitudeCells)
open PEJ3FixedTape.Threshold (Context buffer)
open ScaleRoot.Physical (Initial Frame Tapes canonicalBound)

structure CacheRun where
  first : PhysicalHead.First
  bound : ScaleDot.Result
  planned : Result

/-- Plan on the same inclusive cache. The unscaled score preparation and
absolute sum are performed once here, before any exponent or reciprocal
frame is written. -/
def runCache (n k d extra : ℕ) (clock : List Unit) (caps : PhysicalHead.Limits)
    (cache query factors one : Cursor) (bankForDot bankForScale : Product.Banks)
    (dotWork : PhysicalHead.Workspace) (ctrl : Control) (work : Workspace) :
    Option CacheRun := do
  let (first,bound) ← ScaleDot.fromCache n k d caps cache query factors one bankForDot dotWork
  let plan ← run extra clock ctrl work bankForScale bound
  return ⟨first,bound,plan⟩

set_option maxHeartbeats 1200000 in
theorem runCache_framed {n k d : ℕ} (f : FramedInput n k d) (unit : f.scale = 1)
    (dotWork : PhysicalHead.Workspace) (dotBanks scaleBanks : Product.Banks)
    (caps : PhysicalHead.Limits) (B W : ℕ)
    (hBirthClock : CacheBirthScan.clock (List.ofFn f.rows) ≤ caps.head.birthClock)
    (hFactorsClock : Product.ticksBound (1+2*magnitudeCells (Sources.factorWords f))
      (magnitudeCells (Sources.factorWords f)) ≤ caps.factorProduct.length)
    (hDotClock : DotTape.clockBound B ≤ caps.head.scoreProduct.length)
    (hScaleClock : Product.ticksBound (3*B+k) f.scaleNum.2.length ≤ caps.head.scoreProduct.length)
    (hSelectionClock : caps.head.selectionClock =
      PEJ3FixedScoreSelection.cappedClock n (3*B+k+2*f.scaleNum.2.length+f.scoreGrid.commonBirth))
    (hQuery : ∀ w ∈ Sources.queryWords f, w.2.length ≤ B)
    (hKey : ∀ i j, ((f.rows i).keys j).2.length ≤ B)
    (hScratch : dotWork.denominatorScratch.right.head? = some Cell.origin)
    (hScale : dotWork.head.scaleScratch.right.head? = some Cell.origin)
    (hAligned : dotWork.head.alignedScratch.right.head? = some Cell.origin)
    (hCleanDot : ∀ i, PEJ3FixedStack.Physical.Represents (dotBanks.read i) [])
    (hCleanScale : ∀ i, PEJ3FixedStack.Physical.Represents (scaleBanks.read i) [])
    (τ V : RationalWord) (hτ : 0 < τ.getValue)
    (hτd : 0 < value τ.denominator) (hVd : 0 < value V.denominator)
    (hτnW : τ.numerator.2.length ≤ W) (hτdW : τ.denominator.length ≤ W)
    (hVnW : V.numerator.2.length ≤ W) (hVdW : V.denominator.length ≤ W)
    (hSumW : ScaleDot.rawWidth f B+(n+1) ≤ W)
    (hDenW : (PEJ3WeightEncode.encode f.scoreGrid.denominator).length ≤ W)
    (l : Layout) (prod : ScaleProducts.Work Context) (init : Tapes)
    (cap : ℕ) (reserve bp op stale fp ft : List Cell) (fuel clock : List Unit)
    (hFuel : ScaleProducts.fixedClock W ≤ fuel.length)
    (hBase : prod.base.past = reserve++bp)
    (hCap : PEJ3FixedTape.ThresholdSearch.tickBound (5*W+3) (5*W) 1 (5*W+3) ≤ cap)
    (hReserve : 5*W+3 ≤ reserve.length+1)
    (dim : List Bool) (hDim : 0 < k) (dimension : value dim = k) (hInit : Initial init dim)
    (hClock :
      let F := 5*W+3+Nat.clog 2 k
      Product.ticksBound (dim.length+2+2*F+1) (dim.length+2+2*F+1) ≤ clock.length) :
    let c := Nat.clog 2 k
    let work : Workspace := ⟨buffer l.Dn.past l.Dn.tail,buffer l.Dd.past l.Dd.tail,
      prod.buffers,buffer fp ft,init⟩
    ∃ out num den,
      runCache n k d c clock caps f.cacheEnd f.nums f.factors f.scaleCursor dotBanks scaleBanks
        dotWork (Layout.control l τ V op stale cap fuel) work = some out ∧
      out.first.births.cacheEnd = f.cacheEnd ∧ out.first.words.cacheEnd = f.cacheEnd ∧
      Frame num out.planned.root.result.tapes.grid ∧ Frame den out.planned.root.result.tapes.upper ∧
      0 < value num ∧ 0 < value den ∧
      PEJ5FramedRowAndCache.scaleFromCache n d τ.getValue V.getValue f.query f.cacheEnd =
        some ⟨ScaleRoot.number num / ScaleRoot.number den,f.cacheEnd,
          2*f.cells.length,f.cells.length+1⟩ ∧
      (num,den) = ((PEJ5FramedRowAndCache.fractionOf
        (ScaleRoot.number num / ScaleRoot.number den)).numerator.2,
        (PEJ5FramedRowAndCache.fractionOf (ScaleRoot.number num / ScaleRoot.number den)).denominator) ∧
      out.bound.addScans ≤ (n+1)*(ScaleDot.rawWidth f B+(n+1)) ∧
      out.planned.search.formed.productTicks ≤ 4*ScaleProducts.fixedClock W ∧
      out.planned.search.threshold.ticks ≤
        PEJ3FixedTape.ThresholdSearch.tickBound (5*W+3) (5*W) 1 (5*W+3) ∧
      out.planned.root.charge ≤ canonicalBound dim.length (5*W+3) c := by
  dsimp only at hClock ⊢
  obtain ⟨first,dot,hDot,hBirth,hEnd,hRatio,hPositive,_,hDotDen,_,_,_,_,_,_,hDword,hSum,hAdds⟩ :=
    ScaleDot.fromCache_framed f unit dotWork dotBanks caps B hBirthClock hFactorsClock hDotClock
      hScaleClock hSelectionClock hQuery hKey hScratch hScale hAligned hCleanDot
  have hDotTape : dot.denominatorAfter = ⟨(encodeWord (false,dot.denominator)).reverse,[]⟩ := by
    simpa only [← hDword] using hDotDen
  have fits : ScaleProducts.Fits τ V dot.word W :=
    ⟨hτnW,hτdW,hVnW,hVdW,hSum.trans hSumW,(by change dot.denominator.length ≤ W; rw [hDword]; exact hDenW)⟩
  have dimPos : 0 < value dim := (by simpa only [dimension] using hDim)
  obtain ⟨plan,num,den,hPlan,hn,hd,hpn,hpd,hval,hWords,_,_,_,hProduct,hSearch,_,hRoot⟩ :=
    run_framed τ V dot dim l prod init scaleBanks W cap reserve bp op stale fp ft fuel clock
      hCleanScale hDotTape fits hFuel hτ hτd hVd hPositive hBase hCap hReserve dimPos hInit
      (by simpa only [dimension] using hClock)
  rw [dimension] at hPlan hval hWords hRoot
  rw [← hval] at hWords
  have hRef := ScaleDot.same_cache_scale f dot hRatio τ.getValue V.getValue
  rw [← hval] at hRef
  refine ⟨⟨first,dot,plan⟩,num,den,?_,hBirth,hEnd,hn,hd,hpn,hpd,hRef,hWords,hAdds,hProduct,hSearch,hRoot⟩
  unfold runCache
  rw [hDot]
  dsimp only [bind,Option.bind]
  rw [hPlan]
  rfl

end CoconutDecember.PEJ5WindowMachineTime.ScalePlan

namespace CoconutDecember.PEJ5WindowMachineTime.ScaleReady

open Turing TM2 MachineCost PEJ5InlineBool
open EntryMachine (Ports Labels Stmt Register Config Symbol)
open PEJ5UnaryPrecision (unaryMachine binary_unary_time)
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode encode_value)
open PEJ5FramedRowAndCache (fractionOf fractionOf_positive)
open NoPEBudgetMachine (dyadicWord)
open RowPrecisionMachine (readyBank)
open Function (update)

private def slots : Option Bool ↪ Fin 7 where
  toFun
    | none => 0
    | some false => 2
    | some true => 3
  inj' := by
    rintro (_ | (_ | _)) (_ | (_ | _)) h <;> first | rfl | contradiction

/-- Reuse the three empty multiplier ports after precision scheduling. -/
def child {A : Type} (p : Fin 7 ↪ Ports A) : Option Bool ↪ Ports A := slots.trans p

@[simp] theorem child_input {A : Type} (p : Fin 7 ↪ Ports A) : child p none = p 0 := rfl
@[simp] theorem child_spare {A : Type} (p : Fin 7 ↪ Ports A) : child p (some false) = p 2 := rfl
@[simp] theorem child_count {A : Type} (p : Fin 7 ↪ Ports A) : child p (some true) = p 3 := rfl

structure Code {A L S β : Type} (p : Fin 7 ↪ Ports A) (den : Ports A)
    (entry replay : Labels L) (ls : Option Bool ↪ Labels L) (shift done : Labels L)
    (reg : Register S ≃ β × Option Bool) (table : Labels L → Stmt A L S) : Prop where
  drain : table entry = EntryMachine.reverseInstruction (p 5) (p 2) entry replay
  restore : table replay = FeedbackCopy.replay (p 5) (p 2) (p 0) replay (ls none)
  convert : ∀ l, table (ls l) = liftStmt (child p) ls shift reg (unaryMachine.m l)
  lower : table shift = NoPEBudgetMachine.instruction (p 3) den shift done

def budget (q : Nat) (C M : ℚ) := dyadicWord q (fractionOf (1/C/M))

def ticks (q : Nat) := 2*(encode q).length+2 + ((q+1)*(2*(encode q).length+2)+(q+1))

private theorem child_blank {A L S : Type} [DecidableEq A] (p : Fin 7 ↪ Ports A)
    (pc : Labels L) (s : S) (amb : Ports A → List Symbol) (b a i q : Nat) (j : Option Bool) :
    (readyBank p pc s amb b a i q).stk (child p j) = [] := by
  rcases j with _ | (_ | _)
  all_goals simp [readyBank,RowPrecisionMachine.atRow,UnaryProduct.config,
    StoredFrames.atField,StoredFrames.tapes,FeedbackSchedule.markers]

/-- Every other stack is fixed by the end of the subroutine. In particular the
source precision and the raw frozen KV tapes survive the consuming conversion. -/
theorem shiftFromBank {A L S β : Type} [DecidableEq A] (p : Fin 7 ↪ Ports A)
    (den : Ports A) (outside : ∀ j, child p j ≠ den)
    (entry replay : Labels L) (ls : Option Bool ↪ Labels L) (shift done : Labels L)
    (reg : Register S ≃ β × Option Bool) (table : Labels L → Stmt A L S)
    (code : Code p den entry replay ls shift done reg table)
    (s : S) (saved : β) (register : reg.symm (saved,none) = (none,s))
    (bank : Ports A → List Symbol) (q : Nat) (C M : ℚ)
    (precision : bank (p 5) = (encode q).map some) (empty : ∀ j, bank (child p j) = [])
    (loaded : bank den = (fractionOf (1/C/M)).denominator.map some) :
    ∃ t ≤ ticks q, Runs (TM2.step table) ⟨some entry,(none,s),bank⟩
      ⟨some done,(none,s), update bank den ((budget q C M).denominator.map some)⟩ t := by
  have sep (i j : Fin 7) (ne : i ≠ j) : p i ≠ p j := fun eq => ne (p.injective eq)
  have source0 : bank (p 0) = [] := empty none
  have spare : bank (p 2) = [] := empty (some false)
  let copied := update bank (p 0) ((encode q).map some)
  have copy := SchedulerFrames.copy_cells (p 5) (p 2) (p 0)
    (sep _ _ (by decide)) (sep _ _ (by decide)) (sep _ _ (by decide))
    entry replay (ls none) table code.drain code.restore s bank spare
  rw [precision,source0,List.append_nil,List.length_map] at copy
  let afterCopy : Config A L S := ⟨some (ls none),(none,s),copied⟩
  have init : Linked (child p) ls shift reg saved bank (initList unaryMachine (encode q)) afterCopy := by
    refine ⟨rfl,register.symm,?_,?_⟩
    · rintro (_ | (_ | _))
      · exact Function.update_self ..
      · change (update bank (p 0) _) (p 2) = []
        rw [Function.update_of_ne (sep 2 0 (by decide)),spare]
      · change (update bank (p 0) _) (p 3) = []
        rw [Function.update_of_ne (sep 3 0 (by decide))]
        exact empty (some true)
    · intro h hn
      exact Function.update_of_ne (Ne.symm (hn none)) ..
  obtain ⟨cost⟩ : Nonempty (TM2OutputsInTime unaryMachine (encode q)
      (some (List.replicate q true)) ((q+1)*(2*(encode q).length+2))) := by
    simpa only [encode_value] using binary_unary_time (encode q)
  obtain ⟨mid,walk,pc,vr,ports,other⟩ := lift_trace (child p) ls shift reg unaryMachine.m table
    code.convert saved bank init cost.steps cost.evals_in_steps
  have stop (j : Option Bool) : (haltList unaryMachine (List.replicate q true)).stk j =
      (if j = some true then List.replicate q true else []) := by
    rcases j with _ | (_ | _) <;> rfl
  have same (j : Option Bool) : mid.stk (child p j) =
      if j = some true then FeedbackSchedule.markers q else [] := by
    rw [ports,stop]
    rcases j with _ | (_ | _) <;> simp [FeedbackSchedule.markers]
  have denRaw : mid.stk den = (fractionOf (1/C/M)).denominator.map some :=
    (other den outside).trans loaded
  have counter : mid.stk (p 3) = FeedbackSchedule.markers q := same (some true)
  have shifted := NoPEBudgetMachine.shift_loaded (p 3) den shift done table
    (outside (some true)) code.lower s mid.stk q _ counter denRaw
  have cfg : mid = ⟨some shift,(none,s),mid.stk⟩ := by
    change mid.l = some shift at pc
    change mid.var = reg.symm (saved,none) at vr
    cases mid
    simp_all
  have clean : update mid.stk (p 3) [] = bank := by
    funext h
    by_cases hh : ∃ j, child p j = h
    · obtain ⟨j,rfl⟩ := hh
      rw [empty]
      rcases j with _ | (_ | _)
      · change update mid.stk (p 3) [] (p 0) = []
        rw [Function.update_of_ne (sep 0 3 (by decide))]; exact same none
      · change update mid.stk (p 3) [] (p 2) = []
        rw [Function.update_of_ne (sep 2 3 (by decide))]; exact same (some false)
      · exact Function.update_self ..
    · have hout := not_exists.mp hh
      have diff : h ≠ p 3 := Ne.symm (hout (some true))
      rw [Function.update_of_ne diff]
      exact other _ hout
  rw [clean,← cfg] at shifted
  have all := RowPrecisionMachine.thenRun _ copy (RowPrecisionMachine.thenRun _ walk shifted)
  refine ⟨_,?_,all⟩
  have cap := cost.steps_le_m
  dsimp only [ticks]
  omega

theorem fromReady {A L S β : Type} [DecidableEq A] (p : Fin 7 ↪ Ports A) (den : Ports A)
    (outside : ∀ j, child p j ≠ den) (entry replay : Labels L)
    (ls : Option Bool ↪ Labels L) (shift done : Labels L) (reg : Register S ≃ β × Option Bool)
    (table : Labels L → Stmt A L S) (code : Code p den entry replay ls shift done reg table)
    (s : S) (saved : β) (register : reg.symm (saved,none) = (none,s))
    (amb : Ports A → List Symbol) (b a i q : Nat) (C M : ℚ)
    (loaded : (readyBank p entry s amb b a i q).stk den = (fractionOf (1/C/M)).denominator.map some) :
    let input := readyBank p entry s amb b a i q
    let τ := budget q C M
    (∃ t ≤ ticks q, Runs (TM2.step table) input
      ⟨some done,(none,s),update input.stk den (τ.denominator.map some)⟩ t) ∧
      0 < value τ.denominator ∧ τ.getValue = J5.noPEBudget q C M := by
  dsimp only
  refine ⟨shiftFromBank p den outside entry replay ls shift done reg table code s saved register _
    q C M (RowPrecisionMachine.readyBank_words p entry s amb b a i q).2
    (child_blank p entry s amb b a i q) loaded,?_,NoPEBudgetMachine.fixed_value q C M⟩
  rw [budget,dyadicWord,PEJ3FramedHeadBitTime.Precision.shift_value]
  exact Nat.mul_pos (fractionOf_positive _) (pow_pos (by decide) _)


/-- A signed origin, sign, magnitude and stop, before the caller's suffix. -/
def signedOrigin (w : Bool × List Bool) : List Symbol :=
  none :: some w.1 :: (w.2.map some ++ [none])

/-- A fixed coefficient from the model is compiled into the table. The
num port is already an origin-framed operand; rawDen is the shift tape. -/
def seedFixed {A L S : Type} (num rawDen : Ports A) (C M : ℚ) (next : Labels L) : Stmt A L S :=
  let word := fractionOf (1/C/M)
  RawEmbedding.literal num (signedOrigin word.numerator)
    (RawEmbedding.literal rawDen (word.denominator.map some) (.goto (fun _ => next)))

def preparedBank {A : Type} [DecidableEq A] (extra : Fin 3 ↪ Ports A)
    (bank : Ports A → List Symbol) (q : Nat) (C M : ℚ) : Ports A → List Symbol :=
  let τ := budget q C M
  update (update (update bank (extra 0) (signedOrigin τ.numerator ++ bank (extra 0))) (extra 1)
    (τ.denominator.map some)) (extra 2) (SchedulerFrames.pack true τ.denominator (bank (extra 2)))

structure FrameCode {A L S : Type} (src scratch dst : Ports A)
    (entry drain replay header done : Labels L) (table : Labels L → Stmt A L S) : Prop where
  seed : table entry = SchedulerFrames.seed dst drain
  drainCode : table drain = EntryMachine.reverseInstruction src scratch drain replay
  replayCode : table replay = FeedbackCopy.replay src scratch dst replay header
  headerCode : table header = SchedulerFrames.pushHeader dst true done

/-- Starting literally at the scheduler output, seed the two fixed-coefficient
operands, preserve port 5 across the unary call, and frame the shifted
denominator at a second origin. No cache is reconstructed. -/
theorem prepare {A L S β : Type} [DecidableEq A] (p : Fin 7 ↪ Ports A)
    (extra : Fin 3 ↪ Ports A) (separate : ∀ i j, p i ≠ extra j)
    (entry copy replay : Labels L) (ls : Option Bool ↪ Labels L) (shift frame : Labels L)
    (drain restore header done : Labels L) (reg : Register S ≃ β × Option Bool)
    (table : Labels L → Stmt A L S) (C M : ℚ)
    (seed : table entry = seedFixed (extra 0) (extra 1) C M copy)
    (code : Code p (extra 1) copy replay ls shift frame reg table)
    (pack : FrameCode (extra 1) (p 2) (extra 2) frame drain restore header done table)
    (s : S) (saved : β) (register : reg.symm (saved,none) = (none,s))
    (amb : Ports A → List Symbol) (b a i q : Nat)
    (emptyRaw : (readyBank p entry s amb b a i q).stk (extra 1) = []) :
    let start := readyBank p entry s amb b a i q
    let τ := budget q C M
    let final := preparedBank extra start.stk q C M
    (∃ t ≤ 1+ticks q+(2*τ.denominator.length+4),
      Runs (TM2.step table) start ⟨some done,(none,s),final⟩ t) ∧
      final (p 5) = (encode q).map some ∧
      final (extra 0) = signedOrigin τ.numerator ++ start.stk (extra 0) ∧
      final (extra 2) = SchedulerFrames.pack true τ.denominator (start.stk (extra 2)) ∧
      0 < value τ.denominator ∧ τ.getValue = J5.noPEBudget q C M := by
  dsimp only
  let old := (readyBank p entry s amb b a i q).stk
  let w := fractionOf (1/C/M)
  let τ := budget q C M
  let num := update old (extra 0) (signedOrigin w.numerator ++ old (extra 0))
  let bank := update num (extra 1) (w.denominator.map some)
  have apart (i j : Fin 3) (h : i ≠ j) : extra i ≠ extra j := fun e => h (extra.injective e)
  have ni : extra 1 ≠ extra 0 := apart _ _ (by decide)
  have first : Runs (TM2.step table) (readyBank p entry s amb b a i q)
      ⟨some copy,(none,s),bank⟩ 1 := by
    change Runs (TM2.step table) ⟨some entry,(none,s),old⟩ _ 1
    have eh : num (extra 1) = [] := by
      simpa only [num,Function.update_of_ne ni] using emptyRaw
    simp only [Runs,Function.iterate_one, Option.bind_some, TM2.step,seed,seedFixed,
      RawEmbedding.literal_exec,TM2.stepAux,Option.some.injEq]
    change TM2.Cfg.mk _ _ (update num (extra 1) (_ ++ num (extra 1))) = _
    rw [eh,List.append_nil]
  have old5 := (RowPrecisionMachine.readyBank_words p entry s amb b a i q).2
  have untouched (j : Fin 7) : bank (p j) = old (p j) := by
    simp only [bank,num,Function.update_of_ne (separate j 1),Function.update_of_ne (separate j 0)]
  have spare (j : Option Bool) : bank (child p j) = [] :=
    (untouched (slots j)).trans (child_blank p entry s amb b a i q j)
  obtain ⟨t,limit,run⟩ := shiftFromBank p (extra 1) (fun j => separate (slots j) 1)
    copy replay ls shift frame reg table code s saved register bank q C M
    ((untouched 5).trans old5) spare (Function.update_self ..)
  let shifted := update num (extra 1) (τ.denominator.map some)
  have join : update bank (extra 1) (τ.denominator.map some) = shifted := Function.update_idem ..
  change Runs (TM2.step table) _ ⟨some frame,(none,s),update bank (extra 1) (τ.denominator.map some)⟩ t at run
  rw [join] at run
  have blank : shifted (p 2) = [] := by
    simp only [shifted,num,Function.update_of_ne (separate 2 1),Function.update_of_ne (separate 2 0)]
    exact child_blank p entry s amb b a i q (some false)
  have denFrame := SchedulerFrames.copy_loaded (extra 1) (p 2) (extra 2) frame drain restore header done
    true table (separate 2 1).symm (apart _ _ (by decide)) (separate 2 2)
    pack.seed pack.drainCode pack.replayCode pack.headerCode s shifted τ.denominator (Function.update_self ..) blank
  have oldTail : shifted (extra 2) = old (extra 2) := by
    simp only [shifted,num,Function.update_of_ne (apart 2 1 (by decide)),
      Function.update_of_ne (apart 2 0 (by decide))]
  rw [oldTail] at denFrame
  have chain := RowPrecisionMachine.thenRun _ (RowPrecisionMachine.thenRun _ first run) denFrame
  refine ⟨⟨_,?_,chain⟩,?_,?_,Function.update_self ..,?_,NoPEBudgetMachine.fixed_value q C M⟩
  · dsimp only [τ]
    omega
  · simpa only [preparedBank,Function.update_of_ne (separate 5 2),Function.update_of_ne (separate 5 1),
      Function.update_of_ne (separate 5 0)] using old5
  · simp only [preparedBank,Function.update_of_ne (apart 0 2 (by decide)),
      Function.update_of_ne (apart 0 1 (by decide)),Function.update_self]
  · rw [budget,dyadicWord,PEJ3FramedHeadBitTime.Precision.shift_value]
    exact Nat.mul_pos (fractionOf_positive _) (pow_pos (by decide) _)

theorem signedOrigin_wire (word : Bool × List Bool) :
    signedOrigin word = StoredFrames.wire (PEJ3ScoreTape.Cell.origin :: PEJ3ScoreTape.encodeWord word) := by
  simp [signedOrigin,StoredFrames.wire,PEJ3ScoreTape.encodeWord,List.map_map,Function.comp_def]

theorem pack_origin_wire (bits : List Bool) (tail : List Symbol) :
    SchedulerFrames.pack true bits tail =
      StoredFrames.wire (PEJ3ScoreTape.Cell.origin :: PEJ3ScoreTape.encodeWord (false,bits)) ++ tail := by
  rw [← signedOrigin_wire]
  simp [signedOrigin,SchedulerFrames.pack]

theorem positive_numerator (q : Nat) (C M : ℚ) (hC : 0 < C) (hM : 0 < M) :
    (budget q C M).numerator.1 = false ∧ 0 < value (budget q C M).numerator.2 := by
  apply PEJ3FramedHeadBitTime.Precision.positiveNumerator
  · change 0 < value (PEJ3FramedHeadBitTime.Precision.shift q (fractionOf (1/C/M)).denominator)
    rw [PEJ3FramedHeadBitTime.Precision.shift_value]
    exact Nat.mul_pos (fractionOf_positive _) (pow_pos (by decide) _)
  · rw [budget,NoPEBudgetMachine.fixed_value]
    unfold J5.noPEBudget J5.rowUnit
    positivity

/-- The two origin-framed result ports carry precisely the right stacks of
the unsigned multiplier operands. A downstream cell tail can be chosen from
the old port suffix; the remaining host symbols stay behind it. With empty
cell tails the remaining suffixes may be completely arbitrary. -/
theorem preparedOperands {A : Type} [DecidableEq A] (extra : Fin 3 ↪ Ports A)
    (old : Ports A → List Symbol) (q : Nat) (C M : ℚ) (hC : 0 < C) (hM : 0 < M)
    (numPast numTail denPast denTail : List PEJ3ScoreTape.Cell)
    (numRest denRest : List Symbol)
    (numSuffix : old (extra 0) = StoredFrames.wire numTail ++ numRest)
    (denSuffix : old (extra 2) = StoredFrames.wire denTail ++ denRest) :
    let τ := budget q C M
    let final := preparedBank extra old q C M
    final (extra 0) =
      StoredFrames.wire (PEJ3FixedTape.Threshold.unsigned τ.numerator.2 numPast numTail).right ++ numRest ∧
    final (extra 2) =
      StoredFrames.wire (PEJ3FixedTape.Threshold.unsigned τ.denominator denPast denTail).right ++ denRest ∧
    0 < value τ.denominator ∧ 0 < τ.getValue ∧ τ.getValue = J5.noPEBudget q C M := by
  dsimp only
  let τ := budget q C M
  have sign := (positive_numerator q C M hC hM).1
  have num : τ.numerator = (false,τ.numerator.2) := Prod.ext sign rfl
  have apart (i j : Fin 3) (h : i ≠ j) : extra i ≠ extra j := fun e => h (extra.injective e)
  have data : τ.getValue = J5.noPEBudget q C M := NoPEBudgetMachine.fixed_value q C M
  refine ⟨?_,?_,?_,?_,data⟩
  · simp only [preparedBank,Function.update_of_ne (apart 0 2 (by decide)),
      Function.update_of_ne (apart 0 1 (by decide)),Function.update_self]
    change signedOrigin τ.numerator ++ old (extra 0) = _
    rw [num,signedOrigin_wire,numSuffix]
    simp [PEJ3FixedTape.Threshold.unsigned,PEJ3FixedTape.Threshold.buffer,StoredFrames.wire,
      List.append_assoc]
  · simp only [preparedBank,Function.update_self,pack_origin_wire,denSuffix]
    simp [PEJ3FixedTape.Threshold.unsigned,PEJ3FixedTape.Threshold.buffer,StoredFrames.wire,
      List.append_assoc]
  · change 0 < value (PEJ3FramedHeadBitTime.Precision.shift q (fractionOf (1/C/M)).denominator)
    rw [PEJ3FramedHeadBitTime.Precision.shift_value]
    exact Nat.mul_pos (fractionOf_positive _) (pow_pos (by decide) _)
  · change 0 < τ.getValue
    rw [data]
    unfold J5.noPEBudget J5.rowUnit
    positivity

end CoconutDecember.PEJ5WindowMachineTime.ScaleReady

namespace CoconutDecember.PEJ5WindowMachineTime.ScalePlan

open Turing TM2 MachineCost
open EntryMachine (Ports Labels Symbol Register Stmt)
open RowPrecisionMachine (readyBank)
open PEJ3ScoreTape (Cell)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord)

/-- The actual NoPE scheduler endpoint holds the exact wire operands
consumed by the scale planner, even with live data behind either frame. -/
theorem readyControls {A L S β : Type} [DecidableEq A] (p : Fin 7 ↪ Ports A)
    (extra : Fin 3 ↪ Ports A) (separate : ∀ i j, p i ≠ extra j)
    (entry copy replay : Labels L) (ls : Option Bool ↪ Labels L) (shift frame : Labels L)
    (drain restore header done : Labels L) (reg : Register S ≃ β × Option Bool)
    (table : Labels L → Stmt A L S) (C M : ℚ) (hC : 0 < C) (hM : 0 < M)
    (seed : table entry = ScaleReady.seedFixed (extra 0) (extra 1) C M copy)
    (code : ScaleReady.Code p (extra 1) copy replay ls shift frame reg table)
    (pack : ScaleReady.FrameCode (extra 1) (p 2) (extra 2) frame drain restore header done table)
    (s : S) (saved : β) (regReady : reg.symm (saved,none) = (none,s))
    (amb : Ports A → List Symbol) (b a i q : ℕ) (layout : Layout) (V : RationalWord)
    (op stale : List Cell) (cap : ℕ) (fuel : List Unit) (numRest denRest : List Symbol)
    (emptyRaw : (readyBank p entry s amb b a i q).stk (extra 1) = [])
    (numTail : (readyBank p entry s amb b a i q).stk (extra 0) =
      StoredFrames.wire layout.τn.tail ++ numRest)
    (denTail : (readyBank p entry s amb b a i q).stk (extra 2) =
      StoredFrames.wire layout.τd.tail ++ denRest) :
    let start := readyBank p entry s amb b a i q
    let τ := ScaleReady.budget q C M
    let ctrl := Layout.control layout τ V op stale cap fuel
    let final := ScaleReady.preparedBank extra start.stk q C M
    (∃ t ≤ 1+ScaleReady.ticks q+2*τ.denominator.length+4,
      Runs (TM2.step table) start ⟨some done,(none,s),final⟩ t) ∧
      final (extra 0) = StoredFrames.wire ctrl.tauNumerator.right ++ numRest ∧
      final (extra 2) = StoredFrames.wire ctrl.tauDenominator.right ++ denRest ∧
      (∀ port, (∀ j, port ≠ extra j) → final port = start.stk port) ∧
      0 < value τ.denominator ∧ 0 < τ.getValue ∧ τ.getValue = J5.noPEBudget q C M := by
  obtain ⟨⟨t,ht,hr⟩,_,_,_,_,_⟩ := ScaleReady.prepare p extra separate entry copy replay ls shift frame
    drain restore header done reg table C M seed code pack s saved regReady amb b a i q emptyRaw
  obtain ⟨n,d,dp,tp,val⟩ := ScaleReady.preparedOperands extra
    (readyBank p entry s amb b a i q).stk q C M hC hM layout.τn.past layout.τn.tail
    layout.τd.past layout.τd.tail numRest denRest numTail denTail
  refine ⟨⟨t,by omega,hr⟩,n,d,?_,dp,tp,val⟩
  intro port away
  simp only [ScaleReady.preparedBank,Function.update_of_ne (away 0),
    Function.update_of_ne (away 1),Function.update_of_ne (away 2)]

end CoconutDecember.PEJ5WindowMachineTime.ScalePlan

namespace CoconutDecember.PEJ5WindowMachineTime.LayerOutputResidual

open I4 I10
open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3BitSubtract (value)
open PEJ3AffineToBirthCache (Arithmetic affineCoordinate affineCoordinate_spec)
open PEJ5FramedRowAndCache (HeadResult HeadPrepared ScaleResult BuiltTape HiddenAt fractionOf
  fractionOf_value fractionOf_positive prepareHead scaleFromCache scoreFrames runHead emit emit_framed)
open PEJ3FramedHeadBitTime hiding HeadResult

private def laneWord {v : ℕ} (head : Output.Consumed v) (i : Fin v) : RationalWord :=
  ⟨head.frame.words[i.val]'(by rw [head.laneCount]; exact i.isLt), List.replicate head.frame.grid false ++ [true]⟩

private theorem denDyadic (g : ℕ) : value (List.replicate g false ++ [true]) = 2^g := by
  induction g with
  | zero => rfl
  | succ g ih =>
    simp only [List.replicate_succ, List.cons_append, value, PEJ3BitSubtract.digit, Nat.zero_add,
      ih, pow_succ]
    omega

theorem laneWord_spec {v : ℕ} (head : Output.Consumed v) (i : Fin v) :
    0 < value (laneWord head i).denominator ∧ (laneWord head i).getValue = head.readout i := by
  refine ⟨?_, ?_⟩
  · change 0 < value (List.replicate head.frame.grid false ++ [true])
    rw [denDyadic]
    positivity
  · simp [laneWord, RationalWord.getValue, Output.Consumed.readout, denDyadic,
      PEJ3BirthValueTape.decodeSigned]

/-- A real measured head execution supplies the received grid and signed
lane words, including the ceiling-free read and rewind receipts. -/
theorem runHead_consumed {d : ℕ} (W : HeadWeights d) (bits n : ℕ) (τ V : ℚ)
    (input : Fin d → RationalWord) (cache : Cursor) (rest : List Cell)
    {out : HeadResult W.qkDim W.valueDim} (running : runHead W bits n τ V input cache = some out) :
    let grid := List.replicate (J5.vectorBits W.valueDim τ) ()
    let b := J3.exponentialBits (n+1) τ V
    ∃ (p : HeadPrepared W.qkDim W.valueDim) (s : ScaleResult) (back : ℕ)
        (written : PEJ3FramedHeadBitTime.HeadResult W.valueDim) (got : Output.Consumed W.valueDim),
      prepareHead W bits input cache = some p ∧
      scaleFromCache n W.valueDim τ V p.query p.appended.appended.tape = some s ∧
      (let f := scoreFrames p.query s.scale
       PEJ3FramedHeadBitTime.runFromCacheEndAt n W.qkDim W.valueDim b (6*b+2)
         ⟨[], encodeWord (false, PEJ3WeightEncode.encode b)⟩ grid s.cacheAfter
         f.numerators.input f.factors.input f.scaleNumerator.input ⟨[],rest⟩ = some (back,written)) ∧
      Output.consumeFromEnd W.valueDim written.output.cursor = some got ∧
      got.readout = out.readout ∧ got.frameReads = written.output.writes ∧
      got.headMoves = written.output.writes + (written.output.writes-1) := by
  dsimp only
  obtain ⟨p,s,back,reference,hp,hs,_,ho,hr,_⟩ :=
    runHead_measured_entry W bits n τ V input cache ⟨[],rest⟩ running
  let grid := List.replicate (J5.vectorBits W.valueDim τ) ()
  let f := scoreFrames p.query s.scale
  obtain ⟨written,hw,agrees,houtput⟩ :=
    PEJ3FramedHeadBitTime.runFromCacheEndAt_spec n W.qkDim W.valueDim τ V s.cacheAfter
      f.numerators.input f.factors.input f.scaleNumerator.input ⟨[],rest⟩ back reference hr
  obtain ⟨got,hread,_,_,_,_,reads,moves,values⟩ := Output.consumeFromEnd_written grid
    (fun i => (written.lanes i).word) rest written.output.cursor (congrArg Output.Written.cursor houtput)
  refine ⟨p,s,back,written,got,hp,hs,hw,hread,?_,?_,?_⟩
  · rw [ho, agrees.2.2.2.2.2.2.1]
    exact funext values
  · simpa [houtput, Output.writeRows_spec] using reads
  · simpa [houtput, Output.writeRows_spec] using moves

/-- Include the residual as the first weighted input with coefficient one.
All ordinary weights and biases belong to the fixed layer. -/
def coordinate {d : ℕ} (W : LayerWeights d) (bias : LayerBiases W)
    (hidden : Fin d → RationalWord) (received : (h : Fin W.headCount) → Output.Consumed (W.valueDims h))
    (i : Fin d) : Arithmetic :=
  let joined := concatHeads W.valueDims (fun h j => laneWord (received h) j)
  affineCoordinate (Fin.cons (fractionOf 1) (fun j => fractionOf (W.WO i j)))
    (Fin.cons (hidden i) joined) (fractionOf (bias.bO i))

def residual {d : ℕ} (W : LayerWeights d) (bias : LayerBiases W)
    (hidden : Fin d → RationalWord) (received : (h : Fin W.headCount) → Output.Consumed (W.valueDims h)) :
    Fin d → ℚ :=
  (fun i => (hidden i).getValue) +
    rationalAffine W.WO bias.bO (concatHeads W.valueDims (fun h => (received h).readout))

theorem coordinate_spec {d : ℕ} (W : LayerWeights d) (bias : LayerBiases W)
    (hidden : Fin d → RationalWord) (hp : ∀ i, 0 < value (hidden i).denominator)
    (received : (h : Fin W.headCount) → Output.Consumed (W.valueDims h)) (i : Fin d) :
    0 < value (coordinate W bias hidden received i).word.denominator ∧
      (coordinate W bias hidden received i).word.getValue = residual W bias hidden received i := by
  let input := concatHeads W.valueDims (fun h j => laneWord (received h) j)
  let coeff := Fin.cons (α := fun _ => RationalWord) (fractionOf 1) (fun j => fractionOf (W.WO i j))
  have hc : ∀ j, 0 < value (coeff j).denominator := by
    intro j
    refine Fin.cases (fractionOf_positive 1) (fun k => fractionOf_positive _) j
  have hx : ∀ j, 0 < value (Fin.cons (α := fun _ => RationalWord) (hidden i) input j).denominator := by
    intro j
    refine Fin.cases (hp i) (fun k => ?_) j
    exact (laneWord_spec _ _).1
  have h := affineCoordinate_spec coeff (Fin.cons (hidden i) input) (fractionOf (bias.bO i))
    hc hx (fractionOf_positive _)
  refine ⟨h.1, ?_⟩
  change (affineCoordinate coeff _ _).word.getValue = _
  rw [h.2, Fin.sum_univ_succ]
  simp only [coeff, Fin.cons_zero, Fin.cons_succ, fractionOf_value, one_mul, residual,
    Pi.add_apply, rationalAffine, Matrix.mulVec, dotProduct, add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (W.WO i j * ·)
  exact (laneWord_spec _ _).2

structure Written (d : ℕ) where
  coordinates : Vector Arithmetic d
  tape : BuiltTape
  booleanScans : ℕ

def write {d : ℕ} (W : LayerWeights d) (bias : LayerBiases W)
    (hidden : Fin d → RationalWord) (received : (h : Fin W.headCount) → Output.Consumed (W.valueDims h)) :
    Written d :=
  let terms := Vector.ofFn (coordinate W bias hidden received)
  let cells := wordCells (fun i : Fin d => terms[i.val].word) ++ [Cell.endRows]
  ⟨terms, emit cells, (terms.toList.map Arithmetic.scans).sum⟩

/-- The tape presented to the first layer normalization has the exact WO
residual. Word multiplication and signed addition carry the existing
Boolean scan meter; the frame write and rewind have separate counts. -/
theorem write_spec {d : ℕ} (W : LayerWeights d) (bias : LayerBiases W)
    (hidden : Fin d → RationalWord) (hp : ∀ i, 0 < value (hidden i).denominator)
    (received : (h : Fin W.headCount) → Output.Consumed (W.valueDims h)) :
    let out := write W bias hidden received
    let words := fun i : Fin d => out.coordinates[i.val].word
    let cells := wordCells words ++ [Cell.endRows]
    HiddenAt out.tape.input (residual W bias hidden received) ∧
      out.tape.input = ⟨[], cells⟩ ∧ out.tape.writes = cells.length ∧
      out.tape.rewind = cells.length ∧
      out.booleanScans = ((List.ofFn (coordinate W bias hidden received)).map Arithmetic.scans).sum := by
  let words := fun i : Fin d => (coordinate W bias hidden received i).word
  let cells := wordCells words ++ [Cell.endRows]
  have mapped : (fun i : Fin d => (write W bias hidden received).coordinates[i.val].word) = words := by
    funext i
    simp [write, words]
  have tape : (write W bias hidden received).tape = ⟨⟨[],cells⟩, cells.length, cells.length⟩ := by
    change emit (wordCells (fun i : Fin d =>
      (write W bias hidden received).coordinates[i.val].word) ++ [Cell.endRows]) = _
    rw [mapped, emit_framed]
  have stored : HiddenAt (write W bias hidden received).tape.input (residual W bias hidden received) := by
    refine ⟨words, [], [], ?_, fun i => (coordinate_spec W bias hidden hp received i).1,
      fun i => (coordinate_spec W bias hidden hp received i).2⟩
    rw [tape]
  refine ⟨stored, ?_, ?_, ?_, ?_⟩
  · rw [tape, mapped]
  · rw [tape, mapped]
  · rw [tape, mapped]
  · simp [write, Vector.toList_ofFn]

/-- An actual emitted head frame, read at its returned cursor. -/
def FromHead {d : ℕ} (W : HeadWeights d) (bits n : ℕ) (τ V : ℚ)
    (input : Fin d → RationalWord) (cache : Cursor) (got : Output.Consumed W.valueDim) : Prop :=
  let grid := List.replicate (J5.vectorBits W.valueDim τ) ()
  let b := J3.exponentialBits (n+1) τ V
  ∃ (p : HeadPrepared W.qkDim W.valueDim) (s : ScaleResult) (back : ℕ)
      (written : PEJ3FramedHeadBitTime.HeadResult W.valueDim),
    prepareHead W bits input cache = some p ∧
    scaleFromCache n W.valueDim τ V p.query p.appended.appended.tape = some s ∧
    (let f := scoreFrames p.query s.scale
     runFromCacheEndAt n W.qkDim W.valueDim b (6*b+2)
       ⟨[], encodeWord (false, PEJ3WeightEncode.encode b)⟩ grid s.cacheAfter
       f.numerators.input f.factors.input f.scaleNumerator.input ⟨[],[]⟩ = some (back,written)) ∧
    Output.consumeFromEnd W.valueDim written.output.cursor = some got ∧
    got.frameReads = written.output.writes ∧
    got.headMoves = written.output.writes + (written.output.writes-1)

open private collect from PEJ5FramedRowAndCache

private theorem fromCollect {n : ℕ} {α : Fin n → Type} (jobs : (i : Fin n) → Option (α i))
    (heads : (i : Fin n) → α i) (ok : collect jobs = some heads) : ∀ i, jobs i = some (heads i) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    unfold collect at ok
    obtain ⟨hd, headEq, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tl, tailEq, joined⟩ := Option.bind_eq_some_iff.mp next
    have eq : Fin.cases hd tl = heads := Option.some.inj joined
    rw [←eq]
    exact Fin.cases headEq (ih (fun i => jobs i.succ) tl tailEq)

/-- Invert a successful layer invocation. Its real head computations
furnish the dyadic words, whose residual is the exact operand of the two
normalizations and FFN in the layer's original returned hidden tape. -/
theorem runLayer_residual {d D : ℕ} (net : Fin D → LayerWeights d) (R : Fin D → ℚ)
    (j : Fin D) (bias : LayerBiases (net j)) (eps : ℚ) (pe : Bool)
    (a k len dmax n : ℕ) (caches : PEJ5FramedRowAndCache.LayerTapes (net j))
    (input : Fin d → RationalWord) (hp : ∀ i, 0 < value (input i).denominator)
    (past tail : List Cell) {out : PEJ5FramedRowAndCache.LayerResult (net j)}
    (ok : PEJ5FramedRowAndCache.runLayer net R j bias eps pe a k len dmax n caches
      ⟨past, wordCells input ++ Cell.endRows :: tail⟩ = some out) :
    let W := net j
    let plan := PEJ5FramedRowAndCache.layerPlan net R j eps pe a k len dmax n
    ∃ received : (h : Fin W.headCount) → Output.Consumed (W.valueDims h),
      (∀ h, FromHead (W.heads h) plan.1 n plan.2 ((W.heads h).bounds (R j)).V
        input (caches h) (received h) ∧ (received h).readout = (out.heads h).readout) ∧
      HiddenAt (write W bias input received).tape.input (residual W bias input received) ∧
      out.hidden = PEJ5FramedRowAndCache.emitHidden
        (rationalLayerTail W bias eps plan (decide (j.val+1=D)) (residual W bias input received)) := by
  let W := net j
  let plan := PEJ5FramedRowAndCache.layerPlan net R j eps pe a k len dmax n
  let jobs (h : Fin W.headCount) :=
    runHead (W.heads h) plan.1 n plan.2 ((W.heads h).bounds (R j)).V input (caches h)
  unfold PEJ5FramedRowAndCache.runLayer at ok
  rw [PEJ3AffineToBirthCache.readHidden_framed input hp past (Cell.endRows :: tail)] at ok
  simp only [bind, Option.bind_some] at ok
  change (collect jobs).bind _ = some out at ok
  obtain ⟨heads,hjobs,answer⟩ := Option.bind_eq_some_iff.mp ok
  have getHead : out.heads = heads := by rw [← Option.some.inj answer]
  have tape : out.hidden = PEJ5FramedRowAndCache.emitHidden (rationalLayerTail W bias eps plan
      (decide (j.val+1=D)) ((fun i => (input i).getValue) +
        rationalAffine W.WO bias.bO (concatHeads W.valueDims (fun h => (heads h).readout)))) := by
    rw [← Option.some.inj answer]
  have consumed (h : Fin W.headCount) : ∃ got, FromHead (W.heads h) plan.1 n plan.2
      ((W.heads h).bounds (R j)).V input (caches h) got ∧ got.readout = (heads h).readout := by
    obtain ⟨p,s,back,written,got,hp,hs,hw,hread,values,hr,hm⟩ := runHead_consumed (W.heads h)
      plan.1 n plan.2 ((W.heads h).bounds (R j)).V input (caches h) [] (fromCollect jobs heads hjobs h)
    exact ⟨got, ⟨p,s,back,written,hp,hs,hw,hread,hr,hm⟩, values⟩
  choose received physical values using consumed
  refine ⟨received, fun h => ⟨physical h, by rw [getHead, values]⟩,
    (write_spec W bias input hp received).1, ?_⟩
  change out.hidden = PEJ5FramedRowAndCache.emitHidden (rationalLayerTail W bias eps plan
    (decide (j.val+1=D)) (residual W bias input received))
  simpa only [residual, funext values] using tape

/-- Physical transfer from the emitted residual to a normalization input
stack. Both stack suffixes survive; the copy stage charges two actual
transitions per stored symbol. -/
theorem residual_copy {K β : Type} [DecidableEq K] {d : ℕ} (W : LayerWeights d)
    (bias : LayerBiases W) (hidden : Fin d → RationalWord)
    (received : (h : Fin W.headCount) → Output.Consumed (W.valueDims h))
    (source backup dest : K) (sb : source ≠ backup) (sd : source ≠ dest) (bd : backup ≠ dest)
    (base : K → List (Option Bool)) (host : β) (tail old : List (Option Bool)) :
    let built := (write W bias hidden received).tape
    let payload := StoredFrames.wire built.input.right
    MachineCost.Runs (Turing.TM2.step (FeedbackCopy.controller d source backup dest))
      (StoredFrames.atField source backup dest base (FeedbackCopy.fieldLabel d 0) host
        (payload ++ tail) [] old)
      (StoredFrames.atField source backup dest base (.inr true) host (payload ++ tail) [] (payload ++ old))
      (2 * built.writes) := by
  let words := fun i : Fin d => (coordinate W bias hidden received i).word
  have h := FeedbackCopy.controller_exact source backup dest sb sd bd base host words tail old
  simpa [write, emit_framed, StoredFrames.storage, StoredFrames.wire, words] using h


end CoconutDecember.PEJ5WindowMachineTime.LayerOutputResidual

namespace CoconutDecember.PEJ5WindowMachineTime.LayerOutputResidual

open PEJ3CacheRoundCodes (RationalWord)
open PEJ3AffineToBirthCache (Arithmetic affineCoordinate)
open PEJ3BitMultiply (mul mulScans mul_length_le mul_scans_le)

open private wordProduct wordSum timesSigned plusSigned from PEJ3AffineToBirthCache

/-- Width bounds apply to the literal magnitude and denominator words,
including high zero padding. -/
def Fits (w : RationalWord) (B : ℕ) : Prop := w.numerator.2.length ≤ B ∧ w.denominator.length ≤ B

private theorem fitsMono {w : RationalWord} {B C : ℕ} (h : Fits w B) (le : B ≤ C) : Fits w C :=
  ⟨h.1.trans le,h.2.trans le⟩

private theorem multiplyBound {x y : List Bool} {B : ℕ} (hx : x.length ≤ B) (hy : y.length ≤ B) :
    (mul x y).length ≤ 3*B ∧ mulScans x y ≤ B*(3*B+4) :=
  ⟨(mul_length_le x y).trans (by omega),
    (mul_scans_le x y).trans (Nat.mul_le_mul hy (by omega))⟩

private theorem productBound {x y : RationalWord} {B : ℕ} (hx : Fits x B) (hy : Fits y B) :
    Fits (wordProduct x y).word (3*B) ∧ (wordProduct x y).scans ≤ 2*(B*(3*B+4))+1 := by
  have n := multiplyBound hx.1 hy.1
  have d := multiplyBound hx.2 hy.2
  refine ⟨⟨n.1,d.1⟩, ?_⟩
  change mulScans _ _ + mulScans _ _ + 1 ≤ _
  omega

private theorem sumBound {x y : RationalWord} {B : ℕ} (hx : Fits x B) (hy : Fits y B) :
    Fits (wordSum x y).word (3*B+1) ∧ (wordSum x y).scans ≤ 3*(B*(3*B+4))+9*B+3 := by
  have l := multiplyBound hx.1 hy.2
  have r := multiplyBound hy.1 hx.2
  have d := multiplyBound hx.2 hy.2
  have signed := PEJ3SignedSubtract.sub_spec x.numerator.1 (mul x.numerator.2 y.denominator)
    (!y.numerator.1) (mul y.numerator.2 x.denominator)
  have widths := signed.2.1
  have scans := signed.2.2
  dsimp only [wordSum, plusSigned, Fits]
  exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- For a fixed number of coordinates, this bound is linear in the input
word width. The constant accounts for the unreduced cross products. -/
def maxWidth (B n : ℕ) : ℕ := 4^n*(3*(B+1))

def scanStep (W : ℕ) : ℕ := 5*(W*(3*W+4))+9*W+4

private theorem width_succ (B n : ℕ) : maxWidth B (n+1) = 4*maxWidth B n := by
  simp only [maxWidth, pow_succ]
  ring

private theorem width_large (B n : ℕ) : 3*B+1 ≤ maxWidth B n := by
  induction n with
  | zero => simp [maxWidth]
  | succ n ih => rw [width_succ]; omega

private theorem scanMono {x y : ℕ} (h : x ≤ y) : scanStep x ≤ scanStep y := by
  have p := Nat.mul_le_mul h (show 3*x+4 ≤ 3*y+4 by omega)
  unfold scanStep
  omega

/-- Actual scan counters of the signed product, denominator product, cross
multiplications, carry/borrow and dispatch in every affine term. -/
theorem affine_scan_bound {n : ℕ} (ws xs : Fin n → RationalWord) (bias : RationalWord)
    (B : ℕ) (hw : ∀ j, Fits (ws j) B) (hx : ∀ j, Fits (xs j) B) (hb : Fits bias B) :
    let out := affineCoordinate ws xs bias
    Fits out.word (maxWidth B n) ∧ out.scans ≤ n * scanStep (maxWidth B n) := by
  induction n with
  | zero =>
    dsimp only [affineCoordinate]
    exact ⟨fitsMono hb (by have := width_large B 0; omega), Nat.zero_le _⟩
  | succ n ih =>
    let tail := affineCoordinate (fun j : Fin n => ws j.succ) (fun j => xs j.succ) bias
    let prod := wordProduct (ws 0) (xs 0)
    let M := maxWidth B n
    have large : 3*B+1 ≤ M := width_large B n
    obtain ⟨fitTail,costTail⟩ := ih (fun j => ws j.succ) (fun j => xs j.succ)
      (fun j => hw j.succ) (fun j => hx j.succ)
    change Fits tail.word M at fitTail
    change tail.scans ≤ n*scanStep M at costTail
    obtain ⟨fitProd,costSmall⟩ := productBound (hw 0) (hx 0)
    have fitP : Fits prod.word M := fitsMono fitProd (by omega)
    have prodCost : prod.scans ≤ 2*(M*(3*M+4))+1 :=
      (productBound (fitsMono (hw 0) (by omega : B ≤ M))
        (fitsMono (hx 0) (by omega : B ≤ M))).2
    obtain ⟨fitSum,sumCost⟩ := sumBound fitP fitTail
    change Fits (wordSum prod.word tail.word).word (maxWidth B (n+1)) ∧
      tail.scans + prod.scans + (wordSum prod.word tail.word).scans ≤ _
    have next : M ≤ maxWidth B (n+1) := by rw [width_succ]; change M ≤ 4*M; omega
    refine ⟨fitsMono fitSum (by rw [width_succ]; change 3*M+1 ≤ 4*M; omega), ?_⟩
    have newTerm : prod.scans + (wordSum prod.word tail.word).scans ≤ scanStep M := by
      unfold scanStep
      omega
    have combined : tail.scans + prod.scans + (wordSum prod.word tail.word).scans ≤ (n+1)*scanStep M := by
      rw [Nat.succ_mul]
      omega
    exact combined.trans (Nat.mul_le_mul_left _ (scanMono next))


end CoconutDecember.PEJ5WindowMachineTime.LayerOutputResidual

namespace CoconutDecember.PEJ5WindowMachineTime.LayerFrames

open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ3AffineToBirthCache (Arithmetic affineCoordinate affineCoordinate_spec)
open PEJ5FramedRowAndCache (fractionOf fractionOf_value fractionOf_positive)

def absoluteWord (w : RationalWord) : RationalWord := ⟨(false,w.numerator.2),w.denominator⟩

theorem absoluteWord_value (w : RationalWord) : (absoluteWord w).getValue = |w.getValue| := by
  cases sign : w.numerator.1 <;> simp [absoluteWord, RationalWord.getValue, PEJ3BirthValueTape.decodeSigned,
    PEJ3BitDivision.signedWord, sign, abs_div]

structure Moments (d : ℕ) where
  mean : Arithmetic
  centered : Vector Arithmetic d
  bound : Arithmetic
  radicand : Arithmetic
  scans : ℕ

/-- The layer dimension is fixed. Supplying its rational inverse as a
model constant covers the empty row under Lean's total division. -/
def wordMoments {d : ℕ} (eps : ℚ) (input : Fin d → RationalWord) : Moments d :=
  let inv := fractionOf (d : ℚ)⁻¹
  let zero := fractionOf 0
  let avg := affineCoordinate (fun _ => inv) input zero
  let center := Vector.ofFn (fun i => affineCoordinate (d := 1) (fun _ => fractionOf (-1))
    (fun _ => avg.word) (input i))
  let c := fun i : Fin d => center[i.val].word
  let bound := affineCoordinate (fun _ => fractionOf 1) (fun i => absoluteWord (c i)) zero
  let squares := affineCoordinate c c zero
  let rad := affineCoordinate (d := 1) (fun _ => inv) (fun _ => squares.word) (fractionOf eps)
  ⟨avg, center, bound, rad, avg.scans + (center.toList.map Arithmetic.scans).sum +
    d + bound.scans + squares.scans + rad.scans⟩

theorem wordMoments_spec {d : ℕ} (eps : ℚ) (input : Fin d → RationalWord)
    (hp : ∀ i, 0 < value (input i).denominator) :
    let m := wordMoments eps input
    let x := fun i => (input i).getValue
    (0 < value m.mean.word.denominator ∧ m.mean.word.getValue = J4.rationalMean x) ∧
    (∀ i : Fin d, 0 < value m.centered[i.val].word.denominator ∧
      m.centered[i.val].word.getValue = J4.centered x i) ∧
    (0 < value m.bound.word.denominator ∧ m.bound.word.getValue = I4.centeredBound x) ∧
    (0 < value m.radicand.word.denominator ∧ m.radicand.word.getValue = J4.radicand eps x) := by
  let avg := affineCoordinate (fun _ => fractionOf (d : ℚ)⁻¹) input (fractionOf 0)
  let x := fun i => (input i).getValue
  have av := affineCoordinate_spec (fun _ => fractionOf (d : ℚ)⁻¹) input (fractionOf 0)
    (fun _ => fractionOf_positive _) hp (fractionOf_positive _)
  have average : avg.word.getValue = J4.rationalMean x := by
    simpa [avg, x, fractionOf_value, J4.rationalMean, div_eq_mul_inv,
      ← Finset.mul_sum, mul_comm] using av.2
  let center (i : Fin d) := affineCoordinate (d := 1) (fun _ => fractionOf (-1))
    (fun _ => avg.word) (input i)
  have hc (i) : 0 < value (center i).word.denominator ∧ (center i).word.getValue = J4.centered x i := by
    obtain ⟨p, h⟩ := affineCoordinate_spec (d := 1) (fun _ => fractionOf (-1))
      (fun _ => avg.word) (input i) (fun _ => fractionOf_positive _) (fun _ => av.1) (hp i)
    refine ⟨p, ?_⟩
    simpa [center, x, fractionOf_value, average, J4.centered, sub_eq_add_neg, add_comm] using h
  let c := fun i => (center i).word
  have hd := affineCoordinate_spec (fun _ => fractionOf 1) (fun i => absoluteWord (c i)) (fractionOf 0)
    (fun _ => fractionOf_positive _) (fun i => (hc i).1) (fractionOf_positive _)
  have hb : (affineCoordinate (fun _ => fractionOf 1) (fun i => absoluteWord (c i))
      (fractionOf 0)).word.getValue = I4.centeredBound x := by
    simpa [c, absoluteWord_value, fractionOf_value, I4.centeredBound, I4.biasBound, (hc _).2] using hd.2
  let squares := affineCoordinate c c (fractionOf 0)
  have sq := affineCoordinate_spec c c (fractionOf 0)
    (fun i => (hc i).1) (fun i => (hc i).1) (fractionOf_positive _)
  have sumSq : squares.word.getValue = ∑ j, (J4.centered x j)^2 := by
    simpa [squares, c, (hc _).2, pow_two, fractionOf_value] using sq.2
  have rad := affineCoordinate_spec (d := 1) (fun _ => fractionOf (d : ℚ)⁻¹)
    (fun _ => squares.word) (fractionOf eps) (fun _ => fractionOf_positive _) (fun _ => sq.1)
    (fractionOf_positive _)
  have r : (affineCoordinate (d := 1) (fun _ => fractionOf (d : ℚ)⁻¹)
        (fun _ => squares.word) (fractionOf eps)).word.getValue = J4.radicand eps x := by
    simpa [fractionOf_value, sumSq, J4.radicand, div_eq_mul_inv, mul_comm] using rad.2
  simpa only [wordMoments, Vector.getElem_ofFn] using
    (show (_ ∧ _) ∧ (∀ i, _ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _) from
      ⟨⟨av.1, average⟩,hc,⟨hd.1,hb⟩,⟨rad.1,r⟩⟩)


end CoconutDecember.PEJ5WindowMachineTime.LayerFrames

namespace CoconutDecember.PEJ5WindowMachineTime.LayerFrames

open I4 J4 J5
open PEJ3ScoreTape (Cursor Cell)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord wordCells roundData roundData_correct)
open PEJ3AffineToBirthCache (Arithmetic affineCoordinate affineCoordinate_spec readHidden readHidden_framed denominatorWork)
open PEJ5FramedRowAndCache (BuiltTape HiddenAt emit emit_framed fractionOf fractionOf_value fractionOf_positive)

structure Frame where
  tape : BuiltTape
  reads : ℕ
  moves : ℕ
  denominatorScans : ℕ
  dataScans : ℕ

/-- Scan a rational frame once and require its terminal marker. Write
the computed words to fresh storage and rewind the actual output cursor. -/
def runFrame (d : ℕ) (f : (Fin d → RationalWord) → Vector RationalWord d × ℕ) (src : Cursor) :
    Option Frame := do
  let loaded ← readHidden d src
  match loaded.after.right with
  | .endRows :: _ =>
    let result := f loaded.input
    let tape := emit (wordCells (fun i => result.1[i.val]) ++ [Cell.endRows])
    return ⟨tape, loaded.moves + 1, loaded.moves + tape.writes + tape.rewind,
      loaded.denominatorScans, result.2⟩
  | _ => none

theorem runFrame_spec {d : ℕ} (f : (Fin d → RationalWord) → Vector RationalWord d × ℕ)
    (words : Fin d → RationalWord) (pos : ∀ i, 0 < value (words i).denominator)
    (past tail : List Cell) :
    let results := f words
    let body := wordCells (fun i : Fin d => results.1[i.val]) ++ [Cell.endRows]
    runFrame d f ⟨past, wordCells words ++ Cell.endRows :: tail⟩ =
      some ⟨⟨⟨[],body⟩,body.length,body.length⟩, (wordCells words).length+1,
        (wordCells words).length+body.length+body.length,denominatorWork words,results.2⟩ := by
  simp [runFrame, readHidden_framed words pos, emit_framed]

theorem runFrame_value {d : ℕ} (f : (Fin d → RationalWord) → Vector RationalWord d × ℕ)
    {src : Cursor} {x y : Fin d → ℚ} (h : HiddenAt src x)
    (work : ∀ (words : Fin d → RationalWord), (∀ i, 0 < value (words i).denominator) →
      (∀ i, (words i).getValue = x i) → ∀ i : Fin d,
        0 < value (f words).1[i.val].denominator ∧ (f words).1[i.val].getValue = y i) :
    ∃ out, runFrame d f src = some out ∧ HiddenAt out.tape.input y := by
  rcases h with ⟨words,past,tail,rfl,hp,hx⟩
  refine ⟨_, runFrame_spec f words hp past tail, (fun i => (f words).1[i.val]), [], [], rfl,
    fun i => (work words hp hx i).1, fun i => (work words hp hx i).2⟩

private theorem dyadicDen (s : ℕ) : value (List.replicate s false ++ [true]) = 2^s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [List.replicate_succ, List.cons_append, value, PEJ3BitSubtract.digit, Nat.zero_add,
      ih, pow_succ]
    omega

/-- Multiply a centered coordinate by the inverse shared endpoint, apply
the signed bit divider at this layer's chosen grid and store the resulting
signed integer over the literal dyadic denominator. -/
def normalizeLane (s : ℕ) (inverse centeredWord : RationalWord) : Arithmetic :=
  let scaled := affineCoordinate (d := 1) (fun _ => inverse) (fun _ => centeredWord) (fractionOf 0)
  let (rounded, cost) := roundData (List.replicate s ()) scaled.word
  ⟨⟨rounded, List.replicate s false ++ [true]⟩,
    scaled.scans + cost.divisionScans + cost.trimScans⟩

theorem normalizeLane_word (s : ℕ) (den : ℚ) (w : RationalWord) (hp : 0 < value w.denominator) :
    let out := normalizeLane s (fractionOf den⁻¹) w
    0 < value out.word.denominator ∧ out.word.getValue = J1.roundDown s (w.getValue / den) := by
  let scaled := affineCoordinate (d := 1) (fun _ => fractionOf den⁻¹) (fun _ => w) (fractionOf 0)
  have a := affineCoordinate_spec (d := 1) (fun _ => fractionOf den⁻¹) (fun _ => w)
    (fractionOf 0) (fun _ => fractionOf_positive _) (fun _ => hp) (fractionOf_positive _)
  have x : scaled.word.getValue = w.getValue / den := by
    simpa [scaled, fractionOf_value, div_eq_mul_inv, mul_comm] using a.2
  have floorWord := (roundData_correct (List.replicate s ()) scaled.word a.1).1
  constructor
  · change 0 < value (List.replicate s false ++ [true])
    rw [dyadicDen]
    positivity
  · change ((PEJ3BirthValueTape.decodeSigned (roundData (List.replicate s ()) scaled.word).1 : ℤ) : ℚ) /
      (value (List.replicate s false ++ [true]) : ℚ) = _
    simp [floorWord, dyadicDen, x, PEJ3BornWords.birthNum, J1.roundDown]

theorem normalizeLane_spec (s : ℕ) (v den : ℚ) :
    let out := normalizeLane s (fractionOf den⁻¹) (fractionOf v)
    0 < value out.word.denominator ∧ out.word.getValue = J1.roundDown s (v / den) := by
  simpa only [fractionOf_value] using normalizeLane_word s den (fractionOf v) (fractionOf_positive _)

/-- Use one shared J.4 bisection endpoint for every lane. The bound,
root interval, stopping tolerance, fuel and output grid are the evaluator's. -/
def normalizationWords {d : ℕ} (plan : ℕ × ℚ) (last : Bool) (eps : ℚ)
    (words : Fin d → RationalWord) : Vector RationalWord d × ℕ :=
  let moments := wordMoments eps words
  let B := moments.bound.word.getValue
  let L := lowerRoot eps
  let U := upperRoot eps B
  let δ := rootTolerance eps B plan.2
  let den := (sqrtBracket moments.radicand.word.getValue δ L U (bisectionFuel δ L U)).2
  let inverse := fractionOf den⁻¹
  let s := layerGrid last d plan.2 plan.1
  let lanes := Vector.ofFn (fun i : Fin d => normalizeLane s inverse moments.centered[i.val].word)
  (lanes.map Arithmetic.word, moments.scans + (lanes.toList.map Arithmetic.scans).sum)

def normalizeFrame (d : ℕ) (plan : ℕ × ℚ) (last : Bool) (eps : ℚ) (src : Cursor) : Option Frame :=
  runFrame d (normalizationWords plan last eps) src

theorem normalizeFrame_framed {d : ℕ} (plan : ℕ × ℚ) (last : Bool) (eps : ℚ)
    {src : Cursor} {x : Fin d → ℚ} (h : HiddenAt src x) :
    ∃ out, normalizeFrame d plan last eps src = some out ∧
      HiddenAt out.tape.input (normalizeWithPlan plan last eps x) := by
  apply runFrame_value (normalizationWords plan last eps) h
  intro words hp accepts i
  have eq : (fun j => (words j).getValue) = x := funext accepts
  obtain ⟨_, centered, bound, rad⟩ := wordMoments_spec eps words hp
  rw [eq] at centered bound rad
  simp only [normalizationWords, bound.2, rad.2, Vector.getElem_map, Vector.getElem_ofFn]
  simpa only [(centered i).2, normalizeWithPlan, normalizeOnGrid, J4.normalize, sharedDenominator] using
    normalizeLane_word (layerGrid last d plan.2 plan.1)
    (sharedDenominator eps x (lowerRoot eps) (upperRoot eps (centeredBound x))
      (rootTolerance eps (centeredBound x) plan.2)
      (bisectionFuel (rootTolerance eps (centeredBound x) plan.2) (lowerRoot eps)
        (upperRoot eps (centeredBound x)))) _ (centered i).1


end CoconutDecember.PEJ5WindowMachineTime.LayerFrames

namespace CoconutDecember.PEJ5WindowMachineTime.LayerFrames

open I4 I10
open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3AffineToBirthCache (Arithmetic affineCoordinate affineCoordinate_spec)
open PEJ5FramedRowAndCache (HiddenAt fractionOf fractionOf_value fractionOf_positive)

/-- The signed Boolean word carries the ReLU decision in its first tag. -/
def rectify (w : RationalWord) : RationalWord := if w.numerator.1 then fractionOf 0 else w

theorem rectify_spec (w : RationalWord) (hp : 0 < value w.denominator) :
    0 < value (rectify w).denominator ∧ (rectify w).getValue = max w.getValue 0 := by
  cases sign : w.numerator.1 with
  | false =>
    have nonneg : 0 ≤ w.getValue := by
      simp [RationalWord.getValue, PEJ3BirthValueTape.decodeSigned, PEJ3BitDivision.signedWord, sign]
      positivity
    simp [rectify, sign, max_eq_left nonneg, hp]
  | true =>
    have nonpos : w.getValue ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
      simp [PEJ3BirthValueTape.decodeSigned, PEJ3BitDivision.signedWord, sign]
    simp [rectify, sign, max_eq_right nonpos, fractionOf_value, fractionOf_positive]

def linearLane {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ) (bias : Fin m → ℚ)
    (input : Fin n → RationalWord) (i : Fin m) : Arithmetic :=
  affineCoordinate (fun j => fractionOf (W i j)) input (fractionOf (bias i))

theorem linearLane_spec {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ) (bias : Fin m → ℚ)
    (input : Fin n → RationalWord) (pos : ∀ j, 0 < value (input j).denominator)
    (i : Fin m) : 0 < value (linearLane W bias input i).word.denominator ∧
      (linearLane W bias input i).word.getValue =
        rationalAffine W bias (fun j => (input j).getValue) i := by
  simpa [linearLane, rationalAffine, Matrix.mulVec, dotProduct, fractionOf_value] using
    affineCoordinate_spec (fun j => fractionOf (W i j)) input (fractionOf (bias i))
      (fun _ => fractionOf_positive _) pos (fractionOf_positive _)

def skipLane {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℚ) (bias : Fin d → ℚ)
    (skip : Fin d → RationalWord) (active : Fin n → RationalWord) (i : Fin d) : Arithmetic :=
  affineCoordinate (Fin.cons (fractionOf 1) (fun j => fractionOf (W i j)))
    (Fin.cons (skip i) active) (fractionOf (bias i))

theorem skipLane_spec {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℚ) (bias : Fin d → ℚ)
    (skip : Fin d → RationalWord) (active : Fin n → RationalWord)
    (posS : ∀ i, 0 < value (skip i).denominator) (posA : ∀ j, 0 < value (active j).denominator)
    (i : Fin d) : 0 < value (skipLane W bias skip active i).word.denominator ∧
      (skipLane W bias skip active i).word.getValue = (skip i).getValue +
        rationalAffine W bias (fun j => (active j).getValue) i := by
  let coeff := Fin.cons (α := fun _ => RationalWord) (fractionOf 1) (fun j => fractionOf (W i j))
  have pc : ∀ j, 0 < value (coeff j).denominator :=
    Fin.cases (fractionOf_positive _) (fun j => fractionOf_positive _)
  have pa : ∀ j, 0 < value (Fin.cons (α := fun _ => RationalWord) (skip i) active j).denominator :=
    Fin.cases (posS i) posA
  have h := affineCoordinate_spec coeff (Fin.cons (skip i) active) (fractionOf (bias i))
    pc pa (fractionOf_positive _)
  refine ⟨h.1, ?_⟩
  change (affineCoordinate coeff _ _).word.getValue = _
  rw [h.2, Fin.sum_univ_succ]
  simp [coeff, fractionOf_value, rationalAffine, Matrix.mulVec, dotProduct, add_assoc]

/-- Materialize each hidden unit once, test its sign, and reuse all of
the resulting words in the second matrix multiply. A skip coordinate is
the first entry of each second-layer dot product, with coefficient one. -/
def ffnWords {d : ℕ} (W : LayerWeights d) (bias : LayerBiases W) (input : Fin d → RationalWord) :
    Vector RationalWord d × ℕ :=
  let first := Vector.ofFn (linearLane W.W1 bias.b1 input)
  let active := first.map (fun a => rectify a.word)
  let second := Vector.ofFn (skipLane W.W2 bias.b2 input (fun j => active[j.val]))
  (second.map Arithmetic.word, (first.toList.map Arithmetic.scans).sum + W.ffnDim +
    (second.toList.map Arithmetic.scans).sum)

theorem ffnWords_spec {d : ℕ} (W : LayerWeights d) (bias : LayerBiases W) (input : Fin d → RationalWord)
    (hp : ∀ i, 0 < value (input i).denominator) (i : Fin d) :
    let word := (ffnWords W bias input).1[i.val]
    0 < value word.denominator ∧ word.getValue = ffnResidual W bias (fun j => (input j).getValue) i := by
  let active := fun j => rectify (linearLane W.W1 bias.b1 input j).word
  have ha (j) : 0 < value (active j).denominator ∧ (active j).getValue =
      reluRow (rationalAffine W.W1 bias.b1 (fun k => (input k).getValue)) j := by
    have a := linearLane_spec W.W1 bias.b1 input hp j
    simpa [active, a.2, reluRow] using rectify_spec (linearLane W.W1 bias.b1 input j).word a.1
  have hs := skipLane_spec W.W2 bias.b2 input active hp (fun j => (ha j).1) i
  simpa only [ffnWords, Vector.getElem_map, Vector.getElem_ofFn, active, ffnResidual,
    Pi.add_apply, funext (fun j => (ha j).2)] using hs

def ffnFrame {d : ℕ} (W : LayerWeights d) (bias : LayerBiases W) (src : Cursor) : Option Frame :=
  runFrame d (ffnWords W bias) src

theorem ffnFrame_framed {d : ℕ} (W : LayerWeights d) (bias : LayerBiases W)
    {src : Cursor} {x : Fin d → ℚ} (h : HiddenAt src x) :
    ∃ out, ffnFrame W bias src = some out ∧ HiddenAt out.tape.input (ffnResidual W bias x) := by
  apply runFrame_value (ffnWords W bias) h
  intro words hp accepts i
  simpa only [funext accepts] using ffnWords_spec W bias words hp i

structure Tail where
  firstNorm : Frame
  ffn : Frame
  lastNorm : Frame

def runTail {d : ℕ} (W : LayerWeights d) (bias : LayerBiases W) (eps : ℚ)
    (plan : ℕ × ℚ) (last : Bool) (src : Cursor) : Option Tail := do
  let first ← normalizeFrame d plan false eps src
  let ffn ← ffnFrame W bias first.tape.input
  let final ← normalizeFrame d plan last eps ffn.tape.input
  return ⟨first,ffn,final⟩

theorem runTail_framed {d : ℕ} (W : LayerWeights d) (bias : LayerBiases W) (eps : ℚ)
    (plan : ℕ × ℚ) (last : Bool) {src : Cursor} {x : Fin d → ℚ} (h : HiddenAt src x) :
    ∃ out, runTail W bias eps plan last src = some out ∧
      HiddenAt out.firstNorm.tape.input (normalizeWithPlan plan false eps x) ∧
      HiddenAt out.ffn.tape.input (ffnResidual W bias (normalizeWithPlan plan false eps x)) ∧
      HiddenAt out.lastNorm.tape.input (rationalLayerTail W bias eps plan last x) := by
  obtain ⟨f, h₁, v₁⟩ := normalizeFrame_framed plan false eps h
  obtain ⟨r, h₂, v₂⟩ := ffnFrame_framed W bias v₁
  obtain ⟨t, h₃, v₃⟩ := normalizeFrame_framed plan last eps v₂
  exact ⟨⟨f,r,t⟩, by simp [runTail,h₁,h₂,h₃], v₁,v₂,v₃⟩

/-- The retained final frame and the original layer's canonical output
carry the same row, starting at the actual head output cursors. -/
theorem runLayer_tail {d D : ℕ} (net : Fin D → LayerWeights d) (R : Fin D → ℚ)
    (j : Fin D) (bias : LayerBiases (net j)) (eps : ℚ) (pe : Bool)
    (a k len dmax n : ℕ) (caches : PEJ5FramedRowAndCache.LayerTapes (net j))
    (input : Fin d → RationalWord) (hp : ∀ i, 0 < value (input i).denominator)
    (past tail : List Cell) {out : PEJ5FramedRowAndCache.LayerResult (net j)}
    (ok : PEJ5FramedRowAndCache.runLayer net R j bias eps pe a k len dmax n caches
      ⟨past, wordCells input ++ Cell.endRows :: tail⟩ = some out) :
    let W := net j
    let plan := PEJ5FramedRowAndCache.layerPlan net R j eps pe a k len dmax n
    let last := decide (j.val + 1 = D)
    ∃ (received : (h : Fin W.headCount) → PEJ3FramedHeadBitTime.Output.Consumed (W.valueDims h))
        (framed : Tail),
      (∀ h, LayerOutputResidual.FromHead (W.heads h) plan.1 n plan.2 ((W.heads h).bounds (R j)).V
        input (caches h) (received h) ∧ (received h).readout = (out.heads h).readout) ∧
      runTail W bias eps plan last (LayerOutputResidual.write W bias input received).tape.input =
        some framed ∧
      let x := rationalLayerTail W bias eps plan last (LayerOutputResidual.residual W bias input received)
      HiddenAt framed.lastNorm.tape.input x ∧ out.hidden = PEJ5FramedRowAndCache.emitHidden x := by
  obtain ⟨received, heads, residual, original⟩ :=
    LayerOutputResidual.runLayer_residual net R j bias eps pe a k len dmax n caches input hp past tail ok
  obtain ⟨framed, hrun, _, _, stored⟩ := runTail_framed (net j) bias eps
    (PEJ5FramedRowAndCache.layerPlan net R j eps pe a k len dmax n) (decide (j.val + 1 = D)) residual
  exact ⟨received, framed, heads, hrun, stored, original⟩


end CoconutDecember.PEJ5WindowMachineTime.LayerFrames

namespace CoconutDecember.PEJ5WindowMachineTime.LayerFrames

open I4 I10
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3AffineToBirthCache (Arithmetic)
open PEJ5FramedRowAndCache (fractionOf)
open LayerOutputResidual (Fits maxWidth scanStep affine_scan_bound)

private theorem wider {w : RationalWord} {b c : ℕ} (hb : Fits w b) (h : b ≤ c) : Fits w c :=
  ⟨hb.1.trans h, hb.2.trans h⟩

private theorem sumScan {n : ℕ} (a : Fin n → Arithmetic) (C : ℕ) (h : ∀ i, (a i).scans ≤ C) :
    ((Vector.ofFn a).toList.map Arithmetic.scans).sum ≤ n*C := by
  simp only [Vector.toList_ofFn]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.map_cons, List.sum_cons, Nat.succ_mul]
    have head := h 0
    have tail := ih (fun i => a i.succ) (fun i => h i.succ)
    omega

/-- Bounds for the two literal unreduced affine dot products. Layer
dimensions and parameter encodings are fixed for a given network. -/
def ffnScratchWidth (d B : ℕ) : ℕ := max (maxWidth B d) (B+1)

def ffnScanBound (d n B : ℕ) : ℕ :=
  n * (d * scanStep (maxWidth B d)) + n +
    d * ((n+1) * scanStep (maxWidth (ffnScratchWidth d B) (n+1)))

theorem ffn_scan_bound {d : ℕ} (W : LayerWeights d) (b : LayerBiases W)
    (input : Fin d → RationalWord) (B : ℕ) (hin : ∀ i, Fits (input i) B)
    (h₁ : ∀ j i, Fits (fractionOf (W.W1 j i)) B) (hb₁ : ∀ j, Fits (fractionOf (b.b1 j)) B)
    (h₂ : ∀ i j, Fits (fractionOf (W.W2 i j)) B) (hb₂ : ∀ i, Fits (fractionOf (b.b2 i)) B) :
    (∀ i : Fin d, Fits (ffnWords W b input).1[i.val]
      (maxWidth (ffnScratchWidth d B) (W.ffnDim+1))) ∧
      (ffnWords W b input).2 ≤ ffnScanBound d W.ffnDim B := by
  let first := linearLane W.W1 b.b1 input
  let active := fun j => rectify (first j).word
  let second := skipLane W.W2 b.b2 input active
  let S := ffnScratchWidth d B
  have widthS : maxWidth B d ≤ S := Nat.le_max_left _ _
  have widthB : B+1 ≤ S := Nat.le_max_right _ _
  have grow : B ≤ S := by omega
  have atOne : Fits (fractionOf 1) S := wider (by unfold Fits; decide : Fits (fractionOf 1) 1) (by omega)
  have atZero : Fits (fractionOf 0) S := wider (by unfold Fits; decide : Fits (fractionOf 0) 1) (by omega)
  have f (j) : Fits (first j).word (maxWidth B d) ∧ (first j).scans ≤ d*scanStep (maxWidth B d) :=
    affine_scan_bound _ _ _ B (h₁ j) hin (hb₁ j)
  have activated (j) : Fits (active j) S := by
    change Fits (if (first j).word.numerator.1 then fractionOf 0 else (first j).word) S
    split
    · exact atZero
    · exact wider (f j).1 widthS
  have snd (i) : Fits (second i).word (maxWidth S (W.ffnDim+1)) ∧
      (second i).scans ≤ (W.ffnDim+1) * scanStep (maxWidth S (W.ffnDim+1)) := by
    apply affine_scan_bound _ _ _ S
    · exact Fin.cases atOne (fun j => wider (h₂ i j) grow)
    · exact Fin.cases (wider (hin i) grow) activated
    · exact wider (hb₂ i) grow
  constructor
  · intro i
    simpa only [ffnWords, Vector.getElem_ofFn, Vector.getElem_map, first, active, second] using (snd i).1
  · have c₁ := sumScan first _ (fun j => (f j).2)
    have c₂ := sumScan second _ (fun i => (snd i).2)
    have combined := Nat.add_le_add (Nat.add_le_add_right c₁ W.ffnDim) c₂
    simpa only [ffnWords, Vector.getElem_map, Vector.getElem_ofFn, first, active, second,
      ffnScanBound, S] using combined

/-- Charge the data counter of the success returned by the actual input
scan, terminator check, two affine passes, emitted frame and rewind. -/
theorem ffnFrame_scan_bound {d : ℕ} (W : LayerWeights d) (b : LayerBiases W)
    (input : Fin d → RationalWord) (B : ℕ) (hin : ∀ i, Fits (input i) B)
    (h₁ : ∀ j i, Fits (fractionOf (W.W1 j i)) B) (hb₁ : ∀ j, Fits (fractionOf (b.b1 j)) B)
    (h₂ : ∀ i j, Fits (fractionOf (W.W2 i j)) B) (hb₂ : ∀ i, Fits (fractionOf (b.b2 i)) B)
    (pos : ∀ i, 0 < PEJ3BitSubtract.value (input i).denominator)
    (past tail : List PEJ3ScoreTape.Cell) {frame : Frame}
    (ok : ffnFrame W b ⟨past, wordCells input ++ .endRows :: tail⟩ = some frame) :
    frame.dataScans ≤ ffnScanBound d W.ffnDim B := by
  have spec := runFrame_spec (ffnWords W b) input pos past tail
  have eq := Option.some.inj (ok.symm.trans spec)
  rw [eq]
  exact (ffn_scan_bound W b input B hin h₁ hb₁ h₂ hb₂).2


end CoconutDecember.PEJ5WindowMachineTime.LayerFrames

namespace CoconutDecember.PEJ5WindowMachineTime.LayerFrames

open PEJ3CacheRoundCodes (RationalWord)
open PEJ3AffineToBirthCache (Arithmetic affineCoordinate)
open PEJ5FramedRowAndCache (fractionOf)
open LayerOutputResidual (Fits maxWidth scanStep affine_scan_bound)

private theorem fits_le {w : RationalWord} {b c : ℕ} (h : Fits w b) (l : b ≤ c) : Fits w c :=
  ⟨h.1.trans l,h.2.trans l⟩

private theorem width_le {b c n m : ℕ} (hb : b ≤ c) (hn : n ≤ m) : maxWidth b n ≤ maxWidth c m := by
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 4) hn)
  omega

private theorem scan_le {b c : ℕ} (h : b ≤ c) : scanStep b ≤ scanStep c := by
  have prod := Nat.mul_le_mul h (show 3*b+4 ≤ 3*c+4 by omega)
  unfold scanStep
  omega

/-- Four consecutive affine levels suffice for the mean, center, square
sum and radicand. The absolute-coordinate sum branches off at level three. -/
def momentsWidth (d B : ℕ) : ℕ → ℕ
  | 0 => B+1
  | k+1 => maxWidth (momentsWidth d B k) (d+1)

private theorem nextWidth (d B k : ℕ) : momentsWidth d B k ≤ momentsWidth d B (k+1) := by
  let v := momentsWidth d B k
  have p : 1 ≤ 4^(d+1) := Nat.one_le_pow _ _ (by decide)
  have h := Nat.mul_le_mul_right (3*(v+1)) p
  change v ≤ 4^(d+1)*(3*(v+1))
  omega

def momentsScanBound (d B : ℕ) : ℕ :=
  (d+4) * ((d+1)*scanStep (momentsWidth d B 4)) + d

private theorem affineLevel {n d : ℕ} (B k : ℕ) (hk : k ≤ 3) (hn : n ≤ d+1)
    (ws xs : Fin n → RationalWord) (b : RationalWord)
    (hw : ∀ i, Fits (ws i) (momentsWidth d B k)) (hx : ∀ i, Fits (xs i) (momentsWidth d B k))
    (hb : Fits b (momentsWidth d B k)) :
    Fits (affineCoordinate ws xs b).word (momentsWidth d B (k+1)) ∧
    (affineCoordinate ws xs b).scans ≤ (d+1)*scanStep (momentsWidth d B 4) := by
  obtain ⟨fit, cost⟩ := affine_scan_bound ws xs b _ hw hx hb
  have expand := width_le (le_refl (momentsWidth d B k)) hn
  have monotone := monotone_nat_of_le_succ (nextWidth d B)
  exact ⟨fits_le fit expand, cost.trans (Nat.mul_le_mul hn
    (scan_le (expand.trans (monotone (show k+1 ≤ 4 by omega)))))⟩

private theorem sumLanes {d : ℕ} (f : Fin d → Arithmetic) (C : ℕ) (h : ∀ i, (f i).scans ≤ C) :
    ((Vector.ofFn f).toList.map Arithmetic.scans).sum ≤ d*C := by
  simp only [Vector.toList_ofFn]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, List.map_cons, List.sum_cons, Nat.succ_mul]
    have a := h 0
    have b := ih (fun i => f i.succ) (fun i => h i.succ)
    omega

theorem moments_scan_bound {d : ℕ} (eps : ℚ) (input : Fin d → RationalWord) (B : ℕ)
    (hin : ∀ i, Fits (input i) B) (he : Fits (fractionOf eps) B)
    (hdiv : Fits (fractionOf (d : ℚ)⁻¹) B) :
    let m := wordMoments eps input
    let M := momentsWidth d B 4
    Fits m.mean.word M ∧ (∀ i : Fin d, Fits m.centered[i.val].word M) ∧
      Fits m.bound.word M ∧ Fits m.radicand.word M ∧ m.scans ≤ momentsScanBound d B := by
  let width := momentsWidth d B
  let C := (d+1)*scanStep (width 4)
  have mono : Monotone width := monotone_nat_of_le_succ (nextWidth d B)
  have start {w : RationalWord} (h : Fits w B) (k : ℕ) : Fits w (width k) :=
    fits_le h (le_trans (show B ≤ width 0 by change B ≤ B+1; omega) (mono (Nat.zero_le k)))
  have unit {w : RationalWord} (h : Fits w 1) (k : ℕ) : Fits w (width k) :=
    fits_le h (le_trans (show 1 ≤ width 0 by change 1 ≤ B+1; omega) (mono (Nat.zero_le k)))
  have z : Fits (fractionOf 0) 1 := by unfold Fits; decide
  have o : Fits (fractionOf 1) 1 := by unfold Fits; decide
  have neg : Fits (fractionOf (-1)) 1 := by unfold Fits; decide
  let inv := fractionOf (d : ℚ)⁻¹
  let avg := affineCoordinate (fun _ => inv) input (fractionOf 0)
  have a : Fits avg.word (width 1) ∧ avg.scans ≤ C :=
    affineLevel B 0 (by decide) (by omega) _ input _ (fun _ => start hdiv _) (fun i => start (hin i) _)
      (unit z _)
  let c (i : Fin d) := affineCoordinate (d := 1) (fun _ => fractionOf (-1)) (fun _ => avg.word) (input i)
  have cen (i) : Fits (c i).word (width 2) ∧ (c i).scans ≤ C :=
    affineLevel B 1 (by decide) (by omega) _ _ _ (fun _ => unit neg _) (fun _ => a.1) (start (hin i) _)
  let w := fun i => (c i).word
  let bound := affineCoordinate (fun _ => fractionOf 1) (fun i => absoluteWord (w i)) (fractionOf 0)
  have b : Fits bound.word (width 3) ∧ bound.scans ≤ C :=
    affineLevel B 2 (by decide) (by omega) _ _ _ (fun _ => unit o _) (fun i => (cen i).1) (unit z _)
  let sq := affineCoordinate w w (fractionOf 0)
  have s : Fits sq.word (width 3) ∧ sq.scans ≤ C :=
    affineLevel B 2 (by decide) (by omega) _ _ _ (fun i => (cen i).1) (fun i => (cen i).1) (unit z _)
  let rad := affineCoordinate (d := 1) (fun _ => inv) (fun _ => sq.word) (fractionOf eps)
  have r : Fits rad.word (width 4) ∧ rad.scans ≤ C :=
    affineLevel B 3 (by decide) (by omega) _ _ _ (fun _ => start hdiv _) (fun _ => s.1) (start he _)
  have firstSum := sumLanes c C (fun i => (cen i).2)
  have total : avg.scans + ((Vector.ofFn c).toList.map Arithmetic.scans).sum + d +
      bound.scans + sq.scans + rad.scans ≤ (d+4)*C + d := by
    rw [Nat.add_mul]
    omega
  simpa only [wordMoments, Vector.getElem_ofFn, width, C, inv, avg, c, w, rad, bound, sq,
    momentsScanBound] using
    (show Fits avg.word (width 4) ∧ (∀ i, Fits (c i).word (width 4)) ∧ Fits bound.word (width 4) ∧
       Fits rad.word (width 4) ∧ _ from ⟨fits_le a.1 (mono (by decide : 1 ≤ 4)),
         fun i => fits_le (cen i).1 (mono (by decide : 2 ≤ 4)),
         fits_le b.1 (mono (by decide : 3 ≤ 4)),r.1,total⟩)


end CoconutDecember.PEJ5WindowMachineTime.LayerFrames

namespace CoconutDecember.PEJ5WindowMachineTime.RationalRoot

open J4 J5 ScaleRoot
open PEJ3BitSubtract (value)
open PEJ3BitAdd (add addScans)
open PEJ3BitMultiply (mul mulScans)
open PEJ3FramedHeadBitTime.Precision
open PEJ3CacheRoundCodes (RationalWord)
open PEJ5FramedRowAndCache (fractionOf fractionOf_positive fractionOf_value)

/-- The retry limit is the actual numerator width, including high padding.
No requested exponent or stopping time is supplied by the caller. -/
def count (x y : Word) : SearchResult :=
  (search x 1 x.length y).getD ⟨[],[],0⟩

theorem count_spec (x y : Word) (hy : 0 < number y) :
    let r := count x y
    search x 1 x.length y = some r ∧ r.markers.length = guardBits (number x / number y) ∧
      r.markers.length ≤ x.length ∧ r.scans ≤ searchBound x 1 x.length y := by
  have py : 0 < value y := by exact_mod_cast (show 0 < (value y : ℚ) from hy)
  obtain ⟨out,ho,hw,_,_,enough,least,cost⟩ := search_width_spec x 1 y (by decide) py
  have iff (n : ℕ) : guardBits (number x / number y) ≤ n ↔ value x ≤ value y * 2^(1*n) := by
    rw [guardBits_le_iff, div_le_iff₀ hy, mul_comm, one_mul]
    unfold number
    norm_cast
  have hi := (iff _).2 enough
  have lo : out.markers.length ≤ guardBits (number x / number y) := by
    by_contra! lt
    exact (not_le_of_gt (least _ lt)) ((iff _).1 le_rfl)
  simpa only [count,ho,Option.getD_some] using
    (show some out = some out ∧ _ ∧ _ ∧ _ from ⟨rfl,le_antisymm lo hi,hw,cost⟩)

@[simp] theorem shifted (n : ℕ) (x : Word) : number (shift n x) = number x * (2:ℚ)^n := by
  simp [number,shift_value]

theorem magnitude (x : RationalWord) :
    number x.numerator.2 / number x.denominator = |x.getValue| := by
  rw [← LayerFrames.absoluteWord_value]
  simp [number, LayerFrames.absoluteWord, RationalWord.getValue, PEJ3BirthValueTape.decodeSigned,
    PEJ3BitDivision.signedWord]

def level (e : RationalWord) := count e.denominator e.numerator.2

theorem level_eq (e : RationalWord) (he : 0 < number e.denominator) (pos : 0 < e.getValue) :
    (level e).markers.length = dyadicBits e.getValue := by
  have mag := (magnitude e).trans (abs_of_pos pos)
  have hn := (div_pos_iff_of_pos_right he).mp (mag.symm ▸ pos : 0 < number e.numerator.2 / number e.denominator)
  rw [level,(count_spec _ _ hn).2.1,dyadicBits,← mag,one_div_div]

def raised (e b : RationalWord) : Word × Word × ℕ :=
  let d := mul b.denominator b.denominator
  let n := mul b.numerator.2 b.numerator.2
  let den := mul e.denominator d
  let p := mul e.numerator.2 d
  let q := mul n e.denominator
  let top := add p q
  let two := twice den
  (if fits two top then top else two, den,
    mulScans b.denominator b.denominator + mulScans b.numerator.2 b.numerator.2 +
    mulScans e.denominator d + mulScans e.numerator.2 d + mulScans n e.denominator +
    addScans p q + 1 + PEJ3SignedCompare.scans (false,two) (false,top))

theorem raised_spec (e b : RationalWord) (he : 0 < number e.denominator)
    (pe : 0 < e.getValue) (hb : 0 < number b.denominator) :
    0 < number (raised e b).2.1 ∧ number (raised e b).1 / number (raised e b).2.1 =
      max 2 (e.getValue + b.getValue^2) := by
  let d := mul b.denominator b.denominator
  let den := mul e.denominator d
  let top := add (mul e.numerator.2 d) (mul (mul b.numerator.2 b.numerator.2) e.denominator)
  have pd : 0 < number den := by simp only [den,d,number_mul]; positivity
  have eq : number top / number den = e.getValue + b.getValue^2 := by
    have be : b.getValue^2 = (number b.numerator.2 / number b.denominator)^2 := by
      rw [magnitude,sq_abs]
    rw [be,← (magnitude e).trans (abs_of_pos pe)]
    simp only [top,d,den,number_mul,number_add]
    field_simp
  refine ⟨pd,?_⟩
  change number (if fits (twice den) top then top else twice den) / number den = _
  have test : fits (twice den) top = true ↔ 2 ≤ number top / number den := by
    rw [fits_iff, le_div_iff₀ pd, ← number_twice]
    unfold number
    norm_cast
  rw [← eq]
  split
  · rename_i h
    exact (max_eq_right (test.mp h)).symm
  · rename_i h
    rw [max_eq_left (le_of_not_ge (mt test.mpr h)),number_twice,mul_div_cancel_right₀ _ pd.ne']

def upperCount (e b : RationalWord) := count (raised e b).1 (raised e b).2.1

/-- Cross multiply the threshold for (J.8) against the original words.
The two copies of the lower exponent multiply the tolerance denominator. -/
def toleranceCount (l : ℕ) (b t : RationalWord) :=
  count (shift (2*l+1) (mul (rangeTop b) t.denominator)) (mul b.denominator t.numerator.2)

theorem tolerance_eq (l : ℕ) (b t : RationalWord) (hb : 0 < number b.denominator)
    (ht : 0 < number t.denominator) (pt : 0 < t.getValue) :
    (toleranceCount l b t).markers.length =
      dyadicBits (t.getValue * (rowUnit l)^2 / (2 * max 1 b.getValue)) := by
  have mt := (magnitude t).trans (abs_of_pos pt)
  have tn : 0 < number t.numerator.2 :=
    (div_pos_iff_of_pos_right ht).mp (by rw [mt]; exact pt)
  have bp : 0 < value b.denominator := by exact_mod_cast (show 0 < (value b.denominator : ℚ) from hb)
  have dp : 0 < number (mul b.denominator t.numerator.2) := by rw [number_mul]; positivity
  rw [toleranceCount,(count_spec _ _ dp).2.1,dyadicBits,one_div_div,
    rangeTop_value b bp,← mt,shifted,number_mul,number_mul,rowUnit,pow_succ,mul_comm 2 l,pow_mul]
  change guardBits _ = guardBits (2 * (number (rangeTop b) / number b.denominator) / _)
  congr 1
  field_simp

private theorem ones (n : ℕ) : number (List.replicate n true) = (2:ℚ)^n-1 := by
  induction n with
  | zero => simp [number,value]
  | succ n ih =>
    unfold number at *
    rw [List.replicate_succ,value,PEJ3BitSubtract.digit, Nat.cast_add,Nat.cast_mul,ih,pow_succ]
    push_cast
    ring

/-- The initial width has numerator 2^(l+u)-1 over 2^l.
Compute its least number of halvings with the same inclusive bit search. -/
def stops (l u z : ℕ) :=
  count (shift z (List.replicate (l+u) true)) (shift l [true])

theorem stops_eq (l u z : ℕ) :
    (stops l u z).markers.length = bisectionFuel (rowUnit z) (rowUnit l) (2^u) := by
  have unit : number [true] = 1 := by decide
  have d : 0 < number (shift l [true]) := by rw [shifted,unit]; positivity
  rw [stops,(count_spec _ _ d).2.1,shifted,shifted,unit,ones,pow_add]
  change guardBits _ = guardBits (((2:ℚ)^u - rowUnit l) / rowUnit z)
  congr 1
  unfold rowUnit
  field_simp

/-- The work grid uses the squared threshold, including the empty dimension. -/
def laneBits (d : ℕ) (t : RationalWord) :=
  count (shift 2 (mul (PEJ3WeightEncode.encode d) (mul t.denominator t.denominator)))
    (mul t.numerator.2 t.numerator.2)

theorem laneBits_eq (d : ℕ) (t : RationalWord)
    (ht : 0 < number t.denominator) (pt : 0 < t.getValue) :
    ((laneBits d t).markers.length+1)/2 = vectorBits d t.getValue := by
  have mt := (magnitude t).trans (abs_of_pos pt)
  have tn : 0 < number t.numerator.2 := (div_pos_iff_of_pos_right ht).mp (by rw [mt]; exact pt)
  have pd : 0 < number (mul t.numerator.2 t.numerator.2) := by rw [number_mul]; positivity
  have hd : number (PEJ3WeightEncode.encode d) = (d:ℚ) := by simp [number,PEJ3WeightEncode.encode_value]
  rw [laneBits,(count_spec _ _ pd).2.1,vectorBits,shifted,number_mul,number_mul,number_mul,hd,← mt]
  have eq : (d:ℚ) * (number t.denominator * number t.denominator) * 2^2 /
      (number t.numerator.2 * number t.numerator.2) =
      4 * (d:ℚ) / (number t.numerator.2 / number t.denominator)^2 := by
    field_simp
    ring
  rw [eq]

end CoconutDecember.PEJ5WindowMachineTime.RationalRoot


namespace CoconutDecember.PEJ5WindowMachineTime.RationalRoot

open J4 J5 ScaleRoot ScaleRoot.Physical
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul mulScans)
open PEJ3FramedHeadBitTime.Precision
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3ScoreTape (Cursor Cell)
open PEJ3FixedTape.Threshold (buffer)
open PEJ3PhysicalHorner.Product (Banks ticksBound)
open PEJ3FixedStack.Physical (ofStack represents_ofStack)
open PEJ3MaxTape (load load_frame)
open PEJ3FixedTape.FactorProduct (ticksBound_eq)

/-- The four words are simultaneous, unreduced integer coordinates.
For A=N/D, multiply the entire endpoint grid by D: then
A * (D*2^l)^2 = N*D*2^(2*l), even when D is odd. -/
structure Seed where
  lo : Word
  hi : Word
  grid : Word
  target : Word
  fuel : List Unit

def Seed.width (s : Seed) := max (max s.lo.length s.hi.length) (max s.grid.length s.target.length)
def Seed.answer (s : Seed) := bisect s.fuel s.lo s.hi s.grid s.target
def Seed.inverse (s : Seed) : RationalWord := ⟨(false,s.answer.grid),s.answer.top⟩

def seed (l u z : ℕ) (a : RationalWord) : Seed :=
  let D := a.denominator
  ⟨D,shift (l+u) D,shift l D,shift (2*l) (mul a.numerator.2 D),(stops l u z).markers⟩

theorem seed_endpoint (l u z : ℕ) (a : RationalWord) (hd : 0 < number a.denominator)
    (ha : 0 ≤ a.getValue) :
    let δ := rowUnit z
    let L := rowUnit l
    let U := (2:ℚ)^u
    (seed l u z a).answer.upper =
      (sqrtBracket a.getValue δ L U (bisectionFuel δ L U)).2 := by
  dsimp only [Seed.answer,seed]
  rw [← stops_eq]
  have pg : 0 < number (shift l a.denominator) := by rw [shifted]; positivity
  have pm := (magnitude a).trans (abs_of_nonneg ha)
  apply bisect_upper _ _ _ _ _ _ _ _ _ pg
  · rw [shifted,rowUnit]
    field_simp
  · rw [shifted,shifted,pow_add]
    field_simp
  · rw [shifted,number_mul,shifted,← pm,mul_comm 2 l,pow_mul]
    field_simp
  · intro i hi
    apply lt_of_not_ge
    intro he
    have small := (bisectionFuel_le_iff _ _ _ i (by unfold rowUnit; positivity)).2 he
    rw [stops_eq] at hi
    exact (not_le_of_gt hi) small

private theorem sizes (f : List Unit) (l u g r : Word) (W : ℕ)
    (pl : 0 < value l) (pu : 0 < value u) (pg : 0 < value g)
    (hl : l.length ≤ W) (hu : u.length ≤ W) (hg : g.length ≤ W) :
    let z := bisect f l u g r
    0 < value z.top ∧ 0 < value z.grid ∧ z.top.length ≤ W+f.length ∧ z.grid.length ≤ W+f.length := by
  induction f generalizing l u g r W with
  | nil => exact ⟨pu,pg,hu,hg⟩
  | cons tick f ih =>
    have pm : 0 < value (PEJ3BitAdd.add l u) := by rw [PEJ3BitAdd.add_value]; omega
    have wm := (PEJ3BitAdd.add_length_le l u).trans (Nat.succ_le_succ (max_le hl hu))
    have p : 0 < value (twice g) := by rw [value_twice]; omega
    have w : (twice g).length ≤ W+1 := Nat.succ_le_succ hg
    cases h : order (mul (PEJ3BitAdd.add l u) (PEJ3BitAdd.add l u)) (twice (twice r)) with
    | eq =>
      simp only [bisect,h,List.length_cons]
      exact ⟨pm,p,wm.trans (by omega),w.trans (by omega)⟩
    | lt =>
      simp only [bisect,h,List.length_cons,show W+(f.length+1) = W+1+f.length by omega]
      exact ih _ _ _ _ (W+1) pm (by rw [value_twice]; omega) p wm (Nat.succ_le_succ hu) w
    | gt =>
      simp only [bisect,h,List.length_cons,show W+(f.length+1) = W+1+f.length by omega]
      exact ih _ _ _ _ (W+1) (by rw [value_twice]; omega) pm p (Nat.succ_le_succ hl) wm w

def Seed.Positive (s : Seed) := 0 < value s.lo ∧ 0 < value s.hi ∧ 0 < value s.grid

theorem seed_positive (l u z : ℕ) (a : RationalWord) (hd : 0 < value a.denominator) :
    (seed l u z a).Positive := by
  simp only [Seed.Positive,seed,shift_value]
  exact ⟨hd,by positivity,by positivity⟩

theorem seed_inverse (s : Seed) (hp : s.Positive) :
    0 < value s.inverse.denominator ∧ s.inverse.getValue = s.answer.upper⁻¹ := by
  have bounds := sizes s.fuel s.lo s.hi s.grid s.target s.width hp.1 hp.2.1 hp.2.2
    (by unfold Seed.width; omega) (by unfold Seed.width; omega) (by unfold Seed.width; omega)
  refine ⟨bounds.1,?_⟩
  simp [Seed.inverse,RationalWord.getValue,PEJ3BirthValueTape.decodeSigned,PEJ3BitDivision.signedWord,
    Endpoint.upper,number,inv_div]

def blank : Cursor := buffer [] []
def fresh : Banks := Banks.ofTapes (fun _ => ofStack [] [])

def Seed.clock (s : Seed) := ticksBound (s.width+2*s.fuel.length+1) (s.width+2*s.fuel.length+1)

structure Readback where
  word : RationalWord
  used : ℕ
  charge : ℕ

/-- Initialize only fresh workspace. Each result cursor is read with
the actual sign/frame reader, including its trip back to the origin. -/
def execute (s : Seed) : Option Readback := do
  let (l,cl) ← emitConstant s.lo blank
  let (u,cu) ← emitConstant s.hi blank
  let (g,cg) ← emitConstant s.grid blank
  let (r,cr) ← emitConstant s.target blank
  let tapes : Tapes := ⟨l,u,g,r,blank,blank,blank,blank,blank,blank,fresh⟩
  let fuel := s.fuel.map (fun _ => Cell.bit true) ++ [Cell.stop]
  let out ← walk (List.replicate s.clock ()) fuel [] tapes
  let (n,_,cn) ← load out.tapes.grid
  let (d,_,cd) ← load out.tapes.upper
  return ⟨⟨n,d.2⟩,out.used,cl+cu+cg+cr+fuel.length+out.charge+cn+cd⟩

def workBound (W f : ℕ) :=
  16*W+48+(f+1)+(f*(stepBound (W+2*f)+3)+1)+4*(W+f+3)

theorem work_cubic (W f : ℕ) : workBound W f ≤ 2048*(W+f+1)^3 := by
  unfold workBound stepBound
  rw [ticksBound_eq]
  ring_nf
  omega

private theorem read {w : Word} {c : Cursor} (h : Frame w c) :
    load c = some ((false,w),c,2*(w.length+3)) := by
  obtain ⟨p,t,rfl⟩ := h
  exact load_frame _ p t

theorem execute_spec (s : Seed) (hp : s.Positive) :
    ∃ out, execute s = some out ∧ out.word = s.inverse ∧ out.used ≤ s.fuel.length ∧
      out.charge ≤ workBound s.width s.fuel.length := by
  have hb : Buffer blank := ⟨[],[],rfl⟩
  obtain ⟨l,cl,el,fl,sl⟩ := emitConstant_framed s.lo _ hb
  obtain ⟨u,cu,eu,fu,su⟩ := emitConstant_framed s.hi _ hb
  obtain ⟨g,cg,eg,fg,sg⟩ := emitConstant_framed s.grid _ hb
  obtain ⟨r,cr,er,fr,sr⟩ := emitConstant_framed s.target _ hb
  let tapes : Tapes := ⟨l,u,g,r,blank,blank,blank,blank,blank,blank,fresh⟩
  have ready : Ready tapes s.lo s.hi s.grid s.target := by
    refine ⟨fl,fu,fg,fr,hb,hb,hb,hb,hb,hb,?_⟩
    intro i
    simp only [tapes,fresh,Banks.read_ofTapes]
    exact represents_ofStack [] [] (by simp [PEJ3FixedStack.Physical.BlankTail])
  have wl : s.lo.length ≤ s.width := by unfold Seed.width; omega
  have wu : s.hi.length ≤ s.width := by unfold Seed.width; omega
  have wg : s.grid.length ≤ s.width := by unfold Seed.width; omega
  have wr : s.target.length ≤ s.width := by unfold Seed.width; omega
  obtain ⟨endState,hw,ft,fn,_,used,_,charge⟩ :=
    walk_framed (List.replicate s.clock ()) s.fuel tapes s.lo s.hi s.grid s.target [] [] s.width
      ready wl wu wg wr (by rw [List.length_replicate]; exact le_rfl)
  have scale := sizes s.fuel s.lo s.hi s.grid s.target _ hp.1 hp.2.1 hp.2.2 wl wu wg
  have bound₁ := scale.2.2.1
  have bound₂ := scale.2.2.2
  have marks_eq : s.fuel.map (fun _ => Cell.bit true) ++ [Cell.stop] = marks s.fuel.length [] := by
    simp [marks,List.map_const']
  unfold execute
  rw [el,eu,eg,er,marks_eq]
  simp only [bind,Option.bind]
  rw [hw]
  simp only [read ft,read fn,pure]
  refine ⟨_,rfl,rfl,used,?_⟩
  simp only [marks,List.length_append,List.length_replicate,List.length_cons,List.length_nil,workBound]
  omega

end CoconutDecember.PEJ5WindowMachineTime.RationalRoot


namespace CoconutDecember.PEJ5WindowMachineTime.RationalRoot

open J4 J5 I4 ScaleRoot
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul mulScans)
open PEJ3FramedHeadBitTime.Precision
open PEJ3CacheRoundCodes (RationalWord wordCells roundData roundData_correct)
open PEJ3AffineToBirthCache (Arithmetic affineCoordinate affineCoordinate_spec readHidden readHidden_framed)
open PEJ5FramedRowAndCache (HiddenAt emit emit_framed fractionOf fractionOf_positive fractionOf_value)
open PEJ3ScoreTape (Cell Cursor)
open LayerFrames (normalizeLane wordMoments Frame Tail ffnFrame ffnFrame_framed)

def setup (e b t a : RationalWord) : Seed :=
  let l := (level e).markers.length
  let u := (upperCount e b).markers.length
  let z := (toleranceCount l b t).markers.length
  seed l u z a

def grid (last : Bool) (d storage : ℕ) (t : RationalWord) :=
  if last then storage else ((laneBits d t).markers.length+1)/2

/-- Boolean scan charges for threshold formation and inclusive searches.
The square loop and final reads are charged separately by execute. -/
def setupScans (e b t a : RationalWord) (d : ℕ) (last : Bool) : ℕ :=
  let lo := level e
  let up := upperCount e b
  let l := lo.markers.length
  let delta := toleranceCount l b t
  let z := delta.markers.length
  let width := stops l up.markers.length z
  let gridScans := if last then 0 else
    mulScans t.denominator t.denominator +
    mulScans (PEJ3WeightEncode.encode d) (mul t.denominator t.denominator) +
    mulScans t.numerator.2 t.numerator.2 + 2 + (laneBits d t).scans + (laneBits d t).markers.length
  lo.scans + (raised e b).2.2 + up.scans +
    PEJ3SignedCompare.scans (false,b.denominator) b.numerator +
    mulScans (rangeTop b) t.denominator + mulScans b.denominator t.numerator.2 +
    (2*l+1) + delta.scans + (l+up.markers.length+z+l+1) + width.scans +
    mulScans a.numerator.2 a.denominator + (l+up.markers.length+l+2*l) + gridScans

theorem setup_spec (e b t a : RationalWord) (pe : 0 < value e.denominator)
    (pb : 0 < value b.denominator) (pt : 0 < value t.denominator) (pa : 0 < value a.denominator)
    (he : 0 < e.getValue) (ht : 0 < t.getValue) (ha : 0 ≤ a.getValue) :
    let s := setup e b t a
    let l := lowerRoot e.getValue
    let u := upperRoot e.getValue b.getValue
    let δ := rootTolerance e.getValue b.getValue t.getValue
    let n := bisectionFuel δ l u
    ∃ o, execute s = some o ∧ 0 < value o.word.denominator ∧
      o.word.getValue = (sqrtBracket a.getValue δ l u n).2⁻¹ ∧
      s.fuel.length = n ∧ o.used ≤ n ∧ o.charge ≤ 2048*(s.width+n+1)^3 := by
  have pos (x : Word) (h : 0 < value x) : 0 < number x := by unfold number; exact_mod_cast h
  have lo := level_eq e (pos _ pe) he
  have rp := raised_spec e b (pos _ pe) he (pos _ pb)
  have up : (upperCount e b).markers.length = guardBits (max 2 (e.getValue + b.getValue^2)) := by
    rw [upperCount,(count_spec _ _ rp.1).2.1,rp.2]
  have dt := tolerance_eq (dyadicBits e.getValue) b t (pos _ pb) (pos _ pt) ht
  dsimp only [setup]
  rw [lo,up,dt]
  generalize el : dyadicBits e.getValue = l
  unfold upperRoot rootTolerance lowerRoot
  -- Keep the common grid exponent tied to the frame-derived lower endpoint.
  rw [el]
  let u := guardBits (max 2 (e.getValue + b.getValue^2))
  let z := dyadicBits (t.getValue * rowUnit l ^ 2 / (2 * max 1 b.getValue))
  let s := seed l u z a
  have hp := seed_positive l u z a pa
  obtain ⟨o,exec,word,used,clock⟩ := execute_spec s hp
  obtain ⟨den,inv⟩ := seed_inverse s hp
  have f : s.fuel.length = bisectionFuel (rowUnit z) (rowUnit l) (2^u) := stops_eq l u z
  have cost := clock.trans (work_cubic _ _)
  rw [f] at used cost
  refine ⟨o,exec,word.symm ▸ den,?_,f,used,cost⟩
  rw [word,inv,seed_endpoint _ _ _ _ (pos _ pa) ha]

private theorem dyad (s : ℕ) : value (List.replicate s false ++ [true]) = 2^s := by
  simpa [shift, show value [true] = 1 by decide] using shift_value s [true]

/-- The inverse may have a nontrivial common divisor. Use the exact
returned words without converting them to a host fraction and back. -/
theorem lane_spec (s : ℕ) (inverse w : RationalWord) (den : ℚ)
    (pd : 0 < value inverse.denominator) (inv : inverse.getValue = den⁻¹)
    (hp : 0 < value w.denominator) :
    let out := normalizeLane s inverse w
    0 < value out.word.denominator ∧ out.word.getValue = J1.roundDown s (w.getValue / den) := by
  let scaled := affineCoordinate (d := 1) (fun _ => inverse) (fun _ => w) (fractionOf 0)
  have a := affineCoordinate_spec (d := 1) (fun _ => inverse) (fun _ => w)
    (fractionOf 0) (fun _ => pd) (fun _ => hp) (fractionOf_positive _)
  have x : scaled.word.getValue = w.getValue / den := by
    simpa [scaled, fractionOf_value,inv,div_eq_mul_inv,mul_comm] using a.2
  have floorWord := (roundData_correct (List.replicate s ()) scaled.word a.1).1
  constructor
  · change 0 < value (List.replicate s false ++ [true])
    rw [dyad]
    positivity
  · change ((PEJ3BirthValueTape.decodeSigned (roundData (List.replicate s ()) scaled.word).1 : ℤ) : ℚ) /
      (value (List.replicate s false ++ [true]) : ℚ) = _
    simp [floorWord,dyad,x,PEJ3BornWords.birthNum,J1.roundDown]

def normalizeTape (d storage : ℕ) (last : Bool) (eps : ℚ) (t : RationalWord)
    (src : Cursor) : Option Frame := do
  let loaded ← readHidden d src
  match loaded.after.right with
  | .endRows :: _ =>
    let m := wordMoments eps loaded.input
    let e := fractionOf eps
    let b := m.bound.word
    let a := m.radicand.word
    let reciprocal ← execute (setup e b t a)
    let s := grid last d storage t
    let lanes := Vector.ofFn (fun i : Fin d => normalizeLane s reciprocal.word m.centered[i.val].word)
    let tape := emit (wordCells (fun i : Fin d => lanes[i.val].word) ++ [Cell.endRows])
    return ⟨tape,loaded.moves+1,loaded.moves+tape.writes+tape.rewind,loaded.denominatorScans,
      m.scans + setupScans e b t a d last + reciprocal.charge + (lanes.toList.map Arithmetic.scans).sum⟩
  | _ => none

theorem normalizeTape_spec {d : ℕ} (storage : ℕ) (last : Bool) (eps : ℚ) (t : RationalWord)
    (he : 0 < eps) (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    {src : Cursor} {x : Fin d → ℚ} (h : HiddenAt src x) :
    ∃ o, normalizeTape d storage last eps t src = some o ∧
      HiddenAt o.tape.input (normalizeWithPlan (storage,t.getValue) last eps x) := by
  obtain ⟨ws,past,tail,rfl,pw,vals⟩ := h
  let m := wordMoments eps ws
  obtain ⟨_,hc,hb,ha⟩ := LayerFrames.wordMoments_spec eps ws pw
  rw [funext vals] at hc hb ha
  have pn : 0 ≤ m.radicand.word.getValue := by
    rw [ha.2]
    unfold radicand
    exact add_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)) he.le
  obtain ⟨recip,run,den,iv,_,_,_⟩ := setup_spec (fractionOf eps) m.bound.word t m.radicand.word
    (fractionOf_positive _) hb.1 pt ha.1 (by rwa [fractionOf_value]) ht pn
  rw [fractionOf_value,hb.2,ha.2] at iv
  let s := grid last d storage t
  have gs : s = layerGrid last d t.getValue storage := by
    unfold s grid layerGrid
    rw [laneBits_eq d t (by unfold number; exact_mod_cast pt) ht]
  let lanes := Vector.ofFn (fun i : Fin d => normalizeLane s recip.word m.centered[i.val].word)
  have spec (i : Fin d) :
      0 < value lanes[i.val].word.denominator ∧
      lanes[i.val].word.getValue = normalizeWithPlan (storage,t.getValue) last eps x i := by
    have h₁ := lane_spec s recip.word m.centered[i.val].word _ den iv (hc i).1
    simpa only [lanes,Vector.getElem_ofFn,gs,m,(hc i).2,normalizeWithPlan,normalizeOnGrid,
      J4.normalize,sharedDenominator] using h₁
  unfold normalizeTape
  rw [readHidden_framed ws pw]
  simp only [bind,Option.bind]
  rw [run]
  simp only [pure,emit_framed]
  exact ⟨_,rfl,(fun i : Fin d => lanes[i.val].word),[],[],rfl,fun i => (spec i).1,fun i => (spec i).2⟩

end CoconutDecember.PEJ5WindowMachineTime.RationalRoot

namespace CoconutDecember.PEJ5WindowMachineTime.RationalRoot

open I4 I10
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ5FramedRowAndCache (HiddenAt emitHidden layerPlan runLayer LayerResult LayerTapes)
open PEJ3ScoreTape (Cell Cursor)
open LayerFrames (Tail ffnFrame ffnFrame_framed)

def runTail {d : ℕ} (W : LayerWeights d) (bias : LayerBiases W) (eps : ℚ) (storage : ℕ)
    (t : RationalWord) (last : Bool) (src : Cursor) : Option Tail := do
  let first ← normalizeTape d storage false eps t src
  let ffn ← ffnFrame W bias first.tape.input
  let final ← normalizeTape d storage last eps t ffn.tape.input
  return ⟨first,ffn,final⟩

theorem tail_spec {d : ℕ} (W : LayerWeights d) (bias : LayerBiases W) (eps : ℚ) (storage : ℕ)
    (t : RationalWord) (last : Bool) (he : 0 < eps) (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    {src : Cursor} {x : Fin d → ℚ} (h : HiddenAt src x) :
    ∃ out, runTail W bias eps storage t last src = some out ∧
      HiddenAt out.lastNorm.tape.input (rationalLayerTail W bias eps (storage,t.getValue) last x) := by
  obtain ⟨f,hf,vf⟩ := normalizeTape_spec storage false eps t he pt ht h
  obtain ⟨r,hr,vr⟩ := ffnFrame_framed W bias vf
  obtain ⟨z,hz,vz⟩ := normalizeTape_spec storage last eps t he pt ht vr
  exact ⟨⟨f,r,z⟩,by simp [runTail,hf,hr,hz],vz⟩

/-- Both LayerNorm calls use their own actual moments and share the
row budget word. The head results here are read from the same runLayer. -/
theorem from_layer {d D : ℕ} (net : Fin D → LayerWeights d) (R : Fin D → ℚ)
    (j : Fin D) (bias : LayerBiases (net j)) (eps : ℚ) (pe : Bool)
    (a k len dmax n : ℕ) (caches : LayerTapes (net j))
    (input : Fin d → RationalWord) (hp : ∀ i, 0 < value (input i).denominator)
    (past tail : List Cell) {out : LayerResult (net j)}
    (ok : runLayer net R j bias eps pe a k len dmax n caches
      ⟨past,wordCells input ++ Cell.endRows :: tail⟩ = some out)
    (t : RationalWord) (he : 0 < eps) (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    (same : t.getValue = (layerPlan net R j eps pe a k len dmax n).2) :
    let W := net j
    let plan := layerPlan net R j eps pe a k len dmax n
    let last := decide (j.val + 1 = D)
    ∃ (received : (h : Fin W.headCount) → PEJ3FramedHeadBitTime.Output.Consumed (W.valueDims h))
        (framed : Tail),
      (∀ h, LayerOutputResidual.FromHead (W.heads h) plan.1 n plan.2 ((W.heads h).bounds (R j)).V
        input (caches h) (received h) ∧ (received h).readout = (out.heads h).readout) ∧
      runTail W bias eps plan.1 t last (LayerOutputResidual.write W bias input received).tape.input =
        some framed ∧
      let x := rationalLayerTail W bias eps plan last (LayerOutputResidual.residual W bias input received)
      HiddenAt framed.lastNorm.tape.input x ∧ out.hidden = emitHidden x := by
  obtain ⟨received,heads,residual,original⟩ :=
    LayerOutputResidual.runLayer_residual net R j bias eps pe a k len dmax n caches input hp past tail ok
  obtain ⟨framed,hrun,stored⟩ := tail_spec (net j) bias eps
    (layerPlan net R j eps pe a k len dmax n).1 t (decide (j.val + 1 = D)) he pt ht residual
  rw [same,Prod.mk.eta] at stored
  exact ⟨received,framed,heads,hrun,stored,original⟩

end CoconutDecember.PEJ5WindowMachineTime.RationalRoot

namespace CoconutDecember.PEJ5WindowMachineTime.RationalRoot

open PEJ5FramedRowAndCache (fractionOf emitHidden)
open PEJ3AffineToBirthCache (readHidden)

private def trial (s : Seed) :=
  (execute s).map (fun r => (r.word.getValue,r.used,r.charge))

-- Equal width stops before testing any midpoint. Equality at the first
-- midpoint returns immediately. The last radicand has an odd denominator.
#guard trial (seed 0 1 0 (fractionOf (9/4))) == some (1/2,0,140)
#guard trial (seed 0 1 6 (fractionOf (9/4))) == some (2/3,1,892)
#guard trial (setup (fractionOf (1/3)) (fractionOf (5/2)) (fractionOf (1/32))
  (fractionOf (11/7))) == some (32768/41083,15,51381)

private def readTwo (last : Bool) (x y : ℚ) : Option (ℚ × ℚ) := do
  let tape := emitHidden (d := 2) (fun i => if i.val = 0 then x else y)
  let out ← normalizeTape 2 3 last (1/3) (fractionOf (1/4)) tape.input
  let lanes ← readHidden 2 out.tape.input
  return ((lanes.input 0).getValue,(lanes.input 1).getValue)

#guard readTwo true 0 0 == some (0,0)
#guard (normalizeTape 2 3 false 1 (fractionOf 1) ⟨[],[.endRows]⟩).isNone
#guard readTwo true (-5/7) (2/3) == some (-7/8,3/4)
#guard readTwo false (-5/7) (2/3) == some (-13/16,3/4)

end CoconutDecember.PEJ5WindowMachineTime.RationalRoot


namespace CoconutDecember.PEJ5WindowMachineTime.GeometricClock

open RowPrecisionMachine

/-- Appendix J.6, p.136. The precision maximum is attained at the
last absolute row; the logarithmic guard is rounded up. -/
def bits (J Q : ℕ) := 2 + Q + Nat.clog 2 (J+1)
def localWork (J Q : ℕ) := J * bits J Q ^ 5 + J^3 * bits J Q ^ 4
end CoconutDecember.PEJ5WindowMachineTime.GeometricClock

namespace CoconutDecember.PEJ5WindowMachineTime.GeometricClock

open Turing MachineCost RowPrecisionMachine EntryMachine
open PEJ3CacheRoundCodes (encodeRational)
open PEJ5FramedRowAndCache (fractionOf)
open Function (update)
open FeedbackSchedule (markers)

variable {A L S : Type} [DecidableEq A]

/-- Immediately before row i+1, only observations strictly before that
row can have spent markers. At EOS all H are still present. -/
def remaining (w : List Bool) (H i : ℕ) := windowLength w H - max (eosRow w) (i+1)

theorem eos_markers (w : List Bool) (H : ℕ) : remaining w H (w.length+1) = H := by
  unfold remaining windowLength eosRow
  omega

def offsetWire {d D : ℕ} {net : Fin D → I4.LayerWeights d} (cfg : Recognizer net)
    (w : List Bool) (i : ℕ) :=
  StoredFrames.wire (encodeRational (fractionOf ((position cfg w).referenceOffset cfg.a cfg.k0 w.length i)))

theorem offsetWire_of_evaluate {d D : ℕ} {net : Fin D → I4.LayerWeights d} (cfg : Recognizer net)
    (w : List Bool) (i : ℕ) (r : PEJ5FramedOnlineEvaluator.PositionResult)
    (h : (position cfg w).evaluate cfg.a cfg.k0 w.length i = some r) :
    offsetWire cfg w i = StoredFrames.wire (encodeRational (fractionOf r.offset)) := by
  simp [offsetWire,PEJ5FramedOnlineEvaluator.Position.referenceOffset,
    ← PEJ5FramedOnlineEvaluator.Position.evaluate_offset,h]


/-- The positional evaluator owns both halves of each private tape. Even
its internal work stacks can retain a prefix above the old tail. -/
def returned {I : Type} (lanes : I ↪ Ports A) (dst : I) (payload : List Symbol)
    (src dest : Ports A → List Symbol) : Prop :=
  dest (lanes dst) = payload ++ none :: src (lanes dst) ∧
  (∀ j, (∀ u, j ≠ lanes u) → dest j = src j) ∧
  (∀ u, ∃ front : List Symbol, dest (lanes u) = front ++ none :: src (lanes u))

/-- Unbundled conclusion of J5Adapter.Native.Row.readyBank_runs (9b1e58b4).
The position module imports this module, so the concrete private lane type,
the two fixed clock coefficients and the installed block are specialized
by the caller. No fresh scratch stacks are required by this contract. -/
def positionTrace {d D : ℕ} {net : Fin D → I4.LayerWeights d} {I : Type}
    (cfg : Recognizer net) (ports : Fin 7 ↪ Ports A) (lanes : I ↪ Ports A) (dst : I)
    (entry done : Labels L) (table : Labels L → Stmt A L S) (c c₂ : ℕ)
    (w : List Bool) (H i : ℕ) (host : S) (ambient : Ports A → List Symbol) : Prop :=
  let q := J5.rowPrecision cfg.a cfg.k0 w.length (i+1)
  let src := readyBank ports entry host ambient (w.length+i+3) cfg.a i q
  ∃ r dest ticks, (position cfg w).evaluate cfg.a cfg.k0 w.length i = some r ∧
    Runs (TM2.step table) src ⟨some done,(none,host),dest⟩ ticks ∧
    returned lanes dst (StoredFrames.wire (encodeRational (fractionOf r.offset))) src.stk dest ∧
    ticks ≤ c * (i.size+q+1)^5 ∧
    ticks ≤ c * bits (windowLength w H) (Q cfg w H) ^ 5 ∧
    (cfg.k0 = 2 → ticks ≤ c₂ * windowLength w H ^ 10)

theorem return_bank {I : Type} (p : Fin 7 ↪ Ports A) (lanes : I ↪ Ports A) (dst : I)
    (sep : ∀ u j, lanes u ≠ p j) (start done : Labels L) (v : S)
    (ambient dest : Ports A → List Symbol) (b a i q : ℕ) (payload : List Symbol)
    (h : returned lanes dst payload (readyBank p start v ambient b a i q).stk dest) :
    readyBank p done v dest b a i q = ⟨some done,(none,v),dest⟩ := by
  have fixed (j : Fin 7) := h.2.1 (p j) (fun u => Ne.symm (sep u j))
  unfold readyBank atRow UnaryProduct.config StoredFrames.atField StoredFrames.tapes
  congr 1
  funext t
  by_cases e : ∃ j, t = p j
  · obtain ⟨j,rfl⟩ := e
    conv => rhs; rw [fixed j]
    fin_cases j <;> simp [readyBank,atRow,UnaryProduct.config,StoredFrames.atField,StoredFrames.tapes]
  · push Not at e
    simp [e]

/-- Moving the countdown through the scheduler layout changes no
precision, index, or coefficient stack. -/
theorem count_on_bank (p : Fin 7 ↪ Ports A) (c : Ports A) (ext : ∀ j, c ≠ p j)
    (pc : Labels L) (v : S) (bank : Ports A → List Symbol) (b a i q h : ℕ) :
    readyBank p pc v (update bank c (markers h)) b a i q =
      FeedbackSchedule.atLabel c pc v (readyBank p pc v bank b a i q).stk (markers h) := by
  unfold FeedbackSchedule.atLabel FeedbackSchedule.frame readyBank atRow UnaryProduct.config
    StoredFrames.atField StoredFrames.tapes
  congr 1
  funext j
  by_cases eq : j = c
  · subst j
    simp [ext]
  · simp [Function.update_apply,eq]

/-- Branch only at actual observation positions. The zero branch costs
one tick even for H = 0. The other branch removes exactly one marker. -/
theorem gate_run (p : Fin 7 ↪ Ports A) (c : Ports A) (ext : ∀ j, c ≠ p j)
    (table : Labels L → Stmt A L S) (gate clear reject : Labels L)
    (exit : Bool → Labels L) (hit : S → Bool)
    (code : table gate = FeedbackSchedule.instruction c clear reject exit hit)
    (v : S) (bank : Ports A → List Symbol) (b a i q : ℕ) (w : List Bool) (H : ℕ)
    (hi : i < windowLength w H) :
    let obs := decide (eosRow w ≤ i+1)
    let input := readyBank p (if obs then gate else clear) v
      (update bank c (markers (remaining w H i))) b a i q
    let dest := if i+1 < windowLength w H then clear else exit (hit v)
    Runs (TM2.step table) input (readyBank p dest v
      (update bank c (markers (remaining w H (i+1)))) b a i q) (if obs then 1 else 0) := by
  simp only [decide_eq_true_eq]
  have e : eosRow w ≤ windowLength w H := by unfold windowLength; omega
  by_cases observed : eosRow w ≤ i+1
  · rw [if_pos observed,if_pos observed]
    by_cases more : i+1 < windowLength w H
    · have left : remaining w H i = remaining w H (i+1)+1 := by unfold remaining; omega
      rw [if_pos more,left,count_on_bank p c ext,count_on_bank p c ext]
      exact FeedbackSchedule.gate_feedback table c gate clear reject exit hit code _ _ _
    · have empty : remaining w H i = 0 := by unfold remaining; omega
      have last : remaining w H (i+1) = 0 := by unfold remaining; omega
      rw [if_neg more,empty,last,count_on_bank p c ext,count_on_bank p c ext]
      exact FeedbackSchedule.gate_empty table c gate clear reject exit hit code _ _
  · have same : remaining w H i = remaining w H (i+1) := by unfold remaining; omega
    rw [if_neg observed,if_neg observed,if_pos (by omega : i+1 < windowLength w H),same]
    rfl

def rawBank (w : List Bool) (event : A) (caches : List A) : Ports A → List Symbol :=
  tapeContents [] [] (w.map some) [] (FixedWindow.bootPayload event caches)

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}

/-- The first bank is forced by the parser. The invariant is needed only
after a row has actually returned. It describes the ambient slots, outside
the scheduler and countdown, before the next position. -/
def live {S A : Type} [DecidableEq A] (w : List Bool) (initial : S) (event : A) (caches : List A)
    (inv : {i : ℕ} → Prefix net i → S → (Ports A → List Symbol) → Prop)
    {i : ℕ} (prev : Prefix net i) (v : S) (bank : Ports A → List Symbol) : Prop :=
  if i = 0 then v = initial ∧ bank = rawBank w event caches else inv prev v bank

end CoconutDecember.PEJ5WindowMachineTime.GeometricClock


namespace CoconutDecember.PEJ5WindowMachineTime.PEAllocation

open I4 I10 J5 PEJ6QuadraticWindowGain
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ3BitAdd (add add_value addScans)
open PEJ3WeightEncode (encode encode_value)
open PEJ3AffineToBirthCache (Arithmetic affineCoordinate affineCoordinate_spec)
open PEJ5FramedRowAndCache (fractionOf fractionOf_positive fractionOf_value)
open ScaleRoot (Word number)
open RationalRoot (count count_spec magnitude)

/-- Signed affine combinations on words. Only fixed model coefficients
are encoded as rational constants. -/
def combine (c : ℚ) (x : Arithmetic) (b : ℚ) : Arithmetic :=
  let z := affineCoordinate (d := 1) (fun _ => fractionOf c) (fun _ => x.word) (fractionOf b)
  ⟨z.word,x.scans + z.scans⟩

def Encodes (x : Arithmetic) (v : ℚ) := 0 < value x.word.denominator ∧ x.word.getValue = v

theorem combine_spec (c b : ℚ) {x : Arithmetic} {v : ℚ} (h : Encodes x v) :
    Encodes (combine c x b) (c*v+b) := by
  obtain ⟨p,e⟩ := affineCoordinate_spec (d := 1) (fun _ => fractionOf c) (fun _ => x.word)
    (fractionOf b) (fun _ => fractionOf_positive _) (fun _ => h.1) (fractionOf_positive _)
  exact ⟨p,by simpa [combine,h.2,fractionOf_value] using e⟩

def radius (baseline : ℚ) (first : Bool) (index : Word) : Arithmetic :=
  if first then combine baseline ⟨⟨(false,index),[true]⟩,0⟩ (2*baseline)
  else ⟨fractionOf baseline,0⟩

theorem radius_spec {D : ℕ} (r : Fin D → ℚ) (j : Fin D) (i : ℕ) :
    Encodes (radius (r j) (decide (j.val = 0)) (encode i)) (windowRadius r (i+1) j) := by
  have x : Encodes ⟨⟨(false,encode i),[true]⟩,0⟩ (i:ℚ) := by
    refine ⟨by change 0 < value [true]; decide,?_⟩
    simp [RationalWord.getValue,PEJ3BirthValueTape.decodeSigned,PEJ3BitDivision.signedWord,
      encode_value,show value [true] = 1 by decide]
  by_cases h : j.val = 0
  · simp only [radius,windowRadius,h,decide_true,if_true]
    convert combine_spec (r j) (2*r j) x using 1
    push_cast
    ring
  · simp [radius,windowRadius,h,Encodes,fractionOf_positive,fractionOf_value]

def vRadius {d : ℕ} (W : HeadWeights d) (r : Arithmetic) :=
  combine (matrixBound W.WV) r (biasBound W.bV + 1)

def qRadius {d : ℕ} (W : HeadWeights d) (r : Arithmetic) :=
  combine (matrixBound W.WQ) r (biasBound W.bQ)

/-- Use a single dot product of all V and Q radii. In upperM each
head contributes 1+2*V*Q and the head count is added once more. -/
def factor {d : ℕ} (W : LayerWeights d) (eps : ℚ) (r : Arithmetic) : Arithmetic :=
  let v := Vector.ofFn (fun j => vRadius (W.heads j) r)
  let q := Vector.ofFn (fun j => qRadius (W.heads j) r)
  let dot := affineCoordinate (fun j : Fin W.headCount => v[j.val].word)
    (fun j => q[j.val].word) (fractionOf W.headCount)
  let cost := (v.toList.map Arithmetic.scans).sum + (q.toList.map Arithmetic.scans).sum + dot.scans
  let x := matrixBound W.W1
  let y := matrixBound W.W2
  combine (2 * twoNormGain eps x y * matrixBound W.WO) ⟨dot.word,cost⟩
    (3 + max 1 (1/eps)*residualGain x y)

theorem factor_spec {d : ℕ} (W : LayerWeights d) (eps : ℚ) {r : Arithmetic} {R : ℚ}
    (h : Encodes r R) : Encodes (factor W eps r) (W.factorM eps R) := by
  let V (j : Fin W.headCount) := vRadius (W.heads j) r
  let Qv (j : Fin W.headCount) := qRadius (W.heads j) r
  let H (j : Fin W.headCount) := (W.heads j).bounds R
  have hv (j) : Encodes (V j) (H j).V := by
    simpa only [V,H,vRadius,HeadWeights.bounds,affineRadius,add_assoc] using
      combine_spec (matrixBound (W.heads j).WV) (biasBound (W.heads j).bV + 1) h
  have hq (j) : Encodes (Qv j) (H j).Q := by
    simpa only [Qv,H,qRadius,HeadWeights.bounds,affineRadius,add_zero] using
      combine_spec (matrixBound (W.heads j).WQ) (biasBound (W.heads j).bQ) h
  let dot := affineCoordinate (fun j => (V j).word) (fun j => (Qv j).word) (fractionOf W.headCount)
  obtain ⟨hp,hval⟩ := affineCoordinate_spec (fun j => (V j).word) (fun j => (Qv j).word)
    (fractionOf W.headCount) (fun j => (hv j).1) (fun j => (hq j).1) (fractionOf_positive _)
  have dotOk (n : ℕ) : Encodes ⟨dot.word,n⟩ ((∑ j, (H j).V*(H j).Q) + W.headCount) := by
    exact ⟨hp,by simpa only [(hv _).2,(hq _).2,fractionOf_value] using hval⟩
  have algebra : W.factorM eps R =
      2 * twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) * matrixBound W.WO *
        ((∑ j, (H j).V*(H j).Q) + W.headCount) +
          (3 + max 1 (1/eps)*residualGain (matrixBound W.W1) (matrixBound W.W2)) := by
    unfold LayerWeights.factorM upperM
    simp only [H,HeadBounds.G,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,mul_assoc,← Finset.mul_sum]
    ring
  rw [algebra]
  simp only [factor,Vector.getElem_ofFn]
  exact combine_spec _ _ (dotOk _)

def reciprocal (w : RationalWord) : RationalWord := ⟨(false,w.denominator),w.numerator.2⟩

theorem reciprocal_spec (w : RationalWord) (hd : 0 < value w.denominator) (hp : 0 < w.getValue) :
    0 < value (reciprocal w).denominator ∧ (reciprocal w).getValue = w.getValue⁻¹ := by
  have pos : 0 < number w.denominator := by unfold number; exact_mod_cast hd
  have h := (magnitude w).trans (abs_of_pos hp)
  have top : 0 < number w.numerator.2 := (div_pos_iff_of_pos_right pos).mp (by rw [h]; exact hp)
  constructor
  · change 0 < value w.numerator.2
    unfold number at top
    exact_mod_cast top
  · rw [← h,inv_div]
    simp [number,reciprocal,RationalWord.getValue,PEJ3BirthValueTape.decodeSigned,PEJ3BitDivision.signedWord]

def tolerance (unit : RationalWord) (C : ℚ) (m : Arithmetic) : Arithmetic :=
  let x := affineCoordinate (d := 1) (fun _ => unit) (fun _ => reciprocal m.word) (fractionOf 0)
  combine (1/2/C) ⟨x.word,x.scans + m.scans⟩ 0

theorem tolerance_spec (q : ℕ) (C M : ℚ) (m : Arithmetic) (hm : Encodes m M) (pm : 0 < M)
    (unit : RationalWord) (hd : 0 < value unit.denominator) (hu : unit.getValue = rowUnit q) :
    Encodes (tolerance unit C m) (peBudget q C M) := by
  obtain ⟨p,eq⟩ := reciprocal_spec m.word hm.1 (hm.2.symm ▸ pm)
  obtain ⟨ok,v⟩ := affineCoordinate_spec (d := 1) (fun _ => unit) (fun _ => reciprocal m.word)
    (fractionOf 0) (fun _ => hd) (fun _ => p) (fractionOf_positive _)
  have hx (n : ℕ) : Encodes ⟨(affineCoordinate (d := 1) (fun _ => unit)
      (fun _ => reciprocal m.word) (fractionOf 0)).word,n⟩ (rowUnit q*M⁻¹) :=
    ⟨ok,by simpa [eq,hm.2,hu,fractionOf_value] using v⟩
  rw [show peBudget q C M = 1/2/C * (rowUnit q*M⁻¹) + 0 by unfold peBudget; simp only [div_eq_mul_inv]; ring]
  exact combine_spec _ _ (hx _)

end CoconutDecember.PEJ5WindowMachineTime.PEAllocation


namespace CoconutDecember.PEJ5WindowMachineTime.PEAllocation

open I4 I10 J5 PEJ6QuadraticWindowGain
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ3BitAdd (add add_value addScans)
open PEJ3WeightEncode (encode encode_value)
open PEJ3AffineToBirthCache (Arithmetic)
open PEJ3FramedHeadBitTime.Precision (fits fits_iff search_width_spec)
open ScaleRoot (Word number)
open RationalRoot (count count_spec magnitude)

def guardWord (dmax : ℕ) (C : ℚ) (m : Arithmetic) : Word × ℕ :=
  let x := combine (4*dmax*C) m 0
  let r := count x.word.numerator.2 x.word.denominator
  (r.bits,x.scans+r.scans)

theorem guardWord_value (dmax : ℕ) (C M : ℚ) (m : Arithmetic) (h : Encodes m M)
    (hc : 0 < C) (hm : 0 < M) :
    value (guardWord dmax C m).1 = guardBits (4*dmax*C*M) := by
  let x := combine (4*dmax*C) m 0
  have ok : Encodes x (4*dmax*C*M) := by simpa only [add_zero] using combine_spec (4*dmax*C) 0 h
  have pd : 0 < number x.word.denominator := by unfold number; exact_mod_cast ok.1
  let top := x.word.numerator.2
  let den := x.word.denominator
  have mag : number top / number den = 4*dmax*C*M := by
    rw [magnitude,ok.2,abs_of_nonneg (by positivity)]
  obtain ⟨found,run,_,bits,_⟩ := search_width_spec top 1 den (by decide) ok.1
  have eq := count_spec top den pd
  have same := Option.some.inj (run.symm.trans eq.1)
  change value (count top den).bits = _
  rw [← same,bits,encode_value,same,eq.2.1,mag]

def largest : List (Word × ℕ) → Word × ℕ
  | [] => ([],0)
  | (x,n)::xs =>
    let (y,m) := largest xs
    (if fits x y then y else x,n+m+PEJ3SignedCompare.scans (false,x) (false,y))

theorem largest_le (xs : List (Word × ℕ)) (k : ℕ) :
    value (largest xs).1 ≤ k ↔ ∀ z ∈ xs, value z.1 ≤ k := by
  induction xs with
  | nil => simp [largest,value]
  | cons z xs ih =>
    obtain ⟨x,n⟩ := z
    simp only [largest,List.forall_mem_cons,← ih]
    split <;> rename_i h
    · have := (fits_iff _ _).mp h
      omega
    · have := mt (fits_iff _ _).mpr h
      omega

def shared {D : ℕ} (dmax : ℕ) (C : ℚ) (m : Fin D → Arithmetic) :=
  largest (List.ofFn (fun j => guardWord dmax C (m j)))

theorem shared_value {D : ℕ} (dmax : ℕ) (C : ℚ) (M : Fin D → ℚ) (m : Fin D → Arithmetic)
    (hc : 0 < C) (hm : ∀ j, 0 < M j) (h : ∀ j, Encodes (m j) (M j)) :
    value (shared dmax C m).1 = peGuard dmax C M := by
  have all (k : ℕ) : value (shared dmax C m).1 ≤ k ↔ ∀ j, 4*dmax*C*M j ≤ (2:ℚ)^k := by
    rw [shared,largest_le]
    simp only [List.mem_ofFn]
    constructor
    · intro ok j
      have t := ok _ ⟨j,rfl⟩
      rwa [guardWord_value _ _ _ _ (h j) hc (hm j),guardBits_le_iff] at t
    · rintro ok z ⟨j,rfl⟩
      rw [guardWord_value _ _ _ _ (h j) hc (hm j),guardBits_le_iff]
      exact ok j
  have nonneg : 0 ≤ 4*(dmax:ℚ)*C := by positivity
  apply le_antisymm
  · apply (all _).mpr
    intro j
    exact (mul_le_mul_of_nonneg_left (layer_le_max M j) nonneg).trans (guardBits_spec _)
  · rw [peGuard,guardBits_le_iff]
    by_cases zero : 4*(dmax:ℚ)*C = 0
    · rw [zero,zero_mul]; positivity
    have pp := lt_of_le_of_ne nonneg (Ne.symm zero)
    rw [mul_comm,← le_div_iff₀ pp]
    exact layerMax_le M (by positivity) (fun j => (le_div_iff₀ pp).mpr
      (by rw [mul_comm]; exact (all _).mp le_rfl j))

structure Plan where
  storage : Word
  tau : RationalWord
  scans : ℕ

/-- The maximum of the individually rounded-up guards is the
rounded-up guard of the maximum. The output grid is a bit sum.
The zero-based row word drives the radius, not the horizon. -/
def plan {d D : ℕ} (net : Fin D → LayerWeights d) (eps : ℚ) (r : Fin D → ℚ)
    (j : Fin D) (dmax : ℕ) (index q : Word) (unit : RationalWord) : Plan :=
  let C := modelEvalConstant net eps r
  let ms := Vector.ofFn (fun h : Fin D => factor (net h) eps (radius (r h) (decide (h.val = 0)) index))
  let g := shared dmax C (fun h : Fin D => ms[h.val])
  let t := tolerance unit C ms[j.val]
  ⟨add q g.1,t.word,g.2+addScans q g.1+(t.scans-ms[j.val].scans)⟩

theorem plan_spec {d D : ℕ} (net : Fin D → LayerWeights d) (eps : ℚ) (r : Fin D → ℚ)
    (j : Fin D) (dmax i q : ℕ) (unit : RationalWord)
    (he : 0 < eps) (hr : ∀ k, 0 ≤ r k)
    (hd : 0 < value unit.denominator) (hu : unit.getValue = rowUnit q) :
    let R := windowRadius r (i+1)
    let actual := plan net eps r j dmax (encode i) (encode q) unit
    0 < value actual.tau.denominator ∧ 0 < actual.tau.getValue ∧
      (value actual.storage,actual.tau.getValue) =
        headWritePlan true q dmax (modelEvalConstant net eps R) (modelFactors net eps R) j := by
  let R := windowRadius r (i+1)
  let C := modelEvalConstant net eps r
  let M := modelFactors net eps R
  let m := fun h : Fin D => factor (net h) eps (radius (r h) (decide (h.val = 0)) (encode i))
  have fixed : modelEvalConstant net eps R = C := by
    apply modelEvalConstant_eq_of_after_first
    intro h nz
    simp [R,windowRadius,Nat.ne_of_gt nz]
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one (modelEvalConstant_ge_one _ _ _)
  have hR (h) : 0 ≤ R h := by
    unfold R windowRadius
    split
    · exact mul_nonneg (hr _) (Nat.cast_nonneg _)
    · exact hr _
  have hm : ∀ k, 0 < M k := modelFactors_pos net eps R he.le hR
  have h (k) : Encodes (m k) (M k) := factor_spec _ _ (radius_spec r k i)
  have grid := shared_value dmax C M m hc hm h
  obtain ⟨ok,val⟩ := tolerance_spec q C _ (m j) (h j) (hm j) unit hd hu
  have positive : 0 < peBudget q C (M j) := by
    have := hm j
    unfold peBudget rowUnit
    positivity
  simp only [plan,Vector.getElem_ofFn]
  refine ⟨ok,lt_of_lt_of_eq positive val.symm,?_⟩
  change (value (add (encode q) (shared dmax C m).1),(tolerance unit C (m j)).word.getValue) =
    headWritePlan true q dmax (modelEvalConstant net eps R) M j
  rw [add_value,encode_value,grid,val,fixed]
  rfl

end CoconutDecember.PEJ5WindowMachineTime.PEAllocation


namespace CoconutDecember.PEJ5WindowMachineTime.PEAllocation

open Turing MachineCost EntryMachine RowPrecisionMachine
open I4 I10 J5 PEJ6QuadraticWindowGain
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ5FramedRowAndCache (layerPlan runLayer LayerResult LayerTapes emitHidden HiddenAt)
open PEJ3ScoreTape (Cell Cursor)
open ScaleRoot (Word)

def readBits : List Symbol → Option Word
  | [] => some []
  | none :: _ => none
  | some x :: xs => (readBits xs).map (x :: ·)

theorem readBits_some (x : Word) : readBits (x.map some) = some x := by
  induction x with
  | nil => rfl
  | cons b xs ih => simp [readBits,ih]

variable {d D : ℕ} (net : Fin D → LayerWeights d) (eps : ℚ) (r : Fin D → ℚ)

/-- Read the three entire payloads, rejecting a delimiter in raw bits.
The unit numerator is constant. The actual shifted denominator is on
the extra stack; q itself is still present on the scheduler. -/
def readPlan {A : Type} (p : Fin 7 ↪ Ports A) (den : Ports A)
    (bank : Ports A → List Symbol) (j : Fin D) (dmax : ℕ) : Option Plan := do
  let index ← readBits (bank (p 6))
  let q ← readBits (bank (p 5))
  let bottom ← readBits (bank den)
  let result := plan net eps r j dmax index q ⟨(ScaleReady.budget 0 1 1).numerator,bottom⟩
  return {result with scans := result.scans+index.length+q.length+bottom.length+3}

theorem readPlan_spec {A : Type} (p : Fin 7 ↪ Ports A) (den : Ports A)
    (bank : Ports A → List Symbol) (j : Fin D) (a k len dmax i : ℕ)
    (he : 0 < eps) (hr : ∀ j, 0 ≤ r j)
    (index : bank (p 6) = (encode i).map some)
    (prec : bank (p 5) = (encode (rowPrecision a k len (i+1))).map some)
    (unit : bank den = (ScaleReady.budget (rowPrecision a k len (i+1)) 1 1).denominator.map some) :
    ∃ x, readPlan net eps r p den bank j dmax = some x ∧
      0 < value x.tau.denominator ∧ 0 < x.tau.getValue ∧
      (value x.storage,x.tau.getValue) = layerPlan net (windowRadius r (i+1)) j eps true a k len dmax i := by
  let q := rowPrecision a k len (i+1)
  let u := ScaleReady.budget q 1 1
  have pos : 0 < value u.denominator := by
    rw [show u = NoPEBudgetMachine.dyadicWord q (PEJ5FramedRowAndCache.fractionOf (1/1/1)) by rfl,
      NoPEBudgetMachine.dyadicWord,PEJ3FramedHeadBitTime.Precision.shift_value]
    exact Nat.mul_pos (PEJ5FramedRowAndCache.fractionOf_positive _) (by positivity)
  have val : u.getValue = rowUnit q := by
    simpa only [u,ScaleReady.budget,noPEBudget,div_one] using NoPEBudgetMachine.fixed_value q 1 1
  have spec := plan_spec net eps r j dmax i q u he hr pos val
  simp only [readPlan,index,prec,unit,readBits_some,bind,Option.bind,pure]
  exact ⟨_,rfl,spec⟩

/-- The only coefficients compiled into this program are 1 and 1.
In particular no row-dependent radius, guard, or tolerance is encoded
in a label. The TM2 part ends at final; the word scan stage starts
on that very bank and is separately metered. -/
theorem readyPlan {A L S β : Type} [DecidableEq A]
    (p : Fin 7 ↪ Ports A) (extra : Fin 3 ↪ Ports A) (sep : ∀ i j, p i ≠ extra j)
    (entry copy replay : Labels L) (ls : Option Bool ↪ Labels L) (shift frame : Labels L)
    (drain restore header done : Labels L) (reg : Register S ≃ β × Option Bool)
    (table : Labels L → Stmt A L S)
    (seed : table entry = ScaleReady.seedFixed (extra 0) (extra 1) 1 1 copy)
    (code : ScaleReady.Code p (extra 1) copy replay ls shift frame reg table)
    (pack : ScaleReady.FrameCode (extra 1) (p 2) (extra 2) frame drain restore header done table)
    (s : S) (saved : β) (regs : reg.symm (saved,none) = (none,s))
    (ambient : Ports A → List Symbol) (a k len dmax i : ℕ)
    (he : 0 < eps) (hr : ∀ j, 0 ≤ r j)
    (vacant : (readyBank p entry s ambient (len+i+3) a i (rowPrecision a k len (i+1))).stk
      (extra 1) = []) :
    let q := rowPrecision a k len (i+1)
    let src := readyBank p entry s ambient (len+i+3) a i q
    let final := ScaleReady.preparedBank extra src.stk q 1 1
    (∃ t ≤ 1+ScaleReady.ticks q+(2*(ScaleReady.budget q 1 1).denominator.length+4),
      Runs (TM2.step table) src ⟨some done,(none,s),final⟩ t) ∧
    (∀ port, (∀ j, port ≠ extra j) → final port = src.stk port) ∧
    ∀ j, ∃ x, readPlan net eps r p (extra 1) final j dmax = some x ∧
      0 < value x.tau.denominator ∧ 0 < x.tau.getValue ∧
      (value x.storage,x.tau.getValue) = layerPlan net (windowRadius r (i+1)) j eps true a k len dmax i := by
  let q := rowPrecision a k len (i+1)
  let src := readyBank p entry s ambient (len+i+3) a i q
  let final := ScaleReady.preparedBank extra src.stk q 1 1
  obtain ⟨run,prec,_⟩ := ScaleReady.prepare p extra sep entry copy replay ls shift frame
    drain restore header done reg table 1 1 seed code pack s saved regs ambient (len+i+3) a i q vacant
  have kept (port : Ports A) (away : ∀ j, port ≠ extra j) : final port = src.stk port := by
    simp only [final,ScaleReady.preparedBank,Function.update_of_ne (away 0),
      Function.update_of_ne (away 1),Function.update_of_ne (away 2)]
  refine ⟨run,kept,fun j => readPlan_spec net eps r p (extra 1) final j a k len dmax i he hr ?_ prec ?_⟩
  · rw [kept _ (sep 6)]
    exact (readyBank_words p entry s ambient (len+i+3) a i q).1
  · have distinct : extra 1 ≠ extra 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (extra.injective h)
    simp only [final,ScaleReady.preparedBank,Function.update_of_ne distinct,Function.update_self,q]

/-- Give the layer consumer exactly the two values produced by the
bank scan. In particular the final norm uses the binary guard sum. -/
theorem consume {A : Type} (p : Fin 7 ↪ Ports A) (den : Ports A)
    (bank : Ports A → List Symbol) (j : Fin D) (a k len dmax i : ℕ)
    (he : 0 < eps) (hr : ∀ j, 0 ≤ r j)
    (index : bank (p 6) = (encode i).map some)
    (prec : bank (p 5) = (encode (rowPrecision a k len (i+1))).map some)
    (unit : bank den = (ScaleReady.budget (rowPrecision a k len (i+1)) 1 1).denominator.map some)
    (bias : LayerBiases (net j)) (caches : LayerTapes (net j))
    (input : Fin d → RationalWord) (hp : ∀ i, 0 < value (input i).denominator)
    (past tail : List Cell) {out : LayerResult (net j)}
    (ok : runLayer net (windowRadius r (i+1)) j bias eps true a k len dmax i caches
      ⟨past,wordCells input ++ Cell.endRows :: tail⟩ = some out) :
    let W := net j
    let last := decide (j.val+1=D)
    ∃ (x : Plan) (received : (h : Fin W.headCount) → PEJ3FramedHeadBitTime.Output.Consumed (W.valueDims h))
        (framed : LayerFrames.Tail) (y : Fin d → ℚ),
      readPlan net eps r p den bank j dmax = some x ∧
      (∀ h, LayerOutputResidual.FromHead (W.heads h) (value x.storage) i x.tau.getValue
        ((W.heads h).bounds (windowRadius r (i+1) j)).V input (caches h) (received h) ∧
        (received h).readout = (out.heads h).readout) ∧
      RationalRoot.runTail W bias eps (value x.storage) x.tau last
        (LayerOutputResidual.write W bias input received).tape.input = some framed ∧
      HiddenAt framed.lastNorm.tape.input y ∧ out.hidden = emitHidden y := by
  obtain ⟨x,read,pd,pt,eq⟩ := readPlan_spec net eps r p den bank j a k len dmax i he hr index prec unit
  have ht := congrArg Prod.snd eq
  obtain ⟨rx,tape,heads,tailDone,stored,original⟩ := RationalRoot.from_layer net (windowRadius r (i+1))
    j bias eps true a k len dmax i caches input hp past tail ok x.tau he pd pt ht
  refine ⟨x,rx,tape,_,read,?_,?_,stored,original⟩
  · simpa only [← eq] using heads
  · simpa only [← eq] using tailDone

end CoconutDecember.PEJ5WindowMachineTime.PEAllocation


namespace CoconutDecember.PEJ5WindowMachineTime.GeometricClock

open Turing EntryMachine MachineCost RowPrecisionMachine
open FixedWindow (bootPayload rowLabel exitLabel)
open FeedbackSchedule (markers)
open Function (update)
open PEJ5UnaryPrecision (unaryMachine)
open PEJ3WeightEncode (encode encode_value encode_zero)

/-- The parser in PET2Polytime.Installed jumps directly to the scheduler.
Only the empty index stack (row zero) still has a binary deadline. -/
def dispatch {A L S : Type} (index : Ports A) (first later : Labels L) : Stmt A L S :=
  .peek index (fun v c => (c,v.2))
    (.branch (fun v => v.1.isNone)
      (.load (fun v => (none,v.2)) (.goto (fun _ => first)))
      (.load (fun v => (none,v.2)) (.goto (fun _ => later))))

variable {A L S : Type} [DecidableEq A]

def masked (w : List Bool) (H i : ℕ) (counter : A) (bank : Ports A → List Symbol) :=
  update bank (.inr counter) (markers (remaining w H i))

def starting (w : List Bool) (H i : ℕ) (event counter : A) (caches : List A)
    (bank : Ports A → List Symbol) : Ports A → List Symbol :=
  if i = 0 then tapeContents [] [] (w.map some) (H.bits.map some) (bootPayload event caches)
  else masked w H i counter bank

theorem dispatch_at {β : Type} (slots : Fin 7 ↪ A) (event counter : A) (caches : List A)
    (apart : ∀ j, counter ≠ slots j) (free : bootPayload event caches counter = [])
    (entry next : Labels L) (label : Option Bool ↪ Labels L)
    (reg : Register S ≃ β × Option Bool) (table : Labels L → Stmt A L S)
    (check : table entry = dispatch (.inr (slots 6)) (label none) next)
    (convert : ∀ l, table (label l) = PEJ5InlineBool.liftStmt
      (FeedbackSchedule.deadlinePorts counter) label next reg (unaryMachine.m l))
    (w : List Bool) (H a i q b : ℕ) (v : S) (bank : Ports A → List Symbol)
    (zero : i = 0 → bank = rawBank w event caches)
    (saved : β) (regs : reg (none,v) = (saved,none)) :
    let p := payloadPorts slots
    ∃ t ≤ 1+(H+1)*(2*H.bits.length+2),
      Runs (TM2.step table)
        (readyBank p entry v (starting w H i event counter caches bank) b a i q)
        (readyBank p next v (masked w H i counter bank) b a i q) t := by
  let p := payloadPorts slots
  let src := readyBank p entry v (starting w H i event counter caches bank) b a i q
  have lit : src.stk (.inr (slots 6)) = (encode i).map some :=
    (readyBank_words p entry v _ _ a i q).1
  by_cases pos : i = 0
  · subst i
    obtain rfl := zero rfl
    let more : A → List Symbol := fun k => src.stk (.inr k)
    have avail : more counter = [] := by
      simp [more,src,readyBank,atRow,UnaryProduct.config,StoredFrames.atField,StoredFrames.tapes,
        starting,p,payloadPorts,apart,tapeContents,free]
    have first : Runs (TM2.step table) src
        (config (label none) v [] [] (w.map some) (H.bits.map some) more) 1 := by
      change some (TM2.stepAux (table entry) (none,v) src.stk) = _
      rw [check]
      simp only [dispatch,TM2.stepAux,lit,encode_zero,List.map_nil,List.head?_nil,Option.isNone_none,
        Bool.cond_true,Option.some.injEq]
      unfold config
      congr 1
      funext k
      rcases k with h | y
      · cases h <;> rfl
      · rfl
    obtain ⟨m,hm,run⟩ := FeedbackSchedule.parsed_deadline counter label next reg table convert v saved
      regs w H more avail
    have same : config next v [] [] (w.map some) [] (update more counter (markers H)) =
        readyBank p next v (masked w H 0 counter (rawBank w event caches)) b a 0 q := by
      have rem : remaining w H 0 = H := by unfold remaining windowLength eosRow; omega
      unfold config
      congr 1
      funext k
      rcases k with h | y
      · cases h <;> rfl
      · simp [tapeContents,more,src,readyBank,atRow,UnaryProduct.config,StoredFrames.atField,
          StoredFrames.tapes,starting,masked,rawBank,p,payloadPorts,rem,Function.update_apply]
        by_cases e : y = counter
        · subst y
          simp [apart]
        · simp [e]
    rw [same] at run
    exact ⟨_,Nat.add_le_add_left hm _,thenRun _ first run⟩
  · have nz : encode i ≠ [] := by
      intro h
      have z := encode_value i
      rw [h] at z
      exact pos z.symm
    obtain ⟨x,xs,h⟩ := List.exists_cons_of_ne_nil nz
    refine ⟨1,by omega,?_⟩
    change some (TM2.stepAux (table entry) (none,v) src.stk) = _
    rw [check]
    simp only [dispatch,TM2.stepAux,lit,h,List.map_cons,List.head?_cons,Option.isNone_some,
      Bool.cond_false]
    simp only [src,starting,if_neg pos]
    rfl

theorem dispatch_run {β : Type} (slots : Fin 7 ↪ A) (event counter : A) (caches : List A)
    (apart : ∀ j, counter ≠ slots j) (free : bootPayload event caches counter = [])
    (entry next : Labels L) (label : Option Bool ↪ Labels L)
    (reg : Register S ≃ β × Option Bool) (table : Labels L → Stmt A L S)
    (check : table entry = dispatch (.inr (slots 6)) (label none) next)
    (convert : ∀ l, table (label l) = PEJ5InlineBool.liftStmt
      (FeedbackSchedule.deadlinePorts counter) label next reg (unaryMachine.m l))
    (w : List Bool) (H a i q : ℕ) (v : S) (bank : Ports A → List Symbol)
    (zero : i = 0 → bank = rawBank w event caches)
    (saved : β) (regs : reg (none,v) = (saved,none)) :
    let p := payloadPorts slots
    ∃ t ≤ 1+(H+1)*(2*H.bits.length+2),
      Runs (TM2.step table)
        (readyBank p entry v (starting w H i event counter caches bank) (w.length+i+3) a i q)
        (readyBank p next v (masked w H i counter bank) (w.length+i+3) a i q) t :=
  dispatch_at slots event counter caches apart free entry next label reg table check convert
    w H a i q (w.length+i+3) v bank zero saved regs

theorem ready_agrees (p : Fin 7 ↪ Ports A) (seed entry : Labels L) (s v : S)
    (x y : Ports A → List Symbol) (b a i q : ℕ)
    (eq : atRow p seed s x 0 b a i = atRow p seed v y 0 b a i) :
    readyBank p entry s x b a i q = readyBank p entry v y b a i q := by
  have reg := congrArg (fun z : Config A L S => z.var.2) eq
  have stk := congrArg (fun z : Config A L S => z.stk) eq
  change s = v at reg
  subst s
  change (atRow p entry v x 0 b a i).stk = (atRow p entry v y 0 b a i).stk at stk
  unfold readyBank
  rw [stk]

end CoconutDecember.PEJ5WindowMachineTime.GeometricClock


namespace CoconutDecember.PEJ5WindowMachineTime.GeometricClock

open Turing EntryMachine MachineCost RowPrecisionMachine
open PEJ3WeightEncode (encode)
open FixedWindow (Control rowLabel bootPayload exitLabel)

def overhead (J H q : ℕ) :=
  1+(H+1)*(2*H.bits.length+2) +
    (1+ScaleReady.ticks q+(2*(ScaleReady.budget q 1 1).denominator.length+4)) +
    1 + ((encode q).length+1+(2*J+5))

theorem overhead_le (J H q Q : ℕ) (hj : H+2 ≤ J) (hq : q ≤ Q) :
    overhead J H q ≤ 40 * localWork J Q := by
  let b := bits J Q
  have bitsq : Q+2 ≤ b := by unfold b bits; omega
  have len : (encode q).length ≤ Q+1 := index_width (hq.trans Nat.lt_two_pow_self.le)
  have hsize : H.bits.length ≤ H := by rw [Nat.size_eq_bits_len,Nat.size_le]; exact Nat.lt_two_pow_self
  have den : (ScaleReady.budget q 1 1).denominator.length = 1+q := by
    rw [ScaleReady.budget,NoPEBudgetMachine.dyadicWord,PEJ3FramedHeadBitTime.Precision.shift_length]
    congr 1
    rw [div_one,div_one]
    decide
  have conv : (H+1)*(2*H.bits.length+2) ≤ 2*J^2 := by
    rw [show 2*J^2 = J*(2*J) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  have un : (q+1)*(2*(encode q).length+2) ≤ 2*b^2 := by
    rw [show 2*b^2 = b*(2*b) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  have bj : b^2 ≤ localWork J Q :=
    (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 5)).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < J)).trans (Nat.le_add_right _ _))
  have jj : J^2 ≤ localWork J Q :=
    (Nat.pow_le_pow_right (by omega : 0 < J) (by decide : 2 ≤ 3)).trans
      ((Nat.le_mul_of_pos_right _ (by exact pow_pos (by omega : 0 < b) 4)).trans (Nat.le_add_left _ _))
  have a : J ≤ J^2 := Nat.le_pow (by decide)
  have e : b ≤ b^2 := Nat.le_pow (by decide)
  unfold overhead ScaleReady.ticks
  omega

/-- The exact existential and five conjuncts unfolded by the downstream
RowExecution. PET2Polytime imports this module transitively. Keeping the
interface unbundled here avoids a reverse import. -/
def rows {d D : ℕ} {k : ℕ} {net : Fin D → I4.LayerWeights d}
    {A Caller S : Type} [DecidableEq A] [Fintype A] [Fintype Caller] [Fintype S]
    (cfg : Recognizer net) (slots : Fin 7 ↪ A) (event out : A)
    (first : Installed.PC k Caller) (initial : S) (caches : List A) (order : List (Ports A))
    (ready : Caller) (callerCode : Caller → Stmt A (Control (Installed.PC k Caller)) S)
    (c : ℕ) (w : List Bool) (H : ℕ) : Prop :=
  let p := payloadPorts slots
  let M := FixedWindow.machine event out first initial caches order (Installed.codeAt k p ready callerCode)
  let pc := rowLabel (Installed.control (k := k) (Caller := Caller) 0)
  ∃ (classify : M.Cfg → Phase) (rep : {i : ℕ} → Prefix net i → M.Cfg → Prop) (budget : Counts),
    rep start (atRow p pc initial
      (tapeContents [] [] (w.map some) (H.bits.map some) (bootPayload event caches))
      0 (w.length+3) cfg.a 0) ∧
    (∀ i < windowLength w H, ∀ (prev : Prefix net i) src, rep prev src →
      ∃ (host : S) (ambient : Ports A → List Symbol),
        src = atRow p pc host ambient 0 (w.length+i+3) cfg.a i) ∧
    (∀ i < windowLength w H, ∀ (prev : Prefix net i) (after : Prefix net (i+1))
      (host : S) (ambient : Ports A → List Symbol),
      step cfg w prev = some after →
      rep prev (atRow p pc host ambient 0 (w.length+i+3) cfg.a i) →
      let mid := readyBank p (rowLabel (Installed.resume (k := k) ready)) host ambient
        (w.length+i+3) cfg.a i (J5.rowPrecision cfg.a k w.length (i+1))
      ∃ dst ticks, Runs M.step mid dst ticks ∧ rep after dst ∧
        (tally (phaseAt M.step classify mid) ticks).Fits budget) ∧
    (∀ (result : Prefix net (windowLength w H)) src, rep result src →
      src.l = some (exitLabel result.accepted)) ∧
    budget.total ≤ c * localWork (windowLength w H) (Q cfg w H)

end CoconutDecember.PEJ5WindowMachineTime.GeometricClock


namespace CoconutDecember.PEJ5WindowMachineTime.GeometricClock

open Turing EntryMachine MachineCost RowPrecisionMachine
open FixedWindow (Control rowLabel exitLabel)
open PEJ5UnaryPrecision (unaryMachine)
open PEJ6StandardOnlineTrajectory (standardBaseline)
open PEJ6QuadraticWindowGain (windowRadius)
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode)

variable {d D : ℕ} {k : ℕ} {net : Fin D → I4.LayerWeights d}
    {A Caller S : Type} [DecidableEq A] [Fintype A] [Fintype Caller] [Fintype S]
    (cfg : Recognizer net) (slots : Fin 7 ↪ A) (event out : A)
    (first : Installed.PC k Caller) (initial : S) (caches : List A) (order : List (Ports A))
    (ready : Caller) (callerCode : Caller → Stmt A (Control (Installed.PC k Caller)) S)

local notation "PC" => Installed.PC k Caller
local notation "P" => payloadPorts slots
local notation "Body" => Installed.codeAt k P ready callerCode
local notation "M" => FixedWindow.machine event out first initial caches order Body
local notation "SeedPC" => rowLabel (Installed.control (k := k) (Caller := Caller) 0)
local notation "StartPC" => rowLabel (Installed.resume (k := k) ready)

theorem baseline_nonneg (B : ℚ) (hB : 1 < B) (w : List Bool) (j : Fin D) :
    0 ≤ standardBaseline (standardModel cfg w) B j := by
  unfold standardBaseline
  split
  · exact add_nonneg ((by positivity : (0 : ℚ) ≤ (d : ℚ) + 1).trans
      (I4.normalizedRadius_le_noPERadius _ _))
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB.le))
  · unfold I4.normalizedRadius
    positivity

/-- Binary H is converted on the first visit only. The layer
continuation gets the actual shifted denominator. For each layer the
word plan is derived here from the returned stack contents. -/
theorem supplyRows {β I : Type} (classify : (M).Cfg → Phase)
    (counter : A) (lanes : I ↪ Ports A) (dst : I) (apart : ∀ j, counter ≠ slots j)
    (free : FixedWindow.bootPayload event caches counter = [])
    (pos entry copy replay shift frame drain restore header done gate reject clear add scan rewind :
      Labels (Control PC))
    (label ls : Option Bool ↪ Labels (Control PC)) (reg : Register S ≃ β × Option Bool)
    (save : S → β) (regs : ∀ v, reg (none,v) = (save v,none))
    (check : (M).m StartPC = dispatch (.inr (slots 6)) (label none) pos)
    (convert : ∀ l, (M).m (label l) =
      PEJ5InlineBool.liftStmt (FeedbackSchedule.deadlinePorts counter) label pos reg (unaryMachine.m l))
    (extra : Fin 3 ↪ Ports A) (sep : ∀ i j, P i ≠ extra j)
    (seed : (M).m entry = ScaleReady.seedFixed (extra 0) (extra 1) 1 1 copy)
    (code : ScaleReady.Code P (extra 1) copy replay ls shift frame reg (M).m)
    (pack : ScaleReady.FrameCode (extra 1) (P 2) (extra 2) frame drain restore header done (M).m)
    (hit : S → Bool)
    (gateCode : (M).m gate = FeedbackSchedule.instruction (.inr counter) clear reject exitLabel hit)
    (clearCode : (M).m clear = ClearPrecision.instruction (P 5) clear add)
    (addCode : (M).m add = advanceInstruction (P 1) scan)
    (carryCode : (M).m scan = BinaryRegister.scanInstruction (P 6) (P 2) scan rewind)
    (rewindCode : (M).m rewind = reverseInstruction (P 2) (P 6) rewind SeedPC)
    (B : ℚ) (hB : 1 < B) (geo : cfg.encoding = .geometric B) (he : 0 < cfg.eps) (hk : cfg.k0 = k)
    (Cpos Cquad Clayer : ℕ) (w : List Bool) (H : ℕ)
    (inv : {i : ℕ} → Prefix net i → S → (Ports A → List Symbol) → Prop)
    (apartP : ∀ u j, lanes u ≠ P j) (apartE : ∀ u j, lanes u ≠ extra j)
    (clean : ∀ i < windowLength w H, ∀ (prev : Prefix net i) v bank,
      live w initial event caches inv prev v bank → runPrefix cfg w i = some prev → masked w H i counter bank (extra 1) = [])
    (offsetRun : ∀ i < windowLength w H, ∀ v ambient,
      positionTrace cfg P lanes dst pos entry (M).m Cpos Cquad w H i v ambient)
    (layerRun : ∀ i < windowLength w H, ∀ (prev : Prefix net i) (after : Prefix net (i+1))
        (v : S) bank, live w initial event caches inv prev v bank → runPrefix cfg w i = some prev → step cfg w prev = some after →
      let q := J5.rowPrecision cfg.a k w.length (i+1)
      let mid := readyBank P pos v (masked w H i counter bank) (w.length+i+3) cfg.a i q
      ∀ dest, returned lanes dst (offsetWire cfg w i) mid.stk dest →
      let prepared := ScaleReady.preparedBank extra dest q 1 1
      prepared (lanes dst) = offsetWire cfg w i ++ none :: mid.stk (lanes dst) →
      (∀ j, ∃ x, PEAllocation.readPlan net cfg.eps (standardBaseline (standardModel cfg w) B)
          P (extra 1) prepared j cfg.dmax = some x ∧ 0 < value x.tau.denominator ∧
          0 < x.tau.getValue ∧ (value x.storage,x.tau.getValue) =
            PEJ5FramedRowAndCache.layerPlan net (radii cfg w i) j cfg.eps true cfg.a cfg.k0 w.length cfg.dmax i) →
      ∃ v' bank' m, m ≤ Clayer * localWork (windowLength w H) (Q cfg w H) ∧
        Runs (M).step ⟨some done,(none,v),prepared⟩
          (readyBank P (if eosRow w ≤ i+1 then gate else clear) v'
            (masked w H i counter bank') (w.length+i+3) cfg.a i q) m ∧
        inv after v' bank' ∧ (eosRow w ≤ i+1 → hit v' = after.accepted)) :
    rows cfg slots event out first initial caches order ready callerCode (7*(40+Cpos+Clayer)) w H := by
  let J := windowLength w H
  let Qm := Q cfg w H
  let W := localWork J Qm
  let R := (40+Cpos+Clayer)*W
  let rep : {i : ℕ} → Prefix net i → (M).Cfg → Prop := fun {i} prev src =>
    if i < J then ∃ v bank, live w initial event caches inv prev v bank ∧ runPrefix cfg w i = some prev ∧
      src = atRow P SeedPC v (starting w H i event counter caches bank) 0 (w.length+i+3) cfg.a i
    else src.l = some (exitLabel prev.accepted)
  have hj : H+2 ≤ J := by unfold J windowLength eosRow; omega
  have disjoint (j : Fin 7) : (Sum.inr counter : Ports A) ≠ P j := Sum.inr_injective.ne (apart j)
  refine ⟨classify,rep,precisionBudget R,?_,?_,?_,?_,?_⟩
  · simp only [rep,if_pos (by omega : 0 < J)]
    exact ⟨initial,rawBank w event caches,by simp [live],rfl,rfl⟩
  · intro i hi prev src represented
    change i < J at hi
    simp only [rep,if_pos hi] at represented
    obtain ⟨v,bank,_,_,eq⟩ := represented
    exact ⟨v,_,eq⟩
  · intro i hi prev after host ambient row represented
    change i < J at hi
    simp only [rep,if_pos hi] at represented
    obtain ⟨v,bank,link,reachable,eq⟩ := represented
    let q := J5.rowPrecision cfg.a k w.length (i+1)
    let am := masked w H i counter bank
    let mid := readyBank P pos v am (w.length+i+3) cfg.a i q
    have fresh : mid.stk (extra 1) = [] := by
      have aux (j : Fin 7) := Ne.symm (sep j 1)
      simp [mid,readyBank,atRow,UnaryProduct.config,StoredFrames.atField,StoredFrames.tapes,aux]
      exact clean i hi prev v bank link reachable
    have zero (e : i = 0) : bank = rawBank w event caches := by
      simp only [live,if_pos e] at link
      exact link.2
    obtain ⟨u,uc,init⟩ := dispatch_run slots event counter caches apart free StartPC pos label reg
      (M).m check convert w H cfg.a i q v bank zero (save v) (regs v)
    rw [← ready_agrees P SeedPC StartPC host v _ _ _ _ _ q eq] at init
    obtain ⟨ref,dest,f,ev,positioned,ret,_,cost,_⟩ := offsetRun i hi v am
    rw [← offsetWire_of_evaluate cfg w i ref ev] at ret
    rw [hk] at ret positioned
    change returned lanes dst (offsetWire cfg w i) mid.stk dest at ret
    have fc : f ≤ Cpos * W := by
      apply cost.trans
      apply Nat.mul_le_mul_left
      exact (Nat.le_mul_of_pos_left _ (show 0 < J by omega)).trans (Nat.le_add_right _ _)
    have same := return_bank P lanes dst apartP pos entry v am dest (w.length+i+3) cfg.a i q _ ret
    have vacant : (readyBank P entry v dest (w.length+i+3) cfg.a i q).stk (extra 1) = [] := by
      rw [same]
      exact (ret.2.1 _ (fun u => Ne.symm (apartE u 1))).trans fresh
    obtain ⟨⟨t,tc,shifted⟩,kept,plans⟩ :=
      PEAllocation.readyPlan net cfg.eps (standardBaseline (standardModel cfg w) B)
        P extra sep entry copy replay ls shift frame drain restore header done reg (M).m
        seed code pack v (save v) (reg.symm_apply_eq.mpr (regs v).symm) dest cfg.a k w.length
        cfg.dmax i he (baseline_nonneg cfg B hB w) vacant
    rw [same] at shifted plans kept
    have rad : radii cfg w i = windowRadius (standardBaseline (standardModel cfg w) B) (i+1) := by
      simp [radii,geo,PEJ6StandardOnlineTrajectory.standardRadius]
    obtain ⟨v',bank',g,gc,body,inv',obs⟩ := layerRun i hi prev after v bank link reachable row dest ret
      ((kept _ (apartE dst)).trans ret.1)
      (by rw [hk,rad]; exact plans)
    have gateRun := gate_run P (.inr counter) disjoint (M).m gate clear reject exitLabel hit gateCode
      v' bank' (w.length+i+3) cfg.a i q w H hi
    simp only [decide_eq_true_eq] at gateRun
    have executed := thenRun (M).step (thenRun (M).step (thenRun (M).step
      (thenRun (M).step init positioned) shifted) body) gateRun
    have qbound : q ≤ Qm := by
      unfold q
      rw [← hk]
      exact rowPrecision_le_Q cfg w H hi
    have timing : u+f+t+g+(if eosRow w ≤ i+1 then 1 else 0)+
        ((encode q).length+1+(2*J+5)) ≤ R := by
      have extraTick : (if eosRow w ≤ i+1 then 1 else 0) ≤ 1 := by split <;> decide
      have bnd := overhead_le J H q Qm hj qbound
      unfold overhead at bnd
      change t ≤ 1+ScaleReady.ticks q+(2*(ScaleReady.budget q 1 1).denominator.length+4) at tc
      change g ≤ Clayer*W at gc
      change _ ≤ 40*W at bnd
      unfold R
      rw [add_mul,add_mul]
      omega
    by_cases more : i+1 < J
    · rw [if_pos more] at executed
      obtain ⟨m,mc,advance⟩ := consumeAndAdvance P clear add scan rewind SeedPC (M).m
        clearCode addCode carryCode rewindCode v' (masked w H (i+1) counter bank') w.length cfg.a i q J
        (index_fits_window w H i hi)
      refine ⟨_,_,thenRun (M).step executed advance,?_,RowPrecisionMachine.tally_fits_precisionBudget _ _ _ ((Nat.add_le_add_left mc _).trans timing)⟩
      simp only [rep,if_pos more]
      exact ⟨v',bank',by simpa only [live,Nat.succ_ne_zero,if_false] using inv',by simp [runPrefix,reachable,row],rfl⟩
    · have seen : eosRow w ≤ i+1 := by unfold J windowLength at more; omega
      rw [if_neg more,obs seen] at executed
      refine ⟨_,_,executed,?_,RowPrecisionMachine.tally_fits_precisionBudget _ _ _ ((Nat.le_add_right _ _).trans timing)⟩
      simp only [rep,if_neg more]
      rfl
  · intro result src h
    simpa only [rep,J,lt_self_iff_false,if_false] using h
  · rw [precisionBudget_total,mul_assoc]

end CoconutDecember.PEJ5WindowMachineTime.GeometricClock

namespace CoconutDecember.PEJ5WindowMachineTime.GeometricClock

/-- Width-parametric specialization of the row allowance. This only uses
a supplied linear bound on the measured width, with no change to the
precision scheduler. The second estimate is for the squared allowance. -/
theorem linear_width (J Q A c : ℕ) (hj : 1 ≤ J) (hw : bits J Q ≤ A * J) :
    J * (c * localWork J Q) ≤ (c * (A^5 + A^4)) * J^8 ∧
    (J * (c * localWork J Q))^2 ≤ (c * (A^5 + A^4))^2 * J^16 := by
  have h : J * (c * localWork J Q) ≤ (c * (A^5 + A^4)) * J^8 := by
    calc
      _ ≤ J * (c * (J * (A*J)^5 + J^3 * (A*J)^4)) := by
        unfold localWork
        gcongr
      _ = c * A^5 * J^7 + c * A^4 * J^8 := by ring
      _ ≤ c * A^5 * J^8 + c * A^4 * J^8 := by
        gcongr
        norm_num
      _ = _ := by ring
  refine ⟨h, (Nat.pow_le_pow_left h 2).trans_eq ?_⟩
  ring

end CoconutDecember.PEJ5WindowMachineTime.GeometricClock

namespace CoconutDecember.PEJ5WindowMachineTime.WindowAlphabet

open Turing EntryMachine MachineCost Function

/- A score cell cannot occupy one window symbol: it has seven possible
values. Encode each native letter by zero bits terminated by a one.
Only a fixed, alphabet-dependent number of pushes or pops is unrolled
inside a TM2 statement. Neither the input nor the row determines code size. -/
structure Alphabet (α : Type) where
  size : ℕ
  index : α → Fin size
  letter : Fin size → α
  inverse : ∀ x, letter (index x) = x

def ofEquiv {α : Type} {n : ℕ} (e : α ≃ Fin n) : Alphabet α :=
  ⟨n,e,e.symm,e.symm_apply_apply⟩

open PEJ3ScoreTape (Cell)

def score : Alphabet Cell where
  size := 7
  index
    | .origin => 0
    | .sign false => 1
    | .sign true => 2
    | .bit false => 3
    | .bit true => 4
    | .stop => 5
    | .endRows => 6
  letter := ![.origin, .sign false, .sign true, .bit false, .bit true, .stop, .endRows]
  inverse x := by cases x <;> first | rfl | (rename_i b; cases b <;> rfl)

variable {α A L S : Type}

def token (n : ℕ) : List Symbol := List.replicate n (some false) ++ [some true]

def stack (e : Alphabet α) (xs : List α) : List Symbol :=
  xs.flatMap fun x => token (e.index x).val

theorem stack_length (e : Alphabet α) (xs : List α) :
    (stack e xs).length ≤ e.size * xs.length := by
  induction xs with
  | nil => simp [stack]
  | cons x xs ih =>
    change (token (e.index x).val ++ stack e xs).length ≤ _
    simp only [List.length_cons, Nat.mul_succ, List.length_append, token, List.length_replicate,
      List.length_nil]
    have h := (e.index x).isLt
    omega

def zeros (p : Ports A) (next : Stmt A L S) : ℕ → (S → ℕ) → Stmt A L S
  | 0, _ => next
  | n+1, f => .branch (fun r => f r.2 == 0) next
      (.push p (fun _ => some false) (zeros p next n (fun v => f v - 1)))

def put (p : Ports A) (n : ℕ) (f : S → ℕ) (next : Stmt A L S) : Stmt A L S :=
  .push p (fun _ => some true) (zeros p next n f)

def get (p : Ports A) : ℕ → (Option ℕ → Stmt A L S) → Stmt A L S
  | 0, next => next none
  | n+1, next => .pop p (fun v x => (x,v.2))
      (.branch (fun v => v.1 == some (some true))
        (.load (fun r => (none,r.2)) (next (some 0)))
        (.load (fun r => (none,r.2)) (get p n (fun i => next (i.map Nat.succ)))))

variable [DecidableEq A]

private theorem zeros_aux (p : Ports A) (next : Stmt A L S) (n : ℕ) (f : S → ℕ) (v : S)
    (b : Ports A → List Symbol) (h : f v ≤ n) :
    TM2.stepAux (zeros p next n f) (none,v) b =
      TM2.stepAux next (none,v) (update b p (List.replicate (f v) (some false) ++ b p)) := by
  induction n generalizing f b with
  | zero => simp [zeros,Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    by_cases hv : f v = 0
    · simp [zeros,TM2.stepAux,hv]
    have stop : (f v == 0) = false := by simp [hv]
    simp only [zeros,TM2.stepAux,stop,Bool.cond_false]
    rw [ih _ _ (by omega),update_self,update_idem]
    have split : List.replicate (f v) (some false : Symbol) =
        List.replicate (f v-1) (some false) ++ [some false] := by
      simpa [show f v-1+1=f v by omega] using
        List.replicate_add (f v-1) 1 (some false : Symbol)
    rw [split,List.append_assoc]
    rfl

theorem put_aux (p : Ports A) (next : Stmt A L S) (n : ℕ) (f : S → ℕ) (v : S)
    (b : Ports A → List Symbol) (h : f v ≤ n) :
    TM2.stepAux (put p n f next) (none,v) b =
      TM2.stepAux next (none,v) (update b p (token (f v) ++ b p)) := by
  simp only [put,TM2.stepAux,zeros_aux p next n f v _ h,update_self,update_idem,
    token,List.append_assoc,List.singleton_append]

theorem get_empty (p : Ports A) (next : Option ℕ → Stmt A L S) (n : ℕ) (v : S)
    (b : Ports A → List Symbol) (h : b p = []) :
    TM2.stepAux (get p n next) (none,v) b = TM2.stepAux (next none) (none,v) b := by
  induction n generalizing next with
  | zero => rfl
  | succ n ih =>
    have same : update b p [] = b := by rw [←h,update_eq_self]
    simp only [get,TM2.stepAux,h,List.head?_nil,List.tail_nil,same]
    exact ih (fun i => next (i.map Nat.succ))

theorem get_aux (p : Ports A) (next : Option ℕ → Stmt A L S) (n i : ℕ) (v : S)
    (b : Ports A → List Symbol) (tail : List Symbol) (h : b p = token i ++ tail) (hi : i < n) :
    TM2.stepAux (get p n next) (none,v) b =
      TM2.stepAux (next (some i)) (none,v) (update b p tail) := by
  induction n generalizing next i b with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [get,TM2.stepAux,h]
      rfl
    | succ i =>
      have hc : b p = some false :: (token i ++ tail) := by
        simp [h,token,List.replicate_succ]
      simp only [get,TM2.stepAux,hc,List.head?_cons,List.tail_cons]
      have recEq := ih (fun j => next (j.map Nat.succ)) i (update b p (token i ++ tail))
        (update_self ..) (by omega)
      rw [update_idem] at recEq
      exact recEq

end CoconutDecember.PEJ5WindowMachineTime.WindowAlphabet
namespace CoconutDecember.PEJ5WindowMachineTime.WindowAlphabet

open Turing EntryMachine MachineCost Function

variable {α A L S : Type}

def decode (e : Alphabet α) (i : ℕ) : Option α :=
  if h : i < e.size then some (e.letter ⟨i,h⟩) else none

def readLetter (p : Ports A) (e : Alphabet α) (keep : Bool)
    (next : Option α → Stmt A L S) : Stmt A L S :=
  get p e.size fun n =>
    match n.bind (decode e) with
    | none => next none
    | some x => if keep then put p e.size (fun _ => (e.index x).val) (next (some x))
                else next (some x)

theorem readLetter_aux [DecidableEq A] (p : Ports A) (e : Alphabet α) (keep : Bool)
    (next : Option α → Stmt A L S) (v : S) (b : Ports A → List Symbol) (xs : List α)
    (h : b p = stack e xs) :
    TM2.stepAux (readLetter p e keep next) (none,v) b =
      TM2.stepAux (next xs.head?) (none,v) (if keep then b else update b p (stack e xs.tail)) := by
  unfold readLetter
  cases xs with
  | nil =>
    have same : update b p (stack e []) = b := by rw [←h,update_eq_self]
    rw [get_empty _ _ _ _ _ h]
    cases keep <;> simp only [List.tail_nil,same] <;> rfl
  | cons x xs =>
    have dec : decode e (e.index x).val = some x := by simp [decode,e.inverse]
    rw [get_aux _ _ _ _ _ _ (stack e xs) h (e.index x).isLt]
    simp only [Option.bind_some,dec,List.head?_cons,List.tail_cons]
    cases keep with
    | false => rfl
    | true =>
      simp only [if_true]
      rw [put_aux p _ _ (fun _ : S => (e.index x).val) v _ (e.index x).isLt.le,update_self,update_idem]
      rw [show token (e.index x).val ++ stack e xs = b p from h.symm,update_eq_self]

variable {K Λ σ β : Type} {Γ : K → Type}
    (e : ∀ k, Alphabet (Γ k)) (port : K ↪ Ports A) (pc : Λ ↪ Labels L) (ret : Labels L)
    (reg : S ≃ β × σ)

def compile : TM2.Stmt Γ Λ σ → Stmt A L S
  | .push k f t => put (port k) (e k).size (fun s => ((e k).index (f (reg s).2)).val)
      (compile t)
  | .peek k f t => readLetter (port k) (e k) true fun a =>
      .load (fun s => (none,reg.symm ((reg s.2).1,f (reg s.2).2 a))) (compile t)
  | .pop k f t => readLetter (port k) (e k) false fun a =>
      .load (fun s => (none,reg.symm ((reg s.2).1,f (reg s.2).2 a))) (compile t)
  | .load f t => .load (fun s => (none,reg.symm ((reg s.2).1,f (reg s.2).2))) (compile t)
  | .branch f t u => .branch (fun s => f (reg s.2).2) (compile t) (compile u)
  | .goto f => .goto (fun s => pc (f (reg s.2).2))
  | .halt => .goto (fun _ => ret)

variable (saved : β) (ambient : Ports A → List Symbol)

def Stacks (cs : ∀ k, List (Γ k)) (hs : Ports A → List Symbol) : Prop :=
  (∀ k, hs (port k) = stack (e k) (cs k)) ∧
  ∀ j, (∀ k, port k ≠ j) → hs j = ambient j

def Linked (c : TM2.Cfg Γ Λ σ) (h : Config A L S) : Prop :=
  h.l = some (PEJ5InlineBool.pc pc ret c.l) ∧ h.var = (none,reg.symm (saved,c.var)) ∧
    Stacks e port ambient c.stk h.stk

variable [DecidableEq A] [DecidableEq K]

private theorem write {cs hs} (h : Stacks e port ambient cs hs) (k : K) (xs : List (Γ k)) :
    Stacks e port ambient (update cs k xs) (update hs (port k) (stack (e k) xs)) := by
  constructor
  · intro j
    by_cases eq : j = k
    · subst j; simp
    · rw [update_of_ne (port.injective.ne eq),update_of_ne eq]
      exact h.1 j
  · intro j hj
    rw [update_of_ne (Ne.symm (hj k))]
    exact h.2 j hj

theorem compile_aux (t : TM2.Stmt Γ Λ σ) (v : σ) (cs : ∀ k, List (Γ k))
    (hs : Ports A → List Symbol) (h : Stacks e port ambient cs hs) :
    Linked e port pc ret reg saved ambient (TM2.stepAux t v cs)
      (TM2.stepAux (compile e port pc ret reg t) (none,reg.symm (saved,v)) hs) := by
  induction t generalizing v cs hs with
  | push k f t ih =>
    rw [compile,put_aux (port k) _ _ (fun s => ((e k).index (f (reg s).2)).val) (reg.symm (saved,v)) _ (Fin.isLt _).le]
    simp only [TM2.stepAux,Equiv.apply_symm_apply,h.1 k]
    exact ih _ _ _ (write e port ambient h k (f v :: cs k))
  | peek k f t ih =>
    rw [compile,readLetter_aux _ _ _ _ _ _ _ (h.1 k)]
    simp only [TM2.stepAux,Equiv.apply_symm_apply,if_true]
    exact ih _ _ _ h
  | pop k f t ih =>
    rw [compile,readLetter_aux _ _ _ _ _ _ _ (h.1 k)]
    simp only [TM2.stepAux,Equiv.apply_symm_apply,Bool.false_eq_true,if_false]
    exact ih _ _ _ (write e port ambient h k (cs k).tail)
  | load f t ih =>
    simp only [compile,TM2.stepAux,Equiv.apply_symm_apply]
    exact ih _ _ _ h
  | branch f t u it iu =>
    cases test : f v <;> simp only [compile,TM2.stepAux,Equiv.apply_symm_apply,test,
      Bool.cond_true,Bool.cond_false]
    · exact iu _ _ _ h
    · exact it _ _ _ h
  | goto f => exact ⟨by simp [compile,TM2.stepAux,PEJ5InlineBool.pc],rfl,h⟩
  | halt => exact ⟨rfl,rfl,h⟩

end CoconutDecember.PEJ5WindowMachineTime.WindowAlphabet
namespace CoconutDecember.PEJ5WindowMachineTime.WindowAlphabet

open Turing EntryMachine MachineCost

/-- Inline finite-alphabet segments in the very table of the window host.
A child halt reaches the caller's return label. Other ports and saved
registers survive the whole run. The cost unit is a TM2 jump. -/
theorem run {A L S β : Type} [DecidableEq A] (child : FinTM2)
    (e : ∀ k, Alphabet (child.Γ k)) (port : child.K ↪ Ports A) (pc : child.Λ ↪ Labels L)
    (ret : Labels L) (reg : S ≃ β × child.σ) (saved : β) (ambient : Ports A → List Symbol)
    (host : Labels L → Stmt A L S)
    (code : ∀ l, host (pc l) = compile e port pc ret reg (child.m l))
    {x z : child.Cfg} {y : Config A L S} {n : ℕ}
    (start : Linked e port pc ret reg saved ambient x y) (trace : Runs child.step x z n) :
    ∃ dst, Runs (TM2.step host) y dst n ∧ Linked e port pc ret reg saved ambient z dst := by
  unfold Runs at trace ⊢
  induction n generalizing z with
  | zero =>
    cases Option.some.inj trace
    exact ⟨y,rfl,start⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at trace
    cases past : (fun a : Option child.Cfg => a.bind child.step)^[n] (some x) with
    | none => rw [past] at trace; cases trace
    | some p =>
      rw [past] at trace
      obtain ⟨⟨lbl,r,b⟩,done,link⟩ := ih past
      obtain ⟨l,v,cs⟩ := p
      cases l with
      | none => cases trace
      | some l =>
        change some (TM2.stepAux (child.m l) v cs) = some z at trace
        cases Option.some.inj trace
        obtain ⟨hl,hr,hb⟩ := link
        change lbl = some (pc l) at hl
        change r = (none,reg.symm (saved,v)) at hr
        subst lbl
        subst r
        refine ⟨_,?_,compile_aux e port pc ret reg saved ambient (child.m l) v cs b hb⟩
        rw [Function.iterate_succ_apply',done]
        change some (TM2.stepAux (host (pc l)) _ b) = _
        rw [code]

end CoconutDecember.PEJ5WindowMachineTime.WindowAlphabet
namespace CoconutDecember.PEJ5WindowMachineTime.WindowAlphabet

open Turing EntryMachine MachineCost
open PEJ3FramedHeadBitTime PEJ3FixedTape.RewindTM
open PEJ3ScoreTape (Cursor)
open PEJ3SourceLayoutCost (rewindToFront)

/-- Run the physical output rewind on the window table from the actual
last lane of TapeHead.Physical. The parked cursor and all unrelated host
ports are carried by the configurations and Linked, respectively. This
accounts only for the return rewind, not for the head producing the tape. -/
theorem rewind_output {A L S β γ : Type} [DecidableEq A] {child : FinTM2}
    (e : ∀ k, Alphabet (child.Γ k)) (port : child.K ↪ Ports A) (pc : child.Λ ↪ Labels L)
    (ret : Labels L) (reg : S ≃ β × child.σ) (saved : β) (ambient : Ports A → List Symbol)
    (host : Labels L → Stmt A L S)
    (code : ∀ l, host (pc l) = compile e port pc ret reg (child.m l))
    (h : PEJ3FixedTape.RewindTM.Host child γ) (extra : PETagFrames.StackMap child)
    (kept : γ) (side : Side) (parked : Cursor)
    {n k d : ℕ} {caps : TapeHead.Limits}
    {cache nums factors scaleNum controls output : Cursor}
    {work : TapeHead.Physical.Workspace} {out : TapeHead.Physical.Result d}
    (ok : TapeHead.Physical.run n k d caps cache nums factors scaleNum controls output work = some out)
    {src : Config A L S} (start : Linked e port pc ret reg saved ambient
      (cfg h extra kept side false out.tail.lanes.output parked) src) :
    let lane := out.tail.lanes
    let front := (rewindToFront lane.output).1
    (∃ dst, MachineCost.Runs (TM2.step host) src dst (lane.consumed.rewindMoves+1) ∧
      Linked e port pc ret reg saved ambient (cfg h extra kept side true front parked) dst) ∧
    Output.readFrame d front = some lane.consumed.frame := by
  obtain ⟨trace,frame⟩ := output_consume_rewind h extra kept side _ parked
    (TapeHead.Physical.consumed_of_run ok)
  exact ⟨run child e port pc ret reg saved ambient host code start trace,frame⟩

end CoconutDecember.PEJ5WindowMachineTime.WindowAlphabet

namespace CoconutDecember.PEJ5WindowMachineTime.PhysicalLayer

open I4 I10 J3
open PEJ3FramedHeadBitTime
open PEJ3FramedHeadBitTime.TapeHead.Physical
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3ScoreTape (Cell)
open PEJ3WeightEncode (encode)
open PEJ3BitSubtract (value)
open PEJ3PhysicalHorner.Product (Banks)
open PEJ3FixedStack.Physical (Represents)
open PEJ5FramedRowAndCache (HiddenAt)

/-- The packet contains input data, workspace and local limits only.
The two precisions are selected by the physical execution. -/
structure Job (n k d : ℕ) where
  input : FramedInput n k d
  range : RationalWord
  past : List Cell
  tail : List Cell
  outputTail : List Cell
  caps : TapeHead.Limits
  work : Workspace

variable {n k d : ℕ}

def runHead (j : Job n k d) (t : RationalWord) :=
  let f := j.input
  let controls := SharedHead.precisionControls (encode (n+1)) (encode d)
    t.numerator.2 t.denominator j.range j.past j.tail
  TapeHead.Physical.run n k d j.caps f.cacheEnd f.nums f.factors f.scaleCursor
    controls ⟨[],j.outputTail⟩ j.work

/-- Explicit frame and fuel requirements of the physical head theorem. -/
def resources (j : Job n k d) (t : RationalWord) : Prop :=
  ∃ (p : SharedHead.PrecisionLayout) (l : ContinuationLayout) (banks unused : Banks)
      (P W M U L degreeWidth : ℕ),
    j.work.head.query.head.head.precision = p.framed banks ∧
    (∀ i, Represents (banks.read i) []) ∧
    PrecisionBudget (n+1) d j.caps.query.head.head.head t.numerator.2 t.denominator j.range p P ∧
    ScoreBudget j.input j.work.head.query j.caps.query W M U ∧
    (∀ first, l.Fits j.work first unused) ∧
    ContinuationBudget j.input j.work j.caps (exponentialBits (n+1) t.getValue j.range.getValue)
      L degreeWidth

/-- The caller supplies the J.5 append and J.4 scale for this packet.
No head readout is supplied. -/
def sources (j : Job n k d) (s : ℕ) (t : RationalWord) (old : Fin n → KV k d)
    (fresh : KV k d) (birth : Fin n → ℕ) : Prop :=
  let f := j.input
  f.stored = writeCache s old fresh ∧ f.birth = PEJ3BornWords.writeBirths s birth ∧
    f.scale = headScale k (scoreTolerance t.getValue j.range.getValue) (dotBound f.query f.stored)

theorem head (j : Job n k d) (s : ℕ) (t : RationalWord) (ht : 0 < t.getValue)
    (old : Fin n → KV k d) (fresh : KV k d) (birth : Fin n → ℕ)
    (src : sources j s t old fresh birth) (space : resources j t) :
    ∃ out, runHead j t = some out ∧
      out.tail.lanes.schedule.state.cache = j.input.cacheFront ∧
      Output.consumeFromEnd d out.tail.lanes.output = some out.tail.lanes.consumed ∧
      (j.input.stored,out.tail.lanes.consumed.readout) =
        certifiedHeadStep s t.getValue j.range.getValue j.input.query old fresh := by
  obtain ⟨p,l,banks,unused,P,W,M,U,L,D,hp,hb,hprec,hscore,layout,budget⟩ := space
  have pos : (⟨(false,t.numerator.2),t.denominator⟩ : RationalWord).getValue = t.getValue :=
    (LayerFrames.absoluteWord_value t).trans (abs_of_pos ht)
  have ready := TapeHead.Physical.run_framed j.input j.caps t.numerator.2 t.denominator
    j.range j.past j.tail j.outputTail j.work p l banks unused P W M U L D hp hb hprec hscore layout
  dsimp only at ready
  rw [pos] at ready
  obtain ⟨out,ok,_,_,_,_,_,restored,readout⟩ := ready budget
  exact ⟨out,ok,restored,consumed_of_run ok,readoutPair_eq_certifiedHeadStep j.input s _ _ old fresh
    birth out.tail readout src.1 src.2.1 src.2.2⟩

/-- All heterogeneous head outputs are consumed directly, with the same
row tolerance for the two normalizations. There is no separate runLayer
success assumption or host recomputation of a readout. -/
theorem tail (W : LayerWeights d) (bias : LayerBiases W) (eps : ℚ) (he : 0 < eps)
    (s : ℕ) (t : RationalWord) (pt : 0 < value t.denominator) (ht : 0 < t.getValue) (last : Bool)
    (hidden : Fin d → RationalWord) (hp : ∀ i, 0 < value (hidden i).denominator)
    (jobs : (h : Fin W.headCount) → Job n (W.heads h).qkDim (W.valueDims h))
    (old : (h : Fin W.headCount) → Fin n → KV (W.heads h).qkDim (W.valueDims h))
    (fresh : (h : Fin W.headCount) → KV (W.heads h).qkDim (W.valueDims h))
    (birth : Fin n → ℕ)
    (src : ∀ h, sources (jobs h) s t (old h) (fresh h) birth)
    (space : ∀ h, resources (jobs h) t) :
    let ref := fun h => certifiedHeadStep s t.getValue (jobs h).range.getValue
      (jobs h).input.query (old h) (fresh h)
    ∃ (outputs : (h : Fin W.headCount) → TapeHead.Physical.Result (W.valueDims h))
        (framed : LayerFrames.Tail),
      (∀ h, runHead (jobs h) t = some (outputs h) ∧
        (outputs h).tail.lanes.schedule.state.cache = (jobs h).input.cacheFront ∧
        Output.consumeFromEnd (W.valueDims h) (outputs h).tail.lanes.output =
          some (outputs h).tail.lanes.consumed ∧
        ((jobs h).input.stored,(outputs h).tail.lanes.consumed.readout) = ref h) ∧
      RationalRoot.runTail W bias eps s t last (LayerOutputResidual.write W bias hidden
        (fun h => (outputs h).tail.lanes.consumed)).tape.input = some framed ∧
      HiddenAt framed.lastNorm.tape.input
        (rationalLayerTail W bias eps (s,t.getValue) last
          ((fun i => (hidden i).getValue) +
           rationalAffine W.WO bias.bO (concatHeads W.valueDims (fun h => (ref h).2)))) := by
  intro ref
  have runs := fun h => head (jobs h) s t ht (old h) (fresh h) birth (src h) (space h)
  choose outputs proofs using runs
  let received := fun h => (outputs h).tail.lanes.consumed
  have read : (fun h => (received h).readout) = (fun h => (ref h).2) :=
    funext fun h => congrArg Prod.snd (proofs h).2.2.2
  obtain ⟨framed,ok,stored⟩ := RationalRoot.tail_spec W bias eps s t last he pt ht
    (LayerOutputResidual.write_spec W bias hidden hp received).1
  unfold LayerOutputResidual.residual at stored
  rw [read] at stored
  exact ⟨outputs,framed,proofs,ok,stored⟩

end CoconutDecember.PEJ5WindowMachineTime.PhysicalLayer

namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145

open GeometricClock

/-- Equation (2.6). The exponent applies only to the prompt length.
The position argument is one-based. -/
def exponent : PositionalEncoding → ℕ
  | .geometric _ => 1
  | .none => 8

def base (mode : PositionalEncoding) (w : List Bool) := (eosRow w) ^ exponent mode
def radius (mode : PositionalEncoding) (w : List Bool) (H : ℕ) := base mode w + H
def precision (mode : PositionalEncoding) (w : List Bool) (a i : ℕ) := a * (base mode w + i)
/-- Used only as the coefficient input of the linear arithmetic routines.
The token stream, EOS and the window length continue to use w. -/
def lengthArg (mode : PositionalEncoding) (w : List Bool) := base mode w - 2

variable (mode : PositionalEncoding) (w : List Bool)

theorem base_ge : eosRow w ≤ base mode w := by
  exact Nat.le_pow (by cases mode <;> simp [exponent] : 0 < exponent mode)

theorem length_eq : lengthArg mode w + 2 = base mode w := by
  have h := base_ge mode w
  unfold lengthArg
  unfold eosRow at h
  omega

@[simp] theorem geom_length (B : ℚ) : lengthArg (.geometric B) w = w.length := by
  simp [lengthArg,base,exponent,eosRow]

theorem base_precision (a i : ℕ) :
    J5.rowPrecision a 1 (lengthArg mode w) i = precision mode w a i := by
  unfold J5.rowPrecision precision
  rw [pow_one,← length_eq mode w]
  congr 1
  omega

theorem geom_precision (B : ℚ) (a i : ℕ) :
    J5.rowPrecision a 1 w.length i = precision (.geometric B) w a i := by
  simpa only [geom_length] using base_precision (.geometric B) w a i

theorem nope_precision (a i : ℕ) :
    J5.rowPrecision a 1 (lengthArg .none w) i = a * ((w.length+2)^8+i) :=
  base_precision .none w a i

def peak (a H : ℕ) := precision mode w a (windowLength w H)

theorem peak_sup (a H : ℕ) :
    (Finset.range (windowLength w H)).sup (fun i => precision mode w a (i+1)) = peak mode w a H := by
  have pos : 0 < windowLength w H := by unfold windowLength eosRow; omega
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Finset.mem_range.mp hi) _)
  · have m := Finset.le_sup (f := fun i => precision mode w a (i+1))
      (Finset.mem_range.mpr (show windowLength w H - 1 < windowLength w H by omega))
    rwa [Nat.sub_add_cancel pos] at m

theorem span (H : ℕ) : windowLength w H ≤ radius mode w H :=
  Nat.add_le_add_right (base_ge mode w) H

theorem width_bound (a H : ℕ) :
    bits (windowLength w H) (peak mode w a H) ≤ (2*a+2) * radius mode w H := by
  let J := windowLength w H
  let R := radius mode w H
  have hj : 2 ≤ J := by unfold J windowLength eosRow; omega
  have hr : J ≤ R := span mode w H
  have hc : Nat.clog 2 (J+1) ≤ J :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self
  have hp : peak mode w a H ≤ 2*a*R := by
    rw [mul_comm 2 a,mul_assoc]
    change a * (base mode w + J) ≤ a * (2*R)
    have h : base mode w ≤ R := Nat.le_add_right _ _
    exact Nat.mul_le_mul_left _ (by omega)
  change 2 + peak mode w a H + Nat.clog 2 (J+1) ≤ (2*a+2)*R
  rw [add_mul]
  omega

theorem total_eighth (a H c : ℕ) :
    let J := windowLength w H
    let R := radius mode w H
    let Q := peak mode w a H
    let A := 2*a+2
    J * (c * localWork J Q) ≤ c * (A^5 + A^4) * R^8 := by
  intro J R Q A
  have jr : J ≤ R := span mode w H
  have one : 1 ≤ R := by
    have : 2 ≤ J := by unfold J windowLength eosRow; omega
    omega
  have hw : bits J Q ≤ A*R := width_bound mode w a H
  calc
    _ ≤ R * (c * (R*(A*R)^5 + R^3*(A*R)^4)) := by unfold localWork; gcongr
    _ = c*A^5*R^7 + c*A^4*R^8 := by ring
    _ ≤ c*A^5*R^8 + c*A^4*R^8 := by gcongr; norm_num
    _ = _ := by ring

#guard precision (.geometric 2) [] 3 1 == 9
#guard precision .none [] 3 1 == 771
#guard precision .none [false,true] 2 5 == 131082

end CoconutDecember.PEJ5WindowMachineTime.Schedule145

namespace CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine

open Turing TM2 MachineCost EntryMachine
open FeedbackSchedule (markers)
open Function (update)

variable {A L S : Type}

def startBase (p : Fin 7 ↪ Ports A) (next : Labels L) : EntryMachine.Stmt A L S :=
  .pop (p 1) (fun s _ => s) (startPrecision (p 0) next)

def bootTicks (N r : ℕ) := 1 + powerTicks N r + (N+1) + (N^r+1) + 1

theorem bootTicks_le (N r X : ℕ) (hN : 1 ≤ N) (hr : r ≤ 8)
    (lo : N ≤ X) (hp : N^r ≤ X) : bootTicks N r ≤ 70*X^2 := by
  have h := powerTicks_le (Nat.le_refl N) hN r
  have a : r*(N^r*(3*N+3)+2) ≤ 8*(X*(3*X+3)+2) :=
    Nat.mul_le_mul hr (Nat.add_le_add_right (Nat.mul_le_mul hp (by omega)) 2)
  have x : X ≤ X^2 := Nat.le_pow (by decide)
  rw [show 8*(X*(3*X+3)+2) = 24*X^2+24*X+16 by ring] at a
  unfold bootTicks
  omega

/-- From the parser's N+1 markers, seed the factor with one, multiply by
N exactly r times, erase N and rotate the product onto the persistent
stack. This runs once, before any row, and leaves the input intact. -/
theorem powerBoot [DecidableEq A] (p : Fin 7 ↪ Ports A)
    (r : ℕ) (entry rot add done : Labels L) (lab : ℕ → MulPC → Labels L)
    (T : Labels L → EntryMachine.Stmt A L S)
    (init : T entry = startBase p (lab 0 .outer))
    (powers : ∀ j < r, ∀ pc, T (lab j pc) = mulInstruction (ordinaryPorts p) (lab j) (lab (j+1) .outer) pc)
    (zero : T (lab r .outer) = ClearPrecision.instruction (p 1) (lab r .outer) rot)
    (rev : T rot = reverseInstruction (p 0) (p 1) rot add)
    (bump : T add = advanceInstruction (p 1) done)
    (v : S) (bank : Ports A → List Symbol) (N a i : ℕ) :
    Runs (TM2.step T) (atRow p entry v bank 0 (N+1) a i)
      (atRow p done v bank 0 (N^r+1) a i) (bootTicks N r) := by
  have seed : Runs (TM2.step T) (atRow p entry v bank 0 (N+1) a i)
      (atRow p (lab 0 .outer) v bank 1 N a i) 1 := by
    simp only [Runs, Function.iterate_one, Option.bind_some, TM2.step, atRow, UnaryProduct.config,
      StoredFrames.atField, StoredFrames.tapes, init, startBase, startPrecision, pushMarks, stepAux]
    apply congrArg some
    congr 1
    funext k
    by_cases x : k = p 0 <;> by_cases y : k = p 1 <;>
      simp_all [Function.update_apply, markers,List.replicate_succ]
  let raw := update (update (update bank (p 4) (markers a)) (p 5) []) (p 6)
    ((PEJ3WeightEncode.encode i).map some)
  have power := powerRuns (ordinaryPorts p) lab T v raw N r powers
  change Runs (TM2.step T) (atRow p (lab 0 .outer) v bank 1 N a i)
    (atRow p (lab r .outer) v bank (N^r) N a i) _ at power
  let b := (atRow p (lab r .outer) v bank (N^r) N a i).stk
  have len : (b (p 1)).length = N := by
    simp [b,atRow,UnaryProduct.config,StoredFrames.atField,StoredFrames.tapes,markers]
  have erase : update b (p 1) [] = (atRow p rot v bank (N^r) 0 a i).stk := by
    unfold b atRow UnaryProduct.config StoredFrames.atField StoredFrames.tapes
    funext k
    by_cases x : k = p 1 <;> simp [Function.update_apply,x,markers]
  have clear := ClearPrecision.clear_exact (p 1) (lab r .outer) rot T zero v b
  rw [len,erase] at clear
  let blank := (atRow p entry v bank 0 0 a i).stk
  have layout (q : Labels L) (f n : ℕ) :
      transferConfig (p 0) (p 1) q v blank (markers f) (markers n) = atRow p q v bank f n a i := by
    unfold blank transferConfig transferStacks atRow UnaryProduct.config StoredFrames.atField StoredFrames.tapes
    congr 1
    funext k
    by_cases h0 : k = p 0 <;> by_cases h1 : k = p 1 <;>
      simp [Function.update_apply,h0,h1]
  have flip := reverseRuns T (p 0) (p 1) rot add (p.injective.ne (by decide)) rev v blank
    (markers (N^r)) (markers 0)
  have flipRun : Runs (TM2.step T) (atRow p rot v bank (N^r) 0 a i)
      (atRow p add v bank 0 (N^r) a i) (N^r+1) := by
    rw [← layout rot, ← layout add]
    simpa [markers] using flip
  have inc : Runs (TM2.step T) (atRow p add v bank 0 (N^r) a i)
      (atRow p done v bank 0 (N^r+1) a i) 1 := by
    simp only [Runs,Function.iterate_one,Option.bind_some,TM2.step,atRow,UnaryProduct.config,
      StoredFrames.atField,StoredFrames.tapes,bump,advanceInstruction,pushMarks,stepAux]
    apply congrArg some
    congr 1
    funext k
    by_cases x : k = p 1 <;> simp [Function.update_apply,x,markers,List.replicate_succ]
  exact thenRun _ (thenRun _ (thenRun _ (thenRun _ seed power) clear) flipRun) inc

end CoconutDecember.PEJ5WindowMachineTime.RowPrecisionMachine
namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145

open Turing EntryMachine RowPrecisionMachine MachineCost
open FixedWindow (Control rowLabel exitLabel bootPayload inputTicks)
open FeedbackSchedule (markers)

namespace Driver

/-- Control for the parser return, the fixed eight multiplications on
NoPE, and the common linear scheduler. U is the row program's label type. -/
abbrev Caller (U : Type) := Fin 6 ⊕ ((Fin 9 × MulPC) ⊕ U)
abbrev PC (U : Type) := Installed.PC 1 (Caller U)
abbrev Addr (U : Type) := Labels (Control (PC U))
abbrev Code (A U S : Type) := Stmt A (Control (PC U)) S

variable {A U S : Type}

def boot (j : Fin 6) : PC U := Installed.resume (.inl j)
def stage (j : ℕ) (x : MulPC) : PC U :=
  Installed.resume (.inr (.inl (⟨min j 8,by omega⟩,x)))
def here (u : U) : Caller U := .inr (.inr u)
def reach (u : U) : Addr U := rowLabel (Installed.resume (here u))
def seed : PC U := Installed.control 0
def loaded : PositionalEncoding → PC U
  | .geometric _ => seed
  | .none => boot 3

def instructions (mode : PositionalEncoding) (a : ℕ) (slots : Fin 7 ↪ A)
    (tail : U → Code A U S) : Caller U → Code A U S
  | .inl 0 => reverseInstruction (.inl .word) (.inl .temporary) (rowLabel (boot 0)) (rowLabel (boot 1))
  | .inl 1 => LengthMachine.restoreCount (.inl .word) (.inl .temporary) (.inr (slots 1))
      (rowLabel (boot 1)) (rowLabel (boot 2))
  | .inl 2 => setupInstruction (.inr (slots 1)) (.inr (slots 4)) a (rowLabel (loaded mode))
  | .inl 3 => startBase (payloadPorts slots) (rowLabel (stage 0 .outer))
  | .inl 4 => reverseInstruction (.inr (slots 0)) (.inr (slots 1)) (rowLabel (boot 4)) (rowLabel (boot 5))
  | .inl 5 => advanceInstruction (.inr (slots 1)) (rowLabel seed)
  | .inr (.inl (j,x)) =>
    if j.val < 8 then mulInstruction (ordinaryPorts (payloadPorts slots))
      (fun l => rowLabel (stage j.val l)) (rowLabel (stage (j.val+1) .outer)) x
    else ClearPrecision.instruction (.inr (slots 1)) (rowLabel (stage 8 .outer)) (rowLabel (boot 4))
  | .inr (.inr u) => tail u

def extraTicks (mode : PositionalEncoding) (w : List Bool) :=
  match mode with
  | .geometric _ => 0
  | .none => bootTicks (eosRow w) 8

def seedBank (w : List Bool) (H : ℕ) (event : A) (caches : List A) [DecidableEq A] :=
  tapeContents [] [] (w.map some) (H.bits.map some) (bootPayload event caches)

variable [DecidableEq A] [Fintype A] [Fintype U] [Fintype S]
    (mode : PositionalEncoding) (a : ℕ) (slots : Fin 7 ↪ A)
    (event out : A) (initial : S) (caches : List A) (order : List (Ports A))
    (ready : U) (tail : U → Code A U S)

local notation "P" => payloadPorts slots
local notation "Table" => instructions mode a slots tail
local notation "Body" => Installed.codeAt 1 P (here ready) Table
local notation "M" => FixedWindow.machine event out (boot 0) initial caches order Body

theorem row_code (u : U) : (M).m (reach u) = tail u := rfl

/-- Both modes start at the raw binary input. NoPE raises N itself,
before the current row is added, without materializing extra tokens. -/
theorem enter (free : ∀ j, bootPayload event caches (slots j) = []) (w : List Bool) (H : ℕ) :
    Runs (M).step (initList M (windowInput w H))
      (atRow P (rowLabel seed) initial (seedBank w H event caches) 0 (base mode w + 1) a 0)
      (inputTicks w H + 2*w.length + 3 + extraTicks mode w) := by
  have h := windowMachine_first_atRow event out (boot 0) initial caches order Body
    slots (boot 1) (boot 2) (loaded mode) a free rfl rfl rfl w H
  cases mode with
  | geometric B =>
    simpa only [base,exponent,pow_one,eosRow,show w.length+2+1 = w.length+3 by omega,
      extraTicks,Nat.add_zero,loaded,seedBank] using h
  | none =>
    let m := FixedWindow.machine event out (boot 0) initial caches order
      (Installed.codeAt 1 P (here ready) (instructions .none a slots tail))
    have mul (j : ℕ) (hj : j < 8) (x : MulPC) :
        m.m (rowLabel (stage j x)) =
        mulInstruction (ordinaryPorts P) (fun l => rowLabel (stage j l)) (rowLabel (stage (j+1) .outer)) x := by
      change instructions .none a slots tail (.inr (.inl (⟨min j 8,by omega⟩,x))) = _
      simp only [instructions,Nat.min_eq_left hj.le,if_pos hj]
    exact thenRun _ h (powerBoot P 8 (rowLabel (boot 3)) (rowLabel (boot 4))
      (rowLabel (boot 5)) (rowLabel seed) (fun j l => rowLabel (stage j l)) m.m
      rfl mul rfl rfl rfl initial (seedBank w H event caches) (eosRow w) a 0)

theorem precision_run (w : List Bool) (H i : ℕ) (hi : i < windowLength w H)
    (ha : 1 ≤ a) (v : S) (bank : Ports A → List Symbol) :
    let b := base mode w + (i+1)
    let q := precision mode w a (i+1)
    ∃ t ≤ 9 + 14 * peak mode w a H,
      Runs (M).step (atRow P (rowLabel seed) v bank 0 b a i)
        (readyBank P (reach ready) v bank b a i q) t := by
  intro b q
  obtain ⟨t,bound,run⟩ := Installed.fixedWindow_execute 1 P (here ready) Table
    event out (boot 0) initial caches order v bank b a i
  rw [pow_one] at bound run
  have eq : 1 + powerTicks b 1 + mulTicks b a + (5 * (a*b)+1) = 9 + 6*b + 8*(a*b) := by
    simp only [powerTicks,pow_zero,mulTicks]
    ring
  rw [eq] at bound
  have hb : b ≤ a*b := Nat.le_mul_of_pos_left _ ha
  have big : a*b ≤ peak mode w a H := Nat.mul_le_mul_left _ (Nat.add_le_add_left hi _)
  exact ⟨t,by omega,run⟩

theorem first_ready (free : ∀ j, bootPayload event caches (slots j) = []) (ha : 1 ≤ a)
    (w : List Bool) (H : ℕ) :
    ∃ t ≤ inputTicks w H + 2*w.length + 3 + extraTicks mode w + (9 + 14 * peak mode w a H),
      Runs (M).step (initList M (windowInput w H))
        (readyBank P (reach ready) initial (seedBank w H event caches)
          (base mode w + 1) a 0 (precision mode w a 1)) t := by
  have h := enter mode a slots event out initial caches order ready tail free w H
  obtain ⟨t,cap,run⟩ := precision_run mode a slots event out initial caches order ready tail
    w H 0 (by unfold windowLength eosRow; omega) ha initial (seedBank w H event caches)
  exact ⟨_,Nat.add_le_add_left cap _,thenRun _ h run⟩

end Driver
end CoconutDecember.PEJ5WindowMachineTime.Schedule145
namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145.Driver
open Turing RowPrecisionMachine EntryMachine FixedWindow FeedbackSchedule
open PEJ3WeightEncode (encode)

private def inspect (mode : PositionalEncoding) (w : List Bool) (H a : ℕ) : Bool := Id.run do
  let slots : Fin 7 ↪ Fin 10 := ⟨fun j => j.castLE (by decide), fun _ _ h => Fin.ext (congrArg (fun j : Fin 10 => j.val) h)⟩
  let code := instructions mode a slots (fun _ : Unit => (.halt : Code (Fin 10) Unit Bool))
  let m := FixedWindow.machine 7 9 (boot 0) true [8] [] (Installed.codeAt 1 (payloadPorts slots) (here ()) code)
  let init : Config (Fin 10) (Control (PC Unit)) Bool := initList m (windowInput w H)
  let tick := fun c : Option (Config (Fin 10) (Control (PC Unit)) Bool) => c.bind m.step
  let t := inputTicks w H + 2*w.length + 3 + extraTicks mode w
  let some s := tick^[t] (some init) | return false
  if s.l != some (rowLabel seed) || s.stk (.inr 1) != markers (base mode w+1) then return false
  let mut state := s
  for _ in [:9+14*(precision mode w a 1)+1] do
    if state.l == some (reach ()) then
      return state.stk (.inr 5) == (encode (precision mode w a 1)).map some &&
        state.stk (.inr 6) == [] && state.stk (.inr 8) == [none] &&
        state.stk (.inl .word) == w.map some && state.stk (.inl .deadline) == H.bits.map some
    let some next := tick (some state) | return false
    state := next
  return false

#guard inspect (.geometric (3/2)) [] 0 1
#guard inspect (.geometric 2) [false,true,false] 13 2
#guard inspect .none [] 0 1

end CoconutDecember.PEJ5WindowMachineTime.Schedule145.Driver

namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d} (cfg : Recognizer net) (w : List Bool)

local notation "n₀" => lengthArg cfg.encoding w

/-- Only the precision length is translated. In particular input events
and observation times are indexed by the real prompt, also on NoPE. -/
def framed := PEJ5FramedOnlineEvaluator.runOnline net (radii cfg w) cfg.bias cfg.eps (position cfg w)
  cfg.a 1 n₀ cfg.dmax cfg.embedding (events w)

def reference := PEJ5KVOnline.runOnline net (radii cfg w) cfg.bias cfg.eps (position cfg w).pe
  cfg.a 1 n₀ cfg.dmax
  (PEJ5FramedOnlineEvaluator.referenceInputs (position cfg w) cfg.a 1 n₀ cfg.embedding (events w))

def hit (i : ℕ) : Prop :=
  ∃ ref x, reference cfg w i = some ref ∧ ref.hidden = some x ∧ cfg.threshold ≤ x cfg.coordinate

def step {i : ℕ} (prev : Prefix net i) : Option (Prefix net (i+1)) := do
  let next ← PEJ5FramedOnlineEvaluator.step net (radii cfg w) cfg.bias cfg.eps (position cfg w)
    cfg.a 1 n₀ cfg.dmax cfg.embedding prev.live (events w i)
  if eosRow w ≤ i+1 then
    let source ← next.hidden
    let seen ← observe cfg.coordinate cfg.threshold source
    return ⟨next,prev.accepted || seen.accepted,prev.observations+1,prev.observationWork.plus seen.work⟩
  else
    return ⟨next,prev.accepted,prev.observations,prev.observationWork⟩

def prefixRun : (i : ℕ) → Option (Prefix net i)
  | 0 => some start
  | i+1 => (prefixRun i).bind (step cfg w)

def answer (H : ℕ) := ((prefixRun cfg w (windowLength w H)).map Prefix.accepted).getD false

theorem geom_prefix (B : ℚ) (geo : cfg.encoding = .geometric B) (hk : cfg.k0 = 1) (i : ℕ) :
    prefixRun cfg w i = runPrefix cfg w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [prefixRun,runPrefix,ih]
    cases runPrefix cfg w i <;> simp only [bind,Option.bind_none,Option.bind_some,step,PEJ5WindowMachineTime.step,geo,geom_length,hk]

theorem geom_answer (B : ℚ) (geo : cfg.encoding = .geometric B) (hk : cfg.k0 = 1) (H : ℕ) :
    answer cfg w H = finiteWindowHit cfg w H := by
  unfold answer finiteWindowHit runWindow
  rw [geom_prefix cfg w B geo hk]

theorem prefix_spec (valid : cfg.Valid) (i : ℕ) :
    ∃ out ref, prefixRun cfg w i = some out ∧ framed cfg w i = some out.live ∧
      reference cfg w i = some ref ∧ PEJ5FramedOnlineEvaluator.StateAt out.live ref ∧
      out.observations = i+1 - eosRow w ∧
      (out.accepted = true ↔ ∃ j, eosRow w ≤ j ∧ j ≤ i ∧ hit cfg w j) := by
  induction i with
  | zero =>
    refine ⟨start,PEJ5KVOnline.empty net,rfl,rfl,rfl,PEJ5FramedOnlineEvaluator.empty_framed net,?_,?_⟩
    · simp [start,eosRow]
    · simp [start,eosRow]
  | succ i ih =>
    obtain ⟨prev,_,hp,hp',_,_,count,seen⟩ := ih
    obtain ⟨ref,x,hr,hx⟩ : ∃ ref x, reference cfg w (i+1) = some ref ∧ ref.hidden = some x := by
      apply PEJ5KVOnline.runOnline_has_hidden (x := fun j =>
        cfg.embedding 0 j + (position cfg w).referenceOffset cfg.a 1 n₀ 0)
      simp only [PEJ5FramedOnlineEvaluator.referenceInputs, PEJ5FramedOnlineEvaluator.referenceInput,
        events_bos, PEJ5FramedOnlineEvaluator.Input.toMode, PEJ6OnlineTrajectoryError.numericInput]
    obtain ⟨next,hn,rep⟩ := PEJ5FramedOnlineEvaluator.runOnline_of_reference net (radii cfg w)
      cfg.bias cfg.eps (position cfg w) cfg.a 1 n₀ cfg.dmax cfg.embedding (events w)
      (position_valid cfg w valid) (i+1) ref hr
    have row := hn
    change (framed cfg w i).bind _ = some next at row
    rw [hp',Option.bind_some] at row
    have extend : (∃ j, eosRow w ≤ j ∧ j ≤ i+1 ∧ hit cfg w j) ↔
        prev.accepted = true ∨ (eosRow w ≤ i+1 ∧ cfg.threshold ≤ x cfg.coordinate) := by
      rw [seen]
      constructor
      · rintro ⟨j,lo,hi,h⟩
        by_cases e : j = i+1
        · subst j
          obtain ⟨r,z,f,g,u⟩ := h
          cases Option.some.inj (hr.symm.trans f)
          cases Option.some.inj (hx.symm.trans g)
          exact .inr ⟨lo,u⟩
        · exact .inl ⟨j,lo,by omega,h⟩
      · rintro (⟨j,lo,hi,h⟩|⟨lo,h⟩)
        · exact ⟨j,lo,by omega,h⟩
        · exact ⟨_,lo,le_rfl,ref,x,hr,hx,h⟩
    by_cases watch : eosRow w ≤ i+1
    · have hv := rep.1
      rw [hx] at hv
      obtain ⟨src,hsrc,frame⟩ := relSome hv
      obtain ⟨obs,ho,he⟩ := observe_framed cfg.coordinate cfg.threshold src x frame
      refine ⟨⟨next,prev.accepted || obs.accepted,prev.observations+1,
        prev.observationWork.plus obs.work⟩,ref,?_,hn,hr,rep,?_,?_⟩
      · simp only [prefixRun,hp,Option.bind_some,step,bind,row,if_pos watch,hsrc,ho,pure]
      · dsimp only
        rw [count]
        clear * - watch
        omega
      · simp only [extend,watch,true_and,Bool.or_eq_true,he,decide_eq_true_eq]
    · refine ⟨⟨next,prev.accepted,prev.observations,prev.observationWork⟩,ref,?_,hn,hr,rep,?_,?_⟩
      · simp only [prefixRun,hp,Option.bind_some,step,bind,row,if_neg watch,pure]
      · dsimp only
        rw [count]
        clear * - watch
        omega
      · simp only [extend,watch,false_and,or_false]

theorem answer_iff (valid : cfg.Valid) (H : ℕ) :
    answer cfg w H = true ↔ ∃ s ≤ H, hit cfg w (eosRow w+s) := by
  obtain ⟨_,_,hp,_,_,_,_,hs⟩ := prefix_spec cfg w valid (windowLength w H)
  simp only [answer,hp,Option.map_some,Option.getD_some,hs]
  unfold windowLength
  constructor
  · rintro ⟨j,lo,hi,h⟩
    exact ⟨j-eosRow w,by omega,by rwa [Nat.add_sub_of_le lo]⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨_,by omega,by omega,h⟩

theorem persists (valid : cfg.Valid) {s t : ℕ} (st : s ≤ t)
    {x : Prefix net s} {y : Prefix net t} (hx : prefixRun cfg w s = some x)
    (hy : prefixRun cfg w t = some y) :
    ∃ u v, reference cfg w s = some u ∧ reference cfg w t = some v ∧
      ∀ j h, PEJ5FramedRowAndCache.ExtendsCache (x.live.caches j h) (y.live.caches j h) ∧
        ∀ i : Fin s, v.cache j h (i.castLE st) = u.cache j h i ∧
          v.birth j h (i.castLE st) = u.birth j h i := by
  obtain ⟨_,u,h₁,f₁,r₁,_⟩ := prefix_spec cfg w valid s
  obtain ⟨_,v,h₂,f₂,r₂,_⟩ := prefix_spec cfg w valid t
  cases Option.some.inj (h₁.symm.trans hx)
  cases Option.some.inj (h₂.symm.trans hy)
  have tape := PEJ5FramedOnlineEvaluator.runOnline_preserves_cache_cells net (radii cfg w)
    cfg.bias cfg.eps (position cfg w) cfg.a 1 n₀ cfg.dmax cfg.embedding (events w)
    (position_valid cfg w valid) st f₁ f₂
  have stored := PEJ5KVSavedError.runOnline_cache_persists net (radii cfg w) cfg.bias cfg.eps
    (position cfg w).pe cfg.a 1 n₀ cfg.dmax
    (PEJ5FramedOnlineEvaluator.referenceInputs (position cfg w) cfg.a 1 n₀ cfg.embedding (events w)) st r₁ r₂
  exact ⟨u,v,r₁,r₂,fun j h => ⟨tape j h,stored j h⟩⟩

end CoconutDecember.PEJ5WindowMachineTime.Schedule145

namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145.Driver
open Turing EntryMachine RowPrecisionMachine MachineCost
open FixedWindow (rowLabel exitLabel)
open PEJ5UnaryPrecision (unaryMachine)

abbrev CellStore (C : Type) := C × Option Bool
abbrev CellSaved (C : Type) := Option Symbol × C

/-- The inlined deadline converter needs a free bit register even if
the caller has a live bit. Swap the two encodings, fixing all others. -/
private def shuffle {C : Type} : Register (CellStore C) → Register (CellStore C)
  | (none,c,some b) => (some (some b),c,none)
  | (some (some b),c,none) => (none,c,some b)
  | r => r

private theorem shuffle_twice {C : Type} (r : Register (CellStore C)) : shuffle (shuffle r) = r := by
  rcases r with ⟨x,c,y⟩
  rcases x with _ | (_ | b) <;> cases y <;> rfl

def cellReg (C : Type) : Register (CellStore C) ≃ CellSaved C × Option Bool :=
  Equiv.trans (⟨shuffle,shuffle,shuffle_twice,shuffle_twice⟩ :
    Register (CellStore C) ≃ Register (CellStore C)) (Equiv.prodAssoc _ _ _).symm

def cellSave {C : Type} (v : CellStore C) : CellSaved C := (v.2.map some,v.1)

theorem cellRegs {C : Type} (v : CellStore C) : cellReg C (none,v) = (cellSave v,none) := by
  rcases v with ⟨c,_ | b⟩ <;> rfl

abbrev Loop (X : Type) := Fin 6 ⊕ (Option Bool ⊕ X)

def ctl {X : Type} (i : Fin 6) : Addr (Loop X) := reach (.inl i)

def childPC (X : Type) : Option Bool ↪ Addr (Loop X) where
  toFun j := reach (.inr (.inl j))
  inj' := by
    intro x y h
    simpa [reach,rowLabel,FixedWindow.row,Installed.resume,here] using h

def jumpX {X : Type} (x : X) : Addr (Loop X) := reach (.inr (.inr x))

def loopCode {A X C : Type} (slots : Fin 7 ↪ A) (counter : A) (entry : X)
    (test : CellStore C → Bool) (ext : X → Code A (Loop X) (CellStore C)) :
    Loop X → Code A (Loop X) (CellStore C)
  | .inl 0 => GeometricClock.dispatch (.inr (slots 6)) (childPC X none) (jumpX entry)
  | .inl 1 => FeedbackSchedule.instruction (.inr counter) (ctl 2) (exitLabel false) exitLabel test
  | .inl 2 => ClearPrecision.instruction (.inr (slots 5)) (ctl 2) (ctl 3)
  | .inl 3 => advanceInstruction (.inr (slots 1)) (ctl 4)
  | .inl 4 => BinaryRegister.scanInstruction (.inr (slots 6)) (.inr (slots 2)) (ctl 4) (ctl 5)
  | .inl 5 => reverseInstruction (.inr (slots 2)) (.inr (slots 6)) (ctl 5) (rowLabel seed)
  | .inr (.inl j) => PEJ5InlineBool.liftStmt (FeedbackSchedule.deadlinePorts counter)
      (childPC X) (jumpX entry) (cellReg C) (unaryMachine.m j)
  | .inr (.inr x) => ext x

end CoconutDecember.PEJ5WindowMachineTime.Schedule145.Driver

namespace CoconutDecember.PEJ5WindowMachineTime.FixedExit
open Turing MachineCost
open PETagFrames (StackMap statementBudget machineStatementBudget)
attribute [local instance] FinTM2.kFin

private theorem grew {M : FinTM2} (s : StackMap M) (k : M.K) (x : M.Γ k) :
    liveCells (Function.update s k (x :: s k)) = liveCells s + 1 := by
  have h := pop_cells (Function.update s k (x :: s k)) k (by simp)
  simpa only [Function.update_self,List.tail_cons,Function.update_idem,Function.update_eq_self] using h.symm

private theorem shrank {M : FinTM2} (s : StackMap M) (k : M.K) :
    liveCells (Function.update s k (s k).tail) ≤ liveCells s := by
  by_cases h : s k = []
  · rw [show (s k).tail = s k by simp [h], Function.update_eq_self]
  exact (Nat.le_add_right _ _).trans_eq (pop_cells s k h)

private theorem cellsAux {M : FinTM2} (u : M.Stmt) (v : M.σ) (s : StackMap M) :
    liveCells (TM2.stepAux u v s).stk ≤ liveCells s + statementBudget u := by
  induction u generalizing v s with
  | push k f u ih =>
    rw [TM2.stepAux,statementBudget]
    refine (ih _ _).trans ?_
    rw [grew (M := M), Nat.add_assoc]
  | pop k f u ih =>
    rw [TM2.stepAux,statementBudget]
    exact (ih _ _).trans (Nat.add_le_add (shrank (M := M) s k) (Nat.le_add_left _ _))
  | peek k f u ih | load f u ih =>
    rw [TM2.stepAux,statementBudget]
    exact (ih _ _).trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  | branch f x y hx hy =>
    rw [TM2.stepAux,statementBudget]
    cases f v
    · exact (hy _ _).trans (Nat.add_le_add_left ((le_max_right _ _).trans (Nat.le_add_left _ _)) _)
    · exact (hx _ _).trans (Nat.add_le_add_left ((le_max_left _ _).trans (Nat.le_add_left _ _)) _)
  | goto | halt => exact Nat.le_add_right _ _

/-- Bound the *total* number of uncleared symbols by inspecting the
same statement syntax that is used to price the physical head. -/
theorem live_run (M : FinTM2) {x y : M.Cfg} {t : ℕ} (run : Runs M.step x y t) :
    liveCells y.stk ≤ liveCells x.stk + t * machineStatementBudget M := by
  induction t generalizing y with
  | zero =>
    cases Option.some.inj run
    simp
  | succ t ih =>
    obtain ⟨z,hz⟩ := runs_live_prefix _ run (Nat.le_succ t)
    have hop : M.step z = some y := by
      unfold Runs at run
      rw [Function.iterate_succ_apply',hz] at run
      exact run
    have prev := ih hz
    rcases z with ⟨_ | l,v,s⟩
    · contradiction
    change some (TM2.stepAux (M.m l) v s) = some y at hop
    cases Option.some.inj hop
    let _ := M.ΛFin
    have bound : statementBudget (M.m l) ≤ machineStatementBudget M :=
      Finset.le_sup (f := fun i => statementBudget (M.m i)) (Finset.mem_univ l)
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact (cellsAux (M := M) (M.m l) v s).trans (Nat.add_le_add prev bound)

theorem initial_cells (M : FinTM2) (xs : List (M.Γ M.k₀)) :
    liveCells (initList M xs).stk = xs.length := by
  unfold liveCells
  rw [Finset.sum_eq_single_of_mem M.k₀ (Finset.mem_univ _)]
  · dsimp only [initList]
    rw [dif_pos rfl]
    rfl
  · intro j _ hj
    simp [initList,hj]

section
open EntryMachine (Ports Stmt)
variable {A L S : Type} [DecidableEq A] [Fintype A] [Fintype L] [Fintype S]
    (event out : A) (first : L) (initial : S) (caches : List A) (order : List (Ports A))
    (body : L → Stmt A (FixedWindow.Control L) S)
local notation "M" => FixedWindow.machine event out first initial caches order body

theorem cleanup_of_run (w : List Bool) (H t : ℕ) {dst : (M).Cfg}
    (run : Runs (M).step (initList M (windowInput w H)) dst t) :
    liveCells (K := Ports A) dst.stk + 1 ≤ windowLength w H + t * machineStatementBudget M := by
  have bound := live_run M run
  have len : liveCells (K := Ports A) dst.stk ≤
      w.length + 1 + H.bits.length + t * machineStatementBudget M :=
    bound.trans_eq (congrArg (· + t * machineStatementBudget M)
      ((initial_cells M (windowInput w H)).trans (windowInput_length w H)))
  have size : H.bits.length ≤ H := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact Nat.lt_two_pow_self
  unfold windowLength eosRow
  omega
end
end CoconutDecember.PEJ5WindowMachineTime.FixedExit


namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145.Driver

open Turing EntryMachine RowPrecisionMachine MachineCost GeometricClock
open FixedWindow (rowLabel exitLabel bootPayload inputTicks)
open PEJ3WeightEncode (encode)

/-- Static allocation. No input length, horizon, execution, or correctness
field is part of the machine description. -/
structure Layout (A X C : Type) where
  slots : Fin 7 ↪ A
  event : A
  out : A
  counter : A
  initial : CellStore C
  caches : List A
  order : List (Ports A)
  first : X
  test : CellStore C → Bool
  program : X → Code A (Loop X) (CellStore C)

variable {A X C : Type} [DecidableEq A] [Fintype A] [Fintype X] [Fintype C]
    {d D : ℕ} {net : Fin D → I4.LayerWeights d} (cfg : Recognizer net) (r : Layout A X C)

def Layout.loop (r : Layout A X C) := loopCode r.slots r.counter r.first r.test r.program
def Layout.driver (r : Layout A X C) (mode : PositionalEncoding) (a : ℕ) :=
  instructions mode a r.slots r.loop

local notation "P" => payloadPorts r.slots
local notation "CallerCode" => r.driver cfg.encoding cfg.a
local notation "Body" => Installed.codeAt 1 P (here (Sum.inl 0)) CallerCode
local notation "M" => FixedWindow.machine r.event r.out (boot 0) r.initial r.caches r.order Body

def machine := M

def Layout.Free (r : Layout A X C) : Prop :=
  (∀ j, bootPayload r.event r.caches (r.slots j) = []) ∧
  (∀ j, r.counter ≠ r.slots j) ∧ bootPayload r.event r.caches r.counter = [] ∧
  ∀ k, k ∈ r.order

variable (w : List Bool) (H : ℕ)
  (inv : {i : ℕ} → Prefix net i → CellStore C → (Ports A → List Symbol) → Prop)

local notation "J" => windowLength w H
local notation "n₀" => lengthArg cfg.encoding w
local notation "Qm" => peak cfg.encoding w cfg.a H
local notation "W" => localWork J Qm

/-- The still external program starts *after* deadline conversion.
It must return on this host with the actual hidden/caches and, from
EOS on, the sticky comparison result. No scheduler, loop, stack-size
or clean-up estimate is required of it. -/
def computes (c : ℕ) : Prop :=
  ∀ i < J, ∀ (prev : Prefix net i) (next : Prefix net (i+1)) v bank,
    live w r.initial r.event r.caches inv prev v bank →
    prefixRun cfg w i = some prev → step cfg w prev = some next →
    let q := precision cfg.encoding w cfg.a (i+1)
    ∃ v' bank' t, t ≤ c * W ∧
      Runs (M).step
        (readyBank P (jumpX r.first) v (masked w H i r.counter bank) (n₀+i+3) cfg.a i q)
        (readyBank P (if eosRow w ≤ i+1 then ctl 1 else ctl 2) v'
          (masked w H i r.counter bank') (n₀+i+3) cfg.a i q) t ∧
      inv next v' bank' ∧ (eosRow w ≤ i+1 → r.test v' = next.accepted)

def boundary {i : ℕ} (prev : Prefix net i) (s : (M).Cfg) : Prop :=
  if i < J then ∃ v bank, live w r.initial r.event r.caches inv prev v bank ∧
    prefixRun cfg w i = some prev ∧
    s = atRow P (rowLabel seed) v (starting w H i r.event r.counter r.caches bank)
      0 (n₀+i+3) cfg.a i
  else s.l = some (exitLabel prev.accepted)

theorem boundary_start :
    boundary cfg r w H inv start (atRow P (rowLabel seed) r.initial (seedBank w H r.event r.caches)
      0 (n₀+0+3) cfg.a 0) := by
  have h : 0 < J := by unfold windowLength eosRow; omega
  simp only [boundary,if_pos h]
  exact ⟨r.initial,rawBank w r.event r.caches,by simp [live],rfl,rfl⟩

theorem after_precision (free : r.Free) {c : ℕ} (core : computes cfg r w H inv c)
    (i : ℕ) (hi : i < J) (prev : Prefix net i) (next : Prefix net (i+1)) (v : CellStore C)
    (ambient : Ports A → List Symbol) (row : step cfg w prev = some next)
    (link : boundary cfg r w H inv prev (atRow P (rowLabel seed) v ambient 0 (n₀+i+3) cfg.a i)) :
    let q := precision cfg.encoding w cfg.a (i+1)
    ∃ dst t, Runs (M).step (readyBank P (ctl 0) v ambient (n₀+i+3) cfg.a i q) dst t ∧
      boundary cfg r w H inv next dst ∧ t ≤ (40+c)*W := by
  intro q
  simp only [boundary,if_pos hi] at link
  obtain ⟨u,bank,repr,prevRun,same⟩ := link
  have zero (e : i = 0) : bank = rawBank w r.event r.caches := by
    rw [live,if_pos e] at repr
    exact repr.2
  obtain ⟨m,mc,beginRun⟩ := dispatch_at r.slots r.event r.counter r.caches free.2.1 free.2.2.1
    (ctl 0) (jumpX r.first) (childPC X) (cellReg C) (M).m rfl (fun _ => rfl)
    w H cfg.a i q (n₀+i+3) u bank zero (cellSave u) (cellRegs u)
  rw [← ready_agrees P (rowLabel seed) (ctl 0) v u _ _ _ _ _ q same] at beginRun
  obtain ⟨v',bank',f,fc,body,repr',obs⟩ := core i hi prev next u bank repr prevRun row
  have disjoint (j : Fin 7) : (Sum.inr r.counter : Ports A) ≠ P j :=
    Sum.inr_injective.ne (free.2.1 j)
  have finish := gate_run P (.inr r.counter) disjoint (M).m (ctl 1) (ctl 2) (exitLabel false)
    exitLabel r.test rfl v' bank' (n₀+i+3) cfg.a i q w H hi
  simp only [decide_eq_true_eq] at finish
  have run := thenRun (M).step (thenRun (M).step beginRun body) finish
  have bound : m+f+(if eosRow w ≤ i+1 then 1 else 0)+((encode q).length+1+(2*J+5)) ≤
      (40+c)*W := by
    have hj : H+2 ≤ J := by unfold windowLength eosRow; omega
    have hq : q ≤ Qm := Nat.mul_le_mul_left _ (Nat.add_le_add_left hi _)
    have b := overhead_le J H q Qm hj hq
    have g : (if eosRow w ≤ i+1 then 1 else 0) ≤ 1 := by split <;> decide
    unfold overhead at b
    rw [add_mul]
    omega
  by_cases more : i+1 < J
  · rw [if_pos more] at run
    obtain ⟨t,tc,a⟩ := consumeAndAdvance P (ctl 2) (ctl 3) (ctl 4) (ctl 5) (rowLabel seed)
      (M).m rfl rfl rfl rfl v' (masked w H (i+1) r.counter bank') n₀ cfg.a i q J
      (index_fits_window w H i hi)
    refine ⟨_,_,thenRun (M).step run a,?_,(Nat.add_le_add_left tc _).trans bound⟩
    simp only [boundary,if_pos more]
    exact ⟨v',bank',by simpa only [live,Nat.succ_ne_zero,if_false] using repr',
      by rw [prefixRun,prevRun,Option.bind_some,row],rfl⟩
  · have last : eosRow w ≤ i+1 := by unfold windowLength at more; omega
    rw [if_neg more,obs last] at run
    refine ⟨_,_,run,?_,(Nat.le_add_right _ _).trans bound⟩
    simp only [boundary,if_neg more]
    rfl

/-- This is the five-part RowExecution interface for the linear
geometric decoder. The classifier does not affect the run. -/
theorem geometric_rows (B : ℚ) (geo : cfg.encoding = .geometric B) (hk : cfg.k0 = 1)
    (free : r.Free) {c : ℕ} (core : computes cfg r w H inv c)
    (classify : (M).Cfg → Phase) :
    GeometricClock.rows (k := 1) cfg r.slots r.event r.out (boot 0) r.initial r.caches r.order
      (here (.inl 0)) CallerCode (7*(40+c)) w H := by
  have len : n₀ = w.length := by rw [geo,geom_length]
  have prec (i : ℕ) : precision cfg.encoding w cfg.a i = J5.rowPrecision cfg.a 1 w.length i := by
    rw [geo,geom_precision]
  refine ⟨classify,boundary cfg r w H inv,precisionBudget ((40+c)*W),?_,?_,?_,?_,?_⟩
  · simpa only [len,Nat.add_zero,seed,seedBank] using boundary_start cfg r w H inv
  · intro i hi prev src h
    simp only [boundary,if_pos hi,len] at h
    obtain ⟨v,b,_,_,eq⟩ := h
    exact ⟨v,_,eq⟩
  · intro i hi prev next v b row link
    have eq : step cfg w prev = PEJ5WindowMachineTime.step cfg w prev := by
      simp only [step,PEJ5WindowMachineTime.step,len,hk]
    rw [← eq] at row
    have h := after_precision cfg r w H inv free core i hi prev next v b row
    rw [len,prec] at h
    obtain ⟨dst,t,run,rep,bound⟩ := h link
    exact ⟨dst,t,run,rep,RowPrecisionMachine.tally_fits_precisionBudget _ _ _ bound⟩
  · intro result src h
    simpa only [boundary,lt_self_iff_false,if_false] using h
  · rw [precisionBudget_total,peak,prec,Q,hk,mul_assoc]

theorem work_floor (mode : PositionalEncoding) (a : ℕ) :
    let W₀ := localWork J (peak mode w a H)
    J ≤ W₀ ∧ (peak mode w a H + 2)^2 ≤ W₀ := by
  intro W₀
  let b := bits J (peak mode w a H)
  have hj : 2 ≤ J := by unfold windowLength eosRow; omega
  have pos : 2 ≤ b := by unfold b bits; omega
  have h : J * b^5 ≤ W₀ := Nat.le_add_right _ _
  constructor
  · exact (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < b) _)).trans h
  · have bnd : peak mode w a H+2 ≤ b := by unfold b bits; omega
    exact (Nat.pow_le_pow_left bnd 2).trans
      ((Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 5)).trans
        ((Nat.le_mul_of_pos_left _ (by omega : 0 < J)).trans h))

theorem start_bound (mode : PositionalEncoding) (a : ℕ) (ha : 1 ≤ a) :
    inputTicks w H + 2*w.length + 3 + extraTicks mode w ≤ 76 * localWork J (peak mode w a H) := by
  obtain ⟨hj,hq⟩ := work_floor w H mode a
  have hboot : extraTicks mode w ≤ 70 * (peak mode w a H + 2)^2 := by
    cases mode with
    | geometric B => exact Nat.zero_le _
    | none =>
      have bn : base .none w ≤ peak .none w a H + 2 :=
        (Nat.le_add_right _ (windowLength w H)).trans
          ((Nat.le_mul_of_pos_left _ ha).trans (Nat.le_add_right _ _))
      exact bootTicks_le (eosRow w) 8 _ (by unfold eosRow; omega) le_rfl
        ((base_ge .none w).trans bn) bn
  have h := FixedWindow.inputTicks_le w H
  have size : w.length + 2 ≤ J := Nat.le_add_right _ H
  omega

theorem row_prepared (free : r.Free) {c : ℕ} (core : computes cfg r w H inv c) (ha : 1 ≤ cfg.a)
    (i : ℕ) (hi : i < J) (prev : Prefix net i) (next : Prefix net (i+1)) (src : (M).Cfg)
    (row : step cfg w prev = some next) (link : boundary cfg r w H inv prev src) :
    ∃ dst t, Runs (M).step src dst t ∧ boundary cfg r w H inv next dst ∧ t ≤ (54+c)*W := by
  have shape := link
  simp only [boundary,if_pos hi] at shape
  obtain ⟨v,b,_,_,eq⟩ := shape
  subst src
  obtain ⟨t,tc,prep⟩ := precision_run cfg.encoding cfg.a r.slots r.event r.out r.initial
    r.caches r.order (.inl 0) r.loop w H i hi ha v (starting w H i r.event r.counter r.caches b)
  have e : base cfg.encoding w + (i+1) = n₀+i+3 := by
    have := length_eq cfg.encoding w
    omega
  rw [e] at prep
  obtain ⟨dst,u,run,boundary',uc⟩ := after_precision cfg r w H inv free core i hi prev next v _ row link
  refine ⟨dst,_,thenRun (M).step prep run,boundary',?_⟩
  have bound : Qm+2 ≤ W := (Nat.le_pow (by decide : 0 < 2)).trans (work_floor w H cfg.encoding cfg.a).2
  rw [add_mul] at uc ⊢
  omega

theorem through (free : r.Free) {c : ℕ} (core : computes cfg r w H inv c) (ha : 1 ≤ cfg.a)
    {i : ℕ} (hi : i ≤ J) (result : Prefix net i) (eval : prefixRun cfg w i = some result) :
    ∃ dst t, Runs (M).step (initList M (windowInput w H)) dst t ∧
      boundary cfg r w H inv result dst ∧ t ≤ 76*W + i*((54+c)*W) := by
  induction i with
  | zero =>
    cases Option.some.inj eval
    have bootRun := enter cfg.encoding cfg.a r.slots r.event r.out r.initial r.caches r.order
      (.inl 0) r.loop free.1 w H
    have e : base cfg.encoding w + 1 = n₀+0+3 := by
      have := length_eq cfg.encoding w
      omega
    rw [e] at bootRun
    exact ⟨_,_,bootRun,boundary_start cfg r w H inv,
      (start_bound w H cfg.encoding cfg.a ha).trans (Nat.le_add_right _ _)⟩
  | succ i ih =>
    rw [prefixRun] at eval
    obtain ⟨prev,hp,row⟩ := Option.bind_eq_some_iff.mp eval
    obtain ⟨src,t,run,link,bound⟩ := ih (Nat.le_of_lt hi) prev hp
    obtain ⟨dst,u,hop,link',cost⟩ := row_prepared cfg r w H inv free core ha i hi prev result src row link
    refine ⟨_,_,thenRun (M).step run hop,link',?_⟩
    rw [Nat.succ_mul i,← Nat.add_assoc]
    exact Nat.add_le_add bound cost

open PETagFrames (machineStatementBudget measured measured_of_runs)

/-- A machine constant. In particular, it is independent of H and w.
The syntax bound pays for all remaining symbols, even on work stacks. -/
def factor (c : ℕ) := 1 + (130+c)*(1+machineStatementBudget M)

theorem window_runs (free : r.Free) {c : ℕ} (core : computes cfg r w H inv c)
    (valid : cfg.Valid) (ha : 1 ≤ cfg.a) :
    ∃ t ≤ J * (factor cfg r c * W), Runs (M).step (initList M (windowInput w H))
      (haltList M [some (answer cfg w H)]) t := by
  obtain ⟨result,_,eval,_⟩ := prefix_spec cfg w valid J
  obtain ⟨dst,t,run,link,tc⟩ := through cfg r w H inv free core ha le_rfl result eval
  simp only [boundary,lt_self_iff_false,if_false] at link
  have clean := FixedWindow.windowMachine_finish r.event r.out (boot 0) r.initial r.caches r.order
    Body free.2.2.2 result.accepted dst link
  have cc := FixedExit.cleanup_of_run r.event r.out (boot 0) r.initial r.caches r.order Body w H t run
  simp only [answer,eval,Option.map_some,Option.getD_some]
  refine ⟨_,?_,thenRun (M).step run clean⟩
  have hj : 1 ≤ J := by unfold windowLength eosRow; omega
  have hw : 1 ≤ W := hj.trans (work_floor w H cfg.encoding cfg.a).1
  have t' : t ≤ J*((130+c)*W) := by
    apply tc.trans
    calc
      _ ≤ J*(76*W)+J*((54+c)*W) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hj) _
      _ = _ := by ring
  calc
    _ ≤ t + (J+t*machineStatementBudget M) := Nat.add_le_add_left cc _
    _ = J+t*(1+machineStatementBudget M) := by ring
    _ ≤ J*W+J*((130+c)*W)*(1+machineStatementBudget M) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hw) (Nat.mul_le_mul_right _ t')
    _ = _ := by unfold factor; ring

/-- The transition count and the statement-operation count are for
the same execution, including the last sweep and the answer write. -/
theorem window_clock (free : r.Free) {c : ℕ} (core : computes cfg r w H inv c)
    (valid : cfg.Valid) (ha : 1 ≤ cfg.a) :
    let K := factor cfg r c
    let b := bits J Qm
    let R := radius cfg.encoding w H
    let m := machine cfg r
    let src := initList m (windowInput w H)
    let dst := haltList m [some (answer cfg w H)]
    ∃ t ops, Runs m.step src dst t ∧ measured m t src = some (dst,ops) ∧
      ops ≤ t * machineStatementBudget m ∧
      t ≤ K * (J^2*b^5 + J^4*b^4) ∧
      t ≤ K * ((2*cfg.a+2)^5 + (2*cfg.a+2)^4) * R^8 := by
  intro K b R m src dst
  obtain ⟨t,h,run⟩ := window_runs cfg r w H inv free core valid ha
  obtain ⟨ops,bound,same⟩ := measured_of_runs m t src dst run
  refine ⟨t,ops,run,same,bound,h.trans_eq ?_,h.trans (total_eighth cfg.encoding w cfg.a H K)⟩
  unfold localWork
  dsimp only [K,b]
  ring

end CoconutDecember.PEJ5WindowMachineTime.Schedule145.Driver


namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145.Plan

open Turing EntryMachine RowPrecisionMachine MachineCost GeometricClock Driver
open PEJ5UnaryPrecision (unaryMachine)
open PEJ3BitSubtract (value)
open PEJ5FramedRowAndCache (fractionOf layerPlan)
open PEJ6StandardOnlineTrajectory (standardBaseline)
open PEJ6QuadraticWindowGain (windowRadius)

/-- The None block shifts 1 for the geometric window. In NoPE every
layer has two *fixed* divisors but shares the actual current precision. -/
abbrev Stage (D : ℕ) (X : Type) := (Option (Fin D) × (Fin 8 ⊕ Option Bool)) ⊕ X

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d} {A X C : Type}

def divisors (cfg : Recognizer net) : Option (Fin D) → ℚ × ℚ
  | none => (1,1)
  | some j =>
    let r : Fin D → ℚ := I4.noPERadius cfg.embedding
    (I4.modelEvalConstant net cfg.eps r, I4.modelFactors net cfg.eps r j)

/-- Besides the seven scheduler ports, the fixed layout designates
the numerator, raw denominator and origin-framed denominator ports. -/
structure Bus (D : ℕ) (A X C : Type) where
  slots : Fin 7 ↪ A
  extra : Fin 3 ↪ Ports A
  event : A
  out : A
  counter : A
  initial : CellStore C
  caches : List A
  order : List (Ports A)
  positionStart : X
  resume : Option (Fin D) → X
  test : CellStore C → Bool
  program : X → Code A (Loop (Stage D X)) (CellStore C)

def label (j : Option (Fin D)) (i : Fin 8) : Addr (Loop (Stage D X)) :=
  jumpX (.inl (j,.inl i))

def sub (X : Type) (j : Option (Fin D)) : Option Bool ↪ Addr (Loop (Stage D X)) where
  toFun l := jumpX (.inl (j,.inr l))
  inj' := by
    intro x y h
    simpa [jumpX,reach,FixedWindow.rowLabel,FixedWindow.row,Installed.resume,here] using h

variable (cfg : Recognizer net) (z : Bus D A X C)

local notation "P" => payloadPorts z.slots
local notation "E" => z.extra

def block (j : Option (Fin D)) : (Fin 8 ⊕ Option Bool) → Code A (Loop (Stage D X)) (CellStore C)
  | .inl 0 => ScaleReady.seedFixed (E 0) (E 1) (divisors cfg j).1 (divisors cfg j).2 (label j 1)
  | .inl 1 => reverseInstruction (P 5) (P 2) (label j 1) (label j 2)
  | .inl 2 => FeedbackCopy.replay (P 5) (P 2) (P 0) (label j 2) (sub X j none)
  | .inl 3 => NoPEBudgetMachine.instruction (P 3) (E 1) (label j 3) (label j 4)
  | .inl 4 => SchedulerFrames.seed (E 2) (label j 5)
  | .inl 5 => reverseInstruction (E 1) (P 2) (label j 5) (label j 6)
  | .inl 6 => FeedbackCopy.replay (E 1) (P 2) (E 2) (label j 6) (label j 7)
  | .inl 7 => SchedulerFrames.pushHeader (E 2) true (jumpX (.inr (z.resume j)))
  | .inr l => PEJ5InlineBool.liftStmt (ScaleReady.child P) (sub X j) (label j 3)
      (cellReg C) (unaryMachine.m l)

def layout : Driver.Layout A (Stage D X) C where
  slots := z.slots
  event := z.event
  out := z.out
  counter := z.counter
  initial := z.initial
  caches := z.caches
  order := z.order
  first := .inr z.positionStart
  test := z.test
  program
    | .inl (j,x) => block cfg z j x
    | .inr x => z.program x

variable [DecidableEq A] [Fintype A] [Fintype X] [Fintype C]

local notation "M" => Driver.machine cfg (layout cfg z)

theorem program_at (x : X) :
    (M).m (jumpX (.inr x)) = z.program x := rfl

theorem installed (j : Option (Fin D)) :
    ScaleReady.Code P (E 1) (label j 1) (label j 2) (sub X j) (label j 3) (label j 4)
      (cellReg C) (M).m ∧
    ScaleReady.FrameCode (E 1) (P 2) (E 2) (label j 4) (label j 5) (label j 6) (label j 7)
      (jumpX (.inr (z.resume j))) (M).m :=
  ⟨⟨rfl,rfl,fun _ => rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

/-- The NoPE position branch can transfer directly to the block of
any fixed layer. The stored denominator word is shifted by the measured
precision, not by a number of simulated extra events. -/
theorem nope_layer (sep : ∀ i j, P i ≠ E j) (mode : cfg.encoding = .none)
    (j : Fin D) (w : List Bool) (i : ℕ) (v : CellStore C) (ambient : Ports A → List Symbol)
    (blank : ambient (E 1) = []) :
    let q := precision cfg.encoding w cfg.a (i+1)
    let src := readyBank P (label (some j) 0) v ambient (lengthArg cfg.encoding w+i+3) cfg.a i q
    let f := divisors cfg (some j)
    let τ := ScaleReady.budget q f.1 f.2
    let result := ScaleReady.preparedBank E src.stk q f.1 f.2
    let plan := layerPlan net (radii cfg w i) j cfg.eps false cfg.a 1 (lengthArg cfg.encoding w) cfg.dmax i
    (∃ t ≤ 1+ScaleReady.ticks q+(2*τ.denominator.length+4),
      Runs (M).step src ⟨some (jumpX (.inr (z.resume (some j)))),(none,v),result⟩ t) ∧
    result (P 5) = (PEJ3WeightEncode.encode q).map some ∧
    result (E 0) = ScaleReady.signedOrigin τ.numerator ++ src.stk (E 0) ∧
    result (E 2) = SchedulerFrames.pack true τ.denominator (src.stk (E 2)) ∧
    0 < value τ.denominator ∧ τ.getValue = plan.2 ∧
    (∀ p, (∀ k, p ≠ E k) → result p = src.stk p) := by
  intro q src f τ result plan
  have vacant : src.stk (E 1) = [] := by
    have ne (j : Fin 7) := Ne.symm (sep j 1)
    simp [src,readyBank,atRow,UnaryProduct.config,StoredFrames.atField,StoredFrames.tapes,ne,blank]
  let k := some j
  obtain ⟨code,pack⟩ := installed cfg z k
  obtain ⟨run,prec,num,den,pos,eq⟩ := ScaleReady.prepare P E sep
    (label k 0) (label k 1) (label k 2) (sub X k) (label k 3) (label k 4)
    (label k 5) (label k 6) (label k 7) (jumpX (.inr (z.resume k)))
    (cellReg C) (M).m f.1 f.2 rfl code pack v (cellSave v)
    ((cellReg C).symm_apply_eq.mpr (cellRegs v).symm)
    ambient (lengthArg cfg.encoding w+i+3) cfg.a i q vacant
  refine ⟨run,prec,num,den,pos,eq.trans ?_,?_⟩
  · simp only [plan,layerPlan,I10.headWritePlan,Bool.false_eq_true,if_false,base_precision]
    simp only [q,radii,mode,f,divisors]
  · intro p away
    simp only [result,ScaleReady.preparedBank,Function.update_of_ne (away 0),
      Function.update_of_ne (away 1),Function.update_of_ne (away 2)]

/-- Install the new row table behind the J.11 callback. This entry point
uses the *real* prefix and the evaluated position. The rest of the layer
program starts at resume none, with a readable tolerance and guard
for every layer, and returns to the installed gate or advance label. -/
theorem geometric_core {I : Type} (lanes : I ↪ Ports A) (dst : I)
    (sep : ∀ i j, P i ≠ E j) (apartP : ∀ u j, lanes u ≠ P j)
    (apartE : ∀ u j, lanes u ≠ E j)
    (B : ℚ) (hB : 1 < B) (geo : cfg.encoding = .geometric B) (he : 0 < cfg.eps) (hk : cfg.k0 = 1)
    (Cpos Cquad Clayer : ℕ) (w : List Bool) (H : ℕ)
    (inv : {i : ℕ} → Prefix net i → CellStore C → (Ports A → List Symbol) → Prop)
    (clean : ∀ i < windowLength w H, ∀ (prev : Prefix net i) v bank,
      live w z.initial z.event z.caches inv prev v bank → runPrefix cfg w i = some prev →
      masked w H i z.counter bank (E 1) = [])
    (offsetRun : ∀ i < windowLength w H, ∀ v ambient, positionTrace cfg P lanes dst
      (jumpX (.inr z.positionStart)) (label none 0) (M).m Cpos Cquad w H i v ambient)
    (layers : ∀ i < windowLength w H, ∀ (prev : Prefix net i) (next : Prefix net (i+1))
        (v : CellStore C) bank, live w z.initial z.event z.caches inv prev v bank →
        runPrefix cfg w i = some prev → PEJ5WindowMachineTime.step cfg w prev = some next →
      let q := J5.rowPrecision cfg.a 1 w.length (i+1)
      let mid := readyBank P (jumpX (.inr z.positionStart) : Addr (Loop (Stage D X))) v
        (masked w H i z.counter bank) (w.length+i+3) cfg.a i q
      ∀ dest, returned lanes dst (offsetWire cfg w i) mid.stk dest →
      let prepared := ScaleReady.preparedBank E dest q 1 1
      prepared (lanes dst) = offsetWire cfg w i ++ none :: mid.stk (lanes dst) →
      (∀ j, ∃ x, PEAllocation.readPlan net cfg.eps (standardBaseline (standardModel cfg w) B)
          P (E 1) prepared j cfg.dmax = some x ∧ 0 < value x.tau.denominator ∧
          0 < x.tau.getValue ∧ (value x.storage,x.tau.getValue) =
            layerPlan net (radii cfg w i) j cfg.eps true cfg.a 1 w.length cfg.dmax i) →
      ∃ v' bank' m, m ≤ Clayer * localWork (windowLength w H) (Q cfg w H) ∧
        Runs (M).step ⟨some (jumpX (.inr (z.resume none))),(none,v),prepared⟩
          (readyBank P (if eosRow w ≤ i+1 then ctl 1 else ctl 2) v'
            (masked w H i z.counter bank') (w.length+i+3) cfg.a i q) m ∧
        inv next v' bank' ∧ (eosRow w ≤ i+1 → z.test v' = next.accepted)) :
    Driver.computes cfg (layout cfg z) w H inv (40+Cpos+Clayer) := by
  intro i hi prev next v bank link prevRun row
  rw [geom_prefix cfg w B geo hk] at prevRun
  have old : PEJ5WindowMachineTime.step cfg w prev = some next := by
    have len : lengthArg cfg.encoding w = w.length := by rw [geo,geom_length]
    simpa only [step,PEJ5WindowMachineTime.step,len,hk] using row
  let J := windowLength w H
  let Qm := Q cfg w H
  let W := localWork J Qm
  let q := J5.rowPrecision cfg.a 1 w.length (i+1)
  let am := masked w H i z.counter bank
  let pos : Addr (Loop (Stage D X)) := jumpX (.inr z.positionStart)
  let mid := readyBank P pos v am (w.length+i+3) cfg.a i q
  have fresh : mid.stk (E 1) = [] := by
    have aux (j : Fin 7) := Ne.symm (sep j 1)
    simp [mid,readyBank,atRow,UnaryProduct.config,StoredFrames.atField,StoredFrames.tapes,aux]
    exact clean i hi prev v bank link prevRun
  obtain ⟨ref,dest,f,ev,positioned,ret,_,cost,_⟩ := offsetRun i hi v am
  rw [← offsetWire_of_evaluate cfg w i ref ev] at ret
  rw [hk] at ret positioned
  change returned lanes dst (offsetWire cfg w i) mid.stk dest at ret
  have fc : f ≤ Cpos * W := by
    apply cost.trans
    apply Nat.mul_le_mul_left
    exact (Nat.le_mul_of_pos_left _ (show 0 < J from Nat.zero_lt_of_lt hi)).trans (Nat.le_add_right _ _)
  have same := return_bank P lanes dst apartP pos (label none 0) v am dest (w.length+i+3) cfg.a i q _ ret
  have vacant : (readyBank P (label none 0 : Addr (Loop (Stage D X))) v dest (w.length+i+3)
      cfg.a i q).stk (E 1) = [] := by
    rw [same]
    exact (ret.2.1 _ (fun u => Ne.symm (apartE u 1))).trans fresh
  obtain ⟨code,pack⟩ := installed cfg z none
  obtain ⟨⟨t,tc,shifted⟩,kept,plans⟩ :=
    PEAllocation.readyPlan net cfg.eps (standardBaseline (standardModel cfg w) B) P E sep
      (label none 0) (label none 1) (label none 2) (sub X none) (label none 3) (label none 4)
      (label none 5) (label none 6) (label none 7) (jumpX (.inr (z.resume none)))
      (cellReg C) (M).m rfl code pack v (cellSave v)
      ((cellReg C).symm_apply_eq.mpr (cellRegs v).symm) dest cfg.a 1 w.length cfg.dmax i he
      (baseline_nonneg cfg B hB w) vacant
  rw [same] at shifted plans kept
  have rad : radii cfg w i = windowRadius (standardBaseline (standardModel cfg w) B) (i+1) := by
    simp [radii,geo,PEJ6StandardOnlineTrajectory.standardRadius]
  obtain ⟨v',bank',g,gc,body,inv',obs⟩ := layers i hi prev next v bank link prevRun old dest ret
    ((kept _ (apartE dst)).trans ret.1) (by rw [rad]; exact plans)
  have hq : q ≤ Qm := by
    have h := rowPrecision_le_Q cfg w H (i := i+1) hi
    rw [hk] at h
    exact h
  have tb : t ≤ 40*W := by
    have b := overhead_le J H q Qm (by unfold J windowLength eosRow; omega) hq
    unfold overhead at b
    change t ≤ 1+ScaleReady.ticks q+(2*(ScaleReady.budget q 1 1).denominator.length+4) at tc
    change _ ≤ 40*W at b
    omega
  have maxEq : peak cfg.encoding w cfg.a H = Qm := by
    unfold Qm Q peak
    rw [geo,hk,geom_precision]
  have len : lengthArg cfg.encoding w = w.length := by rw [geo,geom_length]
  have eq : precision cfg.encoding w cfg.a (i+1) = q := by unfold q; rw [geo,geom_precision]
  rw [maxEq,len,eq]
  refine ⟨v',bank',_,?_,thenRun (M).step (thenRun (M).step positioned shifted) body,inv',obs⟩
  change f+t+g ≤ (40+Cpos+Clayer)*W
  change g ≤ Clayer*W at gc
  rw [add_mul,add_mul]
  omega

end CoconutDecember.PEJ5WindowMachineTime.Schedule145.Plan

namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145.Bank

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Turing EntryMachine RowPrecisionMachine MachineCost Driver Plan
open FixedWindow (headPorts HeadIndex bootPayload)
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}

/-- Disjoint banks for precision, the plan, event/output/deadline,
J.11, each physical cache, and the remaining layer work tapes. -/
abbrev Aux (net : Fin D → I4.LayerWeights d) (I K : Type) :=
  Fin 7 ⊕ Fin 3 ⊕ Fin 3 ⊕ I ⊕ HeadIndex net ⊕ K

variable {I K R Y C : Type}
local notation "A" => Aux net I K

def scheduler : Fin 7 ↪ A := ⟨Sum.inl,Sum.inl_injective⟩
def operands : Fin 3 ↪ Ports A :=
  ⟨fun i => .inr (.inr (.inl i)),by intro x y h; simpa using h⟩
def event : A := .inr (.inr (.inl 0))
def out : A := .inr (.inr (.inl 1))
def counter : A := .inr (.inr (.inl 2))
def positions : I ↪ Ports A :=
  ⟨fun i => .inr (.inr (.inr (.inr (.inl i)))),by intro x y h; simpa using h⟩
def cache : HeadIndex net ↪ A :=
  ⟨fun h => .inr (.inr (.inr (.inr (.inl h)))),by intro x y h; simpa using h⟩
def work : K ↪ Ports A :=
  ⟨fun k => .inr (.inr (.inr (.inr (.inr (.inr k))))),by intro x y h; simpa using h⟩

local notation "P" => payloadPorts (scheduler : Fin 7 ↪ A)
local notation "E" => (operands : Fin 3 ↪ Ports A)
local notation "Lanes" => (positions : I ↪ Ports A)
local notation "Slots" => cache (net := net) (I := I) (K := K)
local notation "X" => Stage D (R ⊕ Y)

theorem sep (i : Fin 7) (j : Fin 3) : P i ≠ E j := by intro h; cases h
theorem apartP (i : I) (j : Fin 7) : Lanes i ≠ P j := by intro h; cases h
theorem apartE (i : I) (j : Fin 3) : Lanes i ≠ E j := by intro h; cases h

def location (l : R) : Addr (Loop X) := jumpX (.inr (.inl l))
def layer (l : Y) : Addr (Loop X) := jumpX (.inr (.inr l))

variable [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

/-- R is the address space of the position routine. Y is the layer
program's address space. Neither depends on the window. -/
noncomputable def assemble (entry : R) (resume : Option (Fin D) → Y)
    (init : CellStore C) (test : CellStore C → Bool)
    (positionCode : R → Driver.Code (Aux net I K) (Loop (Stage D (R ⊕ Y))) (CellStore C))
    (layerCode : Y → Driver.Code (Aux net I K) (Loop (Stage D (R ⊕ Y))) (CellStore C)) : Bus D A (R ⊕ Y) C where
  slots := scheduler
  extra := E
  event := event
  out := out
  counter := counter
  initial := init
  caches := headPorts net cache
  order := Finset.univ.toList
  positionStart := .inl entry
  resume j := .inr (resume j)
  test := test
  program := Sum.elim positionCode layerCode

variable (cfg : Recognizer net) (entry : R) (resume : Option (Fin D) → Y)
    (init : CellStore C) (test : CellStore C → Bool) (positionCode : R → Driver.Code (Aux net I K) (Loop (Stage D (R ⊕ Y))) (CellStore C))
    (layerCode : Y → Driver.Code (Aux net I K) (Loop (Stage D (R ⊕ Y))) (CellStore C))

local notation "Z" => assemble entry resume init test positionCode layerCode

theorem boot_free : Driver.Layout.Free (Plan.layout cfg
    (assemble (net := net) (I := I) (K := K) entry resume init test positionCode layerCode)) := by
  have no : (event : A) ∉ headPorts net Slots := by
    rw [FixedWindow.mem_headPorts_iff]
    rintro ⟨u,e⟩
    cases e
  have b (i : A) (ne : i ≠ event) (outside : ∀ h, Slots h ≠ i) :
      bootPayload event (headPorts net Slots) i = [] := by
    have nm : i ∉ headPorts net Slots := fun m =>
      (FixedWindow.mem_headPorts_iff net Slots i).mp m |>.elim fun h eq => outside h eq
    rw [FixedWindow.bootPayload_lookup event (headPorts net Slots)
      (FixedWindow.headPorts_nodup net Slots) no i,if_neg ne,if_neg nm]
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact b (scheduler i) (by intro h; cases h) (by intro u h; cases h)
  · intro i
    change (counter : A) ≠ scheduler i
    intro h
    cases h
  · exact b counter (by intro h; cases h) (by intro u h; cases h)
  · intro k
    change k ∈ (Finset.univ : Finset (Ports A)).toList
    simp

omit [Fintype I] [Fintype K] in
theorem cache_boot (j : Fin D) (h : Fin (net j).headCount) :
    bootPayload (event (net := net) (I := I) (K := K)) (headPorts net Slots) (Slots ⟨j,h⟩) =
      StoredFrames.wire ((start (net := net)).live.caches j h).right := by
  have no : (event : A) ∉ headPorts net Slots := by
    rw [FixedWindow.mem_headPorts_iff]
    rintro ⟨u,e⟩
    cases e
  rw [FixedWindow.bootPayload_cache event (headPorts net Slots)
      (FixedWindow.headPorts_nodup net Slots) no (FixedWindow.headPorts_mem net Slots ⟨j,h⟩),
    FixedWindow.start_cache_cursor]
  rfl

variable [Fintype R] [Fintype Y] [Fintype C]

theorem position_code (l : R) :
    (Driver.machine cfg (Plan.layout cfg Z)).m (location l) = positionCode l := rfl

theorem layer_code (l : Y) :
    (Driver.machine cfg (Plan.layout cfg Z)).m (layer l) = layerCode l := rfl

end CoconutDecember.PEJ5WindowMachineTime.Schedule145.Bank

namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145.Checks

private def vacuous : Fin 0 → I4.LayerWeights 1 := Fin.elim0

private def detector (m : PositionalEncoding) (θ : ℚ) : Recognizer vacuous where
  embedding i _ := if i == 3 then -1/4 else 1
  bias j := Fin.elim0 j
  eps := 1
  a := 1
  k0 := 1
  dmax := 1
  encoding := m
  coordinate := 0
  threshold := θ

-- BOS crosses both thresholds and must not be counted. EOS is exactly
-- at the lower one. The two later feedback rows still run on a hit.
#guard answer (detector .none (-1/4)) [] 0
#guard !answer (detector .none (-1/8)) [] 0
#guard (prefixRun (detector .none (-1/4)) [] 4).map (fun r => (r.accepted,r.observations)) ==
  some (true,3)
#guard answer (detector (.geometric 2) 0) [] 1 == finiteWindowHit (detector (.geometric 2) 0) [] 1

end CoconutDecember.PEJ5WindowMachineTime.Schedule145.Checks

namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145.Driver
open Turing EntryMachine GeometricClock

variable {A X C : Type} [DecidableEq A] [Fintype A] [Fintype X] [Fintype C]
    {d D : ℕ} {net : Fin D → I4.LayerWeights d} (cfg : Recognizer net) (r : Layout A X C)

def eighthFactor (c : ℕ) := factor cfg r c * ((2*cfg.a+2)^5 + (2*cfg.a+2)^4)

/-- Uniform interface to the tape simulation. The layout, its code,
and both constants are fixed before the two raw inputs. -/
theorem outputs (valid : cfg.Valid) (ha : 1 ≤ cfg.a) (free : r.Free) (c : ℕ)
    (rows : ∀ w H, ∃ inv : {i : ℕ} → Prefix net i → CellStore C → (Ports A → List Symbol) → Prop,
      computes cfg r w H inv c) (w : List Bool) (H : ℕ) :
    let m := machine cfg r
    let J := windowLength w H
    let b := bits J (peak cfg.encoding w cfg.a H)
    let output := some [some (answer cfg w H)]
    Nonempty (TM2OutputsInTime m (windowInput w H) output (factor cfg r c * (J^2*b^5+J^4*b^4))) ∧
    Nonempty (TM2OutputsInTime m (windowInput w H) output
      (eighthFactor cfg r c * ((w.length+2)^exponent cfg.encoding+H)^8)) := by
  obtain ⟨inv,core⟩ := rows w H
  obtain ⟨t,_,run,_,_,bits,eighth⟩ := window_clock cfg r w H inv free core valid ha
  exact ⟨⟨⟨⟨t,run⟩,bits⟩⟩,⟨⟨⟨t,run⟩,eighth⟩⟩⟩

end CoconutDecember.PEJ5WindowMachineTime.Schedule145.Driver


namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145.Comparison

open Turing EntryMachine MachineCost RowPrecisionMachine ObservationMachine Driver
open PEJ3CacheRoundCodes (RationalWord)
open PEJ5FramedRowAndCache (fractionOf fractionOf_positive fractionOf_value)
open PEJ3BitSubtract (value)

/- A word bit or delimiter is already a window symbol. This adapter
changes only labels and register projections, not the physical stacks. -/
variable {A L S β Λ σ : Type} (pc : Λ → Labels L) (done : Labels L) (reg : Register S ≃ β × σ)

def translate : TM2.Stmt (Symbols (Ports A)) Λ σ → Stmt A L S
  | .push k f rest => .push k (fun v => f (reg v).2) (translate rest)
  | .pop k f rest => .pop k (fun v x => reg.symm ((reg v).1,f (reg v).2 x)) (translate rest)
  | .peek k f rest => .peek k (fun v x => reg.symm ((reg v).1,f (reg v).2 x)) (translate rest)
  | .load f rest => .load (fun v => reg.symm ((reg v).1,f (reg v).2)) (translate rest)
  | .branch f yes no => .branch (fun v => f (reg v).2) (translate yes) (translate no)
  | .goto f => .goto (fun v => pc (f (reg v).2))
  | .halt => .goto (fun _ => done)

variable (saved : β)

def embed (s : TM2.Cfg (Symbols (Ports A)) Λ σ) : Config A L S :=
  ⟨some (s.l.elim done pc),reg.symm (saved,s.var),s.stk⟩

variable [DecidableEq A]

theorem translate_aux (u : TM2.Stmt (Symbols (Ports A)) Λ σ) (v : σ) (b : Ports A → List Symbol) :
    TM2.stepAux (translate pc done reg u) (reg.symm (saved,v)) b =
      embed pc done reg saved (TM2.stepAux u v b) := by
  induction u generalizing v b with
  | push k f u ih | pop k f u ih | peek k f u ih | load f u ih =>
    simp only [translate,TM2.stepAux,Equiv.apply_symm_apply,ih]
  | branch f x y hx hy =>
    cases eq : f v <;>
      simp only [translate,TM2.stepAux,Equiv.apply_symm_apply,eq,Bool.cond_true,Bool.cond_false,hx,hy]
  | goto f => simp [translate,TM2.stepAux,embed]
  | halt => rfl

theorem translate_run (child : Λ → TM2.Stmt (Symbols (Ports A)) Λ σ)
    (host : Labels L → Stmt A L S)
    (installed : ∀ l, host (pc l) = translate pc done reg (child l)) {x y t}
    (run : Runs (TM2.step child) x y t) :
    Runs (TM2.step host) (embed pc done reg saved x) (embed pc done reg saved y) t := by
  induction t generalizing y with
  | zero => cases Option.some.inj run; rfl
  | succ t ih =>
    obtain ⟨z,prev⟩ := runs_live_prefix _ run (Nat.le_succ t)
    have last : TM2.step child z = some y := by
      unfold Runs at run
      rw [Function.iterate_succ_apply',prev] at run
      exact run
    refine thenRun _ (ih prev) ?_
    rcases z with ⟨_ | l,v,b⟩
    · contradiction
    change some (TM2.stepAux (child l) v b) = some y at last
    cases Option.some.inj last
    change some (TM2.stepAux (host (pc l)) (reg.symm (saved,v)) b) = _
    rw [installed,translate_aux]

def native (p : Fin 3 ↪ Ports A) (θ : RationalWord) :
    Fin 4 → TM2.Stmt (Symbols (Ports A)) (Fin 4) (Registers × Bool)
  | 0 => attachProductSigns (p 0) (p 1) (p 2) 1 θ.numerator.1
  | 1 => loadSigns (p 0) (p 1) 2
  | 2 => compareBits (p 0) (p 1) 2 3 (· || ·)
  | 3 => .halt

abbrev Core (C : Type) := C × Registers × Bool

def regs (C : Type) :
    Register (CellStore (Core C)) ≃ (Option Symbol × C × Option Bool) × (Registers × Bool) where
  toFun r := ((r.1,r.2.1.1,r.2.2),r.2.1.2)
  invFun s := (s.1.1,(s.1.2.1,s.2),s.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {X C : Type}

def test (s : CellStore (Core C)) : Bool := s.1.2.2

def code (p : Fin 3 ↪ Ports A) (addr : Fin 4 → Addr (Loop X)) (θ : ℚ) (i : Fin 4) :
    Code A (Loop X) (CellStore (Core C)) :=
  translate addr (ctl 1) (regs C) (native p (fractionOf θ) i)

def state (s : C) (old : Bool) (b : Option Bool) : CellStore (Core C) := ((s,reset,old),b)

/-- Run straight from the two product outputs into the deadline gate.
Only the two magnitude stacks and the saved sign cell are consumed.
No threshold test or answer bit is passed in. -/
theorem compare_to_gate (p : Fin 3 ↪ Ports A) (addr : Fin 4 → Addr (Loop X)) (θ : ℚ)
    (host : Addr (Loop X) → Code A (Loop X) (CellStore (Core C)))
    (installed : ∀ j, host (addr j) = code p addr θ j)
    (s : C) (old : Bool) (b : Option Bool) (bank : Ports A → List Symbol)
    (word : RationalWord) (pos : 0 < value word.denominator) (width : ℕ)
    (hn : word.numerator.2.length ≤ width) (hd : word.denominator.length ≤ width) :
    let t := fractionOf θ
    let result := old || decide (θ ≤ word.getValue)
    let n := max (leftMagnitude t word).length (rightMagnitude t word).length + 4
    Runs (TM2.step host)
      ⟨some (addr 0),(none,state s old b),outputStacks (p 0) (p 1) (p 2) bank t word⟩
      ⟨some (ctl 1),(none,state s result b),productStacks (p 0) (p 1) bank [] []⟩ n ∧
    n ≤ 5*width+3*(value t.numerator.2+value t.denominator)+10 := by
  intro t result n
  have h := returnedProducts_sticky (p 0) (p 1) (p 2) 0 1 2 3 (native p t)
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    bank t word old rfl rfl rfl
  have eq : thresholdLE t word = decide (θ ≤ word.getValue) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq,t,fractionOf_value] using
      thresholdLE_spec (fractionOf θ) word (fractionOf_positive θ) pos
  rw [eq] at h
  have run : Runs (TM2.step (native p t))
      ⟨some 0,(reset,old),outputStacks (p 0) (p 1) (p 2) bank t word⟩
      ⟨none,(reset,result),productStacks (p 0) (p 1) bank [] []⟩ n :=
    by
      unfold stickyProductRun at h
      exact thenRun _ (m := 1) (n := max (leftMagnitude t word).length (rightMagnitude t word).length+3) h rfl
  refine ⟨translate_run addr (ctl 1) (regs C) (none,s,b) (native p t) host installed run,?_⟩
  have bound := returnedProducts_work_le t word width hn hd
  dsimp only at bound
  unfold n
  omega

end CoconutDecember.PEJ5WindowMachineTime.Schedule145.Comparison

namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145.Comparison

open Turing EntryMachine MachineCost RowPrecisionMachine ObservationMachine Driver
open PEJ3CacheRoundCodes (RationalWord)
open PEJ5FramedRowAndCache (fractionOf fractionOf_positive fractionOf_value)
open PEJ3BitSubtract (value)
open PEJ5InlineBool (liftStmt lift_trace Linked)
open PEJ5ThresholdConstMul (productWord product_time)
open Function (update update_self update_of_ne)

variable {A L S β : Type} [DecidableEq A]

private theorem multiply (k : ℕ) (x : List Bool) (p : Option Bool ↪ Ports A)
    (lab : Option Bool ↪ Labels L) (ret : Labels L)
    (reg : Register S ≃ β × Fin (k+1) × Option Bool)
    (host : Labels L → Stmt A L S)
    (installed : ∀ i, host (lab i) = liftStmt p lab ret reg ((PEJ5ThresholdConstMul.machine k).m i))
    (s : S) (saved : β) (reg0 : reg (none,s) = (saved,0,none))
    (bank : Ports A → List Symbol) (empty : ∀ i, bank (p i) = []) :
    ∃ t ≤ 2*x.length+2*k+3, Runs (TM2.step host)
      ⟨some (lab none),(none,s),update bank (p none) (x.map some)⟩
      ⟨some ret,(none,s),update bank (p (some true)) ((productWord k x).map some)⟩ t := by
  have init : Linked p lab ret reg saved bank (initList (PEJ5ThresholdConstMul.machine k) x)
      ⟨some (lab none),(none,s),update bank (p none) (x.map some)⟩ := by
    refine ⟨rfl,(reg.symm_apply_eq.mpr reg0.symm).symm,?_,?_⟩
    · intro j
      dsimp only
      rcases j with _ | (_ | _)
      · rw [update_self]; rfl
      · rw [update_of_ne (p.injective.ne (show some false ≠ none by decide)),empty]; rfl
      · rw [update_of_ne (p.injective.ne (show some true ≠ none by decide)),empty]; rfl
    · exact fun h away => update_of_ne (Ne.symm (away none)) _ _
  obtain ⟨r⟩ := product_time k x
  obtain ⟨⟨l,v,b⟩,run,hl,hv,hb,ha⟩ := lift_trace p lab ret reg (PEJ5ThresholdConstMul.machine k).m host installed
    saved bank init r.steps (z := haltList (PEJ5ThresholdConstMul.machine k) (productWord k x)) r.evals_in_steps
  dsimp only at hb ha
  change l = some ret at hl
  change v = reg.symm (saved,0,none) at hv
  rw [← reg0,reg.symm_apply_apply] at hv
  have eq : b = update bank (p (some true)) ((productWord k x).map some) := by
    funext h
    by_cases ex : ∃ j, p j = h
    · obtain ⟨j,rfl⟩ := ex
      rw [hb]
      rcases j with _ | (_ | _)
      · rw [update_of_ne (p.injective.ne (show none ≠ some true by decide)),empty]; rfl
      · rw [update_of_ne (p.injective.ne (show some false ≠ some true by decide)),empty]; rfl
      · rw [update_self]; rfl
    · push Not at ex
      exact (ha h ex).trans (update_of_ne (Ne.symm (ex _)) _ _).symm
  subst l v b
  exact ⟨r.steps,r.steps_le_m,run⟩

abbrev Scratch (a b : ℕ) (Y : Type) := Fin (a+1) × Fin (b+1) × Y

variable {Y X : Type}

def pickLeft (a b : ℕ) (Y : Type) :
    Register (CellStore (Core (Scratch a b Y))) ≃
      (Option Symbol × Fin (b+1) × Y × Registers × Bool) × Fin (a+1) × Option Bool where
  toFun | (u,((i,j,y),r,h),x) => ((u,j,y,r,h),i,x)
  invFun | ((u,j,y,r,h),i,x) => (u,((i,j,y),r,h),x)
  left_inv _ := rfl
  right_inv _ := rfl

def pickRight (a b : ℕ) (Y : Type) :
    Register (CellStore (Core (Scratch a b Y))) ≃
      (Option Symbol × Fin (a+1) × Y × Registers × Bool) × Fin (b+1) × Option Bool where
  toFun | (u,((i,j,y),r,h),x) => ((u,i,y,r,h),j,x)
  invFun | ((u,i,y,r,h),j,x) => (u,((i,j,y),r,h),x)
  left_inv _ := rfl
  right_inv _ := rfl

def left (p : Fin 6 ↪ Ports A) : Option Bool ↪ Ports A where
  toFun | none => p 3 | some false => p 5 | some true => p 0
  inj' := by
    rintro (_ | (_|_)) (_ | (_|_)) e <;> first | rfl | exact (p.injective.ne (by decide) e).elim

def right (p : Fin 6 ↪ Ports A) : Option Bool ↪ Ports A where
  toFun | none => p 4 | some false => p 5 | some true => p 1
  inj' := by
    rintro (_ | (_|_)) (_ | (_|_)) e <;> first | rfl | exact (p.injective.ne (by decide) e).elim

def outputs (p : Fin 6 ↪ Ports A) : Fin 3 ↪ Ports A :=
  (⟨fun j : Fin 3 => j.castLE (by decide : 3 ≤ 6),
    fun _ _ h => Fin.ext (congrArg (fun j : Fin 6 => j.val) h)⟩ : Fin 3 ↪ Fin 6).trans p

def operands (p : Fin 6 ↪ Ports A) (bank : Ports A → List Symbol) (w : RationalWord) :=
  update (update (update bank (p 2) (some w.numerator.1 :: bank (p 2)))
    (p 4) (w.numerator.2.map some)) (p 3) (w.denominator.map some)


def c₁ (θ : ℚ) := value (fractionOf θ).numerator.2
def c₂ (θ : ℚ) := value (fractionOf θ).denominator
abbrev Store (θ : ℚ) (Y : Type) := CellStore (Core (Scratch (c₁ θ) (c₂ θ) Y))

/-- Signed numerator bits and a positive denominator copied from the
observed coordinate. Ports 0/1 are the outputs, 2 is the sign, 3/4 are
the two source magnitudes and 5 is shared temporary space. -/
theorem words_to_gate (θ : ℚ) (p : Fin 6 ↪ Ports A)
    (l r : Option Bool ↪ Addr (Loop X)) (cmp : Fin 4 → Addr (Loop X))
    (host : Addr (Loop X) → Code A (Loop X) (Store θ Y))
    (ml : ∀ i, host (l i) = liftStmt (left p) l (r none) (pickLeft (c₁ θ) (c₂ θ) Y)
      ((PEJ5ThresholdConstMul.machine (c₁ θ)).m i))
    (mr : ∀ i, host (r i) = liftStmt (right p) r (cmp 0) (pickRight (c₁ θ) (c₂ θ) Y)
      ((PEJ5ThresholdConstMul.machine (c₂ θ)).m i))
    (mc : ∀ i, host (cmp i) = code (outputs p) cmp θ i)
    (v : Y) (old : Bool) (bank : Ports A → List Symbol) (empty : ∀ j, bank (p j) = [])
    (word : RationalWord) (pos : 0 < value word.denominator) (width : ℕ)
    (hn : word.numerator.2.length ≤ width) (hd : word.denominator.length ≤ width) :
    let s : Scratch (c₁ θ) (c₂ θ) Y := (0,0,v)
    ∃ t ≤ 5*width + 3*(c₁ θ+c₂ θ) + 10, Runs (TM2.step host)
      ⟨some (l none),(none,state s old none),operands p bank word⟩
      ⟨some (ctl 1),(none,state s (old || decide (θ ≤ word.getValue)) none),bank⟩ t := by
  intro s
  let sign := update bank (p 2) (some word.numerator.1 :: bank (p 2))
  let a := update sign (p 4) (word.numerator.2.map some)
  let b := update sign (p 0) ((leftMagnitude (fractionOf θ) word).map some)
  have ne (i j : Fin 6) (h : i ≠ j) : p i ≠ p j := p.injective.ne h
  have ea : ∀ j, a (left p j) = [] := by
    rintro (_|(_|_))
    · change a (p 3) = []
      simp [a,sign,p.injective.eq_iff,empty]
    · change a (p 5) = []
      simp [a,sign,p.injective.eq_iff,empty]
    · change a (p 0) = []
      simp [a,sign,p.injective.eq_iff,empty]
  have eb : ∀ j, b (right p j) = [] := by
    rintro (_|(_|_))
    · change b (p 4) = []
      simp [b,sign,p.injective.eq_iff,empty]
    · change b (p 5) = []
      simp [b,sign,p.injective.eq_iff,empty]
    · change b (p 1) = []
      simp [b,sign,p.injective.eq_iff,empty]
  obtain ⟨j,cj,hj⟩ := multiply (c₁ θ) word.denominator (left p) l (r none)
    (pickLeft (c₁ θ) (c₂ θ) Y) host ml (state s old none) (none,0,v,reset,old) rfl a ea
  obtain ⟨k,ck,hk⟩ := multiply (c₂ θ) word.numerator.2 (right p) r (cmp 0)
    (pickRight (c₁ θ) (c₂ θ) Y) host mr (state s old none) (none,0,v,reset,old) rfl b eb
  have mid : update a (left p (some true)) ((productWord (c₁ θ) word.denominator).map some) =
      update b (right p none) (word.numerator.2.map some) :=
    Function.update_comm (ne 4 0 (by decide)) _ _ _
  rw [mid] at hj
  obtain ⟨hc,_⟩ := compare_to_gate (outputs p) cmp θ host mc s old none bank word pos width hn hd
  have stop : productStacks (outputs p 0) (outputs p 1) bank [] [] = bank := by
    change update (update bank (p 0) []) (p 1) [] = bank
    have clean (i : Fin 6) : update bank (p i) [] = bank := by
      rw [← empty i,Function.update_eq_self]
    rw [clean,clean]
  rw [stop] at hc
  refine ⟨_,?_,thenRun _ (thenRun _ hj hk) hc⟩
  have bound := returnedProducts_work_le (fractionOf θ) word width hn hd
  dsimp only at bound
  unfold c₁ c₂ at *
  omega


abbrev Labels₃ := Option Bool ⊕ Option Bool ⊕ Fin 4

def firstMul (atPC : Labels₃ ↪ Addr (Loop X)) : Option Bool ↪ Addr (Loop X) :=
  (⟨Sum.inl,Sum.inl_injective⟩ : Option Bool ↪ Labels₃).trans atPC

def secondMul (atPC : Labels₃ ↪ Addr (Loop X)) : Option Bool ↪ Addr (Loop X) :=
  (⟨fun j => Sum.inr (Sum.inl j),fun _ _ e => Sum.inl.inj (Sum.inr.inj e)⟩ :
    Option Bool ↪ Labels₃).trans atPC

def checkPC (atPC : Labels₃ ↪ Addr (Loop X)) (j : Fin 4) := atPC (.inr (.inr j))

def instructions (θ : ℚ) (p : Fin 6 ↪ Ports A) (atPC : Labels₃ ↪ Addr (Loop X)) :
    Labels₃ → Code A (Loop X) (Store θ Y)
  | .inl i => liftStmt (left p) (firstMul atPC) (secondMul atPC none)
      (pickLeft (c₁ θ) (c₂ θ) Y) ((PEJ5ThresholdConstMul.machine (c₁ θ)).m i)
  | .inr (.inl i) => liftStmt (right p) (secondMul atPC) (checkPC atPC 0)
      (pickRight (c₁ θ) (c₂ θ) Y) ((PEJ5ThresholdConstMul.machine (c₂ θ)).m i)
  | .inr (.inr i) => code (outputs p) (checkPC atPC) θ i

open PEJ3CacheRoundCodes (wordCells)
open PEJ3ScoreTape (Cell)

variable [Fintype A] [Fintype X] [Fintype Y]
    {d D : ℕ} {net : Fin D → I4.LayerWeights d}

/-- Specialize to the last hidden vector of this actual step. All
three input stacks must contain the selected word's fields. Copying
those fields out of the hidden tape belongs to the layer return. -/
theorem observed_step (cfg : Recognizer net)
    (r : Driver.Layout A X (Core (Scratch (c₁ cfg.threshold) (c₂ cfg.threshold) Y)))
    (p : Fin 6 ↪ Ports A) (atPC : Labels₃ ↪ Addr (Loop X))
    (installed : ∀ j, (Driver.machine cfg r).m (atPC j) = instructions cfg.threshold p atPC j)
    (w : List Bool) {i : ℕ} (prev : Prefix net i) (next : Prefix net (i+1))
    (row : step cfg w prev = some next) (watch : eosRow w ≤ i+1)
    (words : Fin d → RationalWord) (past tail : List Cell)
    (hden : ∀ j, 0 < value (words j).denominator)
    (hidden : next.live.hidden = some ⟨past,wordCells words ++ Cell.endRows :: tail⟩)
    (v : Y) (bank : Ports A → List Symbol) (empty : ∀ j, bank (p j) = [])
    (width : ℕ) (hn : (words cfg.coordinate).numerator.2.length ≤ width)
    (hd : (words cfg.coordinate).denominator.length ≤ width) :
    let θ := cfg.threshold
    let s : Scratch (c₁ θ) (c₂ θ) Y := (0,0,v)
    ∃ t ≤ 5*width + 3*(c₁ θ+c₂ θ) + 10, Runs (Driver.machine cfg r).step
      ⟨some (firstMul atPC none),(none,state s prev.accepted none),
        operands p bank (words cfg.coordinate)⟩
      ⟨some (ctl 1),(none,state s next.accepted none),bank⟩ t := by
  have accepted : next.accepted = (prev.accepted ||
      decide (cfg.threshold ≤ (words cfg.coordinate).getValue)) := by
    unfold step at row
    obtain ⟨live,_,rest⟩ := Option.bind_eq_some_iff.mp row
    simp only [if_pos watch,bind] at rest
    obtain ⟨src,hsrc,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨seen,hseen,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj rest
    change live.hidden = _ at hidden
    cases Option.some.inj (hidden.symm.trans hsrc)
    have read := compareHidden_words cfg.coordinate (fractionOf cfg.threshold) words hden past tail
    unfold observe at hseen
    cases Option.some.inj (read.symm.trans hseen)
    have le : thresholdLE (fractionOf cfg.threshold) (words cfg.coordinate) =
        decide (cfg.threshold ≤ (words cfg.coordinate).getValue) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq,fractionOf_value] using
        thresholdLE_spec (fractionOf cfg.threshold) (words cfg.coordinate)
          (fractionOf_positive cfg.threshold) (hden cfg.coordinate)
    rw [← le]
  rw [accepted]
  exact words_to_gate cfg.threshold p (firstMul atPC) (secondMul atPC) (checkPC atPC)
    (Driver.machine cfg r).m (fun j => installed (.inl j)) (fun j => installed (.inr (.inl j)))
    (fun j => installed (.inr (.inr j))) v prev.accepted bank empty (words cfg.coordinate)
    (hden _) width hn hd


private abbrev TestPort := Fin 7 ⊕ Fin 6 ⊕ Fin 3

private def exercise (θ : ℚ) (word : RationalWord) (old expected : Bool) : Bool := Id.run do
  let p : Fin 6 ↪ Ports TestPort :=
    ⟨fun i => .inr (.inr (.inl i)),by intro x y e; simpa using e⟩
  let slots : Fin 7 ↪ TestPort := ⟨Sum.inl,Sum.inl_injective⟩
  let entry : Labels₃ ↪ Addr (Loop Labels₃) :=
    ⟨jumpX,by intro x y e; simpa [jumpX,reach,FixedWindow.rowLabel,FixedWindow.row,
      Installed.resume,here] using e⟩
  let initial := state (0,0,()) old none (C := Scratch (c₁ θ) (c₂ θ) Unit)
  let ext := instructions θ p entry (Y := Unit)
  let loop := loopCode slots (.inr (.inr 2)) (.inl none) test ext
  let host := FixedWindow.machine (.inr (.inr 0)) (.inr (.inr 1)) (boot 0) initial [] []
    (Installed.codeAt 1 (payloadPorts slots) (here (.inl 0)) (Driver.instructions .none 1 slots loop))
  let bank : Ports TestPort → List Symbol := fun k =>
    match k with | .inl _ => [none,some true] | .inr _ => []
  let mut st : Config TestPort (FixedWindow.Control (Driver.PC (Loop Labels₃))) (Store θ Unit) :=
    ⟨some (firstMul entry none),(none,initial),operands p bank word⟩
  let width := max word.numerator.2.length word.denominator.length
  for _ in [:5*width+3*(c₁ θ+c₂ θ)+11] do
    if st.l == some (ctl 1) then
      return test st.var.2 == expected && (List.finRange 6).all (fun i => (st.stk (p i)).isEmpty)
        && st.stk (.inl .word) == [none,some true]
    let some next := host.step st | return false
    st := next
  return false

#guard exercise (1/2) ⟨(false,[false,true,false]),[false,false,true,false]⟩ false true
#guard exercise 0 ⟨(true,[false,false]),[true,false]⟩ false true
#guard exercise (-1/2) ⟨(true,[true]),[true]⟩ false false
#guard exercise (-1/2) ⟨(true,[true]),[true]⟩ true true

end CoconutDecember.PEJ5WindowMachineTime.Schedule145.Comparison


namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145.Driver

open Turing MachineCost EntryMachine RowPrecisionMachine GeometricClock
open FixedWindow (rowLabel exitLabel)

variable {A X C : Type} [DecidableEq A] [Fintype A] [Fintype X] [Fintype C]
    {d D : ℕ} {net : Fin D → I4.LayerWeights d} (cfg : Recognizer net) (r : Layout A X C)
    (w : List Bool) (H : ℕ)

local notation "P" => payloadPorts r.slots
local notation "CallerCode" => r.driver cfg.encoding cfg.a
local notation "Body" => Installed.codeAt 1 P (here (Sum.inl 0)) CallerCode
local notation "M" => FixedWindow.machine r.event r.out (boot 0) r.initial r.caches r.order Body
local notation "J" => windowLength w H
local notation "W" => localWork J (peak cfg.encoding w cfg.a H)

def checkpoint₀ : (M).Cfg :=
  atRow P (rowLabel seed) r.initial (seedBank w H r.event r.caches) 0
    (base cfg.encoding w+1) cfg.a 0

def transition (c : ℕ) (path : ℕ → (M).Cfg) (i : ℕ) : Prop :=
  ∃ (v : CellStore C) (bank : Ports A → List Symbol),
    let z := base cfg.encoding w + (i+1)
    path i = atRow P (rowLabel seed) v bank 0 z cfg.a i ∧
    ∃ t ≤ c*W, Runs (M).step
      (readyBank P (reach (.inl 0)) v bank z cfg.a i (precision cfg.encoding w cfg.a (i+1)))
      (path (i+1)) t

variable (inv : {i : ℕ} → Prefix net i → CellStore C → (Ports A → List Symbol) → Prop)

/-- A single, compatible family of checkpoints for the actual prefix.
Updating the new endpoint leaves *both* ends of each earlier hop fixed. -/
theorem path_of_prefix (free : r.Free) {c : ℕ} (core : computes cfg r w H inv c)
    {n : ℕ} (hn : n ≤ J) (out : Prefix net n) (eval : prefixRun cfg w n = some out) :
    ∃ path : ℕ → (M).Cfg, path 0 = checkpoint₀ cfg r w H ∧
      (∀ i < n, transition cfg r w H (40+c) path i) ∧
      boundary cfg r w H inv out (path n) := by
  induction n with
  | zero =>
    cases Option.some.inj eval
    refine ⟨fun _ => checkpoint₀ cfg r w H,rfl,by simp,?_⟩
    have eq : base cfg.encoding w+1 = lengthArg cfg.encoding w+0+3 := by
      have := length_eq cfg.encoding w
      omega
    unfold checkpoint₀
    rw [eq]
    exact boundary_start cfg r w H inv
  | succ i ih =>
    rw [prefixRun] at eval
    obtain ⟨prev,hp,row⟩ := Option.bind_eq_some_iff.mp eval
    obtain ⟨path,initial,past,link⟩ := ih (Nat.le_of_lt hn) prev hp
    have shape := link
    have hi : i < J := hn
    simp only [boundary,if_pos hi] at shape
    obtain ⟨v,bank,_,_,eq⟩ := shape
    rw [eq] at link
    obtain ⟨dst,t,run,rep,cost⟩ := after_precision cfg r w H inv free core i hi prev out v _ row link
    refine ⟨Function.update path (i+1) dst,by erw [Function.update_of_ne (Nat.succ_ne_zero i).symm,initial],
      ?_,by erw [Function.update_self]; exact rep⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|lt
    · subst j
      have len : base cfg.encoding w + (i+1) = lengthArg cfg.encoding w+i+3 := by
        have := length_eq cfg.encoding w
        omega
      refine ⟨v,starting w H i r.event r.counter r.caches bank,?_,t,cost,?_⟩
      · erw [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self i)),len,eq]
      · erw [Function.update_self,len]
        exact run
    · have earlier := past j lt
      unfold transition at earlier ⊢
      erw [Function.update_of_ne (Nat.ne_of_lt hj),
        Function.update_of_ne (Nat.ne_of_lt (Nat.succ_lt_succ lt))]
      exact earlier

/-- Unbundled form of T5UniformSingleTape.Replay.Continuations.
The target bit is uniquely identified by answer_iff and the reference
runOnline over the actual events. Only the post-precision part is priced. -/
theorem continuations (valid : cfg.Valid) (free : r.Free) {c : ℕ}
    (core : computes cfg r w H inv c) :
    ∃ path : ℕ → (M).Cfg, path 0 = checkpoint₀ cfg r w H ∧
      (∀ i < J, transition cfg r w H (40+c) path i) ∧
      (path J).l = some (exitLabel (answer cfg w H)) := by
  obtain ⟨result,_,eval,_⟩ := prefix_spec cfg w valid J
  obtain ⟨path,initial,steps,final⟩ := path_of_prefix cfg r w H inv free core le_rfl result eval
  refine ⟨path,initial,steps,?_⟩
  simp only [boundary,lt_self_iff_false,if_false] at final
  simp only [answer,eval,Option.map_some,Option.getD_some]
  exact final

end CoconutDecember.PEJ5WindowMachineTime.Schedule145.Driver

namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145.Plan
open Turing EntryMachine MachineCost RowPrecisionMachine Driver GeometricClock
open PEJ5FramedRowAndCache (fractionOf)
open PEJ3CacheRoundCodes (encodeRational)
open Function (update)

/-- Even without a position subroutine the consumer sees the same
rational-frame interface. The operand is fixed and the continuation
can be a NoPE layer's scale block or a zero-depth return. -/
def noOffset {A X C : Type} (dst : Ports A) (next : Addr (Loop X)) : Code A (Loop X) (CellStore C) :=
  RawEmbedding.literal dst (StoredFrames.wire (encodeRational (fractionOf 0)) ++ [none])
    (.goto (fun _ => next))

theorem none_ready {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {A X C : Type} [DecidableEq A] [Fintype A] [Fintype X] [Fintype C]
    (cfg : Recognizer net) (mode : cfg.encoding = .none) (z : Bus D A X C)
    (dst : Ports A) (apart : ∀ j, dst ≠ payloadPorts z.slots j)
    (next : Addr (Loop (Stage D X))) (code : z.program z.positionStart = noOffset dst next)
    (w : List Bool) (i : ℕ) (v : CellStore C) (bank : Ports A → List Symbol) :
    let b := lengthArg cfg.encoding w+i+3
    let q := precision cfg.encoding w cfg.a (i+1)
    let p := payloadPorts z.slots
    let m := Driver.machine cfg (layout cfg z)
    let src := readyBank p (jumpX (.inr z.positionStart) : Addr (Loop (Stage D X))) v bank b cfg.a i q
    let wire := StoredFrames.wire (encodeRational (fractionOf
      ((position cfg w).referenceOffset cfg.a 1 (lengthArg cfg.encoding w) i)))
    let dest := update src.stk dst (wire ++ none :: src.stk dst)
    Runs m.step src (readyBank p next v dest b cfg.a i q) 1 ∧
      (∀ j, j ≠ dst → dest j = src.stk j) := by
  intro b q p m src wire dest
  have hz : wire = StoredFrames.wire (encodeRational (fractionOf 0)) := by
    simp [wire,position,mode,PEJ5FramedOnlineEvaluator.Position.referenceOffset,
      PEJ5FramedOnlineEvaluator.Position.offset]
  let lanes : Unit ↪ Ports A := ⟨fun _ => dst,fun _ _ _ => rfl⟩
  have ret : returned lanes () wire src.stk dest :=
    ⟨Function.update_self ..,fun _ out => Function.update_of_ne (out ()) _ _,
      fun _ => ⟨wire,Function.update_self ..⟩⟩
  have same := return_bank p lanes () (fun _ j => apart j) (jumpX (.inr z.positionStart)) next
    v bank dest b cfg.a i q wire ret
  refine ⟨?_,fun _ h => Function.update_of_ne h _ _⟩
  rw [same]
  change some (TM2.stepAux (m.m (jumpX (.inr z.positionStart))) (none,v) src.stk) = _
  have pc : m.m (jumpX (.inr z.positionStart)) = noOffset dst next :=
    (program_at cfg z z.positionStart).trans code
  rw [pc,noOffset]
  have jump := RawEmbedding.literal_exec dst
    (StoredFrames.wire (encodeRational (fractionOf 0)) ++ [none])
    (.goto (fun _ => next)) (none,v) src.stk
  apply congrArg some
  apply jump.trans
  simp only [TM2.stepAux,dest,hz,List.append_assoc,List.singleton_append]

end CoconutDecember.PEJ5WindowMachineTime.Schedule145.Plan

namespace CoconutDecember.PEJ5WindowMachineTime.Schedule145.Driver

open Turing EntryMachine MachineCost
open PETagFrames (StackMap)
open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalDivider PEJ3FixedTape PEJ3FixedTape.GridPreparedToLoopTM

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d} {A X C β B : Type}
    [DecidableEq A] [Fintype A] [Fintype X] [Fintype C]
    (cfg : Recognizer net) (r : Layout A X C) {tm : FinTM2}

/-- Run the published prepared divider in the row's actual table.
The source is linked to raw (not ambient). The floor output and
the time bound use one receipt. The numerator and denominator still
have to be produced by the upstream weighted sums. -/
theorem prepared_floor
    (alphabet : ∀ k, WindowAlphabet.Alphabet (tm.Γ k))
    (port : tm.K ↪ Ports A) (pc : tm.Λ ↪ Addr (Loop X)) (ret : Addr (Loop X))
    (reg : CellStore C ≃ B × tm.σ) (savedHost : B) (bank₀ : Ports A → List Symbol)
    (installed : ∀ l, (machine cfg r).m (pc l) =
      WindowAlphabet.compile alphabet port pc ret reg (tm.m l))
    (prep : GridDividerPrepTM.Host tm β)
    (divider : GridDividerResetTM.Host tm β) (trial : GridDividerFeedTM.TrialLink divider.feed)
    (enter : ∀ borrow, trial.labels (.halt,borrow) = divider.labels (.rewind .wide borrow))
    (floor : GridFloorTM.Host tm β)
    (toLoop : Link prep divider.feed) (toFloor : GridDividerToFloorTM.Link divider.feed floor)
    (saved : β) (num den : List Bool) (positive : 0 < PEJ3BitSubtract.value den)
    (np nt sp st dp ds wp ws tp ts rp rs qp qt op ot : List Cell) (ambient raw : StackMap tm)
    (matched : prep.wire.Matches ambient raw (GridDividerPrepTM.frames
      ⟨.copy,Prepare.ready sp den st,⟨.origin::dp,ds⟩,⟨.origin::wp,ws⟩,
        ⟨.origin::tp,ts⟩,⟨.origin::rp,rs⟩⟩))
    (offered : ∀ p : Offered, ambient (divider.feed.wire.port p.feed) =
      (GridDividerFeedTM.frames
        (initialStream ⟨.copy,Prepare.ready sp den st,⟨.origin::dp,ds⟩,⟨.origin::wp,ws⟩,
          ⟨.origin::tp,ts⟩,⟨.origin::rp,rs⟩⟩ ⟨np,num.map Cell.bit ++ .stop::nt⟩ ⟨.origin::qp,qt⟩)
        p.feed).map (divider.feed.wire.encode p.feed))
    (prepPast : ∀ p, prep.wire.port p ≠ floor.wire.port .outLeft)
    (prepHead : ∀ p, prep.wire.port p ≠ floor.wire.port .outRight)
    (loopPast : ∀ p, divider.feed.wire.port p ≠ floor.wire.port .outLeft)
    (loopHead : ∀ p, divider.feed.wire.port p ≠ floor.wire.port .outRight)
    (hPast : ambient (floor.wire.port .outLeft) = op.map (floor.wire.encode .outLeft))
    (hHead : ambient (floor.wire.port .outRight) = ot.map (floor.wire.encode .outRight))
    (src : (machine cfg r).Cfg) :
    let setup : Prepare.Config := ⟨.copy,Prepare.ready sp den st,⟨.origin::dp,ds⟩,⟨.origin::wp,ws⟩,
      ⟨.origin::tp,ts⟩,⟨.origin::rp,rs⟩⟩
    let divisorInput : Cursor := ⟨np,num.map Cell.bit ++ .stop::nt⟩
    let output := PEJ3ScoreTape.encodeWord (PEJ3SignedFloor.floorBits (toFloor.negative saved) num den)
    WindowAlphabet.Linked alphabet port pc ret reg savedHost bank₀
      (GridDividerPrepTM.cfg prep saved setup raw) src →
    ∃ receipt beforeFloor last ticks dst,
      runPreparedStopped (toFloor.negative saved) setup divisorInput ⟨.origin::qp,qt⟩ ⟨op,ot⟩ =
        some receipt ∧ receipt.result.floor.output = ⟨output.reverse++op,ot.drop output.length⟩ ∧
      floor.wire.Matches beforeFloor last (GridFloorTM.frames receipt.result.floor) ∧
      ticks ≤ 3*den.length+6+num.length*(14*den.length+22)+receipt.result.floorWork.ticks+3 ∧
      Runs tm.step (GridDividerPrepTM.cfg prep saved setup raw)
        (GridFloorTM.cfg floor saved receipt.result.floor last) ticks ∧
      Runs (machine cfg r).step src dst ticks ∧
      WindowAlphabet.Linked alphabet port pc ret reg savedHost bank₀
        (GridFloorTM.cfg floor saved receipt.result.floor last) dst := by
  intro setup divisorInput output source
  obtain ⟨receipt,before,last,ticks,physical,word,final,bound,trace⟩ :=
    GridPreparedToLoopTM.run_prepared_framed prep divider trial enter floor toLoop toFloor
      saved num den positive np nt sp st dp ds wp ws tp ts rp rs qp qt op ot ambient raw
      matched offered prepPast prepHead loopPast loopHead hPast hHead
  obtain ⟨dst,run,link⟩ := WindowAlphabet.run tm alphabet port pc ret reg savedHost bank₀
    (machine cfg r).m installed source (z := GridFloorTM.cfg floor saved receipt.result.floor last)
      (n := ticks) trace
  exact ⟨receipt,before,last,ticks,dst,physical,word,final,bound,trace,run,link⟩

end CoconutDecember.PEJ5WindowMachineTime.Schedule145.Driver
