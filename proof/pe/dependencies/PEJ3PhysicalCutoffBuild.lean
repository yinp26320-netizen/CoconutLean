import PEJ3PhysicalWeightReplay

/-! Generate the signed cutoff from the little-endian denominator and
precision words. The arithmetic path uses Boolean shift-and-add, trims the
whole raw product and chooses the sign by inspecting the trimmed word.
Replay uses the supplied coefficient cursor. Its natural-degree control
decodes the precision word separately from the cutoff arithmetic. -/
namespace CoconutDecember.PEJ3PhysicalCutoffBuild

open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul mul_value mulScans mul_length_le)
open PEJ3WeightBitCost (trimBits trimBitsScans trimBits_spec)
open PEJ3PhysicalTableBuild (build trimBits_eq_encode)
open PEJ3ScoreBitInput (SignedWord decodeSigned encodeSigned encodeSigned_value)
open PEJ3WeightEncode (encode encode_value)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows readWord readWord_frame)

def cutoffBits (d b : List Bool) : SignedWord :=
  let magnitude := trimBits (mul d b)
  (!magnitude.isEmpty, magnitude)

private theorem signedMagnitude_neg (n : Nat) :
    (!(encode n).isEmpty, encode n) = encodeSigned (-(n : Int)) := by
  cases n with
  | zero => rfl
  | succ n =>
    have hNeg : -(↑(n+1) : Int) < 0 := by omega
    cases hWord : encode (n+1) with
    | nil =>
      have hValue := congrArg value hWord
      rw [encode_value] at hValue
      change n+1 = 0 at hValue
      omega
    | cons low high =>
      have hSign : decide (-(↑(n+1) : Int) < 0) = true := decide_eq_true hNeg
      change (true, low :: high) = (decide (-(↑(n+1) : Int) < 0), encode (-(↑(n+1) : Int)).natAbs)
      rw [hSign, Int.natAbs_neg, Int.natAbs_natCast, hWord]

theorem cutoffBits_eq (d b : List Bool) :
    cutoffBits d b = encodeSigned (-(value b : Int)*(value d : Int)) := by
  have hProduct : -(value b : Int)*(value d : Int) = -(↑(value d*value b) : Int) := by
    push_cast
    ring
  rw [cutoffBits, trimBits_eq_encode, mul_value, hProduct]
  exact signedMagnitude_neg _

theorem cutoffBits_value (d b : List Bool) :
    decodeSigned (cutoffBits d b) = -(value b : Int)*(value d : Int) := by
  rw [cutoffBits_eq, encodeSigned_value]

theorem cutoffBits_canonical (d b : List Bool) :
    PEJ3BinaryWidths.Canonical (cutoffBits d b).2 :=
  (trimBits_spec (mul d b)).2.1

theorem cutoffBranch (d b : List Bool) (score : SignedWord) :
    PEJ3WeightBitCost.weightBranchBits score (cutoffBits d b) =
      if decodeSigned score = 0 then .unitWeight
      else if decodeSigned score < -(value b : Int)*(value d : Int) then .cutoff else .taylor := by
  rw [PEJ3WeightBitCost.weightBranchBits_eq, cutoffBits_value]

/-- This is the shift/add and trim meter, plus the single list-head
inspection that chooses the sign of the trimmed magnitude. -/
def cutoffScans (d b : List Bool) : Nat :=
  mulScans d b + trimBitsScans (mul d b) + 1

/-- Prepare the cutoff once and use it for every score in the existing
replay. The coefficient table is supplied at its origin. -/
def replayWithCutoff (d b : List Bool) (M : Nat) (table finished : Cursor) :
    Option PEJ3PhysicalWeightReplay.Result :=
  PEJ3PhysicalWeightReplay.replay (value b) M (cutoffBits d b) table finished

theorem replayWithCutoff_framed (d b : List Bool) (M : Nat) (words : List SignedWord)
    (hM : 6*value b+2 ≤ M) (hneg : ∀ w ∈ words, decodeSigned w ≤ 0) :
    replayWithCutoff d b M (build d M).tape
      ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ =
      some (PEJ3PhysicalWeightReplay.framedReplay (value b) M (cutoffBits d b) d words) :=
  PEJ3PhysicalWeightReplay.replay_framed (value b) M (cutoffBits d b) d words hM hneg

/-- The actual generated cutoff supplies the hypothesis of the existing
weight theorem. The only precision bound is the table-degree condition. -/
theorem replay_weights_fromCutoff (d b : List Bool) (M : Nat) (words : List SignedWord)
    (hM : 6*value b+2 ≤ M) (hneg : ∀ w ∈ words, decodeSigned w ≤ 0)
    {result : PEJ3PhysicalWeightReplay.Result}
    (h : replayWithCutoff d b M (build d M).tape
      ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ = some result) :
    result.stream.weights = words.map (fun w =>
      PEJ3WeightWords.word (value b) (decodeSigned w) (value d) M) :=
  PEJ3PhysicalWeightReplay.replay_weights (value b) M (cutoffBits d b) d words hM hneg
    (cutoffBits_value d b) h

theorem replay_values_fromCutoff (d b : List Bool) (M : Nat) (words : List SignedWord)
    (hM : 6*value b+2 ≤ M) (hneg : ∀ w ∈ words, decodeSigned w ≤ 0) (hD : 0 < value d)
    {result : PEJ3PhysicalWeightReplay.Result}
    (h : replayWithCutoff d b M (build d M).tape
      ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ = some result) :
    result.stream.weights.map (fun bits => (value bits : ℚ)/(value result.cap : ℚ)) =
      words.map (fun w => J2.rationalExp (value b) ((decodeSigned w : ℚ)/(value d : ℚ))) :=
  PEJ3PhysicalWeightReplay.replay_values (value b) M (cutoffBits d b) d words hM hneg
    (cutoffBits_value d b) hD h

/-- Count the optional ripple-add visits of the existing multiplication.
A zero multiplier bit contributes only to the separate control charge. -/
def additionScans (d : List Bool) : List Bool → Nat
  | [] => 0
  | bit :: rest =>
    additionScans d rest +
      if bit then PEJ3BitAdd.addScans d (false :: PEJ3BitMultiply.mul d rest) else 0

theorem mulScans_split (d b : List Bool) :
    PEJ3BitMultiply.mulScans d b = 3*b.length+additionScans d b := by
  induction b with
  | nil => rfl
  | cons bit rest ih =>
      simp only [PEJ3BitMultiply.mulScans, additionScans, ih,
        List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem oneAdditionScans_le (d rest : List Bool) :
    PEJ3BitAdd.addScans d (false :: PEJ3BitMultiply.mul d rest) ≤ d.length+2*(rest.length+1) := by
  have hm := PEJ3BitMultiply.mul_length_le d rest
  have ha := PEJ3BitAdd.add_length_le d (false :: PEJ3BitMultiply.mul d rest)
  rw [PEJ3BitAdd.add_scans]
  simp only [List.length_cons] at ha
  omega

/-- The number of true multiplier positions bounds the number of
ripple-add calls. Each call uses the actual corresponding shifted word. -/
theorem additionScans_le (d b : List Bool) :
    additionScans d b ≤ (b.filter id).length*(d.length+2*b.length) := by
  induction b with
  | nil => simp [additionScans]
  | cons bit rest ih =>
      have hLe : d.length+2*rest.length ≤ d.length+2*(rest.length+1) := by omega
      have hTail := ih.trans (Nat.mul_le_mul_left (rest.filter id).length hLe)
      cases bit
      · simpa only [additionScans, List.filter_cons, id_eq, Bool.false_eq_true, if_false,
          Nat.add_zero, List.length_cons] using hTail
      · simp only [additionScans, List.filter_cons, id_eq, if_true, List.length_cons,
          Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add hTail (oneAdditionScans_le d rest)

/-- A multiplier position contributes one visit, shift write and branch.
The optional ripple adds account for every other multiplication visit.
The trim visits the entire raw magnitude, followed by one sign test. -/
theorem cutoffBits_cost (d b : List Bool) :
    let raw := mul d b
    let width := d.length+2*b.length
    (cutoffBits d b).2.length ≤ raw.length ∧ raw.length ≤ width ∧
      cutoffScans d b = 3*b.length + additionScans d b + raw.length + 1 ∧
      cutoffScans d b ≤ 3*b.length + (b.filter id).length*width + width + 1 := by
  dsimp only
  have hTrim := trimBits_spec (mul d b)
  have hRaw := mul_length_le d b
  have hAdd := additionScans_le d b
  have hVisits : cutoffScans d b =
      3*b.length + additionScans d b + (mul d b).length + 1 := by
    rw [cutoffScans, mulScans_split, hTrim.2.2.2]
  exact ⟨hTrim.2.2.1, hRaw, hVisits, by omega⟩

structure Inputs where
  denominator : List Bool
  precision : List Bool
  denominatorAfter : Cursor
  precisionAfter : Cursor
  denominatorMoves : Nat
  precisionMoves : Nat
  deriving DecidableEq, Repr

/-- Read two unsigned operands at their current sign cells. Each cursor
advances over its own frame and retains its unread suffix. -/
def readInputs (d b : Cursor) : Option Inputs :=
  match readWord d with
  | some ((false, denominator), denominatorAfter, denominatorMoves) =>
    match readWord b with
    | some ((false, precision), precisionAfter, precisionMoves) =>
      some ⟨denominator, precision, denominatorAfter, precisionAfter,
        denominatorMoves, precisionMoves⟩
    | _ => none
  | _ => none

theorem readInputs_framed (denominator precision : List Bool)
    (denominatorPast denominatorRest precisionPast precisionRest : List Cell) :
    let dFrame := encodeWord (false, denominator)
    let bFrame := encodeWord (false, precision)
    readInputs ⟨denominatorPast, dFrame ++ denominatorRest⟩
        ⟨precisionPast, bFrame ++ precisionRest⟩ =
      some ⟨denominator, precision,
        ⟨dFrame.reverse ++ denominatorPast, denominatorRest⟩,
        ⟨bFrame.reverse ++ precisionPast, precisionRest⟩,
        denominator.length+2, precision.length+2⟩ := by
  simp only [readInputs, readWord_frame]

structure FramedCutoff where
  inputs : Inputs
  word : SignedWord
  scans : Nat
  deriving DecidableEq, Repr

/-- Read both operands from their actual cursors and generate the word
used by the score comparison. The arithmetic field is the circuit meter. -/
def cutoffFromFrames (d b : Cursor) : Option FramedCutoff :=
  (readInputs d b).map fun inputs =>
    ⟨inputs, cutoffBits inputs.denominator inputs.precision,
      cutoffScans inputs.denominator inputs.precision⟩

theorem cutoffFromFrames_framed (d b : List Bool) (dPast dRest bPast bRest : List Cell) :
    let dFrame := encodeWord (false, d)
    let bFrame := encodeWord (false, b)
    cutoffFromFrames ⟨dPast, dFrame ++ dRest⟩ ⟨bPast, bFrame ++ bRest⟩ =
      some ⟨⟨d, b, ⟨dFrame.reverse ++ dPast, dRest⟩, ⟨bFrame.reverse ++ bPast, bRest⟩,
        d.length+2, b.length+2⟩,
        encodeSigned (-(value b : Int)*(value d : Int)), cutoffScans d b⟩ := by
  simp only [cutoffFromFrames, readInputs_framed, Option.map_some, cutoffBits_eq]

structure FramedReplay where
  cutoff : FramedCutoff
  result : PEJ3PhysicalWeightReplay.Result
  deriving DecidableEq, Repr

/-- Send the word built from the two read frames directly to replay. -/
def replayFromFrames (d b : Cursor) (M : Nat) (table finished : Cursor) : Option FramedReplay := do
  let cutoff ← cutoffFromFrames d b
  let result ← PEJ3PhysicalWeightReplay.replay (value cutoff.inputs.precision) M
    cutoff.word table finished
  return ⟨cutoff, result⟩

theorem replayFromFrames_eq (d b : Cursor) (M : Nat) (table finished : Cursor)
    {inputs : Inputs} (hRead : readInputs d b = some inputs) :
    replayFromFrames d b M table finished =
      (replayWithCutoff inputs.denominator inputs.precision M table finished).map
        (fun result => ⟨⟨inputs, cutoffBits inputs.denominator inputs.precision,
          cutoffScans inputs.denominator inputs.precision⟩, result⟩) := by
  simp only [replayFromFrames, cutoffFromFrames, hRead, Option.map_some, bind, Option.bind,
    replayWithCutoff]
  generalize PEJ3PhysicalWeightReplay.replay (value inputs.precision) M
    (cutoffBits inputs.denominator inputs.precision) table finished = out
  cases out <;> rfl

theorem replayFromFrames_weights (d b : Cursor) (M : Nat) (words : List SignedWord)
    {inputs : Inputs} (hRead : readInputs d b = some inputs)
    (hM : 6*value inputs.precision+2 ≤ M) (hneg : ∀ w ∈ words, decodeSigned w ≤ 0)
    {out : FramedReplay}
    (hRun : replayFromFrames d b M (build inputs.denominator M).tape
      ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ = some out) :
    out.result.stream.weights = words.map (fun w =>
      PEJ3WeightWords.word (value inputs.precision) (decodeSigned w) (value inputs.denominator) M) := by
  rw [replayFromFrames_eq _ _ _ _ _ hRead] at hRun
  cases hreplay : replayWithCutoff inputs.denominator inputs.precision M
      (build inputs.denominator M).tape ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ with
  | none => simp only [hreplay, Option.map_none, reduceCtorEq] at hRun
  | some result =>
    rw [hreplay, Option.map_some] at hRun
    cases hRun
    exact replay_weights_fromCutoff _ _ _ _ hM hneg hreplay

#print axioms cutoffBits_eq
#print axioms cutoffBits_value
#print axioms cutoffBits_canonical
#print axioms cutoffBranch
#print axioms mulScans_split
#print axioms additionScans_le
#print axioms cutoffBits_cost
#print axioms readInputs_framed
#print axioms cutoffFromFrames_framed
#print axioms replayWithCutoff_framed
#print axioms replay_weights_fromCutoff
#print axioms replay_values_fromCutoff
#print axioms replayFromFrames_eq
#print axioms replayFromFrames_weights

section Checks

private def operand (bits : List Bool) : Cursor := ⟨[], encodeWord (false, bits)⟩

private def finished (scores : List SignedWord) : Cursor :=
  ⟨(encodeRows scores ++ [Cell.endRows]).reverse, []⟩

#guard cutoffBits [true, true] [] = (false, [])
#guard cutoffBits [false, false] [true, false, true] = (false, [])
#guard cutoffBits [true, true, false, false] [false, true, false] =
  (true, [false, true, true])
#guard cutoffScans [true, true, false] [true, false] = 13

#guard (cutoffFromFrames
    ⟨[Cell.origin], encodeWord (false, [true, true, false]) ++ [Cell.endRows]⟩
    ⟨[Cell.stop], encodeWord (false, [true, false]) ++ [Cell.origin]⟩).map
    (fun r =>
      (r.word, r.inputs.denominatorAfter, r.inputs.precisionAfter,
        r.inputs.denominatorMoves, r.inputs.precisionMoves, r.scans)) =
  some ((true, [true, true]),
    ⟨[.stop, .bit false, .bit true, .bit true, .sign false, .origin], [.endRows]⟩,
    ⟨[.stop, .bit false, .bit true, .sign false, .stop], [.origin]⟩, 5, 4, 13)
#guard (readInputs ⟨[], encodeWord (true, [])⟩ (operand [true])).isNone
#guard (readInputs (operand [true]) ⟨[], encodeWord (true, [false, false])⟩).isNone
#guard (cutoffFromFrames (operand [true]) ⟨[], [.sign false, .bit true]⟩).isNone

private def replayFixture : Option FramedReplay :=
  let d := [true, true, false]
  let b := [true, false]
  let scores := [(true, [false, false]), (true, [false, false, true]),
    (true, [true, true, false]), (true, [false, true, false])]
  replayFromFrames (operand d) (operand b) 9 (build d 9).tape (finished scores)

#guard replayFixture.map (fun r =>
    (r.cutoff.word, r.result.stream.logs.map PEJ3PhysicalWeightReplay.RowLog.branch,
      r.result.stream.weights.map value)) =
  some ((true, [true, true]), [.unitWeight, .cutoff, .taylor, .taylor],
    [7142567040, 0, 2627621451, 3667116672])
#guard (replayWithCutoff [true, true] [] 2 (build [true, true] 2).tape
    (finished [(true, [true]), (false, [])])).map (fun r =>
      (r.stream.logs.map PEJ3PhysicalWeightReplay.RowLog.branch, r.stream.weights.map value)) =
  some ([.cutoff, .unitWeight], [0, 18])
#guard (replayWithCutoff [false] [true] 8 (build [false] 8).tape
    (finished [(true, [true]), (true, [])])).map (fun r =>
      (r.stream.logs.map PEJ3PhysicalWeightReplay.RowLog.branch, r.stream.weights.map value)) =
  some ([.cutoff, .unitWeight], [0, 0])

private def mixedCache : Fin 3 → I10.KV 1 1 :=
  let first := I10.writeCache 1 (Fin.elim0 : Fin 0 → I10.KV 1 1) ⟨![-1/2], ![0]⟩
  let second := I10.writeCache 2 first ⟨![0], ![0]⟩
  I10.writeCache 3 second ⟨![1/2], ![0]⟩

private def mixedBirth : Fin 3 → Nat :=
  PEJ3BornWords.writeBirths 3 (PEJ3BornWords.writeBirths 2
    (PEJ3BornWords.writeBirths 1 (Fin.elim0 : Fin 0 → Nat)))

#guard (do
  let (init, scores) ← PEJ3PhysicalTwoPass.fromKV ![1/3] (2/5) mixedCache mixedBirth
  let d := encode init.1 ++ [false]
  let r ← replayFromFrames (operand d) (operand [false, true, false]) 14
    (build d 14).tape scores.difference.output
  pure (decodeSigned r.cutoff.word,
    r.result.stream.logs.map PEJ3PhysicalWeightReplay.RowLog.branch,
    r.result.stream.weights.map value)) =
  some (-8, [.cutoff, .taylor, .unitWeight], [0, 3167082220913426432, 23401744351572787200])

end Checks

end CoconutDecember.PEJ3PhysicalCutoffBuild
