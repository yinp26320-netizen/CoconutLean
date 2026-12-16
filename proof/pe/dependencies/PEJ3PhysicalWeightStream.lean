import PEJ3PhysicalDiff
import PEJ3WeightWords
import PEJ3StreamFirst
import PEJ3MaxBroadcast

/-! Feed the shifted score tape emitted by the physical second pass to the
existing J.2 exponential evaluator. The bit-cell reader accepts the whole
signed-magnitude representation, including padded high zeros and either
sign for zero. Weight frames are written to an independent output tape. -/

namespace CoconutDecember.PEJ3PhysicalWeightStream

open PEJ3ScoreTape
open PEJ3ScoreBitInput (SignedWord decodeSigned)
open PEJ3BitSubtract (digit value)
open PEJ3SourceLayoutCost (rewindToFront)
open PEJ3WeightHornerMeter (table)
open PEJ3WeightWords (tableDenominator)
open PEJ3WeightEncode (encode)

structure Read where
  value : Int
  source : Cursor
  moves : Nat
  deriving DecidableEq, Repr

/-- Advance across each bit and the stop, reconstructing the little-endian
magnitude along the way. The integer arithmetic is a host operation. -/
private def readMagnitude (past : List Cell) : List Cell → Option (Nat × Cursor × Nat)
  | .stop :: rest => some (0, ⟨.stop :: past, rest⟩, 1)
  | .bit bit :: rest =>
    (readMagnitude (.bit bit :: past) rest).map fun (high, next, moves) =>
      (digit bit + 2 * high, next, moves + 1)
  | _ => none

/-- Consume the actual sign and magnitude frame. Scores shifted by the
maximum admit either zero sign and otherwise have a negative sign. -/
def readShifted (source : Cursor) : Option Read :=
  match source.right with
  | .sign negative :: rest => do
    let (mag, next, moves) ← readMagnitude (.sign negative :: source.left) rest
    let a : Int := if negative then -(mag : Int) else mag
    if a ≤ 0 then some ⟨a, next, moves + 1⟩ else none
  | _ => none

private theorem readMagnitude_framed (bits : List Bool) (past rest : List Cell) :
    readMagnitude past (bits.map Cell.bit ++ .stop :: rest) =
      some (value bits, ⟨.stop :: ((bits.map Cell.bit).reverse ++ past), rest⟩, bits.length+1) := by
  induction bits generalizing past with
  | nil => rfl
  | cons bit bits ih =>
    simp only [List.map_cons, List.cons_append, readMagnitude, ih, value, Option.map_some,
      List.reverse_cons, List.append_assoc, List.nil_append, List.length_cons]

/-- The result preserves the original bits on the source tape and stops just
past the frame. Its decoded value is independent of a canonical encoding. -/
theorem readShifted_framed (word : SignedWord) (past rest : List Cell)
    (h : decodeSigned word ≤ 0) :
    readShifted ⟨past, encodeWord word ++ rest⟩ =
      some ⟨decodeSigned word, ⟨(encodeWord word).reverse ++ past, rest⟩, word.2.length+2⟩ := by
  obtain ⟨negative, bits⟩ := word
  have ha : (if negative then -(value bits : Int) else (value bits : Int)) ≤ 0 := h
  simp only [readShifted, encodeWord, List.cons_append, List.append_assoc,
    readMagnitude_framed, bind, Option.bind, if_pos ha,
    List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append]
  rfl

private theorem readMagnitude_decreases {past right : List Cell} {mag : Nat} {next : Cursor}
    {moves : Nat} (h : readMagnitude past right = some (mag, next, moves)) :
    next.right.length < right.length := by
  induction right generalizing past mag next moves with
  | nil => simp [readMagnitude] at h
  | cons cell tail ih =>
    cases cell with
    | stop =>
      cases h
      simp
    | bit bit =>
      cases ht : readMagnitude (.bit bit :: past) tail with
      | none => simp [readMagnitude, ht] at h
      | some x =>
        obtain ⟨mag', next', moves'⟩ := x
        have hsmall := ih ht
        simp only [readMagnitude, ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, _⟩ := h
        simp only [List.length_cons]
        omega
    | origin => simp [readMagnitude] at h
    | endRows => simp [readMagnitude] at h
    | sign _ => simp [readMagnitude] at h

theorem readShifted_decreases {source : Cursor} {result : Read}
    (h : readShifted source = some result) : result.source.right.length < source.right.length := by
  rcases source with ⟨past, right⟩
  cases right with
  | nil => simp [readShifted] at h
  | cons cell rest =>
    cases cell with
    | sign negative =>
      cases hm : readMagnitude (.sign negative :: past) rest with
      | none => simp [readShifted, hm, bind, Option.bind] at h
      | some x =>
        obtain ⟨mag, next, moves⟩ := x
        have hl := readMagnitude_decreases hm
        simp only [readShifted, hm, bind, Option.bind] at h
        by_cases ha : (if negative then -(mag : Int) else (mag : Int)) ≤ 0
        · rw [if_pos ha] at h
          cases h
          simp only [List.length_cons]
          omega
        · rw [if_neg ha] at h
          contradiction
    | origin => simp [readShifted] at h
    | endRows => simp [readShifted] at h
    | stop => simp [readShifted] at h
    | bit _ => simp [readShifted] at h

structure Eval where
  bits : List Bool
  skips : Nat
  steps : Nat
  seedReads : Nat
  deriving Repr

/-- Evaluate one shifted score using the caller's shared coefficient
table. A Taylor arm uses the counters returned by its single Horner run.
The seed charge is exact on a canonical coefficient table. -/
def eval (b D M W : Nat) (coefficients : List Int) (a : Int) : Eval :=
  if a = 0 then ⟨PEJ3WeightEncode.encode W, 0, 0, 0⟩
  else if a < -(b : Int)*(D : Int) then ⟨PEJ3WeightEncode.encode 0, 0, 0, 0⟩
  else
    let horner := PEJ3WeightHornerMeter.fromTable a (M-(6*b+2)) coefficients
    ⟨PEJ3WeightEncode.encode (PEJ3WeightWords.clipNumerator W horner.1),
      horner.2.1, horner.2.2, 1⟩

theorem eval_bits (b D M W : Nat) (coefficients : List Int) (a : Int) :
    (eval b D M W coefficients a).bits =
      PEJ3WeightEncode.encode (PEJ3WeightWords.numeratorFromTable b a D M W coefficients) := by
  unfold eval PEJ3WeightWords.numeratorFromTable PEJ3WeightWords.selectNumerator
  split
  · rfl
  · split <;> rfl

theorem eval_word (b D M : Nat) (a : Int) :
    let coefficients := PEJ3WeightHornerMeter.table D M
    let W := PEJ3WeightWords.tableDenominator coefficients
    (eval b D M W coefficients a).bits = PEJ3WeightWords.word b a D M := by
  dsimp only
  rw [eval_bits]
  rfl

/-- The Taylor arm's seek on the generated table always leaves a seed. -/
theorem canonical_taylor_seed_exists (b D M : Nat) :
    (PEJ3WeightHornerMeter.seek (M-(6*b+2)) (PEJ3WeightHornerMeter.table D M)).1 ≠ [] := by
  intro hempty
  have hl := congrArg List.length hempty
  rw [PEJ3WeightHornerMeter.seek_value, List.length_drop,
    PEJ3WeightHornerMeter.table_length, List.length_nil] at hl
  omega

theorem eval_counts (b D M W : Nat) (a : Int) (hM : 6*b+2 ≤ M) :
    let result := eval b D M W (PEJ3WeightHornerMeter.table D M) a
    (result.skips, result.steps, result.seedReads) =
      if a = 0 then (0, 0, 0)
      else if a < -(b : Int)*(D : Int) then (0, 0, 0)
      else (M-(6*b+2), 6*b+2, 1) := by
  dsimp only
  by_cases hz : a = 0
  · simp only [eval, if_pos hz]
  · by_cases hc : a < -(b : Int)*(D : Int)
    · simp only [eval, if_neg hz, if_pos hc]
    · simp only [eval, if_neg hz, if_neg hc,
        PEJ3WeightHornerMeter.fromTable_counts a D M (6*b+2) hM]

#print axioms eval_bits
#print axioms eval_word
#print axioms canonical_taylor_seed_exists
#print axioms eval_counts

structure Counts where
  readMoves : Nat
  writeMoves : Nat
  rows : Nat
  skips : Nat
  steps : Nat
  seedReads : Nat
  deriving DecidableEq, Repr

private def endCounts : Counts := ⟨0, 1, 0, 0, 0, 0⟩

def Counts.prepend (tail : Counts) (readMoves writeMoves : Nat) (row : Eval) : Counts :=
  ⟨readMoves + tail.readMoves, writeMoves + tail.writeMoves, tail.rows + 1,
    row.skips + tail.skips, row.steps + tail.steps, row.seedReads + tail.seedReads⟩

structure Stream where
  source : Cursor
  output : Cursor
  weights : List (List Bool)
  counts : Counts
  deriving DecidableEq, Repr

def frameWeights (weights : List (List Bool)) : List Cell :=
  encodeRows (weights.map fun bits => (false, bits))

/-- The delimiter-driven cursor loop uses each read and each Horner result
once. The counters track visits within the coefficient list separately
from movement on the source and destination tapes. -/
def scan (b D M W : Nat) (coefficients : List Int) (source output : Cursor) : Option Stream :=
  if source.right.head? = some .endRows then
    some ⟨source, PEJ3TapeWrite.writeRight .endRows output, [], endCounts⟩
  else
    match _h : readShifted source with
    | none => none
    | some entry => do
      let row := eval b D M W coefficients entry.value
      let (next, written) := PEJ3TapeWrite.writeCells (encodeWord (false, row.bits)) output
      let tail ← scan b D M W coefficients entry.source next
      return { tail with
        weights := row.bits :: tail.weights
        counts := tail.counts.prepend entry.moves written row }
termination_by source.right.length
decreasing_by exact readShifted_decreases _h

def framedCounts (b D M W : Nat) (coefficients : List Int) (words : List SignedWord) : Counts :=
  words.foldr (fun word tail =>
    let row := eval b D M W coefficients (decodeSigned word)
    tail.prepend (word.2.length+2) (row.bits.length+2) row) endCounts

/-- Reading a framed nonpositive score stream writes every converted
weight in source order. The source stops on its delimiter. -/
theorem scan_framed (b D M W : ℕ) (coefficients : List Int) (words : List SignedWord)
    (past outPast : List Cell) (hneg : ∀ word ∈ words, decodeSigned word ≤ 0) :
    let weights := words.map (fun w => (eval b D M W coefficients (decodeSigned w)).bits)
    scan b D M W coefficients ⟨past, encodeRows words ++ [Cell.endRows]⟩ ⟨outPast, []⟩ =
      some ⟨⟨(encodeRows words).reverse ++ past, [Cell.endRows]⟩,
        ⟨(frameWeights weights ++ [Cell.endRows]).reverse ++ outPast, []⟩,
        weights, framedCounts b D M W coefficients words⟩ := by
  induction words generalizing past outPast with
  | nil =>
    rw [scan]
    rfl
  | cons word words ih =>
    simp only [encodeRows_cons, List.append_assoc, List.map_cons]
    rw [scan]
    have hEnd : (encodeWord word ++ (encodeRows words ++ [Cell.endRows])).head? ≠
        some Cell.endRows := by simp [encodeWord]
    simp only [if_neg hEnd]
    have hRead := readShifted_framed word past (encodeRows words ++ [Cell.endRows])
      (hneg word List.mem_cons_self)
    split
    · rename_i hNone
      rw [hRead] at hNone
      contradiction
    · rename_i entry hSome
      rw [hRead] at hSome
      cases hSome
      let row := eval b D M W coefficients (decodeSigned word)
      have hTail := ih ((encodeWord word).reverse ++ past)
        ((encodeWord (false, row.bits)).reverse ++ outPast)
        (fun w hw => hneg w (List.mem_cons_of_mem _ hw))
      simp only [PEJ3TapeWrite.writeCells_spec, List.drop_nil, encodeWord_length]
      rw [hTail]
      simp only [frameWeights, List.map_cons, encodeRows_cons, List.reverse_append,
        List.append_assoc, framedCounts, List.foldr_cons]
      rfl

#print axioms scan_framed

/-- Number of sources that reach the Taylor arm after the two branch tests. -/
def taylorRows (b D : Nat) : List SignedWord → Nat
  | [] => 0
  | word :: tail =>
    let a := decodeSigned word
    (if a = 0 then 0 else if a < -(b : Int)*(D : Int) then 0 else 1) + taylorRows b D tail

private theorem framedCounts_cons (b D M W : Nat) (coefficients : List Int)
    (word : SignedWord) (tail : List SignedWord) :
    framedCounts b D M W coefficients (word :: tail) =
      let row := eval b D M W coefficients (decodeSigned word)
      (framedCounts b D M W coefficients tail).prepend (word.2.length+2) (row.bits.length+2) row :=
  rfl

private theorem frameWeights_cons_length (bits : List Bool) (rest : List (List Bool)) :
    (frameWeights (bits :: rest)).length = bits.length+2 + (frameWeights rest).length := by
  simp [frameWeights]

/-- Exact stream movement and Horner-list visit counts for the canonical
shared table. The final output delimiter costs one extra write and move. -/
theorem framedCounts_exact (b D M : Nat) (words : List SignedWord) (hM : 6*b+2 ≤ M) :
    let coefficients := table D M
    let W := tableDenominator coefficients
    let counts := framedCounts b D M W coefficients words
    let T := taylorRows b D words
    counts.readMoves = (encodeRows words).length ∧
      counts.writeMoves = (frameWeights
        (words.map fun word => PEJ3WeightWords.word b (decodeSigned word) D M)).length+1 ∧
      counts.rows = words.length ∧
      counts.skips = T*(M-(6*b+2)) ∧ counts.steps = T*(6*b+2) ∧ counts.seedReads = T := by
  dsimp only
  induction words with
  | nil => simp [framedCounts, endCounts, encodeRows, frameWeights, taylorRows]
  | cons word tail ih =>
      have hbits := eval_word b D M (decodeSigned word)
      have hcounts := eval_counts b D M (tableDenominator (table D M)) (decodeSigned word) hM
      dsimp only at hbits hcounts
      obtain ⟨hr, hw, hn, hs, ht, hz⟩ := ih
      simp only [framedCounts_cons, Counts.prepend, encodeRows_cons, List.length_append,
        encodeWord_length, List.map_cons, frameWeights_cons_length, List.length_cons,
        hbits, hr, hw, hn, hs, ht, hz]
      refine ⟨by trivial, by omega, by trivial, ?_⟩
      by_cases hzero : decodeSigned word = 0
      · simp only [if_pos hzero, Prod.mk.injEq] at hcounts
        obtain ⟨hskips, hsteps, hseed⟩ := hcounts
        simp only [taylorRows, if_pos hzero, hskips, hsteps, hseed, Nat.zero_add, and_self]
      · by_cases hcut : decodeSigned word < -(b : Int)*(D : Int)
        · simp only [if_neg hzero, if_pos hcut, Prod.mk.injEq] at hcounts
          obtain ⟨hskips, hsteps, hseed⟩ := hcounts
          simp only [taylorRows, if_neg hzero, if_pos hcut, hskips, hsteps, hseed, Nat.zero_add, and_self]
        · simp only [if_neg hzero, if_neg hcut, Prod.mk.injEq] at hcounts
          obtain ⟨hskips, hsteps, hseed⟩ := hcounts
          simp only [taylorRows, if_neg hzero, if_neg hcut, hskips, hsteps, hseed,
            Nat.add_mul, Nat.one_mul, and_self]

#print axioms framedCounts_exact

structure Result where
  stream : Stream
  rewindMoves : Nat
  deriving DecidableEq, Repr

/-- Rewind the actual second-pass output and stream weights on an independent
tape. The table and the shared denominator are prepared once. -/
def replay (b D M : Nat) (finished : Cursor) : Option Result :=
  let (front, back) := rewindToFront finished
  let coefficients := table D M
  let W := tableDenominator coefficients
  (scan b D M W coefficients front ⟨[], []⟩).map fun stream => ⟨stream, back⟩

/-- The weight stage receives exactly the cursor written by the physical
second pass. It can return the retained difference result and the weights. -/
def fromPhysical (b D M rows : Nat) (source maximum : Cursor) :
    Option (PEJ3PhysicalDiff.Result × Result) := do
  let shifted ← PEJ3PhysicalDiff.fromCursors rows source maximum
  let result ← replay b D M shifted.output
  return (shifted, result)

/-- Adding high zero cells changes the frame width, with the same decoded
score and therefore the same cutoff and Taylor evaluation. -/
theorem decodeSigned_append_highZeros (word : SignedWord) (extra : Nat) :
    decodeSigned (word.1, word.2 ++ List.replicate extra false) = decodeSigned word := by
  have hwidth : word.2.length + extra - word.2.length = extra := by omega
  have hvalue : value (word.2 ++ List.replicate extra false) = value word.2 := by
    simpa only [PEJ3BorrowAlign.padTo, hwidth] using
      PEJ3BorrowAlign.padTo_value (word.2.length + extra) word.2
  simp only [decodeSigned, PEJ3BitDivision.signedWord, hvalue]

/-- Either sign of an all-zero magnitude reads zero at the actual width. -/
theorem readShifted_zero (negative : Bool) (width : Nat) (past rest : List Cell) :
    let cells := encodeWord (negative, List.replicate width false)
    readShifted ⟨past, cells ++ rest⟩ =
      some ⟨0, ⟨cells.reverse ++ past, rest⟩, width+2⟩ := by
  have hz : decodeSigned (negative, List.replicate width false) = 0 := by
    simpa [PEJ3BitDivision.signedWord, PEJ3BitSubtract.value] using
      decodeSigned_append_highZeros (negative, []) width
  have h := readShifted_framed (negative, List.replicate width false) past rest (by rw [hz])
  simpa only [hz, List.length_replicate] using h

/-- The established replay of a complete shifted stream, including the
precise tape endpoints and the counters of the selected branches. -/
def framedResult (b D M : Nat) (words : List SignedWord) : Result :=
  let weights := words.map (fun word => PEJ3WeightWords.word b (decodeSigned word) D M)
  let coefficients := table D M
  ⟨⟨⟨(encodeRows words).reverse, [Cell.endRows]⟩,
      ⟨(frameWeights weights ++ [Cell.endRows]).reverse, []⟩, weights,
      framedCounts b D M (tableDenominator coefficients) coefficients words⟩,
    (encodeRows words).length+1⟩

theorem replay_framed (b D M : Nat) (words : List SignedWord)
    (hneg : ∀ word ∈ words, decodeSigned word ≤ 0) :
    replay b D M ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ =
      some (framedResult b D M words) := by
  have hweights :
      (words.map fun word =>
        (eval b D M (tableDenominator (table D M)) (table D M) (decodeSigned word)).bits) =
      words.map (fun word => PEJ3WeightWords.word b (decodeSigned word) D M) := by
    apply List.map_congr_left
    intro word _
    exact eval_word b D M (decodeSigned word)
  simp only [replay, PEJ3OutputWeights.rewindOutput_spec, scan_framed b D M _ _ words [] [] hneg,
    hweights, Option.map_some, List.append_nil, List.length_append, List.length_singleton, framedResult]

/-- The existing framed reader can consume the written weight tape
and recover precisely the same unsigned words. -/
theorem replay_readWeights (b D M : Nat) (words : List SignedWord)
    (hneg : ∀ word ∈ words, decodeSigned word ≤ 0) {result : Result}
    (h : replay b D M ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ = some result) :
    (PEJ3OutputWeights.readRows Prod.snd (rewindToFront result.stream.output).1).map Prod.fst =
      some result.stream.weights := by
  rw [replay_framed b D M words hneg] at h
  cases h
  simp only [framedResult, frameWeights, PEJ3OutputWeights.rewindOutput_spec,
    PEJ3OutputWeights.readRows_framed, Option.map_some, List.map_map, Function.comp_def]

/-- The physical writer supplies the score tape to replay. The caller may
use any shared maximum whose decoded value dominates every raw word. -/
theorem fromPhysical_spec (b D M : Nat) (words : List SignedWord) (best : SignedWord)
    (hmax : ∀ word ∈ words, decodeSigned word ≤ decodeSigned best) :
    let shifted := PEJ3PhysicalDiff.shiftedWords words best
    ∃ physical,
      fromPhysical b D M words.length (PEJ3ScoreTapeReplay.startRows words)
          (PEJ3MaxTape.initial best) = some (physical, framedResult b D M shifted) ∧
      physical.output = ⟨(encodeRows shifted ++ [Cell.endRows]).reverse, []⟩ := by
  have hneg (word : SignedWord) (hword : word ∈ PEJ3PhysicalDiff.shiftedWords words best) :
      decodeSigned word ≤ 0 := by
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hword
    rw [PEJ3PhysicalDiff.rowWord_decodes]
    exact sub_nonpos.mpr (hmax raw hraw)
  obtain ⟨_, _, hShift⟩ := PEJ3PhysicalDiff.scan_framed words best [] [] [] [] [] []
  simp only [List.append_nil] at hShift
  refine ⟨?physical, ?run, ?output⟩
  case run =>
    simp only [fromPhysical, PEJ3PhysicalDiff.fromCursors, PEJ3ScoreTapeReplay.startRows,
      PEJ3MaxTape.initial, PEJ3ScoreWorkTape.startOutput, hShift, bind, Option.bind,
      replay_framed b D M _ hneg]
    rfl
  case output => rfl

/-- For an adequate table the actual output weights have exactly the
specified rational values. This includes the zero and strict cutoff arms. -/
theorem replay_values (b D M : Nat) (words : List SignedWord)
    (hneg : ∀ word ∈ words, decodeSigned word ≤ 0) (hD : 0 < D) (hM : 6*b+2 ≤ M)
    {result : Result} (h : replay b D M ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ =
      some result) :
    result.stream.weights.map (fun bits => (value bits : ℚ)/(PEJ3TaylorBits.commonDen D M : ℚ)) =
      words.map (fun word => J2.rationalExp b ((decodeSigned word : ℚ)/(D : ℚ))) := by
  rw [replay_framed b D M words hneg] at h
  cases h
  simp only [framedResult, List.map_map]
  apply List.map_congr_left
  intro word _
  exact (PEJ3WeightWords.word_spec b (decodeSigned word) hD hM).2.2

theorem physicallyShifted_ofFn {n : ℕ} (A : Fin (n+1) → SignedWord) :
    let best := (PEJ3ScoreBitMax.first A).best
    let words := PEJ3PhysicalDiff.shiftedWords (List.ofFn A) best
    words.map decodeSigned =
      List.ofFn (fun j => decodeSigned (A j) - decodeSigned best) := by
  dsimp only
  rw [PEJ3PhysicalDiff.scan_decodes, List.map_ofFn]
  rfl

theorem physicallyShifted_nonpos {n : ℕ} (A : Fin (n+1) → SignedWord) (j : Fin (n+1)) :
    decodeSigned (A j) - decodeSigned (PEJ3ScoreBitMax.first A).best ≤ 0 := by
  obtain ⟨hbest, hmax, _⟩ := PEJ3MaxIndex.bestIndex_spec A
  rw [hbest]
  exact sub_nonpos.mpr (hmax j)

theorem physicallyShifted_zero {n : ℕ} (A : Fin (n+1) → SignedWord) :
    decodeSigned (A (PEJ3MaxIndex.bestIndex A)) - decodeSigned (PEJ3ScoreBitMax.first A).best = 0 := by
  rw [(PEJ3MaxIndex.bestIndex_spec A).1, sub_self]

theorem referenceWeights_ofFn {n : ℕ} (A : Fin (n+1) → SignedWord) (b D M : ℕ) :
    let best := (PEJ3ScoreBitMax.first A).best
    let words := PEJ3PhysicalDiff.shiftedWords (List.ofFn A) best
    words.map (fun w => PEJ3WeightWords.word b (decodeSigned w) D M) =
      List.ofFn (fun j => PEJ3WeightWords.word b (decodeSigned (A j) - decodeSigned best) D M) := by
  dsimp only
  let emit : ℤ → List Bool := fun z => PEJ3WeightWords.word b z D M
  change List.map (emit ∘ decodeSigned) _ = _
  rw [← List.map_map, physicallyShifted_ofFn, List.map_ofFn]
  rfl

theorem referenceWeights_unit {n : ℕ} (A : Fin (n+1) → SignedWord) (b D M : ℕ) (hD : 0 < D) :
    let j := PEJ3MaxIndex.bestIndex A
    let shifted := decodeSigned (A j) - decodeSigned (PEJ3ScoreBitMax.first A).best
    (PEJ3BitSubtract.value (PEJ3WeightWords.word b shifted D M) : ℚ) /
      (PEJ3TaylorBits.commonDen D M : ℚ) = 1 := by
  dsimp only
  rw [physicallyShifted_zero, PEJ3WeightWords.word_zero, PEJ3WeightEncode.encode_value]
  exact div_self (by exact_mod_cast (PEJ3TaylorBits.commonDen_pos hD M).ne')

#print axioms physicallyShifted_ofFn
#print axioms physicallyShifted_nonpos
#print axioms physicallyShifted_zero
#print axioms referenceWeights_ofFn
#print axioms referenceWeights_unit

/-- Read the first pass on the supplied inclusive source, rewind its
returned cursor, and initialize the shared maximum once. -/
def fromInclusive (b D M rows : Nat) (source : Cursor) :
    Option (PEJ3PhysicalDiff.Result × Result) := do
  let first ← PEJ3StreamFirst.scan source
  let (rowsStart, _) := rewindToFront first.source
  let maximum ← PEJ3MaxBroadcast.initializeMax first.best
  fromPhysical b D M rows rowsStart maximum.cursor

theorem fromInclusive_framed {n : Nat} (A : Fin (n+1) → SignedWord) (b D M : Nat) :
    let words := List.ofFn A
    let best := (PEJ3ScoreBitMax.first A).best
    ∃ physical, fromInclusive b D M (n+1) (PEJ3ScoreTapeReplay.startRows words) =
      some (physical, framedResult b D M (PEJ3PhysicalDiff.shiftedWords words best)) := by
  have hmax (w : SignedWord) (hw : w ∈ List.ofFn A) :
      decodeSigned w ≤ decodeSigned (PEJ3ScoreBitMax.first A).best := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    exact sub_nonpos.mp (physicallyShifted_nonpos A j)
  obtain ⟨out, hRun, _⟩ := fromPhysical_spec b D M (List.ofFn A)
    (PEJ3ScoreBitMax.first A).best hmax
  refine ⟨out, ?_⟩
  rw [fromInclusive, PEJ3StreamFirst.scan_framed]
  simp only [bind, Option.bind, PEJ3SourceLayoutCost.rewindToFront_spec,
    List.reverse_reverse, PEJ3MaxBroadcast.initializeMax_spec]
  simpa only [PEJ3ScoreTapeReplay.startRows, List.length_ofFn] using hRun

/-- Feed an actual inclusive KV input tape, using its score denominator.
The source preparation, first pass and maximum writer reuse the tested
cursor entrances. All later reads use the physically emitted difference. -/
def fromKV {n k d : Nat} (b M : Nat) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → Nat) :
    Option (PEJ3PhysicalDiff.Result × Result) :=
  let input := PEJ3KVInputTape.fromKV q scale stored birth
  let D := scale.den * (PEJ3QueryGrid.denominator q * 2^PEJ3ScoreInput.commonGrid birth)
  fromInclusive b D M (n+1) input.2.cursor

theorem fromKV_spec {n k d : Nat} (b M : Nat) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → Nat) :
    let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
    let D := (PEJ3ScoreInput.scoreGrid q scale stored birth).denominator
    let shifted := PEJ3PhysicalDiff.shiftedWords (List.ofFn A) (PEJ3ScoreBitMax.first A).best
    ∃ physical, fromKV b M q scale stored birth = some (physical, framedResult b D M shifted) := by
  rw [fromKV, PEJ3KVInputTape.fromKV_spec]
  exact fromInclusive_framed _ b _ M

theorem fromPhysical_zero {n : Nat} (A : Fin (n+1) → SignedWord) (b D M : Nat) (hD : 0 < D)
    {physical : PEJ3PhysicalDiff.Result} {out : Result}
    (h : fromInclusive b D M (n+1) (PEJ3ScoreTapeReplay.startRows (List.ofFn A)) =
      some (physical, out)) :
    let j := PEJ3MaxIndex.bestIndex A
    (out.stream.weights.map (fun w => (value w : ℚ) /
      (PEJ3TaylorBits.commonDen D M : ℚ)))[j.val]? = some 1 := by
  obtain ⟨_, hRun⟩ := fromInclusive_framed A b D M
  dsimp only at hRun ⊢
  rw [hRun] at h
  cases h
  simp only [framedResult, referenceWeights_ofFn, List.map_ofFn, List.getElem?_ofFn,
    PEJ3MaxIndex.bestIndex, Fin.isLt, dif_pos]
  exact congrArg some (referenceWeights_unit A b D M hD)

/-- The current row is included in the finite index type. At the last
maximizing row the emitted weight decodes to one on the shared grid. -/
theorem fromKV_weight_one {n k d : Nat} (b M : Nat) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → Nat)
    {physical : PEJ3PhysicalDiff.Result} {out : Result}
    (h : fromKV b M q scale stored birth = some (physical, out)) :
    let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
    let D := (PEJ3ScoreInput.scoreGrid q scale stored birth).denominator
    let j := PEJ3MaxIndex.bestIndex A
    out.stream.weights.length = n+1 ∧
      (out.stream.weights.map (fun w => (value w : ℚ) /
        (PEJ3TaylorBits.commonDen D M : ℚ)))[j.val]? = some 1 := by
  let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
  let D := (PEJ3ScoreInput.scoreGrid q scale stored birth).denominator
  have hInc : fromInclusive b D M (n+1) (PEJ3ScoreTapeReplay.startRows (List.ofFn A)) =
      some (physical, out) := by
    rw [fromKV, PEJ3KVInputTape.fromKV_spec] at h
    exact h
  have hzero := fromPhysical_zero A b D M
    (PEJ3ScoreInput.scoreGrid_den_pos q scale stored birth) hInc
  refine ⟨?_, hzero⟩
  obtain ⟨_, hRun⟩ := fromInclusive_framed A b D M
  rw [hRun] at hInc
  cases hInc
  simp [framedResult, PEJ3PhysicalDiff.shiftedWords]

/-- Exact score-tape rewind/read moves, weight writes, and per-branch
coefficient visits for the actual replay of a complete framed stream. -/
theorem replay_cost (b D M : Nat) (words : List SignedWord)
    (hneg : ∀ word ∈ words, decodeSigned word ≤ 0) (hM : 6*b+2 ≤ M)
    {result : Result} (h : replay b D M ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ =
      some result) :
    let T := taylorRows b D words
    result.rewindMoves = (encodeRows words).length+1 ∧
      result.stream.counts.readMoves = (encodeRows words).length ∧
      result.stream.counts.writeMoves = (frameWeights result.stream.weights).length+1 ∧
      result.stream.counts.rows = words.length ∧ result.stream.counts.skips = T*(M-(6*b+2)) ∧
      result.stream.counts.steps = T*(6*b+2) ∧ result.stream.counts.seedReads = T := by
  rw [replay_framed b D M words hneg] at h
  cases h
  exact ⟨rfl, framedCounts_exact b D M words hM⟩

/-- The actual inclusive weight stream agrees word for word with the
common-denominator reference on the same grid. -/
theorem fromKV_words {n k d : Nat} (b M : Nat) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → Nat)
    {physical : PEJ3PhysicalDiff.Result} {out : Result}
    (h : fromKV b M q scale stored birth = some (physical, out)) :
    let grid := PEJ3ScoreInput.scoreGrid q scale stored birth
    out.stream.weights = PEJ3WeightWords.weightList b grid.denominator M grid.shifted := by
  let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
  let grid := PEJ3ScoreInput.scoreGrid q scale stored birth
  obtain ⟨_, hRun⟩ := fromKV_spec b M q scale stored birth
  rw [hRun] at h
  cases h
  change (PEJ3PhysicalDiff.shiftedWords (List.ofFn A) (PEJ3ScoreBitMax.first A).best).map
      (fun w => PEJ3WeightWords.word b (decodeSigned w) grid.denominator M) =
    PEJ3WeightWords.weightList b grid.denominator M grid.shifted
  rw [referenceWeights_ofFn, PEJ3WeightWords.weightList_eq]
  have hbest := (PEJ3ScoreBitMax.fromKV_values q scale stored birth).2.1
  change decodeSigned (PEJ3ScoreBitMax.first A).best = PEJ3IntegerShift.maxScore grid.raw at hbest
  apply congrArg List.ofFn
  funext j
  have hraw : decodeSigned (A j) = grid.raw j :=
    PEJ3EncodedRawScores.fromKVRawWord_value q scale stored birth j
  rw [hbest, hraw]
  rfl

theorem fromKV_values {n k d : Nat} (b M : Nat) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → Nat)
    (hgrid : ∀ j, PEJ3ScoreBits.OnKVGrid (birth j) (stored j)) (hM : 6*b+2 ≤ M)
    {physical : PEJ3PhysicalDiff.Result} {out : Result}
    (h : fromKV b M q scale stored birth = some (physical, out)) :
    let D := (PEJ3ScoreInput.scoreGrid q scale stored birth).denominator
    out.stream.weights.map (fun w => (value w : ℚ)/(PEJ3TaylorBits.commonDen D M : ℚ)) =
      List.ofFn (I10.expWeights (J2.rationalExp b) (fun j => scale * J3.rationalDot q (stored j).key)) := by
  dsimp only
  rw [fromKV_words b M q scale stored birth h, PEJ3WeightWords.weightList_eq, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  exact (PEJ3WeightWords.word_weight b _ _
    (PEJ3ScoreInput.scoreGrid_den_pos q scale stored birth) hM j
    (PEJ3ScoreInput.scoreGrid_shifted_div q scale stored birth hgrid j).symm).symm

#print axioms readMagnitude_framed
#print axioms readShifted_framed
#print axioms readMagnitude_decreases
#print axioms readShifted_decreases
#print axioms decodeSigned_append_highZeros
#print axioms readShifted_zero
#print axioms replay_framed
#print axioms replay_readWeights
#print axioms replay_values
#print axioms fromPhysical_spec
#print axioms fromInclusive_framed
#print axioms fromKV_spec
#print axioms fromPhysical_zero
#print axioms fromKV_weight_one
#print axioms replay_cost
#print axioms fromKV_words
#print axioms fromKV_values

section Checks

private def finished (words : List SignedWord) : Cursor :=
  ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩

private def boundary := replay 1 2 9 (finished
  [(true, [false, false]), (true, [false, true, false]), (true, [true, true]), (true, [true, false])])

#guard (boundary.map fun r => (r.rewindMoves, r.stream.counts.readMoves, r.stream.counts.rows,
    r.stream.counts.skips, r.stream.counts.steps, r.stream.counts.seedReads)) =
      some (18, 17, 4, 2, 16, 2)
#guard (boundary.map fun r => r.stream.weights.map value) =
  some [(PEJ3TaylorBits.commonDen 2 9), PEJ3WeightWords.numerator 1 (-2) 2 9,
    0, PEJ3WeightWords.numerator 1 (-1) 2 9]
#guard (boundary.map fun r => decide (r.stream.counts.writeMoves = (frameWeights r.stream.weights).length+1)) =
  some true
#guard readShifted ⟨[], encodeWord (true, [false, false, false])⟩ =
  some ⟨0, ⟨[.stop, .bit false, .bit false, .bit false, .sign true], []⟩, 5⟩
#guard replay 1 2 9 (finished [(false, [true, false])]) = none
#guard replay 1 2 9 ⟨[.endRows, .bit false, .sign true], []⟩ = none

private def sample : Fin 4 → I10.KV 1 1 :=
  let a := I10.writeCache 0 (Fin.elim0 : Fin 0 → I10.KV 1 1) ⟨![-3], ![0]⟩
  let b := I10.writeCache 0 a ⟨![0], ![0]⟩
  let c := I10.writeCache 1 b ⟨![-(1/2)], ![1/2]⟩
  I10.writeCache 0 c ⟨![0], ![1]⟩

private def mixedKV := fromKV 1 9 (![1] : Fin 1 → ℚ) 1 sample ![0, 0, 1, 0]

#guard (mixedKV.map fun r => r.2.stream.weights.map value) =
  some [0, PEJ3TaylorBits.commonDen 2 9, PEJ3WeightWords.numerator 1 (-1) 2 9,
    PEJ3TaylorBits.commonDen 2 9]
#guard (mixedKV.map fun r => (r.2.stream.counts.rows, r.2.stream.counts.skips,
    r.2.stream.counts.steps, r.2.stream.counts.seedReads)) = some (4, 1, 8, 1)

end Checks

end CoconutDecember.PEJ3PhysicalWeightStream
