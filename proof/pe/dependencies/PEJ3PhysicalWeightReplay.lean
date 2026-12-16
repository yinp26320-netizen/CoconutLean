import PEJ3PhysicalTableBuild
import PEJ3PhysicalWeightStream
import PEJ3PhysicalTwoPass

/-! Replay an actual shifted score tape with the shared coefficient tape.
The caller supplies the cutoff word and an origin cursor on the
initialized table. The score reader passes its stored bit word directly
to the branch and Horner circuits, including any high-zero padding.
The row log measures the input guard and the existing Boolean kernels.
The initialization of the input tapes, cutoff generation, loop indices
and workspace head motion within those kernels have separate costs. -/
namespace CoconutDecember.PEJ3PhysicalWeightReplay

open PEJ3ScoreTape
open PEJ3ScoreBitInput (SignedWord decodeSigned encodeSigned encodeSigned_canonical)
open PEJ3BitSubtract (value)
open PEJ3PhysicalCoeffSeek (Moves seekRead framedResult initializeTable_framed)
open PEJ3PhysicalTableBuild (build build_framed build_seekRead build_seekRead_horner
  build_seed encode_value_canonical)
open PEJ3WeightEncode (encode encode_value encode_canonical)
open PEJ3WeightBitCost (WeightBranch weightBranchBits weightBranchScans scanBits scanBitsScans
  clipBits clipBitsScans weightBranchBits_eq clipBits_value)
open PEJ3PhysicalWeightStream (frameWeights)
open PEJ3SourceLayoutCost (rewindToFront)
open PEJ3TapeWrite (writeCells writeRight)

structure Row where
  bits : List Bool
  table : Cursor
  branch : WeightBranch
  coeffMoves : Moves
  branchScans : Nat
  hornerScans : Nat
  clipScans : Nat
  deriving DecidableEq, Repr

private def taylorRow (cut score : SignedWord) (cap : List Bool)
    (read : PEJ3PhysicalCoeffSeek.Result) : Row :=
  let acc := scanBits score read.seed read.coefficients
  ⟨clipBits cap acc, read.tape, .taylor, read.moves, weightBranchScans score cut,
    scanBitsScans score read.seed read.coefficients, clipBitsScans cap acc⟩

/-- Evaluate the selected arm on the supplied bit words. Only the Taylor
arm seeks the shared coefficient tape and runs the Boolean Horner loop. -/
def eval (b M : Nat) (cut score : SignedWord) (cap : List Bool) (table : Cursor) : Option Row :=
  match weightBranchBits score cut with
  | .unitWeight => some ⟨cap, table, .unitWeight, ⟨0,0,0,0⟩, weightBranchScans score cut, 0, 0⟩
  | .cutoff => some ⟨[], table, .cutoff, ⟨0,0,0,0⟩, weightBranchScans score cut, 0, 0⟩
  | .taylor => (seekRead M (6*b+2) table).map (taylorRow cut score cap)

/-- Proof-only row at a well-formed shared table. Its Taylor coefficient
lookup is expressed by the exact frame specification. -/
def framedRow (b M : Nat) (cut score : SignedWord) (cap d : List Bool) : Row :=
  match weightBranchBits score cut with
  | .unitWeight => ⟨cap, (build d M).tape, .unitWeight, ⟨0,0,0,0⟩, weightBranchScans score cut, 0, 0⟩
  | .cutoff => ⟨[], (build d M).tape, .cutoff, ⟨0,0,0,0⟩, weightBranchScans score cut, 0, 0⟩
  | .taylor => taylorRow cut score cap (framedResult (value d) M (6*b+2) [] [])

theorem eval_built (b M : Nat) (cut score : SignedWord) (cap d : List Bool) (hM : 6*b+2 ≤ M) :
    eval b M cut score cap (build d M).tape = some (framedRow b M cut score cap d) := by
  cases hb : weightBranchBits score cut <;>
    simp only [eval, framedRow, hb, build_seekRead d M _ hM, Option.map_some]

theorem framedRow_table (b M : Nat) (cut score : SignedWord) (cap d : List Bool) :
    (framedRow b M cut score cap d).table = (build d M).tape := by
  have ht : (framedResult (value d) M (6*b+2) [] []).tape = (build d M).tape := by
    rw [build_framed, initializeTable_framed]
    rfl
  cases hb : weightBranchBits score cut <;> simp [framedRow, hb, taylorRow, ht]

theorem framedRow_branch (b M : Nat) (cut score : SignedWord) (cap d : List Bool) :
    (framedRow b M cut score cap d).branch = weightBranchBits score cut := by
  cases hb : weightBranchBits score cut <;> simp [framedRow, hb, taylorRow]

theorem framedRow_moves (b M : Nat) (cut score : SignedWord) (cap d : List Bool) :
    (framedRow b M cut score cap d).coeffMoves =
      (if weightBranchBits score cut = .taylor then (framedResult (value d) M (6*b+2) [] []).moves
        else ⟨0,0,0,0⟩) := by
  cases hb : weightBranchBits score cut <;> simp [framedRow, hb, taylorRow]

theorem framedRow_branchScans (b M : Nat) (cut score : SignedWord) (cap d : List Bool) :
    (framedRow b M cut score cap d).branchScans = weightBranchScans score cut := by
  cases hb : weightBranchBits score cut <;> simp [framedRow, hb, taylorRow]

theorem framedRow_hornerScans (b M : Nat) (cut score : SignedWord) (cap d : List Bool) :
    let read := framedResult (value d) M (6*b+2) [] []
    (framedRow b M cut score cap d).hornerScans =
      (if weightBranchBits score cut = .taylor then scanBitsScans score read.seed read.coefficients
        else 0) := by
  cases hb : weightBranchBits score cut <;> simp [framedRow, hb, taylorRow]

theorem framedRow_clipScans (b M : Nat) (cut score : SignedWord) (cap d : List Bool) :
    let read := framedResult (value d) M (6*b+2) [] []
    (framedRow b M cut score cap d).clipScans =
      (if weightBranchBits score cut = .taylor then
        clipBitsScans cap (scanBits score read.seed read.coefficients) else 0) := by
  cases hb : weightBranchBits score cut <;> simp [framedRow, hb, taylorRow]

private theorem replay_scan_canonical (score acc : SignedWord) (cs : List SignedWord)
    (ha : PEJ3BinaryWidths.Canonical acc.2) : PEJ3BinaryWidths.Canonical (scanBits score acc cs).2 := by
  induction cs generalizing acc with
  | nil => exact ha
  | cons c cs ih =>
    exact ih (PEJ3WeightBitCost.normalizedStep acc score c)
      (PEJ3WeightBitCost.trimBits_spec (PEJ3WeightBitCost.hornerStep acc score c).2).2.1

private theorem replay_clip_canonical (cap : List Bool) (acc : SignedWord)
    (hc : PEJ3BinaryWidths.Canonical cap) (ha : PEJ3BinaryWidths.Canonical acc.2) :
    PEJ3BinaryWidths.Canonical (clipBits cap acc) := by
  unfold clipBits
  split
  · exact Or.inl rfl
  split
  · exact ha
  · exact hc

theorem framedRow_canonical (b M : Nat) (cut score : SignedWord) (cap d : List Bool)
    (hM : 6*b+2 ≤ M) (hc : PEJ3BinaryWidths.Canonical cap) :
    PEJ3BinaryWidths.Canonical (framedRow b M cut score cap d).bits := by
  cases hb : weightBranchBits score cut with
  | unitWeight => simpa only [framedRow, hb] using hc
  | cutoff =>
    simp only [framedRow, hb]
    exact Or.inl rfl
  | taylor =>
    let read := framedResult (value d) M (6*b+2) [] []
    have hs := build_seed d M (6*b+2) hM
    rw [build_seekRead d M _ hM, Option.map_some] at hs
    have hseed : PEJ3BinaryWidths.Canonical read.seed.2 := by
      rw [show read.seed = _ from Option.some.inj hs]
      exact encodeSigned_canonical _
    simp only [framedRow, hb, taylorRow]
    exact replay_clip_canonical cap _ hc (replay_scan_canonical score read.seed read.coefficients hseed)

/-- The actual Boolean row has the same clipped numerator as the
reference integer evaluator, including the strict cutoff endpoint. -/
theorem framedRow_value (b M : Nat) (cut score : SignedWord) (cap d : List Bool)
    (hM : 6*b+2 ≤ M) (hcut : decodeSigned cut = -(b : Int)*(value d : Int))
    (hcap : cap = encode (PEJ3TaylorBits.commonDen (value d) M)) :
    value (framedRow b M cut score cap d).bits =
      PEJ3WeightWords.numerator b (decodeSigned score) (value d) M := by
  have hHorner := build_seekRead_horner d M (6*b+2) hM score (build_seekRead d M _ hM)
  simp only [framedRow, weightBranchBits_eq, hcut, PEJ3WeightWords.numerator,
    PEJ3WeightWords.numeratorFromTable, PEJ3WeightWords.tableDenominator_eq,
    PEJ3WeightWords.selectNumerator]
  by_cases hz : decodeSigned score = 0
  · simp only [if_pos hz, hcap, encode_value]
  · by_cases hlt : decodeSigned score < -(b : Int)*(value d : Int)
    · simp only [if_neg hz, if_pos hlt, value]
    · simp only [if_neg hz, if_neg hlt, taylorRow, clipBits_value, hHorner, hcap, encode_value]

theorem framedRow_bits (b M : Nat) (cut score : SignedWord) (cap d : List Bool)
    (hM : 6*b+2 ≤ M) (hcut : decodeSigned cut = -(b : Int)*(value d : Int))
    (hcap : cap = encode (PEJ3TaylorBits.commonDen (value d) M)) :
    (framedRow b M cut score cap d).bits =
      encode (PEJ3WeightWords.numerator b (decodeSigned score) (value d) M) := by
  have hc : PEJ3BinaryWidths.Canonical cap := by rw [hcap]; exact encode_canonical _
  have hrow := framedRow_canonical b M cut score cap d hM hc
  rw [← encode_value_canonical _ hrow, framedRow_value b M cut score cap d hM hcut hcap]

theorem framedRow_spec (b M : Nat) (cut score : SignedWord) (cap d : List Bool)
    (hM : 6*b+2 ≤ M) (hcut : decodeSigned cut = -(b : Int)*(value d : Int))
    (hcap : cap = encode (PEJ3TaylorBits.commonDen (value d) M)) :
    let row := framedRow b M cut score cap d
    row.bits = encode (PEJ3WeightWords.numerator b (decodeSigned score) (value d) M) ∧
    row.table = (build d M).tape ∧ row.branch = weightBranchBits score cut ∧
    row.coeffMoves = (if weightBranchBits score cut = .taylor then
      (framedResult (value d) M (6*b+2) [] []).moves else ⟨0,0,0,0⟩) ∧
    row.branchScans = weightBranchScans score cut :=
  ⟨framedRow_bits b M cut score cap d hM hcut hcap, framedRow_table b M cut score cap d,
    framedRow_branch b M cut score cap d, framedRow_moves b M cut score cap d,
    framedRow_branchScans b M cut score cap d⟩


/-- Nonpositive signed words may carry either sign when their magnitude
is zero. The sign test short-circuits on negative words. -/
def shifted (score : SignedWord) : Bool :=
  score.1 || !(score.2.any id)

theorem shifted_iff (score : SignedWord) : shifted score = true ↔ decodeSigned score ≤ 0 := by
  obtain ⟨negative, bits⟩ := score
  cases negative
  · have hn : 0 ≤ decodeSigned (false, bits) := Int.natCast_nonneg _
    simp only [shifted, Bool.false_or, Bool.not_eq_true']
    rw [← PEJ3WeightBitCost.decode_zero_iff_any_false (false, bits)]
    omega
  · simp [shifted, decodeSigned, PEJ3BitDivision.signedWord]

/-- The sign is inspected on each accepted frame. An accepted frame with
a nonnegative sign has an all-zero magnitude, so its guard tests every bit. -/
def guardScans (score : SignedWord) : Nat :=
  1 + if score.1 then 0 else score.2.length

structure RowLog where
  sourceMoves : Nat
  outputMoves : Nat
  coeffMoves : Moves
  branch : WeightBranch
  guardScans : Nat
  branchScans : Nat
  hornerScans : Nat
  clipScans : Nat
  deriving DecidableEq, Repr

def rowLog (score : SignedWord) (row : Row) (sourceMoves outputMoves : Nat) : RowLog :=
  ⟨sourceMoves, outputMoves, row.coeffMoves, row.branch, guardScans score,
    row.branchScans, row.hornerScans, row.clipScans⟩

structure Stream where
  source : Cursor
  output : Cursor
  table : Cursor
  weights : List (List Bool)
  logs : List RowLog
  deriving DecidableEq, Repr

/-- Consume each actual source frame and carry the table cursor returned
by its selected arm to the next frame. Advance the independent output
tape through each weight frame, then write its terminator. -/
def scan (b M : Nat) (cut : SignedWord) (cap : List Bool) (table source output : Cursor) :
    Option Stream :=
  if source.right.head? = some Cell.endRows then
    some ⟨source, writeRight Cell.endRows output, table, [], []⟩
  else
    match _h : readWord source with
    | none => none
    | some (word, next, reads) =>
      if shifted word then do
        let row ← eval b M cut word cap table
        let (destination, writes) := writeCells (encodeWord (false, row.bits)) output
        let tail ← scan b M cut cap row.table next destination
        return { tail with
          weights := row.bits :: tail.weights
          logs := rowLog word row reads writes :: tail.logs }
      else none
termination_by source.right.length
decreasing_by exact readWord_decreases _h

def framedWeights (b M : Nat) (cut : SignedWord) (cap d : List Bool)
    (words : List SignedWord) : List (List Bool) :=
  words.map fun w => (framedRow b M cut w cap d).bits

def framedLogs (b M : Nat) (cut : SignedWord) (cap d : List Bool)
    (words : List SignedWord) : List RowLog :=
  words.map fun w =>
    let row := framedRow b M cut w cap d
    rowLog w row (w.2.length+2) (row.bits.length+2)

theorem scan_framed (b M : Nat) (cut : SignedWord) (cap d : List Bool)
    (words : List SignedWord) (past outPast : List Cell) (hM : 6*b+2 ≤ M)
    (hneg : ∀ w ∈ words, decodeSigned w ≤ 0) :
    let weights := framedWeights b M cut cap d words
    scan b M cut cap (build d M).tape ⟨past, encodeRows words ++ [Cell.endRows]⟩ ⟨outPast, []⟩ =
      some ⟨⟨(encodeRows words).reverse ++ past, [Cell.endRows]⟩,
        ⟨(frameWeights weights ++ [Cell.endRows]).reverse ++ outPast, []⟩, (build d M).tape,
        weights, framedLogs b M cut cap d words⟩ := by
  induction words generalizing past outPast with
  | nil =>
    rw [scan]
    rfl
  | cons word words ih =>
    simp only [encodeRows_cons, List.append_assoc]
    rw [scan]
    have hEnd : (encodeWord word ++ (encodeRows words ++ [Cell.endRows])).head? ≠
        some Cell.endRows := by simp [encodeWord]
    simp only [if_neg hEnd]
    split
    · rename_i hNone
      rw [readWord_frame] at hNone
      contradiction
    · rename_i got next reads hSome
      rw [readWord_frame] at hSome
      cases hSome
      have hShift := (shifted_iff word).mpr (hneg word List.mem_cons_self)
      simp only [hShift, if_true, eval_built b M cut word cap d hM, bind, Option.bind,
        PEJ3TapeWrite.writeCells_spec, List.drop_nil, encodeWord_length, framedRow_table]
      rw [ih ((encodeWord word).reverse ++ past) _
        (fun w hw => hneg w (List.mem_cons_of_mem _ hw))]
      simp only [framedWeights, framedLogs, frameWeights, List.map_cons, encodeRows_cons,
        List.reverse_append, List.append_assoc]
      rfl

structure Result where
  cap : List Bool
  capMoves : Moves
  rewindMoves : Nat
  stream : Stream
  deriving DecidableEq, Repr

/-- The first table lookup obtains the common denominator from the last
coefficient. Subsequent lookups occur only in Taylor arms. The input
Taylor precision, cutoff word, table layout, and source are supplied. -/
def replay (b M : Nat) (cut : SignedWord) (table finished : Cursor) : Option Result := do
  let cap ← seekRead M 0 table
  let (source, back) := rewindToFront finished
  let stream ← scan b M cut cap.seed.2 cap.tape source ⟨[], []⟩
  return ⟨cap.seed.2, cap.moves, back, stream⟩

private theorem denominatorFrame (d : List Bool) (M : Nat) :
    (PEJ3PhysicalCoeffSeek.framedResult (value d) M 0 [] []).seed =
      (false, encode (PEJ3TaylorBits.commonDen (value d) M)) := by
  have h := PEJ3PhysicalTableBuild.build_denominator d M
  rw [PEJ3PhysicalTableBuild.build_seekRead d M 0 (Nat.zero_le _)] at h
  have hSeed := Option.some.inj h
  have hNeg : ¬ ((PEJ3TaylorBits.commonDen (value d) M : Nat) : Int) < 0 :=
    not_lt_of_ge (Int.natCast_nonneg _)
  simpa [encodeSigned, hNeg] using hSeed

private theorem capRestored (d : List Bool) (M : Nat) :
    (PEJ3PhysicalCoeffSeek.framedResult (value d) M 0 [] []).tape = (build d M).tape :=
  (PEJ3PhysicalTableBuild.build_seekRead_matches d M 0 (Nat.zero_le _)
    (PEJ3PhysicalTableBuild.build_seekRead d M 0 (Nat.zero_le _))).1

def framedReplay (b M : Nat) (cut : SignedWord) (d : List Bool) (words : List SignedWord) :
    Result :=
  let cap := encode (PEJ3TaylorBits.commonDen (value d) M)
  let weights := framedWeights b M cut cap d words
  ⟨cap, (PEJ3PhysicalCoeffSeek.framedResult (value d) M 0 [] []).moves,
    (encodeRows words).length+1,
    ⟨⟨(encodeRows words).reverse, [Cell.endRows]⟩,
      ⟨(frameWeights weights ++ [Cell.endRows]).reverse, []⟩,
      (build d M).tape, weights, framedLogs b M cut cap d words⟩⟩

/-- The actual two-stage lookup and replay preserve the whole coefficient
tape, consume the shifted frames in order, and append the weight trailer. -/
theorem replay_framed (b M : Nat) (cut : SignedWord) (d : List Bool)
    (words : List SignedWord) (hM : 6*b+2 ≤ M)
    (hneg : ∀ w ∈ words, decodeSigned w ≤ 0) :
    replay b M cut (build d M).tape ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ =
      some (framedReplay b M cut d words) := by
  simp only [replay, PEJ3PhysicalTableBuild.build_seekRead d M 0 (Nat.zero_le _),
    bind, Option.bind, denominatorFrame, capRestored, PEJ3OutputWeights.rewindOutput_spec,
    scan_framed b M cut _ d words [] [] hM hneg, List.append_nil,
    List.length_append, List.length_singleton, framedReplay, pure]
/-- The output cursor from the inclusive KV two-pass entry contains the
expected framed nonpositive score stream. -/
theorem twoPass_output_framed {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → Nat)
    {init : Nat × PEJ3SourceLayoutCost.Initialization} {out : PEJ3PhysicalTwoPass.Result}
    (h : PEJ3PhysicalTwoPass.fromKV q scale stored birth = some (init, out)) :
    let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
    let shifted := PEJ3PhysicalDiff.shiftedWords (List.ofFn A) (PEJ3ScoreBitMax.first A).best
    out.difference.output = ⟨(encodeRows shifted ++ [Cell.endRows]).reverse, []⟩ ∧
      ∀ word ∈ shifted, decodeSigned word ≤ 0 := by
  let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
  have hRows : PEJ3PhysicalTwoPass.run n (PEJ3ScoreTapeReplay.startRows (List.ofFn A)) = some out := by
    obtain ⟨out', hLoaded, hRun⟩ := PEJ3PhysicalTwoPass.fromKV_uses_source q scale stored birth
    rw [h] at hLoaded
    have ho : out = out' := congrArg Prod.snd (Option.some.inj hLoaded)
    rw [ho]
    exact hRun
  obtain ⟨_, _, _, hFrame⟩ := PEJ3PhysicalTwoPass.run_framed A
  rw [hFrame] at hRows
  cases hRows
  refine ⟨rfl, ?_⟩
  intro word hw
  obtain ⟨raw, hr, rfl⟩ := List.mem_map.mp hw
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  rw [PEJ3PhysicalDiff.rowWord_decodes]
  exact PEJ3PhysicalWeightStream.physicallyShifted_nonpos A j


theorem replay_twoPass_framed {n k width : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k width) (birth : Fin (n+1) → Nat)
    {init : Nat × PEJ3SourceLayoutCost.Initialization} {out : PEJ3PhysicalTwoPass.Result}
    (h : PEJ3PhysicalTwoPass.fromKV q scale stored birth = some (init, out))
    (b M : Nat) (cut : SignedWord) (d : List Bool) (hM : 6*b+2 ≤ M) :
    let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
    let shifted := PEJ3PhysicalDiff.shiftedWords (List.ofFn A) (PEJ3ScoreBitMax.first A).best
    replay b M cut (build d M).tape out.difference.output = some (framedReplay b M cut d shifted) := by
  obtain ⟨hframe, hneg⟩ := twoPass_output_framed q scale stored birth h
  rw [hframe]
  exact replay_framed b M cut d _ hM hneg

theorem replay_weights (b M : Nat) (cut : SignedWord) (d : List Bool)
    (words : List SignedWord) (hM : 6*b+2 ≤ M)
    (hneg : ∀ w ∈ words, decodeSigned w ≤ 0)
    (hcut : decodeSigned cut = -(b : Int)*(value d : Int))
    {result : Result}
    (h : replay b M cut (build d M).tape ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ =
      some result) :
    result.stream.weights = words.map (fun w => PEJ3WeightWords.word b (decodeSigned w) (value d) M) := by
  rw [replay_framed b M cut d words hM hneg] at h
  cases h
  change (words.map fun w => (framedRow b M cut w _ d).bits) = _
  apply List.map_congr_left
  intro w _
  exact framedRow_bits b M cut w _ d hM hcut rfl

/-- The weight frames on the physical output can be used immediately by
the existing unsigned reader after moving back to the start. -/
theorem replay_readWeights (b M : Nat) (cut : SignedWord) (d : List Bool)
    (words : List SignedWord) (hM : 6*b+2 ≤ M) (hneg : ∀ w ∈ words, decodeSigned w ≤ 0)
    {result : Result}
    (h : replay b M cut (build d M).tape ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ =
      some result) :
    (PEJ3OutputWeights.readRows Prod.snd (rewindToFront result.stream.output).1).map Prod.fst =
      some result.stream.weights := by
  rw [replay_framed b M cut d words hM hneg] at h
  cases h
  simp only [framedReplay, frameWeights, PEJ3OutputWeights.rewindOutput_spec,
    PEJ3OutputWeights.readRows_framed, Option.map_some, List.map_map, Function.comp_def, List.map_id_fun']
  rfl

/-- Decode the actual output with the cap word read from the same shared
table. The rational contract uses a positive score denominator. -/
theorem replay_values (b M : Nat) (cut : SignedWord) (d : List Bool)
    (words : List SignedWord) (hM : 6*b+2 ≤ M)
    (hneg : ∀ w ∈ words, decodeSigned w ≤ 0)
    (hcut : decodeSigned cut = -(b : Int)*(value d : Int)) (hD : 0 < value d)
    {result : Result}
    (h : replay b M cut (build d M).tape ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ =
      some result) :
    result.stream.weights.map (fun bits => (value bits : ℚ)/(value result.cap : ℚ)) =
      words.map (fun w => J2.rationalExp b ((decodeSigned w : ℚ)/(value d : ℚ))) := by
  have hweights := replay_weights b M cut d words hM hneg hcut h
  rw [replay_framed b M cut d words hM hneg] at h
  cases h
  rw [hweights]
  simp only [framedReplay, encode_value, List.map_map]
  apply List.map_congr_left
  intro w _
  exact (PEJ3WeightWords.word_spec b (decodeSigned w) hD hM).2.2
/-- Sum a field charged the same amount on each selected row. -/
theorem sum_branch_cost {α : Type} (rows : List α) (selected : α → Bool) (cost : α → Nat)
    (charge : Nat) (h : ∀ row ∈ rows, cost row = if selected row then charge else 0) :
    (rows.map cost).sum = (rows.filter selected).length*charge := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
      have hHead := h row List.mem_cons_self
      have hTail := ih (fun r hr => h r (List.mem_cons_of_mem row hr))
      rw [List.map_cons, List.sum_cons, List.filter_cons, hHead, hTail]
      cases hSelected : selected row
      · simp
      · simp [Nat.succ_mul, Nat.add_comm]

theorem framedResult_moves (D M m : Nat) (hm : m ≤ M) :
    let S := (PEJ3ScoreTape.encodeRows (PEJ3PhysicalCoeffSeek.coefficientWords D M)).length
    let moves := (PEJ3PhysicalCoeffSeek.framedResult D M m [] []).moves
    moves.forward = S+1 ∧ moves.rewind = S+1 := by
  obtain ⟨_, _, _, hf, hr⟩ := PEJ3PhysicalCoeffSeek.seekRead_counts D M m hm
    (PEJ3PhysicalCoeffSeek.seekRead_initialized D M m hm)
  exact ⟨hf, hr⟩

/-- Charge the actual supplied shifted word, including any high padding.
Its numerical bound controls the accumulator invariant separately. -/
theorem built_seekRead_horner_scans (d : List Bool) (M m L short : Nat)
    (hm : m ≤ M) (hD : 0 < PEJ3BitSubtract.value d) (hd : PEJ3BitSubtract.value d ≤ 2^L)
    (score : PEJ3ScoreBitInput.SignedWord)
    (hs : score.2.length ≤ short) (ha : (PEJ3ScoreBitInput.decodeSigned score).natAbs ≤ 2^L)
    {result : PEJ3PhysicalCoeffSeek.Result}
    (h : PEJ3PhysicalCoeffSeek.seekRead M m (PEJ3PhysicalTableBuild.build d M).tape = some result) :
    PEJ3WeightBitCost.scanBitsScans score result.seed result.coefficients ≤
      m * PEJ3WeightBitCost.stageBudget short (PEJ3TaylorBits.prefixBits L M+1) := by
  let D := PEJ3BitSubtract.value d
  let a := PEJ3ScoreBitInput.decodeSigned score
  let cs := (PEJ3WeightHornerMeter.seek (M-m) (PEJ3WeightHornerMeter.table D M)).1
  have hcs : cs.length = m+1 := by
    simp only [cs, PEJ3WeightHornerMeter.seek_value, List.length_drop, PEJ3WeightHornerMeter.table_length]
    omega
  have hprefix (t : Nat) :
      (PEJ3WeightHornerMeter.scanFrom a (cs.headD 0) (cs.tail.take t)).1 =
        PEJ3WeightBitCost.hornerPrefix a D M m t := by
    cases he : cs with
    | nil => simp [he] at hcs
    | cons c rest =>
      unfold PEJ3WeightBitCost.hornerPrefix
      rw [show (PEJ3WeightHornerMeter.seek (M-m) (PEJ3WeightHornerMeter.table D M)).1 =
        c :: rest from he]
      rfl
  obtain ⟨_, hpair, _, hlen⟩ := PEJ3PhysicalTableBuild.build_seekRead_matches d M m hm h
  have hseed : result.seed = (PEJ3WeightBitCost.retainedBits D M m).1 :=
    congrArg Prod.fst hpair
  have hcoeff : result.coefficients = (PEJ3WeightBitCost.retainedBits D M m).2 :=
    congrArg Prod.snd hpair
  rw [← hlen]
  apply PEJ3WeightBitCost.scanBitsScans_le score result.seed result.coefficients short
    (PEJ3TaylorBits.prefixBits L M) hs
  · rw [hseed]
    exact PEJ3ScoreBitInput.encodeSigned_canonical _
  · intro c hc
    rw [hcoeff] at hc
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    have hz' : z ∈ PEJ3WeightHornerMeter.table D M := by
      apply List.mem_of_mem_drop
      rw [← PEJ3WeightHornerMeter.seek_value]
      exact List.mem_of_mem_tail hz
    have hzBits := PEJ3WeightHornerMeter.table_word_width hD hd hz'
    exact PEJ3ScoreBitInput.encodeSigned_length_le _ _ (hzBits.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
  · intro t ht
    rw [hlen] at ht
    rw [hseed, hcoeff]
    simp only [PEJ3WeightBitCost.retainedBits, PEJ3ScoreBitInput.encodeSigned_value, ← List.map_take,
      List.map_map, Function.comp_def, List.map_id_fun', id_eq]
    change (PEJ3WeightHornerMeter.scanFrom a (cs.headD 0) (cs.tail.take t)).1.natAbs ≤ _
    rw [hprefix]
    exact (PEJ3WeightBitCost.horner_trace_width a D M m t L hm ht ha hd).1

/-- Each crossed source or output frame has a physical length. The
coefficient meters describe each seek, including the initial cap lookup.
The Boolean meters in the row log charge the stored input width. -/
theorem replay_cost (b M : Nat) (cut : SignedWord) (d : List Bool)
    (words : List SignedWord) (hM : 6*b+2 ≤ M)
    (hneg : ∀ w ∈ words, decodeSigned w ≤ 0) {result : Result}
    (h : replay b M cut (build d M).tape ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ =
      some result) :
    let tally := (words.filter fun w => weightBranchBits w cut == .taylor).length
    let cells := (encodeRows (PEJ3PhysicalCoeffSeek.coefficientWords (value d) M)).length+1
    let logs := result.stream.logs
    result.rewindMoves = (encodeRows words).length+1 ∧
      (logs.map RowLog.sourceMoves).sum = (encodeRows words).length ∧
      (logs.map RowLog.outputMoves).sum+1 = (frameWeights result.stream.weights).length+1 ∧
      result.capMoves.forward + (logs.map fun l => l.coeffMoves.forward).sum = (tally+1)*cells ∧
      result.capMoves.rewind + (logs.map fun l => l.coeffMoves.rewind).sum = (tally+1)*cells := by
  rw [replay_framed b M cut d words hM hneg] at h
  cases h
  let cap := encode (PEJ3TaylorBits.commonDen (value d) M)
  let cells := (encodeRows (PEJ3PhysicalCoeffSeek.coefficientWords (value d) M)).length+1
  let logs := framedLogs b M cut cap d words
  let selected := fun w => weightBranchBits w cut == .taylor
  let row := fun w => framedRow b M cut w cap d
  let forward := fun w => (row w).coeffMoves.forward
  let backward := fun w => (row w).coeffMoves.rewind
  have ⟨hf, hb⟩ := framedResult_moves (value d) M (6*b+2) hM
  have ⟨hcapf, hcapb⟩ := framedResult_moves (value d) M 0 (Nat.zero_le _)
  have hForward (w : SignedWord) (_ : w ∈ words) :
      forward w = if selected w then cells else 0 := by
    dsimp only [forward, row, selected]
    rw [framedRow_moves]
    by_cases hw : weightBranchBits w cut = .taylor
    · simpa [hw, cells] using hf
    · simp [hw, Moves.forward]
  have hBackward (w : SignedWord) (_ : w ∈ words) :
      backward w = if selected w then cells else 0 := by
    dsimp only [backward, row, selected]
    rw [framedRow_moves]
    by_cases hw : weightBranchBits w cut = .taylor
    · simpa [hw, cells] using hb
    · simp [hw]
  have hSrc : (logs.map RowLog.sourceMoves).sum = (encodeRows words).length := by
    rw [encodeRows_length]
    simp only [logs, framedLogs, List.map_map]
    rfl
  have hDst : (logs.map RowLog.outputMoves).sum =
      (frameWeights (framedWeights b M cut cap d words)).length := by
    rw [frameWeights, encodeRows_length]
    simp only [logs, framedLogs, framedWeights, List.map_map]
    rfl
  refine ⟨rfl, hSrc, congrArg (·+1) hDst, ?_, ?_⟩
  · simp only [framedReplay, framedLogs, List.map_map]
    change _ + (words.map forward).sum = ((words.filter selected).length+1)*cells
    rw [hcapf, sum_branch_cost words selected forward cells hForward, Nat.succ_mul, Nat.add_comm]
  · simp only [framedReplay, framedLogs, List.map_map]
    change _ + (words.map backward).sum = ((words.filter selected).length+1)*cells
    rw [hcapb, sum_branch_cost words selected backward cells hBackward, Nat.succ_mul, Nat.add_comm]

/-- For each accepted source frame, the returned ledger records its
actual moves and circuit visits. The only coefficient movement is the
Taylor lookup, whose record contains entry, skip, read, and rewind. -/
theorem replay_logs (b M : Nat) (cut : SignedWord) (d : List Bool)
    (words : List SignedWord) (hM : 6*b+2 ≤ M)
    (hneg : ∀ w ∈ words, decodeSigned w ≤ 0) {result : Result}
    (h : replay b M cut (build d M).tape ⟨(encodeRows words ++ [Cell.endRows]).reverse, []⟩ =
      some result) :
    let cap := result.cap
    let read := PEJ3PhysicalCoeffSeek.framedResult (value d) M (6*b+2) [] []
    result.stream.logs = words.map (fun w =>
      let branch := weightBranchBits w cut
      let row := framedRow b M cut w cap d
      ⟨w.2.length+2, row.bits.length+2,
        if branch = .taylor then read.moves else ⟨0,0,0,0⟩,
        branch, guardScans w, weightBranchScans w cut,
        if branch = .taylor then scanBitsScans w read.seed read.coefficients else 0,
        if branch = .taylor then clipBitsScans cap (scanBits w read.seed read.coefficients) else 0⟩) := by
  rw [replay_framed b M cut d words hM hneg] at h
  cases h
  simp only [framedReplay, framedLogs, rowLog, framedRow_moves, framedRow_branch,
    framedRow_branchScans, framedRow_hornerScans, framedRow_clipScans]

/-- On a Taylor row the circuit scan bound uses the stored score length.
Other arms have zero Horner visits. -/
theorem framedRow_horner_bound (b M L short : Nat) (cut score : SignedWord) (cap d : List Bool)
    (hM : 6*b+2 ≤ M) (hD : 0 < value d) (hd : value d ≤ 2^L)
    (hs : score.2.length ≤ short) (ha : (decodeSigned score).natAbs ≤ 2^L) :
    (framedRow b M cut score cap d).hornerScans ≤
      if weightBranchBits score cut = .taylor then
        (6*b+2) * PEJ3WeightBitCost.stageBudget short (PEJ3TaylorBits.prefixBits L M+1)
      else 0 := by
  rw [framedRow_hornerScans]
  split
  · exact built_seekRead_horner_scans d M _ L short hM hD hd score hs ha
      (PEJ3PhysicalTableBuild.build_seekRead d M _ hM)
  · exact Nat.le_refl _

#print axioms eval_built
#print axioms framedRow_table
#print axioms framedRow_branch
#print axioms framedRow_moves
#print axioms framedRow_branchScans
#print axioms framedRow_hornerScans
#print axioms framedRow_clipScans
#print axioms framedRow_canonical
#print axioms framedRow_value
#print axioms framedRow_bits
#print axioms framedRow_spec
#print axioms shifted_iff
#print axioms scan_framed
#print axioms replay_framed
#print axioms twoPass_output_framed
#print axioms replay_twoPass_framed
#print axioms replay_weights
#print axioms replay_readWeights
#print axioms replay_values
#print axioms sum_branch_cost
#print axioms framedResult_moves
#print axioms built_seekRead_horner_scans
#print axioms replay_cost
#print axioms replay_logs
#print axioms framedRow_horner_bound

section Checks

private def fixture : List SignedWord :=
  [(false, [false]), (true, [false, false, false]), (true, [false, false, true]),
    (true, [true, true, false, false]), (true, [false, true, false])]

private def finished (scores : List SignedWord) : Cursor :=
  ⟨(encodeRows scores ++ [Cell.endRows]).reverse, []⟩

private def fixtureTable : Cursor := (build [true, true, false] 9).tape

private def fixtureReplay : Option Result :=
  replay 1 9 (true, [true, true, false]) fixtureTable (finished fixture)

#guard fixtureReplay.map (fun r => (value r.cap, r.stream.weights.map value)) =
  some (7142567040, [7142567040, 7142567040, 0, 2627621451, 3667116672])
#guard fixtureReplay.map (fun r => r.stream.logs.map RowLog.branch) =
  some [.unitWeight, .unitWeight, .cutoff, .taylor, .taylor]
#guard fixtureReplay.map (fun r =>
    (r.rewindMoves, (r.stream.logs.map RowLog.sourceMoves).sum,
      (r.stream.logs.map RowLog.outputMoves).sum+1)) = some (25, 24, 141)
#guard fixtureReplay.map (fun r =>
    (r.capMoves, r.stream.logs.map (fun l => l.coeffMoves), r.stream.table == fixtureTable)) =
  some (⟨1, 175, 35, 211⟩, [⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩,
    ⟨1, 3, 207, 211⟩, ⟨1, 3, 207, 211⟩], true)
#guard fixtureReplay.bind (fun first =>
    (replay 1 9 (true, [true, true, false]) first.stream.table (finished fixture)).map
      (fun second => first == second)) = some true
#guard (replay 1 9 (true, [true, true]) fixtureTable
    (finished [(false, [true, false])])).isNone
#guard (replay 1 9 (true, [true, true]) fixtureTable
    ⟨[.endRows, .bit true, .sign true], []⟩).isNone
#guard (replay 1 9 (true, [true, true]) fixtureTable (finished [])).map
    (fun r => (r.capMoves.forward, r.stream.logs.length, r.stream.weights.length)) =
  some (211, 0, 0)

private def mixedCache : Fin 3 → I10.KV 1 1 :=
  let first := I10.writeCache 1 (Fin.elim0 : Fin 0 → I10.KV 1 1) ⟨![-1/2], ![0]⟩
  let second := I10.writeCache 2 first ⟨![0], ![0]⟩
  I10.writeCache 3 second ⟨![1/2], ![0]⟩

private def mixedBirth : Fin 3 → Nat :=
  PEJ3BornWords.writeBirths 3 (PEJ3BornWords.writeBirths 2
    (PEJ3BornWords.writeBirths 1 (Fin.elim0 : Fin 0 → Nat)))

#guard (do
  let (init, scores) ← PEJ3PhysicalTwoPass.fromKV ![1/3] (2/5) mixedCache mixedBirth
  let result ← replay 2 14 (encodeSigned (-8)) (build (encode init.1) 14).tape
    scores.difference.output
  pure (init.1, result.stream.logs.map RowLog.branch, result.stream.weights.map value)) =
  some (4, [.cutoff, .taylor, .unitWeight], [0, 3167082220913426432, 23401744351572787200])

end Checks
end CoconutDecember.PEJ3PhysicalWeightReplay
