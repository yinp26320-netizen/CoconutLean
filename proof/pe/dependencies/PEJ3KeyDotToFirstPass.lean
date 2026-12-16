import PEJ3QueryNumeratorFrames
import PEJ3CacheBirthWrite
import PEJ3KVInputTape
import PEJ3PhysicalFirstPass

/-! Build the common-grid score source directly from the saved cache and
rational frames, then execute the existing physical maximum pass. -/

namespace CoconutDecember.PEJ3KeyDotToFirstPass

open PEJ3ScoreTape (Cell Cursor encodeRows)
open PEJ3ScoreBitInput (SignedWord)

open scoped BigOperators
open PEJ3ScoreBitInput (SignedWord decodeSigned encodeSigned)
open PEJ3WeightBitCost (hornerProduct horner_product_value hornerStep hornerStepScans
  normalizedStep normalizedStep_value trimBitsMeter trimBits trimBitsScans trimBits_spec)
open PEJ3BitSubtract (value digit)
open PEJ3BitMultiply (mulScans)
open PEJ3WeightEncode (encode encode_value)
open PEJ3PhysicalTableBuild (trimBits_eq_encode)

/-- Fold the signed dot by the Boolean multiply-add and trim after each
coordinate. Count the same passes on the actual intermediate words. -/
def dotFrom : List SignedWord → List SignedWord → SignedWord → SignedWord × Nat
  | q :: qs, k :: ks, acc =>
    let raw := hornerStep q k acc
    let trimmed := trimBitsMeter raw.2
    let tail := dotFrom qs ks (raw.1, trimmed.1)
    (tail.1, hornerStepScans q k acc + trimmed.2 + tail.2)
  | _, _, acc => (acc, 0)

theorem dotFrom_value (qs ks : List SignedWord) (acc : SignedWord) :
    decodeSigned (dotFrom qs ks acc).1 = decodeSigned acc +
      (List.zipWith (fun q k => decodeSigned q * decodeSigned k) qs ks).sum := by
  induction qs generalizing ks acc with
  | nil => simp [dotFrom]
  | cons q qs ih =>
    cases ks with
    | nil => simp [dotFrom]
    | cons k ks =>
      change decodeSigned (dotFrom qs ks (normalizedStep q k acc)).1 = _
      rw [ih, normalizedStep_value, List.zipWith_cons_cons, List.sum_cons]
      ring

/-- Each extra low zero contributes one output cell. -/
private def shiftLow : Nat → List Bool → List Bool
  | 0, bits => bits
  | gap+1, bits => false :: shiftLow gap bits

private theorem shiftLow_length (gap : Nat) (bits : List Bool) :
    (shiftLow gap bits).length = bits.length+gap := by
  induction gap with
  | zero => rfl
  | succ gap ih => simp only [shiftLow, List.length_cons, ih, Nat.add_succ]

private theorem shiftLow_value (gap : Nat) (bits : List Bool) :
    value (shiftLow gap bits) = value bits * 2^gap := by
  induction gap with
  | zero => simp [shiftLow]
  | succ gap ih =>
    simp only [shiftLow, value, digit, Nat.zero_add, ih, Nat.pow_succ]
    ac_rfl

private theorem shiftSigned_value (gap : Nat) (w : SignedWord) :
    decodeSigned (w.1, shiftLow gap w.2) = decodeSigned w * 2^gap := by
  obtain ⟨negative, bits⟩ := w
  cases negative <;> simp [decodeSigned, PEJ3BitDivision.signedWord, shiftLow_value]

private theorem score_normalize_signed (sign : Bool) (bits : List Bool) :
    ((if (trimBits bits).isEmpty then false else sign), trimBits bits) =
      encodeSigned (decodeSigned (sign, bits)) := by
  rw [trimBits_eq_encode]
  cases sign with
  | false => simp [encodeSigned, decodeSigned, PEJ3BitDivision.signedWord]
  | true =>
    by_cases hz : value bits = 0
    · simp [encodeSigned, decodeSigned, PEJ3BitDivision.signedWord, hz]
    · have hpos : 0 < value bits := Nat.pos_of_ne_zero hz
      have hne : (encode (value bits)).isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr fun h => hz
          ((encode_value (value bits)).symm.trans (congrArg value h))
      simp [encodeSigned, decodeSigned, PEJ3BitDivision.signedWord, hne, hpos]

/-- Form a signed score numerator from lifted query and on-birth key
words, then align it to the common grid. Scale supplies the multiplier
bits of the final multiplication. The raw shift can be all zero, so
trim and clear the sign of zero before forming a framed record. -/
def scoreWord (q key : List SignedWord) (scale : SignedWord) (gap : Nat) : SignedWord × Nat :=
  let dot := dotFrom q key (false, [])
  let scaled := hornerProduct dot.1 scale
  let raw := shiftLow gap scaled.2
  let trimmed := trimBitsMeter raw
  let negative := if trimmed.1.isEmpty then false else scaled.1
  ((negative, trimmed.1), dot.2 + (mulScans dot.1.2 scale.2+1) + gap + trimmed.2 + 1)

theorem scoreWord_eq_encode_zip (q key : List SignedWord) (scale : SignedWord) (gap : Nat) :
    (scoreWord q key scale gap).1 = encodeSigned (decodeSigned scale *
      (List.zipWith (fun x y => decodeSigned x * decodeSigned y) q key).sum * 2^gap) := by
  let dot := dotFrom q key (false, [])
  let scaled := hornerProduct dot.1 scale
  let raw := shiftLow gap scaled.2
  change ((if (trimBits raw).isEmpty then false else scaled.1), trimBits raw) = _
  rw [score_normalize_signed, show raw = shiftLow gap scaled.2 from rfl, shiftSigned_value]
  have hScaled : decodeSigned scaled = decodeSigned dot.1 * decodeSigned scale :=
    horner_product_value dot.1 scale
  have hDot : decodeSigned dot.1 = (List.zipWith (fun x y => decodeSigned x * decodeSigned y) q key).sum := by
    simpa only [decodeSigned, PEJ3BitDivision.signedWord, Bool.false_eq_true, if_false, value,
      Int.natCast_zero, zero_add] using dotFrom_value q key (false, [])
  rw [hScaled, hDot, Int.mul_comm _ (decodeSigned scale)]

private theorem zipWith_ofFn {α β γ : Type} (f : α → β → γ) {k : Nat}
    (q : Fin k → α) (key : Fin k → β) :
    List.zipWith f (List.ofFn q) (List.ofFn key) = List.ofFn (fun i => f (q i) (key i)) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

theorem scoreWord_eq_encode {k : Nat} (q key : Fin k → SignedWord)
    (scale : SignedWord) (gap : Nat) :
    (scoreWord (List.ofFn q) (List.ofFn key) scale gap).1 =
      encodeSigned (decodeSigned scale * (∑ i, decodeSigned (q i)*decodeSigned (key i)) * 2^gap) := by
  rw [scoreWord_eq_encode_zip, zipWith_ofFn, List.sum_ofFn]

/-- In addition to the dot meter, charge scale multiplication and its
sign, the low zero cells, a full trim, and the final zero-sign decision. -/
theorem scoreWord_scans_eq (q key : List SignedWord) (scale : SignedWord) (gap : Nat) :
    let dot := dotFrom q key (false, [])
    let scaled := hornerProduct dot.1 scale
    (scoreWord q key scale gap).2 = dot.2 + (mulScans dot.1.2 scale.2+1) + gap +
      (scaled.2.length+gap) + 1 := by
  let dot := dotFrom q key (false, [])
  let scaled := hornerProduct dot.1 scale
  let raw := shiftLow gap scaled.2
  change dot.2 + (mulScans dot.1.2 scale.2+1) + gap + trimBitsScans raw + 1 = _
  rw [(trimBits_spec raw).2.2.2, show raw.length = scaled.2.length+gap from shiftLow_length ..]

open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord skipFrames skipFrames_framed)

private theorem readCacheBirth_framed (birth : Nat) (past tail : List Cell) :
    PEJ3ScoreDenominatorFrame.readBirthMax 1 ⟨past, encodeBirth birth ++ tail⟩ =
      some (birth, ⟨(encodeBirth birth).reverse ++ past, tail⟩, birth + 1) := by
  simpa [PEJ3ScoreDenominatorFrame.birthMaxCells, encodeBirth] using
    PEJ3ScoreDenominatorFrame.readBirthMax_framed [birth] past tail

/-- Read the birth precision and key words, and scan through the value
frames on the same immutable source tape. The count charges each move. -/
def readCacheRecord (k d : Nat) (source : Cursor) :
    Option ((Nat × List SignedWord) × Cursor × Nat) := do
  let (birth, source, birthMoves) ← PEJ3ScoreDenominatorFrame.readBirthMax 1 source
  let (keys, source, keyMoves) ← PEJ3SourceInit.readSourcePrefix k source
  let (source, valueMoves) ← skipFrames d source
  return ((birth, keys), source, birthMoves + keyMoves + valueMoves)

theorem readCacheRecord_framed {k d : Nat} (row : CacheRow k d) (past tail : List Cell) :
    readCacheRecord k d ⟨past, encodeRecord row ++ tail⟩ =
      some ((row.birth, List.ofFn row.keys), ⟨(encodeRecord row).reverse ++ past, tail⟩,
        (encodeRecord row).length) := by
  have hkeys (left right : List Cell) :
      PEJ3SourceInit.readSourcePrefix k ⟨left, encodeRows (List.ofFn row.keys) ++ right⟩ =
        some (List.ofFn row.keys, ⟨(encodeRows (List.ofFn row.keys)).reverse ++ left, right⟩,
          (encodeRows (List.ofFn row.keys)).length) := by
    simpa only [List.length_ofFn] using
      PEJ3QueryNumeratorFrames.readSourcePrefix_framed (List.ofFn row.keys) left right
  have hvalues (left right : List Cell) :
      skipFrames d ⟨left, encodeRows (List.ofFn row.values) ++ right⟩ =
        some (⟨(encodeRows (List.ofFn row.values)).reverse ++ left, right⟩,
          (encodeRows (List.ofFn row.values)).length) := by
    simpa only [List.length_ofFn] using skipFrames_framed (List.ofFn row.values) left right
  simp only [readCacheRecord, encodeRecord, List.append_assoc, readCacheBirth_framed,
    hkeys, hvalues, bind, Option.bind]
  simp [encodeBirth, List.reverse_append, List.append_assoc, Nat.add_assoc]
  omega

/-- Read a specified number of inclusive cache rows, then check the
terminator in place. The reported count is the number of adjacent moves;
the final stationary check inspects one more cell. -/
def readCache (k d : Nat) : Nat → Cursor → Option (List (Nat × List SignedWord) × Cursor × Nat)
  | 0, source =>
    match source.right with
    | .endRows :: _ => some ([], source, 0)
    | _ => none
  | count + 1, source => do
    let (row, source, rowMoves) ← readCacheRecord k d source
    let (rows, source, restMoves) ← readCache k d count source
    return (row :: rows, source, rowMoves + restMoves)

theorem readCache_framed {k d : Nat} (rows : List (CacheRow k d)) (past tail : List Cell) :
    readCache k d rows.length ⟨past, cacheCells rows ++ .endRows :: tail⟩ =
      some (rows.map (fun row => (row.birth, List.ofFn row.keys)),
        ⟨(cacheCells rows).reverse ++ past, .endRows :: tail⟩, (cacheCells rows).length) := by
  induction rows generalizing past with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.length_cons, cacheCells, List.flatMap_cons, List.append_assoc,
      readCache, readCacheRecord_framed, bind, Option.bind]
    simp only [cacheCells] at ih
    rw [ih]
    simp [List.reverse_append, List.append_assoc]

open scoped BigOperators
open I10 J3 PEJ3ScoreInput
open PEJ3CacheValueProjection (CacheRow)
open PEJ3CacheBirthWrite (Represents)
open PEJ3ScoreBitInput (SignedWord decodeSigned encodeSigned encodeSigned_value)

/-- The key cells read at their original birth scale already encode the
same integers used by the exact rational score specification. -/
theorem cache_keyNumerator_of_rep {N k d : ℕ} (birth : Fin N → ℕ)
    (stored : Fin N → KV k d) (rows : Fin N → CacheRow k d)
    (hRep : ∀ j, Represents (rows j) (birth j) (stored j)) (j : Fin N) (i : Fin k) :
    decodeSigned ((rows j).keys i) = PEJ3BornWords.keyNum birth stored j i :=
  (PEJ3BornWords.birthNum_of_rep ((hRep j).2.1 i).symm).symm

/-- The word representation provides all the birth-grid witnesses needed
by the rational read. Padding and signed zero are allowed. -/
theorem cache_onGrid_of_rep {N k d : ℕ} (birth : Fin N → ℕ)
    (stored : Fin N → KV k d) (rows : Fin N → CacheRow k d)
    (hRep : ∀ j, Represents (rows j) (birth j) (stored j)) :
    ∀ j, PEJ3ScoreBits.OnKVGrid (birth j) (stored j) := by
  intro j
  exact ⟨fun i => ⟨_, ((hRep j).2.1 i).symm⟩, fun i => ⟨_, ((hRep j).2.2 i).symm⟩⟩

/-- The Boolean dot product, scalar multiply and birth lift emit the
canonical score word on the same unreduced grid as the rational read. -/
theorem scoreWord_raw {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (birth : Fin (n+1) → ℕ) (stored : Fin (n+1) → KV k d)
    (rows : Fin (n+1) → CacheRow k d) (queryWords : Fin k → SignedWord)
    (scaleWord : SignedWord) (hRep : ∀ j, Represents (rows j) (birth j) (stored j))
    (hQuery : ∀ i, decodeSigned (queryWords i) = PEJ3QueryGrid.numerator q i)
    (hScale : decodeSigned scaleWord = scale.num) (j : Fin (n+1)) :
    (scoreWord (List.ofFn queryWords) (List.ofFn (rows j).keys) scaleWord
      (commonGrid birth - (rows j).birth)).1 =
      encodeSigned ((scoreGrid q scale stored birth).raw j) := by
  rw [scoreWord_eq_encode, (hRep j).1, hScale]
  simp only [hQuery, cache_keyNumerator_of_rep birth stored rows hRep, scoreGrid,
    Vector.getElem_ofFn, alignedDot, PEJ3ScoreBits.liftKey, mul_assoc]

/-- The bits computed and emitted by the score producer decode to the
scaled rational dot on the already written cache key. -/
theorem scoreWord_raw_div {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (birth : Fin (n+1) → ℕ) (stored : Fin (n+1) → KV k d)
    (rows : Fin (n+1) → CacheRow k d) (queryWords : Fin k → SignedWord)
    (scaleWord : SignedWord) (hRep : ∀ j, Represents (rows j) (birth j) (stored j))
    (hQuery : ∀ i, decodeSigned (queryWords i) = PEJ3QueryGrid.numerator q i)
    (hScale : decodeSigned scaleWord = scale.num) (j : Fin (n+1)) :
    (decodeSigned (scoreWord (List.ofFn queryWords) (List.ofFn (rows j).keys) scaleWord
      (commonGrid birth - (rows j).birth)).1 : ℚ) /
      ((scoreGrid q scale stored birth).denominator : ℚ) =
      scale * rationalDot q (stored j).key := by
  rw [scoreWord_raw q scale birth stored rows queryWords scaleWord hRep hQuery hScale j,
    encodeSigned_value]
  exact scoreGrid_raw_div q scale stored birth (cache_onGrid_of_rep birth stored rows hRep) j

open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows readWord readWord_frame)
open PEJ3ScoreBitInput (SignedWord decodeSigned encodeSigned)
open PEJ3CacheValueProjection (CacheRow cacheCells)
open PEJ3SourceLayoutCost (Initialization initializeSource)
open PEJ3SourceInit (readSourcePrefix)

/-- Copy the observed birth counts to a temporary unary tape for the
existing score denominator builder. -/
private def initializeBirths (births : List Nat) : Initialization :=
  let cells := PEJ3ScoreDenominatorFrame.birthMaxCells births
  let (written, writes) := PEJ3TapeWrite.writeCells cells ⟨[], []⟩
  let (front, rewinds) := PEJ3SourceLayoutCost.rewindToFront written
  ⟨front, writes, writes, rewinds⟩

private theorem initializeBirths_spec (births : List Nat) :
    let cells := PEJ3ScoreDenominatorFrame.birthMaxCells births
    initializeBirths births = ⟨⟨[], cells⟩, cells.length, cells.length, cells.length⟩ := by
  simp [initializeBirths, PEJ3TapeWrite.writeCells_spec, PEJ3SourceLayoutCost.rewindToFront_spec]

private def scoreRuns (query : List SignedWord) (scale : SignedWord) (common : Nat)
    (rows : List (Nat × List SignedWord)) : List (SignedWord × Nat) :=
  rows.map fun row => scoreWord query row.2 scale (common-row.1)

/-- Source-building work. The physical first pass has its own cost. -/
structure Work where
  reads : Nat
  writes : Nat
  headMoves : Nat
  booleanScans : Nat
  deriving DecidableEq, Repr

structure Result where
  cacheAfter : Cursor
  scaleAfter : Cursor
  denominator : PEJ3ScoreDenominatorFrame.BuildResult
  query : PEJ3QueryNumeratorFrames.BuildResult
  rawSource : Initialization
  firstPass : PEJ3PhysicalFirstPass.Result
  work : Work
  deriving DecidableEq, Repr

private def workBeforeFirst (cacheMoves scaleDenMoves queryWordMoves scaleNumMoves : Nat)
    (births raw : Initialization) (den : PEJ3ScoreDenominatorFrame.BuildResult)
    (q : PEJ3QueryNumeratorFrames.BuildResult) (dotScans : Nat) : Work :=
  ⟨cacheMoves + 1 + den.cellReads + scaleDenMoves + q.cellReads + queryWordMoves + scaleNumMoves,
    births.writes + den.outputWrites + q.outputWrites + raw.writes,
    cacheMoves + births.rightMoves + births.leftMoves + den.headMoves + den.product.moves +
      scaleDenMoves + q.headMoves + queryWordMoves + scaleNumMoves + raw.rightMoves + raw.leftMoves,
    den.booleanScans + q.booleanScans + dotScans⟩

/-- Read the inclusive frozen cache, the query numerator frames, a shared
factor tape (scale denominator first), and the scale numerator frame.
The first pass receives the cursor returned by writing the computed scores. -/
def run (n k d : Nat) (cache nums factors scaleNum : Cursor) : Option Result := do
  let (rows, cacheAfter, cacheMoves) ← readCache k d (n+1) cache
  let births := initializeBirths (rows.map Prod.fst)
  let den ← PEJ3ScoreDenominatorFrame.build k (n+1) factors births.cursor []
  let front ← PEJ3QueryNumeratorFrames.rewindPrefix den.product.moves den.product.next
  let (_, queryDen, scaleDenMoves) ← readWord front
  let query ← PEJ3QueryNumeratorFrames.build k nums queryDen []
  let (queryWords, _, queryWordMoves) ← readSourcePrefix k query.coefficients
  let (scale, scaleAfter, scaleNumMoves) ← readWord scaleNum
  let runs := scoreRuns queryWords scale den.commonBirth rows
  let raw := initializeSource (runs.map Prod.fst)
  let pass ← PEJ3PhysicalFirstPass.run n raw.cursor
  let work := workBeforeFirst cacheMoves scaleDenMoves queryWordMoves scaleNumMoves births raw
    den query (runs.map Prod.snd).sum
  return ⟨cacheAfter, scaleAfter, den, query, raw, pass, work⟩

private theorem denominator_product (k count : Nat) (factors births : Cursor)
    {p : PEJ3ScoreDenominatorFrame.Product}
    {out : PEJ3ScoreDenominatorFrame.BuildResult}
    (hp : PEJ3ScoreDenominatorFrame.readProduct (k+1) factors = some p)
    (hr : PEJ3ScoreDenominatorFrame.build k count factors births [] = some out) :
    out.product = p := by
  simp only [PEJ3ScoreDenominatorFrame.build, hp, bind, Option.bind] at hr
  cases hb : PEJ3ScoreDenominatorFrame.readBirthMax count births with
  | none => simp [hb] at hr
  | some result =>
    rcases result with ⟨common, after, moves⟩
    simp only [hb, pure, Option.some.injEq] at hr
    cases hr
    rfl

private theorem scoreRuns_sources {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → Nat)
    (rows : Fin (n+1) → CacheRow k d) (scaleWord : SignedWord)
    (hRep : ∀ j, PEJ3CacheBirthWrite.Represents (rows j) (birth j) (stored j))
    (hScale : decodeSigned scaleWord = scale.num) :
    let grid := PEJ3ScoreInput.scoreGrid q scale stored birth
    let qs := fun i => encodeSigned (PEJ3QueryGrid.numerator q i)
    let data := List.ofFn (fun j => ((rows j).birth, List.ofFn (rows j).keys))
    (scoreRuns (List.ofFn qs) scaleWord grid.commonBirth data).map Prod.fst =
      List.ofFn (fun j => encodeSigned (grid.raw j)) := by
  dsimp only
  rw [scoreRuns, List.map_map, List.map_ofFn]
  exact congrArg List.ofFn (funext (scoreWord_raw q scale birth stored rows _ scaleWord
    hRep (fun _ => PEJ3ScoreBitInput.encodeSigned_value _) hScale))

/-- The new source tape agrees with the host reference. The first pass
reads this tape directly. The premises identify the saved rational frames
and frozen born-cache records. -/
theorem run_framed {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → Nat)
    (rows : Fin (n+1) → CacheRow k d) (num : Fin k → SignedWord)
    (queryDen : Fin k → List Bool) (scaleNum : SignedWord) (scaleDen : List Bool)
    (hRep : ∀ j, PEJ3CacheBirthWrite.Represents (rows j) (birth j) (stored j))
    (hNum : ∀ i, decodeSigned (num i) = (q i).num)
    (hQueryDen : ∀ i, PEJ3BitSubtract.value (queryDen i) = (q i).den)
    (hScaleNum : decodeSigned scaleNum = scale.num)
    (hScaleDen : PEJ3BitSubtract.value scaleDen = scale.den)
    (cachePast cacheTail numPast numTail factorPast factorTail scalePast scaleTail : List Cell) :
    let records := cacheCells (List.ofFn rows)
    let factors := encodeRows (PEJ3ScoreDenominatorFrame.denominatorWords scaleDen (List.ofFn queryDen))
    let grid := PEJ3ScoreInput.scoreGrid q scale stored birth
    let A := fun j => encodeSigned (grid.raw j)
    let dFrame := encodeWord (false, PEJ3WeightEncode.encode grid.denominator)
    ∃ out, run n k d ⟨cachePast, records ++ Cell.endRows :: cacheTail⟩
        ⟨numPast, encodeRows (List.ofFn num) ++ numTail⟩
        ⟨factorPast, factors ++ factorTail⟩ ⟨scalePast, encodeWord scaleNum ++ scaleTail⟩ = some out ∧
      out.cacheAfter = ⟨records.reverse ++ cachePast, Cell.endRows :: cacheTail⟩ ∧
      out.scaleAfter = ⟨(encodeWord scaleNum).reverse ++ scalePast, scaleTail⟩ ∧
      out.denominator.commonBirth = grid.commonBirth ∧
      out.denominator.denominator = ⟨[], dFrame⟩ ∧
      out.rawSource = (PEJ3KVInputTape.fromKV q scale stored birth).2 ∧
      out.rawSource.cursor = PEJ3ScoreTapeReplay.startRows (List.ofFn A) ∧
      PEJ3PhysicalFirstPass.run n out.rawSource.cursor = some out.firstPass ∧
      out.firstPass.best = (PEJ3ScoreBitMax.first A).best ∧
      out.firstPass.bestIndex = (PEJ3MaxIndex.bestIndex A).val ∧
      out.firstPass.source = ⟨(encodeRows (List.ofFn A)).reverse, [Cell.endRows]⟩ ∧
      out.firstPass.cost = PEJ3PhysicalFirstPass.framedCost A ∧
      out.work.reads = records.length + 1 + out.denominator.cellReads + (scaleDen.length+2) +
        out.query.cellReads + out.query.outputWrites + (scaleNum.2.length+2) ∧
      out.work.writes = (PEJ3ScoreDenominatorFrame.birthMaxCells (List.ofFn birth)).length +
        out.denominator.outputWrites + out.query.outputWrites + out.rawSource.writes ∧
      out.work.headMoves = records.length +
        2*(PEJ3ScoreDenominatorFrame.birthMaxCells (List.ofFn birth)).length +
        out.denominator.headMoves + out.denominator.product.moves + (scaleDen.length+2) +
        out.query.headMoves + out.query.outputWrites + (scaleNum.2.length+2) +
        out.rawSource.rightMoves + out.rawSource.leftMoves ∧
      out.work.booleanScans = out.denominator.booleanScans + out.query.booleanScans +
        (List.ofFn fun j =>
          (scoreWord (List.ofFn (fun i => encodeSigned (PEJ3QueryGrid.numerator q i)))
            (List.ofFn (rows j).keys) scaleNum (grid.commonBirth - (rows j).birth)).2).sum := by
  dsimp only
  let records := cacheCells (List.ofFn rows)
  let data := List.ofFn (fun j => ((rows j).birth, List.ofFn (rows j).keys))
  let cacheAfter : Cursor := ⟨records.reverse ++ cachePast, Cell.endRows :: cacheTail⟩
  have hCache := readCache_framed (List.ofFn rows) cachePast cacheTail
  rw [List.length_ofFn, List.map_ofFn] at hCache
  have hBirths : data.map Prod.fst = List.ofFn birth := by
    dsimp only [data]
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => (hRep j).1)
  let birthInit := initializeBirths (List.ofFn birth)
  let factorWords := PEJ3ScoreDenominatorFrame.denominatorWords scaleDen (List.ofFn queryDen)
  let factorCells := encodeRows factorWords
  let factorFront : Cursor := ⟨factorPast, factorCells ++ factorTail⟩
  let queryDenWords : Fin k → SignedWord := fun i => (false, queryDen i)
  let queryDenCells := encodeRows (List.ofFn queryDenWords)
  let scaleDenFrame := encodeWord (false, scaleDen)
  have hFShape : factorCells = scaleDenFrame ++ queryDenCells := by
    simp only [factorCells, factorWords, PEJ3ScoreDenominatorFrame.denominatorWords,
      PEJ3ScoreTape.encodeRows_cons, List.map_ofFn]
    rfl
  have hQueryDens : (List.ofFn queryDen).map PEJ3BitSubtract.value =
      List.ofFn (fun i => (q i).den) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext hQueryDen)
  obtain ⟨den, hDenRun, hCommon, hDenFrame, _, _, _⟩ :=
    PEJ3ScoreDenominatorFrame.build_scoreGrid q scale stored birth scaleDen (List.ofFn queryDen)
      hScaleDen hQueryDens factorPast factorTail [] [] []
  simp only [List.append_nil, List.drop_nil] at hDenRun hDenFrame
  have hDen : PEJ3ScoreDenominatorFrame.build k (n+1) factorFront birthInit.cursor [] =
      some den := by
    change PEJ3ScoreDenominatorFrame.build k (n+1) factorFront
      (initializeBirths (List.ofFn birth)).cursor [] = _
    rw [initializeBirths_spec]
    exact hDenRun
  have hFactorLen : factorWords.length = k+1 := by
    simp [factorWords, PEJ3ScoreDenominatorFrame.denominatorWords]
  have hValid : ∀ w ∈ factorWords, w.1 = false ∧ 0 < PEJ3BitSubtract.value w.2 := by
    intro w hw
    simp only [factorWords, PEJ3ScoreDenominatorFrame.denominatorWords, List.mem_cons,
      List.mem_map] at hw
    rcases hw with rfl | ⟨word, hw, rfl⟩
    · exact ⟨rfl, hScaleDen ▸ scale.den_pos⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact ⟨rfl, hQueryDen i ▸ (q i).den_pos⟩
  have hp := PEJ3ScoreDenominatorFrame.readProduct_framed factorWords factorPast factorTail hValid
  rw [hFactorLen] at hp
  have hpEq := denominator_product k (n+1) factorFront birthInit.cursor hp hDen
  have hRewind : PEJ3QueryNumeratorFrames.rewindPrefix den.product.moves den.product.next =
      some factorFront := by
    rw [hpEq]
    exact PEJ3QueryNumeratorFrames.rewindPrefix_framed factorCells factorPast factorTail
  let queryDenPast := scaleDenFrame.reverse ++ factorPast
  let queryDenFront : Cursor := ⟨queryDenPast, queryDenCells ++ factorTail⟩
  have hScaleDenRead : readWord factorFront =
      some ((false, scaleDen), queryDenFront, scaleDen.length+2) := by
    simpa only [factorFront, hFShape, List.append_assoc] using
      readWord_frame factorPast (queryDenCells ++ factorTail) (false, scaleDen)
  obtain ⟨query, hQBuild, _, _, _, hQFrame, _, hQWrites, _⟩ :=
    PEJ3QueryNumeratorFrames.build_query q num queryDenWords hNum
      (fun i => ⟨rfl, hQueryDen i⟩) numPast numTail queryDenPast factorTail []
  let qWords := List.ofFn (fun i => encodeSigned (PEJ3QueryGrid.numerator q i))
  let qWordCells := encodeRows qWords
  have hQRead : readSourcePrefix k query.coefficients =
      some (qWords, ⟨qWordCells.reverse, []⟩, qWordCells.length) := by
    have hx := PEJ3QueryNumeratorFrames.readSourcePrefix_framed qWords [] []
    rw [List.length_ofFn] at hx
    simp only [List.append_nil, List.drop_nil] at hQFrame hx
    rw [hQFrame]
    exact hx
  let scaleAfter : Cursor := ⟨(encodeWord scaleNum).reverse ++ scalePast, scaleTail⟩
  have hScaleRead := readWord_frame scalePast scaleTail scaleNum
  let grid := PEJ3ScoreInput.scoreGrid q scale stored birth
  let A := fun j => encodeSigned (grid.raw j)
  let runs := scoreRuns qWords scaleNum den.commonBirth data
  let raw := initializeSource (runs.map Prod.fst)
  have hWords : runs.map Prod.fst = List.ofFn A := by
    dsimp only [runs]
    rw [hCommon]
    exact scoreRuns_sources q scale stored birth rows scaleNum hRep hScaleNum
  have hRaw : raw = (PEJ3KVInputTape.fromKV q scale stored birth).2 := by
    simp only [raw, hWords, PEJ3SourceLayoutCost.initializeSource_spec,
      PEJ3KVInputTape.fromKV_spec, PEJ3EncodedRawScores.fromKVRawWords_eq, A, grid]
  have hOrigin : raw.cursor = PEJ3ScoreTapeReplay.startRows (List.ofFn A) := by
    simp only [raw, hWords, PEJ3SourceLayoutCost.initializeSource_spec]
  obtain ⟨stale, hFirst⟩ := PEJ3PhysicalFirstPass.run_framed A
  let pass : PEJ3PhysicalFirstPass.Result :=
    ⟨(PEJ3ScoreBitMax.first A).best, (PEJ3MaxIndex.bestIndex A).val,
      ⟨(encodeRows (List.ofFn A)).reverse, [Cell.endRows]⟩,
      ⟨[], Cell.origin :: (encodeWord (PEJ3ScoreBitMax.first A).best ++ stale)⟩,
      PEJ3PhysicalFirstPass.framedCost A⟩
  have hPass : PEJ3PhysicalFirstPass.run n raw.cursor = some pass := by
    rw [hOrigin]
    exact hFirst
  let work := workBeforeFirst records.length (scaleDen.length+2) qWordCells.length
    (scaleNum.2.length+2) birthInit raw den query (runs.map Prod.snd).sum
  let out : Result := ⟨cacheAfter, scaleAfter, den, query, raw, pass, work⟩
  refine ⟨out, ?_, rfl, rfl, hCommon, hDenFrame, hRaw, hOrigin, hPass, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have hPassApplied : PEJ3PhysicalFirstPass.run n
        (initializeSource ((scoreRuns qWords scaleNum den.commonBirth data).map Prod.fst)).cursor =
          some pass := hPass
    change PEJ3QueryNumeratorFrames.build k ⟨numPast, encodeRows (List.ofFn num) ++ numTail⟩
      queryDenFront [] = some query at hQBuild
    change readCache k d (n+1) ⟨cachePast, records ++ Cell.endRows :: cacheTail⟩ =
      some (data, cacheAfter, records.length) at hCache
    change readWord ⟨scalePast, encodeWord scaleNum ++ scaleTail⟩ =
      some (scaleNum, scaleAfter, scaleNum.2.length+2) at hScaleRead
    change run n k d ⟨cachePast, records ++ Cell.endRows :: cacheTail⟩
      ⟨numPast, encodeRows (List.ofFn num) ++ numTail⟩ factorFront
      ⟨scalePast, encodeWord scaleNum ++ scaleTail⟩ = some out
    simp only [run, hCache, hBirths, ← show birthInit = initializeBirths (List.ofFn birth) from rfl,
      hDen, hRewind, hScaleDenRead, hQBuild, hQRead, hScaleRead, hPassApplied, bind, Option.bind, pure]; rfl
  · simp only [out, work, workBeforeFirst, records, hQWrites, qWords, qWordCells]
  · simp only [out, work, workBeforeFirst, birthInit, initializeBirths_spec]
  · simp only [out, work, workBeforeFirst, birthInit, initializeBirths_spec, records,
      hQWrites, qWords, qWordCells]
    omega
  · simp only [out, work, workBeforeFirst, runs, hCommon, scoreRuns, data, qWords,
      List.map_ofFn, Function.comp_def]

/-- Entry for the cache cursor returned by the birth-record append. The
separate rewind count accounts for bringing the immutable cache head to
its first row. -/
def runFromCacheEnd (n k d : Nat) (cache nums factors scaleNum : Cursor) :
    Option (Nat × Result) :=
  let (front, rewinds) := PEJ3SourceLayoutCost.rewindToFront cache
  (run n k d front nums factors scaleNum).map (rewinds, ·)

theorem runFromCacheEnd_framed {k d : Nat} (older : List (CacheRow k d))
    (current : CacheRow k d) (tail : List Cell) (nums factors scaleNum : Cursor) :
    let records := cacheCells (older ++ [current])
    let suffix := Cell.endRows :: tail
    runFromCacheEnd older.length k d ⟨records.reverse, suffix⟩ nums factors scaleNum =
      (run older.length k d ⟨[], records ++ suffix⟩ nums factors scaleNum).map (records.length, ·) := by
  simp only [runFromCacheEnd, PEJ3SourceLayoutCost.rewindToFront_spec, List.reverse_reverse,
    List.length_reverse]

/-- The existing appender's returned cursor feeds the new reader directly.
The stale suffix that survives the append also survives the score build. -/
theorem appendAtEnd_firstPass {k d : Nat} (older : List (CacheRow k d))
    (current : CacheRow k d) (tail : List Cell) (nums factors scaleNum : Cursor) :
    let records := cacheCells (older ++ [current])
    let suffix := Cell.endRows :: tail.drop (PEJ3CacheValueProjection.encodeRecord current).length
    (do
      let appended ← PEJ3CacheBirthWrite.appendAtEnd current
        ⟨(cacheCells older).reverse, Cell.endRows :: tail⟩
      runFromCacheEnd older.length k d appended.tape nums factors scaleNum) =
      (run older.length k d ⟨[], records ++ suffix⟩ nums factors scaleNum).map (records.length, ·) := by
  have happend := PEJ3CacheBirthWrite.appendAtEnd_framed current (cacheCells older).reverse tail
  simp only [← List.reverse_append, ← PEJ3CacheBirthWrite.cacheCells_append_row] at happend
  simp only [happend, bind, Option.bind, runFromCacheEnd_framed]

private def checkRows : List (CacheRow 2 1) :=
  [⟨1, ![(false, [true]), (false, [true])], ![(false, [])]⟩,
   ⟨2, ![(false, [true, false, true]), (false, [false, true])], ![(true, [false])]⟩,
   ⟨3, ![(false, [true, false, true]), (false, [false, true, false])], ![(false, [])]⟩]

private def checkCache : Cursor :=
  ⟨[.origin], cacheCells checkRows ++ [.endRows, .stop]⟩

private def checkFactors : Cursor :=
  ⟨[.stop], encodeRows [(false, [true, false, true]), (false, [true, true]),
    (false, [true, true])] ++ [.origin, .endRows]⟩

private def checkNums : Cursor :=
  ⟨[], encodeRows [(true, [false, true]), (false, [true, false, true])] ++ [.stop]⟩

private def checkScale : Cursor :=
  ⟨[], encodeWord (true, [false, true]) ++ [.endRows]⟩

private def checkRun := run 2 2 1 checkCache checkNums checkFactors checkScale

-- Query [-2/3, 5/3], scale -2/5, and birth grids [1,2,3].
-- The current row cancels to zero and replaces the earlier tied maximum.
#guard (checkRun.map fun out =>
  decide (out.rawSource.cursor = PEJ3ScoreTapeReplay.startRows
      [(true, [false, false, false, true, false, false, true]), (false, []), (false, [])] ∧
    out.firstPass.best = (false, []) ∧ out.firstPass.bestIndex = 2 ∧
    out.firstPass.cost = ⟨17, 66, 11, 14⟩ ∧ out.firstPass.source.right = [Cell.endRows])) = some true

#guard (checkRun.map fun out =>
  decide (out.denominator.commonBirth = 3 ∧ out.cacheAfter =
      ⟨(cacheCells checkRows).reverse ++ [.origin], [.endRows, .stop]⟩ ∧
    out.denominator.denominator.right =
      encodeWord (false, [false, false, false, true, false, true, true, false, true]))) = some true

#guard (do
  let empty : CacheRow 0 0 := ⟨4, Fin.elim0, Fin.elim0⟩
  let cache : Cursor := ⟨[], cacheCells [empty] ++ [.endRows]⟩
  let out ← run 0 0 0 cache ⟨[], []⟩ ⟨[], encodeWord (false, [true, false, true])⟩ checkScale
  return decide (out.denominator.commonBirth = 4 ∧ out.firstPass.best = (false, []) ∧
    out.firstPass.bestIndex = 0 ∧ out.firstPass.source.right = [Cell.endRows])) = some true

#guard (run 2 2 1 ⟨[], cacheCells checkRows⟩ checkNums checkFactors checkScale).isNone

#print axioms dotFrom_value
#print axioms scoreWord_eq_encode_zip
#print axioms scoreWord_eq_encode
#print axioms scoreWord_scans_eq
#print axioms readCacheRecord_framed
#print axioms readCache_framed
#print axioms cache_keyNumerator_of_rep
#print axioms cache_onGrid_of_rep
#print axioms scoreWord_raw
#print axioms scoreWord_raw_div
#print axioms run_framed
#print axioms runFromCacheEnd_framed
#print axioms appendAtEnd_firstPass

end CoconutDecember.PEJ3KeyDotToFirstPass
