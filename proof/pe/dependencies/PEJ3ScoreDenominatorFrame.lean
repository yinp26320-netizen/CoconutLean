import PEJ3ScoreInput
import PEJ3CacheValueProjection
import PEJ3PhysicalCutoffBuild
import PEJ3SourceLayoutCost

/-! Generate the common J.3 score denominator from the supplied rational
denominator frames and the visible rows' unary birth entries. The cutoff
and coefficient builder share one read of the generated frame. -/

namespace CoconutDecember.PEJ3ScoreDenominatorFrame

open I10 (KV)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeWord_length encodeRows encodeRows_cons
  readWord readWord_frame)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3BitSubtract (digit value)
open PEJ3BitMultiply (mul mulScans mul_value mul_length_le mul_scans_le)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3WeightBitCost (trimBits trimBitsScans trimBits_spec)
open PEJ3WeightEncode (encode encode_value)
open PEJ3CacheValueProjection (CacheRow cacheCells laneWords projectValueLane)

structure Product where
  bits : List Bool
  next : Cursor
  moves : Nat
  scans : Nat
  deriving DecidableEq, Repr

/-- `List.any id` visits cells through its first one, or the whole word
when all bits are zero. The sign and zero decisions are charged separately. -/
private def oneVisits : List Bool → Nat
  | [] => 0
  | true :: _ => 1
  | false :: bits => oneVisits bits + 1

private theorem oneVisits_le (bits : List Bool) : oneVisits bits ≤ bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih => cases b <;> simp [oneVisits, ih]

private theorem any_one_iff (bits : List Bool) : bits.any id = true ↔ 0 < value bits := by
  induction bits with
  | nil => simp [value]
  | cons b bits ih => cases b <;> simp [value, digit, ih]

private def stepScans (acc bits : List Bool) : Nat := oneVisits bits + 2 + mulScans acc bits

private def readProductFrom : Nat → List Bool → Cursor → Option Product
  | 0, acc, source => some ⟨acc, source, 0, 0⟩
  | n+1, acc, source =>
    match readWord source with
    | none => none
    | some (word, next, moves) =>
      if word.1 then none
      else if word.2.any id then
        (readProductFrom n (mul acc word.2) next).map fun tail =>
          ⟨tail.bits, tail.next, moves+tail.moves, stepScans acc word.2+tail.scans⟩
      else none

/-- Multiply the supplied number of positive denominator frames, starting
at one. Frame moves and Boolean validation/multiplication scans are separate. -/
def readProduct (n : Nat) (source : Cursor) : Option Product :=
  readProductFrom n [true] source

private def productExpected (acc : List Bool) : List SignedWord → List Bool × Nat
  | [] => (acc, 0)
  | word :: rest =>
    let tail := productExpected (mul acc word.2) rest
    (tail.1, stepScans acc word.2+tail.2)

/-- Framed specification of the raw product bits and modeled counts. -/
def framedProduct (words : List SignedWord) (past rest : List Cell) : Product :=
  let expected := productExpected [true] words
  ⟨expected.1, ⟨(encodeRows words).reverse ++ past, rest⟩, (encodeRows words).length, expected.2⟩

private theorem readProductFrom_framed (words : List SignedWord) (acc : List Bool)
    (past rest : List Cell) (h : ∀ w ∈ words, w.1 = false ∧ 0 < value w.2) :
    let expected := productExpected acc words
    readProductFrom words.length acc ⟨past, encodeRows words ++ rest⟩ =
      some ⟨expected.1, ⟨(encodeRows words).reverse ++ past, rest⟩,
        (encodeRows words).length, expected.2⟩ := by
  induction words generalizing acc past with
  | nil => rfl
  | cons word words ih =>
    have hWord := h word List.mem_cons_self
    have hOne := (any_one_iff word.2).mpr hWord.2
    have hTail := ih (mul acc word.2) ((encodeWord word).reverse ++ past)
      (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [List.length_cons, encodeRows_cons, List.append_assoc, readProductFrom,
      readWord_frame, hWord.1, Bool.false_eq_true, if_false, hOne, if_true,
      hTail, productExpected, Option.map_some, List.reverse_append, List.length_append,
      encodeWord_length]

theorem readProduct_framed (words : List SignedWord) (past rest : List Cell)
    (h : ∀ w ∈ words, w.1 = false ∧ 0 < value w.2) :
    readProduct words.length ⟨past, encodeRows words ++ rest⟩ =
      some (framedProduct words past rest) :=
  readProductFrom_framed words [true] past rest h

private theorem productExpected_value (words : List SignedWord) (acc : List Bool) :
    value (productExpected acc words).1 = value acc * (words.map (fun w => value w.2)).prod := by
  induction words generalizing acc with
  | nil => simp [productExpected]
  | cons w words ih =>
    simp only [productExpected, ih, mul_value, List.map_cons, List.prod_cons, Nat.mul_assoc]

theorem framedProduct_value (words : List SignedWord) (past rest : List Cell) :
    value (framedProduct words past rest).bits = (words.map (fun w => value w.2)).prod := by
  simp only [framedProduct, productExpected_value, value, digit, Nat.mul_zero, Nat.add_zero,
    Nat.one_mul]

/-- Total number of magnitude cells in the input factors. -/
def magnitudeCells (words : List SignedWord) : Nat := (words.map (fun w => w.2.length)).sum

private theorem productExpected_width (words : List SignedWord) (acc : List Bool) :
    (productExpected acc words).1.length ≤ acc.length + 2*magnitudeCells words := by
  induction words generalizing acc with
  | nil => simp [productExpected, magnitudeCells]
  | cons w words ih =>
    have hNext := mul_length_le acc w.2
    have hTail := ih (mul acc w.2)
    simp only [productExpected, magnitudeCells, List.map_cons, List.sum_cons] at hTail ⊢
    omega

theorem framedProduct_width (words : List SignedWord) (past rest : List Cell) :
    (framedProduct words past rest).bits.length ≤ 1+2*magnitudeCells words :=
  productExpected_width words [true]

private theorem productExpected_scans_le (words : List SignedWord) (acc : List Bool)
    (B : Nat) (hB : acc.length + 2*magnitudeCells words ≤ B) :
    (productExpected acc words).2 ≤
      magnitudeCells words + 2*words.length + magnitudeCells words*(B+4) := by
  induction words generalizing acc with
  | nil => simp [productExpected, magnitudeCells]
  | cons w words ih =>
    have hSize : magnitudeCells (w :: words) = w.2.length + magnitudeCells words := rfl
    rw [hSize] at hB
    have hwidth := mul_length_le acc w.2
    have hStep := (mul_scans_le acc w.2).trans (Nat.mul_le_mul_left _ (by omega :
      acc.length+2*w.2.length+4 ≤ B+4))
    have hTail := ih (mul acc w.2) (by omega)
    have hVisit := oneVisits_le w.2
    simp only [productExpected, stepScans, hSize, List.length_cons, Nat.add_mul]
    omega

theorem framedProduct_scans_le (words : List SignedWord) (past rest : List Cell) :
    let S := magnitudeCells words
    (framedProduct words past rest).scans ≤ S + 2*words.length + S*(2*S+5) := by
  have hb := productExpected_scans_le words [true] (1+2*magnitudeCells words) le_rfl
  dsimp only
  change _ ≤ magnitudeCells words + 2*words.length + magnitudeCells words*(2*magnitudeCells words+5)
  simpa only [framedProduct, show 1+2*magnitudeCells words+4 = 2*magnitudeCells words+5 by omega] using hb

private theorem readProductFrom_rejects (words : List SignedWord) (acc : List Bool)
    (past rest : List Cell) (h : ∃ w ∈ words, w.1 = true ∨ value w.2 = 0) :
    readProductFrom words.length acc ⟨past, encodeRows words ++ rest⟩ = none := by
  induction words generalizing acc past with
  | nil => simp at h
  | cons word words ih =>
    simp only [List.length_cons, encodeRows_cons, List.append_assoc, readProductFrom, readWord_frame]
    cases hs : word.1 with
    | true => simp only [if_true]
    | false =>
      simp only [Bool.false_eq_true, if_false]
      cases hb : word.2.any id with
      | false => simp only [Bool.false_eq_true, if_false]
      | true =>
        have hTail : ∃ w ∈ words, w.1 = true ∨ value w.2 = 0 := by
          obtain ⟨w, hw, invalid⟩ := h
          rcases List.mem_cons.mp hw with rfl | hw
          · rcases invalid with hn | hz
            · simp only [hs, Bool.false_eq_true] at hn
            · exact False.elim (Nat.ne_of_gt ((any_one_iff _).mp hb) hz)
          · exact ⟨w, hw, invalid⟩
        simp only [if_true, ih (mul acc word.2) ((encodeWord word).reverse ++ past) hTail,
          Option.map_none]

/-- A negative sign or an all-zero magnitude anywhere in the framed
prefix causes the denominator product to reject it. -/
theorem readProduct_rejects (words : List SignedWord) (past rest : List Cell)
    (h : ∃ w ∈ words, w.1 = true ∨ value w.2 = 0) :
    readProduct words.length ⟨past, encodeRows words ++ rest⟩ = none :=
  readProductFrom_rejects words [true] past rest h

/-- The unary birth entries in inclusive row order, before the end marker. -/
def birthMaxCells (births : List Nat) : List Cell :=
  births.flatMap encodeBirth

theorem birthMaxCells_length (births : List Nat) :
    (birthMaxCells births).length = births.sum + births.length := by
  induction births with
  | nil => rfl
  | cons birth births ih =>
    simp only [birthMaxCells, List.flatMap_cons, List.length_append, encodeBirth,
      List.length_replicate, List.sum_cons, List.length_cons, List.length_nil] at *
    omega

theorem birthMaxCells_map_fst (rows : List PEJ3BirthValueTape.BirthWord) :
    birthMaxCells (rows.map Prod.fst) = PEJ3BirthValueTape.birthCells rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change encodeBirth row.1 ++ birthMaxCells (rows.map Prod.fst) =
      encodeBirth row.1 ++ PEJ3BirthValueTape.birthCells rows
    rw [ih]

private def readBirthEntryFrom : Nat → List Cell → List Cell → Option (Nat × Cursor × Nat)
  | birth, past, .stop :: rest => some (birth, ⟨.stop :: past, rest⟩, birth + 1)
  | birth, past, .bit true :: rest => readBirthEntryFrom (birth + 1) (.bit true :: past) rest
  | _, _, _ => none

private theorem readBirthEntryFrom_framed (birth count : Nat) (past tail : List Cell) :
    readBirthEntryFrom count past (encodeBirth birth ++ tail) =
      some (count + birth, ⟨(encodeBirth birth).reverse ++ past, tail⟩, count + birth + 1) := by
  induction birth generalizing count past with
  | zero => simp [encodeBirth, readBirthEntryFrom]
  | succ birth ih =>
    change readBirthEntryFrom count past (.bit true :: (encodeBirth birth ++ tail)) = _
    rw [readBirthEntryFrom, ih]
    simp [encodeBirth, List.replicate_succ, List.reverse_cons, List.append_assoc]
    omega

private def readBirthMaxFrom : Nat → Nat → Nat → Cursor → Option (Nat × Cursor × Nat)
  | 0, best, moves, source => some (best, source, moves)
  | n + 1, best, moves, source => do
    let (birth, source, entryMoves) ← readBirthEntryFrom 0 source.left source.right
    readBirthMaxFrom n (max best birth) (moves + entryMoves) source

/-- Consume exactly the requested unary frames, inspecting only the current
cell at each step. After the last stop, preserve the suffix without a
further inspection. The count excludes arithmetic on the logical natural counters. -/
def readBirthMax (n : Nat) (source : Cursor) : Option (Nat × Cursor × Nat) :=
  readBirthMaxFrom n 0 0 source

private theorem readBirthMaxFrom_framed (births : List Nat) (best moves : Nat)
    (past tail : List Cell) :
    readBirthMaxFrom births.length best moves ⟨past, birthMaxCells births ++ tail⟩ =
      some (max best (births.foldr max 0),
        ⟨(birthMaxCells births).reverse ++ past, tail⟩,
        moves + (birthMaxCells births).length) := by
  induction births generalizing best moves past with
  | nil => simp [readBirthMaxFrom, birthMaxCells]
  | cons birth births ih =>
    change readBirthMaxFrom (births.length + 1) best moves
      ⟨past, (encodeBirth birth ++ birthMaxCells births) ++ tail⟩ =
      some (max best (max birth (births.foldr max 0)),
        ⟨(encodeBirth birth ++ birthMaxCells births).reverse ++ past, tail⟩,
        moves + (encodeBirth birth ++ birthMaxCells births).length)
    rw [List.append_assoc, readBirthMaxFrom]
    dsimp only
    rw [readBirthEntryFrom_framed]
    simp only [Nat.zero_add, bind, Option.bind]
    rw [ih]
    simp [max_assoc, List.reverse_append, List.append_assoc, encodeBirth, Nat.add_assoc]
    omega

/-- For a framed prefix, the maximum includes every requested birth entry.
Each counted step reads the current cell and advances the head once. -/
theorem readBirthMax_framed (births : List Nat) (past tail : List Cell) :
    readBirthMax births.length ⟨past, birthMaxCells births ++ tail⟩ =
      some (births.foldr max 0, ⟨(birthMaxCells births).reverse ++ past, tail⟩,
        (birthMaxCells births).length) := by
  simpa [readBirthMax] using readBirthMaxFrom_framed births 0 0 past tail

private def shiftBits : Nat → List Bool → List Bool
  | 0, bits => bits
  | s+1, bits => false :: shiftBits s bits

private theorem shiftBits_value (s : Nat) (bits : List Bool) :
    value (shiftBits s bits) = value bits * 2^s := by
  induction s with
  | zero => simp [shiftBits]
  | succ s ih =>
    simp only [shiftBits, value, digit, Nat.zero_add, ih, Nat.pow_succ]
    ac_rfl

private theorem shiftBits_length (s : Nat) (bits : List Bool) :
    (shiftBits s bits).length = s + bits.length := by
  induction s with
  | zero => simp [shiftBits]
  | succ s ih => simp [shiftBits, ih, Nat.add_right_comm]

structure BuildResult where
  product : Product
  commonBirth : Nat
  birthAfter : Cursor
  birthMoves : Nat
  denominator : Cursor
  outputWrites : Nat
  outputRewindMoves : Nat
  shiftTrimScans : Nat
  deriving DecidableEq, Repr

/-- The input reads each move the corresponding head one cell to the right. -/
def BuildResult.cellReads (r : BuildResult) : Nat := r.product.moves + r.birthMoves

def BuildResult.headMoves (r : BuildResult) : Nat :=
  r.cellReads + r.outputWrites + r.outputRewindMoves

/-- Denominator validation and Boolean multiplication, the shift and the
final trim. Unary counters and maximum comparisons use Nat control. -/
def BuildResult.booleanScans (r : BuildResult) : Nat := r.product.scans + r.shiftTrimScans

private def finish (p : Product) (s : Nat) (birthAfter : Cursor)
    (birthMoves : Nat) (outputTail : List Cell) : BuildResult :=
  let shifted := shiftBits s p.bits
  let frame := encodeWord (false, trimBits shifted)
  let (endCursor, writes) := PEJ3TapeWrite.writeCells frame ⟨[], outputTail⟩
  let (startCursor, rewindMoves) := PEJ3SourceLayoutCost.rewindToFront endCursor
  ⟨p, s, birthAfter, birthMoves, startCursor, writes, rewindMoves, s + trimBitsScans shifted⟩

/-- Read the scale denominator followed by the query coordinate denominators.
The birth cursor contains the same inclusive prefix as the score grid. -/
def build (queryDim rowCount : Nat) (factors births : Cursor) (outputTail : List Cell) :
    Option BuildResult := do
  let p ← readProduct (queryDim+1) factors
  let (s, birthAfter, birthMoves) ← readBirthMax rowCount births
  return finish p s birthAfter birthMoves outputTail

private theorem build_framed (factors : List (Bool × List Bool)) (queryDim : Nat)
    (hLen : factors.length = queryDim + 1)
    (hPos : ∀ w ∈ factors, w.1 = false ∧ 0 < value w.2)
    (births : List Nat) (factorPast factorTail birthPast birthTail outputTail : List Cell) :
    build queryDim births.length ⟨factorPast, encodeRows factors ++ factorTail⟩
        ⟨birthPast, birthMaxCells births ++ birthTail⟩ outputTail =
      some (finish (framedProduct factors factorPast factorTail) (births.foldr max 0)
        ⟨(birthMaxCells births).reverse ++ birthPast, birthTail⟩
        (birthMaxCells births).length outputTail) := by
  simp only [build, ← hLen, readProduct_framed factors factorPast factorTail hPos,
    readBirthMax_framed, bind, Option.bind, pure]

private theorem finish_layout (p : Product) (s : Nat) (birthAfter : Cursor)
    (birthMoves : Nat) (outputTail : List Cell) :
    let out := finish p s birthAfter birthMoves outputTail
    let frame := encodeWord (false, encode (value p.bits * 2^s))
    out.denominator = ⟨[], frame ++ outputTail.drop frame.length⟩ ∧
      out.outputWrites = frame.length ∧ out.outputRewindMoves = frame.length ∧
      out.shiftTrimScans = 2*s + p.bits.length := by
  simp only [finish, PEJ3TapeWrite.writeCells_spec, PEJ3SourceLayoutCost.rewindToFront_spec,
    List.append_nil, List.reverse_reverse, List.length_reverse,
    (trimBits_spec (shiftBits s p.bits)).2.2.2, shiftBits_length,
    PEJ3PhysicalTableBuild.trimBits_eq_encode, shiftBits_value, true_and]
  omega

private theorem foldr_max_le_iff (xs : List Nat) (bound : Nat) :
    xs.foldr max 0 ≤ bound ↔ ∀ x ∈ xs, x ≤ bound := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem birthMax_eq_commonGrid {n : Nat} (birth : Fin n → Nat) :
    (List.ofFn birth).foldr max 0 = PEJ3ScoreInput.commonGrid birth := by
  apply Nat.le_antisymm
  · apply (foldr_max_le_iff _ _).2
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact Finset.le_sup (Finset.mem_univ i)
  · apply Finset.sup_le
    intro i _
    exact (foldr_max_le_iff _ _).1 le_rfl _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- The first frame is the scale denominator, including for an empty query. -/
def denominatorWords (scaleBits : List Bool) (queryBits : List (List Bool)) :
    List (Bool × List Bool) :=
  (false, scaleBits) :: queryBits.map (fun bits => (false, bits))

private theorem denominatorWords_valid {k : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (scaleBits : List Bool) (queryBits : List (List Bool))
    (hScale : value scaleBits = scale.den)
    (hQuery : queryBits.map value = List.ofFn (fun i => (q i).den)) :
    ∀ w ∈ denominatorWords scaleBits queryBits, w.1 = false ∧ 0 < value w.2 := by
  intro w h
  simp only [denominatorWords, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨bits, hBits, rfl⟩
  · exact ⟨rfl, hScale ▸ scale.den_pos⟩
  · have hm : value bits ∈ List.ofFn (fun i => (q i).den) := hQuery ▸ List.mem_map_of_mem hBits
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    exact ⟨rfl, hi ▸ (q i).den_pos⟩

/-- The generated canonical frame agrees with the score grid. The two
input cursors consume exactly their respective prefixes. -/
theorem build_scoreGrid {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat)
    (scaleBits : List Bool) (queryBits : List (List Bool))
    (hScale : value scaleBits = scale.den)
    (hQuery : queryBits.map value = List.ofFn (fun i => (q i).den))
    (factorPast factorTail birthPast birthTail outputTail : List Cell) :
    let words := denominatorWords scaleBits queryBits
    let factors := encodeRows words
    let births := birthMaxCells (List.ofFn birth)
    let grid := PEJ3ScoreInput.scoreGrid q scale stored birth
    let frame := encodeWord (false, encode grid.denominator)
    ∃ out, build k (n+1) ⟨factorPast, factors ++ factorTail⟩
        ⟨birthPast, births ++ birthTail⟩ outputTail = some out ∧
      out.commonBirth = grid.commonBirth ∧
      out.denominator = ⟨[], frame ++ outputTail.drop frame.length⟩ ∧
      out.product.next = ⟨factors.reverse ++ factorPast, factorTail⟩ ∧
      out.birthAfter = ⟨births.reverse ++ birthPast, birthTail⟩ ∧
      out.cellReads = factors.length + births.length ∧
      out.outputWrites = frame.length ∧
      out.headMoves = factors.length + births.length + 2*frame.length ∧
      out.booleanScans ≤
        let w := magnitudeCells words
        w + 2*words.length + w*(2*w+5) + (2*grid.commonBirth + 1 + 2*w) := by
  dsimp only
  let words := denominatorWords scaleBits queryBits
  let births := birthMaxCells (List.ofFn birth)
  let p := framedProduct words factorPast factorTail
  let s := (List.ofFn birth).foldr max 0
  let next : Cursor := ⟨births.reverse ++ birthPast, birthTail⟩
  let out := finish p s next births.length outputTail
  have hLen : words.length = k+1 := by
    have h := congrArg List.length hQuery
    simpa [words, denominatorWords] using h
  have hRun := build_framed words k hLen (denominatorWords_valid q scale _ _ hScale hQuery)
    (List.ofFn birth) factorPast factorTail birthPast birthTail outputTail
  rw [List.length_ofFn] at hRun
  have hs : s = (PEJ3ScoreInput.scoreGrid q scale stored birth).commonBirth :=
    birthMax_eq_commonGrid birth
  have hp : value p.bits = scale.den * PEJ3QueryGrid.denominator q := by
    dsimp only [p]
    rw [framedProduct_value]
    simp only [words, denominatorWords, List.map_cons, List.prod_cons, List.map_map,
      hScale]
    change scale.den * (queryBits.map value).prod = _
    rw [hQuery, List.prod_ofFn, PEJ3QueryGrid.denominator]
  have hD : value p.bits * 2^s = (PEJ3ScoreInput.scoreGrid q scale stored birth).denominator := by
    rw [hp, hs]
    exact Nat.mul_assoc _ _ _
  obtain ⟨hDen, hWrite, hRewind, hShift⟩ := finish_layout p s next births.length outputTail
  rw [hD] at hDen hWrite hRewind
  have hRead : out.cellReads = (encodeRows words).length + births.length := rfl
  refine ⟨out, hRun, hs, hDen, rfl, rfl, hRead, hWrite, ?_, ?_⟩
  · change out.cellReads + out.outputWrites + out.outputRewindMoves =
      (encodeRows words).length + births.length + 2 * _
    rw [hRead, hWrite, hRewind, Nat.two_mul, Nat.add_assoc]
  · let w := magnitudeCells words
    change p.scans + out.shiftTrimScans ≤
      w + 2*words.length + w*(2*w+5) + (2*_ + 1 + 2*w)
    rw [hShift, ← hs]
    have hCost : p.scans ≤ w + 2*words.length + w*(2*w+5) :=
      framedProduct_scans_le words factorPast factorTail
    have hWidth : p.bits.length ≤ 1 + 2*w :=
      framedProduct_width words factorPast factorTail
    omega

structure Prepared where
  cutoff : PEJ3PhysicalCutoffBuild.FramedCutoff
  coefficients : PEJ3PhysicalCoeffSeek.Initialization
  deriving DecidableEq, Repr

/-- Read the generated frame once. Use the denominator bits returned by
the cutoff reader to initialize the existing coefficient tape. -/
def prepare (denominator precision : Cursor) (M : Nat) : Option Prepared := do
  let cutoff ← PEJ3PhysicalCutoffBuild.cutoffFromFrames denominator precision
  return ⟨cutoff, PEJ3PhysicalTableBuild.build cutoff.inputs.denominator M⟩

theorem prepare_framed (D : Nat) (b : List Bool) (M : Nat)
    (dRest bPast bRest : List Cell) :
    let frame := encodeWord (false, encode D)
    let bFrame := encodeWord (false, b)
    ∃ result,
      prepare ⟨[], frame ++ dRest⟩ ⟨bPast, bFrame ++ bRest⟩ M = some result ∧
      value result.cutoff.inputs.denominator = D ∧
      PEJ3ScoreBitInput.decodeSigned result.cutoff.word = -(value b : Int) * (D : Int) ∧
      result.coefficients = PEJ3PhysicalCoeffSeek.initializeTable D M ∧
      result.cutoff.inputs.denominatorAfter = ⟨frame.reverse, dRest⟩ ∧
      result.cutoff.inputs.denominatorMoves = frame.length := by
  dsimp only
  rw [prepare, PEJ3PhysicalCutoffBuild.cutoffFromFrames_framed]
  simp only [bind, Option.bind, pure]
  refine ⟨_, rfl, encode_value _, ?_, ?_, ?_, ?_⟩
  · rw [PEJ3ScoreBitInput.encodeSigned_value, encode_value]
  · rw [PEJ3PhysicalTableBuild.build_framed, encode_value]
  · simp only [List.append_nil]
  · rw [encodeWord_length]

/-- Both existing consumers receive the denominator generated from these
actual score-grid inputs. -/
theorem build_prepare_scoreGrid {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat)
    (scaleBits : List Bool) (queryBits : List (List Bool))
    (hScale : value scaleBits = scale.den)
    (hQuery : queryBits.map value = List.ofFn (fun i => (q i).den))
    (factorPast factorTail birthPast birthTail outputTail precisionPast precisionTail : List Cell)
    (precisionBits : List Bool) (M : Nat) :
    let grid := PEJ3ScoreInput.scoreGrid q scale stored birth
    let factors := encodeRows (denominatorWords scaleBits queryBits)
    let births := birthMaxCells (List.ofFn birth)
    ∃ out ready, build k (n+1) ⟨factorPast, factors ++ factorTail⟩
        ⟨birthPast, births ++ birthTail⟩ outputTail = some out ∧
      prepare out.denominator ⟨precisionPast, encodeWord (false, precisionBits) ++ precisionTail⟩ M
        = some ready ∧
      value ready.cutoff.inputs.denominator = grid.denominator ∧
      PEJ3ScoreBitInput.decodeSigned ready.cutoff.word =
        -(value precisionBits : Int) * (grid.denominator : Int) ∧
      ready.coefficients = PEJ3PhysicalCoeffSeek.initializeTable grid.denominator M := by
  dsimp only
  obtain ⟨out, hbuild, _, hFrame, _⟩ :=
    build_scoreGrid q scale stored birth scaleBits queryBits hScale hQuery
      factorPast factorTail birthPast birthTail outputTail
  obtain ⟨ready, hp, hv, hc, ht, _⟩ := prepare_framed
    (PEJ3ScoreInput.scoreGrid q scale stored birth).denominator precisionBits M _ precisionPast precisionTail
  exact ⟨out, ready, hbuild, hFrame ▸ hp, hv, hc, ht⟩

/-- Supply the birth cursor from the existing inclusive KV projection.
The row order must agree with the score grid. The projection itself stays
with its existing implementation and cost counters. -/
theorem build_prepare_projected {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → Nat)
    (lane : Fin d) (older : List (CacheRow k d)) (current : CacheRow k d)
    (hBirth : List.ofFn birth = (older ++ [current]).map CacheRow.birth)
    (scaleBits : List Bool) (queryBits : List (List Bool))
    (hScale : value scaleBits = scale.den)
    (hQuery : queryBits.map value = List.ofFn (fun i => (q i).den))
    (cachePast cacheTail factorPast factorTail birthTail valueTail outputTail
      precisionPast precisionTail : List Cell)
    (precisionBits : List Bool) (M : Nat) :
    let grid := PEJ3ScoreInput.scoreGrid q scale stored birth
    let factors := encodeRows (denominatorWords scaleBits queryBits)
    let records := cacheCells (older ++ [current])
    ∃ projected out ready,
      projectValueLane k lane older.length ⟨cachePast, records ++ Cell.endRows :: cacheTail⟩
        birthTail valueTail = some projected ∧
      projected.scanned.source = ⟨records.reverse ++ cachePast, Cell.endRows :: cacheTail⟩ ∧
      build k (n+1) ⟨factorPast, factors ++ factorTail⟩ projected.birthInput outputTail = some out ∧
      prepare out.denominator ⟨precisionPast, encodeWord (false, precisionBits) ++ precisionTail⟩ M
        = some ready ∧
      value ready.cutoff.inputs.denominator = grid.denominator ∧
      PEJ3ScoreBitInput.decodeSigned ready.cutoff.word =
        -(value precisionBits : Int) * (grid.denominator : Int) ∧
      ready.coefficients = PEJ3PhysicalCoeffSeek.initializeTable grid.denominator M := by
  dsimp only
  obtain ⟨projected, hp, hSource, hInput, _⟩ :=
    PEJ3CacheValueProjection.projectValueLane_framed
      lane older current cachePast cacheTail birthTail valueTail
  let words := laneWords lane (older ++ [current])
  let entries := PEJ3BirthValueTape.birthCells words
  have hOrder : List.ofFn birth = words.map Prod.fst := by
    simpa [words, laneWords, List.map_map, Function.comp_def] using hBirth
  have hCells : birthMaxCells (List.ofFn birth) = entries :=
    hOrder ▸ (birthMaxCells_map_fst words)
  rw [List.length_append, List.length_singleton] at hInput
  change projected.birthInput =
    ⟨[], (entries ++ [Cell.endRows]) ++ birthTail.drop (entries.length + 1)⟩ at hInput
  rw [List.append_assoc, List.singleton_append, ← hCells] at hInput
  obtain ⟨out, ready, hb, hr, hv, hc, ht⟩ :=
    build_prepare_scoreGrid q scale stored birth scaleBits queryBits hScale hQuery
      factorPast factorTail [] (Cell.endRows :: birthTail.drop (entries.length + 1))
      outputTail precisionPast precisionTail precisionBits M
  refine ⟨projected, out, ready, hp, hSource, ?_, hr, hv, hc, ht⟩
  rw [hInput]
  simpa only [hCells] using hb

private def sampleFactors : Cursor :=
  ⟨[], encodeRows (denominatorWords [true, true, true]
    [[true, true], [true, true, false], [true, false, true]])⟩

private def sampleOld : CacheRow 3 1 :=
  ⟨2, fun _ => (false, []), fun _ => (false, [true])⟩

private def sampleCurrent : CacheRow 3 1 :=
  ⟨4, fun _ => (false, [true]), fun _ => (false, [])⟩

-- A new zero-value row raises the common grid; repeated denominator
-- factors still multiply in coordinate order. The old KV tape is read only.
#guard (do
  let rows := cacheCells [sampleOld, sampleCurrent]
  let projected ← projectValueLane 3 (0 : Fin 1) 1 ⟨[], rows ++ [.endRows]⟩ [] []
  let out ← build 3 2 sampleFactors projected.birthInput []
  let ready ← prepare out.denominator ⟨[], encodeWord (false, [false, true])⟩ 1
  let c ← PEJ3PhysicalCoeffSeek.seekRead 1 1 ready.coefficients.tape
  return decide (out.commonBirth = 4 ∧ out.birthAfter.right = [Cell.endRows] ∧
    projected.scanned.source = ⟨rows.reverse, [Cell.endRows]⟩ ∧
    value ready.cutoff.inputs.denominator = 5040 ∧
    PEJ3ScoreBitInput.decodeSigned ready.cutoff.word = -10080 ∧
    c.coefficients.map PEJ3ScoreBitInput.decodeSigned = [5040])) = some true

-- Empty query, one birth-zero row and zero softmax precision.
#guard (do
  let out ← build 0 1 ⟨[], encodeWord (false, [true, true])⟩ ⟨[], [.stop]⟩ []
  let ready ← prepare out.denominator ⟨[], encodeWord (false, [])⟩ 0
  return decide (out.commonBirth = 0 ∧ value ready.cutoff.inputs.denominator = 3 ∧
    ready.cutoff.word = (false, []))) = some true

#guard (build 0 1 ⟨[], encodeWord (false, [])⟩ ⟨[], [.stop]⟩ []).isNone
#guard (build 0 1 ⟨[], encodeWord (false, [false, false])⟩ ⟨[], [.stop]⟩ []).isNone
#guard (build 1 1 ⟨[], encodeRows [(false, [true]), (true, [true])]⟩ ⟨[], [.stop]⟩ []).isNone
#guard (build 0 1 ⟨[], [.sign false, .bit true]⟩ ⟨[], [.stop]⟩ []).isNone

#print axioms readProduct_framed
#print axioms framedProduct_value
#print axioms framedProduct_width
#print axioms framedProduct_scans_le
#print axioms readProduct_rejects
#print axioms birthMax_eq_commonGrid
#print axioms build_scoreGrid
#print axioms prepare_framed
#print axioms build_prepare_scoreGrid
#print axioms birthMaxCells_length
#print axioms birthMaxCells_map_fst
#print axioms readBirthMax_framed
#print axioms build_prepare_projected

end CoconutDecember.PEJ3ScoreDenominatorFrame
