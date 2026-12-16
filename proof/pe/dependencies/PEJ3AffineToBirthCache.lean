import PEJ3CacheRoundCodes
import PEJ3BitMultiply
import PEJ3SignedSubtract

/-! J.1/J.3/J.5: read the current hidden row, produce its exact K/V
fractions with fixed bit-word coefficients, and append the birth row. -/
namespace CoconutDecember.PEJ3AffineToBirthCache

open scoped BigOperators
open PEJ3ScoreTape PEJ3TapeWrite
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul mulScans mul_value)
open PEJ3SignedFloor (nonzeroScan nonzeroScan_spec)
open PEJ3CacheRoundCodes (RationalWord encodeRational wordCells
  RoundAppend roundAndAppend roundAndAppend_writeCache)
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord Projection
  projectValueLane projectValueLane_framed laneWords)
open PEJ3CacheBirthWrite (Represents)
open PEJ3SourceLayoutCost (rewindToFront rewindToFront_spec)
open PEJ3BirthValueTape (SignedWord decodeSigned birthCells valueCells)

structure RationalRead where
  word : RationalWord
  after : Cursor
  moves : ℕ
  denominatorScans : ℕ

/-- Load a signed numerator and a positive denominator without rounding. -/
def readRational (source : Cursor) : Option RationalRead := do
  let (num, afterNum, movesNum) ← readWord source
  let (den, after, movesDen) ← readWord afterNum
  let checked := nonzeroScan den.2
  match den.1, checked.1 with
  | false, true => return ⟨⟨num, den.2⟩, after, movesNum + movesDen, checked.2⟩
  | _, _ => none

theorem readRational_framed (word : RationalWord) (hd : 0 < value word.denominator)
    (past tail : List Cell) :
    let cells := encodeRational word
    readRational ⟨past, cells ++ tail⟩ =
      some ⟨word, ⟨cells.reverse ++ past, tail⟩, cells.length, word.denominator.length⟩ := by
  obtain ⟨hp, hc⟩ := nonzeroScan_spec word.denominator
  simp [readRational, encodeRational, List.append_assoc, readWord_frame, hp.mpr hd, hc,
    List.reverse_append]

structure HiddenRead (d : ℕ) where
  input : Fin d → RationalWord
  after : Cursor
  moves : ℕ
  denominatorScans : ℕ

def readHidden : (d : ℕ) → Cursor → Option (HiddenRead d)
  | 0, source => some ⟨Fin.elim0, source, 0, 0⟩
  | d + 1, source => do
    let next ← readRational source
    let rest ← readHidden d next.after
    return ⟨Fin.cons next.word rest.input, rest.after, next.moves + rest.moves,
      next.denominatorScans + rest.denominatorScans⟩

def denominatorWork {d : ℕ} (input : Fin d → RationalWord) : ℕ :=
  ((List.ofFn input).map (fun w => w.denominator.length)).sum

theorem readHidden_framed {d : ℕ} (input : Fin d → RationalWord)
    (hp : ∀ i, 0 < value (input i).denominator) (past tail : List Cell) :
    let cells := wordCells input
    readHidden d ⟨past, cells ++ tail⟩ =
      some ⟨input, ⟨cells.reverse ++ past, tail⟩, cells.length, denominatorWork input⟩ := by
  induction d generalizing past with
  | zero =>
    have hi : (Fin.elim0 : Fin 0 → RationalWord) = input := funext fun i => Fin.elim0 i
    simp [readHidden, wordCells, denominatorWork, hi]
  | succ d ih =>
    let rest : Fin d → RationalWord := fun i => input i.succ
    have hc : wordCells input = encodeRational (input 0) ++ wordCells rest := by
      simp [wordCells, List.ofFn_succ, rest]
    have hw : denominatorWork input = (input 0).denominator.length + denominatorWork rest := by
      simp [denominatorWork, List.ofFn_succ, rest]
    have hi : Fin.cons (α := fun _ => RationalWord) (input 0) rest = input := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    simp only [hc, List.append_assoc, readHidden, readRational_framed _ (hp 0), bind,
      Option.bind]
    rw [ih rest (fun i => hp i.succ)]
    simp [hi, hw, List.reverse_append, List.append_assoc]

/-- The coefficient words are supplied in fixed finite arrays, in the
same orientation as the corresponding rational affine matrices. -/
structure Parameters (d k v : ℕ) where
  keys : Fin k → Fin d → RationalWord
  keyBias : Fin k → RationalWord
  values : Fin v → Fin d → RationalWord
  valueBias : Fin v → RationalWord

def Parameters.positive {d k v : ℕ} (p : Parameters d k v) : Prop :=
  (∀ i j, 0 < value (p.keys i j).denominator) ∧
  (∀ i, 0 < value (p.keyBias i).denominator) ∧
  (∀ i j, 0 < value (p.values i j).denominator) ∧
  (∀ i, 0 < value (p.valueBias i).denominator)

def Parameters.encodes {d : ℕ} (head : I4.HeadWeights d)
    (p : Parameters d head.qkDim head.valueDim) : Prop :=
  (∀ i j, (p.keys i j).getValue = head.WK i j) ∧
  (∀ i, (p.keyBias i).getValue = head.bK i) ∧
  (∀ i j, (p.values i j).getValue = head.WV i j) ∧
  (∀ i, (p.valueBias i).getValue = head.bV i)

structure Arithmetic where
  word : RationalWord
  scans : Nat

private def timesSigned (x y : SignedWord) : SignedWord :=
  (Bool.xor x.1 y.1, mul x.2 y.2)

private theorem timesSigned_spec (x y : SignedWord) :
    decodeSigned (timesSigned x y) = decodeSigned x * decodeSigned y := by
  rcases x with ⟨s, x⟩
  rcases y with ⟨t, y⟩
  cases s <;> cases t <;>
    simp [timesSigned, decodeSigned, PEJ3BitDivision.signedWord, mul_value]

private def plusSigned (x y : SignedWord) : SignedWord :=
  PEJ3SignedSubtract.sub x.1 x.2 (!y.1) y.2

private theorem plusSigned_spec (x y : SignedWord) :
    decodeSigned (plusSigned x y) = decodeSigned x + decodeSigned y := by
  change PEJ3SignedSubtract.decode _ _ = _
  unfold plusSigned
  rw [(PEJ3SignedSubtract.sub_spec x.1 x.2 (!y.1) y.2).1]
  rcases y with ⟨s, y⟩
  cases s <;> simp [decodeSigned, PEJ3BitDivision.signedWord, PEJ3SignedSubtract.decode,
    sub_eq_add_neg]

/-- Multiply the two magnitudes and denominators and form the product sign. -/
private def wordProduct (x y : RationalWord) : Arithmetic :=
  ⟨⟨timesSigned x.numerator y.numerator, mul x.denominator y.denominator⟩,
    mulScans x.numerator.2 y.numerator.2 + mulScans x.denominator y.denominator + 1⟩

private theorem wordProduct_spec (x y : RationalWord)
    (hx : 0 < value x.denominator) (hy : 0 < value y.denominator) :
    0 < value (wordProduct x y).word.denominator ∧
    (wordProduct x y).word.getValue = x.getValue * y.getValue := by
  constructor
  · simpa only [wordProduct, mul_value] using Nat.mul_pos hx hy
  · simp only [RationalWord.getValue, wordProduct, timesSigned_spec, mul_value,
      Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

/-- Cross-multiply the numerators and perform signed addition by flipping
the second sign and applying the signed subtraction circuit. -/
private def wordSum (x y : RationalWord) : Arithmetic :=
  let a := (x.numerator.1, mul x.numerator.2 y.denominator)
  let b := (y.numerator.1, mul y.numerator.2 x.denominator)
  ⟨⟨plusSigned a b, mul x.denominator y.denominator⟩,
    mulScans x.numerator.2 y.denominator + mulScans y.numerator.2 x.denominator +
    mulScans x.denominator y.denominator + 1 + PEJ3SignedSubtract.scans a.1 a.2 (!b.1) b.2⟩

private theorem scaleSigned_spec (x : SignedWord) (y : List Bool) :
    decodeSigned (x.1, mul x.2 y) = decodeSigned x * (value y : ℤ) := by
  rcases x with ⟨s, x⟩
  cases s <;> simp [decodeSigned, PEJ3BitDivision.signedWord, mul_value]

private theorem wordSum_spec (x y : RationalWord)
    (hx : 0 < value x.denominator) (hy : 0 < value y.denominator) :
    0 < value (wordSum x y).word.denominator ∧
    (wordSum x y).word.getValue = x.getValue + y.getValue := by
  constructor
  · simpa only [wordSum, mul_value] using Nat.mul_pos hx hy
  · have hx' : (value x.denominator : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
    have hy' : (value y.denominator : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
    simp only [RationalWord.getValue, wordSum, plusSigned_spec, scaleSigned_spec, mul_value,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, div_add_div _ _ hx' hy']
    rw [mul_comm (decodeSigned y.numerator : ℚ) (value x.denominator : ℚ)]

/-- Multiply each pair of input words, starting the running sum at the bias.
The counter sums the Boolean multiplication and signed addition scans. -/
def affineCoordinate : {d : Nat} → (Fin d → RationalWord) → (Fin d → RationalWord) →
    RationalWord → Arithmetic
  | 0, _, _, bias => ⟨bias, 0⟩
  | d + 1, weights, input, bias =>
    let tail := affineCoordinate (d := d) (fun j => weights j.succ) (fun j => input j.succ) bias
    let term := wordProduct (weights 0) (input 0)
    let total := wordSum term.word tail.word
    ⟨total.word, tail.scans + term.scans + total.scans⟩

theorem affineCoordinate_spec {d : Nat} (weights input : Fin d → RationalWord)
    (bias : RationalWord)
    (hw : ∀ i, 0 < value (weights i).denominator)
    (hx : ∀ i, 0 < value (input i).denominator)
    (hb : 0 < value bias.denominator) :
    0 < value (affineCoordinate weights input bias).word.denominator ∧
      (affineCoordinate weights input bias).word.getValue =
        (∑ j, (weights j).getValue * (input j).getValue) + bias.getValue := by
  induction d with
  | zero => simpa [affineCoordinate] using hb
  | succ d ih =>
    let ws (i : Fin d) := weights i.succ
    let xs (i : Fin d) := input i.succ
    obtain ⟨ht, et⟩ := ih ws xs (fun i => hw i.succ) (fun i => hx i.succ)
    obtain ⟨hp, ep⟩ := wordProduct_spec (weights 0) (input 0) (hw 0) (hx 0)
    obtain ⟨hs, es⟩ := wordSum_spec (wordProduct (weights 0) (input 0)).word
      (affineCoordinate ws xs bias).word hp ht
    refine ⟨hs, ?_⟩
    change (wordSum _ (affineCoordinate ws xs bias).word).word.getValue = _
    rw [es, ep, et, Fin.sum_univ_succ]
    exact (add_assoc _ _ _).symm


def keyFractions {d k v : ℕ} (p : Parameters d k v) (input : Fin d → RationalWord) :
    Fin k → RationalWord :=
  fun i => (affineCoordinate (p.keys i) input (p.keyBias i)).word

def valueFractions {d k v : ℕ} (p : Parameters d k v) (input : Fin d → RationalWord) :
    Fin v → RationalWord :=
  fun i => (affineCoordinate (p.values i) input (p.valueBias i)).word

def computations {d k v : ℕ} (p : Parameters d k v) (input : Fin d → RationalWord) :
    List Arithmetic :=
  List.ofFn (fun i => affineCoordinate (p.keys i) input (p.keyBias i)) ++
  List.ofFn (fun i => affineCoordinate (p.values i) input (p.valueBias i))

private theorem computations_frames {d k v : ℕ} (p : Parameters d k v)
    (input : Fin d → RationalWord) :
    (computations p input).flatMap (fun a => encodeRational a.word) =
      wordCells (keyFractions p input) ++ wordCells (valueFractions p input) := by
  have h {n : ℕ} (f : Fin n → Arithmetic) :
      (List.ofFn f).flatMap (fun a => encodeRational a.word) =
        wordCells (fun i => (f i).word) := by
    unfold wordCells
    rw [show List.ofFn (fun i => (f i).word) = (List.ofFn f).map Arithmetic.word by
      simp only [List.map_ofFn]
      rfl]
    simp only [List.flatMap_map]
  simp only [computations, List.flatMap_append, h]
  rfl

structure FrameBuild where
  hiddenAfter : Cursor
  frameInput : Cursor
  hiddenMoves : ℕ
  frameWrites : ℕ
  frameRewind : ℕ
  denominatorScans : ℕ
  affineScans : ℕ

/-- Load the hidden row once. The fractions written on the scratch tape
and their scan counts are taken from the same coordinate computations. -/
def affineFrames {d k v : ℕ} (p : Parameters d k v) (source : Cursor)
    (scratchTail : List Cell) : Option FrameBuild := do
  let hidden ← readHidden d source
  match hidden.after.right with
  | .endRows :: _ =>
    let lanes := computations p hidden.input
    let body := lanes.flatMap fun a => encodeRational a.word
    let (after, writes) := writeCells (body ++ [Cell.endRows]) ⟨[], scratchTail⟩
    let (front, rewind) := rewindToFront after
    return ⟨hidden.after, front, hidden.moves, writes, rewind, hidden.denominatorScans,
      (lanes.map Arithmetic.scans).sum⟩
  | _ => none

theorem affineFrames_framed {d k v : ℕ} (p : Parameters d k v)
    (input : Fin d → RationalWord) (hp : ∀ i, 0 < value (input i).denominator)
    (past tail scratchTail : List Cell) :
    let written := wordCells (keyFractions p input) ++ wordCells (valueFractions p input) ++ [Cell.endRows]
    affineFrames p ⟨past, wordCells input ++ Cell.endRows :: tail⟩ scratchTail =
      some ⟨⟨(wordCells input).reverse ++ past, Cell.endRows :: tail⟩,
        ⟨[], written ++ scratchTail.drop written.length⟩,
        (wordCells input).length, written.length, written.length, denominatorWork input,
        ((computations p input).map Arithmetic.scans).sum⟩ := by
  simp [affineFrames, readHidden_framed _ hp, computations_frames, writeCells_spec,
    rewindToFront_spec]
  omega

private theorem affineLane_value {d m : ℕ} (weights : Fin d → RationalWord)
    (bias : RationalWord) (input : Fin d → RationalWord)
    (W : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (x : Fin d → ℚ) (lane : Fin m)
    (hw : ∀ i, 0 < value (weights i).denominator)
    (hx : ∀ i, 0 < value (input i).denominator) (hb : 0 < value bias.denominator)
    (hW : ∀ j, (weights j).getValue = W lane j) (hB : bias.getValue = b lane)
    (hX : ∀ j, (input j).getValue = x j) :
    0 < value (affineCoordinate weights input bias).word.denominator ∧
      (affineCoordinate weights input bias).word.getValue = I10.rationalAffine W b x lane := by
  obtain ⟨hp, he⟩ := affineCoordinate_spec weights input bias hw hx hb
  exact ⟨hp, by simpa [I10.rationalAffine, Matrix.mulVec, dotProduct, hW, hB, hX] using he⟩

theorem fractions_projectKV {d : ℕ} (head : I4.HeadWeights d)
    (p : Parameters d head.qkDim head.valueDim) (input : Fin d → RationalWord)
    (x : Fin d → ℚ) (hp : p.positive) (he : p.encodes head)
    (hx : ∀ i, 0 < value (input i).denominator)
    (hX : ∀ i, (input i).getValue = x i) :
    (∀ i, 0 < value (keyFractions p input i).denominator ∧
      (keyFractions p input i).getValue = (I10.projectKV head x).key i) ∧
    (∀ i, 0 < value (valueFractions p input i).denominator ∧
      (valueFractions p input i).getValue = (I10.projectKV head x).value i) := by
  exact ⟨fun i => affineLane_value _ _ input head.WK head.bK x i (hp.1 i) hx (hp.2.1 i)
        (he.1 i) (he.2.1 i) hX,
    fun i => affineLane_value _ _ input head.WV head.bV x i (hp.2.2.1 i) hx (hp.2.2.2 i)
      (he.2.2.1 i) (he.2.2.2 i) hX⟩

structure Result (k v : ℕ) where
  frames : FrameBuild
  rounded : RoundAppend k v

def Result.cellReads {k v : ℕ} (out : Result k v) : ℕ :=
  out.frames.hiddenMoves + 1 + out.rounded.readback.cellReads + out.rounded.appended.cellReads

def Result.cellWrites {k v : ℕ} (out : Result k v) : ℕ :=
  out.frames.frameWrites + out.rounded.appended.writes

def Result.headMoves {k v : ℕ} (out : Result k v) : ℕ :=
  out.frames.hiddenMoves + out.frames.frameWrites + out.frames.frameRewind +
    out.rounded.readback.moves + out.rounded.appended.headMoves

/-- Use the rewound scratch tape just written by this invocation as
the source of the existing birth-round-and-append consumer. -/
def run {d k v : ℕ} (grid : List Unit) (p : Parameters d k v)
    (source cache : Cursor) (scratchTail : List Cell) : Option (Result k v) := do
  let frames ← affineFrames p source scratchTail
  let rounded ← roundAndAppend grid k v frames.frameInput cache
  return ⟨frames, rounded⟩


theorem run_writeCache {n d : ℕ} (grid : List Unit) (head : I4.HeadWeights d)
    (p : Parameters d head.qkDim head.valueDim) (input : Fin d → RationalWord) (x : Fin d → ℚ)
    (hp : p.positive) (he : p.encodes head)
    (hx : ∀ i, 0 < value (input i).denominator) (hX : ∀ i, (input i).getValue = x i)
    (older : Fin n → CacheRow head.qkDim head.valueDim) (birth : Fin n → ℕ)
    (past : Fin n → I10.KV head.qkDim head.valueDim)
    (hold : ∀ j, Represents (older j) (birth j) (past j))
    (hiddenPast hiddenTail cacheTail scratchTail : List Cell) :
    let H := (wordCells input).length
    let F := (wordCells (keyFractions p input) ++ wordCells (valueFractions p input)).length
    let stored := I10.writeCache grid.length past (I10.projectKV head x)
    ∃ out, run grid p ⟨hiddenPast, wordCells input ++ Cell.endRows :: hiddenTail⟩
        ⟨(cacheCells (List.ofFn older)).reverse, Cell.endRows :: cacheTail⟩ scratchTail = some out ∧
      out.frames.hiddenAfter = ⟨(wordCells input).reverse ++ hiddenPast, Cell.endRows :: hiddenTail⟩ ∧
      out.rounded.appended.tape =
        ⟨(cacheCells (List.ofFn older ++ [out.rounded.readback.row])).reverse,
          Cell.endRows :: cacheTail.drop (encodeRecord out.rounded.readback.row).length⟩ ∧
      out.cellReads = H + F + 3 ∧
      out.cellWrites = F + (encodeRecord out.rounded.readback.row).length + 2 ∧
      out.headMoves = H + 3 * F + (encodeRecord out.rounded.readback.row).length + 4 ∧
      out.frames.denominatorScans = denominatorWork input ∧
      out.frames.affineScans = ((computations p input).map Arithmetic.scans).sum ∧
      ∀ j, Represents
        ((Fin.snoc (α := fun _ => CacheRow head.qkDim head.valueDim)
          older out.rounded.readback.row) j)
        (PEJ3BornWords.writeBirths grid.length birth j) (stored j) := by
  dsimp only
  let ks := keyFractions p input
  let vs := valueFractions p input
  let body := wordCells ks ++ wordCells vs
  have hframe := affineFrames_framed p input hx hiddenPast hiddenTail scratchTail
  obtain ⟨hkey, hvalue⟩ := fractions_projectKV head p input x hp he hx hX
  obtain ⟨rounded, hr, hrow, _, hrRead, _, hcache, hwrites, _, _, hrep⟩ :=
    roundAndAppend_writeCache grid ks vs (fun i => (hkey i).1) (fun i => (hvalue i).1)
      older birth past (I10.projectKV head x) (fun i => (hkey i).2) (fun i => (hvalue i).2) hold
      [] (scratchTail.drop (body ++ [Cell.endRows]).length) cacheTail
  have hr' :
      roundAndAppend grid head.qkDim head.valueDim
        ⟨[], (body ++ [Cell.endRows]) ++ scratchTail.drop (body ++ [Cell.endRows]).length⟩
        ⟨(cacheCells (List.ofFn older)).reverse, Cell.endRows :: cacheTail⟩ = some rounded := by
    simpa only [body, List.append_assoc, List.singleton_append] using hr
  have hMoves : rounded.readback.moves = body.length := by
    change rounded.readback.moves + 1 = body.length + 1 at hrRead
    omega
  dsimp only at hframe
  dsimp only [body, ks, vs] at hr'
  simp only [run, hframe, bind, Option.bind, hr']
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, hrep⟩
  · simpa only [hrow] using hcache
  · change (wordCells input).length + 1 + rounded.readback.cellReads +
        rounded.appended.cellReads = _
    rw [hrRead]
    simp [PEJ3CacheBirthWrite.AppendResult.cellReads, ks, vs]
    omega
  · change (body ++ [Cell.endRows]).length + rounded.appended.writes = _
    rw [hwrites, hrow]
    dsimp only [body, ks, vs]
    simp only [List.length_append, List.length_singleton]
    omega
  · change (wordCells input).length + (body ++ [Cell.endRows]).length +
        (body ++ [Cell.endRows]).length + rounded.readback.moves + rounded.appended.headMoves = _
    rw [hMoves, PEJ3CacheBirthWrite.AppendResult.headMoves, hwrites, hrow]
    dsimp only [body, ks, vs]
    simp only [List.length_append, List.length_singleton]
    omega

/-- Replay from the actual cache cursor returned by the affine update,
without a second append. Also report the cache rewind distance. -/
def projectWritten {k v : ℕ} (out : Result k v) (lane : Fin v) (olderCount : ℕ)
    (birthTail valueTail : List Cell) : Option (Projection × ℕ) :=
  let (source, rewind) := rewindToFront out.rounded.appended.tape
  (projectValueLane k lane olderCount source birthTail valueTail).map (fun proj => (proj, rewind))

theorem projectWritten_framed {n k v : ℕ} (out : Result k v) (older : Fin n → CacheRow k v)
    (lane : Fin v) (birth : Fin (n+1) → ℕ) (stored : Fin (n+1) → I10.KV k v)
    (cacheTail birthTail valueTail : List Cell)
    (hcache : out.rounded.appended.tape =
      ⟨(cacheCells (List.ofFn older ++ [out.rounded.readback.row])).reverse, Cell.endRows :: cacheTail⟩)
    (hrep : ∀ j, Represents
      ((Fin.snoc (α := fun _ => CacheRow k v) older out.rounded.readback.row) j) (birth j) (stored j)) :
    let written := Fin.snoc (α := fun _ => CacheRow k v) older out.rounded.readback.row
    let projected := List.ofFn (fun j => (birth j, (written j).values lane))
    let bs := birthCells projected ++ [Cell.endRows]
    let vs := valueCells projected ++ [Cell.endRows]
    ∃ result, projectWritten out lane n birthTail valueTail =
        some (result, (cacheCells (List.ofFn older ++ [out.rounded.readback.row])).length) ∧
      result.birthInput = ⟨[], bs ++ birthTail.drop bs.length⟩ ∧
      result.valueInput = ⟨[], vs ++ valueTail.drop vs.length⟩ ∧
      result.cellReads = (cacheCells (List.ofFn older ++ [out.rounded.readback.row])).length + 1 ∧
      result.cellWrites = bs.length + vs.length ∧
      result.headMoves = (cacheCells (List.ofFn older ++ [out.rounded.readback.row])).length +
        2 * (bs.length + vs.length) ∧
      ∀ j, PEJ3CacheBirthWrite.decodeAt (birth j) ((written j).values lane) = (stored j).value lane := by
  dsimp only
  let current := out.rounded.readback.row
  let written := Fin.snoc (α := fun _ => CacheRow k v) older current
  have hs : List.ofFn written = List.ofFn older ++ [current] := by
    rw [List.ofFn_succ_last]
    simp [written]
  have hw : laneWords lane (List.ofFn older ++ [current]) =
      List.ofFn (fun j => (birth j, (written j).values lane)) := by
    rw [← hs, laneWords, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    exact Prod.ext (hrep j).1 rfl
  obtain ⟨proj, hproj, _, hb, hv, hreads, _, _, _, _, hwrites, hmoves⟩ :=
    projectValueLane_framed lane (List.ofFn older) current [] cacheTail birthTail valueTail
  simp only [List.length_ofFn, current] at hproj
  rw [hw] at hb hv hwrites hmoves
  refine ⟨proj, ?_, hb, hv, hreads, hwrites, hmoves, fun j => (hrep j).2.2 lane⟩
  simp only [projectWritten, hcache, rewindToFront_spec, List.reverse_reverse,
    List.length_reverse, hproj, Option.map_some]

theorem run_projected_writeCache {n d : ℕ} (grid : List Unit) (head : I4.HeadWeights d)
    (p : Parameters d head.qkDim head.valueDim) (input : Fin d → RationalWord) (x : Fin d → ℚ)
    (hp : p.positive) (he : p.encodes head) (hx : ∀ i, 0 < value (input i).denominator)
    (hX : ∀ i, (input i).getValue = x i)
    (older : Fin n → CacheRow head.qkDim head.valueDim) (birth : Fin n → ℕ)
    (past : Fin n → I10.KV head.qkDim head.valueDim)
    (hold : ∀ j, Represents (older j) (birth j) (past j)) (lane : Fin head.valueDim)
    (hiddenPast hiddenTail cacheTail scratchTail birthTail valueTail : List Cell) :
    let born := PEJ3BornWords.writeBirths grid.length birth
    let stored := I10.writeCache grid.length past (I10.projectKV head x)
    ∃ out result,
      run grid p ⟨hiddenPast, wordCells input ++ Cell.endRows :: hiddenTail⟩
        ⟨(cacheCells (List.ofFn older)).reverse, Cell.endRows :: cacheTail⟩ scratchTail = some out ∧
      projectWritten out lane n birthTail valueTail =
        some (result, (cacheCells (List.ofFn older ++ [out.rounded.readback.row])).length) ∧
      let written := Fin.snoc (α := fun _ => CacheRow head.qkDim head.valueDim)
        older out.rounded.readback.row
      let pairs := List.ofFn (fun j => (born j, (written j).values lane))
      let bs := birthCells pairs ++ [Cell.endRows]
      let vs := valueCells pairs ++ [Cell.endRows]
      result.birthInput = ⟨[], bs ++ birthTail.drop bs.length⟩ ∧
      result.valueInput = ⟨[], vs ++ valueTail.drop vs.length⟩ ∧
      ∀ j, PEJ3CacheBirthWrite.decodeAt (born j) ((written j).values lane) = (stored j).value lane := by
  obtain ⟨out, hrun, _, hcache, _, _, _, _, _, hrep⟩ :=
    run_writeCache grid head p input x hp he hx hX older birth past hold
      hiddenPast hiddenTail cacheTail scratchTail
  obtain ⟨result, hproj, hb, hv, _, _, _, heq⟩ :=
    projectWritten_framed out older lane _ _
      (cacheTail.drop (encodeRecord out.rounded.readback.row).length) birthTail valueTail hcache hrep
  exact ⟨out, result, hrun, hproj, hb, hv, heq⟩


private def fraction (num : ℤ) (den : ℕ) : RationalWord :=
  ⟨(decide (num < 0), PEJ3WeightEncode.encode num.natAbs), PEJ3WeightEncode.encode den⟩

private def exampleInput : Fin 2 → RationalWord := ![fraction (-2) 3, fraction 3 5]

private def exampleParams : Parameters 2 1 2 where
  keys := ![![fraction 1 2, fraction (-2) 3]]
  keyBias := ![fraction 1 5]
  values := ![![fraction 1 3, fraction 5 4], ![fraction 0 1, fraction 0 1]]
  valueBias := ![fraction (-1) 3, fraction 2 5]

private def exampleSource : Cursor :=
  ⟨[.origin], wordCells exampleInput ++ [.endRows, .sign true]⟩

private def firstRun : Option (Result 1 2) :=
  run [()] exampleParams exampleSource
    ⟨[], .endRows :: (List.replicate 256 Cell.origin ++ [Cell.stop])⟩ []

private def secondRun : Option (Result 1 2) := do
  let old ← firstRun
  run [(), (), ()] exampleParams exampleSource old.rounded.appended.tape [Cell.stop]

-- Decode the actual fractions from the scratch cursor before the birth
-- divider uses them. These denominators need not be reduced.
#guard ((affineFrames exampleParams exampleSource []).bind fun out =>
  (readHidden 3 out.frameInput).map fun h => List.ofFn fun i => (h.input i).getValue) =
  some [(-8 : ℚ)/15, (7 : ℚ)/36, (2 : ℚ)/5]

#guard (secondRun.map fun out =>
  let H := (wordCells exampleInput).length
  let F := out.frames.frameWrites - 1
  let L := (encodeRecord out.rounded.readback.row).length
  out.cellReads == H + F + 3 && out.cellWrites == F + L + 2 &&
  out.headMoves == H + 3 * F + L + 4 &&
  decide (out.frames.hiddenAfter.right = [Cell.endRows, Cell.sign true])) = some true

#guard ((firstRun.bind fun old => secondRun.map fun out =>
  (out.rounded.appended.tape.left.reverse.take old.rounded.appended.tape.left.length ==
    old.rounded.appended.tape.left.reverse))) = some true

private def projectedValues (lane : Fin 2) : Option (List ℚ) := do
  let out ← secondRun
  let (proj, _) ← projectWritten out lane 1 [] []
  let values ← PEJ3BirthValueTape.normalizeAndRead 3 [[true], [true]]
    proj.birthInput proj.valueInput []
  return values.rows.map (fun row => row.valueAt 3)

#guard projectedValues (0 : Fin 2) = some [0, (1 : ℚ)/8]
#guard projectedValues (1 : Fin 2) = some [0, (3 : ℚ)/8]

private def biasOnly : Parameters 0 0 1 :=
  ⟨Fin.elim0, Fin.elim0, fun _ => Fin.elim0, fun _ => fraction (-1) 3⟩

#guard ((run [] biasOnly ⟨[], [.endRows]⟩ ⟨[], [.endRows]⟩ []).map fun out =>
  PEJ3CacheBirthWrite.decodeAt 0 (out.rounded.readback.row.values 0)) = some (-1 : ℚ)

#guard (affineFrames exampleParams
  ⟨[], encodeRational (fraction 1 0) ++ encodeRational (fraction 1 2) ++ [.endRows]⟩ []).isNone

#print axioms readRational_framed
#print axioms readHidden_framed
#print axioms affineCoordinate_spec
#print axioms affineFrames_framed
#print axioms fractions_projectKV
#print axioms run_writeCache
#print axioms projectWritten_framed
#print axioms run_projected_writeCache

end CoconutDecember.PEJ3AffineToBirthCache
