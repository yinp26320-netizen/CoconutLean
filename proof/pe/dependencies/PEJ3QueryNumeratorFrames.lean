import PEJ3ScoreDenominatorFrame
import PEJ3LongDivision

/-! Read the query's rational numerator and denominator frames, compute its
common integer coefficients by bit operations, and replay the output frames
through the existing J.3 aligned dot product. -/

namespace CoconutDecember.PEJ3QueryNumeratorFrames

open scoped BigOperators
open PEJ3ScoreTape (Cell Cursor encodeRows readWord_frame)
open PEJ3ScoreBitInput (SignedWord decodeSigned encodeSigned encodeSigned_value)
open PEJ3BitSubtract (value)
open PEJ3LongDivision (unsigned unsigned_spec valueMSB valueMSB_reverse)
open PEJ3BitMultiply (mul mulScans mul_value mul_length_le mul_scans_le)
open PEJ3WeightBitCost (trimBits trimBitsScans trimBits_spec decode_zero_iff_any_false)
open PEJ3PhysicalTableBuild (trimBits_eq_encode)
open PEJ3WeightEncode (encode encode_value)
open PEJ3SourceInit (readSourcePrefix)
open PEJ3ScoreDenominatorFrame (Product readProduct readProduct_framed framedProduct framedProduct_value)

/-- Read the framed prefix, leaving an arbitrary physical suffix at the source head. -/
theorem readSourcePrefix_framed (words : List SignedWord) (past tail : List Cell) :
    PEJ3SourceInit.readSourcePrefix words.length ⟨past, encodeRows words ++ tail⟩ =
      some (words, ⟨(encodeRows words).reverse ++ past, tail⟩, (encodeRows words).length) := by
  induction words generalizing past with
  | nil => rfl
  | cons word words ih =>
    simp [PEJ3SourceInit.readSourcePrefix, List.append_assoc, readWord_frame, List.reverse_append, ih]

/-- Move one cell left per unit of fuel; fail if a requested cell is missing. -/
def rewindPrefix : Nat → Cursor → Option Cursor
  | 0, cursor => some cursor
  | moves + 1, ⟨cell :: past, tail⟩ => rewindPrefix moves ⟨past, cell :: tail⟩
  | _ + 1, ⟨[], _⟩ => none

private theorem rewindPrefix_left (cells past tail : List Cell) :
    rewindPrefix cells.length ⟨cells ++ past, tail⟩ =
      some ⟨past, cells.reverse ++ tail⟩ := by
  induction cells generalizing tail with
  | nil => rfl
  | cons cell cells ih =>
    simp [rewindPrefix, ih, List.reverse_cons, List.append_assoc]

/-- Rewind over exactly the supplied physical prefix. -/
theorem rewindPrefix_framed (cells past tail : List Cell) :
    rewindPrefix cells.length ⟨cells.reverse ++ past, tail⟩ =
      some ⟨past, cells ++ tail⟩ := by
  simpa only [List.length_reverse, List.reverse_reverse] using
    rewindPrefix_left cells.reverse past tail

private theorem queryDenominator_factor {k : Nat} (q : Fin k → ℚ) (i : Fin k) :
    PEJ3QueryGrid.denominator q = (q i).den * (∏ j ∈ Finset.univ.erase i, (q j).den) :=
  (Finset.mul_prod_erase _ (fun j => (q j).den) (Finset.mem_univ i)).symm

theorem denominator_dvd {k : Nat} (q : Fin k → ℚ) (i : Fin k) :
    (q i).den ∣ PEJ3QueryGrid.denominator q :=
  ⟨∏ j ∈ Finset.univ.erase i, (q j).den, queryDenominator_factor q i⟩

/-- The natural division in the factor is exact because each coordinate
denominator occurs in the common denominator product. -/
theorem numerator_eq_mul_div {k : Nat} (q : Fin k → ℚ) (i : Fin k) :
    PEJ3QueryGrid.numerator q i =
      (q i).num * ((PEJ3QueryGrid.denominator q / (q i).den : Nat) : Int) := by
  change (q i).num * ((∏ j ∈ Finset.univ.erase i, (q j).den : Nat) : Int) = _
  rw [queryDenominator_factor q i, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (q i).den_nz)]

/-- The common denominator is supplied most significant bit first. The
coordinate denominator and numerator are little endian. Divide first,
then multiply by the numerator magnitude and canonicalize the result.
The sign check on the trimmed result is charged once. -/
def liftWord (qMSB d : List Bool) (n : SignedWord) : SignedWord × Nat :=
  let div := unsigned qMSB d
  let raw := mul div.quotient n.2
  let mag := trimBits raw
  let negative := if mag.isEmpty then false else n.1
  ((negative, mag), div.scans + mulScans div.quotient n.2 + trimBitsScans raw + 1)

private theorem normalize_signed (sign : Bool) (bits : List Bool) :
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

/-- Even if the source numerator contains padding or a negative zero,
the output is the exact canonical signed reference encoding. -/
theorem liftWord_eq_encodeSigned (qMSB d : List Bool) (n : SignedWord) (hd : 0 < value d) :
    (liftWord qMSB d n).1 = encodeSigned (decodeSigned n * ((valueMSB qMSB / value d : Nat) : Int)) := by
  have hq := (unsigned_spec qMSB d hd).1
  unfold liftWord
  dsimp only
  rw [normalize_signed]
  apply congrArg encodeSigned
  rcases n with ⟨negative, bits⟩
  cases negative <;>
    simp [decodeSigned, PEJ3BitDivision.signedWord, mul_value, hq, mul_comm]

theorem liftWord_value (qMSB d : List Bool) (n : SignedWord) (hd : 0 < value d) :
    decodeSigned (liftWord qMSB d n).1 = decodeSigned n * ((valueMSB qMSB / value d : Nat) : Int) := by
  rw [liftWord_eq_encodeSigned qMSB d n hd, encodeSigned_value]

/-- On a coordinate of a valid denominator product, the unsigned
routine's quotient is exact and its remainder magnitude is zero. -/
theorem liftWord_remainder_zero (qMSB d : List Bool) (hd : 0 < value d)
    (hDvd : value d ∣ valueMSB qMSB) : value (unsigned qMSB d).remainder = 0 :=
  (unsigned_spec qMSB d hd).2.1.trans (Nat.mod_eq_zero_of_dvd hDvd)

theorem liftWord_remainder_all_zero (qMSB d : List Bool) (hd : 0 < value d)
    (hDvd : value d ∣ valueMSB qMSB) : (unsigned qMSB d).remainder.any id = false := by
  apply (decode_zero_iff_any_false (false, (unsigned qMSB d).remainder)).mp
  change (value (unsigned qMSB d).remainder : Int) = 0
  rw [liftWord_remainder_zero qMSB d hd hDvd]
  rfl

theorem liftWord_width (qMSB d : List Bool) (n : SignedWord) (hd : 0 < value d) :
    (liftWord qMSB d n).1.2.length ≤ qMSB.length+2*n.2.length := by
  have hlen := mul_length_le (unsigned qMSB d).quotient n.2
  rw [(unsigned_spec qMSB d hd).2.2.1] at hlen
  exact (trimBits_spec (mul (unsigned qMSB d).quotient n.2)).2.2.1.trans hlen

/-- The division meter, multiplication meter, full pre-trim width, and
one sign dispatch are the modeled logical operations. -/
theorem liftWord_scans_eq (qMSB d : List Bool) (n : SignedWord) (hd : 0 < value d) :
    let q := (unsigned qMSB d).quotient
    (liftWord qMSB d n).2 = 2*d.length+1 + qMSB.length*(2*(d.length+1)+5) +
      mulScans q n.2 + (mul q n.2).length + 1 := by
  simp only [liftWord, PEJ3LongDivision.unsigned_scans qMSB d hd, (trimBits_spec _).2.2.2]

theorem liftWord_scans_le (qMSB d : List Bool) (n : SignedWord) (hd : 0 < value d) :
    (liftWord qMSB d n).2 ≤ 2*d.length+1 + qMSB.length*(2*(d.length+1)+5) +
      n.2.length*(qMSB.length+2*n.2.length+4) + (qMSB.length+2*n.2.length) + 1 := by
  rw [liftWord_scans_eq qMSB d n hd]
  have hmul := mul_scans_le (unsigned qMSB d).quotient n.2
  have hlen := mul_length_le (unsigned qMSB d).quotient n.2
  rw [(unsigned_spec qMSB d hd).2.2.1] at hmul hlen
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hmul _) hlen) 1

structure BuildResult where
  queryDenominator : List Bool
  numeratorAfter : Cursor
  denominatorAfter : Cursor
  coefficients : Cursor
  numeratorReads : Nat
  denominatorReads : Nat
  denominatorRewindMoves : Nat
  outputWrites : Nat
  outputRewindMoves : Nat
  booleanScans : Nat
  deriving DecidableEq, Repr

def BuildResult.cellReads (r : BuildResult) : Nat :=
  r.numeratorReads + r.denominatorReads

def BuildResult.headMoves (r : BuildResult) : Nat :=
  r.cellReads + r.denominatorRewindMoves + r.outputWrites + r.outputRewindMoves

private def liftWords (qMSB : List Bool) (nums dens : List SignedWord) :
    List (SignedWord × Nat) :=
  List.zipWith (fun n d => liftWord qMSB d.2 n) nums dens

private def finish (q : Product) (nums dens : List SignedWord)
    (numAfter denAfter : Cursor) (numReads denRereads : Nat) (outputTail : List Cell) :
    BuildResult :=
  let rows := liftWords q.bits.reverse nums dens
  let cells := encodeRows (rows.map Prod.fst)
  let (written, writes) := PEJ3TapeWrite.writeCells cells ⟨[], outputTail⟩
  let (front, rewindMoves) := PEJ3SourceLayoutCost.rewindToFront written
  ⟨q.bits, numAfter, denAfter, front, numReads, q.moves + denRereads,
    q.moves, writes, rewindMoves, q.scans + q.bits.length + (rows.map Prod.snd).sum⟩

/-- Read the two input tapes in coordinate order. Rewind the consumed
denominator prefix and reread it for the divisors of the shared product. -/
def build (k : Nat) (numInput denInput : Cursor) (outputTail : List Cell) :
    Option BuildResult := do
  let q ← readProduct k denInput
  let denFront ← rewindPrefix q.moves q.next
  let (dens, denAfter, denReads) ← readSourcePrefix k denFront
  let (nums, numAfter, numReads) ← readSourcePrefix k numInput
  return finish q nums dens numAfter denAfter numReads denReads outputTail

private theorem build_framed (nums dens : List SignedWord) (k : Nat)
    (hn : nums.length = k) (hd : dens.length = k)
    (hpos : ∀ w ∈ dens, w.1 = false ∧ 0 < value w.2)
    (numPast numTail denPast denTail outputTail : List Cell) :
    build k ⟨numPast, encodeRows nums ++ numTail⟩
        ⟨denPast, encodeRows dens ++ denTail⟩ outputTail =
      some (finish (framedProduct dens denPast denTail) nums dens
        ⟨(encodeRows nums).reverse ++ numPast, numTail⟩
        ⟨(encodeRows dens).reverse ++ denPast, denTail⟩
        (encodeRows nums).length (encodeRows dens).length outputTail) := by
  have hp := readProduct_framed dens denPast denTail hpos
  have hNum := readSourcePrefix_framed nums numPast numTail
  have hDen := readSourcePrefix_framed dens denPast denTail
  rw [hd] at hp hDen
  rw [hn] at hNum
  simp only [build, hp, bind, Option.bind]
  rw [show rewindPrefix (framedProduct dens denPast denTail).moves
    (framedProduct dens denPast denTail).next =
      some ⟨denPast, encodeRows dens ++ denTail⟩ from rewindPrefix_framed _ _ _]
  simp only [hDen, hNum, pure]

private theorem zipWith_ofFn {α β γ : Type} (f : α → β → γ) {k : Nat}
    (a : Fin k → α) (b : Fin k → β) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => f (a i) (b i)) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

private theorem finish_frame (p : Product) (nums dens : List SignedWord)
    (numAfter denAfter : Cursor) (nr dr : Nat) (outputTail : List Cell) :
    let out := finish p nums dens numAfter denAfter nr dr outputTail
    let cells := encodeRows ((liftWords p.bits.reverse nums dens).map Prod.fst)
    out.coefficients = ⟨[], cells ++ outputTail.drop cells.length⟩ ∧
      out.outputWrites = cells.length ∧ out.outputRewindMoves = cells.length := by
  simp only [finish, PEJ3TapeWrite.writeCells_spec, PEJ3SourceLayoutCost.rewindToFront_spec,
    List.length_reverse, List.reverse_reverse, List.append_nil, and_self]

/-- The returned tape consists of canonical J.3 query coefficients.
The stated layout retains both unread input suffixes and the unwritten
part of the destination. Division is exact for every coordinate. -/
theorem build_query {k : Nat} (q : Fin k → ℚ) (num den : Fin k → SignedWord)
    (hn : ∀ i, decodeSigned (num i) = (q i).num)
    (hd : ∀ i, (den i).1 = false ∧ value (den i).2 = (q i).den)
    (numPast numTail denPast denTail outputTail : List Cell) :
    let nums := List.ofFn num
    let dens := List.ofFn den
    let p := framedProduct dens denPast denTail
    let n := (encodeRows nums).length
    let d := (encodeRows dens).length
    let cells := encodeRows (List.ofFn fun i => encodeSigned (PEJ3QueryGrid.numerator q i))
    let w := cells.length
    ∃ out, build k ⟨numPast, encodeRows nums ++ numTail⟩
        ⟨denPast, encodeRows dens ++ denTail⟩ outputTail = some out ∧
      value out.queryDenominator = PEJ3QueryGrid.denominator q ∧
      out.numeratorAfter = ⟨(encodeRows nums).reverse ++ numPast, numTail⟩ ∧
      out.denominatorAfter = ⟨(encodeRows dens).reverse ++ denPast, denTail⟩ ∧
      out.coefficients = ⟨[], cells ++ outputTail.drop w⟩ ∧
      out.cellReads = n + 2*d ∧ out.outputWrites = w ∧
      out.headMoves = n + 3*d + 2*w ∧
      out.booleanScans = p.scans + p.bits.length +
        (List.ofFn fun i => (liftWord p.bits.reverse (den i).2 (num i)).2).sum ∧
      ∀ i, value (PEJ3LongDivision.unsigned out.queryDenominator.reverse (den i).2).remainder = 0 := by
  dsimp only
  let nums := List.ofFn num
  let dens := List.ofFn den
  let p := framedProduct dens denPast denTail
  let n := (encodeRows nums).length
  let d := (encodeRows dens).length
  let nAfter : Cursor := ⟨(encodeRows nums).reverse ++ numPast, numTail⟩
  let dAfter : Cursor := ⟨(encodeRows dens).reverse ++ denPast, denTail⟩
  let out := finish p nums dens nAfter dAfter n d outputTail
  have hpos (i : Fin k) : 0 < value (den i).2 := (hd i).2 ▸ (q i).den_pos
  have hRun := build_framed nums dens k List.length_ofFn List.length_ofFn
    (fun w hw => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact ⟨(hd i).1, hpos i⟩) numPast numTail denPast denTail outputTail
  have hQ : value p.bits = PEJ3QueryGrid.denominator q := by
    dsimp only [p]
    rw [framedProduct_value, List.map_ofFn, List.prod_ofFn]
    exact Finset.prod_congr rfl fun i _ => (hd i).2
  have hRows : liftWords p.bits.reverse nums dens =
      List.ofFn (fun i => liftWord p.bits.reverse (den i).2 (num i)) := zipWith_ofFn _ num den
  have hWords : (liftWords p.bits.reverse nums dens).map Prod.fst =
      List.ofFn (fun i => encodeSigned (PEJ3QueryGrid.numerator q i)) := by
    rw [hRows, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change (liftWord p.bits.reverse (den i).2 (num i)).1 = _
    rw [liftWord_eq_encodeSigned _ _ _ (hpos i), valueMSB_reverse, hQ, (hd i).2, hn i,
      numerator_eq_mul_div q i]
  obtain ⟨hTape, hWrites, hRewind⟩ := finish_frame p nums dens nAfter dAfter n d outputTail
  rw [hWords] at hTape hWrites hRewind
  refine ⟨out, hRun, hQ, rfl, rfl, hTape, ?_, hWrites, ?_, ?_, ?_⟩
  · change n + (d + d) = n + 2*d
    omega
  · change n + (d+d) + d + out.outputWrites + out.outputRewindMoves = n + 3*d + 2*_
    rw [hWrites, hRewind]
    omega
  · change p.scans + p.bits.length + ((liftWords p.bits.reverse nums dens).map Prod.snd).sum = _
    rw [hRows, List.map_ofFn]
    rfl
  · intro i
    apply liftWord_remainder_zero _ _ (hpos i)
    change value (den i).2 ∣ valueMSB p.bits.reverse
    rw [valueMSB_reverse, hQ, (hd i).2]
    exact denominator_dvd q i

structure DotResult where
  words : List SignedWord
  after : Cursor
  reads : Nat
  dot : Int
  deriving DecidableEq, Repr

def readCoefficient {k : Nat} (words : List SignedWord) (i : Fin k) : Int :=
  decodeSigned (words[i.val]?.getD (false, []))

/-- Reread the generated frames. Each coordinate supplied to the existing
pointwise integer dot product comes from this read. This interface meters
frame reads, while the existing alignedDot supplies the arithmetic. -/
def dotFromFrames {k : Nat} (source : Cursor) (key : Fin k → Int) (S s : Nat) :
    Option DotResult := do
  let (words, after, moves) ← readSourcePrefix k source
  return ⟨words, after, moves, PEJ3ScoreInput.alignedDot (readCoefficient words) key S s⟩

theorem dotFromFrames_framed {k : Nat} (u key : Fin k → Int) (S s : Nat)
    (past tail : List Cell) :
    let words := List.ofFn fun i => encodeSigned (u i)
    let cells := encodeRows words
    dotFromFrames ⟨past, cells ++ tail⟩ key S s =
      some ⟨words, ⟨cells.reverse ++ past, tail⟩, cells.length,
        PEJ3ScoreInput.alignedDot u key S s⟩ := by
  dsimp only
  have h := readSourcePrefix_framed (List.ofFn fun i => encodeSigned (u i)) past tail
  rw [List.length_ofFn] at h
  have hu : readCoefficient (List.ofFn fun i => encodeSigned (u i)) = u := by
    funext i
    simp only [readCoefficient, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some,
      encodeSigned_value]
  simp only [dotFromFrames, h, bind, Option.bind, hu, pure]

/-- Connect generated coefficients to the existing aligned-dot consumer.
Each read coefficient matches its corresponding query-grid numerator. -/
theorem build_dot {k : Nat} (q : Fin k → ℚ) (num den : Fin k → SignedWord)
    (hn : ∀ i, decodeSigned (num i) = (q i).num)
    (hd : ∀ i, (den i).1 = false ∧ value (den i).2 = (q i).den)
    (numPast numTail denPast denTail outputTail : List Cell) (key : Fin k → Int) (S s : Nat) :
    let u := PEJ3QueryGrid.numerator q
    let words := List.ofFn fun i => encodeSigned (u i)
    let cells := encodeRows words
    let n := (encodeRows (List.ofFn num)).length
    let d := (encodeRows (List.ofFn den)).length
    ∃ out read,
      build k ⟨numPast, encodeRows (List.ofFn num) ++ numTail⟩
        ⟨denPast, encodeRows (List.ofFn den) ++ denTail⟩ outputTail = some out ∧
      dotFromFrames out.coefficients key S s = some read ∧
      (∀ i : Fin k, readCoefficient read.words i = u i) ∧
      value out.queryDenominator = PEJ3QueryGrid.denominator q ∧
      read.dot = PEJ3ScoreInput.alignedDot u key S s ∧
      read.after = ⟨cells.reverse, outputTail.drop cells.length⟩ ∧
      read.reads = cells.length ∧ out.headMoves + read.reads = n + 3*d + 3*cells.length := by
  dsimp only
  obtain ⟨out, hb, hQ, _, _, hTape, _, _, hMoves, _⟩ :=
    build_query q num den hn hd numPast numTail denPast denTail outputTail
  let u := PEJ3QueryGrid.numerator q
  let words := List.ofFn fun i => encodeSigned (u i)
  let cells := encodeRows words
  let read : DotResult :=
    ⟨words, ⟨cells.reverse, outputTail.drop cells.length⟩, cells.length,
      PEJ3ScoreInput.alignedDot u key S s⟩
  have hDot : dotFromFrames out.coefficients key S s = some read := by
    rw [hTape]
    simpa only [List.append_nil] using dotFromFrames_framed u key S s [] (outputTail.drop cells.length)
  refine ⟨out, read, hb, hDot, ?_, hQ, rfl, rfl, rfl, ?_⟩
  · intro i
    simp only [read, words, readCoefficient, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some,
      encodeSigned_value, u]
  · change out.headMoves + cells.length =
      (encodeRows (List.ofFn num)).length + 3*(encodeRows (List.ofFn den)).length + 3*cells.length
    rw [hMoves]
    change _ + 2*cells.length + cells.length = _
    omega

/-- A negative sign or a zero denominator anywhere in the consumed
denominator prefix rejects the query before generating output. -/
theorem build_rejects_denominator (nums : Cursor) (dens : List SignedWord)
    (past tail outputTail : List Cell)
    (h : ∃ w ∈ dens, w.1 = true ∨ value w.2 = 0) :
    build dens.length nums ⟨past, encodeRows dens ++ tail⟩ outputTail = none := by
  simp only [build, PEJ3ScoreDenominatorFrame.readProduct_rejects dens past tail h,
    bind, Option.bind]

private def sampleNum : Cursor :=
  ⟨[.origin], encodeRows [(false, [true]), (true, [false, true]), (true, [false, false])] ++
    [.endRows]⟩

private def sampleDen : Cursor :=
  ⟨[.bit false], encodeRows [(false, [true, true]), (false, [true, true, false]), (false, [true])] ++
    [.endRows]⟩

-- Repeated denominator 3, including a padded copy. The final input is
-- negative zero, and the actual written and reread frame is positive zero.
#guard (do
  let out ← build 3 sampleNum sampleDen (List.replicate 11 Cell.origin ++ [.endRows])
  let read ← dotFromFrames out.coefficients (![2, -1, 7] : Fin 3 → Int) 3 1
  return decide (value out.queryDenominator = 9 ∧
    read.words = [(false, [true, true]), (true, [false, true, true]), (false, [])] ∧
    read.dot = 48 ∧ read.reads = 11 ∧ read.after.right = [Cell.endRows] ∧
    out.numeratorAfter.right = [Cell.endRows] ∧ out.denominatorAfter.right = [Cell.endRows] ∧
    out.cellReads = 35 ∧ out.outputWrites = 11 ∧ out.headMoves + read.reads = 80)) = some true

#guard (do
  let tape : Cursor := ⟨[.origin], [.endRows]⟩
  let out ← build 0 tape tape [.endRows]
  let read ← dotFromFrames out.coefficients (fun i : Fin 0 => i.elim0) 5 3
  return decide (value out.queryDenominator = 1 ∧ out.headMoves = 0 ∧
    out.numeratorAfter = tape ∧ out.denominatorAfter = tape ∧
    read.words = [] ∧ read.reads = 0 ∧ read.dot = 0 ∧ read.after.right = [Cell.endRows])) = some true

#guard (do
  let out ← build 1 ⟨[], encodeRows [(true, [true, true, false])]⟩
    ⟨[], encodeRows [(false, [true, false, true])]⟩ []
  let read ← dotFromFrames out.coefficients (fun _ : Fin 1 => 4) 2 1
  return decide (value out.queryDenominator = 5 ∧
    read.words = [(true, [true, true])] ∧ read.dot = -24)) = some true

#guard (build 1 ⟨[], encodeRows [(false, [])]⟩ ⟨[], encodeRows [(false, [])]⟩ []).isNone
#guard (build 1 ⟨[], encodeRows [(false, [])]⟩ ⟨[], encodeRows [(true, [true])]⟩ []).isNone
#guard (build 1 ⟨[], [.sign false, .bit true]⟩ ⟨[], encodeRows [(false, [true])]⟩ []).isNone

#print axioms readSourcePrefix_framed
#print axioms rewindPrefix_framed
#print axioms liftWord_eq_encodeSigned
#print axioms liftWord_value
#print axioms liftWord_remainder_zero
#print axioms liftWord_remainder_all_zero
#print axioms liftWord_width
#print axioms liftWord_scans_eq
#print axioms liftWord_scans_le
#print axioms build_query
#print axioms dotFromFrames_framed
#print axioms build_dot
#print axioms denominator_dvd
#print axioms numerator_eq_mul_div
#print axioms build_rejects_denominator

end CoconutDecember.PEJ3QueryNumeratorFrames
