import Coconut.LengthGap
import Coconut.F4SameRunHornerInit
import Coconut.F4PopWriteGroup
import Coconut.SingleRunMomentLoader
import Coconut.F4EncodedPopGate
import Coconut.FiniteCircuit
import Coconut.F4ReturnInitPC
import Coconut.F4FixedFeedbackSchedule
import Coconut.MachineBounds
import Coconut.F4PaperLayoutTransport
import Coconut.E5RequestToPositiveCapture

/-! # Outer caller after the first F.4 RETURN

Positive requests carry three unsigned C.5 records: the numerator, the
exponent of its power-of-two denominator and the requested precision. The
legacy zero request keeps its four-symbol spelling. The arithmetic, the
physical ISSUE/SAVE suffix and the reached raw network are specified at
their own entry states.
-/

namespace Coconut.F1ReturnToNextRequest

open F4ReciprocalBitStream (Glyph valueLE frame readRecord)

/-- Ripple carry on the actual low-bit-first round counter. -/
def increment : List Bool → List Bool
  | [] => [true]
  | false :: rest => true :: rest
  | true :: rest => false :: increment rest

theorem increment_value (counter : List Bool) : valueLE (increment counter) = valueLE counter + 1 := by
  induction counter with
  | nil => decide
  | cons b rest ih => cases b <;> simp [increment, valueLE, ih] <;> omega

private theorem value_bits (n : ℕ) : valueLE n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [valueLE]
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h, valueLE, ih]
    cases b <;> simp [Nat.bit]
    omega

/-- The parser also returns the unconsumed stack below the request. -/
structure ReadRequest where
  numerator : ℕ
  shift : ℕ
  precision : ℕ
  tail : List Glyph
  deriving DecidableEq, Repr

def ReadRequest.magnitude (r : ReadRequest) : ℚ :=
  (r.numerator : ℚ) / (2 : ℚ)^r.shift

def readRequest (word : List Glyph) : Option ReadRequest :=
  if word.take 4 = PrepareSlots.requestWord then some ⟨0,0,0,word.drop 4⟩
  else do
    let num ← readRecord word
    let exponent ← readRecord num.tail
    let prec ← readRecord exponent.tail
    return ⟨valueLE num.bitsLE, valueLE exponent.bitsLE, valueLE prec.bitsLE, prec.tail⟩

def requestWord (counterLE : List Bool) (s t : ℕ) : List Glyph :=
  frame counterLE.reverse ++ frame s.bits.reverse ++ frame t.bits.reverse

theorem readRequest_word (counterLE : List Bool) (s t : ℕ) (tail : List Glyph) :
    readRequest (requestWord counterLE s t ++ tail) = some ⟨valueLE counterLE,s,t,tail⟩ := by
  have different : (requestWord counterLE s t ++ tail).take 4 ≠ PrepareSlots.requestWord := by
    simp [requestWord, frame, PrepareSlots.requestWord]
  rw [readRequest, if_neg different]
  simp [requestWord, List.append_assoc,
    F4ReciprocalBitStream.readRecord_framed, value_bits]

theorem readRequest_legacy_zero : readRequest PrepareSlots.requestWord = some ⟨0,0,0,[]⟩ := by
  rfl

theorem readRequest_legacy_prefix (tail : List Glyph) :
    readRequest (PrepareSlots.requestWord ++ tail) = some ⟨0,0,0,tail⟩ := by
  rfl

/-- Advance the round and issue a request only when a further input moment
is needed. Both the length and current index are read from binary digits. -/
def advance (p : ℕ) (lengthLE counterLE : List Bool) : Option (List Bool × List Glyph) :=
  let n := valueLE lengthLE
  let next := increment counterLE
  if valueLE next < n then
    some (next, requestWord next (3 + Nat.clog 2 n) (DecodePrecisionSchedule.queryBits p n))
  else none

theorem nextRequest_spec (p : ℕ) (lengthLE counterLE : List Bool)
    (h : valueLE counterLE + 1 < valueLE lengthLE) :
    let n := valueLE lengthLE
    let r := valueLE counterLE + 1
    let info : ReadRequest := ⟨r, 3 + Nat.clog 2 n, DecodePrecisionSchedule.queryBits p n, []⟩
    ∃ next word, advance p lengthLE counterLE = some (next,word) ∧
      valueLE next = r ∧ readRequest word = some info ∧ 0 < info.magnitude ∧
      -(info.magnitude : ℝ) = ReferenceRawMoments.idealQuery n r := by
  intro n r info
  refine ⟨increment counterLE, requestWord (increment counterLE) (3 + Nat.clog 2 n)
    (DecodePrecisionSchedule.queryBits p n), ?_, increment_value _, ?_, ?_, ?_⟩
  · simp [advance, increment_value, h, n]
  · simpa [info,r,increment_value] using readRequest_word (increment counterLE)
      (3 + Nat.clog 2 n) (DecodePrecisionSchedule.queryBits p n) []
  · dsimp [info,r,ReadRequest.magnitude]
    positivity
  · simp only [info, ReadRequest.magnitude, Rat.cast_div, Rat.cast_natCast,
      ReferenceRawMoments.idealQuery, ExponentialMomentNodes.queryGrid,
      Nat.cast_pow, Nat.cast_ofNat, pow_add, neg_div]
    norm_num

theorem advance_exit_iff (p : ℕ) (lengthLE counterLE : List Bool) :
    advance p lengthLE counterLE = none ↔ valueLE lengthLE ≤ valueLE counterLE + 1 := by
  simp [advance, increment_value]

/-- Iterate the same counter state produced by the previous call. -/
def counterAfter (p : ℕ) (lengthLE : List Bool) : ℕ → List Bool → Option (List Bool)
  | 0, current => some current
  | k+1, current => do
    let (next, _) ← advance p lengthLE current
    counterAfter p lengthLE k next

theorem counterAfter_spec (p : ℕ) (lengthLE : List Bool) (k : ℕ) (current : List Bool)
    (h : valueLE current + k < valueLE lengthLE) :
    ∃ digits, counterAfter p lengthLE k current = some digits ∧ valueLE digits = valueLE current + k := by
  induction k generalizing current with
  | zero => exact ⟨current, rfl, by simp⟩
  | succ k ih =>
    have hstep : valueLE current + 1 < valueLE lengthLE := by omega
    obtain ⟨next,word,hs,hv,_⟩ := nextRequest_spec p lengthLE current hstep
    obtain ⟨digits,hd,he⟩ := ih next (by omega)
    exact ⟨digits, by simpa [counterAfter, hs] using hd, by omega⟩

theorem twoInput_nextRequest (p : ℕ) :
    let info : ReadRequest := ⟨1,4,DecodePrecisionSchedule.queryBits p 2,[]⟩
    ∃ word, advance p [false,true] [] = some ([true],word) ∧
      readRequest word = some info ∧ info.magnitude = 1/16 ∧
      ReferenceRawMoments.idealQuery 2 1 = -(1/16 : ℝ) ∧ advance p [false,true] [true] = none := by
  let bits := DecodePrecisionSchedule.queryBits p 2
  have hgrid : Nat.clog 2 2 = 1 := Nat.clog_pow 2 1 (by decide)
  have hword := readRequest_word [true] 4 bits []
  refine ⟨requestWord [true] 4 bits, ?_, ?_, by norm_num [ReadRequest.magnitude], ?_, ?_⟩
  · simp [advance, increment, valueLE, hgrid, bits]
  · simpa [valueLE, bits] using hword
  · norm_num [ReferenceRawMoments.idealQuery, ExponentialMomentNodes.queryGrid, hgrid]
  · exact (advance_exit_iff _ _ _).2 (by decide)

open ComputedMomentAccumulator
open DecodePrecisionSchedule

/-- The integer before the final division by the dyadic scale in the F.3 program. -/
def coefficientInteger {n : ℕ} (records : Records (n+1)) (r : ℕ) : ℤ :=
  let ell := MomentCoefficientProgram.precision (coefficientTolerance (n+1))
  let table := (IntegerProductTable.execute records.nodeBits (Array.ofFn records.nodes)).2.1
  let row := fun i => MomentSignedRounding.roundTerm (n+1) ell
    (MomentSyntheticQuotient.quotientCoeff (IntegerProductTable.read table) records.nodeBits
      (records.nodes i) (n+1) r)
    (MomentSyntheticQuotient.denominator records.nodes i) (records.weightNumerators i) (records.weightBits i)
  (MomentSignedRounding.accumulate row).fdiv ((4 : ℤ)^(n+1))

theorem coefficientInteger_spec {n : ℕ} (records : Records (n+1)) (r : ℕ) :
    computedCoeff records r = (coefficientInteger records r : ℚ) /
      (2 : ℚ)^(MomentCoefficientProgram.precision (coefficientTolerance (n+1))) := rfl

/-- First bit on the stack is the least significant bit. Padding includes the
coefficient denominator bits and the F.5 accumulator scale. -/
def magnitudeBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, z => (z % 2 == 1) :: magnitudeBits k (z/2)

private theorem magnitude_length (k z : ℕ) : (magnitudeBits k z).length = k := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simp [magnitudeBits, ih]

private theorem magnitude_value (k z : ℕ) (hz : z < 2^k) :
    F4ReciprocalBitStream.valueLE (magnitudeBits k z) = z := by
  induction k generalizing z with
  | zero => simpa [magnitudeBits, F4ReciprocalBitStream.valueLE] using (by simpa using hz : z = 0).symm
  | succ k ih =>
    rw [pow_succ] at hz
    rw [magnitudeBits, F4ReciprocalBitStream.valueLE, ih (z/2) (by omega)]
    by_cases hb : z % 2 = 1 <;> simp [hb] <;> omega

/-- The output exposes the popped stack, the signed accumulator, the next
round index and the coefficient computed for that index. -/
structure AfterFirst where
  stack : ℝ
  acc : ℝ
  round : ℕ
  coefficient : ℚ

noncomputable def consumeFirst {n : ℕ} (p : ℕ) (records : Records (n+1))
    (reading : ℝ) : AfterFirst :=
  let ell := MomentCoefficientProgram.precision (coefficientTolerance (n+1))
  let z := coefficientInteger records 0
  let bits := magnitudeBits (ell + accumulatorBits p (n+1)) z.natAbs
  let out := F4EncodedPopGate.iterateGate reading bits.length (F4EncodedPopGate.encode bits) 0
  ⟨out.1, if z < 0 then -out.2 else out.2, 0+1, computedCoeff records (0+1)⟩

private theorem magnitude_run (k z : ℕ) (hz : z < 2^k) (y : ℝ)
    (hy : 0 ≤ y ∧ y ≤ 1) :
    let bits := magnitudeBits k z
    F4EncodedPopGate.iterateGate y bits.length (F4EncodedPopGate.encode bits) 0 =
      (0, y * (z : ℝ) / (2 : ℝ)^k) := by
  intro bits
  rw [(F4EncodedPopGate.repeat_full bits hy (by norm_num : 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1)).1]
  have hr := F4EncodedPopGate.amount_consume y bits ⟨0,1,0⟩ (by decide)
  rw [F4HornerReplay.consume_spec] at hr
  have hval : F4ReciprocalBitStream.valueLE bits = z := magnitude_value k z hz
  have hlen : bits.length = k := magnitude_length k z
  simpa [F4EncodedPopGate.amount, hval, hlen] using hr.symm

/-- From generated position records, an encoded magnitude stack and the
returned real reading, compute the first F.5 term and advance the caller data. -/
theorem generated_firstTerm {p n : ℕ} (L : BosRead.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (y : ℝ) (hy : 0 ≤ y ∧ y ≤ 1) :
    let records := GeneratedLoaderMomentRecords.records p eps K (n+1)
    let out := consumeFirst p records y
    out.stack = 0 ∧ out.acc = ComputedMomentAccumulator.acc p records (fun _ => y) 1 ∧
      |out.acc| ≤ 1/4 ∧ out.round = 1 ∧ out.coefficient = computedCoeff records out.round := by
  intro records out
  let N := n+2
  let ell := MomentCoefficientProgram.precision (coefficientTolerance N)
  let e := accumulatorBits p N
  let z := coefficientInteger records 0
  have hp : 0 < p := by have := L.room; omega
  have hrec := SourcedReferenceLoader.recordBounds L heps hK
    (GeneratedLoaderMomentRecords.generatedEvaluationBounds (n := n+1) L heps hK)
  have hb := (computedCoeff_spec hp hrec 0 (by omega)).2
  have hmag : |(computedCoeff records 0 : ℝ)| ≤ (coefficientBound p N : ℝ) + 1 := hb
  have hscale := (f5_budget p N (by dsimp [N]; omega)).2.2.2.2.2.2
  have hcoeff : (computedCoeff records 0 : ℝ) = (z : ℝ)/(2 : ℝ)^ell := by
    exact_mod_cast coefficientInteger_spec records 0
  have hpell : 0 < (2 : ℝ)^ell := by positivity
  have hless : (coefficientBound p N : ℝ) + 1 < (2 : ℝ)^e := by
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by dsimp [N]; omega : 1 ≤ N)
    have hC : 0 < (coefficientBound p N : ℝ) + 1 := by positivity
    change 4 * (N : ℝ) * ((coefficientBound p N : ℝ) + 1) ≤ (2 : ℝ)^e at hscale
    nlinarith only [hscale, mul_nonneg (sub_nonneg.mpr hN) hC.le, hC]
  have hzR : (z.natAbs : ℝ) < (2 : ℝ)^(ell+e) := by
    rw [Nat.cast_natAbs, Int.cast_abs, pow_add]
    rw [hcoeff, abs_div, abs_of_pos hpell] at hmag
    have h := (div_lt_iff₀ hpell).mp (hmag.trans_lt hless)
    simpa only [mul_comm] using h
  have hz : z.natAbs < 2^(ell+e) := by exact_mod_cast hzR
  have hrun := magnitude_run (ell+e) z.natAbs hz y hy
  have hacc : out.acc = (computedCoeff records 0 : ℝ) * y / (2 : ℝ)^e := by
    change (if z < 0 then -_ else _) = _
    dsimp only at hrun
    rw [hrun, hcoeff, pow_add, Nat.cast_natAbs, Int.cast_abs]
    by_cases hn : z < 0
    · have hz' : (z : ℝ) < 0 := by exact_mod_cast hn
      simp only [if_pos hn, abs_of_neg hz']
      ring
    · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast (le_of_not_gt hn)
      simp only [if_neg hn, abs_of_nonneg hz']
      ring
  have hacc' : out.acc = ComputedMomentAccumulator.acc p records (fun _ => y) 1 := by
    simpa [ComputedMomentAccumulator.acc, MomentAccPrefix.acc] using hacc
  have hbound := (accPrefix_spec hp hrec (fun _ => y) 1 (by omega) (fun _ _ => hy)).2
  refine ⟨?_, hacc', hacc' ▸ hbound, rfl, rfl⟩
  change (F4EncodedPopGate.iterateGate y _ _ 0).1 = 0
  rw [hrun]

/-- The zero-order RETURN supplies the two observations to F.4. Its returned
register feeds the F.5 bit loop for these very position records. -/
theorem firstReturn_firstTerm {p n : ℕ} (D : ReturnSlots.Layout p)
    (slots : F4SquareProductGates.RoundLayout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (bits : Fin (n+2) → Bool) :
    let q := RepeatCallerExecution.resume
    let K := DispatchMergeBudget.gain D (23/100) eps q
    let ret := DispatchMergeReturnResult.after D eps K c q heps seed bits 2
    let anchor := CaptureAnchorPrecision.anchorBits p (DispatchMergeAnchor.prefixLength p (n+2))
    let t := queryBits p (n+2)
    let records := GeneratedLoaderMomentRecords.records p eps K (n+1)
    ∃ (a : ℝ) (v result : Vec p), 0 < a ∧ ret.hidden = a • pair v ∧
      F4RealRatioLoop.run D slots (SingleRunMomentLoader.naturalFrameDigits (n+2))
        (SingleRunMomentLoader.naturalFrameDigits anchor) (SingleRunMomentLoader.naturalFrameDigits t)
        ⟨[], [], []⟩ v = some result ∧
      |result (slots 4) - OffGridReferenceCapture.referenceMoment p eps K bits 0| <
        precision t ∧
      (let y := result (slots 4)
       let out := consumeFirst p records y
       out.stack = 0 ∧ out.acc = ComputedMomentAccumulator.acc p records (fun _ => y) 1 ∧
       |out.acc| ≤ 1/4 ∧ out.round = 1 ∧ out.coefficient = computedCoeff records out.round) := by
  intro q K ret anchor t records
  obtain ⟨a, v, result, ha, hret, _, _, _, hrun, _, _, hy, herr⟩ :=
    SingleRunMomentLoader.firstReturn_realLoop_spec D slots eps c heps hc (by omega) seed bits t
  have hK := DispatchMergeBudget.reader_budget D (23/100) eps q heps
  exact ⟨a, v, result, ha, hret, hrun, herr,
    generated_firstTerm (ReturnSlots.nl D).base.reader.base eps K heps hK _ hy⟩

private def unsignedCoeffDigits (n : ℕ) : List Bool :=
  if n = 0 then [false] else n.bits.reverse

private theorem unsignedCoeffDigits_value (n : ℕ) :
    valueLE (unsignedCoeffDigits n).reverse = n := by
  by_cases h : n = 0
  · subst n
    rfl
  · simp [unsignedCoeffDigits, h, value_bits]

/-- The first glyph is a sign bit, followed by C.5 records for magnitude
and exponent. Zero is emitted with sign bit zero. -/
def signedDyadicFrame (z : ℤ) (e : ℕ) : List Glyph :=
  (if z < 0 then 1 else 0) :: (frame (unsignedCoeffDigits z.natAbs) ++ frame (unsignedCoeffDigits e))

def coefficientFrame {n : ℕ} (records : ComputedMomentAccumulator.Records (n+1))
    (r : ℕ) : List Glyph :=
  signedDyadicFrame (coefficientInteger records r)
    (MomentCoefficientProgram.precision (ComputedMomentAccumulator.coefficientTolerance (n+1)))

/-- Parse the two C.5 records after the sign and retain any following word. -/
def readCoefficient : List Glyph → Option (ℚ × List Glyph)
  | [] => none
  | sign :: rest => do
    guard (sign.val < 2)
    let mag ← readRecord rest
    let exp ← readRecord mag.tail
    let z : ℤ := if sign = 1 then -(valueLE mag.bitsLE : ℤ) else (valueLE mag.bitsLE : ℤ)
    return ((z : ℚ) / (2 : ℚ)^(valueLE exp.bitsLE), exp.tail)

theorem readCoefficient_signedFrame (z : ℤ) (e : ℕ) (tail : List Glyph) :
    readCoefficient (signedDyadicFrame z e ++ tail) = some ((z : ℚ)/(2 : ℚ)^e, tail) := by
  by_cases hz : z < 0
  · simp [signedDyadicFrame, hz, readCoefficient, List.append_assoc,
      F4ReciprocalBitStream.readRecord_framed, unsignedCoeffDigits_value]
    rw [abs_of_neg (by exact_mod_cast hz : (z : ℚ) < 0), neg_neg]
  · simp [signedDyadicFrame, hz, readCoefficient, List.append_assoc,
      F4ReciprocalBitStream.readRecord_framed, unsignedCoeffDigits_value]
    exact le_of_not_gt hz

theorem readCoefficient_frame {n : ℕ} (records : ComputedMomentAccumulator.Records (n+1))
    (r : ℕ) (tail : List Glyph) :
    readCoefficient (coefficientFrame records r ++ tail) =
      some (ComputedMomentAccumulator.computedCoeff records r, tail) := by
  rw [coefficientFrame, readCoefficient_signedFrame, coefficientInteger_spec]

open FiniteCircuit

/-- Arbitrary extra fields hold the other live tape stacks and their head positions. -/
inductive CallerField (m : ℕ) where
  | req | ret | round | coeff | acc | extra (i : Fin m)
  deriving DecidableEq

inductive CallerPort (m : ℕ) where
  | carrier | issue | save | prep | frame
  | live (field : CallerField m)
  | staging (field : CallerField m)
  | backup (field : CallerField m)
  | scratch (i : Fin 12)
  deriving DecidableEq

abbrev CallerLayout (p m : ℕ) := CallerPort m ↪ Fin p

/-- The four physical input symbols use base 10. Symbol 3 denotes the ratio
continuation of this outer caller. -/
def ratioSymbol : Fin 4 := ⟨3, by decide⟩

private def liveRow {p m : ℕ} (P : CallerLayout p m) : CallerField m → Fin p → ℚ
  | .req => (basis (P (.live .req)) + (1927 / 10000 : ℚ) • basis (P .issue)) +
      (1/1000 : ℚ) • basis (P .frame)
  | .round => basis (P (.live .round)) - (2/125 : ℚ) • basis (P .issue)
  | .ret => (1/10 : ℚ) • (basis (P (.live .ret)) + (4:ℚ) • basis (P .issue) +
      (9:ℚ) • (basis (P (.staging .ret)) + basis (P (.backup .ret))))
  | f => basis (P (.live f))

private def portRow {p m : ℕ} (P : CallerLayout p m) : CallerPort m → Fin p → ℚ
  | .carrier => basis (P .carrier)
  | .issue | .frame | .scratch _ => 0
  | .save => basis (P .issue)
  | .prep => basis (P .save) + basis (P .prep)
  | .live f => liveRow P f
  | .staging f => liveRow P f - basis (P (.staging f)) - basis (P (.backup f))
  | .backup f => basis (P (.staging f)) + basis (P (.backup f))

private noncomputable def outerMatrix {p m : ℕ} (P : CallerLayout p m) (i : Fin p) :
    Fin p → ℚ := by
  classical
  exact if h : ∃ j, P j = i then portRow P h.choose else basis i

/-- At ISSUE the old request is 0.1313 in the stack encoding. The new
first numerator frame is 0.324 plus the parameter stack divided by 1000.
The counter changes from 0.34 (zero) to 0.324 (one). One fixed group executes both stages; the old
staging bank supplies the simultaneous backup write on the second pass. -/
noncomputable def outerGroup {p m : ℕ} (P : CallerLayout p m) : Groups.Group p 2 :=
  ⟨outerMatrix P, 0, 0⟩

private theorem matrix_port {p m : ℕ} (P : CallerLayout p m) (j : CallerPort m) :
    outerMatrix P (P j) = portRow P j := by
  classical
  have h : ∃ i, P i = P j := ⟨j,rfl⟩
  simp only [outerMatrix, dif_pos h]
  exact congrArg (portRow P) (P.injective h.choose_spec)

private noncomputable def liveValue {m : ℕ} (x : CallerPort m → ℝ) : CallerField m → ℝ
  | .req => x (.live .req) + (1927/10000) * x .issue + x .frame / 1000
  | .round => x (.live .round) - (2/125) * x .issue
  | .ret => (x (.live .ret) + 4*x .issue + 9*(x (.staging .ret) + x (.backup .ret)))/10
  | f => x (.live f)

private noncomputable def transition {m : ℕ} (x : CallerPort m → ℝ) : CallerPort m → ℝ
  | .carrier => x .carrier
  | .issue | .frame | .scratch _ => 0
  | .save => x .issue
  | .prep => x .save + x .prep
  | .live f => liveValue x f
  | .staging f => liveValue x f - x (.staging f) - x (.backup f)
  | .backup f => x (.staging f) + x (.backup f)

private theorem live_eval {p m : ℕ} (P : CallerLayout p m) (v : Vec p)
    (x : CallerPort m → ℝ) (hx : ∀ i, v (P i) = x i) (f : CallerField m) :
    dot (liveRow P f) v = liveValue x f := by
  cases f <;> simp [liveRow, liveValue, hx] <;> ring

private theorem port_eval {p m : ℕ} (P : CallerLayout p m) (v : Vec p)
    (x : CallerPort m → ℝ) (hx : ∀ i, v (P i) = x i) (j : CallerPort m) :
    Groups.eval (outerGroup P) v (P j) = transition x j := by
  change dot (outerMatrix P (P j)) v + dot (0 : Fin 2 → ℚ) _ = _
  rw [matrix_port]
  cases j <;> simp [portRow,transition,hx,live_eval P v x hx]

/-- The source working tape carries the denominator-exponent and precision records.
The return tape may contain an arbitrary older continuation suffix. -/
structure CallerInput (m : ℕ) where
  parameters : List (Fin 4)
  returnTail : List (Fin 4)
  coefficientWord : List (Fin 4)
  accumulator : ℝ
  other : Fin m → ℝ

private noncomputable def oldField {m : ℕ} (a : CallerInput m) : CallerField m → ℝ
  | .req => Stack.encode PrepareSlots.requestWord
  | .ret => Stack.encode a.returnTail
  | .round => Stack.encode (frame [])
  | .coeff => Stack.encode a.coefficientWord
  | .acc => a.accumulator
  | .extra i => a.other i

noncomputable def issuedField {m : ℕ} (a : CallerInput m) : CallerField m → ℝ
  | .req => Stack.encode (frame [true] ++ a.parameters)
  | .round => Stack.encode (frame [true])
  | .ret => Stack.encode (ratioSymbol :: a.returnTail)
  | f => oldField a f

noncomputable def issueEntry {m : ℕ} (a : CallerInput m) : CallerPort m → ℝ
  | .carrier | .issue => 1
  | .frame => Stack.encode a.parameters
  | .live f => oldField a f
  | _ => 0

noncomputable def saveEntry {m : ℕ} (a : CallerInput m) : CallerPort m → ℝ
  | .carrier | .save => 1
  | .live f | .staging f => issuedField a f
  | _ => 0

noncomputable def positivePrepEntry {m : ℕ} (a : CallerInput m) : CallerPort m → ℝ
  | .carrier | .prep => 1
  | .live f | .backup f => issuedField a f
  | _ => 0

private theorem issue_value {m : ℕ} (a : CallerInput m) (f : CallerField m) :
    liveValue (issueEntry a) f = issuedField a f := by
  cases f <;> norm_num [liveValue, issueEntry, issuedField, oldField, Stack.encode, ratioSymbol,
    Stack.base, Stack.digit, frame, F4ReciprocalBitStream.recordBit, PrepareSlots.requestWord,
    Fin.coe_ofNat_eq_mod] <;> ring

private theorem save_value {m : ℕ} (a : CallerInput m) (f : CallerField m) :
    liveValue (saveEntry a) f = issuedField a f := by
  cases f <;> simp [liveValue,saveEntry]
  ring

private theorem issue_step {m : ℕ} (a : CallerInput m) (i : CallerPort m) :
    transition (issueEntry a) i = saveEntry a i := by
  cases i <;> simp [transition, issue_value, issueEntry, saveEntry]

private theorem save_step {m : ℕ} (a : CallerInput m) (i : CallerPort m) :
    transition (saveEntry a) i = positivePrepEntry a i := by
  cases i <;> simp [transition, save_value, saveEntry, positivePrepEntry]

/-- A one-block network with zero attention output and the same fixed
matrix at both feedback positions. -/
noncomputable def outerNetwork {p m : ℕ} (L : BootTransition.Layout p) (P : CallerLayout p m)
    (eps K : ℚ) (heps : 0 < eps) : CausalNetwork.Network p 2 p 2 :=
  BootNetwork.tail L eps K heps [outerGroup P]

private theorem outer_pass {p m t : ℕ} (L : BootTransition.Layout p) (P : CallerLayout p m)
    (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (outerNetwork L P eps K heps) t)
    {a : ℝ} (ha : 0 < a) (v : Vec p) (he : s.hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (outerNetwork L P eps K heps) s 1).hidden =
        b • pair (Groups.eval (outerGroup P) v) := by
  let gs := [outerGroup P]
  refine ⟨Groups.runScale eps K gs a v, Groups.runScale_pos _ _ heps hK _ ha _, ?_⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass (BootNetwork.tail L eps K heps gs) s.caches s.hidden).1 = _
  erw [he,BootNetwork.tail_pass,Groups.runBlocks_pair (by have := L.base.room; omega)
    eps K heps hK gs ha v]
  rfl

/-- From a carried source frame, two consecutive passes on their real
caches issue and save; each half-coordinate is read in its own carrier unit. -/
theorem outerIssueSave {p m t : ℕ} (L : BootTransition.Layout p) (P : CallerLayout p m)
    (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K) (a : CallerInput m)
    (s : FeedbackPrefix.State (outerNetwork L P eps K heps) t)
    (v : Vec p) {scale : ℝ} (hscale : 0 < scale) (he : s.hidden = scale • pair v)
    (hentry : ∀ i, v (P i) = issueEntry a i) :
    let bs := outerNetwork L P eps K heps
    let s₁ := Prefill.continueRun bs s 1
    let s₂ := Prefill.continueRun bs s₁ 1
    ∃ b d : ℝ, 0 < b ∧ 0 < d ∧
      s₁.hidden (.inl (P .carrier)) = b ∧ s₂.hidden (.inl (P .carrier)) = d ∧
      (∀ j, s₁.hidden (.inl (P j)) / b = saveEntry a j) ∧
      (∀ j, s₂.hidden (.inl (P j)) / d = positivePrepEntry a j) := by
  dsimp only
  let w := Groups.eval (outerGroup P) v
  let z := Groups.eval (outerGroup P) w
  have hw (j : CallerPort m) : w (P j) = saveEntry a j :=
    (port_eval P v _ hentry j).trans (issue_step a j)
  have hz (j : CallerPort m) : z (P j) = positivePrepEntry a j :=
    (port_eval P w _ hw j).trans (save_step a j)
  obtain ⟨b,hb,h₁⟩ := outer_pass L P eps K heps hK s hscale v he
  obtain ⟨d,hd,h₂⟩ := outer_pass L P eps K heps hK _ hb w h₁
  refine ⟨b,d,hb,hd,?_,?_,?_,?_⟩
  · rw [h₁]; change b * w (P .carrier) = b
    rw [hw]; simp [saveEntry]
  · rw [h₂]; change d * z (P .carrier) = d
    rw [hz]; simp [positivePrepEntry]
  · intro j
    rw [h₁]; change b * w (P j) / b = _
    rw [mul_div_cancel_left₀ _ hb.ne',hw]
  · intro j
    rw [h₂]; change d * z (P j) / d = _
    rw [mul_div_cancel_left₀ _ hd.ne',hz]

/-- The second pass retains all key/value entries present at ISSUE entry
as well as those appended by the first pass. -/
theorem outerOldKV {p m t : ℕ} (L : BootTransition.Layout p) (P : CallerLayout p m)
    (eps K : ℚ) (heps : 0 < eps) (s : FeedbackPrefix.State (outerNetwork L P eps K heps) t)
    (layer : Fin (outerNetwork L P eps K heps).length) (head : Fin 2) :
    let bs := outerNetwork L P eps K heps
    let s₁ := Prefill.continueRun bs s 1
    let s₂ := Prefill.continueRun bs s₁ 1
    (∀ j : Fin t, CausalNetwork.cacheAt bs s₂.caches layer head ((j.castAdd 1).castAdd 1) =
      CausalNetwork.cacheAt bs s.caches layer head j) ∧
    (∀ j : Fin (t+1), CausalNetwork.cacheAt bs s₂.caches layer head (j.castAdd 1) =
      CausalNetwork.cacheAt bs s₁.caches layer head j) := by
  dsimp only
  constructor
  · intro j
    rw [SampleFeedback.old_frozen,SampleFeedback.old_frozen]
  · intro j
    exact SampleFeedback.old_frozen _ _ _ _ _ _


/-- Only the two parameter records enter on the working tape. The ISSUE
matrix supplies the numerator record and advances the live zero counter. -/
def parameterRecords (p n : ℕ) : List Glyph :=
  frame (3 + Nat.clog 2 n).bits.reverse ++ frame (queryBits p n).bits.reverse

noncomputable def firstPayload {m n : ℕ} (p : ℕ) (records : Records (n+2))
    (reading : ℝ) (returnTail : List Glyph) (other : Fin m → ℝ) : CallerInput m :=
  let after := consumeFirst p records reading
  ⟨parameterRecords p (n+2), returnTail, coefficientFrame records after.round, after.acc, other⟩

/-- Identify the concrete data written by ISSUE with the generated request
and coefficient and the exact F.5 prefix. -/
theorem firstPayload_spec {p n m : ℕ} (D : BosRead.Layout p) (eps K : ℚ) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) (reading : ℝ) (hy : reading ∈ Set.Icc (0:ℝ) 1)
    (returnTail : List Glyph) (other : Fin m → ℝ) :
    let N := n+2
    let records := GeneratedLoaderMomentRecords.records p eps K (n+1)
    let job := firstPayload p records reading returnTail other
    let info : ReadRequest := ⟨1,3 + Nat.clog 2 N,queryBits p N,[]⟩
    ∃ word, advance p N.bits [] = some ([true],word) ∧
      issuedField job .req = Stack.encode word ∧ readRequest word = some info ∧
      -(info.magnitude : ℝ) = ReferenceRawMoments.idealQuery N 1 ∧
      readCoefficient job.coefficientWord = some (computedCoeff records 1,[]) ∧
      issuedField job .round = Stack.encode (frame [true]) ∧
      issuedField job .acc = ComputedMomentAccumulator.acc p records (fun _ => reading) 1 ∧
      |issuedField job .acc| ≤ 1/4 ∧
      issuedField job .ret = Stack.encode (ratioSymbol :: returnTail) ∧
      (∀ i, issuedField job (.extra i) = other i) := by
  intro N records job info
  let word := requestWord [true] (3 + Nat.clog 2 N) (queryBits p N)
  have hstep : advance p N.bits [] = some ([true],word) := by
    simp [advance, increment, valueLE, value_bits, word, N]
  have hread := readRequest_word [true] (3 + Nat.clog 2 N) (queryBits p N) []
  have hnext := nextRequest_spec p N.bits [] (by simp [value_bits, valueLE, N])
  obtain ⟨_,_,_,_,_,_,hQ⟩ := hnext
  obtain ⟨_,hacc,hbound,hr,_⟩ := generated_firstTerm (n := n) D eps K heps hK reading hy
  refine ⟨word, hstep, ?_, ?_, ?_, ?_, rfl, hacc, hbound, rfl, fun _ => rfl⟩
  · change Stack.encode (frame [true] ++ parameterRecords p N) = Stack.encode word
    simp [word, requestWord, parameterRecords, List.append_assoc]
  · simpa [word, info, valueLE] using hread
  · simpa [info, valueLE, value_bits] using hQ
  · change readCoefficient (coefficientFrame records (consumeFirst p records reading).round) = _
    change (consumeFirst p records reading).round = 1 at hr
    rw [hr]
    simpa using readCoefficient_frame records 1 []

/-- The empty tail used by the next push is obtained by the reached
DISPATCH, which pops the first ratio continuation. -/
theorem firstDispatch_emptyTail {p n : ℕ} (D : ReturnSlots.Layout p) (eps c : ℚ)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let q := RepeatCallerExecution.resume
    let K := DispatchMergeBudget.gain D (23/100) eps q
    let net := DispatchMergeNetwork.network D eps K c (23/100) q heps
    let ret := DispatchMergeReturnResult.after D eps K c q heps seed bits 2
    let x := (Prefill.continueRun net ret 1).hidden
    x (.inl (NoPELayout.dret (ReturnSlots.nl D))) / x (.inl (DivisionConsumer.h D)) =
      Stack.encode ([] : List Glyph) := by
  intro q K net ret x
  obtain ⟨b,_,w,_,hb,_,_,_,_,_,hs,_,hw,hpop,_⟩ :=
    RepeatCallerExecution.raw_reissue D eps c heps hc hn seed bits
  exact (RepeatCallerHandoff.coordinate_ratio (DivisionConsumer.h D) (NoPELayout.dret (ReturnSlots.nl D))
    w hb.1 hw.carrier x hs).trans hpop


section OuterConsumer

attribute [local irreducible] DispatchMergeNetwork.network

/-- Consumer contract at the physical boundary. In addition to the actual
F.4 result this returns the computed parameter, coefficient and accumulator
data, and specializes the two physical feedback steps to this very payload.
The separate state `s` is an entry obligation for a whole-network caller. -/
theorem firstReturn_nextIssue {p n m : ℕ} (D : ReturnSlots.Layout p)
    (slots : F4SquareProductGates.RoundLayout p) (L : BootTransition.Layout p) (P : CallerLayout p m)
    (eps c : ℚ) (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (bits : Fin (n+2) → Bool) (keep : Fin m → Fin p) :
    let N := n+2
    let q := RepeatCallerExecution.resume
    let K := DispatchMergeBudget.gain D (23/100) eps q
    let ret := DispatchMergeReturnResult.after D eps K c q heps seed bits 2
    let t := queryBits p N
    let anchor := CaptureAnchorPrecision.anchorBits p (DispatchMergeAnchor.prefixLength p N)
    let records := GeneratedLoaderMomentRecords.records p eps K (n+1)
    let dispatched := (Prefill.continueRun (DispatchMergeNetwork.network D eps K c (23/100) q heps) ret 1).hidden
    ∃ (a : ℝ) (v result : Vec p), 0 < a ∧ ret.hidden = a • pair v ∧
      dispatched (.inl (NoPELayout.dret (ReturnSlots.nl D))) / dispatched (.inl (DivisionConsumer.h D)) =
        Stack.encode ([] : List Glyph) ∧
      F4RealRatioLoop.run D slots (SingleRunMomentLoader.naturalFrameDigits N)
        (SingleRunMomentLoader.naturalFrameDigits anchor) (SingleRunMomentLoader.naturalFrameDigits t)
        ⟨[], [], []⟩ v = some result ∧
      |result (slots 4) - OffGridReferenceCapture.referenceMoment p eps K bits 0| < precision t ∧
      let job := firstPayload p records (result (slots 4)) [] (fun i => v (keep i))
      ∀ {j} (s : FeedbackPrefix.State (outerNetwork L P eps K heps) j) (u : Vec p) {b : ℝ},
        0 < b → s.hidden = b • pair u → (∀ i, u (P i) = issueEntry job i) →
        let net := outerNetwork L P eps K heps
        let issued := Prefill.continueRun net s 1
        let saved := Prefill.continueRun net issued 1
        ∃ (γ δ : ℝ) (word : List Glyph), 0 < γ ∧ 0 < δ ∧
          issued.hidden (.inl (P .carrier)) = γ ∧ saved.hidden (.inl (P .carrier)) = δ ∧
          issued.hidden (.inl (P (.live .req))) / γ = Stack.encode word ∧
          saved.hidden (.inl (P (.backup .req))) / δ = Stack.encode word ∧
          advance p N.bits [] = some ([true],word) ∧
          readRequest word = some ⟨1,3+Nat.clog 2 N,t,[]⟩ ∧
          saved.hidden (.inl (P (.backup .round))) / δ = Stack.encode (frame [true]) ∧
          saved.hidden (.inl (P (.backup .coeff))) / δ = Stack.encode job.coefficientWord ∧
          readCoefficient job.coefficientWord = some (computedCoeff records 1,[]) ∧
          saved.hidden (.inl (P (.backup .acc))) / δ =
            ComputedMomentAccumulator.acc p records (fun _ => result (slots 4)) 1 ∧
          saved.hidden (.inl (P (.backup .ret))) / δ = Stack.encode [ratioSymbol] ∧
          (∀ i, saved.hidden (.inl (P (.backup (.extra i)))) / δ = v (keep i)) ∧
          (∀ i, saved.hidden (.inl (P (.scratch i))) = 0) := by
  intro N q K ret t anchor records dispatched
  obtain ⟨a,v,result,ha,hret,_,_,_,hrun,_,_,hy,herr⟩ :=
    SingleRunMomentLoader.firstReturn_realLoop_spec D slots eps c heps hc (by omega) seed bits t
  refine ⟨a,v,result,ha,hret,firstDispatch_emptyTail D eps c heps hc (by omega) seed bits,hrun,herr,?_⟩
  intro job j s u b hb hu hin
  let hbudget := DispatchMergeBudget.reader_budget D (23/100) eps q heps
  obtain ⟨word,hword,hreq,hdecoded,_,hcoeff,hround,hacc,_,hreturn,hextra⟩ :=
    firstPayload_spec (n := n) (ReturnSlots.nl D).base.reader.base eps K heps hbudget
      (result (slots 4)) hy [] (fun i => v (keep i))
  obtain ⟨γ,δ,hγ,hδ,h₁,h₂,hissue,hsave⟩ :=
    outerIssueSave L P eps K heps hbudget.1 job s u hb hu hin
  refine ⟨γ,δ,word,hγ,hδ,h₁,h₂,(hissue (.live .req)).trans hreq,(hsave (.backup .req)).trans hreq,
    hword,hdecoded,(hsave (.backup .round)).trans hround, hsave (.backup .coeff),hcoeff,
    (hsave (.backup .acc)).trans hacc,(hsave (.backup .ret)).trans hreturn,
    fun i => (hsave (.backup (.extra i))).trans (hextra i), ?_⟩
  intro i
  have hz := hsave (.scratch i)
  exact (div_eq_zero_iff.mp hz).resolve_right hδ.ne'

end OuterConsumer

section RawRepeatSave

private theorem nextPhysical {p H d r t : ℕ} (bs : CausalNetwork.Network p H d r)
    (s : FeedbackPrefix.State bs t) {x y : Phys p} (hx : s.hidden = x)
    (hy : (CausalNetwork.pass bs s.caches x).1 = y) :
    (Prefill.continueRun bs s 1).hidden = y := by
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass bs s.caches s.hidden).1 = _
  rw [hx]
  exact hy

attribute [local irreducible] DispatchMergeNetwork.network

/-- The SAVE output is read in carrier units on the same physical feedback run. -/
def ReachedSave {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c : ℚ)
    (q : Fin 15) (heps : 0 < eps)
    (s₂ : FeedbackPrefix.State (DispatchMergeNetwork.network L eps K c (23/100) q heps) t) : Prop :=
    let bs := DispatchMergeNetwork.network L eps K c (23/100) q heps
    let s₃ := Prefill.continueRun bs s₂ 1
    let pl := ReturnSlots.pl L
    let h := SampleSlots.reg (PrepareSlots.sl pl) 0
    let read (x : Phys p) (i : Fin p) := x (.inl i) / x (.inl h)
    (∃ b d : ℝ, ∃ z v : Vec p, 0 < b ∧ 0 < d ∧ s₂.hidden = b • pair z ∧
      s₃.hidden = d • pair v ∧ PrepareData.State pl 5 z ∧ PrepareData.State pl 6 v) ∧
    (∀ j : Fin 6, read s₃.hidden (PrepareSlots.shadow pl j) =
      read s₂.hidden (PrepareSlots.caller pl j)) ∧
    read s₃.hidden (PrepareSlots.shadow pl 2) = Stack.encode PrepareSlots.requestWord ∧
    read s₃.hidden (PrepareSlots.shadow pl 1) = Stack.encode (RepeatCaller.word .repeatZero) ∧
    (∀ (layer : Fin bs.length) (head : Fin 2) (j : Fin t), CausalNetwork.cacheAt bs s₃.caches layer head (j.castAdd 1) =
      CausalNetwork.cacheAt bs s₂.caches layer head j)

private theorem saveOnPass {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c : ℚ)
    (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (DispatchMergeNetwork.network L eps K c (23/100) q heps) t)
    (hhist : DispatchMergeNetwork.EqualHeads L eps K c (23/100) q heps s.caches)
    (z : Vec p) (hz : PrepareData.State (ReturnSlots.pl L) 5 z)
    (b : ℝ) (hb : 0 < b) (h₂ : s.hidden = b • pair z)
    (hreq : z (NoPELayout.dreq (ReturnSlots.nl L)) = Stack.encode PrepareSlots.requestWord)
    (hret : z (NoPELayout.dret (ReturnSlots.nl L)) = Stack.encode (RepeatCaller.word .repeatZero)) :
    ReachedSave L eps K c q heps s := by
  unfold ReachedSave
  intro bs s₃ pl h read
  let v := PrepareSource.target pl 1 z
  have hs : PrepareData.State pl 6 v := PrepareData.target_state pl 1 z hz
  obtain ⟨d,hd,he⟩ := DispatchMergePhase.pass_phase L eps K c (23/100) q heps
    hK s.caches hhist 1 z hz hb
  have h₃ : s₃.hidden = d • pair v := nextPhysical bs s h₂ he
  have ratio₂ (i : Fin p) : read s.hidden i = z i :=
    RepeatCallerHandoff.coordinate_ratio h i z hb hz.carrier _ h₂
  have ratio₃ (i : Fin p) : read s₃.hidden i = v i :=
    RepeatCallerHandoff.coordinate_ratio h i v hd hs.carrier _ h₃
  have saved (j : Fin 6) : read s₃.hidden (PrepareSlots.shadow pl j) =
      z (PrepareSlots.caller pl j) := by
    rw [ratio₃]
    simp only [v, PrepareData.target_shadow, if_true]
  refine ⟨⟨b,d,z,v,hb,hd,h₂,h₃,hz,hs⟩,
    fun j => (saved j).trans (ratio₂ _).symm, (saved 2).trans hreq, (saved 1).trans hret, ?_⟩
  intro layer head j
  exact SampleFeedback.old_frozen bs s 1 layer head j

private theorem nextEqualHeads {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c : ℚ)
    (q : Fin 15) (heps : 0 < eps)
    (s : FeedbackPrefix.State (DispatchMergeNetwork.network L eps K c (23/100) q heps) t)
    (h : DispatchMergeNetwork.EqualHeads L eps K c (23/100) q heps s.caches) :
    DispatchMergeNetwork.EqualHeads L eps K c (23/100) q heps
      (Prefill.continueRun (DispatchMergeNetwork.network L eps K c (23/100) q heps) s 1).caches := by
  rw [SampleFeedback.continue_cache]
  exact DispatchMergeNetwork.pass_heads L eps K c (23/100) q heps s.caches s.hidden h

/-- The fixed raw caller reaches PC6 with the six SAVE copies, including the zero request. -/
theorem rawRepeatSave {p n : ℕ} (L : ReturnSlots.Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let q := RepeatCallerExecution.resume
    let K := DispatchMergeBudget.gain L (23/100) eps q
    let bs := DispatchMergeNetwork.network L eps K c (23/100) q heps
    let ret := DispatchMergeReturnResult.after L eps K c q heps seed bits 2
    let s₁ := Prefill.continueRun bs ret 1
    let s₂ := Prefill.continueRun bs s₁ 1
    ReachedSave L eps K c q heps s₂ := by
  intro q K bs ret s₁ s₂
  obtain ⟨_,b,_,z,_,_,hb,_,_,_,_,h₂,_,_,_,hz,hreq,hret,_,_⟩ :=
    RepeatCallerExecution.raw_reissue L eps c heps hc hn seed bits
  have hraw : DispatchMergeNetwork.EqualHeads L eps K c (23/100) q heps ret.caches :=
    DispatchMergeNetwork.continue_heads L eps K c (23/100) q heps seed
      (fun j => BosProtocol.embed (ReturnSlots.nl L).base.reader.base (BootSampleInput.prompt bits j))
      (DispatchMergeReadEntry.steps p + 2)
  have hhist₁ : DispatchMergeNetwork.EqualHeads L eps K c (23/100) q heps s₁.caches :=
    nextEqualHeads L eps K c q heps ret hraw
  have hhist₂ : DispatchMergeNetwork.EqualHeads L eps K c (23/100) q heps s₂.caches :=
    nextEqualHeads L eps K c q heps s₁ hhist₁
  exact saveOnPass L eps K c q heps (DispatchMergeBudget.gain_pos L (23/100) eps q heps)
    s₂ hhist₂ z hz b hb.1 h₂ hreq hret

end RawRepeatSave

section RawInit

open ReturnSlots
open DivisionConsumer (h y)
open F4ReturnInitPC

private theorem init_registers {p : ℕ} (L : Layout p) (next : Fin 15) (out : Phys p)
    (v : Vec p) {b : ℝ} (hb : 0 < b) (hcar : v (h L) = 1)
    (hout : out = b • pair (ratioTarget L next v))
    (ctrl : PrepareData.Control (pl L) (ratioTarget L next v) next)
    (held : ∀ j : Fin 6, out (.inl (PrepareSlots.caller (pl L) j)) / out (.inl (h L)) =
        v (PrepareSlots.caller (pl L) j))
    (oldWord : v (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord) :
    (∀ q : Fin 15, out (.inl (F4ReturnInitPC.pc L q)) / out (.inl (h L)) =
      if q = next then 1 else 0) ∧
    out (.inl (NoPELayout.dreq (nl L))) / out (.inl (h L)) = Stack.encode PrepareSlots.requestWord ∧
    (∀ word : List (Fin 4), out (.inl (NoPELayout.dreq (nl L))) / out (.inl (h L)) =
      Stack.encode word ↔ word = PrepareSlots.requestWord) := by
  have hcar' : ratioTarget L next v (h L) = 1 :=
    ((ratioTarget_ports L next v).2.2 0).trans hcar
  have hread (i : Fin p) : out (.inl i) / out (.inl (h L)) = ratioTarget L next v i :=
    RepeatCallerHandoff.coordinate_ratio (h L) i _ hb hcar' out hout
  have hdata := held 2
  have slot : PrepareSlots.caller (pl L) 2 = NoPELayout.dreq (nl L) := rfl
  rw [slot] at hdata
  have request := hdata.trans oldWord
  refine ⟨fun q => (hread (F4ReturnInitPC.pc L q)).trans
    (PrepareData.control_pc (pl L) (ratioTarget L next v) next ctrl q), request, ?_⟩
  intro word
  exact ⟨fun eq => Stack.encode_injective (eq.symm.trans request),
    fun eq => request.trans (congrArg Stack.encode eq.symm)⟩

set_option maxHeartbeats 500000 in
/-- The first F.4 write of this raw network selects the compiled successor and
clears the arithmetic result slot. Its physical request register uniquely
encodes the original word, including when the compiled successor is ISSUE. -/
theorem rawInit_frameBoundary {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let out := (rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p + 3 + 1)).hidden
    let carrier := out (.inl (h L))
    let req := out (.inl (NoPELayout.dreq (nl L))) / carrier
    0 < carrier ∧ out (.inl (y L)) = 0 ∧
      (∀ q : Fin 15, out (.inl (F4ReturnInitPC.pc L q)) / carrier = if q = next then 1 else 0) ∧
      req = Stack.encode PrepareSlots.requestWord ∧
      (∀ word : List (Fin 4), req = Stack.encode word ↔ word = PrepareSlots.requestWord) := by
  intro out carrier req
  obtain ⟨_, b, v, _, hb, _, hv, _, _, hout, hctrl, hpos, _, hy, _, _, hcaller, _, hreq⟩ :=
    raw_first_init L eps c next heps hc hn seed bits
  exact ⟨hpos, hy, init_registers L next out v hb hv.carrier hout hctrl hcaller hreq⟩

/-- Old KV at the actual F.4 entry survives the physical step whose hidden is
tested above, for every layer, every head, and every old time index. -/
theorem rawInit_oldCache {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) :
    let k := DispatchMergeReadEntry.steps p + 3
    let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
    let bs := compiledNetwork L eps K c (23/100) next heps
    let s := rawState L eps c next heps seed bits k
    (Prefill.continueRun bs s 1).hidden = (rawState L eps c next heps seed bits (k + 1)).hidden ∧
      ∀ (layer : Fin bs.length) (head : Fin 2) (old : Fin (n + 2 + k)),
        CausalNetwork.cacheAt bs (Prefill.continueRun bs s 1).caches layer head old.castSucc =
          CausalNetwork.cacheAt bs s.caches layer head old := by
  intro k K bs s
  refine ⟨rawState_step_hidden L eps c next heps seed bits k, ?_⟩
  intro layer head old
  exact continuation_keeps_cache L eps K c (23/100) (guardBudget L (23/100)) next heps
    s layer head old

/-- No input of length two has a request with a leading nonzero glyph at the
first physical INIT. This applies to every precision suffix of such a frame. -/
theorem twoInput_firstInit_frameGap {p : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p)
    (bits : Fin 2 → Bool) (first : Fin 4) (hfirst : first ≠ 0) (suffix : List (Fin 4)) :
    let out := (rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p + 3 + 1)).hidden
    out (.inl (NoPELayout.dreq (nl L))) / out (.inl (h L)) ≠ Stack.encode (first :: suffix) := by
  intro out eq
  have same := ((rawInit_frameBoundary L eps c next heps hc (by decide : 2 ≤ 2) seed bits).2.2.2.2
    (first :: suffix)).mp eq
  change first :: suffix = 0 :: [2,0,2] at same
  exact hfirst (List.cons.inj same).1

private theorem twoInput_zeroMoment {p : ℕ} (hp : 0 < p) {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K) (bits : Fin 2 → Bool) :
    let m := OffGridReferenceCapture.referenceMoment p eps K bits 0
    0 ≤ m ∧
      (bits 0 = false ∧ bits 1 = false → m = 0) ∧
      (bits 0 = true ∨ bits 1 = true → 1 / 6 ≤ m) ∧
      (bits 0 = true ∧ bits 1 = true → 1 / 3 ≤ m) := by
  intro m
  have w0 := (ReferenceMomentWeights.weight_interval (p := p) (n := 2) heps hK 0).1
  have w1 := (ReferenceMomentWeights.weight_interval (p := p) (n := 2) heps hK 1).1
  have he := OffGridReferenceCapture.referenceMoment_eq_sum hp heps hK bits 0
  change m = _ at he
  rw [he, Fin.sum_univ_two]
  cases h0 : bits 0 <;> cases h1 : bits 1 <;>
    simp [MomentReconstruction.bitValue,h0,h1] <;> (repeat' constructor) <;> linarith

/-- The physical INIT write has y=0 for all four words. At any accuracy of
at least three bits this meets the required absolute error precisely for
00. Each set bit contributes its actual zero-query weight, at least 1/3,
before division by the input length two. -/
theorem twoInput_firstInit_ratioGap {p : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p)
    (bits : Fin 2 → Bool) (t : ℕ) (ht : 3 ≤ t) :
    let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
    let out := (rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p + 3 + 1)).hidden
    let yInit := out (.inl (y L)) / out (.inl (h L))
    let err := |yInit - OffGridReferenceCapture.referenceMoment p eps K bits 0|
    (err < DecodePrecisionSchedule.precision t ↔ bits 0 = false ∧ bits 1 = false) ∧
      (bits 0 = true ∨ bits 1 = true → 1 / 6 ≤ err) ∧
      (bits 0 = true ∧ bits 1 = true → 1 / 3 ≤ err) := by
  intro K out yInit err
  have hp : 0 < p := by have := (h L).isLt; omega
  have hK : 0 < K := DispatchMergeBudget.gain_pos L (23/100) eps ratioPC heps
  obtain ⟨hm, hzero, hone, htwo⟩ := twoInput_zeroMoment hp heps hK bits
  have hy : out (.inl (y L)) = 0 :=
    (rawInit_frameBoundary L eps c next heps hc (by decide : 2 ≤ 2) seed bits).2.1
  have herr : err = OffGridReferenceCapture.referenceMoment p eps K bits 0 := by
    change |out (.inl (y L)) / out (.inl (h L)) - _| = _
    rw [hy, zero_div, zero_sub, abs_neg, abs_of_nonneg hm]
  have hpos : 0 < DecodePrecisionSchedule.precision t := zpow_pos (by norm_num) _
  have hle : DecodePrecisionSchedule.precision t ≤ 1 / 8 := by
    rw [DecodePrecisionSchedule.precision, zpow_neg, zpow_natCast, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8)
    calc (8 : ℝ) = 2^3 := by norm_num
         _ ≤ 2^t := pow_le_pow_right₀ (by norm_num) ht
  rw [herr]
  refine ⟨⟨?_, fun h => (hzero h).trans_lt hpos⟩, hone, htwo⟩
  intro good
  by_contra bad
  have active : bits 0 = true ∨ bits 1 = true := by
    cases h₀ : bits 0 <;> cases h₁ : bits 1 <;> simp [h₀,h₁] at bad ⊢
  linarith only [good, hle, hone active]

theorem twoInput_queryBits_ge_three (p : ℕ) : 3 ≤ DecodePrecisionSchedule.queryBits p 2 := by
  apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
  simp only [DecodePrecisionSchedule.queryThreshold, DecodePrecisionSchedule.toleranceDenominator]
  omega

end RawInit

/-- All four two-bit words on the reached PC10-guarded initialization run,
compared with the decoded next request and scheduled F.4 accuracy. -/
theorem twoInput_reachedBoundary {p : ℕ} (L : ReturnSlots.Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) :
    let t := DecodePrecisionSchedule.queryBits p 2
    let K := DispatchMergeBudget.gain L (23/100) eps F4ReturnInitPC.ratioPC
    let init := fun bits : Fin 2 → Bool =>
      (F4ReturnInitPC.rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p+3+1)).hidden
    let err := fun bits : Fin 2 → Bool =>
      |init bits (.inl (DivisionConsumer.y L)) / init bits (.inl (DivisionConsumer.h L)) -
        OffGridReferenceCapture.referenceMoment p eps K bits 0|
    ∃ word, advance p [false,true] [] = some ([true],word) ∧
      readRequest word = some ⟨1,4,t,[]⟩ ∧ ReferenceRawMoments.idealQuery 2 1 = -(1/16 : ℝ) ∧
      (∀ bits, init bits (.inl (NoPELayout.dreq (ReturnSlots.nl L))) /
        init bits (.inl (DivisionConsumer.h L)) ≠ Stack.encode word) ∧
      err ![false,false] < DecodePrecisionSchedule.precision t ∧
      (1/6 : ℝ) ≤ err ![false,true] ∧ (1/6 : ℝ) ≤ err ![true,false] ∧
      (1/3 : ℝ) ≤ err ![true,true] := by
  intro t K init err
  obtain ⟨word,hw,hr,_,hq,_⟩ := twoInput_nextRequest p
  have bad (bits : Fin 2 → Bool) : init bits (.inl (NoPELayout.dreq (ReturnSlots.nl L))) /
      init bits (.inl (DivisionConsumer.h L)) ≠ Stack.encode word := by
    intro h
    have hsame := ((rawInit_frameBoundary L eps c next heps hc (by decide : 2 ≤ 2) seed bits).2.2.2.2
      word).1 h
    rw [hsame, readRequest_legacy_zero] at hr
    exact Nat.zero_ne_one (congrArg ReadRequest.numerator (Option.some.inj hr))
  have gap (bits : Fin 2 → Bool) := twoInput_firstInit_ratioGap L eps c next heps hc seed bits t
    (twoInput_queryBits_ge_three p)
  exact ⟨word,hw,hr,hq,bad,(gap ![false,false]).1.mpr ⟨rfl,rfl⟩,
    (gap ![false,true]).2.1 (.inr rfl),(gap ![true,false]).2.1 (.inl rfl),
    (gap ![true,true]).2.2 ⟨rfl,rfl⟩⟩

section SchedulerExit

open F4FixedFeedbackSchedule

private theorem joined_outputValid (u n : ℕ) (x y : ℝ)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) : (Joined.outputState u n x y).Valid := by
  have bounded (k : ℕ) (a b : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
      (repeatedResult u k a b).1 ∈ Set.Icc 0 1 ∧ (repeatedResult u k a b).2 ∈ Set.Icc 0 1 := by
    induction k generalizing a b with
    | zero => exact ⟨ha,hb⟩
    | succ k ih => exact ih _ _ (MachineBounds.clip_bounds _) (MachineBounds.clip_bounds _)
  obtain ⟨hX,hY⟩ := bounded n x y hx hy
  have counter (k : ℕ) : SeedCounter.code k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(SeedCounter.code_bounds k).1, (SeedCounter.code_bounds k).2.le.trans (by norm_num)⟩
  refine ⟨?_, by norm_num [Joined.outputState,entry]⟩
  intro r hr
  cases r <;> first
    | exact hX
    | exact hY
    | exact counter _
    | exact (hr rfl).elim
    | norm_num [Joined.outputState,entry,State.read]

/-- Once the actual Joined scheduler has exited, further feedback on that
same network keeps ordinary, the two returned numbers, and every kept port. -/
theorem joinedExit_staysOrdinary {p t : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (init : FeedbackPrefix.State (Joined.network p eps K heps) t)
    (u rounds : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (kept : Vec p) {c : ℝ} (hc : 0 < c)
    (hinit : init.hidden = c • pair (Joined.start u rounds x y kept)) (more : ℕ) :
    let bs := Joined.network p eps K heps
    let returned := Prefill.continueRun bs init (Joined.totalPasses u rounds)
    let z := (Prefill.continueRun bs returned more).hidden
    Joined.readArithmetic z (.pc .ordinary) = 1 ∧
      Joined.readArithmetic z (.reg .x) = (repeatedResult u rounds x y).1 ∧
      Joined.readArithmetic z (.reg .y) = (repeatedResult u rounds x y).2 ∧
      ∀ i : Fin p, Joined.readArithmetic z (.kept i) = kept i := by
  intro bs returned z
  let s := Joined.outputState u rounds x y
  let w := Joined.running u rounds kept s
  obtain ⟨a,ha,hret⟩ := Joined.run_binary_exit eps K heps hK init u rounds x y hx hy kept hc hinit
  have ret : returned.hidden = a • pair w := hret
  have hs : s.Valid := joined_outputValid u rounds x y hx hy
  have stay : Groups.run (Joined.groups p) w = w :=
    Joined.arithmetic_pass u rounds s kept hs
  have iter : ((Groups.run (Joined.groups p))^[more]) w = w := Function.iterate_fixed stay more
  have hp : 0 < Joined.width p := Fintype.card_pos_iff.mpr ⟨.inr (.inr false)⟩
  obtain ⟨b,hb,hz⟩ := Physical.continue_pair hp eps K heps hK (Joined.groups p) returned ha w ret more
  have final : z = b • pair w := hz.trans (congrArg (fun v => b • pair v) iter)
  rw [final]
  exact Joined.ordinary_readback u rounds x y kept hb

end SchedulerExit

section PaperCoordinates

open ComputedMomentAccumulator DecodePrecisionSchedule
open F4PaperLayoutTransport

def generatedMagnitude {n : ℕ} (p : ℕ) (records : Records (n+1)) : Consumer.Magnitude :=
  .fractional (magnitudeBits
    (MomentCoefficientProgram.precision (coefficientTolerance (n+1)) + accumulatorBits p (n+1))
    (coefficientInteger records 0).natAbs)

/-- Decode the actual generated signed word as the F.5 paper consumer's input. -/
theorem generatedMagnitude_value {p n : ℕ} (L : BosRead.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) :
    let records := GeneratedLoaderMomentRecords.records p eps K (n+1)
    Consumer.coefficient (decide (coefficientInteger records 0 < 0)) (generatedMagnitude p records) =
      (computedCoeff records 0 : ℝ) / (2 : ℝ)^(accumulatorBits p (n+2)) := by
  intro records
  let z := coefficientInteger records 0
  let w := magnitudeBits
    (MomentCoefficientProgram.precision (coefficientTolerance (n+2)) + accumulatorBits p (n+2))
    z.natAbs
  have hr := F4EncodedPopGate.amount_consume (1 : ℝ) w ⟨0,1,0⟩ (by decide)
  rw [F4HornerReplay.consume_spec] at hr
  have hval : F4EncodedPopGate.reference 1 w 0 =
      (F4ReciprocalBitStream.valueLE w : ℝ)/(2 : ℝ)^w.length := by
    simpa [F4EncodedPopGate.amount] using hr.symm
  have hrun := (F4EncodedPopGate.repeat_full w (by norm_num : 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1)
    (by norm_num : 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1)).1
  have hsame : Consumer.coefficient (decide (z < 0)) (generatedMagnitude p records) =
      (consumeFirst p records 1).acc := by
    change (if decide (z < 0) then (-1 : ℝ) else 1) *
      ((F4ReciprocalBitStream.valueLE w : ℝ)/(2 : ℝ)^w.length) =
      if z < 0 then -(F4EncodedPopGate.iterateGate 1 w.length (F4EncodedPopGate.encode w) 0).2
        else (F4EncodedPopGate.iterateGate 1 w.length (F4EncodedPopGate.encode w) 0).2
    rw [hrun, hval]
    by_cases hn : z < 0 <;> simp only [decide_eq_true_eq, hn, if_true, if_false, neg_mul, one_mul]
  rw [hsame, (generated_firstTerm (n := n) L eps K heps hK 1 (by norm_num)).2.1]
  simp [ComputedMomentAccumulator.acc, MomentAccPrefix.acc, records]

/-- Use the physical reading at ratioPC itself to certify the actual anchor
and target bound for the paper-layout consumer. -/
theorem paperReading_bounds {p N : ℕ} (D : ReturnSlots.Layout p) (eps c : ℚ)
    (next : Fin 15) (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (hn : 2 ≤ N) (seed : Phys p) (bits : Fin N → Bool) :
    let K := DispatchMergeBudget.gain D (23/100) eps F4ReturnInitPC.ratioPC
    let I := DispatchMergeAnchor.prefixLength p N
    let A := paperReading D eps c next heps seed bits 15
    let B := paperReading D eps c next heps seed bits 16
    F4ClippedRatio.dyadic (CaptureAnchorPrecision.anchorBits p I) ≤ B ∧
      A / ((N : ℝ) * B) = OffGridReferenceCapture.referenceMoment p eps K bits 0 ∧
      A / ((N : ℝ) * B) ∈ Set.Icc 0 (1/2) := by
  intro K I A B
  let q := F4ReturnInitPC.ratioPC
  let s := DispatchMergeReadEntry.terminal D eps K c q heps seed bits
  let y := DispatchMergeNetwork.result D eps K c (23/100) q heps s
  have hread := F4ReturnInitPC.raw_read_eq D eps c next heps hc hn seed bits
  have ho (i : Fin 17) : paperReading D eps c next heps seed bits i =
      y (.inl (DispatchMergeMarkers.reg D i)) / y (.inl (DispatchMergeMarkers.reg D 0)) := by
    rw [paperReading_transport, hread]
    rfl
  have hI : 0 < I := by dsimp [I, DispatchMergeAnchor.prefixLength]; omega
  have hp : 0 < p := by have := (ReturnSlots.nl D).base.room; omega
  have hanchor := CaptureAnchorPrecision.dyadic_le_capture hp hI (le_refl I)
    (DispatchMergeAnchor.paper_lower D eps c q heps hc hn seed bits)
  have hbase : F4ClippedRatio.dyadic (CaptureAnchorPrecision.anchorBits p I) ≤ B := by
    dsimp only [B]
    rw [ho]
    simpa only [F4ClippedRatio.dyadic, zpow_neg, zpow_natCast, one_div] using hanchor
  have hcar : y (.inl (DispatchMergeMarkers.reg D 0)) ≠ 0 :=
    (DispatchMergeAnchor.postLN_relative D eps c q heps hc hn seed bits).1.ne'
  have hratio : A / ((N : ℝ) * B) = OffGridReferenceCapture.referenceMoment p eps K bits 0 := by
    dsimp only [A,B]
    rw [ho, ho, ← mul_div_assoc, div_div_div_cancel_right₀ hcar]
    exact SingleRunMomentLoader.mergedCaptureRatio_eq D eps c q heps hc hn seed bits
  obtain ⟨_,_,_,_,_,heq,hrange⟩ := SingleRunMomentLoader.firstCapture_spec D.base eps K c heps
    (DispatchMergeBudget.gain_pos D (23/100) eps q heps) hc hn seed bits
  rw [heq] at hrange
  rw [hratio]
  refine ⟨hbase, rfl, ?_⟩
  simpa only [SourcedReferenceLoader.idealReadout, ReferenceRawMoments.idealQuery,
    Nat.cast_zero, neg_zero, zero_div, OffGridReferenceCapture.referenceMoment] using hrange

/-- Starting from the paper-layout raw first-write row, carry the generated
F.3 coefficient through the normalized F.4/F.5 program to accumulator Ω22. -/
theorem paper_firstTerm {p n : ℕ} (D : ReturnSlots.Layout p) (eps c : ℚ)
    (next : Fin 15) (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (bits : Fin (n+2) → Bool) :
    let N := n+2
    let K := DispatchMergeBudget.gain D (23/100) eps F4ReturnInitPC.ratioPC
    let anchor := CaptureAnchorPrecision.anchorBits p (DispatchMergeAnchor.prefixLength p N)
    let t := queryBits p N
    let records := GeneratedLoaderMomentRecords.records p eps K (n+1)
    let frameBits := SingleRunMomentLoader.naturalFrameDigits
    let prior := normalized D (paperState D eps c next heps seed bits (ratioStep p)).hidden (omegaSlot D 22)
    ∃ out, runFromRaw D eps c next heps seed bits (frameBits N) (frameBits anchor) (frameBits t)
        ⟨[], [], []⟩ = some out ∧
      |out (omegaSlot D 18) - OffGridReferenceCapture.referenceMoment p eps K bits 0| < precision t ∧
      (let y := out (omegaSlot D 18)
       let done := Consumer.consume (paperConsumer D) (decide (coefficientInteger records 0 < 0))
         (generatedMagnitude p records) out
       out (omegaSlot D 22) = prior ∧
       done (omegaSlot D 22) = prior + ComputedMomentAccumulator.acc p records (fun _ => y) 1 ∧
       done (omegaSlot D 18) = y ∧ done (omegaSlot D 4) = 0 ∧ done (omegaSlot D 5) = 0 ∧
       done (omegaSlot D 6) = 0 ∧ done (omegaSlot D 7) = 0) := by
  intro N K anchor t records frameBits prior
  have hbits (z : ℕ) : F4ReciprocalBitStream.valueLE (frameBits z).reverse = z := by
    change F4ReciprocalBitStream.valueLE z.bits.reverse.reverse = z
    rw [List.reverse_reverse]
    exact value_bits z
  have hn : 2 ≤ N := by dsimp [N]; omega
  obtain ⟨hanchor, hratio, htarget⟩ := paperReading_bounds D eps c next heps hc hn seed bits
  have step := raw_to_consumer D eps c next heps hc hn seed bits
    (frameBits N) (frameBits anchor) (frameBits t) ⟨[],[],[]⟩
    (decide (coefficientInteger records 0 < 0)) (generatedMagnitude p records) (hbits N)
    (by simpa only [hbits] using hanchor) htarget
  obtain ⟨out, hrun, herror, hprior, hupdate, hy, h4, h5, h6, h7⟩ := step
  refine ⟨out, hrun, ?_, hprior, ?_, hy, h4, h5, h6, h7⟩
  · rw [hratio, hbits] at herror
    simpa only [F4ClippedRatio.dyadic, precision, zpow_neg, zpow_natCast, one_div] using herror
  · have hK := DispatchMergeBudget.reader_budget D (23/100) eps F4ReturnInitPC.ratioPC heps
    have hcoeff := generatedMagnitude_value (n := n) (ReturnSlots.nl D).base.reader.base eps K heps hK
    change Consumer.coefficient (decide (coefficientInteger records 0 < 0)) (generatedMagnitude p records) =
      (computedCoeff records 0 : ℝ)/(2 : ℝ)^(accumulatorBits p N) at hcoeff
    rw [hupdate, hprior, hcoeff]
    simp only [ComputedMomentAccumulator.acc, MomentAccPrefix.acc, zero_add]
    ring

end PaperCoordinates

section PositiveCapture

open F4ReciprocalBitStream (Glyph)
open DecodePrecisionSchedule (queryBits precision)

/-- Copy the three fields returned by the C.5 parser into the E.5 argument. -/
def ReadRequest.toE5 (r : ReadRequest) : E5RequestToPositiveCapture.Request :=
  ⟨r.numerator, r.shift, r.precision⟩

/-- The caller publishes the first positive request. For any PC6 backup
that holds this word, uniqueness of its stack encoding identifies the input
to the parser. E.5 runs on its own prepared positive-network state. -/
theorem twoInput_savedRequest_capture {p j : ℕ} (L : SeedSlots.Layout p)
    (eps c θ : ℚ) (heps : 0 < eps) :
    let K := SeedBudget.gain L θ eps
    let bs := PositivePrepCompile.network L eps K c θ heps
    ∃ issuedWord : List Glyph, advance p [false,true] [] = some ([true],issuedWord) ∧
      ∀ (s : FeedbackPrefix.State bs j) (v : Vec p) (savedWord : List Glyph) {a : ℝ},
        PrepareData.State (SeedSlots.pl L) 6 v →
        ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a → s.hidden = a • pair v →
        s.hidden (.inl (PrepareSlots.shadow (SeedSlots.pl L) 2)) /
          s.hidden (.inl (SampleSlots.reg (PrepareSlots.sl (SeedSlots.pl L)) 0)) = Stack.encode issuedWord →
        v (PrepareSlots.shadow (SeedSlots.pl L) 2) = Stack.encode savedWord →
        ∃ info : ReadRequest, readRequest savedWord = some info ∧
          info.tail = [] ∧ info.toE5.target = 1/16 ∧ info.toE5.precisionBits = queryBits p 2 ∧
          (v (PositivePrepCompile.positiveFlag L) = 1 →
            v (PositivePrepCompile.magnitudeSource L) =
              (E5RequestToPositiveCapture.queryMagnitude L eps θ info.toE5 v : ℝ) →
            v (PositivePrepCompile.seedSource L) = precision info.toE5.precisionBits →
            PositivePrepCompile.EqualHeads L eps K c θ heps s →
              let t := queryBits p 2
              let m := SeedCounter.rounds p t
              let after := Prefill.continueRun bs s 1
              let ready := Prefill.continueRun bs after (PositivePrepReadyEntry.feedbackSteps p)
              let atRead := Prefill.continueRun bs ready (1 + (m+1))
              let x := PositivePrepCompile.readInput L eps K c θ heps atRead
              0 < x (EosRead.pos (SeedSlots.nl L).base.reader 9) ∧
                x (EosRead.pos (SeedSlots.nl L).base.reader 8) ∈ Set.Ico (-(1/16 : ℝ)) 0 ∧
                |x (EosRead.pos (SeedSlots.nl L).base.reader 8) + 1/16| < precision t ∧
                PositivePrepCompile.observed L eps K c θ heps atRead =
                  CaptureObservation.observed L eps K c θ heps
                    (Prefill.continueRun (SeedNetwork.network L eps K c θ heps)
                      (PositivePrepCompile.seedView L eps K c θ heps ready) (1+(m+1)))) := by
  intro K bs
  let info : ReadRequest := ⟨1,4,queryBits p 2,[]⟩
  obtain ⟨word, hissued, hread, hvalue, _, _⟩ := twoInput_nextRequest p
  refine ⟨word, hissued, ?_⟩
  intro s v savedWord a hv ha hidden hsource hsave
  have port := RepeatCallerHandoff.coordinate_ratio
    (SampleSlots.reg (PrepareSlots.sl (SeedSlots.pl L)) 0) (PrepareSlots.shadow (SeedSlots.pl L) 2)
    v ha.1 hv.carrier s.hidden hidden
  have same : savedWord = word := Stack.encode_injective ((hsave.symm.trans port.symm).trans hsource)
  have decoded : readRequest savedWord = some info := (congrArg readRequest same).trans hread
  have htarget : info.toE5.target = 1/16 := hvalue
  refine ⟨info, decoded, rfl, htarget, rfl, ?_⟩
  intro enabled written seeded heads
  have hreal : (info.toE5.target : ℝ) = 1/16 := by rw [htarget]; norm_num
  have hr : (info.toE5.target : ℝ) ∈ Set.Ioc (0 : ℝ) (1/8) := by rw [hreal]; norm_num
  have reached := E5RequestToPositiveCapture.capture_after_prepared_slots L eps c θ heps
    info.toE5 s v hv hr enabled written seeded heads ha hidden
  refine ⟨reached.2.1.1, ?_, ?_, reached.2.2⟩
  · simpa only [hreal] using! reached.2.1.2.1
  · simpa only [hreal] using! reached.2.1.2.2

end PositiveCapture

end Coconut.F1ReturnToNextRequest

namespace Coconut.F1ReturnToNextRequest.Patched

open ReturnSlots FiniteCircuit
open F4ReturnInitPC (ratioPC pc)
open F4SameRunHornerInit (fingerprintPort normalized)

/-- For two input bits the EOS has zero-based index 3. For longer inputs
its fingerprint lies below the lower rational switching threshold. -/
theorem lengthFingerprintBands {n : ℕ} (hn : 2 ≤ n) :
    (n = 2 → (22:ℝ)/100 < BosRead.fingerprint (n+1) ∧ BosRead.fingerprint (n+1) < 229/1000) ∧
    (3 ≤ n → 0 < BosRead.fingerprint (n+1) ∧ BosRead.fingerprint (n+1) < 21/100) := by
  have h3 : (22:ℝ)/100 < BosRead.fingerprint 3 := by
    rw [BosBounds.fingerprint_fraction]
    norm_num
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith [LengthGap.exp_interval.1]
  have h4 : BosRead.fingerprint 4 < (21:ℝ)/100 := by
    rw [BosBounds.fingerprint_fraction]
    norm_num
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [LengthGap.exp_interval.2]
  have decr (k : ℕ) : BosRead.fingerprint (4+k) ≤ BosRead.fingerprint 4 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (LengthGap.fingerprint_decreasing (n := 4+k) (by omega)).le.trans ih
  constructor
  · intro he; subst n
    exact ⟨h3,LengthGap.four_gap⟩
  · intro hn3
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n+1 by omega)
    exact ⟨BosRead.fingerprint_pos (by omega),by rw [hk]; exact (decr k).trans_lt h4⟩

/-- Each ReLU reads the real saved caller coordinate and the actual ratio PC.
The two thresholds are 21/100 and 22/100 in carrier units. -/
def lengthRow {p : ℕ} (L : Layout p) (cut : ℚ) : Fin p → ℚ :=
  (100 : ℚ) • basis (fingerprintPort L) +
  (100 : ℚ) • basis (pc L ratioPC) - (100+cut) • basis (DivisionConsumer.h L)

noncomputable def twoBitSignal {p : ℕ} (L : Layout p) (v : Vec p) : ℝ :=
  relu (dot (lengthRow L 21) v) - relu (dot (lengthRow L 22) v)

theorem twoBitSignal_off {p : ℕ} (L : Layout p) (v : Vec p)
    (hpc : v (pc L ratioPC) = 0) (hh : 0 ≤ v (DivisionConsumer.h L))
    (hU : v (fingerprintPort L) ≤ v (DivisionConsumer.h L)) : twoBitSignal L v = 0 := by
  simp only [twoBitSignal,lengthRow,dot_sub,dot_add,dot_smul,dot_basis,hpc,mul_zero,add_zero]
  norm_num
  rw [relu_of_nonpos (by linarith),relu_of_nonpos (by linarith),sub_zero]

theorem twoBitSignal_on {p n : ℕ} (L : Layout p) (hn : 2 ≤ n) (v : Vec p)
    (hh : 0 < v (DivisionConsumer.h L)) (hpc : v (pc L ratioPC) = v (DivisionConsumer.h L))
    (hU : v (fingerprintPort L) = v (DivisionConsumer.h L) * BosRead.fingerprint (n+1)) :
    twoBitSignal L v = if n = 2 then v (DivisionConsumer.h L) else 0 := by
  simp only [twoBitSignal,lengthRow,dot_sub,dot_add,dot_smul,dot_basis,hpc,hU]
  norm_num
  by_cases h2 : n = 2
  · rw [if_pos h2]
    have he := mul_lt_mul_of_pos_left ((lengthFingerprintBands hn).1 h2).1 hh
    rw [relu_of_nonneg (by linarith),relu_of_nonneg (by linarith)]
    ring
  · rw [if_neg h2]
    have he := mul_lt_mul_of_pos_left ((lengthFingerprintBands hn).2 (by omega)).2 hh
    rw [relu_of_nonpos (by linarith),relu_of_nonpos (by linarith),sub_zero]

end Coconut.F1ReturnToNextRequest.Patched

namespace Coconut.F1ReturnToNextRequest.LengthBranch

open ReturnSlots FiniteCircuit
open F4ReturnInitPC (ratioPC pc mergePrefix)
open F4SameRunHornerInit (fingerprintPort normalized)
open F1ReturnToNextRequest.Patched (twoBitSignal lengthRow twoBitSignal_off twoBitSignal_on)

/-- Replace the two unused ReLU rows of the dispatch Fend. The correction
reads the EOS fingerprint in the actual caller and is disabled outside PC10. -/
def guard {p : ℕ} (L : Layout p) (weight : Fin p → ℚ) : Groups.Group p 2 where
  A := (DispatchMergeFront.fend L).A
  C := ![lengthRow L 21, lengthRow L 22]
  D i := weight i • (basis 0 - basis 1)

def groups {p : ℕ} (L : Layout p) (theta : ℚ) (weight : Fin p → ℚ) :=
  mergePrefix L theta ++ [guard L weight]

def network {p : ℕ} (L : Layout p) (eps K c theta : ℚ) (weight : Fin p → ℚ)
    (heps : 0 < eps) : CausalNetwork.Network p 2 p 2 :=
  BootSampleNetwork.withTail (sl L) eps K c heps (groups L theta weight)

theorem groups_length {p : ℕ} (L : Layout p) (theta : ℚ) (weight : Fin p → ℚ) :
    (groups L theta weight).length = (DispatchMergeCommit.groups L theta ratioPC).length := by
  change (mergePrefix L theta ++ [_]).length = (mergePrefix L theta ++ [_]).length
  simp

theorem guard_eval {p : ℕ} (L : Layout p) (weight : Fin p → ℚ) (v : Vec p) (i : Fin p) :
    Groups.eval (guard L weight) v i = Groups.eval (DispatchMergeFront.fend L) v i +
      (weight i : ℝ) * twoBitSignal L v := by
  change dot ((DispatchMergeFront.fend L).A i) v + dot (weight i • (basis 0 - basis 1))
    (fun j => relu (dot ((guard L weight).C j) v)) = (_ + dot (0 : Fin 2 → ℚ) _) + _
  simp [guard,twoBitSignal]
  rfl

private theorem prefix_fingerprint {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    Groups.run (mergePrefix L theta) v (fingerprintPort L) = v (fingerprintPort L) := by
  let i := fingerprintPort L
  have hi := persistent_before L i (PrepareSlots.caller_before (pl L) 3)
  have hselected : Groups.run (DispatchMergeCommit.selectedPrefix L theta) v =
      DispatchMergeCommit.selected L theta v := by
    rw [DispatchMergeCommit.selectedPrefix,Groups.run_append]
    rfl
  rw [mergePrefix,Groups.run_append,hselected,
    DispatchMergeOrdinary.groups_before L (DispatchMergeCommit.radius L theta) ratioPC _ i hi,
    DispatchMergeCommit.selected_before L theta v i hi]
  exact DispatchMergeFront.pending_low L theta v 7 (by decide)

private theorem gate_quiet {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : WaitClock.Box v) (hh : v (DivisionConsumer.h L) = 1) (hpc : v (pc L ratioPC) = 0) :
    twoBitSignal L (Groups.run (mergePrefix L theta) v) = 0 := by
  have hw := (F4ReturnInitPC.prefix_carrier L theta v).trans hh
  apply twoBitSignal_off
  · exact (F4ReturnInitPC.prefix_pc L theta v ratioPC).trans hpc
  · rw [hw]; norm_num
  · rw [hw,prefix_fingerprint]; exact (hv _).2

private theorem guard_off {p : ℕ} (L : Layout p) (theta : ℚ) (weight : Fin p → ℚ)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (DivisionConsumer.h L) = 1)
    (hpc : v (pc L ratioPC) = 0) :
    let w := Groups.run (mergePrefix L theta) v
    Groups.eval (guard L weight) w = Groups.eval (DispatchMergeFront.fend L) w := by
  intro w
  have h : twoBitSignal L w = 0 := gate_quiet L theta v hv hh hpc
  funext i
  rw [guard_eval,h,mul_zero,add_zero]

theorem logical_off {p : ℕ} (L : Layout p) (theta : ℚ) (weight : Fin p → ℚ)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (DivisionConsumer.h L) = 1)
    (hpc : v (pc L ratioPC) = 0) :
    Groups.run (groups L theta weight) v =
      Groups.run (DispatchMergeCommit.groups L theta ratioPC) v := by
  change Groups.run (mergePrefix L theta ++ [_]) v = Groups.run (mergePrefix L theta ++ [_]) v
  rw [Groups.run_append,Groups.run_append]
  exact guard_off L theta weight v hv hh hpc

private theorem block_eq {p : ℕ} (eps K : ℚ) (hp : 0 < p) (heps : 0 < eps) (hK : 0 < K)
    (g f : Groups.Group p 2) (v : Vec p) {a : ℝ} (ha : 0 < a)
    (he : Groups.eval g v = Groups.eval f v) :
    Groups.runBlocks eps K [g] (a • pair v) = Groups.runBlocks eps K [f] (a • pair v) := by
  change source g.A g.C g.D v = source f.A f.C f.D v at he
  simp only [Groups.runBlocks, computationBlock_pair hp heps hK _ _ _ ha, nextScale, he]

theorem physical_off {p : ℕ} (L : Layout p) (eps K theta : ℚ) (weight : Fin p → ℚ)
    (hp : 0 < p) (heps : 0 < eps) (hK : 0 < K) (v : Vec p) {a : ℝ} (ha : 0 < a)
    (hv : WaitClock.Box v) (hh : v (DivisionConsumer.h L) = 1) (hpc : v (pc L ratioPC) = 0) :
    Groups.runBlocks eps K (groups L theta weight) (a • pair v) =
      Groups.runBlocks eps K (DispatchMergeCommit.groups L theta ratioPC) (a • pair v) := by
  change Groups.runBlocks eps K (mergePrefix L theta ++ [_]) (a • pair v) =
    Groups.runBlocks eps K (mergePrefix L theta ++ [_]) (a • pair v)
  rw [Groups.runBlocks_append,Groups.runBlocks_append,Groups.runBlocks_pair hp eps K heps hK _ ha]
  exact block_eq eps K hp heps hK _ _ _ (Groups.runScale_pos eps K heps hK _ ha v)
    (guard_off L theta weight v hv hh hpc)

theorem physical_on {p n t : ℕ} (L : Layout p) (eps K c theta : ℚ) (weight : Fin p → ℚ)
    (heps : 0 < eps) (hK : 0 < K) (hn : 2 ≤ n)
    (s : FeedbackPrefix.State (network L eps K c theta weight heps) t)
    (hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0)
    (v : Vec p) (hv : PrepareData.State (pl L) ratioPC v)
    (hf : v (fingerprintPort L) = BosRead.fingerprint (n+1))
    {a : ℝ} (ha : 0 < a) (hs : s.hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧ (Prefill.continueRun (network L eps K c theta weight heps) s 1).hidden =
      b • pair (fun i => v i + (weight i : ℝ) * (if n = 2 then 1 else 0)) := by
  let w := Groups.run (mergePrefix L theta) v
  have hw : Groups.eval (DispatchMergeFront.fend L) w = v := by
    have he := F4ReturnInitPC.ratio_stationary L theta v hv
    change Groups.run (mergePrefix L theta ++ [DispatchMergeFront.fend L]) v = v at he
    rw [Groups.run_append] at he
    exact he
  have hwh : w (DivisionConsumer.h L) = 1 := (F4ReturnInitPC.prefix_carrier L theta v).trans hv.carrier
  have hpc : w (pc L ratioPC) = w (DivisionConsumer.h L) := by
    rw [hwh]
    exact (F4ReturnInitPC.prefix_pc L theta v ratioPC).trans (by
      rw [PrepareData.control_pc (pl L) v ratioPC hv.control]; simp)
  have hU : w (fingerprintPort L) = w (DivisionConsumer.h L)*BosRead.fingerprint (n+1) := by
    rw [hwh,one_mul]; exact (prefix_fingerprint L theta v).trans hf
  have hg : twoBitSignal L w = (if n=2 then 1 else 0) := by
    rw [twoBitSignal_on L hn w (by rw [hwh]; norm_num) hpc hU,hwh]
  obtain ⟨b,hb,he⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK
    (groups L theta weight) s.caches hh v hv.initialized (hv.idle 9 (by decide)) ha
  change (CausalNetwork.pass (network L eps K c theta weight heps) s.caches (a • pair v)).1 =
    b • pair (Groups.run (groups L theta weight) v) at he
  refine ⟨b,hb,?_⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass (network L eps K c theta weight heps) s.caches s.hidden).1 = _
  rw [hs,he]
  apply congrArg (fun z : Vec p => b • pair z)
  funext i
  change Groups.run (mergePrefix L theta ++ [_]) v i = _
  rw [Groups.run_append]
  change Groups.eval (guard L weight) w i = _
  rw [guard_eval,hg,hw]

theorem raw_prefill_tokens_hidden {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) 
    (weight : Fin p → ℚ) (heps : 0 < eps) (hK : 0 < K) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (tokens j)
    (Prefill.prefill (network L eps K c theta weight heps) seed prompt).hidden =
      (Prefill.prefill (DispatchMergeNetwork.network L eps K c theta ratioPC heps) seed prompt).hidden := by
  let v := BootTransition.profile (nl L) c (BosRead.fingerprint n) false
  let a := nextScale eps K (Initialization.matrix (nl L).base c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0
    (BosBounds.kappa p eps K n)
    (BosBounds.profile (nl L).base.reader.base (tokens (Fin.last n)) n)
  have ha : 0 < a := nextScale_pos heps hK _ _ _ (BosBounds.kappa_pos heps hK n) _
  have hp : 0 < p := (ReturnSource.reg (pl L) 0).isLt
  let gs := groups L theta weight
  let old := DispatchMergeCommit.groups L theta ratioPC
  change (Prefill.prefill (BootSampleNetwork.withTail (sl L) eps K c heps gs) seed _).hidden =
    (Prefill.prefill (BootSampleNetwork.withTail (sl L) eps K c heps old) seed _).hidden
  rw [BootSampleNetwork.prefill_tail (sl L) eps K c heps hK gs seed tokens ht,
    BootSampleNetwork.prefill_tail (sl L) eps K c heps hK old seed tokens ht]
  change Groups.runScale eps K gs a v • pair (Groups.run gs v) =
    Groups.runScale eps K old a v • pair (Groups.run old v)
  rw [← Groups.runBlocks_pair hp eps K heps hK gs ha v,
    ← Groups.runBlocks_pair hp eps K heps hK old ha v]
  exact physical_off L eps K theta weight hp heps hK v ha
    (UnifiedInput.profile_box (sl L) c _ false hc (UnifiedInput.fingerprint_box n))
    (BootTransition.profile_front (nl L) c _ false 0)
    (ReturnInput.profile_inactive L c _ false ratioPC (by decide) (by decide))

noncomputable def rawState {p n : ℕ} (L : Layout p) (eps c : ℚ) 
    (weight : Fin p → ℚ) (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :=
  let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
  let bs := network L eps K c (23/100) weight heps
  Prefill.continueRun bs (Prefill.prefill bs seed
    (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) k

/-- The two fixed networks agree physically through DISPATCH. The comparison
is between runs from their own prompts, with exact reader cache equality. -/
theorem raw_prefix {p n : ℕ} (L : Layout p) (eps c : ℚ) 
    (weight : Fin p → ℚ) (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) (hk : k ≤ DispatchMergeReadEntry.steps p+3) :
    let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
    let old := DispatchMergeNetwork.network L eps K c (23/100) ratioPC heps
    let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
    let s := Prefill.continueRun old (Prefill.prefill old seed prompt) k
    let t := rawState L eps c weight heps seed bits k
    s.hidden = t.hidden ∧ s.caches.1 = t.caches.1 ∧ s.caches.2.1 = t.caches.2.1 := by
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let old := DispatchMergeCommit.groups L θ ratioPC
  let new := groups L θ weight
  have hK := DispatchMergeBudget.gain_pos L θ eps ratioPC heps
  refine F4ReturnInitPC.Reference.bootSamplePrefix_eq (sl L) eps K c heps old new seed _
    (DispatchMergeReadEntry.steps p+3) (raw_prefill_tokens_hidden L eps K c θ weight heps hK hc seed (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)).symm
    ?_ k hk
  intro j hj
  let oldNet := BootSampleNetwork.withTail (sl L) eps K c heps old
  let prompt := fun k => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits k)
  let s := Prefill.continueRun oldNet (Prefill.prefill oldNet seed prompt) j
  let z := F4ReturnInitPC.Reference.tailInput (sl L) eps K c heps old s.caches s.hidden
  obtain ⟨a,v,ha,he,hbox,hcarrier,hpc⟩ := F4ReturnInitPC.Reference.raw_tail_guard L eps c heps hc hn seed bits j hj
  change z = a • pair v at he
  change Groups.runBlocks eps K old z = Groups.runBlocks eps K new z
  rw [he]
  exact (physical_off L eps K θ weight (ReturnSource.reg (pl L) 0).isLt heps hK v ha hbox hcarrier hpc).symm


/-- The network's real ratio entry was reached from its own raw input.
It then dispatches on the carried EOS fingerprint in its own next pass. -/
theorem raw_activation {p n : ℕ} (L : Layout p) (eps c : ℚ) (weight : Fin p → ℚ)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let theta : ℚ := 23/100
    let K := DispatchMergeBudget.gain L theta eps ratioPC
    let bs := network L eps K c theta weight heps
    let s := rawState L eps c weight heps seed bits (DispatchMergeReadEntry.steps p+3)
    let next := Prefill.continueRun bs s 1
    (s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0) ∧
    ∃ a b : ℝ, ∃ v : Vec p, 0<a ∧ 0<b ∧ s.hidden = a • pair v ∧
      PrepareData.State (pl L) ratioPC v ∧
      v (fingerprintPort L) = BosRead.fingerprint (n+1) ∧
      v (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord ∧
      next.hidden = b • pair (fun i => v i + (weight i : ℝ) * (if n=2 then 1 else 0)) := by
  intro theta K bs s next
  let k := DispatchMergeReadEntry.steps p+3
  let ref := F4ReturnInitPC.rawState L eps c 5 heps seed bits k
  obtain ⟨h₁,hr₁,hc₁⟩ := raw_prefix L eps c weight heps hc hn seed bits k le_rfl
  obtain ⟨h₂,hr₂,hc₂⟩ := F4ReturnInitPC.raw_prefix L eps c 5 heps hc hn seed bits k le_rfl
  have he : s.hidden = ref.hidden := h₁.symm.trans h₂
  have hb' : s.caches.1 = ref.caches.1 := hr₁.symm.trans hr₂
  have hc' : s.caches.2.1 = ref.caches.2.1 := hc₁.symm.trans hc₂
  obtain ⟨hh,a,v,ha,hv,hstate,_,_,_,hreq,_,_⟩ :=
    F4ReturnInitPC.raw_ratio_entry L eps c 5 heps hc hn seed bits
  have hheads : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0 := by
    rw [hb',hc']; exact hh
  have href : ref.hidden = a • pair v := hv
  have hcarrier : v (DivisionConsumer.h L) = 1 := hstate.carrier
  have hrepresentation : s.hidden = a • pair v := he.trans hv
  have hU : v (fingerprintPort L) = BosRead.fingerprint (n+1) := by
    calc
      _ = normalized L ref.hidden (fingerprintPort L) :=
        (RepeatCallerHandoff.coordinate_ratio (DivisionConsumer.h L) (fingerprintPort L) v ha hcarrier ref.hidden href).symm
      _ = _ := F4SameRunHornerInit.raw_dispatch_fingerprint L eps c 5 heps hc hn seed bits
  obtain ⟨b,hb,hout⟩ := physical_on L eps K c theta weight heps
    (DispatchMergeBudget.gain_pos L theta eps ratioPC heps) hn s hheads v hstate hU ha hrepresentation
  exact ⟨hheads,a,b,v,ha,hb,hrepresentation,hstate,hU,hreq,hout⟩

end Coconut.F1ReturnToNextRequest.LengthBranch

namespace Coconut.F1ReturnToNextRequest
namespace IssueRow

open ReturnSlots DivisionConsumer F4ReturnInitPC

/-- The two-word diagnostic has the same weights on all four raw prompts.
Its schedule depends only on the fixed machine width. -/
def twoWord (p : ℕ) : List F4ReciprocalBitStream.Glyph :=
  requestWord [true] 4 (DecodePrecisionSchedule.queryBits p 2)

theorem twoWord_spec (p : ℕ) :
    advance p [false,true] [] = some ([true],twoWord p) ∧
    readRequest (twoWord p) = some ⟨1,4,DecodePrecisionSchedule.queryBits p 2,[]⟩ := by
  have hc : Nat.clog 2 2 = 1 := Nat.clog_pow 2 1 (by decide)
  constructor
  · simp [advance, increment, F4ReciprocalBitStream.valueLE, hc, twoWord]
  · simpa [twoWord, F4ReciprocalBitStream.valueLE] using
      readRequest_word [true] 4 (DecodePrecisionSchedule.queryBits p 2) []

abbrev req {p : ℕ} (L : Layout p) := NoPELayout.dreq (nl L)
abbrev ret {p : ℕ} (L : Layout p) := NoPELayout.dret (nl L)

/-- Affine correction in carrier units, enabled only by the reached PC10. -/
def weight {p : ℕ} (L : Layout p) (w : List F4ReciprocalBitStream.Glyph) (i : Fin p) : ℚ :=
  if i = req L then BootstrapConstant.encode w - PrepareSlots.requestCode
  else if i = ret L then PrepareSlots.returnCode else 0

noncomputable def issued {p : ℕ} (L : Layout p) (w : List F4ReciprocalBitStream.Glyph)
    (v : Vec p) : Vec p := fun i =>
  if i = req L then Stack.encode w else if i = ret L then Stack.encode PrepareSlots.returnWord
  else ratioTarget L 5 v i

private theorem req_ne_ret {p : ℕ} (L : Layout p) : req L ≠ ret L := by
  intro he
  have h := congrArg Fin.val he
  rw [NoPELayout.dreq_index,NoPELayout.dret_index] at h
  omega

theorem issued_eq {p : ℕ} (L : Layout p) (w : List F4ReciprocalBitStream.Glyph) (v : Vec p)
    (hr : v (req L) = Stack.encode PrepareSlots.requestWord) (ht : v (ret L) = 0) :
    (fun i => ratioTarget L 5 v i + (weight L w i : ℝ)) = issued L w v := by
  funext i
  by_cases hi : i = req L
  · subst i
    have hh := ratioTarget_keeps_caller L 5 v 2
    change ratioTarget L 5 v (req L) = v (req L) at hh
    simp only [weight, issued, ite_true, hh, hr, Rat.cast_sub,
      BootstrapConstant.cast_encode, PrepareSlots.requestCode_cast]
    ring
  · by_cases hj : i = ret L
    · subst i
      have hh := ratioTarget_keeps_caller L 5 v 1
      change ratioTarget L 5 v (ret L) = v (ret L) at hh
      simp [issued, weight, hi, hh, ht, PrepareSlots.returnCode_cast]
    · simp [weight, issued, hi, hj]

theorem issued_ports {p : ℕ} (L : Layout p) (w : List F4ReciprocalBitStream.Glyph) (v : Vec p) :
    issued L w v (req L) = Stack.encode w ∧
    issued L w v (ret L) = Stack.encode PrepareSlots.returnWord :=
  ⟨by simp [issued], by simp [issued,(req_ne_ret L).symm]⟩

private theorem issued_frame {p : ℕ} (L : Layout p) (w : List F4ReciprocalBitStream.Glyph)
    (v : Vec p) (i : Fin p) (hr : i ≠ req L) (ht : i ≠ ret L)
    (hx : i ≠ x L) (hy : i ≠ y L) (hq : i ≠ pc L ratioPC) (hs : i ≠ pc L 5) :
    issued L w v i = v i := by
  simpa [issued,hr,ht] using ratioTarget_frame L 5 v i hx hy hq hs

/-- All modified rows are persistent, outside the first 24 registers, and
apart from the sampled input bit. -/
private theorem frame_regions {p : ℕ} (L : Layout p) (w : List F4ReciprocalBitStream.Glyph)
    (v : Vec p) (i : Fin p)
    (hi : i.val < 24 ∨ NoPELayout.workStart (nl L) ≤ i.val ∨ i = SampleSlots.bit (sl L)) :
    issued L w v i = v i := by
  have h0 : 32 ≤ NoPELayout.digitalStart (nl L) := Initialization.constant_large _
  have hd := (nl L).digital_ge
  have ha := (nl L).analog_ge
  have ha0 : NoPELayout.digitalStart (nl L) ≤ NoPELayout.analogStart (nl L) := by
    unfold NoPELayout.analogStart NoPELayout.shadowStart; omega
  have hpc (q : Fin 15) : 24 ≤ (pc L q).val ∧ (pc L q).val < NoPELayout.digitalStart (nl L) :=
    ReadySlots.control_range (PrepareSlots.rl (pl L)) _
  have hbit : (SampleSlots.bit (sl L)).val = NoPELayout.analogStart (nl L) + 24 := rfl
  have hwork : NoPELayout.workStart (nl L) = NoPELayout.analogStart (nl L) + (nl L).analogCount := rfl
  have hv1 : (req L).val = NoPELayout.digitalStart (nl L)+2 := rfl
  have hv2 : (ret L).val = NoPELayout.digitalStart (nl L)+1 := rfl
  have hv3 : (x L).val = NoPELayout.analogStart (nl L)+10 := rfl
  have hv4 : (y L).val = NoPELayout.analogStart (nl L)+11 := rfl
  have hshadow : NoPELayout.digitalStart (nl L) + (nl L).digitalCount ≤ NoPELayout.analogStart (nl L) := by
    simp [NoPELayout.analogStart,NoPELayout.shadowStart]
  have hq := hpc ratioPC
  have hs := hpc 5
  apply issued_frame <;> intro h <;> have hij := congrArg Fin.val h <;>
    rcases hi with lo | high | bit <;> omega

theorem issued_state {p : ℕ} (L : Layout p) (w : List F4ReciprocalBitStream.Glyph) (v : Vec p)
    (hv : PrepareData.State (pl L) ratioPC v) (hB : 0 ≤ v (obsB L)) :
    PrepareData.State (pl L) 5 (issued L w v) := by
  have hc := ratioTarget_control L 5 v hv.control
  have ctrl : PrepareData.Control (pl L) (issued L w v) 5 := by
    intro i hi
    have hr : i ≠ req L := by rintro rfl; exact PrepareData.digital_not_control (pl L) _ hi
    have ht : i ≠ ret L := by rintro rfl; exact PrepareData.digital_not_control (pl L) _ hi
    simpa only [issued, if_neg hr,if_neg ht] using hc i hi
  have low (i : Fin p) (hi : i.val < 24) := frame_regions L w v i (Or.inl hi)
  refine ⟨?_,⟨?_,?_⟩,?_,?_,?_,ctrl,?_⟩
  · intro i
    by_cases hctrl : PrepareSource.InControl (pl L) i
    · rw [ctrl _ hctrl]; split <;> norm_num
    have hq : i ≠ pc L ratioPC := fun e => hctrl (e ▸ PrepareSource.pc_control (pl L) ratioPC)
    have hs : i ≠ pc L 5 := fun e => hctrl (e ▸ PrepareSource.pc_control (pl L) 5)
    have encodeBox (ds : List F4ReciprocalBitStream.Glyph) : -1 ≤ Stack.encode ds ∧ Stack.encode ds ≤ 1 := by
      have hb := Stack.encode_bounds ds
      have hc := Stack.cap_lt_half 4
      constructor <;> linarith
    simp only [issued, ratioTarget, pcWeight, if_neg hq, if_neg hs, sub_self, Rat.cast_zero, add_zero]
    split_ifs
    · exact encodeBox _
    · exact encodeBox _
    · exact DivisionConsumer.init_box L v hv.box hv.carrier ⟨hB,(hv.box _).2⟩ i
  · intro i hi; rw [low i (by omega)]; exact hv.initialized.1 _ hi
  · rw [low _ (by change 6 < 24; decide), low _ (by change 0 < 24; decide)]; exact hv.initialized.2
  · rw [low _ (by change 0 < 24; decide)]; exact hv.carrier
  · intro j hj; rw [low _ (by change j.val < 24; omega)]; exact hv.idle j hj
  · intro i hi; rw [frame_regions L w v i (.inr (.inl hi))]; exact hv.clean i hi
  · rw [frame_regions L w v _ (.inr (.inr rfl))]; exact hv.bit

end IssueRow
end Coconut.F1ReturnToNextRequest

namespace Coconut.F1ReturnToNextRequest.IssueRow

open ReturnSlots DivisionConsumer F4ReturnInitPC

def lengthWeights {p : ℕ} (L : Layout p) : Fin p → ℚ := fun i =>
  weight L (twoWord p) i + pcWeight L 5 i

/-- The two-gate length test uses its ReLUs for the EOS comparison. It
preserves the two arithmetic scratch cells on the issue step. -/
noncomputable def lengthIssued {p : ℕ} (L : Layout p) (v : Vec p) : Vec p := fun i =>
  if i = x L ∨ i = y L then v i else issued L (twoWord p) v i

private theorem scratch_ne_digital {p : ℕ} (L : Layout p) (i : Fin 6) (j : Fin (nl L).digitalCount) :
    slot L i ≠ NoPELayout.digital (nl L) j := (NoPELayout.digital_ne_analog _ _ _).symm

private theorem scratch_not_control {p : ℕ} (L : Layout p) (i : Fin 6) :
    ¬ PrepareSource.InControl (pl L) (slot L i) := PrepareData.analog_not_control (pl L) _

theorem lengthIssued_eq {p : ℕ} (L : Layout p) (v : Vec p)
    (hr : v (req L) = Stack.encode PrepareSlots.requestWord) (ht : v (ret L) = 0) :
    (fun i => v i + (lengthWeights L i : ℝ)) = lengthIssued L v := by
  funext i
  have orig := congrFun (issued_eq L (twoWord p) v hr ht) i
  simp only [lengthIssued]
  by_cases hs : i = x L ∨ i = y L
  · rcases hs with rfl | rfl <;>
      simp only [true_or,or_true,ite_true,eq_self,lengthWeights,weight,pcWeight,Rat.cast_add]
    all_goals
      have hq (j : Fin 6) (q : Fin 15) : slot L j ≠ pc L q :=
        fun e => scratch_not_control L j (e ▸ PrepareSource.pc_control (pl L) q)
      have hreq (j : Fin 6) : slot L j ≠ req L := scratch_ne_digital L j _
      have hret (j : Fin 6) : slot L j ≠ ret L := scratch_ne_digital L j _
      simp [hq, hreq, hret]
  · rw [if_neg hs, ← orig]
    have hx : i ≠ x L := fun e => hs (.inl e)
    have hy : i ≠ y L := fun e => hs (.inr e)
    simp only [ratioTarget,DivisionConsumer.initTarget, if_neg hx, if_neg hy, lengthWeights, Rat.cast_add]
    ring

theorem lengthIssued_ports {p : ℕ} (L : Layout p) (v : Vec p) :
    lengthIssued L v (req L) = Stack.encode (twoWord p) ∧
    lengthIssued L v (ret L) = Stack.encode PrepareSlots.returnWord := by
  have hne (j : Fin (nl L).digitalCount) (i : Fin 6) := (scratch_ne_digital L i j).symm
  have hr (j : Fin 6) : req L ≠ slot L j := hne _ j
  have ht (j : Fin 6) : ret L ≠ slot L j := hne _ j
  simpa only [lengthIssued, hr, ht, false_or, if_false] using issued_ports L (twoWord p) v

theorem lengthIssued_state {p : ℕ} (L : Layout p) (v : Vec p)
    (hv : PrepareData.State (pl L) ratioPC v) (hB : 0 ≤ v (obsB L)) :
    PrepareData.State (pl L) 5 (lengthIssued L v) := by
  let u := issued L (twoWord p) v
  have hu : PrepareData.State (pl L) 5 u := issued_state L _ v hv hB
  have same (i : Fin p) (hi : (i.val < 24 ∨ NoPELayout.workStart (nl L) ≤ i.val ∨ i = SampleSlots.bit (sl L))) :
      lengthIssued L v i = u i := by
    have hx : (x L).val = NoPELayout.analogStart (nl L)+10 := rfl
    have hy : (y L).val = NoPELayout.analogStart (nl L)+11 := rfl
    have hbit : (SampleSlots.bit (sl L)).val = NoPELayout.analogStart (nl L)+24 := rfl
    have hwork : NoPELayout.workStart (nl L) = NoPELayout.analogStart (nl L)+(nl L).analogCount := rfl
    have hd : 32 ≤ NoPELayout.digitalStart (nl L) := Initialization.constant_large _
    have ha := (nl L).analog_ge
    have hbase : NoPELayout.digitalStart (nl L) ≤ NoPELayout.analogStart (nl L) := by
      unfold NoPELayout.analogStart NoPELayout.shadowStart; omega
    have hn : ¬(i = x L ∨ i = y L) := by
      rintro (rfl|rfl) <;> rcases hi with small | large | he <;>
        omega
    exact if_neg hn
  have low (i : Fin p) (hi : i.val < 24) := same i (.inl hi)
  refine ⟨?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro i; unfold lengthIssued; split <;> first | exact hv.box i | exact hu.box i
  · intro i hi; rw [low i (by omega)]; exact hu.initialized.1 _ hi
  · rw [low _ (by change 6 < 24; decide), low _ (by change 0 < 24; decide)]; exact hu.initialized.2
  · rw [low _ (by change 0 < 24; decide)]; exact hu.carrier
  · intro j hj; rw [low _ (by change j.val < 24; omega)]; exact hu.idle j hj
  · intro i hi; rw [same _ (.inr (.inl hi))]; exact hu.clean i hi
  · intro i hi
    have hn : ¬(i = x L ∨ i = y L) := by
      rintro (rfl | rfl) <;> exact scratch_not_control L _ hi
    change (if _ then _ else _) = _
    rw [if_neg hn]; exact hu.control i hi
  · rw [same _ (.inr (.inr rfl))]; exact hu.bit

end Coconut.F1ReturnToNextRequest.IssueRow

namespace Coconut.F1ReturnToNextRequest

open ReturnSlots

private theorem originalGroups_save {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p)
    (hv : PrepareData.State (pl L) 5 v) :
    Groups.run (DispatchMergeCommit.groups L θ F4ReturnInitPC.ratioPC) v =
      PrepareSource.target (pl L) 1 v := by
  rw [DispatchMergeCompatible.state L θ F4ReturnInitPC.ratioPC 5 v hv (by decide),
    ReturnCompatible.state_off L θ v 5 hv (by decide)]
  exact SeedCompile.compiled_phase L.base θ v 1 hv

theorem patched_readerHeads_step {p t : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (gs : List (Groups.Group p 2))
    (s : FeedbackPrefix.State (BootSampleNetwork.withTail (sl L) eps K c heps gs) t)
    (hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0) :
    let after := Prefill.continueRun (BootSampleNetwork.withTail (sl L) eps K c heps gs) s 1
    after.caches.1 1 = after.caches.1 0 ∧ after.caches.2.1 1 = after.caches.2.1 0 := by
  dsimp only
  rw [SampleFeedback.continue_cache]
  refine ⟨BosProtocol.write_equal (nl L).base.reader.base eps K heps _ _ hh.1, ?_⟩
  change appendKV (s.caches.2.1 1) (bornKV (EosRead.head (nl L).base.reader true) _) =
    appendKV (s.caches.2.1 0) (bornKV (EosRead.head (nl L).base.reader false) _)
  rw [hh.2]
  rfl

/-- The PC10-corrected merged network executes its own SAVE at PC5. Its
inactive patch preserves all six source fields and both reader histories. -/
theorem length_pc5_to_pc6 {p t : ℕ} (L : Layout p) (eps K c θ : ℚ)
    (weight : Fin p → ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (LengthBranch.network L eps K c θ weight heps) t)
    (v : Vec p) (hv : PrepareData.State (pl L) 5 v)
    (hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0)
    {a : ℝ} (ha : 0 < a) (hidden : s.hidden = a • pair v) :
    let bs := LengthBranch.network L eps K c θ weight heps
    let after := Prefill.continueRun bs s 1
    let w := PrepareSource.target (pl L) 1 v
    let read := F4PaperLayoutTransport.normalized L
    PrepareData.State (pl L) 6 w ∧
      (after.caches.1 1 = after.caches.1 0 ∧ after.caches.2.1 1 = after.caches.2.1 0) ∧
      (∃ b : ℝ, 0 < b ∧ after.hidden = b • pair w ∧ after.hidden (.inl (DivisionConsumer.h L)) = b) ∧
      (∀ i : Fin 6, read after.hidden (PrepareSlots.shadow (pl L) i) =
        read s.hidden (PrepareSlots.caller (pl L) i)) ∧
      read after.hidden (PrepareSlots.shadow (pl L) 2) = v (NoPELayout.dreq (nl L)) ∧
      read after.hidden (PositivePrepCompile.magnitudeSource L.base) = v (PositivePrepCompile.magnitudeSource L.base) ∧
      read after.hidden (PositivePrepCompile.seedSource L.base) = v (PositivePrepCompile.seedSource L.base) ∧
      read after.hidden (PositivePrepCompile.positiveFlag L.base) = v (PositivePrepCompile.positiveFlag L.base) ∧
      ∀ (layer : Fin bs.length) (head : Fin 2) (j : Fin t),
        CausalNetwork.cacheAt bs after.caches layer head (j.castAdd 1) =
          CausalNetwork.cacheAt bs s.caches layer head j := by
  intro bs after w read
  let gs := LengthBranch.groups L θ weight
  have hpc : v (F4ReturnInitPC.pc L F4ReturnInitPC.ratioPC) = 0 := by
    exact (PrepareData.control_pc (pl L) v 5 hv.control F4ReturnInitPC.ratioPC).trans
      (if_neg (by decide))
  have hoff := LengthBranch.logical_off L θ weight v hv.box hv.carrier hpc
  have hw : PrepareData.State (pl L) 6 w := PrepareData.target_state (pl L) 1 v hv
  obtain ⟨b,hb,he⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK gs s.caches hh v
    hv.initialized (hv.idle 9 (by decide)) ha
  have hrun : Groups.run gs v = w := hoff.trans (originalGroups_save L θ v hv)
  have hout : after.hidden = b • pair w := by
    rw [SampleFeedback.continue_hidden]
    change (CausalNetwork.pass bs s.caches s.hidden).1 = _
    rw [hidden]
    exact he.trans (congrArg (fun z => b • pair z) hrun)
  have readIn (i : Fin p) : read s.hidden i = v i :=
    RepeatCallerHandoff.coordinate_ratio (DivisionConsumer.h L) i v ha hv.carrier _ hidden
  have readOut (i : Fin p) : read after.hidden i = w i :=
    RepeatCallerHandoff.coordinate_ratio (DivisionConsumer.h L) i w hb hw.carrier _ hout
  have car : after.hidden (.inl (DivisionConsumer.h L)) = b := by
    rw [hout]
    change b * w (DivisionConsumer.h L) = b
    rw [show w (DivisionConsumer.h L) = 1 from hw.carrier, mul_one]
  have saved (i : Fin 6) :
      read after.hidden (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.caller (pl L) i) := by
    rw [readOut]
    simp only [w, PrepareData.target_shadow, if_true]
  refine ⟨hw, patched_readerHeads_step L eps K c heps gs s hh, ⟨b,hb,hout,car⟩,
    fun i => (saved i).trans (readIn _).symm, saved 2, ?_, ?_, ?_, ?_⟩
  · rw [readOut]
    simp [w,PositivePrepCompile.magnitudeSource,PrepareData.target_analog]
  · rw [readOut]
    simp [w,PositivePrepCompile.seedSource,PrepareData.target_analog]
  · rw [readOut]
    simp [w,PositivePrepCompile.positiveFlag,PrepareData.target_analog]
  · intro layer head j
    exact SampleFeedback.old_frozen bs s 1 layer head j


private theorem prep_saved_norm {p : ℕ} (L : Layout p) (v : Vec p) :
    WaitNorm.saved (SeedSlots.rl L.base) (PrepareSource.target (pl L) 2 v) =
      WaitNorm.saved (SeedSlots.rl L.base) v := by
  unfold WaitNorm.saved
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ReadySlots.Shadow (SeedSlots.rl L.base) i
  · have hr := hi
    change NoPELayout.shadowStart (nl L) ≤ i.val ∧ i.val < NoPELayout.analogStart (nl L) at hr
    rw [NoPELayout.analogStart, (pl L).shadows] at hr
    let j : Fin 6 := ⟨i.val - NoPELayout.shadowStart (nl L), by omega⟩
    have hj : PrepareSlots.shadow (pl L) j = i := by
      apply Fin.ext
      change NoPELayout.shadowStart (nl L) + (i.val - NoPELayout.shadowStart (nl L)) = i.val
      omega
    have kept : PrepareSource.target (pl L) 2 v i = v i := by
      rw [← hj, PrepareData.target_shadow]; rfl
    simp [hi,kept]
  · simp [hi]

private theorem legacy_prep_no_positive_record {p : ℕ} (L : Layout p) (eps θ : ℚ)
    (heps : 0 < eps) (v : Vec p) (hv : PrepareData.State (pl L) 6 v)
    (prec : ℕ) (ℓ : ℚ) (A B : ℕ) :
    ¬ PositiveQueryCalibration.PrepRecord L.base eps θ prec ℓ A B
      (PrepareSource.target (pl L) 2 v) := by
  intro record
  let z := PrepareSource.target (pl L) 2 v
  let m := SeedCounter.rounds p prec
  let K := SeedBudget.gain L.base θ eps
  have hp : 4 ≤ p := by have := (nl L).base.reader.room; omega
  have hα := CaptureCoefficients.alpha L.base θ eps heps m
  have hα0 : 0 ≤ ((CaptureEntry.coeff L.base eps K θ m).1 : ℝ) :=
    (by positivity : (0 : ℝ) ≤ 1 / p).trans hα.1
  have same : CaptureCoefficients.H L.base eps K θ m z =
      CaptureCoefficients.H L.base eps K θ m v := by
    unfold CaptureCoefficients.H
    rw [show WaitNorm.saved (SeedSlots.rl L.base) z = WaitNorm.saved (SeedSlots.rl L.base) v
      from prep_saved_norm L v]
  have hH : CaptureCoefficients.H L.base eps K θ m z ∈ Set.Icc (1/(p : ℝ)) 2 :=
    ⟨CaptureCoefficients.H_lower L.base θ eps heps m z,
      same.trans_le (E5RequestToPositiveCapture.H_upper L.base eps θ heps prec v hv)⟩
  have hpositive := (PositiveQueryCalibration.prepareMagnitude_spec hp prec record.target
    ⟨hα0, hα.2⟩ hH A record.denominator record.lower record.under record.error).1.1
  have hzero : z (ReadySlots.qprep (SeedSlots.rl L.base)) = 0 :=
    (PrepareData.target_query (pl L) 2 v).trans (if_pos rfl)
  exact hpositive.ne (hzero.symm.trans record.stored)

/-- Extend the reached SAVE by the next physical feedback on the same network.
The request remains visible at PC11, where the old PREP rule writes zero
query magnitude and a unit seed. Its PC11 cannot carry a positive E.5 record. -/
theorem length_pc6_prep_boundary {p t : ℕ} (L : Layout p) (eps K c θ : ℚ)
    (weight : Fin p → ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (LengthBranch.network L eps K c θ weight heps) t)
    (v : Vec p) (hv : PrepareData.State (pl L) 5 v)
    (hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0)
    {a : ℝ} (ha : 0 < a) (hidden : s.hidden = a • pair v) :
    let bs := LengthBranch.network L eps K c θ weight heps
    let pc6 := Prefill.continueRun bs s 1
    let pc11 := Prefill.continueRun bs pc6 1
    let w := PrepareSource.target (pl L) 1 v
    let z := PrepareSource.target (pl L) 2 w
    let read (i : Fin p) := pc11.hidden (.inl i) / pc11.hidden (.inl (DivisionConsumer.h L))
    PrepareData.State (pl L) 11 z ∧
      (∃ d : ℝ, 0 < d ∧ pc11.hidden = d • pair z) ∧
      read (F4ReturnInitPC.pc L 11) = 1 ∧
      read (ReadySlots.qprep (SeedSlots.rl L.base)) = 0 ∧
      read (ReadySlots.seedprep (SeedSlots.rl L.base)) = 1 ∧
      read (PrepareSlots.shadow (pl L) 2) = v (NoPELayout.dreq (nl L)) ∧
      (∀ prec ℓ A B, ¬ PositiveQueryCalibration.PrepRecord L.base eps θ prec ℓ A B z) ∧
      ∀ (layer : Fin bs.length) (head : Fin 2) (j : Fin (t+1)),
        CausalNetwork.cacheAt bs pc11.caches layer head (j.castAdd 1) =
          CausalNetwork.cacheAt bs pc6.caches layer head j := by
  intro bs pc6 pc11 w z read
  obtain ⟨hw,hheads,⟨b,hb,hafter,_⟩,_,_,_,_,_,_⟩ :=
    length_pc5_to_pc6 L eps K c θ weight heps hK s v hv hh ha hidden
  have hw' : PrepareData.State (pl L) 6 w := hw
  have hpc : w (F4ReturnInitPC.pc L F4ReturnInitPC.ratioPC) = 0 :=
    (PrepareData.control_pc (pl L) w 6 hw'.control F4ReturnInitPC.ratioPC).trans (if_neg (by decide))
  let gs := LengthBranch.groups L θ weight
  have hgroups : Groups.run gs w = z := by
    rw [LengthBranch.logical_off L θ weight w hw'.box hw'.carrier hpc,
      DispatchMergeCompatible.state L θ F4ReturnInitPC.ratioPC 6 w hw' (by decide),
      ReturnCompatible.state_off L θ w 6 hw' (by decide)]
    exact SeedCompile.compiled_phase L.base θ w 2 hw'
  obtain ⟨d,hd,he⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK gs pc6.caches hheads w
    hw'.initialized (hw'.idle 9 (by decide)) hb
  have hz : pc11.hidden = d • pair z := by
    rw [SampleFeedback.continue_hidden]
    change (CausalNetwork.pass bs pc6.caches pc6.hidden).1 = _
    rw [show pc6.hidden = b • pair w from hafter]
    exact he.trans (congrArg (fun u => d • pair u) hgroups)
  have state : PrepareData.State (pl L) 11 z := PrepareData.target_state (pl L) 2 w hw'
  have out (i : Fin p) : read i = z i :=
    RepeatCallerHandoff.coordinate_ratio (DivisionConsumer.h L) i z hd state.carrier _ hz
  refine ⟨state, ⟨d,hd,hz⟩, (out _).trans ?_, (out _).trans ?_, (out _).trans ?_,
    (out _).trans ?_, legacy_prep_no_positive_record L eps θ heps w hw', ?_⟩
  · exact (PrepareData.control_pc (pl L) z 11 state.control 11).trans (if_pos rfl)
  · exact (PrepareData.target_query (pl L) 2 w).trans (if_pos rfl)
  · simpa only [z, PrepareData.target_seed, if_pos rfl, if_true] using hw'.carrier
  · change PrepareSource.target (pl L) 2 w (PrepareSlots.shadow (pl L) 2) =
      v (PrepareSlots.caller (pl L) 2)
    simp only [w, PrepareData.target_shadow, Fin.reduceEq, if_false, if_true]
  · intro layer head j
    exact SampleFeedback.old_frozen bs pc6 1 layer head j


end Coconut.F1ReturnToNextRequest

namespace Coconut.F1ReturnToNextRequest.IssueRow

open ReturnSlots DivisionConsumer F4ReturnInitPC
open F4PaperLayoutTransport (normalized)

set_option maxHeartbeats 1600000
attribute [local irreducible] DispatchMergeNetwork.network

private theorem length_dispatch_empty {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
    let bs := DispatchMergeNetwork.network L eps K c (23/100) ratioPC heps
    let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
    let s := Prefill.continueRun bs (Prefill.prefill bs seed prompt) (DispatchMergeReadEntry.steps p+3)
    normalized L s.hidden (ret L) = 0 := by
  intro K bs prompt s
  obtain ⟨_,b,_,v,_,hb,_,_,_,_,hout,_,hpop,_,_,_,hcar,_,_,_⟩ :=
    DispatchMergeDispatchExecution.raw_dispatch L eps c ratioPC heps hc hn seed bits
  let r := DispatchMergeReturnResult.after L eps K c ratioPC heps seed bits 2
  have hrun : (Prefill.continueRun bs r 1).hidden = s.hidden :=
    FeedbackComposition.observe_eq bs (fun _ s => s.hidden) (by omega) _ _
      (FeedbackComposition.continue_add bs (Prefill.prefill bs seed prompt) (DispatchMergeReadEntry.steps p+2) 1)
  change (Prefill.continueRun bs r 1).hidden = b • pair v at hout
  rw [← hrun,hout,F4PaperLayoutTransport.normalized_pair L v hb.1 hcar]
  exact hpop

/-- The fixed length dispatcher, with no input-bit or length parameter in its weights. -/
def lengthMachine {p : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps) :=
  LengthBranch.network L eps (DispatchMergeBudget.gain L (23/100) eps ratioPC) c (23/100)
    (lengthWeights L) heps

noncomputable def lengthEntry {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool) :=
  LengthBranch.rawState L eps c (lengthWeights L) heps seed bits (DispatchMergeReadEntry.steps p+3)

private theorem reachedStage {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let bs := lengthMachine L eps c heps
    let s := lengthEntry L eps c heps seed bits
    let issued := Prefill.continueRun bs s 1
    (s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0) ∧
    ∃ a b : ℝ, ∃ v : Vec p, 0<a ∧ 0<b ∧ s.hidden = a • pair v ∧
      PrepareData.State (pl L) ratioPC v ∧
      v (F4SameRunHornerInit.fingerprintPort L) = BosRead.fingerprint (n+1) ∧
      v (req L) = Stack.encode PrepareSlots.requestWord ∧ v (ret L) = 0 ∧
      0 ≤ v (obsB L) ∧
      issued.hidden = b • pair (fun i => v i + (lengthWeights L i : ℝ) * (if n=2 then 1 else 0)) := by
  intro bs s issued
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let old := DispatchMergeNetwork.network L eps K c θ ratioPC heps
  let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
  let k := DispatchMergeReadEntry.steps p+3
  let base := Prefill.continueRun old (Prefill.prefill old seed prompt) k
  let src := F4ReturnInitPC.rawState L eps c 5 heps seed bits k
  obtain ⟨heads,a,b,v,ha,hb,hv,hpc,hU,hreq,hout⟩ :=
    LengthBranch.raw_activation L eps c (lengthWeights L) heps hc hn seed bits
  have hrep : s.hidden = a • pair v := hv
  obtain ⟨h₁,_,_⟩ := LengthBranch.raw_prefix L eps c (lengthWeights L) heps hc hn seed bits k le_rfl
  obtain ⟨h₂,_,_⟩ := F4ReturnInitPC.raw_prefix L eps c 5 heps hc hn seed bits k le_rfl
  change base.hidden = s.hidden at h₁
  change base.hidden = src.hidden at h₂
  have hret : v (ret L) = 0 := by
    have pop : normalized L base.hidden (ret L) = 0 := length_dispatch_empty L eps c heps hc hn seed bits
    rw [h₁,hrep,F4PaperLayoutTransport.normalized_pair L v ha hpc.carrier] at pop
    exact pop
  obtain ⟨_,d,w,hd,hs,hw,_,_,_,_,_,hB⟩ := F4ReturnInitPC.raw_ratio_entry L eps c 5 heps hc hn seed bits
  change src.hidden = d • pair w at hs
  have hread : v (obsB L) = w (obsB L) := by
    have same : normalized L s.hidden (obsB L) = normalized L src.hidden (obsB L) :=
      congrArg (fun u => normalized L u (obsB L)) (h₁.symm.trans h₂)
    rw [hrep,hs,F4PaperLayoutTransport.normalized_pair L v ha hpc.carrier,
      F4PaperLayoutTransport.normalized_pair L w hd hw.carrier] at same
    exact same
  have hbase := (paperReading_bounds L eps c 5 heps hc hn seed bits).1
  rw [F4PaperLayoutTransport.paperReading_transport] at hbase
  have hBnonneg : 0 ≤ v (obsB L) := by
    rw [hread,hB]
    exact le_trans (by unfold F4ClippedRatio.dyadic; positivity) hbase
  exact ⟨heads,a,b,v,ha,hb,hrep,hpc,hU,hreq,hret,hBnonneg,hout⟩

private theorem stepsInvariant {p H d r t : ℕ} (bs : CausalNetwork.Network p H d r)
    (P : ∀ j, FeedbackPrefix.State bs j → Prop) (s : FeedbackPrefix.State bs t)
    (base : P t s) (step : ∀ j (u : FeedbackPrefix.State bs j), P j u →
      P (j+1) (Prefill.continueRun bs u 1)) (k : ℕ) : P (t+k) (Prefill.continueRun bs s k) := by
  induction k with
  | zero => exact base
  | succ j ih => exact step _ _ ih

attribute [local irreducible] lengthEntry Prefill.continueRun

/-- Every input of length at least three remains at PC10 for every
subsequent feedback pass of this length-two specialized caller. -/
theorem rawLongRemains {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 3 ≤ n) (seed : Phys p) (bits : Fin n → Bool)
    (k : ℕ) :
    let bs := lengthMachine L eps c heps
    let entry := lengthEntry L eps c heps seed bits
    let out := Prefill.continueRun bs entry k
    normalized L out.hidden (pc L ratioPC) = 1 ∧
    normalized L out.hidden (req L) = Stack.encode PrepareSlots.requestWord ∧
    ∀ (layer : Fin bs.length) (head : Fin 2) j,
      CausalNetwork.cacheAt bs out.caches layer head (Fin.castAdd k j) =
        CausalNetwork.cacheAt bs entry.caches layer head j := by
  intro bs entry out
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  have hK := DispatchMergeBudget.gain_pos L θ eps ratioPC heps
  obtain ⟨hh,a,_,v,ha,_,he,hv,hU,hreq,_,_,_⟩ :=
    reachedStage L eps c heps hc (by omega) seed bits
  let invariant (j : ℕ) (s : FeedbackPrefix.State bs j) :=
    (s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0) ∧
      ∃ d : ℝ, 0 < d ∧ s.hidden = d • pair v
  have init : invariant _ entry := ⟨hh,a,ha,he⟩
  have step (j : ℕ) (prev : FeedbackPrefix.State bs j) (hprev : invariant j prev) :
      invariant (j+1) (Prefill.continueRun bs prev 1) := by
    obtain ⟨hheads,d,hd,hrep⟩ := hprev
    obtain ⟨b,hb,hout⟩ := LengthBranch.physical_on L eps K c θ (lengthWeights L)
      heps hK (by omega : 2 ≤ n) prev hheads v hv hU hd hrep
    have hne : n ≠ 2 := by omega
    have same : (fun i => v i + (lengthWeights L i : ℝ) * (if n = 2 then 1 else 0)) = v := by
      funext i
      rw [if_neg hne,mul_zero,add_zero]
    have hnxt : (Prefill.continueRun bs prev 1).hidden = b • pair v :=
      hout.trans (congrArg (fun x => b • pair x) same)
    exact ⟨patched_readerHeads_step L eps K c heps (LengthBranch.groups L θ (lengthWeights L))
      prev hheads,b,hb,hnxt⟩
  obtain ⟨_,d,hd,hout⟩ := stepsInvariant bs invariant entry init step k
  change out.hidden = d • pair v at hout
  rw [hout,F4PaperLayoutTransport.normalized_pair L v hd hv.carrier]
  refine ⟨?_,hreq,fun layer head j => SampleFeedback.old_frozen bs entry k layer head j⟩
  exact (PrepareData.control_pc (pl L) v ratioPC hv.control ratioPC).trans (if_pos rfl)

/-- All two-bit prompts run from raw input to the same fixed caller's SAVE
and old PREP. The six saved values come from that run's own PC5 inputs. -/
theorem rawTwoSavedAndPrep {p : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (bits : Fin 2 → Bool) :
    let bs := lengthMachine L eps c heps
    let entry := lengthEntry L eps c heps seed bits
    let issue := Prefill.continueRun bs entry 1
    let save := Prefill.continueRun bs issue 1
    let prep := Prefill.continueRun bs save 1
    let read := normalized L
    read issue.hidden (pc L 5) = 1 ∧ read issue.hidden (req L) = Stack.encode (twoWord p) ∧
    read issue.hidden (ret L) = Stack.encode PrepareSlots.returnWord ∧
    read save.hidden (pc L 6) = 1 ∧
    (∀ j : Fin 6, read save.hidden (PrepareSlots.shadow (pl L) j) =
      read issue.hidden (PrepareSlots.caller (pl L) j)) ∧
    read save.hidden (PrepareSlots.shadow (pl L) 2) = Stack.encode (twoWord p) ∧
    read save.hidden (PrepareSlots.shadow (pl L) 1) = Stack.encode PrepareSlots.returnWord ∧
    readRequest (twoWord p) = some ⟨1,4,DecodePrecisionSchedule.queryBits p 2,[]⟩ ∧
    read prep.hidden (pc L 11) = 1 ∧
    read prep.hidden (ReadySlots.qprep (SeedSlots.rl L.base)) = 0 ∧
    read prep.hidden (ReadySlots.seedprep (SeedSlots.rl L.base)) = 1 ∧
    read prep.hidden (PrepareSlots.shadow (pl L) 2) = Stack.encode (twoWord p) ∧
    (∃ d : ℝ, ∃ z : Vec p, 0 < d ∧ prep.hidden = d • pair z ∧
      PrepareData.State (pl L) 11 z ∧
      ∀ A B, ¬ PositiveQueryCalibration.PrepRecord L.base eps (23/100)
        (DecodePrecisionSchedule.queryBits p 2) (1/16) A B z) ∧
    (∀ (layer : Fin bs.length) (head : Fin 2) j,
      CausalNetwork.cacheAt bs save.caches layer head (Fin.castAdd 1 j) =
        CausalNetwork.cacheAt bs issue.caches layer head j) ∧
    (∀ (layer : Fin bs.length) (head : Fin 2) j,
      CausalNetwork.cacheAt bs prep.caches layer head (Fin.castAdd 1 j) =
        CausalNetwork.cacheAt bs save.caches layer head j) := by
  intro bs entry issue save prep read
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  have hK := DispatchMergeBudget.gain_pos L θ eps ratioPC heps
  obtain ⟨hhead,_,b,v,_,hb,_,hv,_,hreq,hret,hB,ho⟩ :=
    reachedStage L eps c heps hc (by decide : 2 ≤ 2) seed bits
  let u := lengthIssued L v
  have h5 : PrepareData.State (pl L) 5 u := lengthIssued_state L v hv hB
  have hrep : issue.hidden = b • pair u := by
    change issue.hidden = b • pair (fun i => v i + (lengthWeights L i : ℝ) *
      (if (2:ℕ)=2 then 1 else 0)) at ho
    have same : (fun i => v i + (lengthWeights L i : ℝ) * (if (2:ℕ)=2 then 1 else 0)) = u := by
      simpa only [ite_true, mul_one] using lengthIssued_eq L v hreq hret
    exact ho.trans (congrArg (fun x => b • pair x) same)
  have hheads := patched_readerHeads_step L eps K c heps
    (LengthBranch.groups L θ (lengthWeights L)) entry hhead
  obtain ⟨h6,_,⟨f,hf,hs,_⟩,hshadow,hq6,_,_,_,hkv6⟩ :=
    length_pc5_to_pc6 L eps K c θ (lengthWeights L) heps hK issue u h5 hheads hb hrep
  obtain ⟨h11,⟨d,hd,hz⟩,hpc11,hq11,hseed,hshadow11,hnorec,hkv11⟩ :=
    length_pc6_prep_boundary L eps K c θ (lengthWeights L) heps hK issue u h5 hheads hb hrep
  let w := PrepareSource.target (pl L) 1 u
  let z := PrepareSource.target (pl L) 2 w
  have hread5 (i : Fin p) : read issue.hidden i = u i := by
    exact RepeatCallerHandoff.coordinate_ratio (h L) i u hb h5.carrier _ hrep
  have hread6 : read save.hidden (pc L 6) = 1 :=
    (RepeatCallerHandoff.coordinate_ratio (h L) _ w hf h6.carrier _ hs).trans
      ((PrepareData.control_pc (pl L) w 6 h6.control 6).trans (if_pos rfl))
  have ports := lengthIssued_ports L v
  have hret6 : read save.hidden (PrepareSlots.shadow (pl L) 1) = Stack.encode PrepareSlots.returnWord :=
    (hshadow 1).trans ((hread5 (ret L)).trans ports.2)
  refine ⟨(hread5 _).trans ((PrepareData.control_pc (pl L) u 5 h5.control 5).trans (if_pos rfl)),
    (hread5 _).trans ports.1, (hread5 _).trans ports.2,hread6,hshadow,
    hq6.trans ports.1,hret6,(twoWord_spec p).2,hpc11,hq11,hseed,
    hshadow11.trans ports.1,⟨d,z,hd,hz,h11,fun A B => hnorec _ _ A B⟩,hkv6,hkv11⟩

end Coconut.F1ReturnToNextRequest.IssueRow

namespace Coconut.F1ReturnToNextRequest.LengthBranch

open ReturnSlots DivisionConsumer
open F4ReturnInitPC (ratioPC)
open F4PaperLayoutTransport (normalized)
open DecodePrecisionSchedule (queryBits precision)

/-- The two actual attention outputs in our network, including the current
position and the reader heads' own histories. -/
noncomputable def rawRead {p n : ℕ} (L : Layout p) (eps c : ℚ) (weight : Fin p → ℚ)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) : Phys p :=
  let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
  let s := rawState L eps c weight heps seed bits (DispatchMergeReadEntry.steps p)
  F4ReturnInitPC.Reference.tailInput (sl L) eps K c heps (groups L (23/100) weight) s.caches s.hidden

theorem rawRead_eq {p n : ℕ} (L : Layout p) (eps c : ℚ) (weight : Fin p → ℚ)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p)
    (bits : Fin n → Bool) :
    let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
    rawRead L eps c weight heps seed bits = DispatchMergeNetwork.result L eps K c (23/100) ratioPC heps
      (DispatchMergeReadEntry.terminal L eps K c ratioPC heps seed bits) := by
  intro K
  let k := DispatchMergeReadEntry.steps p
  let s := DispatchMergeReadEntry.terminal L eps K c ratioPC heps seed bits
  let t := rawState L eps c weight heps seed bits k
  obtain ⟨h,h1,h2⟩ := raw_prefix L eps c weight heps hc hn seed bits k (by omega)
  have eq0 : s.hidden = t.hidden := h
  have eq1 : s.caches.1 = t.caches.1 := h1
  have eq2 : s.caches.2.1 = t.caches.2.1 := h2
  let reader := BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps
  let readout := ReaderPadding.initial (r := 2) (nl L).base eps K c heps
  change (AttentionBlock.step readout t.caches.2.1 (AttentionBlock.step reader t.caches.1 t.hidden).1).1 =
    (AttentionBlock.step readout s.caches.2.1 (AttentionBlock.step reader s.caches.1 s.hidden).1).1
  rw [←eq0,←eq1,←eq2]

attribute [local irreducible] DispatchMergeNetwork.network
set_option maxHeartbeats 1200000

/-- Run the normalized ratio and signed-add programs on the very row
returned by this length-sensitive network. The conclusion also supplies the
next signed coefficient word from the same generated position records. -/
theorem rawReturn_program {p n : ℕ} (L : Layout p) (slots : F4SquareProductGates.RoundLayout p)
    (eps c : ℚ) (weight : Fin p → ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (bits : Fin (n+2) → Bool) :
    let N := n+2
    let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
    let ret := rawState L eps c weight heps seed bits (DispatchMergeReadEntry.steps p+2)
    let v := normalized L ret.hidden
    let read := rawRead L eps c weight heps seed bits
    let records := GeneratedLoaderMomentRecords.records p eps K (n+1)
    let t := queryBits p N
    let anchor := CaptureAnchorPrecision.anchorBits p (DispatchMergeAnchor.prefixLength p N)
    let digits := SingleRunMomentLoader.naturalFrameDigits
    v (obsA L) = normalized L read (DispatchMergeMarkers.reg L 15) ∧
      v (obsB L) = normalized L read (DispatchMergeMarkers.reg L 16) ∧
      ∃ z, F4RealRatioLoop.run L slots (digits N) (digits anchor) (digits t) ⟨[],[],[]⟩ v = some z ∧
        z (slots 4) ∈ Set.Icc 0 1 ∧
        |z (slots 4) - OffGridReferenceCapture.referenceMoment p eps K bits 0| < precision t ∧
        (consumeFirst p records (z (slots 4))).acc =
            ComputedMomentAccumulator.acc p records (fun _ => z (slots 4)) 1 ∧
        |(consumeFirst p records (z (slots 4))).acc| ≤ 1/4 ∧
        readCoefficient (coefficientFrame records (consumeFirst p records (z (slots 4))).round) =
          some (ComputedMomentAccumulator.computedCoeff records 1,[]) := by
  intro N K ret v read records t anchor digits
  let q := ratioPC
  let old := DispatchMergeReturnResult.after L eps K c q heps seed bits 2
  let output := DispatchMergeNetwork.result L eps K c (23/100) q heps
    (DispatchMergeReadEntry.terminal L eps K c q heps seed bits)
  have hn : 2 ≤ N := by dsimp [N]; omega
  have eqh : old.hidden = ret.hidden :=
    (raw_prefix L eps c weight heps hc hn seed bits (DispatchMergeReadEntry.steps p+2) (by omega)).1
  have eqr : read = output := rawRead_eq L eps c weight heps hc hn seed bits
  obtain ⟨a,u,ha,_,_,_,hu,huBox,_,huCar,_⟩ :=
    DispatchMergeDispatchEntry.raw_domain L eps c q heps hc hn seed bits
  change old.hidden = a • pair u at hu
  have same : v = u := by
    change normalized L ret.hidden = u
    rw [←eqh,hu,F4PaperLayoutTransport.normalized_pair L u ha.1 huCar]
  have saved := RepeatCallerHandoff.raw_return_provenance L eps c q heps hc hn seed bits
  change normalized L old.hidden (obsA L) = normalized L output (DispatchMergeMarkers.reg L 15) ∧
    normalized L old.hidden (obsB L) = normalized L output (DispatchMergeMarkers.reg L 16) at saved
  rw [eqh,← eqr] at saved
  have hA := saved.1
  have hB := saved.2
  change v (obsA L) = _ at hA
  change v (obsB L) = _ at hB
  have paperEq (i : Fin 17) :
      F4PaperLayoutTransport.paperReading L eps c 5 heps seed bits i =
        normalized L read (DispatchMergeMarkers.reg L i) := by
    rw [F4PaperLayoutTransport.paperReading_transport,
      F4ReturnInitPC.raw_read_eq L eps c 5 heps hc hn seed bits, eqr]
  obtain ⟨hanchor,hm,hbound⟩ := paperReading_bounds L eps c 5 heps hc hn seed bits
  rw [paperEq,← hB] at hanchor
  rw [paperEq,paperEq,←hA,←hB] at hm hbound
  have hA0 : 0 ≤ v (obsA L) := by
    rw [hA,eqr]; exact RepeatCallerHandoff.raw_read_nonneg L eps c q heps hc hn seed bits
  have hB0 : 0 ≤ v (obsB L) := le_trans (by unfold F4ClippedRatio.dyadic; positivity) hanchor
  have hbits (j : ℕ) : F4ReciprocalBitStream.valueLE (digits j).reverse = j := by
    change F4ReciprocalBitStream.valueLE j.bits.reverse.reverse = _
    rw [List.reverse_reverse]
    induction j using Nat.binaryRec' with
    | zero => simp [F4ReciprocalBitStream.valueLE]
    | bit b m h ih =>
      rw [Nat.bits_append_bit m b h,F4ReciprocalBitStream.valueLE,ih]
      cases b <;> simp [Nat.bit]
      omega
  have hbox : WaitClock.Box v := same.symm ▸ huBox
  have hunit : v (h L) = 1 := same.symm ▸ huCar
  have h := F4RealRatioLoop.run_spec L slots (digits N) (digits anchor) (digits t) ⟨[],[],[]⟩ v
  simp only [hbits] at h
  obtain ⟨z,hz,_,_,_,_,hy,_,err⟩ := h (by omega) hunit
    ⟨hA0,(hbox _).2⟩ ⟨hB0,(hbox _).2⟩ hanchor hbound
  rw [hm] at err
  have coeff := generated_firstTerm (n := n) (nl L).base.reader.base eps K heps
    (DispatchMergeBudget.reader_budget L (23/100) eps q heps) (z (slots 4)) hy
  refine ⟨hA,hB,z,hz,hy,?_,coeff.2.1,coeff.2.2.1,?_⟩
  · simpa only [F4ClippedRatio.dyadic, precision, zpow_neg, zpow_natCast, one_div] using err
  · rw [coeff.2.2.2.1]; simpa only [List.append_nil] using readCoefficient_frame records 1 []

end Coconut.F1ReturnToNextRequest.LengthBranch

namespace Coconut.F1ReturnToNextRequest.CounterTape

open F4ReciprocalBitStream (Glyph frame readRecord valueLE subtract)

private theorem value_pad (xs : List Bool) (w : ℕ) :
    valueLE (xs ++ List.replicate w false) = valueLE xs := by
  induction xs with
  | nil =>
    simp only [List.nil_append]
    induction w with
    | zero => rfl
    | succ w ih => simp [List.replicate_succ, valueLE, ih]
  | cons x xs ih => simp only [List.cons_append, valueLE, ih]

/-- The final borrow of the low-bit-first subtractor. High zeros put both
inputs on the same width even when ripple carry has extended the counter. -/
def borrow (next length : List Bool) : Bool :=
  let w := max next.length length.length
  (subtract (next ++ List.replicate (w-next.length) false)
    (length ++ List.replicate (w-length.length) false)).1

theorem borrow_iff (next length : List Bool) :
    borrow next length = true ↔ valueLE next < valueLE length := by
  let w := max next.length length.length
  have hnext : next.length ≤ w := le_max_left _ _
  have hlen : length.length ≤ w := le_max_right _ _
  have hw : (next ++ List.replicate (w-next.length) false).length =
      (length ++ List.replicate (w-length.length) false).length := by
    simp only [List.length_append, List.length_replicate]
    omega
  simpa only [borrow, w, value_pad] using
    F4ReciprocalBitStream.subtract_borrow_iff _ _ hw

structure Result where
  lengthTail : List Glyph
  roundTape : List Glyph
  request : Option (List Glyph)
  deriving DecidableEq, Repr

/-- Consume two C.5 records, replace the consumed round by its successor,
and prepend that same numerator to the parameter tape only on a borrow.
A parse failure is distinct from successful exit with an empty request. -/
def run (lengthTape roundTape parameters : List Glyph) : Option Result := do
  let len ← readRecord lengthTape
  let round ← readRecord roundTape
  let next := increment round.bitsLE
  let numerator := frame next.reverse
  return ⟨len.tail, numerator ++ round.tail,
    if borrow next len.bitsLE then some (numerator ++ parameters) else none⟩

/-- Connect the actual counter and length digits with the request semantics
for any round, preserving the unconsumed suffixes of both inputs. -/
theorem run_refines_advance (p : ℕ) (length round : List Bool)
    (lengthTail roundTail : List Glyph) :
    run (frame length.reverse ++ lengthTail) (frame round.reverse ++ roundTail)
      (parameterRecords p (valueLE length)) =
    some ⟨lengthTail, frame (increment round).reverse ++ roundTail,
      (advance p length round).map Prod.snd⟩ := by
  simp only [run, F4ReciprocalBitStream.readRecord_framed, List.reverse_reverse]
  by_cases h : valueLE (increment round) < valueLE length
  · have hb := (borrow_iff _ _).2 h
    simp [hb, advance, h, parameterRecords, requestWord, List.append_assoc]
  · have hb : borrow (increment round) length = false := by
      simpa [Bool.not_eq_true] using (mt (borrow_iff _ _).1 h)
    simp [hb, advance, h]

theorem run_issue (p : ℕ) (length round : List Bool) (lengthTail roundTail : List Glyph)
    (h : valueLE round + 1 < valueLE length) :
    let n := valueLE length
    let r := valueLE round + 1
    let info : ReadRequest := ⟨r, 3 + Nat.clog 2 n, DecodePrecisionSchedule.queryBits p n, []⟩
    ∃ word, run (frame length.reverse ++ lengthTail) (frame round.reverse ++ roundTail)
        (parameterRecords p n) =
      some ⟨lengthTail, frame (increment round).reverse ++ roundTail, some word⟩ ∧
      valueLE (increment round) = r ∧ readRequest word = some info ∧ 0 < info.magnitude ∧
      -(info.magnitude : ℝ) = ReferenceRawMoments.idealQuery n r := by
  intro n r info
  obtain ⟨_, word, hstep, _, hread, hpos, hquery⟩ := nextRequest_spec p length round h
  refine ⟨word, ?_, increment_value _, hread, hpos, hquery⟩
  rw [run_refines_advance, hstep]
  rfl

theorem run_exit_iff (p : ℕ) (length round : List Bool) (lengthTail roundTail : List Glyph)
    (legal : valueLE round < valueLE length) :
    run (frame length.reverse ++ lengthTail) (frame round.reverse ++ roundTail)
      (parameterRecords p (valueLE length)) =
      some ⟨lengthTail, frame (increment round).reverse ++ roundTail, none⟩ ↔
    valueLE round + 1 = valueLE length := by
  rw [run_refines_advance]
  simp only [Option.some.injEq, Result.mk.injEq, true_and, Option.map_eq_none_iff,
    advance_exit_iff]
  omega

end Coconut.F1ReturnToNextRequest.CounterTape

namespace Coconut.F1ReturnToNextRequest

open ReturnSlots (nl pl width)
open F4PaperLayoutTransport

private theorem accumulator_slot {p : ℕ} (D : Layout p) :
    let slot := omegaSlot D 22
    slot.val < width D ∧ ¬ PrepareSource.InControl (pl D) slot ∧
      24 ≤ slot.val ∧ ∀ k : Fin 6, slot ≠ PrepareSlots.caller (pl D) k := by
  intro slot
  have hs : slot.val = NoPELayout.analogStart (nl D) + 22 := rfl
  have hd : 32 ≤ NoPELayout.digitalStart (nl D) := Initialization.constant_large _
  have ha : NoPELayout.digitalStart (nl D) + 3 ≤ NoPELayout.analogStart (nl D) := by
    have := (nl D).digital_ge
    unfold NoPELayout.analogStart NoPELayout.shadowStart
    omega
  let i : Fin (nl D).analogCount := ⟨22, by have := (nl D).analog_ge; omega⟩
  refine ⟨(NoPELayout.analog_range (nl D) i).2, PrepareData.analog_not_control (pl D) i,
    by omega, ?_⟩
  intro k he
  have h := congrArg Fin.val he
  rw [hs, ReturnRows.caller_index] at h
  change NoPELayout.analogStart (PrepareSlots.nl (pl D)) + 22 = _ at h
  change NoPELayout.digitalStart (PrepareSlots.nl (pl D)) + 3 ≤
    NoPELayout.analogStart (PrepareSlots.nl (pl D)) at ha
  change 32 ≤ NoPELayout.digitalStart (PrepareSlots.nl (pl D)) at hd
  fin_cases k <;> norm_num at h <;> omega

private theorem returned_accumulator_zero {p : ℕ} (D : Layout p) (z : Vec p) :
    DispatchMergeReturnResult.returned D z (omegaSlot D 22) = 0 := by
  let i := omegaSlot D 22
  obtain ⟨hb,hctl,h24,hne⟩ := accumulator_slot D
  change ¬ PrepareSource.InControl (pl D) i at hctl
  change ∀ k : Fin 6, i ≠ PrepareSlots.caller (pl D) k at hne
  have hp : PrepareSlots.persistent (pl D) ⟨i.val,hb⟩ = i := Fin.ext rfl
  change DispatchMergeReturnResult.returned D z i = 0
  unfold DispatchMergeReturnResult.returned ReturnSource.target
  rw [dif_pos hb]
  simp only [ReturnSource.route, hp,
    if_neg (show ¬ (i.val = 0 ∨ i.val = 6) by change 24 ≤ i.val at h24; omega),
    if_neg hctl, Fin.reduceEq, if_false, hne,
    if_neg (show i.val ≠ 19 by change 24 ≤ i.val at h24; omega),
    if_neg (show i.val ≠ 20 by change 24 ≤ i.val at h24; omega)]

private theorem moved_hidden_eq {p H d r t : ℕ} (e : Equiv.Perm (Fin p))
    (bs : CausalNetwork.Network p H d r) (s : FeedbackPrefix.State bs t)
    (u : FeedbackPrefix.State (Physical.moveNetwork e bs) t)
    (h : u = Physical.moveState e bs s) : u.hidden = Physical.movePhys e s.hidden := by
  cases h
  rfl

set_option maxHeartbeats 500000 in
/-- The real RETURN clears the unlisted accumulator. DISPATCH, ratio INIT
and the paper layout permutation retain that zero through the first write. -/
theorem paper_accumulator_zero {p n : ℕ} (D : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    normalized D (paperState D eps c next heps seed bits (ratioStep p)).hidden (omegaSlot D 22) = 0 := by
  let q := F4ReturnInitPC.ratioPC
  let theta : ℚ := 23/100
  let K := DispatchMergeBudget.gain D theta eps q
  let net := DispatchMergeNetwork.network D eps K c theta q heps
  let prompt := fun j => BosProtocol.embed (nl D).base.reader.base (BootSampleInput.prompt bits j)
  let ret := DispatchMergeReturnResult.after D eps K c q heps seed bits 2
  let k := DispatchMergeReadEntry.steps p+3
  let st := F4ReturnInitPC.rawState D eps c next heps seed bits k
  let slot := omegaSlot D 22
  obtain ⟨hslot, hctl, _, hne⟩ := accumulator_slot D
  change ¬ PrepareSource.InControl (pl D) slot at hctl
  obtain ⟨_,d,z,_,_,_,_,_,_,hret,_,_,_,_⟩ :=
    DispatchMergeReturnResult.raw_return D eps c q heps hc hn seed bits
  have hret0 : ret.hidden (.inl slot) = 0 := by
    change ret.hidden = d • pair (DispatchMergeReturnResult.returned D z) at hret
    rw [hret]
    exact mul_eq_zero_of_right _ (returned_accumulator_zero D z)
  obtain ⟨a,b,v,w,ha,_,_,_,_,hv,hw,htr,_,_,_,_,_,_,_,_⟩ :=
    DispatchMergeDispatchExecution.raw_dispatch D eps c q heps hc hn seed bits
  change ret.hidden = a • pair v at hv
  change (Prefill.continueRun net ret 1).hidden = b • pair w at hw
  rw [hv] at hret0
  change a * v slot = 0 at hret0
  have hv0 := (mul_eq_zero.mp hret0).resolve_left ha.1.ne'
  have hw0 : w slot = 0 := by
    rw [htr, DispatchSource.target_keeps D 3 q v slot hslot (hne 1) hctl]
    exact hv0
  have hlegacy : (Prefill.continueRun net ret 1).hidden =
      (Prefill.continueRun net (Prefill.prefill net seed prompt) k).hidden :=
    FeedbackComposition.observe_eq net (fun _ s => s.hidden) (by omega) _ _
      (FeedbackComposition.continue_add net (Prefill.prefill net seed prompt)
        (DispatchMergeReadEntry.steps p+2) 1)
  have htrace := (F4ReturnInitPC.raw_prefix D eps c next heps hc hn seed bits k le_rfl).1
  have hstate : st.hidden = b • pair w := (hlegacy.trans htrace).symm.trans hw
  obtain ⟨u,e,r,hu,_,hr,_,_,_,hout,_,_,_,_,_,_,_,_,_⟩ :=
    F4ReturnInitPC.raw_first_init D eps c next heps hc hn seed bits
  change st.hidden = u • pair r at hr
  have hr0 : r slot = 0 := by
    have he := congrFun (hr.symm.trans hstate) (.inl slot)
    change u * r slot = b * w slot at he
    rw [hw0, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hu.ne'
  have hpc (j : Fin 15) : slot ≠ PrepareSlots.pc (pl D) j := by
    intro he
    apply hctl
    rw [he]
    exact PrepareSource.pc_control (pl D) j
  have hxy : slot ≠ DivisionConsumer.x D ∧ slot ≠ DivisionConsumer.y D := by
    change omegaSlot D 22 ≠ omegaSlot D 10 ∧ omegaSlot D 22 ≠ omegaSlot D 11
    simp [omegaSlot_eq]
  have hfix : permutation D slot = slot := by
    apply keeps_unmoved
    intro j hj he
    have h := (omegaSlot_eq D 22 j).mp he
    subst j
    exact (by decide : (22 : Fin 40) ∉ [6,10,11,12,13,14,15,17,18,19,20,21]) hj
  let post := F4ReturnInitPC.rawState D eps c next heps seed bits (ratioStep p)
  change post.hidden = e • pair (F4ReturnInitPC.ratioTarget D next r) at hout
  have hcoord : post.hidden (.inl slot) = 0 := by
    rw [hout]
    change e * F4ReturnInitPC.ratioTarget D next r slot = 0
    rw [F4ReturnInitPC.ratioTarget_frame D next r slot hxy.1 hxy.2 (hpc q) (hpc next), hr0, mul_zero]
  have hn : normalized D post.hidden slot = 0 := by
    change post.hidden (.inl slot) / _ = 0
    rw [hcoord,zero_div]
  have hs : (paperState D eps c next heps seed bits (ratioStep p)).hidden =
      Physical.movePhys (permutation D) post.hidden := moved_hidden_eq (permutation D)
      (Physical.ratioNetwork D eps c next heps) post
      (paperState D eps c next heps seed bits (ratioStep p))
      (feedback_transport D eps c next heps seed bits (ratioStep p))
  exact (congrArg (fun row => normalized D row slot) hs).trans
    ((normalized_move_fixed D post.hidden slot hfix).trans hn)

end Coconut.F1ReturnToNextRequest

namespace Coconut.F1ReturnToNextRequest.RuntimeF5

open F4PaperLayoutTransport (Layout omegaSlot omegaSlot_eq public_ne_omega)
open FiniteCircuit

private abbrev unit {p : ℕ} (D : Layout p) := DivisionConsumer.h D
private abbrev busy {p : ℕ} (D : Layout p) (q : Fin 15) := PrepareSlots.pc (ReturnSlots.pl D) q
private abbrev w {p : ℕ} (D : Layout p) (i : Fin 40) := omegaSlot D i

private theorem pc_omega {p : ℕ} (D : Layout p) (q : Fin 15) (j : Fin 40) :
    busy D q ≠ w D j := by
  intro h
  have hc := PrepareSource.pc_control (ReturnSlots.pl D) q
  rw [show PrepareSlots.pc (ReturnSlots.pl D) q = w D j from h] at hc
  exact PrepareData.analog_not_control (ReturnSlots.pl D) _ hc

private theorem pc_unit {p : ℕ} (D : Layout p) (q : Fin 15) : busy D q ≠ unit D := by
  intro h
  have hc := PrepareSource.pc_control (ReturnSlots.pl D) q
  rw [show PrepareSlots.pc (ReturnSlots.pl D) q = unit D from h] at hc
  exact ReturnSource.reg_not_control (ReturnSlots.pl D) 0 hc

private def popLayout {p : ℕ} (D : Layout p) : F4PopWriteGroup.Layout p where
  tags := ⟨unit D, w D 4, w D 5, w D 6, by simp [w], public_ne_omega D 0 5,
    public_ne_omega D 0 6, public_ne_omega D 0 4, by simp [w], by simp [w]⟩
  source := w D 18
  accum := w D 7
  source_unit := (public_ne_omega D 0 18).symm
  source_stack := by simp [w]
  source_zero := by simp [w]
  source_one := by simp [w]
  accum_unit := (public_ne_omega D 0 7).symm
  accum_stack := by simp [w]
  accum_zero := by simp [w]
  accum_one := by simp [w]
  source_accum := by simp [w]

/-- The runtime sign is in Ω8 and the post-pop occupied bit in Ω5. The
empty probe commits the signed magnitude in Ω7 and consumes the active PC. -/
private def commitGroup {p : ℕ} (D : Layout p) (q : Fin 15) : Groups.Group p 6 where
  A i := basis i
  C := ![basis (w D 7) + basis (busy D q) - basis (w D 8) - basis (w D 5) - basis (unit D),
    basis (w D 7) + basis (busy D q) + basis (w D 8) - basis (w D 5) - (2 : ℚ) • basis (unit D),
    basis (busy D q) - basis (w D 5), 0, 0, 0]
  D i := if i = w D 22 then basis 0 - basis 1 else if i = busy D q then -basis 2 else 0

/-- One fixed feedback pass. Neither the sign nor the number of digits is a weight. -/
def groups {p : ℕ} (D : Layout p) (q : Fin 15) : List (Groups.Group p 6) :=
  F4PopWriteGroup.program (popLayout D) ++ [commitGroup D q]

private theorem commit_eval {p : ℕ} (D : Layout p) (q : Fin 15) (v : Vec p) (i : Fin p) :
    Groups.eval (commitGroup D q) v i = v i +
      if i = w D 22 then
        relu (v (w D 7) + v (busy D q) - v (w D 8) - v (w D 5) - v (unit D)) -
        relu (v (w D 7) + v (busy D q) + v (w D 8) - v (w D 5) - 2*v (unit D))
      else if i = busy D q then -relu (v (busy D q) - v (w D 5)) else 0 := by
  change dot (basis i) v + dot ((commitGroup D q).D i)
    (fun k => relu (dot ((commitGroup D q).C k) v)) = _
  simp only [dot_basis, commitGroup]
  split_ifs <;> simp [dot_basis, dot_sub, dot_smul, dot_add, dot_neg]

/-- Only input coordinates of a feedback row. The remaining digit word,
runtime sign, PC, source, unsigned partial product, and accumulator are read
from separate actual slots. -/
structure Row {p : ℕ} (D : Layout p) (q : Fin 15) (v : Vec p) (bits : List Bool)
    (neg enabled : Bool) (y mag acc : ℝ) : Prop where
  carrier : v (unit D) = 1
  word : v (w D 4) = F4EncodedPopGate.encode bits
  sign : v (w D 8) = (if neg then 1 else 0)
  pc : v (busy D q) = (if enabled then 1 else 0)
  source : v (w D 18) = y
  partialProduct : v (w D 7) = mag
  accumulator : v (w D 22) = acc

private theorem finish_rules (mag : ℝ) (hm : mag ∈ Set.Icc 0 1)
    (neg occupied enabled : Bool) :
    let sg : ℝ := if neg then 1 else 0
    let bit : ℝ := if occupied then 1 else 0
    let pc : ℝ := if enabled then 1 else 0
    (relu (mag+pc-sg-bit-1) - relu (mag+pc+sg-bit-2*1) =
      if enabled && !occupied then (if neg then -mag else mag) else 0) ∧
    (pc + -relu (pc-bit) = if enabled && occupied then 1 else 0) := by
  rcases hm with ⟨hl,hh⟩
  cases neg <;> cases occupied <;> cases enabled <;> dsimp <;>
    constructor <;> simp only [relu, max_def] <;> split_ifs <;> linarith

private theorem step_row {p : ℕ} (D : Layout p) (q : Fin 15) (v : Vec p)
    (old rest : List Bool) (negative enabled isBit : Bool) (y mag acc newMag digit : ℝ)
    (hv : Row D q v old negative enabled y mag acc) (hm : newMag ∈ Set.Icc 0 1)
    (hp : F4EncodedPopMargin.run (F4EncodedPopGate.encode old) y mag =
      ⟨F4EncodedPopGate.encode rest, digit, (if isBit then 1 else 0), newMag⟩) :
    Row D q (Groups.run (groups D q) v) rest negative (enabled && isBit) y newMag
      (acc + (if enabled && !isBit then (if negative then -newMag else newMag) else 0)) := by
  let mid := Groups.run (F4PopWriteGroup.program (popLayout D)) v
  have hg := F4PopWriteGroup.program_output (popLayout D) v hv.carrier
  change F4PopWriteGroup.decode (popLayout D) mid =
    F4EncodedPopMargin.run (v (w D 4)) (v (w D 18)) (v (w D 7)) at hg
  rw [hv.word,hv.source,hv.partialProduct,hp] at hg
  have hword : mid (w D 4) = F4EncodedPopGate.encode rest := congrArg F4EncodedPopGate.Output.stack hg
  have hbit : mid (w D 5) = (if isBit then 1 else 0) := congrArg F4EncodedPopGate.Output.active hg
  have hproduct : mid (w D 7) = newMag := congrArg F4EncodedPopGate.Output.accum hg
  have preserved (i : Fin p) (hs : i ≠ w D 4) (hz : i ≠ w D 5)
      (ho : i ≠ w D 6) (hy : i ≠ w D 7) : mid i = v i :=
    F4PopWriteGroup.preserves (popLayout D) v hv.carrier i hs hz ho hy
  have hu : mid (unit D) = 1 := (preserved _ (public_ne_omega D 0 4) (public_ne_omega D 0 5)
    (public_ne_omega D 0 6) (public_ne_omega D 0 7)).trans hv.carrier
  have hpc : mid (busy D q) = (if enabled then 1 else 0) :=
    (preserved _ (pc_omega D q 4) (pc_omega D q 5) (pc_omega D q 6) (pc_omega D q 7)).trans hv.pc
  have someOmega (i : Fin 40) (ha : i ≠ 4) (hb : i ≠ 5) (hc : i ≠ 6) (hd : i ≠ 7) :
      mid (w D i) = v (w D i) := preserved _ (fun e => ha ((omegaSlot_eq D _ _).mp e))
    (fun e => hb ((omegaSlot_eq D _ _).mp e)) (fun e => hc ((omegaSlot_eq D _ _).mp e))
    (fun e => hd ((omegaSlot_eq D _ _).mp e))
  have hsign := (someOmega 8 (by decide) (by decide) (by decide) (by decide)).trans hv.sign
  have hy := (someOmega 18 (by decide) (by decide) (by decide) (by decide)).trans hv.source
  have hacc := (someOmega 22 (by decide) (by decide) (by decide) (by decide)).trans hv.accumulator
  have hrun : Groups.run (groups D q) v = Groups.eval (commitGroup D q) mid := by
    rw [groups, Groups.run_append]
    rfl
  have other (i : Fin p) (hn : i ≠ w D 22) (hq : i ≠ busy D q) :
      Groups.run (groups D q) v i = mid i := by rw [hrun,commit_eval,if_neg hn,if_neg hq,add_zero]
  have otherOmega (i : Fin 40) (hn : i ≠ 22) : Groups.run (groups D q) v (w D i) = mid (w D i) :=
    other _ (fun e => hn ((omegaSlot_eq D _ _).mp e)) (pc_omega D q i).symm
  have hlogic := finish_rules newMag hm negative isBit enabled
  refine ⟨(other _ (public_ne_omega D 0 22) (pc_unit D q).symm).trans hu,
    (otherOmega 4 (by decide)).trans hword, (otherOmega 8 (by decide)).trans hsign, ?_,
    (otherOmega 18 (by decide)).trans hy, (otherOmega 7 (by decide)).trans hproduct, ?_⟩
  · rw [hrun,commit_eval,if_neg (pc_omega D q 22),if_pos rfl,hpc,hbit]
    exact hlogic.2
  · rw [hrun,commit_eval,if_pos rfl,hacc,hproduct,hpc,hsign,hbit,hu,hlogic.1]

private theorem bits_run {p : ℕ} (D : Layout p) (q : Fin 15)
    (digits : List Bool) (neg enabled : Bool) (y acc : ℝ) (hy : y ∈ Set.Icc 0 1)
    (v : Vec p) (mag : ℝ) (hm : mag ∈ Set.Icc 0 1) (h : Row D q v digits neg enabled y mag acc) :
    Row D q ((Groups.run (groups D q))^[digits.length] v) [] neg enabled y
      (F4EncodedPopGate.reference y digits mag) acc ∧
    F4EncodedPopGate.reference y digits mag ∈ Set.Icc 0 1 := by
  induction digits generalizing v mag with
  | nil => exact ⟨h,hm⟩
  | cons b bs ih =>
    let partialValue := (mag + (if b then y else 0))/2
    have hbit : (if b then y else 0) ∈ Set.Icc (0 : ℝ) 1 := by cases b <;> simp [hy]
    have hnext : partialValue ∈ Set.Icc 0 1 :=
      ⟨by dsimp [partialValue]; linarith only [hm.1,hbit.1], by dsimp [partialValue]; linarith only [hm.2,hbit.2]⟩
    have hp := F4EncodedPopMargin.run_cons b bs hy hm.1 (e := 0) (by norm_num)
    simp only [add_zero,mul_zero] at hp
    have first := step_row D q v (b::bs) bs neg enabled true y mag acc partialValue
      (if b then 1 else 0) h hnext hp
    have ready : Row D q (Groups.run (groups D q) v) bs neg enabled y partialValue acc := by
      simpa using first
    simpa only [List.length_cons, Function.iterate_succ_apply, F4EncodedPopGate.reference,
      F4EncodedPopGate.bitValue, partialValue] using ih _ _ hnext ready

private theorem signedValue (y : ℝ) (bits : List Bool) :
    F4EncodedPopGate.reference y bits 0 =
      y * (F4ReciprocalBitStream.valueLE bits : ℝ)/(2 : ℝ)^bits.length := by
  have hr := F4EncodedPopGate.amount_consume y bits ⟨0,1,0⟩ (by decide)
  rw [F4HornerReplay.consume_spec] at hr
  simpa [F4EncodedPopGate.amount] using hr.symm

/-- Executing all digit passes and one empty probe commits once. The
disabled case leaves the accumulator unchanged. -/
theorem commit_run {p : ℕ} (D : Layout p) (q : Fin 15) (v : Vec p)
    (bits : List Bool) (neg enabled : Bool) (y acc : ℝ) (hy : y ∈ Set.Icc 0 1)
    (h : Row D q v bits neg enabled y 0 acc) :
    let value := y*(F4ReciprocalBitStream.valueLE bits : ℝ)/(2 : ℝ)^bits.length
    Row D q ((Groups.run (groups D q))^[bits.length+1] v) [] neg false y value
      (acc + (if enabled then (if neg then -value else value) else 0)) := by
  intro value
  let mid := (Groups.run (groups D q))^[bits.length] v
  obtain ⟨hmid,hm⟩ := bits_run D q bits neg enabled y acc hy v 0 (by norm_num) h
  rw [signedValue] at hmid hm
  have hp := F4EncodedPopMargin.run_empty (e := 0) hy.2 hm.2 (by norm_num)
  simp only [add_zero,mul_zero] at hp
  have endStep := step_row D q mid [] [] neg enabled false y value acc value 0 hmid hm hp
  simpa only [Bool.and_false, Bool.not_false, Bool.and_true, Function.iterate_succ_apply', mid] using endStep

/-- An already consumed PC and empty digit tape hold the committed value
on every later invocation of this fixed subroutine. -/
theorem after_commit_holds {p : ℕ} (D : Layout p) (q : Fin 15) (v : Vec p)
    (negative : Bool) (y mag acc : ℝ) (hy : y ∈ Set.Icc 0 1) (hm : mag ∈ Set.Icc 0 1)
    (h : Row D q v [] negative false y mag acc) (k : ℕ) :
    Row D q ((Groups.run (groups D q))^[k] v) [] negative false y mag acc := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih =>
    have hp := F4EncodedPopMargin.run_empty (e := 0) hy.2 hm.2 (by norm_num)
    simp only [add_zero,mul_zero] at hp
    have hs := step_row D q v [] [] negative false false y mag acc mag 0 h hm hp
    rw [Function.iterate_succ_apply]
    exact ih _ (by simpa using hs)


private theorem keep_step {p : ℕ} (D : Layout p) (q : Fin 15) (v : Vec p) (hu : v (unit D) = 1)
    (i : Fin p) (h4 : i ≠ w D 4) (h5 : i ≠ w D 5) (h6 : i ≠ w D 6)
    (h7 : i ≠ w D 7) (h22 : i ≠ w D 22) (hq : i ≠ busy D q) :
    Groups.run (groups D q) v i = v i := by
  rw [groups,Groups.run_append]
  change Groups.eval (commitGroup D q) _ i = _
  rw [commit_eval,if_neg h22,if_neg hq,add_zero]
  exact F4PopWriteGroup.preserves (popLayout D) v hu i h4 h5 h6 h7

theorem keep_run {p : ℕ} (D : Layout p) (q : Fin 15) (v : Vec p) (hu : v (unit D) = 1)
    (i : Fin p) (h4 : i ≠ w D 4) (h5 : i ≠ w D 5) (h6 : i ≠ w D 6)
    (h7 : i ≠ w D 7) (h22 : i ≠ w D 22) (hq : i ≠ busy D q) (k : ℕ) :
    (Groups.run (groups D q))^[k] v i = v i := by
  induction k generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have hu' := keep_step D q v hu (unit D) (public_ne_omega D 0 4) (public_ne_omega D 0 5)
      (public_ne_omega D 0 6) (public_ne_omega D 0 7) (public_ne_omega D 0 22) (pc_unit D q).symm
    rw [ih _ (hu'.trans hu)]
    exact keep_step D q v hu i h4 h5 h6 h7 h22 hq

open F4FixedFeedbackSchedule.MultiHeadPhysical (network)
open ComputedMomentAccumulator DecodePrecisionSchedule

/-- The physical invocation takes its sign and encoded word from one
returned row. All iterations continue that row's actual caches in one
fixed three-block network. -/
theorem physical_write {p n H d t : ℕ} (D : Layout p) (q : Fin 15) (hH : 0 < H)
    (eps K : ℚ) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (heads : Fin H → Head p d)
    (s : FeedbackPrefix.State (network (Nat.zero_lt_of_lt (unit D).isLt) hH eps K heps heads (groups D q)) t)
    (v : Vec p) (scale y acc : ℝ) (ha : 0 < scale) (hrow : s.hidden = scale • pair v) (hy : y ∈ Set.Icc 0 1)
    (hentry : let records := GeneratedLoaderMomentRecords.records p eps K (n+1)
              let z := coefficientInteger records 0
              let k := MomentCoefficientProgram.precision (coefficientTolerance (n+2)) + accumulatorBits p (n+2)
              Row D q v (magnitudeBits k z.natAbs) (decide (z < 0)) true y 0 acc) :
    let records := GeneratedLoaderMomentRecords.records p eps K (n+1)
    let z := coefficientInteger records 0
    let k := MomentCoefficientProgram.precision (coefficientTolerance (n+2)) + accumulatorBits p (n+2)
    let passes := (magnitudeBits k z.natAbs).length+1
    let net := network (Nat.zero_lt_of_lt (unit D).isLt) hH eps K heps heads (groups D q)
    let post := Prefill.continueRun net s passes
    ∃ (scale' : ℝ) (out : Vec p), 0 < scale' ∧ post.hidden = scale' • pair out ∧
      out (unit D) = 1 ∧ out (w D 18) = y ∧ out (busy D q) = 0 ∧
      out (w D 22) = acc + ComputedMomentAccumulator.acc p records (fun _ => y) 1 ∧
      (∀ i, i ≠ w D 4 → i ≠ w D 5 → i ≠ w D 6 → i ≠ w D 7 → i ≠ w D 22 → i ≠ busy D q → out i = v i) ∧
      (∀ (i : Fin net.length) (head : Fin H) (j : Fin t),
        CausalNetwork.cacheAt net post.caches i head (j.castAdd passes) = CausalNetwork.cacheAt net s.caches i head j) := by
  intro records z k passes net post
  let b := magnitudeBits k z.natAbs
  let neg := decide (z < 0)
  let out := (Groups.run (groups D q))^[passes] v
  have h := commit_run D q v b neg true y acc hy hentry
  obtain ⟨c,hc,hout⟩ := F4FixedFeedbackSchedule.MultiHeadPhysical.continue_pair
    (Nat.zero_lt_of_lt (unit D).isLt) hH eps K heps heads hK.1 (groups D q) s ha v hrow passes
  refine ⟨c,out,hc,hout,h.carrier,h.source,h.pc,?_,?_,?_⟩
  · have hcoeff := generatedMagnitude_value (n := n) (ReturnSlots.nl D).base.reader.base eps K heps hK
    change (if neg then (-1 : ℝ) else 1) * ((F4ReciprocalBitStream.valueLE b : ℝ)/(2 : ℝ)^b.length) =
      (computedCoeff records 0 : ℝ)/(2 : ℝ)^(accumulatorBits p (n+2)) at hcoeff
    rw [show out (w D 22) = _ from h.accumulator]
    simp only [if_true, ComputedMomentAccumulator.acc, MomentAccPrefix.acc, zero_add]
    change acc + _ = acc + (computedCoeff records 0 : ℝ)*y/(2 : ℝ)^(accumulatorBits p (n+2))
    rw [show (computedCoeff records 0 : ℝ)*y/(2 : ℝ)^(accumulatorBits p (n+2)) =
      ((computedCoeff records 0 : ℝ)/(2 : ℝ)^(accumulatorBits p (n+2)))*y by ring, ← hcoeff]
    cases neg <;> simp <;> ring
  · intro i h4 h5 h6 h7 h22 hq
    exact keep_run D q v hentry.carrier i h4 h5 h6 h7 h22 hq passes
  · exact F4FixedFeedbackSchedule.Physical.continue_frozen net s passes


open F4PaperLayoutTransport

/-- The real zero-order RETURN sets the prior Ω22 to zero. The same normalized
paper-loop output has a bounded Ω18 and its F.5 commit is exactly the first
running sum. No initial accumulator magnitude is supplied. -/
theorem paper_firstTerm_absolute {p n : ℕ} (D : Layout p) (eps c : ℚ)
    (next : Fin 15) (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (bits : Fin (n+2) → Bool) :
    let N := n+2
    let K := DispatchMergeBudget.gain D (23/100) eps F4ReturnInitPC.ratioPC
    let anchor := CaptureAnchorPrecision.anchorBits p (DispatchMergeAnchor.prefixLength p N)
    let t := queryBits p N
    let records := GeneratedLoaderMomentRecords.records p eps K (n+1)
    let frameBits := SingleRunMomentLoader.naturalFrameDigits
    ∃ out, runFromRaw D eps c next heps seed bits (frameBits N) (frameBits anchor) (frameBits t)
        ⟨[],[],[]⟩ = some out ∧
      |out (w D 18) - OffGridReferenceCapture.referenceMoment p eps K bits 0| < precision t ∧
      out (w D 18) ∈ Set.Icc (0 : ℝ) 1 ∧ out (w D 22) = 0 ∧
      (Consumer.consume (paperConsumer D) (decide (coefficientInteger records 0 < 0))
        (generatedMagnitude p records) out) (w D 22) =
          ComputedMomentAccumulator.acc p records (fun _ => out (w D 18)) 1 := by
  intro N K anchor t records frameBits
  have hn : 2 ≤ N := by dsimp [N]; omega
  obtain ⟨out,hrun,herr,hkeep,hupdate,_⟩ := paper_firstTerm D eps c next heps hc seed bits
  rw [paper_accumulator_zero D eps c next heps hc hn seed bits] at hkeep hupdate
  refine ⟨out,hrun,herr,?_,hkeep,by simpa only [zero_add] using hupdate⟩
  obtain ⟨a,v,ha,hrow,hh,hA,hB,hAr,hBhi,hx,hy,_⟩ :=
    raw_firstWrite_transport D eps c next heps hc hn seed bits
  have he := firstWrite_run_transport D (frameBits N) (frameBits anchor) (frameBits t)
    ⟨[],[],[]⟩ v ha hh hx hy
  have hr : runMoved D (frameBits N) (frameBits anchor) (frameBits t) ⟨[],[],[]⟩
      (move (permutation D) v) = some out := by
    rw [← he, ← hrow]
    exact hrun
  have hbits (z : ℕ) : F4ReciprocalBitStream.valueLE (frameBits z).reverse = z := by
    change F4ReciprocalBitStream.valueLE z.bits.reverse.reverse = z
    rw [List.reverse_reverse]
    induction z using Nat.binaryRec' with
    | zero => simp [F4ReciprocalBitStream.valueLE]
    | bit b m h ih =>
      rw [Nat.bits_append_bit m b h,F4ReciprocalBitStream.valueLE,ih]
      cases b <;> simp [Nat.bit]
      omega
  obtain ⟨hanchor,_,htarget⟩ := paperReading_bounds D eps c next heps hc hn seed bits
  have hB0 : 0 ≤ v (DivisionConsumer.obsB D) := by
    rw [hB]
    exact le_trans (by unfold F4ClippedRatio.dyadic; positivity) hanchor
  obtain ⟨o,ho,_,_,_,_,hbox,_,_⟩ := run_to_y_d D (frameBits N) (frameBits anchor) (frameBits t)
    ⟨[],[],[]⟩ v (by rw [hbits]; omega) hh (by rwa [hA]) ⟨hB0,by rwa [hB]⟩
    (by rw [hbits,hB]; exact hanchor) (by rw [hbits,hA,hB]; exact htarget)
  obtain rfl := Option.some.inj (hr.symm.trans ho)
  exact hbox

/-- The physical post-F.4 run reads precisely the normalized paper-loop
output. Its external handoff consists of a carried digit word, sign, PC and
the carried row fields. Subsequent steps use only returned states and caches. -/
theorem paper_to_physical_write {p n H d : ℕ} (D : Layout p) (next q : Fin 15) (hH : 0 < H)
    (eps c : ℚ) (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (bits : Fin (n+2) → Bool) (heads : Fin H → Head p d) :
    let N := n+2
    let K := DispatchMergeBudget.gain D (23/100) eps F4ReturnInitPC.ratioPC
    let records := GeneratedLoaderMomentRecords.records p eps K (n+1)
    let z := coefficientInteger records 0
    let k := MomentCoefficientProgram.precision (coefficientTolerance N) + accumulatorBits p N
    let b := magnitudeBits k z.natAbs
    let frameBits := SingleRunMomentLoader.naturalFrameDigits
    let anchor := CaptureAnchorPrecision.anchorBits p (DispatchMergeAnchor.prefixLength p N)
    let prec := queryBits p N
    let net := network (Nat.zero_lt_of_lt (unit D).isLt) hH eps K heps heads (groups D q)
    ∃ out, runFromRaw D eps c next heps seed bits (frameBits N) (frameBits anchor) (frameBits prec)
        ⟨[],[],[]⟩ = some out ∧
      |out (w D 18) - OffGridReferenceCapture.referenceMoment p eps K bits 0| < precision prec ∧
      ∀ {t} (s : FeedbackPrefix.State net t) (v : Vec p) (a : ℝ), 0 < a → s.hidden = a • pair v →
        Row D q v b (decide (z < 0)) true (out (w D 18)) 0 (out (w D 22)) →
        let post := Prefill.continueRun net s (b.length+1)
        ∃ (a' : ℝ) (after : Vec p), 0 < a' ∧ post.hidden = a' • pair after ∧
          after (unit D) = 1 ∧ after (w D 18) = out (w D 18) ∧ after (busy D q) = 0 ∧
          after (w D 22) = ComputedMomentAccumulator.acc p records (fun _ => out (w D 18)) 1 ∧
          (∀ i, i ≠ w D 4 → i ≠ w D 5 → i ≠ w D 6 → i ≠ w D 7 → i ≠ w D 22 → i ≠ busy D q →
            after i = v i) ∧
          (∀ (i : Fin net.length) (head : Fin H) (j : Fin t), CausalNetwork.cacheAt net post.caches i head
            (j.castAdd (b.length+1)) = CausalNetwork.cacheAt net s.caches i head j) := by
  intro N K records z k b frameBits anchor prec net
  obtain ⟨out,hrun,herr,hy,hzero,_⟩ := paper_firstTerm_absolute D eps c next heps hc seed bits
  refine ⟨out,hrun,herr,?_⟩
  intro t s v a ha hrow entry
  have hK := DispatchMergeBudget.reader_budget D (23/100) eps F4ReturnInitPC.ratioPC heps
  obtain ⟨a',after,hpos,hs,hu,hread,hpc,hacc,hkeep,hcache⟩ :=
    physical_write (n := n) D q hH eps K heps hK heads s v a _ (out (w D 22)) ha hrow hy entry
  exact ⟨a',after,hpos,hs,hu,hread,hpc,by simpa only [hzero,zero_add] using hacc,hkeep,hcache⟩

/-- At every subroutine pass, each layer appends its current head's actual
key/value and retains every old entry. -/
theorem runtime_cache {p H d t : ℕ} (D : Layout p) (q : Fin 15) (hH : 0 < H)
    (eps K : ℚ) (heps : 0 < eps) (heads : Fin H → Head p d)
    (s : FeedbackPrefix.State (network (Nat.zero_lt_of_lt (unit D).isLt) hH eps K heps heads (groups D q)) t)
    (k : ℕ) :
    let net := network (Nat.zero_lt_of_lt (unit D).isLt) hH eps K heps heads (groups D q)
    ∀ (i : Fin net.length) (h : Fin H),
      (∀ j : Fin t, CausalNetwork.cacheAt net (Prefill.continueRun net s k).caches i h (j.castAdd k) =
        CausalNetwork.cacheAt net s.caches i h j) ∧
      CausalNetwork.cacheAt net (Prefill.continueRun net s (k+1)).caches i h (Fin.last (t+k)) =
        bornKV (heads h) (CausalNetwork.passInput net (Prefill.continueRun net s k).caches
          (Prefill.continueRun net s k).hidden i) :=
  F4FixedFeedbackSchedule.MultiHeadPhysical.continue_cache (Nat.zero_lt_of_lt (unit D).isLt)
    hH eps K heps heads (groups D q) s k


end Coconut.F1ReturnToNextRequest.RuntimeF5


namespace Coconut.F1ReturnToNextRequest.RuntimeF5

open F4PaperLayoutTransport (Layout omegaSlot omegaSlot_eq public_ne_omega)
open FiniteCircuit

/-- The same third group writes its positive empty-and-active ridge to the
successor PC. The old bit loop's matrices and all its existing outputs agree. -/
private def markedCommit {p : ℕ} (D : Layout p) (q issue : Fin 15) : Groups.Group p 6 :=
  { commitGroup D q with
    D := fun i => (commitGroup D q).D i + if i = busy D issue then basis 2 else 0 }

def markedGroups {p : ℕ} (D : Layout p) (q issue : Fin 15) : List (Groups.Group p 6) :=
  F4PopWriteGroup.program (popLayout D) ++ [markedCommit D q issue]

private theorem marked_commit_eval {p : ℕ} (D : Layout p) (q issue : Fin 15) (v : Vec p) (i : Fin p) :
    Groups.eval (markedCommit D q issue) v i = Groups.eval (commitGroup D q) v i +
      (if i = busy D issue then relu (v (busy D q) - v (w D 5)) else 0) := by
  change dot ((commitGroup D q).A i) v + dot ((commitGroup D q).D i +
    (if i = busy D issue then basis 2 else 0)) (fun j => relu (dot ((commitGroup D q).C j) v)) = _
  rw [dot_add, ← add_assoc]
  change Groups.eval (commitGroup D q) v i + _ = _
  by_cases he : i = busy D issue <;> simp [he,commitGroup]

private theorem preserve_pc_at_pop {p : ℕ} (D : Layout p) (q : Fin 15) (v : Vec p)
    (hv : v (unit D) = 1) :
    Groups.run (F4PopWriteGroup.program (popLayout D)) v (busy D q) = v (busy D q) :=
  F4PopWriteGroup.preserves (popLayout D) v hv _ (pc_omega D q 4) (pc_omega D q 5)
    (pc_omega D q 6) (pc_omega D q 7)

theorem marked_step {p : ℕ} (D : Layout p) (q issue : Fin 15) (hne : q ≠ issue)
    (v : Vec p) (hu : v (unit D) = 1) (i : Fin p) :
    let next := Groups.run (groups D q) v
    Groups.run (markedGroups D q issue) v i = if i = busy D issue then
      v i + (v (busy D q) - next (busy D q)) else next i := by
  intro next
  let mid := Groups.run (F4PopWriteGroup.program (popLayout D)) v
  have hq : busy D issue ≠ busy D q := fun h => hne ((PrepareSlots.pc_inj _ _ _).mp h.symm)
  have hlook (j : Fin p) : next j = Groups.eval (commitGroup D q) mid j := by
    simp only [next,groups,Groups.run_append,Groups.run,mid]
  change Groups.run (markedGroups D q issue) v i = _
  rw [markedGroups,Groups.run_append]
  change Groups.eval (markedCommit D q issue) mid i = _
  rw [marked_commit_eval, ← hlook]
  by_cases he : i = busy D issue
  · subst i
    have hmark : next (busy D issue) = v (busy D issue) :=
      keep_step D q v hu _ (pc_omega D issue 4) (pc_omega D issue 5) (pc_omega D issue 6)
        (pc_omega D issue 7) (pc_omega D issue 22) hq
    simp only [hmark,hlook (busy D q),commit_eval,if_neg (pc_omega D q 22)]
    have hmid : mid (busy D q) = v (busy D q) := preserve_pc_at_pop D q v hu
    rw [hmid]
    simp only [if_true]
    ring
  · simp [he]

private theorem pop_respects {p : ℕ} (D : Layout p) (issue : Fin 15) (v z : Vec p)
    (hu : v (unit D) = 1) (hz : ∀ i, i ≠ busy D issue → z i = v i)
    (i : Fin p) (hi : i ≠ busy D issue) :
    Groups.run (F4PopWriteGroup.program (popLayout D)) z i =
      Groups.run (F4PopWriteGroup.program (popLayout D)) v i := by
  have hzu : z (unit D) = 1 := (hz _ (pc_unit D issue).symm).trans hu
  have a := F4PopWriteGroup.program_output (popLayout D) v hu
  have b := F4PopWriteGroup.program_output (popLayout D) z hzu
  change _ = F4EncodedPopMargin.run (z (w D 4)) (z (w D 18)) (z (w D 7)) at b
  rw [hz _ (pc_omega D issue 4).symm,hz _ (pc_omega D issue 18).symm,hz _ (pc_omega D issue 7).symm] at b
  have output := b.trans a.symm
  by_cases h4 : i = w D 4
  · subst i; exact congrArg F4EncodedPopGate.Output.stack output
  by_cases h5 : i = w D 5
  · subst i; exact congrArg F4EncodedPopGate.Output.active output
  by_cases h6 : i = w D 6
  · subst i; exact congrArg F4EncodedPopGate.Output.digit output
  by_cases h7 : i = w D 7
  · subst i; exact congrArg F4EncodedPopGate.Output.accum output
  exact (F4PopWriteGroup.preserves (popLayout D) z hzu i h4 h5 h6 h7).trans
    ((hz i hi).trans (F4PopWriteGroup.preserves (popLayout D) v hu i h4 h5 h6 h7).symm)

private theorem base_respects {p : ℕ} (D : Layout p) (q issue : Fin 15) (hne : q ≠ issue)
    (v z : Vec p) (hu : v (unit D) = 1) (hz : ∀ i, i ≠ busy D issue → z i = v i)
    (i : Fin p) (hi : i ≠ busy D issue) :
    Groups.run (groups D q) z i = Groups.run (groups D q) v i := by
  have same := pop_respects D issue v z hu hz
  have hp : busy D q ≠ busy D issue := fun he => hne ((PrepareSlots.pc_inj _ _ _).mp he)
  simp only [groups,Groups.run_append,Groups.run,commit_eval,same i hi,same _ hp,
    same _ (pc_unit D issue).symm,same _ (pc_omega D issue 5).symm,
    same _ (pc_omega D issue 7).symm,same _ (pc_omega D issue 8).symm]

/-- For every prefix the successor PC receives exactly the amount removed
from the active PC. All other coordinates agree with the original bit loop. -/
theorem marked_same {p : ℕ} (D : Layout p) (q issue : Fin 15) (hne : q ≠ issue)
    (v : Vec p) (hu : v (unit D) = 1) (k : ℕ) :
    let base := (Groups.run (groups D q))^[k] v
    let marked := (Groups.run (markedGroups D q issue))^[k] v
    (∀ i, i ≠ busy D issue → marked i = base i) ∧
      marked (busy D issue) + base (busy D q) = v (busy D issue) + v (busy D q) := by
  induction k with
  | zero => exact ⟨fun _ _ => rfl,rfl⟩
  | succ k ih =>
    let a := (Groups.run (groups D q))^[k] v
    let b := (Groups.run (markedGroups D q issue))^[k] v
    have ha : a (unit D) = 1 := (keep_run D q v hu _ (public_ne_omega D 0 4) (public_ne_omega D 0 5)
      (public_ne_omega D 0 6) (public_ne_omega D 0 7) (public_ne_omega D 0 22) (pc_unit D q).symm k).trans hu
    have hba : ∀ i, i ≠ busy D issue → b i = a i := ih.1
    have hb : b (unit D) = 1 := (hba _ (pc_unit D issue).symm).trans ha
    have hp : busy D q ≠ busy D issue := fun he => hne ((PrepareSlots.pc_inj _ _ _).mp he)
    have h₁ := marked_step D q issue hne b hb
    have h₂ := base_respects D q issue hne a b ha hba
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    constructor
    · intro i hi
      exact (h₁ i).trans ((if_neg hi).trans (h₂ i hi))
    · change Groups.run (markedGroups D q issue) b (busy D issue) + Groups.run (groups D q) a (busy D q) = _
      rw [h₁,if_pos rfl,h₂ _ hp,hba _ hp]
      have h := ih.2
      change b (busy D issue) + a (busy D q) = _ at h
      linarith only [h]

private theorem base_prefix {p : ℕ} (D : Layout p) (q : Fin 15) (bits : List Bool)
    (neg : Bool) (y acc mag : ℝ) (hy : y ∈ Set.Icc 0 1) (hm : mag ∈ Set.Icc 0 1)
    (v : Vec p) (hv : Row D q v bits neg true y mag acc) (j : ℕ) (hj : j ≤ bits.length) :
    let out := (Groups.run (groups D q))^[j] v
    out (busy D q) = 1 ∧ out (w D 22) = acc := by
  induction j generalizing v bits mag with
  | zero => exact ⟨hv.pc,hv.accumulator⟩
  | succ j ih =>
    cases bits with
    | nil => simp at hj
    | cons b bs =>
      let a := (mag + (if b then y else 0))/2
      have ht : (if b then y else 0) ∈ Set.Icc (0 : ℝ) 1 := by cases b <;> simp [hy]
      have ha : a ∈ Set.Icc 0 1 :=
        ⟨by dsimp [a]; linarith only [hm.1,ht.1],by dsimp [a]; linarith only [hm.2,ht.2]⟩
      have hh := F4EncodedPopMargin.run_cons b bs hy hm.1 (e := 0) (by norm_num)
      simp only [add_zero,mul_zero] at hh
      have step := step_row D q v (b::bs) bs neg true true y mag acc a (if b then 1 else 0) hv ha hh
      rw [Function.iterate_succ_apply]
      exact ih bs a ha _ (by simpa using step) (by simpa using hj)

theorem marked_prefix {p : ℕ} (D : Layout p) (q issue : Fin 15) (hne : q ≠ issue)
    (v : Vec p) (bits : List Bool) (negative : Bool) (y mag acc : ℝ) (hy : y ∈ Set.Icc 0 1)
    (hm : mag ∈ Set.Icc 0 1) (hv : Row D q v bits negative true y mag acc) (j : ℕ)
    (hj : j ≤ bits.length) :
    let out := (Groups.run (markedGroups D q issue))^[j] v
    out (busy D q) = 1 ∧ out (busy D issue) = v (busy D issue) ∧ out (w D 22) = acc := by
  have hh := marked_same D q issue hne v hv.carrier j
  have hx := base_prefix D q bits negative y acc mag hy hm v hv j hj
  have hp : busy D q ≠ busy D issue := fun he => hne ((PrepareSlots.pc_inj _ _ _).mp he)
  refine ⟨(hh.1 _ hp).trans hx.1,?_,(hh.1 _ (pc_omega D issue 22).symm).trans hx.2⟩
  have hbal := hh.2
  rw [hx.1,hv.pc] at hbal
  exact add_right_cancel hbal

theorem marked_run {p : ℕ} (D : Layout p) (q issue : Fin 15) (hne : q ≠ issue)
    (v : Vec p) (bits : List Bool) (negative : Bool) (y acc : ℝ) (hy : y ∈ Set.Icc 0 1)
    (hv : Row D q v bits negative true y 0 acc) :
    let k := bits.length + 1
    let out := (Groups.run (markedGroups D q issue))^[k] v
    let value := y*(F4ReciprocalBitStream.valueLE bits : ℝ)/(2 : ℝ)^bits.length
    Row D q out [] negative false y value (acc + if negative then -value else value) ∧
      out (busy D issue) = v (busy D issue) + 1 := by
  intro k out value
  have hbase := commit_run D q v bits negative true y acc hy hv
  have hh := marked_same D q issue hne v hv.carrier k
  have hp : busy D q ≠ busy D issue := fun he => hne ((PrepareSlots.pc_inj _ _ _).mp he)
  refine ⟨⟨(hh.1 _ (pc_unit D issue).symm).trans hbase.carrier,
    (hh.1 _ (pc_omega D issue 4).symm).trans hbase.word,
    (hh.1 _ (pc_omega D issue 8).symm).trans hbase.sign,(hh.1 _ hp).trans hbase.pc,
    (hh.1 _ (pc_omega D issue 18).symm).trans hbase.source,
    (hh.1 _ (pc_omega D issue 7).symm).trans hbase.partialProduct,
    (hh.1 _ (pc_omega D issue 22).symm).trans hbase.accumulator⟩,?_⟩
  have h := hh.2
  rw [hbase.pc,hv.pc] at h
  simpa only [Bool.false_eq_true,if_false,if_true,add_zero] using h

private theorem empty_pop {p : ℕ} (D : Layout p) (q : Fin 15) (v : Vec p) (neg enabled : Bool)
    (y mag acc : ℝ) (hy : y ∈ Set.Icc 0 1) (hm : mag ∈ Set.Icc 0 1)
    (hv : Row D q v [] neg enabled y mag acc) :
    let mid := Groups.run (F4PopWriteGroup.program (popLayout D)) v
    mid (w D 4) = 0 ∧ mid (w D 5) = 0 ∧ mid (w D 6) = 0 ∧ mid (w D 7) = mag := by
  intro mid
  have a := F4PopWriteGroup.program_output (popLayout D) v hv.carrier
  change _ = F4EncodedPopMargin.run (v (w D 4)) (v (w D 18)) (v (w D 7)) at a
  rw [hv.word,hv.source,hv.partialProduct] at a
  have he := F4EncodedPopMargin.run_empty (e := 0) hy.2 hm.2 (by norm_num)
  simp only [add_zero,mul_zero] at he
  have out := a.trans he
  exact ⟨congrArg F4EncodedPopGate.Output.stack out,congrArg F4EncodedPopGate.Output.active out,
    congrArg F4EncodedPopGate.Output.digit out,congrArg F4EncodedPopGate.Output.accum out⟩

theorem marked_exit_tags {p : ℕ} (D : Layout p) (q issue : Fin 15) (hne : q ≠ issue)
    (v : Vec p) (bits : List Bool) (negative : Bool) (y acc : ℝ) (hy : y ∈ Set.Icc 0 1)
    (hv : Row D q v bits negative true y 0 acc) :
    let out := (Groups.run (markedGroups D q issue))^[bits.length+1] v
    out (w D 5) = 0 ∧ out (w D 6) = 0 := by
  intro out
  let u := (Groups.run (groups D q))^[bits.length] v
  obtain ⟨hu,hm⟩ := bits_run D q bits negative true y acc hy v 0 (by norm_num) hv
  have e := empty_pop D q u negative true y _ acc hy hm hu
  have hs := marked_same D q issue hne v hv.carrier (bits.length+1)
  have coord (i : Fin 40) (hi : i ≠ 22) : out (w D i) =
      Groups.run (F4PopWriteGroup.program (popLayout D)) u (w D i) := by
    change (Groups.run (markedGroups D q issue))^[bits.length+1] v (w D i) = _
    rw [hs.1 _ (pc_omega D issue i).symm,Function.iterate_succ_apply']
    change Groups.run (groups D q) u (w D i) = _
    rw [groups,Groups.run_append]
    change Groups.eval (commitGroup D q) _ (w D i) = _
    rw [commit_eval,if_neg (fun he => hi ((omegaSlot_eq D _ _).mp he)),if_neg (pc_omega D q i).symm,add_zero]
  exact ⟨(coord 5 (by decide)).trans e.2.1,(coord 6 (by decide)).trans e.2.2.1⟩

/-- At the reached committed row both decoder tags are clear. With the PC
off and the tape empty, the complete marked group list is then the identity. -/
theorem marked_idle {p : ℕ} (D : Layout p) (q issue : Fin 15) (hne : q ≠ issue) (v : Vec p)
    (negative : Bool) (y mag acc : ℝ) (hy : y ∈ Set.Icc 0 1) (hm : mag ∈ Set.Icc 0 1)
    (hv : Row D q v [] negative false y mag acc) (h5 : v (w D 5) = 0) (h6 : v (w D 6) = 0) :
    Groups.run (markedGroups D q issue) v = v := by
  let next := Groups.run (groups D q) v
  have hs := after_commit_holds D q v negative y mag acc hy hm hv 1
  have hon : next = v := by
    funext i
    by_cases hq : i = busy D q
    · subst i; exact hs.pc.trans hv.pc.symm
    by_cases hacc : i = w D 22
    · subst i; exact hs.accumulator.trans hv.accumulator.symm
    by_cases h4 : i = w D 4
    · subst i; exact hs.word.trans hv.word.symm
    by_cases h7 : i = w D 7
    · subst i; exact hs.partialProduct.trans hv.partialProduct.symm
    let mid := Groups.run (F4PopWriteGroup.program (popLayout D)) v
    have hpost : next i = mid i := by
      change Groups.run (groups D q) v i = _
      rw [groups,Groups.run_append]
      change Groups.eval (commitGroup D q) mid i = _
      rw [commit_eval,if_neg hacc,if_neg hq,add_zero]
    have he := empty_pop D q v negative false y mag acc hy hm hv
    by_cases hf : i = w D 5
    · subst i; exact hpost.trans (he.2.1.trans h5.symm)
    by_cases h6' : i = w D 6
    · subst i; exact hpost.trans (he.2.2.1.trans h6.symm)
    exact keep_step D q v hv.carrier i h4 hf h6' h7 hacc hq
  funext i
  have he := marked_step D q issue hne v hv.carrier i
  change _ = if _ then _ + (_ - next _) else next _ at he
  simpa [hon] using he


end Coconut.F1ReturnToNextRequest.RuntimeF5

namespace Coconut.F1ReturnToNextRequest.F5Outer

open FiniteCircuit F4ReciprocalBitStream
open F4PaperLayoutTransport (Layout omegaSlot)

inductive Wire where
  | h | issue | save | prep | param | req | ret | round | acc | breq | bret | bround | bacc
  deriving DecidableEq

abbrev Ports (p : ℕ) := Wire ↪ Fin p

private def lin {p : ℕ} (P : Ports p) (j : Wire) : Fin p → ℚ :=
  match j with
  | .issue => 0
  | .save => basis (P .issue)
  | .prep => basis (P .prep) + basis (P .save)
  | .req => basis (P .req) + (1927/10000 : ℚ) • basis (P .issue)
  | .ret => basis (P .ret) + (2/5 : ℚ) • basis (P .issue)
  | .round => basis (P .round) - (2/125 : ℚ) • basis (P .issue)
  | .bround => basis (P .bround) + (81/250 : ℚ) • basis (P .save)
  | j => basis (P j)

private def nl (j : Wire) : Fin 6 → ℚ :=
  match j with
  | .req => (1/1000 : ℚ) • basis 0
  | .ret => (-9/10 : ℚ) • basis 1
  | .breq => basis 2
  | .bret => basis 3
  | .bacc => basis 4 - basis 5
  | _ => 0

private noncomputable def extend {p : ℕ} {α : Type*} (P : Ports p) (f : Wire → α)
    (g : Fin p → α) (i : Fin p) : α := by
  classical
  exact if h : ∃ j, P j = i then f h.choose else g i

private theorem extend_at {p : ℕ} {α : Type*} (P : Ports p) (f : Wire → α) (g) (j : Wire) :
    extend P f g (P j) = f j := by
  classical
  have h : ∃ j', P j' = P j := ⟨j,rfl⟩
  simp only [extend, dif_pos h]
  exact congrArg f (P.injective h.choose_spec)

noncomputable def callerGroup {p : ℕ} (P : Ports p) : Groups.Group p 6 where
  A := extend P (lin P) basis
  C := ![basis (P .param) + basis (P .issue) - basis (P .h),
         basis (P .ret) + basis (P .issue) - basis (P .h),
         basis (P .req) + basis (P .save) - basis (P .h),
         basis (P .ret) + basis (P .save) - basis (P .h),
         basis (P .acc) + basis (P .save) - basis (P .h),
         -basis (P .acc) + basis (P .save) - basis (P .h)]
  D := extend P nl (fun _ => 0)

abbrev View := Wire → ℝ

private noncomputable def step (x : View) : View
  | .issue => 0
  | .save => x .issue
  | .prep => x .prep + x .save
  | .req => x .req + 1927/10000*x .issue + (1/1000)*relu (x .param+x .issue-x .h)
  | .ret => x .ret + 2/5*x .issue + (-9/10)*relu (x .ret+x .issue-x .h)
  | .round => x .round - 2/125*x .issue
  | .bround => x .bround + 81/250*x .save
  | .breq => x .breq + relu (x .req+x .save-x .h)
  | .bret => x .bret + relu (x .ret+x .save-x .h)
  | .bacc => x .bacc + (relu (x .acc+x .save-x .h) - relu (-x .acc+x .save-x .h))
  | j => x j

private theorem on_port {p : ℕ} (P : Ports p) (v : Vec p) (i : Wire) :
    Groups.eval (callerGroup P) v (P i) = step (v ∘ P) i := by
  change dot (extend P (lin P) basis (P i)) v + dot (extend P nl (fun _ => 0) (P i)) (fun k => relu (dot ((callerGroup P).C k) v)) = _
  rw [extend_at,extend_at]
  cases i <;> simp [lin,nl,step,callerGroup]

private theorem off_port {p : ℕ} (P : Ports p) (v : Vec p) (i : Fin p)
    (hi : ¬ ∃ j, P j = i) : Groups.eval (callerGroup P) v i = v i := by
  change dot (extend P (lin P) basis i) v + dot (extend P nl (fun _ => 0) i) _ = _
  simp [extend,hi]

def params (s t : ℕ) : List (Fin 4) :=
  frame s.bits.reverse ++ frame t.bits.reverse

noncomputable def entry (s t : ℕ) (tail : List (Fin 4)) (acc issue : ℝ) : View
  | .h => 1
  | .issue => issue
  | .param => Stack.encode (params s t)
  | .req => Stack.encode PrepareSlots.requestWord
  | .ret => Stack.encode tail
  | .round => Stack.encode (frame [])
  | .acc => acc
  | _ => 0

private noncomputable def issued (s t : ℕ) (tail : List (Fin 4)) (acc : ℝ) : View
  | .h | .save => 1
  | .param => Stack.encode (params s t)
  | .req => Stack.encode (requestWord [true] s t)
  | .ret => Stack.encode (ratioSymbol :: tail)
  | .round => Stack.encode (frame [true])
  | .acc => acc
  | _ => 0

noncomputable def saved (s t : ℕ) (tail : List (Fin 4)) (acc : ℝ) : View
  | .h | .prep => 1
  | .param => Stack.encode (params s t)
  | .req | .breq => Stack.encode (requestWord [true] s t)
  | .ret | .bret => Stack.encode (ratioSymbol :: tail)
  | .round | .bround => Stack.encode (frame [true])
  | .acc | .bacc => acc
  | _ => 0

private theorem enc (word : List (Fin 4)) : 0 ≤ Stack.encode word ∧ Stack.encode word ≤ 1 := by
  exact ⟨(Stack.encode_bounds word).1, (Stack.encode_bounds word).2.trans (by norm_num [Stack.cap,Stack.base])⟩

private theorem cut (a : ℝ) (h : a ≤ 1) : relu (a-1) = 0 := by
  exact max_eq_right (by linarith)
private theorem pass (a : ℝ) (h : 0 ≤ a) : relu a = a := max_eq_left h
private theorem signedPass (a : ℝ) : relu a - relu (-a) = a := by
  by_cases h : 0 ≤ a
  · rw [pass _ h,show relu (-a) = 0 from max_eq_right (by linarith)]; ring
  · rw [show relu a = 0 from max_eq_right (le_of_not_ge h),pass _ (by linarith)]; ring

private theorem idle_step (s t : ℕ) (tail : List (Fin 4)) (a : ℝ) (ha : a ∈ Set.Icc (-1) 1) :
    step (entry s t tail a 0) = entry s t tail a 0 := by
  funext j
  cases j <;> simp [step,entry,cut _ (enc _).2,cut _ ha.2,cut (-a) (by linarith [ha.1])]

private theorem issue_step (s t : ℕ) (tail : List (Fin 4)) (a : ℝ) (ha : a ∈ Set.Icc (-1) 1) :
    step (entry s t tail a 1) = issued s t tail a := by
  funext j
  cases j <;> simp [step,entry,issued,cut _ (enc _).2,cut _ ha.2,cut (-a) (by linarith [ha.1]),
    pass _ (enc _).1] <;>
    norm_num [params,requestWord,Stack.encode,ratioSymbol,Stack.base,Stack.digit,frame,
      F4ReciprocalBitStream.recordBit,PrepareSlots.requestWord,Fin.coe_ofNat_eq_mod,List.append_assoc] <;> ring

private theorem save_step (s t : ℕ) (tail : List (Fin 4)) (a : ℝ) :
    step (issued s t tail a) = saved s t tail a := by
  funext j
  cases j <;> simp [step,issued,saved,cut _ (enc _).2,pass _ (enc _).1,signedPass]
  norm_num [Stack.encode,Stack.base,Stack.digit,frame,F4ReciprocalBitStream.recordBit,
      Fin.coe_ofNat_eq_mod]

private abbrev pc {p : ℕ} (D : Layout p) (q : Fin 15) := PrepareSlots.pc (ReturnSlots.pl D) q

/-- Address restrictions only. The caller clocks, accumulator and carrier are shared
with the digit loop; caller outputs avoid the loop's mutable tape and temporary cells. -/
structure Wiring {p : ℕ} (D : Layout p) (q issue : Fin 15) (P : Ports p) : Prop where
  clock : P .issue = pc D issue
  carrier : P .h = DivisionConsumer.h D
  accumulator : P .acc = omegaSlot D 22
  disjointPC : ∀ j, P j ≠ pc D q
  disjointCells : ∀ j i, i ∈ ([4,5,6,7,8,18] : List (Fin 40)) → P j ≠ omegaSlot D i

private theorem run_keep {p : ℕ} {D : Layout p} {q issue : Fin 15} {P : Ports p}
    (w : Wiring D q issue P) (hne : q ≠ issue) (v : Vec p)
    (hu : v (DivisionConsumer.h D) = 1) (k : ℕ) (j : Wire)
    (hj : j ≠ .issue) (hacc : j ≠ .acc) :
    (Groups.run (RuntimeF5.markedGroups D q issue))^[k] v (P j) = v (P j) := by
  have hP {a b : Wire} (h : a ≠ b) : P a ≠ P b := fun e => h (P.injective e)
  have hi : P j ≠ pc D issue := by rw [← w.clock]; exact hP hj
  have ha : P j ≠ omegaSlot D 22 := by rw [← w.accumulator]; exact hP hacc
  rw [(RuntimeF5.marked_same D q issue hne v hu k).1 _ hi]
  exact RuntimeF5.keep_run D q v hu _ (w.disjointCells j 4 (by decide))
    (w.disjointCells j 5 (by decide)) (w.disjointCells j 6 (by decide)) (w.disjointCells j 7 (by decide))
    ha (w.disjointPC j) k

private theorem entry_with (s t : ℕ) (tail : List (Fin 4)) (a b a' b' : ℝ) (j : Wire)
    (ha : j ≠ .acc) (hb : j ≠ .issue) : entry s t tail a b j = entry s t tail a' b' j := by
  cases j <;> trivial

/-- One unchanged list of four groups throughout the digit, ISSUE and SAVE passes. -/
noncomputable def groups {p : ℕ} (D : Layout p) (q issue : Fin 15) (P : Ports p) :=
  callerGroup P :: RuntimeF5.markedGroups D q issue

private theorem quiet {p : ℕ} (P : Ports p) (v : Vec p) {s t : ℕ} {tail : List (Fin 4)}
    (hv : v ∘ P = entry s t tail 0 0) : Groups.eval (callerGroup P) v = v := by
  funext i
  by_cases h : ∃ j, P j = i
  · obtain ⟨j,rfl⟩ := h
    rw [on_port,hv,idle_step _ _ _ _ (by norm_num)]
    exact (congrFun hv j).symm
  · exact off_port P v i h

private theorem preserve_finished {p : ℕ} {D : Layout p} {q issue : Fin 15} {P : Ports p}
    (w : Wiring D q issue P) (v : Vec p) (neg : Bool) (y mag acc : ℝ)
    (hv : RuntimeF5.Row D q v [] neg false y mag acc) (h5 : v (omegaSlot D 5) = 0)
    (h6 : v (omegaSlot D 6) = 0) :
    let u := Groups.eval (callerGroup P) v
    RuntimeF5.Row D q u [] neg false y mag acc ∧ u (omegaSlot D 5) = 0 ∧ u (omegaSlot D 6) = 0 := by
  intro u
  have hk (i : Fin 40) (h : i ∈ ([4,5,6,7,8,18] : List (Fin 40))) : u (omegaSlot D i) = v (omegaSlot D i) :=
    off_port P v _ (fun ⟨j,hj⟩ => w.disjointCells j i h hj)
  have hp : u (pc D q) = v (pc D q) := off_port P v _ (fun ⟨j,hj⟩ => w.disjointPC j hj)
  have hc : u (DivisionConsumer.h D) = v (DivisionConsumer.h D) := by rw [← w.carrier]; exact on_port P v .h
  have ha : u (omegaSlot D 22) = v (omegaSlot D 22) := by rw [← w.accumulator]; exact on_port P v .acc
  exact ⟨⟨hc.trans hv.carrier,(hk 4 (by decide)).trans hv.word,(hk 8 (by decide)).trans hv.sign,
    hp.trans hv.pc,(hk 18 (by decide)).trans hv.source,(hk 7 (by decide)).trans hv.partialProduct,
    ha.trans hv.accumulator⟩,(hk 5 (by decide)).trans h5,(hk 6 (by decide)).trans h6⟩

private theorem magBound (bits : List Bool) (y : ℝ) (hy : y ∈ Set.Icc 0 1) :
    y * (valueLE bits : ℝ) / (2 : ℝ)^bits.length ∈ Set.Icc 0 1 := by
  have h : (valueLE bits : ℝ) ≤ (2 : ℝ)^bits.length := by exact_mod_cast (valueLE_lt_pow bits).le
  constructor
  · exact div_nonneg (mul_nonneg hy.1 (Nat.cast_nonneg _)) (by positivity)
  · rw [div_le_iff₀ (by positivity : 0 < (2 : ℝ)^bits.length),one_mul]
    exact (mul_le_mul_of_nonneg_right hy.2 (Nat.cast_nonneg _)).trans (by simpa using h)

private theorem pass_eq {p : ℕ} (D : Layout p) (q issue : Fin 15) (P : Ports p) (v : Vec p) :
    Groups.run (groups D q issue P) v =
    Groups.run (RuntimeF5.markedGroups D q issue) (Groups.eval (callerGroup P) v) := rfl

private theorem iterate_match {α : Type*} (g f : α → α) (v : α) (n : ℕ)
    (h : ∀ k < n, g (f^[k] v) = f (f^[k] v)) : g^[n] v = f^[n] v := by
  induction n with
  | zero => rfl
  | succ k ih =>
    exact (Function.iterate_succ_apply' g k v).trans
      ((congrArg g (ih (fun i hi => h i (by omega)))).trans ((h k (by omega)).trans
        (Function.iterate_succ_apply' f k v).symm))

private theorem iterate_after_two {α : Type*} (f : α → α) (v z a b : α) (k : ℕ)
    (hz : f^[k] v = z) (ha : f z = a) (hb : f a = b) : f^[k+1+1] v = b :=
  (Function.iterate_succ_apply' f (k+1) v).trans
    ((congrArg f ((Function.iterate_succ_apply' f k v).trans ((congrArg f hz).trans ha))).trans hb)

private theorem before_exit {p : ℕ} (D : Layout p) (q issue : Fin 15) (P : Ports p)
    (w : Wiring D q issue P) (hne : q ≠ issue) (v : Vec p) (bits : List Bool) (neg : Bool)
    (y : ℝ) (hy : y ∈ Set.Icc 0 1) (s t : ℕ) (tail : List (Fin 4))
    (hrow : RuntimeF5.Row D q v bits neg true y 0 0) (hin : v ∘ P = entry s t tail 0 0) :
    (Groups.run (groups D q issue P))^[bits.length+1] v =
    (Groups.run (RuntimeF5.markedGroups D q issue))^[bits.length+1] v := by
  apply iterate_match
  intro k hk
  let z := (Groups.run (RuntimeF5.markedGroups D q issue))^[k] v
  have h := RuntimeF5.marked_prefix D q issue hne v bits neg y 0 0 hy (by norm_num) hrow k (by omega)
  have hv : z ∘ P = entry s t tail 0 0 := by
    funext j
    change z (P j) = _
    by_cases hi : j = .issue
    · subst j
      rw [w.clock]
      exact h.2.1.trans ((congrArg v w.clock.symm).trans (congrFun hin .issue))
    by_cases hc : j = .acc
    · subst j; rw [w.accumulator]; exact h.2.2
    exact (run_keep w hne v hrow.carrier k j hi hc).trans (congrFun hin j)
  exact (pass_eq D q issue P z).trans (congrArg _ (quiet P z hv))

private theorem active_exit_view {p : ℕ} (D : Layout p) (q issue : Fin 15) (P : Ports p)
    (w : Wiring D q issue P) (hne : q ≠ issue) (v : Vec p) (k : ℕ)
    (hu : v (DivisionConsumer.h D) = 1) (s t : ℕ) (tail : List (Fin 4)) (a : ℝ)
    (hin : v ∘ P = entry s t tail 0 0)
    (hI : (Groups.run (RuntimeF5.markedGroups D q issue))^[k] v (pc D issue) = v (pc D issue) + 1)
    (hA : (Groups.run (RuntimeF5.markedGroups D q issue))^[k] v (omegaSlot D 22) = a) :
    ((Groups.run (RuntimeF5.markedGroups D q issue))^[k] v) ∘ P = entry s t tail a 1 := by
  funext j
  change (Groups.run (RuntimeF5.markedGroups D q issue))^[k] v (P j) = _
  by_cases hi : j = .issue
  · subst j
    have h0 : v (pc D issue) = 0 := (congrArg v w.clock.symm).trans (congrFun hin .issue)
    rw [w.clock]
    exact hI.trans (by rw [h0,zero_add]; rfl)
  by_cases hc : j = .acc
  · subst j; rw [w.accumulator]; exact hA
  exact (run_keep w hne v hu _ j hi hc).trans ((congrFun hin j).trans (entry_with s t tail 0 0 a 1 j hc hi))

private theorem after_exit {p : ℕ} (D : Layout p) (q issue : Fin 15) (P : Ports p)
    (w : Wiring D q issue P) (hne : q ≠ issue) (z : Vec p) (neg : Bool) (y value a : ℝ)
    (hy : y ∈ Set.Icc 0 1) (hm : value ∈ Set.Icc 0 1) (ha : a ∈ Set.Icc (-1) 1)
    (hr : RuntimeF5.Row D q z [] neg false y value a) (h5 : z (omegaSlot D 5) = 0)
    (h6 : z (omegaSlot D 6) = 0) (s t : ℕ) (tail : List (Fin 4))
    (hz : z ∘ P = entry s t tail a 1) :
    let g := Groups.run (groups D q issue P)
    (g (g z)) ∘ P = saved s t tail a ∧ g (g z) (omegaSlot D 22) = a := by
  intro g
  let a₁ := Groups.eval (callerGroup P) z
  let a₂ := Groups.eval (callerGroup P) a₁
  have first := preserve_finished w z neg y value a hr h5 h6
  have second := preserve_finished w a₁ neg y value a first.1 first.2.1 first.2.2
  have first_eq : g z = a₁ := (pass_eq D q issue P z).trans
    (RuntimeF5.marked_idle D q issue hne a₁ neg y value a hy hm first.1 first.2.1 first.2.2)
  have second_eq : g a₁ = a₂ := (pass_eq D q issue P a₁).trans
    (RuntimeF5.marked_idle D q issue hne a₂ neg y value a hy hm second.1 second.2.1 second.2.2)
  have h₁ : a₁ ∘ P = issued s t tail a := by
    funext j; exact (on_port P z j).trans (by rw [hz,issue_step _ _ _ _ ha])
  have h₂ : a₂ ∘ P = saved s t tail a := by
    funext j; exact (on_port P a₁ j).trans (by rw [h₁,save_step])
  rw [first_eq,second_eq]
  exact ⟨h₂,second.1.accumulator⟩

theorem saved_run {p : ℕ} (D : Layout p) (q issue : Fin 15) (P : Ports p)
    (w : Wiring D q issue P) (hne : q ≠ issue) (v : Vec p) (bits : List Bool) (neg : Bool)
    (y : ℝ) (hy : y ∈ Set.Icc 0 1) (s t : ℕ) (tail : List (Fin 4))
    (hrow : RuntimeF5.Row D q v bits neg true y 0 0) (hin : v ∘ P = entry s t tail 0 0) :
    let value := y * (valueLE bits : ℝ)/(2 : ℝ)^bits.length
    let a := if neg then -value else value
    let u := (Groups.run (groups D q issue P))^[bits.length+3] v
    u ∘ P = saved s t tail a ∧ u (omegaSlot D 22) = a := by
  intro value a u
  let f := Groups.run (RuntimeF5.markedGroups D q issue)
  let g := Groups.run (groups D q issue P)
  let k := bits.length+1
  let z := f^[k] v
  have hm := magBound bits y hy
  have ha : a ∈ Set.Icc (-1) 1 := by
    cases neg <;> simp only [a,Bool.false_eq_true,if_false,if_true] <;> constructor <;> linarith [hm.1,hm.2]
  have h := RuntimeF5.marked_run D q issue hne v bits neg y 0 hy hrow
  have hr : RuntimeF5.Row D q z [] neg false y value a := by simpa only [zero_add] using h.1
  have ht := RuntimeF5.marked_exit_tags D q issue hne v bits neg y 0 hy hrow
  have hv := active_exit_view D q issue P w hne v k hrow.carrier s t tail a hin h.2 hr.accumulator
  have hfinal := after_exit D q issue P w hne z neg y value a hy hm ha hr ht.1 ht.2 s t tail hv
  have hz : g^[k] v = z := before_exit D q issue P w hne v bits neg y hy s t tail hrow hin
  have reach : u = g (g z) := iterate_after_two g v z (g z) (g (g z)) k hz rfl rfl
  rw [reach]
  exact hfinal

/-- Digital data are read only from the entry tape and live registers. -/
theorem physical_run {p H d τ : ℕ} (D : Layout p) (q issue : Fin 15) (P : Ports p)
    (w : Wiring D q issue P) (hne : q ≠ issue) (hH : 0 < H) (eps K : ℚ) (heps : 0 < eps)
    (hK : 0 < K) (heads : Fin H → Head p d)
    (st : FeedbackPrefix.State (F4FixedFeedbackSchedule.MultiHeadPhysical.network
      (Nat.zero_lt_of_lt (DivisionConsumer.h D).isLt) hH eps K heps heads (groups D q issue P)) τ)
    (v : Vec p) (scale : ℝ) (hp : 0 < scale) (hhidden : st.hidden = scale • pair v)
    (bits : List Bool) (neg : Bool) (y : ℝ) (hy : y ∈ Set.Icc 0 1)
    (s t : ℕ) (tail : List (Fin 4)) (hrow : RuntimeF5.Row D q v bits neg true y 0 0)
    (hin : v ∘ P = entry s t tail 0 0) :
    let value := y * (valueLE bits : ℝ)/(2 : ℝ)^bits.length
    let a := if neg then -value else value
    let k := bits.length+3
    let net := F4FixedFeedbackSchedule.MultiHeadPhysical.network
      (Nat.zero_lt_of_lt (DivisionConsumer.h D).isLt) hH eps K heps heads (groups D q issue P)
    let post := Prefill.continueRun net st k
    ∃ (c : ℝ) (out : Vec p), 0 < c ∧ post.hidden = c • pair out ∧
      out ∘ P = saved s t tail a ∧ out (omegaSlot D 22) = a ∧
      readRequest (requestWord [true] s t) = some ⟨1,s,t,[]⟩ ∧
      (∀ (i : Fin net.length) (head : Fin H) (j : Fin τ),
        CausalNetwork.cacheAt net post.caches i head (j.castAdd k) =
        CausalNetwork.cacheAt net st.caches i head j) := by
  intro value a k net post
  let out := (Groups.run (groups D q issue P))^[k] v
  have h := saved_run D q issue P w hne v bits neg y hy s t tail hrow hin
  obtain ⟨c,hc,hv⟩ := F4FixedFeedbackSchedule.MultiHeadPhysical.continue_pair
    (Nat.zero_lt_of_lt (DivisionConsumer.h D).isLt) hH eps K heps heads hK (groups D q issue P)
    st hp v hhidden k
  exact ⟨c,out,hc,hv,h.1,h.2,by simpa [F4ReciprocalBitStream.valueLE] using readRequest_word [true] s t [],
    F4FixedFeedbackSchedule.Physical.continue_frozen net st k⟩

private def temporary {p : ℕ} (D : Layout p) (i : Fin 4) : Fin p :=
  ReturnSlots.work D ⟨i.val,by
    have h : 75 ≤ ReturnSlots.width D := NoPELayout.firstWork_high (ReturnSlots.nl D)
    have := i.isLt
    omega⟩

/-- The four caller-only working cells occupy offsets 0–3 in the return correction bank. -/
def address {p : ℕ} (D : Layout p) : Wire → Fin p
  | .h => DivisionConsumer.h D
  | .issue => pc D 9
  | .save => pc D 5
  | .prep => pc D 6
  | .param => temporary D 0
  | .req => NoPELayout.dreq (ReturnSlots.nl D)
  | .ret => NoPELayout.dret (ReturnSlots.nl D)
  | .round => temporary D 1
  | .acc => omegaSlot D 22
  | .breq => PrepareSlots.shadow (ReturnSlots.pl D) 2
  | .bret => PrepareSlots.shadow (ReturnSlots.pl D) 1
  | .bround => temporary D 2
  | .bacc => temporary D 3

private def addressNat (b c d s a : ℕ) : Wire → ℕ
  | .h => 0
  | .issue => b+9
  | .save => b+5
  | .prep => b+6
  | .req => b+c+2
  | .ret => b+c+1
  | .breq => b+c+d+2
  | .bret => b+c+d+1
  | .acc => b+c+d+s+22
  | .param => 3*(b+c+d+s+a)+17
  | .round => 3*(b+c+d+s+a)+17+1
  | .bround => 3*(b+c+d+s+a)+17+2
  | .bacc => 3*(b+c+d+s+a)+17+3

private theorem address_val {p : ℕ} (D : Layout p) (j : Wire) :
    let L := ReturnSlots.nl D
    (address D j).val = addressNat (24+L.base.states) L.base.controls L.digitalCount L.shadowCount L.analogCount j := by
  cases j <;> rfl

private theorem addressNat_inj {b c d s a : ℕ} (hb : 0 < b) (hc : 15 ≤ c) (hd : 3 ≤ d)
    (hs : 6 ≤ s) (ha : 40 ≤ a) : Function.Injective (addressNat b c d s a) := by
  intro j k h
  cases j <;> cases k <;> first | rfl | (exfalso; simp only [addressNat] at h; omega)

def ports {p : ℕ} (D : Layout p) : Ports p :=
  ⟨address D,by
    intro j k h
    have hv := congrArg Fin.val h
    rw [address_val,address_val] at hv
    exact addressNat_inj (by omega : 0 < 24+(ReturnSlots.nl D).base.states) (ReturnSlots.pl D).controls
      (ReturnSlots.nl D).digital_ge (ReturnSlots.pl D).shadows.ge (ReturnSlots.nl D).analog_ge hv⟩

private theorem addressNat_pc {b c d s a q : ℕ} (hb : 0 < b) (hc : 15 ≤ c) (hq : q < 15)
    (h5 : q ≠ 5) (h6 : q ≠ 6) (h9 : q ≠ 9) (j : Wire) : addressNat b c d s a j ≠ b+q := by
  cases j <;> simp [addressNat] <;> omega

private theorem addressNat_omega {b c d s a i : ℕ} (hb : 0 < b) (hc : 15 ≤ c) (hd : 3 ≤ d)
    (hs : 6 ≤ s) (ha : 40 ≤ a) (hi : i < 40) (hne : i ≠ 22) (j : Wire) :
    addressNat b c d s a j ≠ b+c+d+s+i := by
  cases j <;> simp [addressNat] <;> omega

theorem wiring {p : ℕ} (D : Layout p) (q : Fin 15) (h5 : q ≠ 5) (h6 : q ≠ 6) (h9 : q ≠ 9) :
    Wiring D q 9 (ports D) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro j h
    have he := congrArg Fin.val h
    change (address D j).val = 24+(ReturnSlots.nl D).base.states+q.val at he
    rw [address_val] at he
    exact addressNat_pc (by omega) (ReturnSlots.pl D).controls q.isLt
      (fun h => h5 (Fin.ext h)) (fun h => h6 (Fin.ext h)) (fun h => h9 (Fin.ext h)) j he
  · intro j i hi h
    have he := congrArg Fin.val h
    let L := ReturnSlots.nl D
    change (address D j).val = 24+L.base.states+L.base.controls+L.digitalCount+L.shadowCount+i.val at he
    rw [address_val] at he
    have hn : i.val ≠ 22 := by
      intro heq
      have h22 : i = 22 := Fin.ext heq
      subst i
      exact (by decide : (22 : Fin 40) ∉ ([4,5,6,7,8,18] : List (Fin 40))) hi
    exact addressNat_omega (by omega) (ReturnSlots.pl D).controls L.digital_ge
      (ReturnSlots.pl D).shadows.ge L.analog_ge i.isLt hn j he

open ComputedMomentAccumulator DecodePrecisionSchedule

theorem generated_signed_value {p n : ℕ} (D : Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (y : ℝ) :
    let records := GeneratedLoaderMomentRecords.records p eps K (n+1)
    let z := coefficientInteger records 0
    let k := MomentCoefficientProgram.precision (coefficientTolerance (n+2)) + accumulatorBits p (n+2)
    let bits := magnitudeBits k z.natAbs
    let mag := y * (valueLE bits : ℝ)/(2 : ℝ)^bits.length
    (if decide (z < 0) then -mag else mag) = ComputedMomentAccumulator.acc p records (fun _ => y) 1 := by
  intro records z k bits mag
  let neg := decide (z < 0)
  have h := generatedMagnitude_value (n := n) (ReturnSlots.nl D).base.reader.base eps K heps hK
  change (if neg then (-1 : ℝ) else 1) * ((valueLE bits : ℝ)/(2 : ℝ)^bits.length) =
    (computedCoeff records 0 : ℝ)/(2 : ℝ)^(accumulatorBits p (n+2)) at h
  change (if neg then -mag else mag) = _
  simp only [ComputedMomentAccumulator.acc,MomentAccPrefix.acc,zero_add]
  rw [show (computedCoeff records 0 : ℝ)*y/(2 : ℝ)^(accumulatorBits p (n+2)) =
    ((computedCoeff records 0 : ℝ)/(2 : ℝ)^(accumulatorBits p (n+2)))*y by ring,← h]
  cases neg <;> simp [mag] <;> ring

/-- The first generated coefficient word drives the actual signed update before the
next request is written. The input working stack supplies the two scheduled
parameter frames; its content and the old zero request/counter are entry data. -/
theorem first_positive {p n H d τ : ℕ} (D : Layout p) (q : Fin 15) (hq5 : q ≠ 5)
    (hq6 : q ≠ 6) (hq9 : q ≠ 9) (hH : 0 < H) (eps K : ℚ) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) (heads : Fin H → Head p d)
    (st : FeedbackPrefix.State (F4FixedFeedbackSchedule.MultiHeadPhysical.network
      (Nat.zero_lt_of_lt (DivisionConsumer.h D).isLt) hH eps K heps heads (groups D q 9 (ports D))) τ)
    (v : Vec p) (scale y : ℝ) (hscale : 0 < scale) (hpair : st.hidden = scale • pair v)
    (hy : y ∈ Set.Icc 0 1) (tail : List (Fin 4))
    (hrow : let records := GeneratedLoaderMomentRecords.records p eps K (n+1)
            let z := coefficientInteger records 0
            let k := MomentCoefficientProgram.precision (coefficientTolerance (n+2)) + accumulatorBits p (n+2)
            RuntimeF5.Row D q v (magnitudeBits k z.natAbs) (decide (z < 0)) true y 0 0)
    (hin : v ∘ (ports D) = entry (3+Nat.clog 2 (n+2)) (queryBits p (n+2)) tail 0 0) :
    let records := GeneratedLoaderMomentRecords.records p eps K (n+1)
    let z := coefficientInteger records 0
    let k := MomentCoefficientProgram.precision (coefficientTolerance (n+2)) + accumulatorBits p (n+2)
    let passes := (magnitudeBits k z.natAbs).length + 3
    let s := 3+Nat.clog 2 (n+2)
    let t := queryBits p (n+2)
    let a := ComputedMomentAccumulator.acc p records (fun _ => y) 1
    let net := F4FixedFeedbackSchedule.MultiHeadPhysical.network
      (Nat.zero_lt_of_lt (DivisionConsumer.h D).isLt) hH eps K heps heads (groups D q 9 (ports D))
    let post := Prefill.continueRun net st passes
    ∃ (c : ℝ) (out : Vec p), 0 < c ∧ post.hidden = c • pair out ∧
      out ∘ (ports D) = saved s t tail a ∧ out (omegaSlot D 22) = a ∧
      out (NoPELayout.dreq (ReturnSlots.nl D)) = Stack.encode (requestWord [true] s t) ∧
      out (PrepareSlots.shadow (ReturnSlots.pl D) 2) = Stack.encode (requestWord [true] s t) ∧
      out (NoPELayout.dret (ReturnSlots.nl D)) = Stack.encode (ratioSymbol :: tail) ∧
      out (PrepareSlots.shadow (ReturnSlots.pl D) 1) = Stack.encode (ratioSymbol :: tail) ∧
      out (PrepareSlots.pc (ReturnSlots.pl D) 6) = 1 ∧
      readRequest (requestWord [true] s t) = some ⟨1,s,t,[]⟩ ∧
      (∀ (i : Fin net.length) (head : Fin H) (j : Fin τ),
        CausalNetwork.cacheAt net post.caches i head (j.castAdd passes) =
        CausalNetwork.cacheAt net st.caches i head j) := by
  intro records z k passes s t a net post
  obtain ⟨c,out,hc,hp,hout,hacc,hrequest,hcache⟩ := physical_run D q 9 (ports D)
    (wiring D q hq5 hq6 hq9) hq9 hH eps K heps hK.1 heads st v scale hscale hpair
    (magnitudeBits k z.natAbs) (decide (z < 0)) y hy s t tail hrow hin
  have hval := generated_signed_value (n := n) D eps K heps hK y
  change (if decide (z < 0) then -_ else _) = a at hval
  rw [hval] at hout hacc
  exact ⟨c,out,hc,hp,hout,hacc,congrFun hout .req,congrFun hout .breq,congrFun hout .ret,
    congrFun hout .bret,congrFun hout .prep,hrequest,hcache⟩

end Coconut.F1ReturnToNextRequest.F5Outer

namespace Coconut.F1ReturnToNextRequest.SharedPC6

open F4ReturnInitPC F4ReturnInitPC.Reference
open ReturnSlots DispatchMergeBudget
open DispatchMergeNetwork (result)
local notation "ratio" => ratioPC
local notation "θ" => (23/100 : ℚ)
private theorem initial_phase_guard {p : ℕ} (L : Layout p) (v : Vec p)
    (hv : v (SampleSlots.reg (sl L) 0) = 1) (j : ℕ) (hj : j ≤ 5) :
    (6 : Fin 15) ≠ PreparePrefix.nextPC j ∨
      PreparePrefix.run (pl L) v j (IssueRow.req L) = Stack.encode PrepareSlots.requestWord := by
  by_cases heq : j = 2
  · right
    subst j
    change PrepareSource.target (pl L) 1 (PrepareSource.target (pl L) 0 _)
      (NoPELayout.dreq (nl L)) = _
    simp only [NoPELayout.dreq, PrepareData.target_digital, Fin.reduceEq,
      false_and, if_false, and_self, if_true, PrepareSlots.requestCode_cast]
    change Stack.encode PrepareSlots.requestWord * v (SampleSlots.reg (sl L) 0) = _
    rw [hv, mul_one]
  · left
    interval_cases j <;> first | decide | contradiction

set_option maxHeartbeats 900000 in
theorem raw_prior_guard {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool)
    (k : ℕ) (hk : k < DispatchMergeReadEntry.steps p + 3) :
    let K := gain L θ eps ratio
    let bs := DispatchMergeNetwork.network L eps K c θ ratio heps
    let x := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
    let s := Prefill.continueRun bs (Prefill.prefill bs seed x) k
    ∃ a : ℝ, ∃ v : Vec p, 0 < a ∧ result L eps K c θ ratio heps s = a • pair v ∧
      WaitClock.Box v ∧ v (ReturnSource.reg (pl L) 0) = 1 ∧ (v (PrepareSlots.pc (pl L) 6) = 0 ∨ v (IssueRow.req L) = Stack.encode PrepareSlots.requestWord) := by
  let K := gain L θ eps ratio
  let bs := DispatchMergeNetwork.network L eps K c θ ratio heps
  let x := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
  let init := Prefill.prefill bs seed x
  let s (j : ℕ) := Prefill.continueRun bs init j
  let m := SeedCounter.rounds p 0
  let e := DispatchMergeReadEntry.steps p
  have hlen : e = (m+9)+(m+2) := rfl
  change ∃ a : ℝ, ∃ v : Vec p, 0 < a ∧ result L eps K c θ ratio heps (s k) = a • pair v ∧
    WaitClock.Box v ∧ v (ReturnSource.reg (pl L) 0) = 1 ∧ (v (PrepareSlots.pc (pl L) 6) = 0 ∨ v (IssueRow.req L) = Stack.encode PrepareSlots.requestWord)
  have hK : 0 < K := gain_pos L θ eps ratio heps
  have h10 : 6 < (rl L).base.base.base.controls := lt_of_lt_of_le (by decide : 6 < 15) (pl L).controls
  have inactive (j : ℕ) (v : Vec p) {a : ℝ} (ha : 0 < a) (he : (s j).hidden = a • pair v)
      (hr : Initialization.Ready (nl L).base v) (hC : v (SampleSlots.reg (sl L) 9) = 0) :
      ∃ b : ℝ, 0 < b ∧ result L eps K c θ ratio heps (s j) = b • pair v := by
    let b := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v
    refine ⟨b, BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ha v) v, ?_⟩
    change tailInput (t := n+2+j) (sl L) eps K c heps (DispatchMergeCommit.groups L θ ratio) (s j).caches (s j).hidden = _
    rw [he]
    exact tailInput_inactive (t := n+2+j) (sl L) eps K c heps hK (DispatchMergeCommit.groups L θ ratio) (s j).caches
      (DispatchMergeNetwork.continue_heads L eps K c θ ratio heps seed x j) v hr hC ha
  have domainState (j : ℕ) (v : Vec p) {a : ℝ} (ha : 0 < a) (he : (s j).hidden = a • pair v)
      (q : Fin 15) (hq : (6 : Fin 15) ≠ q ∨ v (IssueRow.req L) = Stack.encode PrepareSlots.requestWord) (hv : PrepareData.State (pl L) q v) :
      ∃ b : ℝ, ∃ w : Vec p, 0 < b ∧ result L eps K c θ ratio heps (s j) = b • pair w ∧
        WaitClock.Box w ∧ w (ReturnSource.reg (pl L) 0) = 1 ∧ (w (PrepareSlots.pc (pl L) 6) = 0 ∨ w (IssueRow.req L) = Stack.encode PrepareSlots.requestWord) := by
    obtain ⟨b, hb, hresult⟩ := inactive j v ha he hv.initialized (hv.idle 9 (by decide))
    refine ⟨b, v, hb, hresult, hv.box, hv.carrier, ?_⟩
    rcases hq with hq | legacy
    · exact Or.inl ((PrepareData.control_pc _ v q hv.control 6).trans (if_neg hq))
    · exact Or.inr legacy
  have compose (i j : ℕ) : (Prefill.continueRun bs (s i) j).hidden = (s (i+j)).hidden :=
    FeedbackComposition.observe_eq bs (fun _ state => state.hidden) (Nat.add_assoc _ _ _) _ _
      (FeedbackComposition.continue_add bs init i j)
  by_cases h0 : k = 0
  · subst k
    let v := BootTransition.profile (nl L) c (BosRead.fingerprint (n+1)) true
    obtain ⟨a, ha, he⟩ := DispatchMergeInput.prefill_profile (n := n+1) L eps K c θ ratio heps hK hc seed
      (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)
    obtain ⟨b, hb, hresult⟩ := inactive 0 v ha he (DispatchMergeCompatible.profile_initialized L c _ true)
      (BootSampleFlow.profile_idle (sl L) c _ true 9 (by decide))
    exact ⟨b, v, hb, hresult, UnifiedInput.profile_box (sl L) c _ true hc (UnifiedInput.fingerprint_box _),
      BootTransition.profile_front (nl L) c _ true 0,
      Or.inl (ReturnInput.profile_inactive L c _ true 6 (by decide) (by decide))⟩
  by_cases h1 : k = 1
  · subst k
    obtain ⟨a, ha, he⟩ := DispatchMergeInput.raw_sample_entry (n := n+1) L eps K c ratio heps hK hc seed
      (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)
    exact domainState 1 _ ha he 8 (Or.inl (by decide)) (PrepareSample.first_state (pl L) c (n+1) hc)
  by_cases h7 : k ≤ 7
  · let j := k-2
    have hkj : k = 2+j := by dsimp [j]; omega
    obtain ⟨a, ha, _, _, _, he, hv⟩ := DispatchMergePrefixScale.word_prefix L eps c ratio heps hc hn seed bits j (by omega)
    have hj := initial_phase_guard L (PrepareSample.second (pl L) c (n+1))
      (PrepareSample.second_state (pl L) c hc (by omega : 3 ≤ n+1)).carrier j (by omega)
    rw [hkj]
    exact domainState (2+j) _ ha.1 he _ hj hv
  by_cases hm : k ≤ m+8
  · let j := k-8
    have hkj : k = 8+j := by dsimp [j]; omega
    obtain ⟨a, ha, _, _, _, he, hv⟩ := DispatchMergeSeedScale.raw_loop L eps c ratio heps hc hn seed bits j (by omega)
    rw [hkj]
    exact domainState (8+j) _ ha.1 he 14 (Or.inl (by decide)) hv
  by_cases hinit : k = m+9
  · obtain ⟨a, ha, _, _, _, he, _, hv⟩ := DispatchMergeSeedScale.raw_prepared L eps c ratio heps hc hn seed bits
    rw [hinit]
    exact domainState (m+9) _ ha.1 he 7 (Or.inl (by decide)) hv
  by_cases hwait : k < e
  · let j := k - (m+9) - 1
    have hkj : k = (m+9)+(j+1) := by dsimp [j]; omega
    have hj : j ≤ m := by omega
    obtain ⟨a, ha, _, _, _, he, hv, hstate⟩ := DispatchMergeSeedScale.raw_prepared L eps c ratio heps hc hn seed bits
    obtain ⟨b, hb, _, hrun, _⟩ := DispatchMergeWaitScale.simulation L eps c θ ratio heps (s (m+9))
      (DispatchMergeNetwork.continue_heads L eps K c θ ratio heps seed x (m+9)) _ hv hstate.box hstate.control
      ha he j (by omega)
    let v := WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L.base c n)) j
    have hw : WaitState.Waiting (sl L) (m-j) v :=
      WaitFeedback.run_wait (sl L) (m-j) j _ (by
        rw [Nat.sub_add_cancel hj]
        exact ReadyNetwork.prepared_waiting (rl L) _ _ hv)
    have hpc : v (PrepareSlots.pc (pl L) 6) = 0 := by
      change WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L.base c n)) j
        (ReadySlots.control (rl L) ⟨6, h10⟩) = 0
      rw [ReadyFeedback.canonical_controls]
      norm_num
    obtain ⟨d, hd, hresult⟩ := inactive k v hb.1
      (by rw [hkj, ← compose (m+9) (j+1)]; exact hrun) hw.ready hw.capture
    exact ⟨d, v, hd, hresult, hw.box, hw.carrier, Or.inl hpc⟩
  by_cases hcapt : k = e
  · subst k
    obtain ⟨z, a, _, ha, _, _, _, _, hz, _, hh, hresult, _, _, _, _, _, he⟩ :=
      DispatchMergeCapture.raw_capture L eps c ratio heps hc hn seed bits
    have hpc : z (PrepareSlots.pc (pl L) 6) = 0 := by
      have hhigh : 24 ≤ (PrepareSlots.pc (pl L) 6).val :=
        (ReadySlots.control_range (rl L) ⟨6, h10⟩).1
      have hne15 : PrepareSlots.pc (pl L) 6 ≠ DispatchMergeMarkers.reg L 15 := by
        intro h
        have hv := congrArg Fin.val h
        change (PrepareSlots.pc (pl L) 6).val = 15 at hv
        omega
      have hne16 : PrepareSlots.pc (pl L) 6 ≠ DispatchMergeMarkers.reg L 16 := by
        intro h
        have hv := congrArg Fin.val h
        change (PrepareSlots.pc (pl L) 6).val = 16 at hv
        omega
      rw [he _ hne15 hne16]
      change WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L.base c n)) _
        (ReadySlots.control (rl L) ⟨6, h10⟩) = 0
      rw [ReadyFeedback.canonical_controls]
      norm_num
    exact ⟨a, z, ha.1, hresult, hz, hh, Or.inl hpc⟩
  by_cases hret : k = e+1
  · obtain ⟨z, _, a, _, ha, _, _, _, hz, _, hh, _, hhidden, _, _, _, _, _⟩ :=
      DispatchMergeCapture.raw_capture L eps c ratio heps hc hn seed bits
    let v := ReturnSource.target (pl L) 0 z
    change (Prefill.continueRun bs (s e) 1).hidden = a • pair v at hhidden
    have he : (s k).hidden = a • pair v := by
      rw [hret]
      exact (compose e 1).symm.trans hhidden
    obtain ⟨b, hb, hresult⟩ := inactive k v ha.1 he (ReturnRows.target_ready (pl L) 0 z)
      (DispatchMergeReturnExecution.captured_controls L z).1
    refine ⟨b, v, hb, hresult, ReturnSource.target_box (pl L) 0 z hz,
      (ReturnRows.target_carrier (pl L) 0 z).trans hh, Or.inl ?_⟩
    change ReturnSource.target (pl L) 0 z (PrepareSlots.pc (pl L) 6) = 0
    rw [ReturnSource.target_pc]
    norm_num [ratioPC, ReturnSource.successor, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hfinal : k = e+2 := by omega
  obtain ⟨b, v, hb, _, _, _, he, hv, hr, hh, _, _, _, hC, hpc, _, _, _, _⟩ :=
    DispatchMergeDispatchEntry.raw_domain L eps c ratio heps hc hn seed bits
  have hh' : (s k).hidden = b • pair v := by rw [hfinal]; exact he
  obtain ⟨d, hd, hresult⟩ := inactive k v hb.1 hh' hr hC
  exact ⟨d, v, hd, hresult, hv, hh, Or.inl (by simpa using hpc (6 : Fin 15))⟩

end Coconut.F1ReturnToNextRequest.SharedPC6

namespace Coconut.F1ReturnToNextRequest.SharedPC6

open ReturnSlots FiniteCircuit
open F4ReturnInitPC (ratioPC pc mergePrefix)
open IssueRow (req twoWord)
open PositivePrepCompile (magnitudeSource seedSource)
open F1ReturnToNextRequest.Patched (lengthRow)

private abbrev h {p : ℕ} (L : Layout p) := DivisionConsumer.h L
private abbrev query {p : ℕ} (L : Layout p) := ReadySlots.qprep (SeedSlots.rl L.base)
private abbrev seedPort {p : ℕ} (L : Layout p) := SeedSlots.seedprep L.base

/-- At the new saved request and PC6 this homogeneous row is identically zero.
Both the old zero request at PC6 and all other PCs inhibit the two copy rows. -/
private def shift {p : ℕ} (L : Layout p) : Fin p → ℚ :=
  (16:ℚ) • (basis (req L) - BootstrapConstant.encode (twoWord p) • basis (h L)) +
    (32:ℚ) • (basis (pc L 6) - basis (h L))

def finish {p : ℕ} (L : Layout p) (weight : Fin p → ℚ) : Groups.Group p 4 where
  A := (LengthBranch.guard L weight).A
  C := ![lengthRow L 21, lengthRow L 22,
    basis (magnitudeSource L.base) + shift L,
    basis (h L) - basis (seedSource L.base) + shift L]
  D i := weight i • (basis 0 - basis 1) +
    (if i = query L then basis 2 else 0) - (if i = seedPort L then basis 3 else 0)

private theorem eval_finish {p : ℕ} (L : Layout p) (weight : Fin p → ℚ)
    (v : Vec p) (i : Fin p) :
    Groups.eval (finish L weight) v i = Groups.eval (LengthBranch.guard L weight) v i +
      (if i = query L then relu (v (magnitudeSource L.base) + dot (shift L) v) else 0) -
      (if i = seedPort L then relu (v (h L) - v (seedSource L.base) + dot (shift L) v) else 0) := by
  change dot _ _ + dot ((finish L weight).D i) (fun k => relu (dot ((finish L weight).C k) v)) =
    (dot _ _ + dot ((LengthBranch.guard L weight).D i)
      (fun k => relu (dot ((LengthBranch.guard L weight).C k) v))) + _ - _
  simp only [finish, LengthBranch.guard]
  split_ifs <;> simp [dot_sub, dot_add, dot_smul] <;> ring

private theorem shift_eval {p : ℕ} (L : Layout p) (v : Vec p) :
    dot (shift L) v = 16 * (v (req L) - Stack.encode (twoWord p) * v (h L)) +
      32 * (v (pc L 6) - v (h L)) := by
  simp [shift, BootstrapConstant.cast_encode, dot_smul, dot_add, dot_sub]

private theorem prefix_high {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p) (i : Fin p)
    (hi : i.val < width L) (hl : 17 ≤ i.val) :
    Groups.run (mergePrefix L θ) v i = v i := by
  have hb := persistent_before L i hi
  have he : Groups.run (DispatchMergeCommit.selectedPrefix L θ) v =
      DispatchMergeCommit.selected L θ v := by
    rw [DispatchMergeCommit.selectedPrefix, Groups.run_append]
    rfl
  rw [mergePrefix, Groups.run_append, he,
    DispatchMergeOrdinary.groups_before L _ ratioPC _ i hb,
    DispatchMergeCommit.selected_before L θ v i hb,
    DispatchMergeFront.pending_persistent L θ v i hi]
  exact ReadyCommit.clocked_high (rl L) _ _ hl

private theorem prefix_ports {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p) :
    let w := Groups.run (mergePrefix L θ) v
    w (req L) = v (req L) ∧ w (magnitudeSource L.base) = v (magnitudeSource L.base) ∧
      w (seedSource L.base) = v (seedSource L.base) := by
  refine ⟨prefix_high L θ v _ (PrepareSlots.caller_before (pl L) 2) ?_,
    prefix_high L θ v _ (NoPELayout.analog_range _ _).2 ?_,
    prefix_high L θ v _ (NoPELayout.analog_range _ _).2 ?_⟩
  · change 17 ≤ NoPELayout.digitalStart (nl L) + 2
    have := Initialization.constant_large (nl L).base
    change 32 ≤ NoPELayout.digitalStart (nl L) at this
    omega
  · change 17 ≤ NoPELayout.analogStart (nl L) + 28
    omega
  · change 17 ≤ NoPELayout.analogStart (nl L) + 29
    omega

private theorem two_code_lower (p : ℕ) : (3:ℝ)/10 ≤ Stack.encode (twoWord p) := by
  let tail := (F4ReciprocalBitStream.frame [true]).tail ++
    (F4ReciprocalBitStream.frame (4:ℕ).bits.reverse ++
      F4ReciprocalBitStream.frame (DecodePrecisionSchedule.queryBits p 2).bits.reverse)
  have he : twoWord p = (2 : Fin 4) :: tail := by
    simp [twoWord, requestWord, tail, F4ReciprocalBitStream.frame,
      List.append_assoc]
  rw [he,Stack.encode]
  norm_num [Stack.digit,Stack.base]
  linarith [(Stack.encode_bounds tail).1]

private theorem legacy_code : Stack.encode PrepareSlots.requestWord < (14:ℝ)/100 := by
  norm_num [PrepareSlots.requestWord, Stack.encode, Stack.digit, Stack.base]

theorem finish_off {p : ℕ} (L : Layout p) (θ : ℚ) (weight : Fin p → ℚ)
    (v : Vec p) (box : WaitClock.Box v) (unit : v (h L) = 1)
    (off : v (pc L 6) = 0 ∨ v (req L) = Stack.encode PrepareSlots.requestWord) :
    let w := Groups.run (mergePrefix L θ) v
    Groups.eval (finish L weight) w = Groups.eval (LengthBranch.guard L weight) w := by
  intro w
  obtain ⟨hr, hq, hs⟩ := prefix_ports L θ v
  have hp := F4ReturnInitPC.prefix_pc L θ v 6
  have hh := (F4ReturnInitPC.prefix_carrier L θ v).trans unit
  change w (pc L 6) = _ at hp
  change w (req L) = _ at hr
  change w (h L) = 1 at hh
  have cut : dot (shift L) w ≤ -2 := by
    rw [shift_eval, hh, hr, hp]
    have hc := two_code_lower p
    rcases off with pc0 | legacy
    · rw [pc0]
      linarith [(box (req L)).2]
    · rw [legacy]
      linarith [(box (pc L 6)).2, legacy_code]
  have h1 : w (magnitudeSource L.base) + dot (shift L) w ≤ 0 := by
    rw [show w (magnitudeSource L.base) = _ from hq]
    linarith [(box (magnitudeSource L.base)).2]
  have h2 : w (h L) - w (seedSource L.base) + dot (shift L) w ≤ 0 := by
    rw [hh, show w (seedSource L.base) = _ from hs]
    linarith [(box (seedSource L.base)).1]
  funext i
  simp only [eval_finish, relu_of_nonpos h1, relu_of_nonpos h2, ite_self, add_zero, sub_zero]

/-- Active PC6 of the same terminal group. The written query and seed are
the actual input coordinates; the caller can separately identify their values. -/
theorem finish_pc6 {p : ℕ} (L : Layout p) (θ : ℚ) (weight : Fin p → ℚ)
    (v : Vec p) (hv : PrepareData.State (pl L) 6 v)
    (word : v (req L) = Stack.encode (twoWord p))
    (mag : 0 ≤ v (magnitudeSource L.base)) :
    Groups.eval (finish L weight) (Groups.run (mergePrefix L θ) v) =
      PositivePrepCompile.pc11Vector L.base v := by
  let w := Groups.run (mergePrefix L θ) v
  let z := PrepareSource.target (pl L) 2 v
  have h6 : v (pc L 6) = 1 := (PrepareData.control_pc _ v 6 hv.control 6).trans (if_pos rfl)
  have h10 : v (pc L ratioPC) = 0 :=
    (PrepareData.control_pc _ v 6 hv.control _).trans (if_neg (by decide))
  have hold : Groups.eval (LengthBranch.guard L weight) w = z := by
    have old := LengthBranch.logical_off L θ weight v hv.box hv.carrier h10
    rw [DispatchMergeCompatible.state L θ ratioPC 6 v hv (by decide),
      ReturnCompatible.state_off L θ v 6 hv (by decide),
      SeedCompile.compiled_phase L.base θ v 2 hv] at old
    rw [LengthBranch.groups, Groups.run_append, PrepareCommit.run_one] at old
    exact old
  obtain ⟨hr,hq,hs⟩ := prefix_ports L θ v
  have hp := (F4ReturnInitPC.prefix_pc L θ v 6).trans h6
  have hh := (F4ReturnInitPC.prefix_carrier L θ v).trans hv.carrier
  change w (pc L 6) = 1 at hp
  change w (req L) = _ at hr
  change w (h L) = 1 at hh
  have shift0 : dot (shift L) w = 0 := by
    rw [shift_eval,hh,hr,word,hp]
    ring
  have hz := PositivePrepReadyEntry.raw_pc6_writes_zero L.base v hv.carrier
  have sep : query L ≠ seedPort L := by
    intro he
    have hx := congrArg Fin.val he
    change NoPELayout.analogStart (nl L)+26 = NoPELayout.analogStart (nl L)+27 at hx
    omega
  have hs0 : 0 ≤ 1 - v (seedSource L.base) := sub_nonneg.mpr (hv.box _).2
  funext i
  change Groups.eval (finish L weight) w i = _
  rw [eval_finish,hold,shift0,show w (magnitudeSource L.base) = _ from hq,
    show w (seedSource L.base) = _ from hs,hh,add_zero,add_zero,relu_of_nonneg mag,relu_of_nonneg hs0]
  change z i + (if i = query L then _ else _) - (if i = seedPort L then _ else _) =
    (if i = query L then _ else if i = seedPort L then _ else z i)
  by_cases hqi : i = query L
  · subst i
    have he : z (query L) = 0 := hz.1
    simp [he,sep]
  · by_cases hsi : i = seedPort L
    · subst i
      have he : z (seedPort L) = 1 := hz.2
      simp [hqi,he]
    · simp [hqi,hsi]

end Coconut.F1ReturnToNextRequest.SharedPC6

namespace Coconut.F1ReturnToNextRequest.IssueRow

open ReturnSlots DivisionConsumer F4ReturnInitPC
open F4PaperLayoutTransport (omegaSlot normalized)

private theorem high_analog {p : ℕ} (D : Layout p) (j : Fin 40) (hj : 28 ≤ j.val) :
    let i := omegaSlot D j
    i.val < width D ∧ ¬ PrepareSource.InControl (pl D) i ∧
      24 ≤ i.val ∧ ∀ k : Fin 6, i ≠ PrepareSlots.caller (pl D) k := by
  intro i
  have hs : i.val = NoPELayout.analogStart (nl D) + j.val := rfl
  have hd : 32 ≤ NoPELayout.digitalStart (nl D) := Initialization.constant_large _
  have ha : NoPELayout.digitalStart (nl D) + 3 ≤ NoPELayout.analogStart (nl D) := by
    have := (nl D).digital_ge
    unfold NoPELayout.analogStart NoPELayout.shadowStart
    omega
  let a : Fin (nl D).analogCount := ⟨j.val, lt_of_lt_of_le j.isLt (nl D).analog_ge⟩
  refine ⟨(NoPELayout.analog_range (nl D) a).2, PrepareData.analog_not_control (pl D) a,
    by omega, ?_⟩
  intro k he
  have h := congrArg Fin.val he
  rw [hs, ReturnRows.caller_index] at h
  change NoPELayout.analogStart (PrepareSlots.nl (pl D)) + j.val = _ at h
  change NoPELayout.digitalStart (PrepareSlots.nl (pl D)) + 3 ≤
    NoPELayout.analogStart (PrepareSlots.nl (pl D)) at ha
  change 32 ≤ NoPELayout.digitalStart (PrepareSlots.nl (pl D)) at hd
  fin_cases k <;> norm_num at h <;> omega

private theorem returned_high_zero {p : ℕ} (D : Layout p) (j : Fin 40) (hj : 28 ≤ j.val) (z : Vec p) :
    DispatchMergeReturnResult.returned D z (omegaSlot D j) = 0 := by
  let i := omegaSlot D j
  obtain ⟨hb,hctl,h24,hne⟩ := high_analog D j hj
  change ¬ PrepareSource.InControl (pl D) i at hctl
  change ∀ k : Fin 6, i ≠ PrepareSlots.caller (pl D) k at hne
  have hp : PrepareSlots.persistent (pl D) ⟨i.val,hb⟩ = i := Fin.ext rfl
  change DispatchMergeReturnResult.returned D z i = 0
  unfold DispatchMergeReturnResult.returned ReturnSource.target
  rw [dif_pos hb]
  simp only [ReturnSource.route, hp,
    if_neg (show ¬ (i.val = 0 ∨ i.val = 6) by change 24 ≤ i.val at h24; omega),
    if_neg hctl, Fin.reduceEq, if_false, hne,
    if_neg (show i.val ≠ 19 by change 24 ≤ i.val at h24; omega),
    if_neg (show i.val ≠ 20 by change 24 ≤ i.val at h24; omega)]


set_option maxHeartbeats 1800000
attribute [local irreducible] DispatchMergeNetwork.network

/-- The first real RETURN clears these unused analog slots. The same
dispatch has no write to them before it arms the length branch. -/
private theorem entry_high_zero {p n : ℕ} (D : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool)
    (j : Fin 40) (hj : 28 ≤ j.val) :
    (lengthEntry D eps c heps seed bits).hidden (.inl (omegaSlot D j)) = 0 := by
  let q := F4ReturnInitPC.ratioPC
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain D θ eps q
  let net := DispatchMergeNetwork.network D eps K c θ q heps
  let prompt := fun j => BosProtocol.embed (nl D).base.reader.base (BootSampleInput.prompt bits j)
  let ret := DispatchMergeReturnResult.after D eps K c q heps seed bits 2
  let k := DispatchMergeReadEntry.steps p+3
  let slot := omegaSlot D j
  obtain ⟨hslot, hctl, _, hne⟩ := high_analog D j hj
  obtain ⟨_,d,z,_,_,_,_,_,_,hret,_,_,_,_⟩ :=
    DispatchMergeReturnResult.raw_return D eps c q heps hc hn seed bits
  have hret0 : ret.hidden (.inl slot) = 0 := by
    change ret.hidden = d • pair (DispatchMergeReturnResult.returned D z) at hret
    rw [hret]
    exact mul_eq_zero_of_right _ (returned_high_zero D j hj z)
  obtain ⟨a,b,v,w,ha,_,_,_,_,hv,hw,htr,_,_,_,_,_,_,_,_⟩ :=
    DispatchMergeDispatchExecution.raw_dispatch D eps c q heps hc hn seed bits
  change ret.hidden = a • pair v at hv
  change (Prefill.continueRun net ret 1).hidden = b • pair w at hw
  rw [hv] at hret0
  change a * v slot = 0 at hret0
  have hv0 := (mul_eq_zero.mp hret0).resolve_left ha.1.ne'
  have hw0 : w slot = 0 := by
    rw [htr, DispatchSource.target_keeps D 3 q v slot hslot (hne 1) hctl]
    exact hv0
  have hlegacy : (Prefill.continueRun net ret 1).hidden =
      (Prefill.continueRun net (Prefill.prefill net seed prompt) k).hidden :=
    FeedbackComposition.observe_eq net (fun _ s => s.hidden) (by omega) _ _
      (FeedbackComposition.continue_add net (Prefill.prefill net seed prompt)
        (DispatchMergeReadEntry.steps p+2) 1)
  have htrace := (LengthBranch.raw_prefix D eps c (lengthWeights D) heps hc hn seed bits k le_rfl).1
  have out : (lengthEntry D eps c heps seed bits).hidden = b • pair w :=
    (hlegacy.trans htrace).symm.trans hw
  rw [out]
  change b * w slot = 0
  rw [hw0,mul_zero]

attribute [local irreducible] lengthEntry

/-- Actual second SAVE for each two-bit prompt. Both candidate E.5
arithmetic sources are still zero on this physical length-branch prefix. -/
theorem rawTwoSavedSources {p : ℕ} (D : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (bits : Fin 2 → Bool) :
    let bs := lengthMachine D eps c heps
    let entry := lengthEntry D eps c heps seed bits
    let issue := Prefill.continueRun bs entry 1
    let save := Prefill.continueRun bs issue 1
    normalized D save.hidden (PositivePrepCompile.magnitudeSource D.base) = 0 ∧
      normalized D save.hidden (PositivePrepCompile.seedSource D.base) = 0 := by
  intro bs entry issue save
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain D θ eps ratioPC
  have hK := DispatchMergeBudget.gain_pos D θ eps ratioPC heps
  obtain ⟨hhead,a,b,v,ha,hb,hrep,hv,_,hreq,hret,hB,ho⟩ :=
    Coconut.F1ReturnToNextRequest.IssueRow.reachedStage
      D eps c heps hc (by decide : 2 ≤ 2) seed bits
  let u := lengthIssued D v
  have h5 : PrepareData.State (pl D) 5 u := lengthIssued_state D v hv hB
  have issued : issue.hidden = b • pair u := by
    change issue.hidden = b • pair (fun i => v i + (lengthWeights D i : ℝ) *
      (if (2:ℕ)=2 then 1 else 0)) at ho
    rw [if_pos (rfl : (2:ℕ)=2)] at ho
    simp only [mul_one,lengthIssued_eq D v hreq hret] at ho
    exact ho
  have heads := patched_readerHeads_step D eps K c heps
    (LengthBranch.groups D θ (lengthWeights D)) entry hhead
  obtain ⟨_,_,_,_,_,hm,hs,_,_⟩ :=
    length_pc5_to_pc6 D eps K c θ (lengthWeights D) heps hK issue u h5 heads hb issued
  have entryEQ : entry.hidden = a • pair v := hrep
  have hu (j : Fin 40) (hj : 28 ≤ j.val) : u (omegaSlot D j) = 0 := by
    let i := omegaSlot D j
    obtain ⟨_,hc',_,hne⟩ := high_analog D j hj
    have noPC (q : Fin 15) : i ≠ pc D q := by
      intro eq
      apply hc'
      change PrepareSource.InControl (pl D) i
      rw [eq]
      exact PrepareSource.pc_control _ _
    have hreq' : i ≠ req D := hne 2
    have hret' : i ≠ ret D := hne 1
    have hweight : lengthWeights D i = 0 := by
      simp [lengthWeights,weight,pcWeight,hreq',hret',noPC]
    have zero := entry_high_zero (p := p) (n := 2) D eps c heps hc
      (show 2 ≤ 2 from le_rfl) seed bits j hj
    change entry.hidden (.inl i) = 0 at zero
    have he : a * v i = 0 := (congrFun entryEQ (.inl i)).symm.trans zero
    have hv0 := (mul_eq_zero.mp he).resolve_left ha.ne'
    calc
      u i = v i + (lengthWeights D i : ℝ) := congrFun (lengthIssued_eq D v hreq hret).symm i
      _ = 0 := by rw [hweight, Rat.cast_zero, hv0, add_zero]
  exact ⟨hm.trans (hu 28 (by decide)), hs.trans (hu 29 (by decide))⟩

end Coconut.F1ReturnToNextRequest.IssueRow
