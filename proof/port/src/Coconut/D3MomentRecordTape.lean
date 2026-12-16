import Coconut.NoPECoefficientMultiplyOuter
import Coconut.GeneratedLoaderMomentRecords
import Coconut.F4ReciprocalBitStream
import Coconut.Stack
import Coconut.ConstantParserPrefixCost
import Coconut.NoPECoefficientMultiplyNormalize
import Coconut.NoPECoefficientDivisionTM2Prep
import Coconut.NativeStackCompiler

set_option backward.isDefEq.respectTransparency false

/-! # Length frame to D.3 node and weight frames (145 pages, e882d36c)

Configured.Routed.Digital.Executed.run_spec is the four-frame digit
interpreter. Each row follows the returned exponential through both
outward fingerprint divisions, grid arithmetic, integer square root and
the output writer. The key circuit needs only the lower denominator
and upper key. The two return procedures pop the exponent code, both
exponential endpoints and both fingerprint words before returning.

Its times count transitions of a stack-register program. Read-only
fan-out and register transfer/reset are pointer operations here. Mapping
these operations to a bounded alphabet tape with no shared tails and a
physical charge for every copy and erasure needs a separate simulation.
No neural-network execution follows from this theorem.

Configured.Routed.first_request and Configured.Routed.run_spec retain
the earlier suspension interface and the separate endpoint-call count.
Configured.run_spec is the earlier G.3 interpreter.

The standalone length-only route below remains for the original pins.
Its only runtime argument is the actual framed length. This uses
the fixed sufficient precision of GeneratedLoaderMomentRecords. It need
not agree bit for bit with the first doubling round to pass a width test.
The singleton bypasses only the node computation.

Front-end stack moves, the three concurrent TM2 products per power round,
each integer Horner iteration, and all output pushes are explicit. The
legacy clock is for this mixed program. In particular prepare still forms the
fixed-degree bases and initial words from the recovered length, and roots,
signed rational operations and format conversions still need bit-level
expansion. No conclusion about total feedback passes follows from this file.
-/
namespace Coconut.D3MomentRecordTape
open ParameterEvaluationPrecision (nodeBits weightBits)
open GeneratedLoaderMomentRecords (records)
open F4ReciprocalBitStream (Glyph frame recordBit valueLE readRecord readRecord_framed)
set_option maxHeartbeats 800000

/-- A singleton has the constant basis 1. Otherwise all the evaluated rows
already share the exponent of the integer exponential output. -/
def scaleBits (p n : ℕ) := if n = 1 then 0 else nodeBits p n + 12

def nodeOut (p : ℕ) (eps K : ℚ) (n j : ℕ) : DyadicFingerprintEvaluation.DyadicInterval :=
  let key := DyadicKeyFromFingerprint.fromPosition p eps K (j+1)
    (DyadicKeyFromFingerprint.targetBits p eps K (nodeBits p n))
  DyadicNodeFromKey.evaluate key.lower key.upper (ExponentialMomentNodes.queryGrid n)
    (nodeBits p n + 4)

def nodeWord (p : ℕ) (eps K : ℚ) (n j : ℕ) : ℕ :=
  if n = 1 then 1 else (nodeOut p eps K n j).lowerNumerator.toNat

def weightWord (p : ℕ) (eps K : ℚ) (n j : ℕ) : ℕ :=
  let b := weightBits p n
  let e := GeneratedMomentWeightRecord.expOne b
  let f := DyadicFingerprintEvaluation.evaluate (j+1) e (b+3)
  (DyadicMomentWeightEvaluation.evaluate p eps K f.lower f.upper b).lowerNumerator

theorem scaleBits_eq (p m : ℕ) (eps K : ℚ) :
    (records p eps K m).nodeBits = scaleBits p (m+1) := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [GeneratedLoaderMomentRecords.nodeBits_eq, scaleBits, if_neg (by omega)]

private theorem node_numerator (p m : ℕ) (eps K : ℚ) (j : Fin (m+2)) :
    (records p eps K (m+1)).nodes j = (nodeOut p eps K (m+2) j.val).lowerNumerator := by
  let f := fun t : Fin (m+2) => nodeOut p eps K (m+2) t.val
  let rs := Vector.ofFn f
  have hr : rs[j.val] = f j := by simp only [rs, Vector.getElem_ofFn]
  have hb : (f j).bits = nodeBits p (m+2) + 12 := rfl
  change (rs[j.val]).lowerNumerator <<<
    (((records p eps K (m+1)).nodeBits - (rs[j.val]).bits : ℕ) : ℤ) = (f j).lowerNumerator
  rw [hr, GeneratedLoaderMomentRecords.nodeBits_eq, hb, Nat.sub_self]
  rw [Int.shiftLeft_eq_mul_pow, pow_zero, Nat.cast_one, mul_one]

private theorem fits_node {x : ℤ} {s : ℕ}
    (h : (((x : ℚ) / (2 : ℚ)^s : ℚ) : ℝ) ∈ Set.Icc (1/2 : ℝ) 1) :
    (x.toNat : ℤ) = x ∧ x.toNat < 2^(s+1) := by
  simp only [Set.mem_Icc, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] at h
  have hp : 0 < (2 : ℝ)^s := by positivity
  have hn : 0 ≤ x := by
    have he := (le_div_iff₀ hp).mp ((by norm_num : (0 : ℝ) ≤ 1/2).trans h.1)
    rw [zero_mul] at he
    exact_mod_cast he
  have hu : x ≤ (2 : ℤ)^s := by
    have he := (div_le_iff₀ hp).mp h.2
    rw [one_mul] at he
    exact_mod_cast he
  refine ⟨Int.toNat_of_nonneg hn, ?_⟩
  have hu' : (x.toNat : ℤ) < (2 : ℤ)^(s+1) := by
    rw [Int.toNat_of_nonneg hn, pow_succ]
    have : 0 < (2 : ℤ)^s := by positivity
    omega
  exact_mod_cast hu'

theorem nodeWord_spec {p m : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (j : Fin (m+1)) :
    (nodeWord p eps K (m+1) j.val : ℤ) = (records p eps K m).nodes j ∧
    nodeWord p eps K (m+1) j.val < 2^(scaleBits p (m+1)+1) := by
  cases m with
  | zero => exact ⟨rfl, by change 1 < (2 : ℕ)^(0+1); decide⟩
  | succ m =>
    have hr := (GeneratedLoaderMomentRecords.decodedNode_spec L heps hK j).1
    rw [GeneratedLoaderMomentRecords.decodedNode_eq eps K j] at hr
    have hn : m+2 ≠ 1 := by omega
    rw [nodeWord, if_neg hn, scaleBits, if_neg hn, node_numerator]
    exact fits_node (x := (nodeOut p eps K (m+2) j.val).lowerNumerator)
      (s := nodeBits p (m+2)+12) hr

private theorem fits_weight {x s : ℕ}
    (h : (((x : ℚ) / (2 : ℚ)^s : ℚ) : ℝ) ≤ 1/2) : x < 2^s := by
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at h
  have hi := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^s)).mp
    (h.trans_lt (by norm_num : (1 : ℝ)/2 < 1))
  rw [one_mul] at hi
  exact_mod_cast hi

private theorem weight_fields (p m : ℕ) (eps K : ℚ) (j : Fin (m+1)) :
    weightWord p eps K (m+1) j.val = (records p eps K m).weightNumerators j ∧
    (records p eps K m).weightBits j = weightBits p (m+1)+2 := by
  let q := GeneratedMomentWeightRecord.weightTable p (m+1) eps K
  have hq : q[j.val] = DyadicFingerprintEvaluation.scheduledWeight p eps K
      (GeneratedMomentWeightRecord.expOne (weightBits p (m+1))) j := by
    simp only [q, GeneratedMomentWeightRecord.weightTable, Vector.getElem_ofFn]
  have h₁ : weightWord p eps K (m+1) j.val = (q[j.val]).lowerNumerator := by
    rw [hq]
    rfl
  have h₂ : (q[j.val]).bits = weightBits p (m+1)+2 := by
    rw [hq]
    rfl
  cases m <;> exact ⟨h₁, h₂⟩

theorem weightWord_spec {p m : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (j : Fin (m+1)) :
    weightWord p eps K (m+1) j.val = (records p eps K m).weightNumerators j ∧
    (records p eps K m).weightBits j = weightBits p (m+1)+2 ∧
    weightWord p eps K (m+1) j.val < 2^(weightBits p (m+1)+2) := by
  obtain ⟨h₁,h₂⟩ := weight_fields p m eps K j
  refine ⟨h₁,h₂,?_⟩
  have hp : 0 < p := by have := L.room; omega
  obtain ⟨_,hlo,hhi,hw⟩ := GeneratedMomentWeightRecord.expOne_spec (weightBits p (m+1))
  have h := (DyadicFingerprintEvaluation.scheduledWeight_spec hp heps hK.1
    _ hlo hhi hw.le j).2.1.2
  exact fits_weight (x := weightWord p eps K (m+1) j.val) (s := weightBits p (m+1)+2) h

/-- The work register shifts once for each bit, including all leading zeros. -/
def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, x => decide (x % 2 = 1) :: digits k (x/2)

theorem digits_length (k x : ℕ) : (digits k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [digits,List.length_cons,ih]

theorem digits_value {k x : ℕ} (hx : x < 2^k) : valueLE (digits k x) = x := by
  induction k generalizing x with
  | zero => rw [pow_zero] at hx; exact (Nat.eq_zero_of_le_zero (by omega)).symm
  | succ k ih =>
    rw [pow_succ] at hx
    rw [digits,valueLE,ih (by omega)]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem bits_spec (n : ℕ) :
    valueLE n.bits = n ∧ n.bits.length ≤ n ∧ digits n.bits.length n = n.bits := by
  induction n using Nat.binaryRec with
  | zero => simp [valueLE,digits]
  | bit b n ih =>
    by_cases hz : Nat.bit b n = 0
    · rw [hz]; simp [valueLE,digits]
    rw [Nat.bits_append_bit n b (Nat.bit_ne_zero_iff.mp hz),List.length_cons,digits]
    have hd : Nat.bit b n / 2 = n := by
      cases b <;> simp [Nat.bit_val]
      omega
    have hb : decide (Nat.bit b n % 2 = 1) = b := by
      cases b <;> simp [Nat.bit_val]
    rw [hd,hb,ih.2.2,valueLE,ih.1]
    have hl := ih.2.1
    rw [Nat.bit_val] at hz ⊢
    cases b <;> simp at hz ⊢ <;> omega

def pack (b : List Bool) := frame b.reverse

theorem read_pack (b : List Bool) (tail : List Glyph) :
    readRecord (pack b ++ tail) = some ⟨b,tail,b.length+2⟩ := by
  rw [pack,readRecord_framed,List.reverse_reverse,List.length_reverse]

theorem pack_length (b : List Bool) : (pack b).length = b.length+2 := by
  simp [pack,frame]

def table (f : ℕ → List Bool) (j k : ℕ) : List Glyph :=
  (List.range' j k).flatMap (fun i => pack (f i))

theorem table_next (f : ℕ → List Bool) (j k : ℕ) :
    table f j (k+1) = pack (f j) ++ table f (j+1) k := by
  simp only [table, List.range'_succ, List.flatMap_cons]

theorem table_read (f : ℕ → List Bool) (j k : ℕ) :
    readRecord (table f j (k+1)) =
      some ⟨f j,table f (j+1) k,(f j).length+2⟩ := by
  rw [table_next,read_pack]

theorem table_split (f : ℕ → List Bool) (j k : ℕ) :
    table f 0 (j+k) = table f 0 j ++ table f j k := by
  suffices ∀ a j, table f a (j+k) = table f a j ++ table f (a+j) k by
    simpa using this 0 j
  intro a j
  induction j generalizing a with
  | zero => simp [table]
  | succ j ih =>
    rw [Nat.succ_add,table_next,table_next,ih,List.append_assoc]
    rw [show a+1+j = a+(j+1) by omega]

/-- The only persistent data written by this producer. The head is at the
front of each list. Frames are pushed backwards, starting with the stop. -/
structure Output where
  scaleStack : List Glyph
  nodeStack : List Glyph
  weightStack : List Glyph

def blank : Output := ⟨[],[],[]⟩

/-! Precision requests on the recovered length. The large powers are
accumulated in parallel. A round consists of three integer products. -/
namespace Power
open ParameterEvaluationPrecision DecodePrecisionSchedule

abbrev Triple := ℕ × ℕ × ℕ

def seed (p n : ℕ) : Triple :=
  if n = 0 then (1,gapThreshold p n,1)
  else (1,gapThreshold p n * gapThreshold p n,4)

def mul (p n : ℕ) (x : Triple) : Triple :=
  (x.1 * (1280*p*(n+2)^5),x.2.1 * gapThreshold p n,x.2.2 * 4)

def atRound (p n k : ℕ) : Triple := (mul p n)^[k] (seed p n)

theorem powers (p n k : ℕ) (hn : 0 < n) :
    atRound p n k = ((1280*p*(n+2)^5)^k,(gapThreshold p n)^(k+2),4^(k+1)) := by
  induction k with
  | zero => simp [atRound,seed,hn.ne',pow_two]
  | succ k ih =>
    have he : atRound p n (k+1) = mul p n (atRound p n k) :=
      Function.iterate_succ_apply' _ _ _
    rw [he,ih]
    change ((1280*p*(n+2)^5)^k * (1280*p*(n+2)^5),
        (gapThreshold p n)^(k+2) * gapThreshold p n,4^(k+1)*4) = _
    rw [← pow_succ,← pow_succ,← pow_succ]

theorem final_powers (p n : ℕ) :
    atRound p n (n-1) = (vandermondeBound p n,(gapThreshold p n)^(n+1),4^n) := by
  cases n with
  | zero => simp [atRound,seed,vandermondeBound]
  | succ n => exact powers p (n+1) n (Nat.succ_pos n)

def requests (p n : ℕ) (x : Triple) : ℕ × ℕ :=
  let D : ℕ := 2^(Nat.clog 2 (4*n*(64*x.2.2)))
  let G := gapThreshold p n
  (Nat.clog 2 (if n = 1 then G else max G (640*n^2*x.2.1*D)),
   Nat.clog 2 (192*n*(x.1+1)*D))

theorem requests_eq (p n : ℕ) :
    requests p n (atRound p n (n-1)) = (nodeBits p n, weightBits p n) := by
  rw [final_powers]
  rfl

theorem fits {p m k : ℕ} (hp : 0 < p) (hk : k ≤ m) :
    let n := m+1
    let z := atRound p n k
    let cap := 2^(requestWidth p n+1)
    z.1 < cap ∧ z.2.1 < cap ∧ z.2.2 < cap := by
  let n := m+1
  have hn : 0 < n := Nat.succ_pos m
  have h := (requestWidths_le p n hn).2.2
  have hv := h (vandermondeBound p n+1) (by simp)
  have hg := h (nodeErrorThreshold p n) (by simp)
  have ht := h (coefficientThreshold n) (by simp)
  have hA : 0 < 1280*p*(n+2)^5 := by positivity
  have hG : 0 < gapThreshold p n := by unfold gapThreshold spacingDenominator; positivity
  change (atRound p n k).1 < 2^(requestWidth p n+1) ∧
    (atRound p n k).2.1 < 2^(requestWidth p n+1) ∧
    (atRound p n k).2.2 < 2^(requestWidth p n+1)
  rw [powers p n k hn]
  refine ⟨?_,?_,?_⟩
  · have hv' : (1280*p*(n+2)^5)^k ≤ vandermondeBound p n :=
      Nat.pow_le_pow_right hA hk
    exact hv'.trans_lt ((Nat.lt_succ_self _).trans hv)
  · apply lt_of_le_of_lt _ hg
    calc
      (gapThreshold p n)^(k+2) ≤ (gapThreshold p n)^(n+1) :=
        Nat.pow_le_pow_right hG (Nat.add_le_add_right hk 2)
      _ ≤ 640*n^2*(gapThreshold p n)^(n+1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 640*n^2*(gapThreshold p n)^(n+1)*2^(coefficientBits n) :=
        Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  · apply lt_of_le_of_lt _ ht
    calc
      4^(k+1) ≤ 4^n := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hk 1)
      _ ≤ 64*4^n := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ 4*n*(64*4^n) := Nat.le_mul_of_pos_left _ (by positivity)

end Power

namespace Native
open NoPECoefficientDivisionWriteback (num)
open NoPECoefficientMultiplyOuter (outer stopped clock finishWord multiply)
abbrev UnitState := NoPECoefficientMultiplyOuter.State

def alive (s : UnitState) := s.l.isSome

def move (s : UnitState) :=
  (Turing.TM2.step NoPECoefficientMultiplyOuter.table s).getD s

def start (a x : List Bool) := outer false false [] x a

def endWord (a x : List Bool) := finishWord x a []

def cost (a x : List Bool) := clock x a []

private theorem agrees (t : ℕ) (s u : UnitState)
    (h : NoPECoefficientMultiplyOuter.run t s = some u) : (move^[t]) s = u := by
  induction t generalizing s with
  | zero => exact Option.some.inj h
  | succ t ih =>
    rw [NoPECoefficientMultiplyOuter.run] at h
    rw [Function.iterate_succ_apply,move]
    cases e : Turing.TM2.step NoPECoefficientMultiplyOuter.table s with
    | none => rw [e] at h; contradiction
    | some v =>
      rw [e] at h
      exact ih v h

theorem active (a x : List Bool) (k : ℕ) (hk : k < cost a x) :
    alive (move^[k] (start a x)) = true := by
  obtain ⟨u,e,h⟩ := (multiply a x).2.1 k hk
  rw [start,agrees _ _ _ e,alive]
  exact Option.isSome_iff_ne_none.mpr h

theorem stopped_at (a x : List Bool) (k : ℕ) (hk : cost a x ≤ k) :
    move^[k] (start a x) = stopped (endWord a x) x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm,Function.iterate_add_apply]
  have hf : move^[cost a x] (start a x) = stopped (endWord a x) x :=
    agrees _ _ _ (multiply a x).1
  rw [hf]
  exact Function.iterate_fixed (f := move) (x := stopped (endWord a x) x) rfl _

theorem value_num (b : List Bool) : num b = valueLE b := by
  induction b with
  | nil => rfl
  | cons d b ih =>
    rw [NoPECoefficientDivisionWriteback.num_cons,valueLE,ih]
    cases d <;> rfl

abbrev Words := List Bool × List Bool × List Bool
abbrev Three := UnitState × UnitState × UnitState

def initial (p n : ℕ) : Words :=
  let x := Power.seed p n
  (x.1.bits,x.2.1.bits,x.2.2.bits)

def factors (p n : ℕ) : Words :=
  ((1280*p*(n+2)^5).bits.reverse,(ParameterEvaluationPrecision.gapThreshold p n).bits.reverse,
    (4 : ℕ).bits.reverse)

def val (x : Words) : Power.Triple := (valueLE x.1,valueLE x.2.1,valueLE x.2.2)

def openThree (a x : Words) : Three := (start a.1 x.1,start a.2.1 x.2.1,start a.2.2 x.2.2)

def next (s : Three) : Three := (move s.1,move s.2.1,move s.2.2)

def busy (s : Three) := alive s.1 || alive s.2.1 || alive s.2.2

def sample (s : Three) : Words := (s.1.stk .x,s.2.1.stk .x,s.2.2.stk .x)

def duration (a x : Words) :=
  max (max (cost a.1 x.1) (cost a.2.1 x.2.1)) (cost a.2.2 x.2.2)

def result (a x : Words) : Words :=
  (endWord a.1 x.1,endWord a.2.1 x.2.1,endWord a.2.2 x.2.2)

theorem next_eq (s : Three) (k : ℕ) :
    next^[k] s = (move^[k] s.1,move^[k] s.2.1,move^[k] s.2.2) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',ih,next]

theorem before (a x : Words) {j : ℕ} (hj : j < duration a x) :
    busy (next^[j] (openThree a x)) = true := by
  simp only [duration,lt_max_iff] at hj
  rw [next_eq]
  simp only [busy,openThree,Bool.or_eq_true]
  exact hj.imp (fun h => h.imp (active _ _ _) (active _ _ _)) (active _ _ _)

theorem complete (a x : Words) :
    let s := next^[duration a x] (openThree a x)
    busy s = false ∧ sample s = result a x := by
  let k := duration a x
  have h : max (max (cost a.1 x.1) (cost a.2.1 x.2.1)) (cost a.2.2 x.2.2) ≤ k := le_rfl
  simp only [max_le_iff] at h
  dsimp only
  rw [next_eq]
  simp only [openThree]
  rw [stopped_at _ _ _ h.1.1,stopped_at _ _ _ h.1.2,stopped_at _ _ _ h.2]
  exact ⟨rfl,rfl⟩

theorem product_value (a : ℕ) (x : List Bool) :
    valueLE (endWord a.bits.reverse x) = valueLE x * a := by
  have h := (multiply a.bits.reverse x).2.2.1
  rwa [List.reverse_reverse,value_num,value_num,value_num,(bits_spec a).1,Nat.mul_comm] at h

theorem val_initial (p n : ℕ) : val (initial p n) = Power.seed p n := by
  simp only [val,initial,(bits_spec _).1]

theorem val_result (p n : ℕ) (x : Words) :
    val (result (factors p n) x) = Power.mul p n (val x) := by
  simp only [val,result,factors,product_value,Power.mul]

def workTime (a : Words) : ℕ → Words → ℕ
  | 0,_ => 0
  | k+1,x => duration a x + 2 + workTime a k (result a x)

def total (p n : ℕ) := workTime (factors p n) (n-1) (initial p n)

theorem final_value (p n k : ℕ) (x : Words) :
    val ((result (factors p n))^[k] x) = (Power.mul p n)^[k] (val x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,ih,val_result,Function.iterate_succ_apply]

end Native

namespace Native
open NoPECoefficientMultiplyOuter (multiply)

theorem bit_bound {a k : ℕ} (ha : a < 2^k) : a.bits.length ≤ k := by
  induction a using Nat.binaryRec generalizing k with
  | zero => simp
  | bit b a ih =>
    by_cases hz : Nat.bit b a = 0
    · simp [hz]
    rw [Nat.bits_append_bit a b (Nat.bit_ne_zero_iff.mp hz), List.length_cons]
    cases k with
    | zero => rw [pow_zero] at ha; omega
    | succ k =>
      rw [pow_succ] at ha
      apply Nat.succ_le_succ
      rw [Nat.bit_val] at ha
      apply ih
      omega

def Within (w : Words) (b : ℕ) :=
  w.1.length ≤ b ∧ w.2.1.length ≤ b ∧ w.2.2.length ≤ b

def limb (p n : ℕ) := 13 + Nat.clog 2 p + 5 * Nat.clog 2 (n+2)
def span (p n : ℕ) := 2*(n+1)*limb p n

private theorem gap_bound (p n : ℕ) :
    ParameterEvaluationPrecision.gapThreshold p n < 2^limb p n := by
  have h : 2560*p*(n+2)^5 ≤ 2^(12+Nat.clog 2 p+5*Nat.clog 2 (n+2)) := by
    rw [pow_add,pow_add, Nat.mul_comm 5, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide)
      (Nat.le_pow_clog (by decide) p)) (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) (n+2)) 5)
  apply lt_of_le_of_lt _ (h.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 12 + Nat.clog 2 p + 5 * Nat.clog 2 (n+2) < limb p n by unfold limb; omega)))
  unfold ParameterEvaluationPrecision.gapThreshold ParameterEvaluationPrecision.spacingDenominator
  rw [← Nat.mul_assoc,← Nat.mul_assoc]

theorem factors_fit (p n : ℕ) : Within (factors p n) (limb p n) := by
  simp only [Within,factors,List.length_reverse]
  have h := gap_bound p n
  refine ⟨bit_bound (lt_of_le_of_lt ?_ h),bit_bound h,?_⟩
  · unfold ParameterEvaluationPrecision.gapThreshold ParameterEvaluationPrecision.spacingDenominator
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p (by decide))
  · exact (bits_spec _).2.1.trans (by unfold limb; omega)

theorem initial_fit (p n : ℕ) : Within (initial p n) (2*limb p n) := by
  have h := gap_bound p n
  have h1 : (1 : ℕ).bits.length ≤ 2 * limb p n :=
    (bits_spec _).2.1.trans (by unfold limb; omega)
  have h4 : (4 : ℕ).bits.length ≤ 2 * limb p n :=
    (bits_spec _).2.1.trans (by unfold limb; omega)
  unfold initial Power.seed
  split
  · exact ⟨h1,(bit_bound h).trans (by omega),h1⟩
  · dsimp [Within]
    refine ⟨h1,bit_bound ?_,h4⟩
    rw [two_mul,pow_add]
    exact Nat.mul_lt_mul'' h h

theorem result_fit {a x : Words} {A X : ℕ} (ha : Within a A) (hx : Within x X) :
    Within (result a x) (X+2*A) := by
  have h (u v : List Bool) (hu : u.length ≤ A) (hv : v.length ≤ X) :
      (endWord u v).length ≤ X + 2*A :=
    (multiply u v).2.2.2.1.trans (by omega)
  exact ⟨h _ _ ha.1 hx.1,h _ _ ha.2.1 hx.2.1,h _ _ ha.2.2 hx.2.2⟩

theorem time_fit {a x : Words} {A X : ℕ} (ha : Within a A) (hx : Within x X) :
    duration a x + 2 ≤ A * (3 * (X+2*A) + 8) + 3 := by
  have h (u v : List Bool) (hu : u.length ≤ A) (hv : v.length ≤ X) :
      cost u v ≤ A * (3*(X+2*A)+8)+1 := by
    apply (multiply u v).2.2.2.2.trans
    exact Nat.add_le_add_right (Nat.mul_le_mul hu (by omega)) _
  exact Nat.add_le_add_right
    (max_le (max_le (h _ _ ha.1 hx.1) (h _ _ ha.2.1 hx.2.1)) (h _ _ ha.2.2 hx.2.2)) 2

def mulRate (p : ℕ) := 6*(18 + Nat.clog 2 p)^2 + 8*(18 + Nat.clog 2 p) + 3

theorem mul_cap (p n : ℕ) :
    limb p n * (3 * span p n + 8) + 3 ≤ mulRate p * (n+2)^4 := by
  let c := 18 + Nat.clog 2 p
  let N := n+2
  have hL : Nat.clog 2 (n+2) ≤ n+2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have hl : limb p n ≤ c*N := by
    have hc := Nat.le_mul_of_pos_right (Nat.clog 2 p) (by omega : 0 < n+2)
    unfold limb c N
    rw [Nat.add_mul]
    omega
  have hp : 0 < N := by unfold N; omega
  have hN := Nat.le_mul_of_pos_right N hp
  have hN2 : N ≤ N^2 := by simpa only [pow_two] using hN
  have hs : span p n ≤ 2*c*N^2 := by
    unfold span
    apply (Nat.mul_le_mul (show 2*(n+1) ≤ 2*N by unfold N; omega) hl).trans
    exact le_of_eq (by ring)
  calc
    _ ≤ c*N^2 * (3*(2*c*N^2) + 8*N^2) + 3*N^4 := by
      apply Nat.add_le_add
      · apply Nat.mul_le_mul (hl.trans (Nat.mul_le_mul_left c hN2))
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hs)
          (Nat.le_mul_of_pos_right _ (by positivity))
      · exact Nat.le_mul_of_pos_right _ (by positivity)
    _ = _ := by change _ = (6*c^2+8*c+3)*N^4; ring

theorem work_bound (p n k : ℕ) (x : Words)
    (hx : Within x (2*(n+1-k)*limb p n)) (hk : k ≤ n) :
    workTime (factors p n) k x ≤ k * (mulRate p * (n+2)^4) := by
  induction k generalizing x with
  | zero => simp [workTime]
  | succ k ih =>
    have ha := factors_fit p n
    have he : 2*(n+1-(k+1))*limb p n + 2*limb p n = 2*(n+1-k)*limb p n := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have hr := result_fit ha hx
    rw [he] at hr
    have ht := time_fit ha hx
    rw [he] at ht
    have hs : 2*(n+1-k)*limb p n ≤ span p n :=
      Nat.mul_le_mul_right _ (by omega)
    have ht' := ht.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hs) 8)) 3).trans (mul_cap p n))
    rw [workTime,Nat.succ_mul,Nat.add_comm (k * _)]
    exact Nat.add_le_add ht' (ih _ hr (by omega))

theorem total_bound (p n : ℕ) : total p n ≤ n * (mulRate p * (n+2)^4) := by
  have hi := initial_fit p n
  have hw : Within (initial p n) (2*(n+1-(n-1))*limb p n) := by
    have h : 2*limb p n ≤ 2*(n+1-(n-1))*limb p n := Nat.mul_le_mul_right _ (by omega)
    exact ⟨hi.1.trans h,hi.2.1.trans h,hi.2.2.trans h⟩
  exact (work_bound p n (n-1) _ hw (by omega)).trans (Nat.mul_le_mul_right _ (by omega))

end Native

structure Plan where
  n : ℕ
  B : ℕ
  W : ℕ
  grid : ℕ

def Plan.s (q : Plan) := if q.n = 1 then 0 else q.B + 12

def plan (p n : ℕ) : Plan :=
  ⟨n,nodeBits p n,weightBits p n,ExponentialMomentNodes.queryGrid n⟩

def allocate (p n grid : ℕ) (x : Power.Triple) : Plan :=
  let r := Power.requests p n x
  ⟨n,r.1,r.2,grid⟩

theorem allocate_eq (p n : ℕ) : allocate p n (ExponentialMomentNodes.queryGrid n) (Power.atRound p n (n-1)) = plan p n := by
  simp only [allocate,Power.requests_eq,plan]

inductive Port where
  | scale (q : Plan)
  | node (q : Plan) (j : ℕ)
  | weight (q : Plan) (j : ℕ)

def put (o : Output) (a : Port) (xs : List Glyph) : Output :=
  match a with
  | .scale _ => {o with scaleStack := xs ++ o.scaleStack}
  | .node .. => {o with nodeStack := xs ++ o.nodeStack}
  | .weight .. => {o with weightStack := xs ++ o.weightStack}

theorem put_append (o : Output) (a : Port) (u v : List Glyph) :
    put (put o a v) a u = put o a (u ++ v) := by
  cases a <;> simp [put,List.append_assoc]

/-- Call sites of the same integer Horner loop. The first two use z=1.
Only the lower exponential endpoint is required for a stored node. -/
inductive Site where
  | key (q : Plan) (j : ℕ)
  | node (q : Plan) (j : ℕ)
  | weight (q : Plan) (j : ℕ)

inductive PC where
  | prepare (num grid : List Bool)
  | power (n grid k : ℕ) (a x : Native.Words)
  | busy (n grid k : ℕ) (a : Native.Words) (s : Native.Three)
  | row (q : Plan) (count : ℕ)
  | exp (site : Site) (Z : ℤ) (s r k : ℕ) (H : ℤ)
  | send (port : Port) (marks : List Unit) (bits : List Bool)
  | halt

/-! ## Finite-control intake of the real length word

During intake two copies of the length bits accumulate. One copy restores
the input cursor and the other feeds preparation. The grid tracks the largest
power of two no greater than the prefix, with a flag for a nonzero tail. -/
namespace Front

structure Grid where
  power : List Bool
  extra : Bool

def emptyGrid : Grid := ⟨[],false⟩

def advance (g : Grid) (b : Bool) : Grid :=
  match g.power with
  | [] => if b then ⟨[true],false⟩ else emptyGrid
  | _ :: _ => ⟨false :: g.power,g.extra || b⟩

def finish (g : Grid) : List Bool :=
  if g.power.isEmpty then [true] else if g.extra then false :: g.power else g.power

def Valid (n : ℕ) (g : Grid) : Prop :=
  (n = 0 ∧ g = emptyGrid) ∨
    ∃ k : ℕ, valueLE g.power = 2^k ∧ 2^k ≤ n ∧ n < 2*2^k ∧
      (g.extra = false ↔ n = 2^k)

theorem advance_valid {n : ℕ} {g : Grid} (h : Valid n g) (b : Bool) :
    Valid ((if b then 1 else 0) + 2*n) (advance g b) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨k,he,hl,hu,hx⟩
  · cases b
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨0,rfl,by decide,by decide,by decide⟩
  · have hne : g.power ≠ [] := by
      intro hn
      rw [hn,valueLE] at he
      exact (Nat.two_pow_pos k).ne he
    have eq : advance g b = ⟨false :: g.power,g.extra || b⟩ := by
      unfold advance
      split
      · contradiction
      · rfl
    rw [eq]
    right
    refine ⟨k+1,?_,?_,?_,?_⟩
    · change valueLE (false :: g.power) = _
      simp [valueLE,he,pow_succ,Nat.mul_comm]
    · rw [pow_succ]; split <;> omega
    · rw [pow_succ]; split <;> omega
    · change (g.extra || b) = false ↔ _
      cases b <;> simp [pow_succ,hx] <;> omega

private theorem ceiling_eq {n k : ℕ} (h : n ≤ 2^k)
    (small : ∀ j < k, 2^j < n) : Nat.clog 2 n = k := by
  apply Nat.le_antisymm ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h)
  by_contra! hlt
  exact (not_lt_of_ge (Nat.le_pow_clog (by decide : 1 < 2) n)) (small _ hlt)

theorem finish_valid {n : ℕ} {g : Grid} (hg : Valid n g) :
    valueLE (finish g) = ExponentialMomentNodes.queryGrid n := by
  rcases hg with ⟨rfl,rfl⟩ | ⟨k,he,hl,hu,hx⟩
  · change 1 = 2 ^ Nat.clog 2 0
    simp
  have hne : g.power ≠ [] := by
    intro hn
    rw [hn,valueLE] at he
    exact (Nat.two_pow_pos k).ne he
  have hempty : g.power.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  unfold finish ExponentialMomentNodes.queryGrid
  rw [if_neg (by simp [hempty])]
  cases hb : g.extra with
  | false =>
    have hn' := hx.mp hb
    have hc : Nat.clog 2 n = k := by
      rw [hn',Nat.clog_pow _ _ (by decide)]
    simp [he,hc]
  | true =>
    have hne : n ≠ 2^k := fun h => Bool.noConfusion (hb.symm.trans (hx.mpr h))
    have hc : Nat.clog 2 n = k+1 := by
      apply ceiling_eq (by rw [pow_succ]; omega)
      intro j hj
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ k by omega)
      omega
    simp [valueLE,he,hc,pow_succ,Nat.mul_comm]

theorem advance_size (g : Grid) (b : Bool) :
    (advance g b).power.length ≤ g.power.length+1 := by
  unfold advance
  split
  · split <;> simp [emptyGrid]
  · exact le_rfl

theorem finish_size (g : Grid) : (finish g).length ≤ g.power.length+1 := by
  unfold finish
  split
  · simp
  · split <;> simp

end Front

inductive State where
  | start (input : List Glyph)
  | scan (input : List Glyph) (seen num : List Bool) (g : Front.Grid)
  | rewind (input : List Glyph) (seen num grid : List Bool)
  | work (input : List Glyph) (out : Output) (pc : PC)

def entry := State.start

def output : State → Output
  | .work _ o _ => o
  | _ => blank

def scaleStack (s : State) := (output s).scaleStack
def nodeStack (s : State) := (output s).nodeStack
def weightStack (s : State) := (output s).weightStack

def done : State → Bool
  | .work _ _ .halt => true
  | _ => false

def launch (a : Site) (Z : ℤ) (s r : ℕ) : PC :=
  .exp a Z s r (r+8) (DyadicExpEnclosure.scale r)

def writeFrame (src : List Glyph) (o : Output) (a : Port) (k x : ℕ) : State :=
  .work src (put o a [3]) (.send a (List.replicate k ()) x.bits)

variable (p : ℕ) (eps K : ℚ)

def keyBits (n : ℕ) :=
  DyadicKeyFromFingerprint.targetBits p eps K (nodeBits p n)

def after : Port → PC
  | .scale q => .row q q.n
  | .node q j => launch (.weight q j) 1 0 q.W
  | .weight q j => .row q j

def expValue (r : ℕ) (h : ℤ) : DyadicFingerprintEvaluation.DyadicInterval :=
  let q := (h*h).fdiv (DyadicExpEnclosure.scale r)
  ⟨q-16,q+16,r+8⟩

def nodeArgument (q : Plan) (j : ℕ) (e : DyadicFingerprintEvaluation.DyadicInterval) :=
  let r := DyadicKeyFromFingerprint.targetBits p eps K q.B
  let f := DyadicFingerprintEvaluation.evaluate (j+1) e r
  let k := DyadicKeyFromFingerprint.evaluate p eps K f r
  DyadicNodeFromKey.argumentInterval k.lower k.upper q.grid
    (q.B+4)

/-- Return instructions. Rational endpoint arithmetic, roots and precision
selection here are calls to the frozen arithmetic functions. -/
def resume (src : List Glyph) (o : Output) (a : Site)
    (e : DyadicFingerprintEvaluation.DyadicInterval) : State :=
  match a with
  | .key q j =>
    let z := nodeArgument p eps K q j e
    .work src o (launch (.node q j) z.lowerNumerator z.bits (q.B+4))
  | .node q j =>
    let x := (max ((2 : ℤ)^(q.B+4+7)) e.lowerNumerator).toNat
    writeFrame src o (.node q j) (q.s+1) x
  | .weight q j =>
    let b := q.W
    let f := DyadicFingerprintEvaluation.evaluate (j+1) e (b+3)
    let y := DyadicMomentWeightEvaluation.evaluate p eps K f.lower f.upper b
    writeFrame src o (.weight q j) (b+2) y.lowerNumerator

/-- Each input or output stack moves at most one cell on its I/O path.
The arithmetic instructions operate on integer registers. In particular
a Horner iteration here still needs a trace through a bitwise divider. -/
def step : State → State
  | .start (2 :: t) => .scan t [] [] Front.emptyGrid
  | .scan (3 :: t) u num g => .rewind (3 :: t) u num (Front.finish g)
  | .scan (a :: t) u num g =>
    let b := decide (a.val = 1)
    .scan t (b :: u) (b :: num) (Front.advance g b)
  | .rewind t (b :: u) num grid => .rewind (recordBit b :: t) u num grid
  | .rewind t [] num grid => .work (2 :: t) blank (.prepare num grid)
  | .work t o (.prepare num bits) =>
    let n := valueLE num
    .work t o (.power n (valueLE bits) (n-1) (Native.factors p n) (Native.initial p n))
  | .work t o (.power n grid (k+1) a x) => .work t o (.busy n grid k a (Native.openThree a x))
  | .work t o (.busy n grid k a s) =>
    if Native.busy s then .work t o (.busy n grid k a (Native.next s))
    else .work t o (.power n grid k a (Native.sample s))
  | .work t o (.power n grid 0 _ x) =>
    let q := allocate p n grid (Native.val x)
    writeFrame t o (.scale q) q.s.bits.length q.s
  | .work t o (.send a [] _) => .work t (put o a [2]) (after a)
  | .work t o (.send a (_ :: rest) x) =>
    .work t (put o a [recordBit (x.headD false)]) (.send a rest x.tail)
  | .work t o (.row _ 0) => .work t o .halt
  | .work t o (.row q (j+1)) =>
    if q.n = 1 then writeFrame t o (.node q j) (q.s+1) 1
    else .work t o (launch (.key q j) 1 0 (DyadicKeyFromFingerprint.targetBits p eps K q.B))
  | .work t o (.exp a Z s r (k+1) h) =>
    .work t o (.exp a Z s r k (DyadicExpEnclosure.step Z (s+1)
      (DyadicExpEnclosure.scale r) (k+1) h))
  | .work t o (.exp a _ _ r 0 h) => resume p eps K t o a (expValue r h)
  | s => s

theorem done_stable {s : State} (hs : done s = true) : step p eps K s = s := by
  cases s with
  | work t o c => cases c <;> first | rfl | contradiction
  | _ => contradiction

/-- Each edge starts before the first halt. -/
inductive Walk : State → ℕ → State → Prop where
  | refl (s) : Walk s 0 s
  | next {s t k} : done s = false → Walk (step p eps K s) k t → Walk s (k+1) t

variable {p : ℕ} {eps K : ℚ} {a b c : State} {t u : ℕ}

theorem Walk.trans (h : Walk p eps K a t b) (g : Walk p eps K b u c) :
    Walk p eps K a (t+u) c := by
  induction h with
  | refl => simpa using g
  | next hh _ ih => rw [Nat.succ_add]; exact .next hh (ih g)

theorem Walk.cast (h : Walk p eps K a t b) (e : t = u) : Walk p eps K a u b := e ▸ h

theorem Walk.iterate (h : Walk p eps K a t b) :
    (step p eps K)^[t] a = b ∧ ∀ j < t, done ((step p eps K)^[j] a) = false := by
  induction h with
  | refl => exact ⟨rfl,by simp⟩
  | next hh _ ih =>
    refine ⟨by rw [Function.iterate_succ_apply,ih.1], ?_⟩
    intro j hj
    cases j with
    | zero => exact hh
    | succ j => rw [Function.iterate_succ_apply]; exact ih.2 j (by omega)

variable (p : ℕ) (eps K : ℚ)

theorem scan_walk (bits seen : List Bool) (g : Front.Grid)
    (hg : Front.Valid (valueLE seen) g) :
    ∃ r, Front.Valid (valueLE (bits.reverse ++ seen)) r ∧
      Walk p eps K (.scan (bits.map recordBit ++ [3]) seen seen g) (bits.length+1)
        (.rewind [3] (bits.reverse ++ seen) (bits.reverse ++ seen) (Front.finish r)) := by
  induction bits generalizing seen g with
  | nil => exact ⟨g,hg,.next rfl (.refl _)⟩
  | cons b bits ih =>
    obtain ⟨r,hr,eq⟩ := ih (b :: seen) (Front.advance g b) (Front.advance_valid hg b)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    refine ⟨r,hr,?_⟩
    cases b <;> exact .next rfl eq

theorem rewind_walk (bits : List Bool) (tail : List Glyph) (num grid : List Bool) :
    Walk p eps K (.rewind tail bits num grid) bits.length
      (.rewind (bits.reverse.map recordBit ++ tail) [] num grid) := by
  induction bits generalizing tail with
  | nil => exact .refl _
  | cons b bits ih =>
    simp only [List.length_cons,List.reverse_cons,List.map_append,List.map_singleton,
      List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

/-- Fixed finite-control prefix. Both the length and grid now occupy actual
LSB-first stacks. The input head has returned to the start marker. -/
theorem intake (n : ℕ) :
    ∃ grid, valueLE grid = ExponentialMomentNodes.queryGrid n ∧
      Walk p eps K (entry (pack n.bits)) (2*n.bits.length+3)
        (.work (pack n.bits) blank (.prepare n.bits grid)) := by
  obtain ⟨g,hg,h⟩ := scan_walk p eps K n.bits.reverse [] Front.emptyGrid (.inl ⟨rfl,rfl⟩)
  rw [List.reverse_reverse,List.append_nil,(bits_spec n).1] at hg
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  refine ⟨Front.finish g,Front.finish_valid hg,?_⟩
  have t := h.trans (rewind_walk p eps K n.bits [3] n.bits (Front.finish g))
  rw [show 2*n.bits.length+3 = n.bits.length+1+n.bits.length+1+1 by omega]
  exact .next rfl (t.trans (.next rfl (.refl _)))

private theorem shift (x : List Bool) :
    decide (valueLE x % 2 = 1) = x.headD false ∧ valueLE x / 2 = valueLE x.tail := by
  cases x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b t =>
    cases b <;> simp [valueLE,List.headD]
    all_goals omega

/-- The writer pops one width mark per step. Exhausting the payload early
merely writes high zeros. The bounds below show that no true bit is lost. -/
theorem send_walk (src : List Glyph) (o : Output) (a : Port) (k : ℕ) (x : List Bool) :
    Walk p eps K (.work src o (.send a (List.replicate k ()) x)) (k+1)
      (.work src (put o a (2 :: (digits k (valueLE x)).reverse.map recordBit)) (after a)) := by
  induction k generalizing o x with
  | zero => exact .next rfl (.refl _)
  | succ k ih =>
    have h := ih (put o a [recordBit (x.headD false)]) x.tail
    rw [put_append] at h
    rw [digits,(shift x).1,(shift x).2,List.reverse_cons,List.map_append,List.map_singleton,
      List.replicate_succ]
    exact .next rfl h

theorem write_walk (src : List Glyph) (o : Output) (a : Port) (k x : ℕ) :
    Walk p eps K (writeFrame src o a k x) (k+1)
      (.work src (put o a (pack (digits k x))) (after a)) := by
  have h := send_walk p eps K src (put o a [3]) a k x.bits
  rw [put_append,(bits_spec x).1] at h
  exact h

theorem horner_walk (src : List Glyph) (o : Output) (a : Site) (Z : ℤ)
    (s r k : ℕ) (h : ℤ) :
    Walk p eps K (.work src o (.exp a Z s r k h)) (k+1)
      (resume p eps K src o a (expValue r
        (DyadicExpEnclosure.horner Z (s+1) (DyadicExpEnclosure.scale r) k h))) := by
  induction k generalizing h with
  | zero => exact .next rfl (.refl _)
  | succ k ih => exact .next rfl (ih _)

def lowerExp (Z : ℤ) (s r : ℕ) : DyadicFingerprintEvaluation.DyadicInterval :=
  let q := DyadicExpEnclosure.enclose Z s r
  ⟨q.1,q.2,r+8⟩

theorem exp_walk (src : List Glyph) (o : Output) (a : Site) (Z : ℤ) (s r : ℕ) :
    Walk p eps K (.work src o (launch a Z s r)) (r+9)
      (resume p eps K src o a (lowerExp Z s r)) :=
  horner_walk p eps K src o a Z s r (r+8) (DyadicExpEnclosure.scale r)

def xs (n j : ℕ) := digits (scaleBits p n+1) (nodeWord p eps K n j)
def ys (n j : ℕ) := digits (weightBits p n+2) (weightWord p eps K n j)

def initialOutput (n : ℕ) : Output := ⟨pack (scaleBits p n).bits,[],[]⟩

def startTime (n : ℕ) := 2*n.bits.length+3 + (Native.total p n+1) +
    ((scaleBits p n).bits.length+1+1)

theorem busy_walk (src : List Glyph) (n grid k : ℕ) (a x : Native.Words) :
    Walk p eps K (.work src blank (.busy n grid k a (Native.openThree a x)))
      (Native.duration a x+1) (.work src blank (.power n grid k a (Native.result a x))) := by
  let v := Native.openThree a x
  let d := Native.duration a x
  have h : ∀ i ≤ d, Walk p eps K (.work src blank (.busy n grid k a v)) i
      (.work src blank (.busy n grid k a (Native.next^[i] v))) := by
    intro i hi
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      apply (ih (by omega)).trans
      apply Walk.next rfl
      rw [step, if_pos (Native.before a x hi),Function.iterate_succ_apply']
      exact .refl _
  apply (h d le_rfl).trans
  apply Walk.next rfl
  obtain ⟨hh,hr⟩ := Native.complete a x
  rw [step,if_neg (by rw [hh]; decide),hr]
  exact .refl _

theorem power_walk (src : List Glyph) (n grid k : ℕ) (a x : Native.Words) :
    Walk p eps K (.work src blank (.power n grid k a x)) (Native.workTime a k x)
      (.work src blank (.power n grid 0 a ((Native.result a)^[k] x))) := by
  induction k generalizing x with
  | zero => exact .refl _
  | succ k ih =>
    rw [Native.workTime,Function.iterate_succ_apply]
    have h : Walk p eps K (.work src blank (.power n grid (k+1) a x)) (Native.duration a x + 2)
        (.work src blank (.power n grid k a (Native.result a x))) :=
      .next rfl (busy_walk p eps K src n grid k a x)
    exact h.trans (ih _)

theorem begin_walk (n : ℕ) :
    Walk p eps K (entry (pack n.bits)) (startTime p n)
      (.work (pack n.bits) (initialOutput p n) (.row (plan p n) n)) := by
  let a := Native.factors p n
  let x := Native.initial p n
  obtain ⟨g,he,hi⟩ := intake p eps K n
  have hp : Walk p eps K (.work (pack n.bits) blank (.prepare n.bits g)) (Native.total p n+1)
      (.work (pack n.bits) blank
        (.power n (ExponentialMomentNodes.queryGrid n) 0 a ((Native.result a)^[n-1] x))) := by
    apply Walk.next rfl
    rw [step,he,(bits_spec n).1]
    exact power_walk p eps K _ _ _ _ _ _
  apply (hi.trans hp).trans
  have h := write_walk p eps K (pack n.bits) blank (.scale (plan p n))
    (scaleBits p n).bits.length (scaleBits p n)
  rw [(bits_spec _).2.2] at h
  simp only [put,blank,List.append_nil] at h
  apply Walk.next rfl
  have hv : Native.val ((Native.result a)^[n-1] x) = Power.atRound p n (n-1) := by
    rw [Native.final_value p n (n-1) x,Native.val_initial]; rfl
  rw [step,hv,allocate_eq]
  exact h

def nodeTime (n : ℕ) :=
  1 + (if n = 1 then 0 else keyBits p eps K n + 9 + (nodeBits p n+4+9))

theorem node_walk (src : List Glyph) (o : Output) (n j : ℕ) :
    Walk p eps K (.work src o (.row (plan p n) (j+1))) (nodeTime p eps K n)
      (writeFrame src o (.node (plan p n) j) (scaleBits p n+1) (nodeWord p eps K n j)) := by
  unfold nodeTime nodeWord
  by_cases hn : n = 1
  · rw [if_pos hn,if_pos hn]
    subst n
    exact .next rfl (.refl _)
  · rw [if_neg hn,if_neg hn, Nat.add_comm 1]
    apply Walk.next rfl
    simp only [step,show (plan p n).n = n by rfl,if_neg hn]
    let r := keyBits p eps K n
    let z := nodeArgument p eps K (plan p n) j (lowerExp 1 0 r)
    exact (exp_walk p eps K src o (.key (plan p n) j) 1 0 r).trans
      (exp_walk p eps K src o (.node (plan p n) j) z.lowerNumerator z.bits (nodeBits p n+4))

def rowTime (n : ℕ) := nodeTime p eps K n + (scaleBits p n+1+1) +
    (weightBits p n+9) + (weightBits p n+2+1)

theorem row_walk (src : List Glyph) (o : Output) (n j : ℕ) :
    Walk p eps K (.work src o (.row (plan p n) (j+1))) (rowTime p eps K n)
      (.work src (put (put o (.node (plan p n) j) (pack (xs p eps K n j))) (.weight (plan p n) j)
        (pack (ys p eps K n j))) (.row (plan p n) j)) :=
  (((node_walk p eps K src o n j).trans
    (write_walk p eps K src o (.node (plan p n) j) (scaleBits p n+1) (nodeWord p eps K n j))).trans
    (exp_walk p eps K src _ (.weight (plan p n) j) 1 0 (weightBits p n))).trans
    (write_walk p eps K src _ (.weight (plan p n) j) (weightBits p n+2) (weightWord p eps K n j))

/-- At the top of the loop, precisely the rows j through n-1 have been
written. Working downwards lets a consumer pop them in ascending order. -/
def suffixOut (n j : ℕ) : Output :=
  ⟨pack (scaleBits p n).bits, table (xs p eps K n) j (n-j), table (ys p eps K n) j (n-j)⟩

theorem rows_walk (src : List Glyph) (n j : ℕ) (hj : j ≤ n) :
    Walk p eps K (.work src (suffixOut p eps K n j) (.row (plan p n) j))
      (j * rowTime p eps K n) (.work src (suffixOut p eps K n 0) (.row (plan p n) 0)) := by
  induction j with
  | zero => rw [Nat.zero_mul]; exact .refl _
  | succ j ih =>
    have hx : put (put (suffixOut p eps K n (j+1)) (.node (plan p n) j) (pack (xs p eps K n j)))
        (.weight (plan p n) j) (pack (ys p eps K n j)) = suffixOut p eps K n j := by
      simp only [suffixOut,put, show n-j = n-(j+1)+1 by omega,table_next]
    have h := row_walk p eps K src (suffixOut p eps K n (j+1)) n j
    rw [hx] at h
    rw [Nat.succ_mul,Nat.add_comm (j * rowTime p eps K n)]
    exact h.trans (ih (by omega))

def ticks (n : ℕ) := startTime p n + n * rowTime p eps K n + 1

def finalState (n : ℕ) : State :=
  .work (pack n.bits) (suffixOut p eps K n 0) .halt

theorem full_walk (n : ℕ) :
    Walk p eps K (entry (pack n.bits)) (ticks p eps K n) (finalState p eps K n) := by
  have h := rows_walk p eps K (pack n.bits) n n le_rfl
  have hs : suffixOut p eps K n n = initialOutput p n := by
    simp [suffixOut,initialOutput,table]
  rw [hs] at h
  exact ((begin_walk p eps K n).trans h).trans (.next rfl (.refl _))

theorem first_done (n : ℕ) :
    let s := entry (pack n.bits)
    let t := ticks p eps K n
    (step p eps K)^[t] s = finalState p eps K n ∧
    done ((step p eps K)^[t] s) = true ∧
    ∀ j < t, done ((step p eps K)^[j] s) = false := by
  obtain ⟨e,h⟩ := (full_walk p eps K n).iterate
  exact ⟨e,e.symm ▸ (show done (finalState p eps K n) = true from rfl),h⟩

theorem rows_length {f : ℕ → List Bool} {k : ℕ} (h : ∀ j, (f j).length = k)
    (i n : ℕ) : (table f i n).length = n * (k+2) := by
  induction n generalizing i with
  | zero => simp [table]
  | succ n ih => rw [table_next,List.length_append,pack_length,h,ih,Nat.succ_mul,Nat.add_comm]

theorem read_at {f : ℕ → List Bool} {k : ℕ} (h : ∀ j, (f j).length = k)
    {n : ℕ} (j : Fin n) :
    readRecord ((table f 0 n).drop (j.val*(k+2))) =
      some ⟨f j.val,table f (j.val+1) (n-(j.val+1)),k+2⟩ := by
  let rest := n-(j.val+1)
  have e := table_split f j.val (rest+1)
  rw [show j.val+(rest+1) = n by dsimp [rest]; omega] at e
  rw [e,← rows_length h 0 j.val,List.drop_left,table_read,h]

theorem scale_read (n : ℕ) :
    let f := finalState p eps K n
    let s := scaleBits p n
    readRecord (scaleStack f) = some ⟨s.bits,[],s.bits.length+2⟩ ∧ valueLE s.bits = s := by
  have h := read_pack (scaleBits p n).bits []
  rw [List.append_nil] at h
  exact ⟨h,(bits_spec _).1⟩

theorem node_read {n : ℕ} (j : Fin n) :
    let k := scaleBits p n+1
    readRecord ((nodeStack (finalState p eps K n)).drop (j.val*(k+2))) =
      some ⟨xs p eps K n j.val,table (xs p eps K n) (j.val+1) (n-(j.val+1)),k+2⟩ :=
  read_at (f := xs p eps K n) (fun _ => digits_length _ _) j

theorem weight_read {n : ℕ} (j : Fin n) :
    let k := weightBits p n+2
    readRecord ((weightStack (finalState p eps K n)).drop (j.val*(k+2))) =
      some ⟨ys p eps K n j.val,table (ys p eps K n) (j.val+1) (n-(j.val+1)),k+2⟩ :=
  read_at (f := ys p eps K n) (fun _ => digits_length _ _) j

/-- Number of glyphs live in the input, reversal scratch and output stacks.
This projection excludes the internal arithmetic workspace. -/
def cells : State → ℕ
  | .start t => t.length
  | .scan t b num g => t.length + b.length + num.length + g.power.length
  | .rewind t b num grid => t.length + b.length + num.length + grid.length
  | .work t o _ => t.length + o.scaleStack.length + o.nodeStack.length + o.weightStack.length

private theorem put_cell (t : List Glyph) (o : Output) (a : Port) (g : Glyph) (u v : PC) :
    cells (.work t (put o a [g]) u) = cells (.work t o v) + 1 := by
  cases a <;> simp [cells,put] <;> omega

theorem step_cells (s : State) : cells (step p eps K s) ≤ cells s + 2 := by
  cases s with
  | start l =>
    cases l with
    | nil => exact Nat.le_add_right _ _
    | cons g t =>
      fin_cases g <;> simp [step,cells,Front.emptyGrid]
      omega
  | scan l b z g =>
    have h0 := Front.advance_size g false
    have h1 := Front.advance_size g true
    have hf := Front.finish_size g
    cases l with
    | nil => exact Nat.le_add_right _ _
    | cons a t => fin_cases a <;> simp [step,cells] <;> omega
  | rewind t b n grid =>
    cases b <;> simp [step,cells,blank] <;> omega
  | work t o pc =>
    apply le_trans _ (Nat.le_succ (cells (.work t o pc) + 1))
    cases pc with
    | halt => exact Nat.le_succ _
    | prepare => exact Nat.le_succ _
    | busy =>
      rw [step]
      split <;> exact Nat.le_succ _
    | power n grid k a x =>
      cases k with
      | zero => exact le_of_eq (put_cell _ _ _ _ _ _)
      | succ k => exact Nat.le_succ _
    | send a w x =>
      cases w <;> rw [step] <;> exact le_of_eq (put_cell _ _ _ _ _ _)
    | row n j =>
      cases j with
      | zero => exact Nat.le_succ _
      | succ j =>
        rw [step]
        split
        · exact le_of_eq (put_cell _ _ _ _ _ _)
        · exact Nat.le_succ _
    | exp a Z s r k h =>
      cases k with
      | succ k => exact Nat.le_succ _
      | zero =>
        cases a with
        | key => exact Nat.le_succ _
        | node => exact le_of_eq (put_cell _ _ _ _ _ _)
        | weight => exact le_of_eq (put_cell _ _ _ _ _ _)

theorem trace_cells (n t : ℕ) :
    cells ((step p eps K)^[t] (entry (pack n.bits))) ≤ n.bits.length + 2 + 2*t := by
  induction t with
  | zero => exact le_of_eq (pack_length _)
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    apply (step_cells p eps K _).trans
    omega

/-- Pop exactly j preceding frames. No offsets, widths or tables of
answers are arguments to this reader. -/
def field : ℕ → List Glyph → Option F4ReciprocalBitStream.ReadResult
  | 0, t => readRecord t
  | j+1, t => (readRecord t).bind (fun r => field j r.tail)

def wordAt (t : List Glyph) (j : ℕ) :=
  match field j t with
  | some r => r.bitsLE
  | none => []

theorem field_table (f : ℕ → List Bool) (i n j : ℕ) (h : j < n) :
    field j (table f i n) =
      some ⟨f (i+j),table f (i+j+1) (n-(j+1)),(f (i+j)).length+2⟩ := by
  induction j generalizing i n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => exact table_read f i n
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [field,table_read]
      change field j (table f (i+1) n) = _
      rw [ih (i+1) n (by omega)]
      rw [show i+1+j = i+(j+1) by omega, Nat.succ_sub_succ_eq_sub]

theorem wordAt_table (f : ℕ → List Bool) {n : ℕ} (j : Fin n) :
    wordAt (table f 0 n) j.val = f j.val := by
  simp only [wordAt,field_table f 0 n j.val j.isLt,zero_add]

def decode (n : ℕ) (s : State) : ComputedMomentAccumulator.Records n :=
  ⟨valueLE (wordAt (scaleStack s) 0),
   fun i => (valueLE (wordAt (nodeStack s) i.val) : ℤ),
   fun i => valueLE (wordAt (weightStack s) i.val),
   fun i => (wordAt (weightStack s) i.val).length⟩

section Decode

variable {p m : ℕ} {eps K : ℚ} (L : BosRead.Layout p)
  (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)

include L heps hK

theorem decoded_records (m : ℕ) :
    decode (m+1) (finalState p eps K (m+1)) = records p eps K m := by
  let s := finalState p eps K (m+1)
  have h0 : valueLE (wordAt (scaleStack s) 0) = (records p eps K m).nodeBits := by
    obtain ⟨e,h⟩ := scale_read p eps K (m+1)
    change readRecord (scaleStack s) = _ at e
    rw [scaleBits_eq,wordAt,field,e]
    exact h
  have hx (j : Fin (m+1)) :
      (valueLE (wordAt (nodeStack s) j.val) : ℤ) = (records p eps K m).nodes j := by
    have h := nodeWord_spec L heps hK j
    change (valueLE (wordAt (table (xs p eps K (m+1)) 0 (m+1)) j.val) : ℤ) = _
    rw [wordAt_table _ j,xs,digits_value h.2,h.1]
  have hy (j : Fin (m+1)) : valueLE (wordAt (weightStack s) j.val) =
      (records p eps K m).weightNumerators j := by
    have h := weightWord_spec L heps hK j
    change valueLE (wordAt (table (ys p eps K (m+1)) 0 (m+1)) j.val) = _
    rw [wordAt_table _ j,ys,digits_value h.2.2,h.1]
  have hw (j : Fin (m+1)) : (wordAt (weightStack s) j.val).length =
      (records p eps K m).weightBits j := by
    change (wordAt (table (ys p eps K (m+1)) 0 (m+1)) j.val).length = _
    rw [wordAt_table _ j,ys,digits_length,(weightWord_spec L heps hK j).2.1]
  change decode (m+1) s = _
  rw [decode,h0,funext hx,funext hy,funext hw]

/-- (F.4) for the *popped* values at the actual stopping time. -/
theorem error_spec (m : ℕ) :
    let n := m+1
    let stop := (step p eps K)^[ticks p eps K n] (entry (pack n.bits))
    SourcedReferenceLoader.EvaluationBounds p (decode n stop)
      (ExponentialMomentNodes.momentNodes p eps K n)
      (ReferenceMomentWeights.momentWeights p eps K n)
      (DecodePrecisionSchedule.precision (nodeBits p n))
      (DecodePrecisionSchedule.precision (weightBits p n)) := by
  dsimp only
  rw [(first_done p eps K _).1,decoded_records L heps hK]
  exact GeneratedLoaderMomentRecords.generatedEvaluationBounds L heps hK

end Decode

/-- Width bound used to partition the control trace, with no factor of n
hidden in the rate. -/
def widthCoeff (p : ℕ) := 3 * (17 + Nat.clog 2 p) + 3

def visitsWidth (p n : ℕ) := max (nodeBits p n) (weightBits p n) + 1

theorem width_bound (n : ℕ) (hn : 0 < n) :
    visitsWidth p n + (n+2) ≤ widthCoeff p * (n+2)^2 := by
  obtain ⟨ha,hb,_⟩ := ParameterEvaluationPrecision.requestWidths_le p n hn
  have hw := max_le ha hb
  have hL : Nat.clog 2 (n+2) ≤ n+2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have hbase : 12 + Nat.clog 2 p + 5 * Nat.clog 2 (n+2) ≤ (17 + Nat.clog 2 p) * (n+2) := by
    rw [Nat.add_mul]
    have h := Nat.le_mul_of_pos_right (Nat.clog 2 p) (by omega : 0 < n+2)
    omega
  have hmain := Nat.mul_le_mul (show n+6 ≤ 3*(n+2) by omega) hbase
  have hsq := Nat.le_mul_of_pos_right (n+2) (by omega : 0 < n+2)
  change max (nodeBits p n) (weightBits p n) ≤
    (n+6)*(12 + Nat.clog 2 p + 5 * Nat.clog 2 (n+2)) + 2*n at hw
  unfold visitsWidth widthCoeff
  calc
    _ ≤ 3*(n+2)*((17 + Nat.clog 2 p)*(n+2)) + 3*((n+2)*(n+2)) := by omega
    _ = _ := by ring

def overhead (n : ℕ) := 2*n.bits.length+3 + 1 + ((scaleBits p n).bits.length+1+1)

def rowRate := 8 * widthCoeff p + DyadicKeyFromFingerprint.targetBits p eps K 0 + 100

/-- One row including both the intake and exit costs. Native power rounds
have their own bound and are added before partitioning. -/
theorem cap_bound (n : ℕ) (hn : 0 < n) :
    overhead p n + rowTime p eps K n + 1 ≤
      rowRate p eps K * (n+2)^4 * Nat.clog 2 (n+2) := by
  have hw := width_bound p n hn
  unfold visitsWidth at hw
  have hb := (bits_spec n).2.1
  have hs := (bits_spec (scaleBits p n)).2.1
  have hs' : scaleBits p n ≤ nodeBits p n+12 := by unfold scaleBits; split <;> omega
  have hk : keyBits p eps K n = nodeBits p n +
      DyadicKeyFromFingerprint.targetBits p eps K 0 := by
    simp [keyBits,DyadicKeyFromFingerprint.targetBits]
  have hL := Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)
  have hD : 0 < (n+2)^2 := by positivity
  apply le_trans _ (Nat.le_mul_of_pos_right _ hL)
  apply le_trans _ (Nat.mul_le_mul_left (rowRate p eps K)
    (Nat.pow_le_pow_right (show 0 < n+2 by omega) (by decide : 2 ≤ 4)))
  unfold rowRate
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 8]
  have hk' := Nat.le_mul_of_pos_right (DyadicKeyFromFingerprint.targetBits p eps K 0) hD
  unfold overhead rowTime nodeTime
  split <;> omega

def rate := Native.mulRate p + rowRate p eps K

def scanCap (n : ℕ) := rate p eps K * (n+2)^4 * Nat.clog 2 (n+2)

theorem ticks_bound (n : ℕ) (hn : 0 < n) :
    ticks p eps K n ≤ n * scanCap p eps K n := by
  let c := rowRate p eps K * (n+2)^4 * Nat.clog 2 (n+2)
  have h := cap_bound p eps K n hn
  have he : startTime p n = overhead p n + Native.total p n := by
    unfold startTime overhead
    omega
  have lift : overhead p n + n * rowTime p eps K n + 1 ≤ n*c := by
    have hs := Nat.le_mul_of_pos_left (overhead p n + 1) hn
    have h1 := Nat.mul_le_mul_left n h
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at h1
    rw [Nat.mul_add,Nat.mul_one] at hs
    unfold c
    omega
  have hl := Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)
  have hm := (Native.total_bound p n).trans
    (Nat.mul_le_mul_left n (Nat.le_mul_of_pos_right _ hl))
  unfold c at lift
  rw [ticks,he,scanCap,rate,Nat.add_mul,Nat.add_mul,Nat.mul_add]
  omega

/-- Contiguous, positive segments cut directly from the deterministic trace.
The final one can be shorter. There is no padding after the first halt. -/
def cut (cap : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,t => if t = 0 then [] else min t cap :: cut cap k (t-cap)

theorem cut_spec (cap k t : ℕ) (h : t ≤ k*cap) :
    (cut cap k t).sum = t ∧ (cut cap k t).length ≤ k ∧
      ∀ x ∈ cut cap k t, 0 < x ∧ x ≤ cap := by
  induction k generalizing t with
  | zero =>
    rw [Nat.zero_mul] at h
    exact ⟨(Nat.eq_zero_of_le_zero h).symm,le_rfl,by simp [cut]⟩
  | succ k ih =>
    rw [Nat.succ_mul] at h
    rw [cut]
    split
    · subst t; simp
    · have hp : 0 < cap := by
        by_contra! hh
        rw [Nat.eq_zero_of_le_zero hh,Nat.mul_zero] at h
        omega
      obtain ⟨hs,hl,hm⟩ := ih (t-cap) (by omega)
      rw [List.sum_cons,hs,List.length_cons]
      refine ⟨by omega,Nat.succ_le_succ hl,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by omega,min_le_right _ _⟩
      · exact hm _ hx

def segments (n : ℕ) := cut (scanCap p eps K n) n (ticks p eps K n)

theorem segments_spec (m : ℕ) :
    let n := m+1
    let ts := segments p eps K n
    ts.sum = ticks p eps K n ∧ ts.length ≤ n * visitsWidth p n ∧
      ∀ t ∈ ts, t ≤ rate p eps K * (n+2)^4 * Nat.clog 2 (n+2) := by
  obtain ⟨hs,hl,hc⟩ := cut_spec _ _ _ (ticks_bound p eps K (m+1) (Nat.succ_pos _))
  exact ⟨hs,hl.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),fun t ht => (hc t ht).2⟩

/-- End-to-end **control** trace. Calls in prepare and resume and the
integer arithmetic in an exponential iteration are still macro operations.
The bounds on ts concern this step, not their bit-level expansion. -/
theorem run_spec {p m : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) :
    let n := m+1
    let init := entry (frame n.bits.reverse)
    let ts := segments p eps K n
    let stop := (step p eps K)^[ts.sum] init
    (∀ i < ts.sum, done ((step p eps K)^[i] init) = false) ∧
    done stop = true ∧ step p eps K stop = stop ∧
    stop = .work (frame n.bits.reverse) (suffixOut p eps K n 0) .halt ∧
    decode n stop = records p eps K m ∧
    ts.length ≤ n * (max (nodeBits p n) (weightBits p n) + 1) ∧
    (∀ t ∈ ts, t ≤ rate p eps K * (n+2)^4 * Nat.clog 2 (n+2)) ∧
    ∀ i ≤ ts.sum, cells ((step p eps K)^[i] init) ≤ n.bits.length+2+2*ts.sum := by
  obtain ⟨hs,hl,hb⟩ := segments_spec p eps K m
  obtain ⟨he,hd,hf⟩ := first_done p eps K (m+1)
  dsimp only
  rw [hs]
  refine ⟨hf,hd,done_stable p eps K hd,he,?_,hl,hb,fun i hi =>
    (trace_cells p eps K _ i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hi) _)⟩
  change decode (m+1) ((step p eps K)^[ticks p eps K (m+1)] (entry (pack (m+1).bits))) = _
  rw [he, decoded_records L heps hK]


/-- The input socket is exactly the canonical frame exported by Inlet.
The padded original and the length copier are not part of this clock. -/
def terminal (n : ℕ) (src : List Glyph) :=
  (step p eps K)^[(segments p eps K n).sum] (entry src)

theorem inlet_spec {m : ℕ} {src : List Glyph}
    (hc : src = frame (m+1).bits.reverse) :
    let n := m+1
    let ts := segments p eps K n
    ts.length ≤ n * (max (nodeBits p n) (weightBits p n) + 1) ∧
    (∀ t ∈ ts, t ≤ rate p eps K * (n+2)^4 * Nat.clog 2 (n+2)) ∧
    (∀ i < ts.sum, done ((step p eps K)^[i] (entry src)) = false) ∧
    done (terminal p eps K n src) = true ∧
    terminal p eps K n src = .work src (suffixOut p eps K n 0) .halt := by
  subst src
  obtain ⟨hs,hl,hb⟩ := segments_spec p eps K m
  obtain ⟨he,hd,hf⟩ := first_done p eps K (m+1)
  dsimp only [terminal]
  rw [hs]
  exact ⟨hl,hb,hf,hd,he⟩

/-- The same prefix of pairs is skipped on *both* tapes by the consumer. -/
def pairs (n k : ℕ) :=
  (List.range' 0 k).map fun i => (xs p eps K n i,ys p eps K n i)

theorem selected {m : ℕ} {src : List Glyph} (hc : src = frame (m+1).bits.reverse)
    (j : Fin (m+1)) :
    let n := m+1
    let stop := terminal p eps K n src
    let prior := pairs p eps K n j.val
    prior.length = j.val ∧
    scaleStack stop = frame (scaleBits p n).bits.reverse ∧
    nodeStack stop = (prior.flatMap fun a => frame a.1.reverse) ++
      frame (xs p eps K n j.val).reverse ++ table (xs p eps K n) (j.val+1) (m-j.val) ∧
    weightStack stop = (prior.flatMap fun a => frame a.2.reverse) ++
      frame (ys p eps K n j.val).reverse ++ table (ys p eps K n) (j.val+1) (m-j.val) := by
  have splitTable (f : ℕ → List Bool) :
      table f 0 (m+1) = table f 0 j.val ++ pack (f j.val) ++ table f (j.val+1) (m-j.val) := by
    have ht := table_split f j.val (m-j.val+1)
    rw [show j.val+(m-j.val+1) = m+1 by omega, table_next f j.val, ← List.append_assoc] at ht
    exact ht
  dsimp only
  rw [(inlet_spec p eps K hc).2.2.2.2]
  refine ⟨by simp [pairs],rfl,?_,?_⟩
  · simpa only [nodeStack, output, suffixOut, Nat.sub_zero, pairs,List.flatMap_map,Function.comp_apply,table,pack]
      using splitTable (xs p eps K (m+1))
  · simpa only [weightStack, output, suffixOut, Nat.sub_zero, pairs,List.flatMap_map,Function.comp_apply,table,pack]
      using splitTable (ys p eps K (m+1))

theorem selected_values {p m : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (j : Fin (m+1)) :
    let R := records p eps K m
    let x := xs p eps K (m+1) j.val
    let y := ys p eps K (m+1) j.val
    (valueLE x : ℤ) = R.nodes j ∧ x.length = R.nodeBits+1 ∧
    valueLE y = R.weightNumerators j ∧ y.length = R.weightBits j := by
  obtain ⟨hx,hb⟩ := nodeWord_spec L heps hK j
  obtain ⟨hy,hw,hu⟩ := weightWord_spec L heps hK j
  dsimp only [xs,ys]
  rw [digits_value hb,digits_length,scaleBits_eq,digits_value hu,digits_length,hw]
  exact ⟨hx,rfl,hy,rfl⟩

theorem singleton {p : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    {src : List Glyph} (hc : src = frame (1 : ℕ).bits.reverse) :
    let R := records p eps K 0
    let y := ys p eps K 1 0
    let stop := terminal p eps K 1 src
    output stop = ⟨frame [],frame [true],frame y.reverse⟩ ∧
    valueLE y = R.weightNumerators 0 ∧ y.length = R.weightBits 0 := by
  dsimp only
  rw [(inlet_spec p eps K (m := 0) hc).2.2.2.2]
  exact ⟨by simp [output,suffixOut,table_next,show xs p eps K 1 0 = [true] by rfl,
    show (scaleBits p 1).bits = [] by simp [scaleBits],show ∀ f i, table f i 0 = [] from
      fun f i => by simp [table],pack], (selected_values L heps hK (m := 0) 0).2.2⟩

/-- Number of signed Horner updates in a row, before expanding an update
into its integer product and floor division. No key or node call at n = 1. -/
def updates (n : ℕ) := (if n = 1 then 0 else
    keyBits p eps K n + 8 + (nodeBits p n + 4 + 8)) + (weightBits p n + 8)

def returns (n : ℕ) := if n = 1 then 1 else 3

theorem ticks_decompose (n : ℕ) :
    ticks p eps K n = (2*n.bits.length+3) + 1 + Native.total p n +
      ((scaleBits p n).bits.length+2) +
      n * (1 + updates p eps K n + returns n + (scaleBits p n+2) + (weightBits p n+3)) + 1 := by
  have er : rowTime p eps K n =
      1 + updates p eps K n + returns n + (scaleBits p n+2) + (weightBits p n+3) := by
    unfold rowTime nodeTime updates returns
    split <;> omega
  rw [ticks,er,startTime]
  omega

/-- C+0 is a read-only, already canonical, four-symbol stack. Recover
its unique logical word from the physical stack equation. This does not
implement the upstream leading-zero loop or claim a physical evaluation
of the arithmetic operations in step. -/
theorem shared_length {p m : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    {src : List Glyph} {h lane : ℝ} (hh : 0 < h)
    (hs : lane = h * Stack.encode src)
    (hc : lane = h * Stack.encode (frame (m+1).bits.reverse)) :
    let n := m+1
    let stop := terminal p eps K n src
    src = frame n.bits.reverse ∧
    stop = .work src (suffixOut p eps K n 0) .halt ∧
    decode n stop = records p eps K m ∧
    SourcedReferenceLoader.EvaluationBounds p (decode n stop)
      (ExponentialMomentNodes.momentNodes p eps K n)
      (ReferenceMomentWeights.momentWeights p eps K n)
      (DecodePrecisionSchedule.precision (nodeBits p n))
      (DecodePrecisionSchedule.precision (weightBits p n)) := by
  have hx : src = frame (m+1).bits.reverse :=
    Stack.encode_injective (mul_left_cancel₀ hh.ne' (hs.symm.trans hc))
  subst src
  dsimp only [terminal]
  rw [(segments_spec p eps K m).1]
  refine ⟨rfl,(first_done p eps K _).1,?_,error_spec L heps hK m⟩
  change decode (m+1) ((step p eps K)^[ticks p eps K (m+1)] (entry (pack (m+1).bits))) = _
  rw [(first_done p eps K _).1,decoded_records L heps hK]

/-! ## D.3 following the actual G.3 setup

The shared length has already been trimmed by SharedLength. The other
three source stacks are G.3 slots 13, 14, 15. None of slots 3 through 12
is traversed here, in particular the padded copy in slot 4. The step count
below starts at four private input cursors. Retaining the shared bank and
the physical cost of installing the cursors are separate issues.

The front end reads one symbol per active lane, with no numerical
registers. A finite carry transducer writes the full scale frame. Only
after it halts do we take the numerical interpretation of the tapes to
enter the existing mixed row program. There is no call to PC.prepare,
Power.requests, a power machine or a length copier on this route. -/
namespace Configured
open ConstantParserPrefixCost (binary)

abbrev Tape := List Glyph

structure Bank where
  c0 : Tape
  setup : Fin 16 → Tape

def Inputs (a : Bank) (p n : ℕ) : Prop :=
  a.c0 = frame n.bits.reverse ∧
  a.setup 13 = frame (binary (nodeBits p n)) ∧
  a.setup 14 = frame (binary (weightBits p n)) ∧
  a.setup 15 = frame (binary (ExponentialMomentNodes.queryGrid n))

/-- A local clock theorem, including the strict prefix. -/
def First {α : Type} (f : α → α) (stop : α → Bool) (a : α) (ticks : ℕ) (b : α) : Prop :=
  f^[ticks] a = b ∧ stop b = true ∧ ∀ j < ticks, stop (f^[j] a) = false

theorem First.next {α : Type} {f : α → α} {stop : α → Bool} {a b : α} {k : ℕ}
    (h : stop a = false) (e : First f stop (f a) k b) : First f stop a (k+1) b := by
  refine ⟨by rw [Function.iterate_succ_apply,e.1],e.2.1,?_⟩
  intro j hj
  cases j with
  | zero => exact h
  | succ j => rw [Function.iterate_succ_apply]; exact e.2.2 j (by omega)

theorem First.after {α : Type} {f : α → α} {stop : α → Bool} {a b : α} {k t : ℕ}
    (h : First f stop a k b) (e : f b = b) (ht : k ≤ t) : f^[t] a = b := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm,Function.iterate_add_apply,h.1,Function.iterate_fixed e]

theorem First.lower {α : Type} {f : α → α} {stop : α → Bool} {a b : α} {k t : ℕ}
    (h : First f stop a k b) (ht : stop (f^[t] a) = true) : k ≤ t := by
  by_contra! lt
  rw [h.2.2 _ lt] at ht
  contradiction

/-- A frame is read from the sign through the stop into a LSB-first word.
The Boolean flag records the exact payload [true] without a look-ahead. -/
inductive Reader where
  | sign (src : Tape)
  | copy (src : Tape) (dst : List Bool) (one : Bool)
  | closed (dst : List Bool) (one : Bool)
  | invalid

def takeBit : Reader → Reader
  | .sign (2 :: t) => .copy t [] false
  | .copy (3 :: _) dst one => .closed dst one
  | .copy (a :: t) dst _ =>
    let b := decide (a.val = 1)
    .copy t (b :: dst) (b && dst.isEmpty)
  | .closed dst one => .closed dst one
  | _ => .invalid

def closed : Reader → Bool
  | .closed .. => true
  | _ => false

def single (x : List Bool) := decide (x = [true])

def ready (x : List Bool) := Reader.closed x (single x)

private theorem copy_first (x u : List Bool) :
    First takeBit closed (.copy (x.map recordBit ++ [3]) u (single u))
      (x.length+1) (ready (x.reverse ++ u)) := by
  induction x generalizing u with
  | nil => exact First.next rfl (show First takeBit closed (ready u) 0 (ready u)
        from ⟨rfl,rfl,by simp⟩)
  | cons b x ih =>
    have hx : takeBit (.copy ((b::x).map recordBit ++ [3]) u (single u)) =
        .copy (x.map recordBit ++ [3]) (b::u) (single (b::u)) := by
      cases b <;> cases u <;> rfl
    refine First.next rfl ?_
    rw [hx,List.reverse_cons,List.append_assoc]
    exact ih (b::u)

theorem read_first (x : List Bool) :
    First takeBit closed (.sign (frame x)) (x.length+2) (ready x.reverse) := by
  have h := copy_first x []
  rw [List.append_nil] at h
  exact First.next rfl h

structure Four (α : Type) where
  len : α
  node : α
  weight : α
  grid : α

def Four.map {α β : Type} (f : α → β) (q : Four α) : Four β :=
  ⟨f q.len,f q.node,f q.weight,f q.grid⟩

def cursors (a : Bank) : Four Reader :=
  ⟨.sign a.c0,.sign (a.setup 13),.sign (a.setup 14),.sign (a.setup 15)⟩

def words (p n : ℕ) : Four (List Bool) :=
  ⟨n.bits,(binary (nodeBits p n)).reverse,(binary (weightBits p n)).reverse,
    (binary (ExponentialMomentNodes.queryGrid n)).reverse⟩

def readTicks (p n : ℕ) :=
  let q := words p n
  max (max (q.len.length+2) (q.node.length+2)) (max (q.weight.length+2) (q.grid.length+2))

def readTick := Four.map takeBit

def allClosed (q : Four Reader) :=
  closed q.len && closed q.node && closed q.weight && closed q.grid

theorem read_iter (q : Four Reader) (i : ℕ) :
    readTick^[i] q = q.map (takeBit^[i]) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih]
    change Four.mk (takeBit (takeBit^[i] q.len)) (takeBit (takeBit^[i] q.node))
      (takeBit (takeBit^[i] q.weight)) (takeBit (takeBit^[i] q.grid)) = _
    simp only [Four.map,Function.iterate_succ_apply']

theorem read_four {a : Bank} {p n : ℕ} (h : Inputs a p n) :
    First readTick allClosed (cursors a) (readTicks p n) ((words p n).map ready) := by
  obtain ⟨hc,hb,hw,hg⟩ := h
  have ha := read_first n.bits.reverse
  rw [List.length_reverse,List.reverse_reverse] at ha
  have hb' := read_first (binary (nodeBits p n))
  have hw' := read_first (binary (weightBits p n))
  have hg' := read_first (binary (ExponentialMomentNodes.queryGrid n))
  unfold cursors
  rw [hc,hb,hw,hg]
  simp only [readTicks,words,List.length_reverse]
  refine ⟨?_,rfl,?_⟩
  · rw [read_iter]
    simp only [Four.map,ha.after rfl (by omega : n.bits.length+2 ≤
      max (max (n.bits.length+2) ((binary (nodeBits p n)).length+2))
        (max ((binary (weightBits p n)).length+2)
        ((binary (ExponentialMomentNodes.queryGrid n)).length+2)))]
    congr 1
    · exact hb'.after rfl (by omega)
    · exact hw'.after rfl (by omega)
    · exact hg'.after rfl (by omega)
  · intro i hi
    rw [read_iter]
    by_contra! hh
    simp only [allClosed,Four.map,Bool.not_eq_false,Bool.and_eq_true] at hh
    exact not_le_of_gt hi (max_le (max_le (ha.lower hh.1.1.1) (hb'.lower hh.1.1.2))
      (max_le (hw'.lower hh.1.2) (hg'.lower hh.2)))

/-- Add a bounded constant to an LSB-first word, pushing the resulting
MSB-first frame on an initially empty output. The two tables for the
outgoing bit and carry each have only 26 entries. -/
abbrev Carry := Fin 13

def bitOut (c : Carry) (b : Bool) := decide ((c.val + b.toNat) % 2 = 1)

def carryOut (c : Carry) (b : Bool) : Carry :=
  ⟨(c.val + b.toNat) / 2, by have := c.isLt; cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega⟩

inductive Add where
  | digit (x : List Bool) (c : Carry) (out : Tape)
  | endFrame (out : Tape)

def addTick : Add → Add
  | .digit [] 0 out => .endFrame (2::out)
  | .digit x c out =>
    let b := x.headD false
    .digit x.tail (carryOut c b) (recordBit (bitOut c b) :: out)
  | .endFrame out => .endFrame out

def written : Add → Bool
  | .endFrame _ => true
  | _ => false

private theorem add_forward (x : List Bool) (c : Carry) (out : Tape)
    (h : valueLE x + c.val ≠ 0) :
    addTick (.digit x c out) = .digit x.tail (carryOut c (x.headD false))
      (recordBit (bitOut c (x.headD false)) :: out) := by
  cases x with
  | nil =>
    have hc : c ≠ 0 := by intro e; subst c; exact h rfl
    simp [addTick,hc]
  | cons _ _ => rfl

private theorem carry_law (x : List Bool) (c : Carry) (n : ℕ) (b : Bool)
    (h : valueLE x + c.val = Nat.bit b n) :
    bitOut c (x.headD false) = b ∧ valueLE x.tail + (carryOut c (x.headD false)).val = n := by
  cases x with
  | nil =>
    cases b <;> simp [bitOut,carryOut,List.headD,valueLE,Nat.bit_val,Bool.toNat_true,Bool.toNat_false] at h ⊢ <;> omega
  | cons d x =>
    cases b <;> cases d <;>
      simp [bitOut,carryOut,List.headD,valueLE,Nat.bit_val,Bool.toNat_true,Bool.toNat_false] at h ⊢ <;> omega

private theorem add_zero {x : List Bool} {c : Carry} (out : Tape)
    (h : valueLE x + c.val = 0) (hl : x.length ≤ (0 : ℕ).bits.length) :
    First addTick written (.digit x c out) ((0 : ℕ).bits.length+1)
      (.endFrame (2 :: ((0 : ℕ).bits.reverse.map recordBit ++ out))) := by
  have hx : x = [] := by simpa using hl
  have hc : c = 0 := Fin.ext (by change c.val = 0; omega)
  subst x c
  rw [show (0 : ℕ).bits = [] by simp]
  simp only [List.length_nil,List.reverse_nil,List.map_nil,List.nil_append]
  exact First.next rfl (show First addTick written (.endFrame (2::out)) 0 (.endFrame (2::out))
    from ⟨rfl,rfl,by simp⟩)

theorem add_first (n : ℕ) (x : List Bool) (c : Carry) (out : Tape)
    (h : valueLE x + c.val = n) (hl : x.length ≤ n.bits.length) :
    First addTick written (.digit x c out) (n.bits.length+1)
      (.endFrame (2 :: (n.bits.reverse.map recordBit ++ out))) := by
  induction n using Nat.binaryRec generalizing x c out with
  | zero => exact add_zero out h hl
  | bit b n ih =>
    by_cases hz : Nat.bit b n = 0
    · rw [hz] at h hl ⊢
      exact add_zero out h hl
    rw [Nat.bits_append_bit n b (Nat.bit_ne_zero_iff.mp hz),List.length_cons] at hl ⊢
    obtain ⟨he,hv⟩ := carry_law x c n b h
    refine First.next rfl ?_
    rw [add_forward x c out (by rw [h]; exact hz),he,List.reverse_cons,
      List.map_append,List.append_assoc]
    exact ih x.tail (carryOut c (x.headD false)) (recordBit b :: out) hv
      (by rw [List.length_tail]; omega)

theorem payload_value (d : ℕ) : valueLE (binary d).reverse = d := by
  by_cases hz : d = 0
  · subst d; simp [binary,valueLE]
  · simp [binary,hz,(bits_spec d).1]

private theorem bits_lt (u : List Bool) : valueLE u < 2^u.length := by
  induction u with
  | nil => decide
  | cons b u ih =>
    rw [List.length_cons,pow_succ,valueLE]
    cases b <;> simp <;> omega

private theorem padding (d : ℕ) : (binary d).reverse.length ≤ (d+12).bits.length := by
  have hi := bits_lt (d+12).bits
  rw [(bits_spec _).1] at hi
  rw [List.length_reverse,binary]
  split
  · rw [List.length_singleton]
    by_contra! h
    rw [show (d+12).bits.length = 0 by omega,pow_zero] at hi
    omega
  · rw [List.length_reverse]
    exact Native.bit_bound (by omega)

def addStart (u : List Bool) (isOne : Bool) : Add :=
  if isOne then .digit [] 0 [3] else .digit u 12 [3]

theorem single_bits (n : ℕ) : single n.bits = decide (n=1) := by
  by_cases h : n = 1
  · subst n
    have e : (1 : ℕ).bits = [true] := by
      change (Nat.bit true 0).bits = _
      rw [Nat.bits_append_bit 0 true (Nat.bit_ne_zero_iff.mp (by decide))]
      simp
    simp [single,e]
  · have e : n.bits ≠ [true] := by
      intro he
      have h₁ := (bits_spec n).1
      rw [he] at h₁
      exact h (show 1 = n from h₁).symm
    simp [single,h,e]

theorem scale_first (p n : ℕ) :
    First addTick written (addStart (words p n).node (single n.bits))
      ((scaleBits p n).bits.length+1) (.endFrame (pack (scaleBits p n).bits)) := by
  rw [addStart,single_bits,scaleBits]
  by_cases h : n = 1
  · simp only [h,decide_true,if_true]
    exact add_first 0 [] 0 [3] rfl (Nat.zero_le _)
  · simp only [h,decide_false,Bool.false_eq_true,if_false]
    exact add_first _ _ 12 [3] (by simp only [words,payload_value]; rfl) (padding _)

/-- Composition by the actual steps. This also proves no transition of
the second driver can be observed early. -/
theorem First.bind {α β : Type} {f : α → α} {stop : α → Bool} {a b : α} {k : ℕ}
    {g : β → β} {last : β → Bool} {u : ℕ} {c : β}
    (h : First f stop a k b) (ι : α → β)
    (go : ∀ x, stop x = false → g (ι x) = ι (f x))
    (live : ∀ x, stop x = false → last (ι x) = false)
    (tail : First g last (ι b) u c) : First g last (ι a) (k+u) c := by
  have run (t : ℕ) (ht : t ≤ k) : g^[t] (ι a) = ι (f^[t] a) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply',ih (by omega),go _ (h.2.2 _ ht),
        Function.iterate_succ_apply']
  have mid : g^[k] (ι a) = ι b := by rw [run k le_rfl,h.1]
  refine ⟨by rw [Nat.add_comm,Function.iterate_add_apply,mid,tail.1],tail.2.1,?_⟩
  intro j hj
  by_cases e : j < k
  · rw [run j e.le]
    exact live _ (h.2.2 _ e)
  · rw [show j = (j-k)+k by omega,Function.iterate_add_apply,mid]
    exact tail.2.2 (j-k) (by omega)

def data : Reader → List Bool
  | .closed x _ => x
  | _ => []

def flag : Reader → Bool
  | .closed _ b => b
  | _ => false

inductive BitState where
  | reading (q : Four Reader)
  | writing (q : Four (List Bool)) (a : Add)

def bitEntry (a : Bank) := BitState.reading (cursors a)

def bitTick : BitState → BitState
  | .reading q =>
    if allClosed q then .writing (q.map data) (addStart (data q.node) (flag q.len))
    else .reading (readTick q)
  | .writing q a => .writing q (addTick a)

def bitDone : BitState → Bool
  | .reading _ => false
  | .writing _ a => written a

def bitTicks (p n : ℕ) := readTicks p n + (((scaleBits p n).bits.length+1)+1)

def bitExit (p n : ℕ) :=
  BitState.writing (words p n) (.endFrame (pack (scaleBits p n).bits))

/-- The read lanes block until the last stop symbol. Exactly one dispatch
and the actual number of output bits plus the final sign follow. -/
theorem bit_first {a : Bank} {p n : ℕ} (h : Inputs a p n) :
    First bitTick bitDone (bitEntry a) (bitTicks p n) (bitExit p n) := by
  refine (read_four h).bind BitState.reading (fun q e => by simp [bitTick,e])
    (fun _ _ => rfl) (First.next rfl ?_)
  have w := scale_first p n
  have z : First bitTick bitDone (bitExit p n) 0 (bitExit p n) :=
    ⟨rfl,rfl,by simp⟩
  exact w.bind (BitState.writing (words p n)) (fun _ _ => rfl) (fun _ e => e) z

theorem bit_kept (p n : ℕ) : bitTick (bitExit p n) = bitExit p n := rfl

/-- A work-cell upper bound including a reserved second copy of the B
stack. The dispatch to the adder aliases the completed B stack, it does
not recompute B. The source bank itself stays read only. -/
def readCells : Reader → ℕ
  | .sign t => t.length
  | .copy t x _ => t.length + x.length
  | .closed x _ => x.length
  | .invalid => 0

def addCells : Add → ℕ
  | .digit t _ out => t.length + out.length
  | .endFrame out => out.length

def volume : BitState → ℕ
  | .reading q => readCells q.len + 2*readCells q.node + readCells q.weight +
      readCells q.grid
  | .writing q a => q.len.length + q.node.length + q.weight.length + q.grid.length + addCells a

theorem take_cells (s : Reader) : readCells (takeBit s) ≤ readCells s := by
  cases s with
  | sign t =>
    cases t with
    | nil => exact le_rfl
    | cons a t =>
      by_cases h : a = 2
      · subst a; simp [takeBit,readCells]
      · simp [takeBit,readCells,h]
  | copy t x b =>
    cases t with
    | nil => exact Nat.zero_le _
    | cons a t =>
      by_cases h : a = 3
      · subst a; simp [takeBit,readCells]
      · simp [takeBit,readCells]; omega
  | closed _ _ => exact le_rfl
  | invalid => exact le_rfl

theorem data_cells (s : Reader) : (data s).length ≤ readCells s := by
  cases s <;> simp [data,readCells]

theorem add_cells (a : Add) : addCells (addTick a) ≤ addCells a + 1 := by
  cases a with
  | endFrame _ => exact Nat.le_succ _
  | digit x c t =>
    cases x with
    | cons b x => simp [addTick,addCells]; omega
    | nil =>
      by_cases h : c = 0
      · subst c; simp [addTick,addCells]
      · simp [addTick,addCells,h]

theorem bit_cells (s : BitState) : volume (bitTick s) ≤ volume s + 1 := by
  cases s with
  | reading q =>
    rw [bitTick]
    split
    · have h₁ := data_cells q.len
      have h₂ := data_cells q.node
      have h₃ := data_cells q.weight
      have h₄ := data_cells q.grid
      simp only [volume,Four.map,addStart]
      split <;> simp only [addCells,List.length_nil,List.length_cons] <;> omega
    · simp only [readTick,Four.map,volume]
      have h₁ := take_cells q.len
      have h₂ := take_cells q.node
      have h₃ := take_cells q.weight
      have h₄ := take_cells q.grid
      omega
  | writing q a =>
    have h := add_cells a
    simp only [bitTick,volume]
    omega

theorem bit_space (a : Bank) (i : ℕ) :
    volume (bitTick^[i] (bitEntry a)) ≤
      a.c0.length + 2 * (a.setup 13).length + (a.setup 14).length + (a.setup 15).length + i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (bit_cells _).trans (Nat.succ_le_succ ih)

private theorem payload_length (x : ℕ) : (binary x).length ≤ x+1 := by
  have := (bits_spec x).2.1
  unfold binary
  split
  · simp
  · rw [List.length_reverse]; omega

private theorem grid_length (n : ℕ) :
    (binary (ExponentialMomentNodes.queryGrid n)).length ≤ n+1 := by
  have h : Nat.clog 2 n ≤ n :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  rw [ConstantParserPrefixCost.binary_length,ExponentialMomentNodes.queryGrid]
  have he : (2^(Nat.clog 2 n) : ℕ).log2 = Nat.clog 2 n := by
    rw [Nat.log2_eq_log_two,Nat.log_pow (by decide : 1 < 2)]
  omega

theorem bit_bound {p n : ℕ} (hn : 0 < n) :
    bitTicks p n ≤ (2 * widthCoeff p + 18) * (n+2)^2 := by
  have hw := width_bound p n hn
  unfold visitsWidth at hw
  have hc := (bits_spec n).2.1
  have hb := payload_length (nodeBits p n)
  have hy := payload_length (weightBits p n)
  have hg := grid_length n
  have hs := (bits_spec (scaleBits p n)).2.1
  have hs' : scaleBits p n ≤ nodeBits p n+12 := by unfold scaleBits; split <;> omega
  have hp : 0 < (n+2)^2 := by positivity
  simp only [bitTicks,readTicks,words,List.length_reverse,Nat.add_mul,Nat.mul_assoc 2]
  omega

/-- The only facts about G.3 needed at the shared bank. The value of
any unread slot, including the original length, is immaterial. -/
theorem of_lanes {p n : ℕ} {a : Bank} {h c : ℝ} {v : Fin 16 → ℝ}
    (hh : 0 < h) (hc : c = h * Stack.encode a.c0)
    (hv : ∀ i : Fin 16, 13 ≤ i.val → v i = h * Stack.encode (a.setup i))
    (lengthCopy : c = h * Stack.encode (frame n.bits.reverse))
    (hb : v 13 = h * Stack.encode (frame (binary (nodeBits p n))))
    (hw : v 14 = h * Stack.encode (frame (binary (weightBits p n))))
    (hg : v 15 = h * Stack.encode (frame (binary (ExponentialMomentNodes.queryGrid n)))) :
    Inputs a p n :=
  ⟨Stack.encode_injective (mul_left_cancel₀ hh.ne' (hc.symm.trans lengthCopy)),
   Stack.encode_injective (mul_left_cancel₀ hh.ne' ((hv 13 (by decide)).symm.trans hb)),
   Stack.encode_injective (mul_left_cancel₀ hh.ne' ((hv 14 (by decide)).symm.trans hw)),
   Stack.encode_injective (mul_left_cancel₀ hh.ne' ((hv 15 (by decide)).symm.trans hg))⟩

/-- Only the interpreter below this line uses unbounded register operations.
In particular this projection is *not* an instruction of bitTick. -/
def hostPlan (q : Four (List Bool)) : Plan :=
  ⟨valueLE q.len,valueLE q.node,valueLE q.weight,valueLE q.grid⟩

theorem hostPlan_eq (p n : ℕ) : hostPlan (words p n) = plan p n := by
  simp only [hostPlan,words,(bits_spec n).1,payload_value,plan]

inductive Machine where
  | front (st : BitState)
  | rows (st : State)

def stopped : Machine → Bool
  | .front _ => false
  | .rows st => done st

def view : Machine → State
  | .front _ => .start []
  | .rows st => st

def start (a : Bank) := Machine.front (bitEntry a)

def tick (p : ℕ) (eps K : ℚ) (a : Bank) : Machine → Machine
  | .front (.writing q (.endFrame t)) =>
    let req := hostPlan q
    .rows (.work a.c0 ⟨t,[],[]⟩ (.row req req.n))
  | .front st => .front (bitTick st)
  | .rows st => .rows (step p eps K st)

theorem before_host (p : ℕ) (eps K : ℚ) (a : Bank) (st : BitState) (e : bitDone st = false) :
    tick p eps K a (.front st) = .front (bitTick st) := by
  cases st with
  | reading _ => rfl
  | writing _ d => cases d with
    | digit _ _ _ => rfl
    | endFrame _ => contradiction

/-- The actual scale stack is passed to the existing row entry. No query
width, grid or scale is rebuilt by taking powers on this path. -/
theorem handoff {a : Bank} {p n : ℕ} (h : Inputs a p n) (eps K : ℚ) :
    tick p eps K a (.front (bitExit p n)) =
      .rows (.work (pack n.bits) (suffixOut p eps K n n) (.row (plan p n) n)) := by
  simp only [bitExit,tick,hostPlan_eq,h.1]
  simp [pack,plan,suffixOut,table]

def mixedTicks (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  bitTicks p n + (n * rowTime p eps K n + 1 + 1)

theorem first_stop {a : Bank} {p n : ℕ} (h : Inputs a p n) (eps K : ℚ) :
    First (tick p eps K a) stopped (start a) (mixedTicks p eps K n)
      (.rows (finalState p eps K n)) := by
  refine (bit_first h).bind Machine.front (before_host p eps K a)
    (fun _ _ => rfl) (First.next rfl ?_)
  rw [handoff h]
  have w : Walk p eps K (.work (pack n.bits) (suffixOut p eps K n n) (.row (plan p n) n))
      (n * rowTime p eps K n + 1) (finalState p eps K n) :=
    (rows_walk p eps K _ _ _ le_rfl).trans (.next rfl (.refl _))
  have hw : First (step p eps K) done
      (.work (pack n.bits) (suffixOut p eps K n n) (.row (plan p n) n))
      (n * rowTime p eps K n + 1) (finalState p eps K n) :=
    ⟨w.iterate.1,rfl,w.iterate.2⟩
  have hz : First (tick p eps K a) stopped (.rows (finalState p eps K n)) 0
      (.rows (finalState p eps K n)) := ⟨rfl,rfl,by simp⟩
  exact hw.bind Machine.rows (fun _ _ => rfl) (fun _ e => e) hz

/-- One trace from the actual four frames. The first bound pays the
bit prefix only. The equality for the remaining time exposes exactly
the row calls still requiring bitwise implementation. -/
theorem run_spec {a : Bank} {p m : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (h : Inputs a p (m+1)) :
    let n := m+1
    let stop := (tick p eps K a)^[mixedTicks p eps K n] (start a)
    First bitTick bitDone (bitEntry a) (bitTicks p n) (bitExit p n) ∧
    bitTicks p n ≤ (2 * widthCoeff p + 18) * (n+2)^2 ∧
    mixedTicks p eps K n = bitTicks p n + (n * rowTime p eps K n + 1 + 1) ∧
    (∀ i < mixedTicks p eps K n, stopped ((tick p eps K a)^[i] (start a)) = false) ∧
    stopped stop = true ∧ tick p eps K a stop = stop ∧
    view stop = .work a.c0 (suffixOut p eps K n 0) .halt ∧
    decode n (view stop) = records p eps K m ∧
    SourcedReferenceLoader.EvaluationBounds p (decode n (view stop))
      (ExponentialMomentNodes.momentNodes p eps K n)
      (ReferenceMomentWeights.momentWeights p eps K n)
      (DecodePrecisionSchedule.precision (nodeBits p n))
      (DecodePrecisionSchedule.precision (weightBits p n)) := by
  have hf := first_stop h eps K
  dsimp only
  refine ⟨bit_first h,bit_bound (Nat.succ_pos _),rfl,hf.2.2,?_⟩
  rw [hf.1,view,h.1,decoded_records L heps hK]
  exact ⟨rfl,rfl,rfl,rfl,GeneratedLoaderMomentRecords.generatedEvaluationBounds L heps hK⟩

/-! ## A shared signed floor operation for D.2

The multiplier takes an MSB-first first operand and LSB-first second
operand. The divisor is represented as a positive LSB-first word and a
unary shift. The two TM2 codes are reused verbatim. In between, the
actual normalized product is reversed twice, once onto a spare and once
into the divider's own alphabet. The denominator is written on ql.
No product, quotient, length or stopping time is an input to tick. -/
namespace Floor
namespace Mul
export NoPECoefficientMultiplyNormalize
  (State enter table run phase canonical clockTotal multiply_canonical)
end Mul
namespace Div
export NoPECoefficientDivisionTM2Prep (Cfg code runs boot prepClock native_prepared)
export NoPECoefficientDivisionTM2Cursor (Port A)
end Div
open NoPECoefficientDivisionTM2Writeback (Sym)
open NoPECoefficientDivisionWriteback (num decode)
open NoPECoefficientMultiplyOuter (outer finishWord)

/-- Materialize the fixed set of stack pointers after each transition.
Keeping an ever-growing tower of Function.update closures instead causes
deep recursion in the interpreter on a long division. The lists themselves
are shared unchanged. -/
def mulPorts (x y save out keep : List Bool) (i : NoPECoefficientMultiplyCarry.Port) :
    List Bool :=
  match i with
  | .x => x
  | .y => y
  | .save => save
  | .out => out
  | .keep => keep

def divPorts (rl rr il ir ql qr : List Sym) (i : Div.Port) : List Sym :=
  match i with
  | .rl => rl
  | .rr => rr
  | .il => il
  | .ir => ir
  | .ql => ql
  | .qr => qr

def refreshMul (s : Mul.State) : Mul.State :=
  {s with stk := mulPorts (s.stk .x) (s.stk .y) (s.stk .save) (s.stk .out) (s.stk .keep)}

def refreshDiv (s : Div.Cfg) : Div.Cfg :=
  {s with stk := divPorts (s.stk .rl) (s.stk .rr) (s.stk .il) (s.stk .ir) (s.stk .ql) (s.stk .qr)}

theorem refreshMul_eq (s : Mul.State) : refreshMul s = s := by
  cases s
  unfold refreshMul
  congr 1
  funext i
  cases i <;> rfl

theorem refreshDiv_eq (s : Div.Cfg) : refreshDiv s = s := by
  cases s
  unfold refreshDiv
  congr 1
  funext i
  cases i <;> rfl

def mulNext (s : Mul.State) := refreshMul ((Turing.TM2.step Mul.table s).getD s)
def divNext (s : Div.Cfg) := refreshDiv ((Turing.TM2.step Div.code s).getD s)

private theorem mul_iter (t : ℕ) (s u : Mul.State) (h : Mul.run t s = some u) :
    mulNext^[t] s = u := by
  induction t generalizing s with
  | zero => exact Option.some.inj h
  | succ t ih =>
    rw [Mul.run] at h
    rw [Function.iterate_succ_apply,mulNext,refreshMul_eq]
    cases e : Turing.TM2.step Mul.table s with
    | none => rw [e] at h; contradiction
    | some v => rw [e] at h; exact ih v h

private theorem div_iter (t : ℕ) (s u : Div.Cfg) (h : Div.runs t s = some u) :
    divNext^[t] s = u := by
  induction t generalizing s with
  | zero => exact Option.some.inj h
  | succ t ih =>
    rw [Div.runs] at h
    rw [Function.iterate_succ_apply,divNext,refreshDiv_eq]
    cases e : Turing.TM2.step Div.code s with
    | none => rw [e] at h; contradiction
    | some v => rw [e] at h; exact ih v h

def inputPorts (ir ql : List Sym) (k : Div.Port) : List (Div.A k) :=
  match k with
  | .ir => ir
  | .ql => ql
  | _ => []

def hand (negative : Bool) (ir ql : List Sym) : Div.Cfg :=
  ⟨some (.inl .boot),⟨false,false,negative,false,none⟩,inputPorts ir ql⟩

theorem hand_eq (w y : List Bool) (negative : Bool) :
    hand negative (w.map Sym.digit) (y.map Sym.digit) = Div.boot w y negative false := by
  unfold hand Div.boot
  congr 1
  funext k
  cases k <;> rfl

structure Args where
  negative : Bool
  coeff : List Bool
  shift : List Unit

inductive Core where
  | mul (a : Args) (s : Mul.State)
  | rev (a : Args) (w tmp : List Bool)
  | push (a : Args) (tmp : List Bool) (ir : List Sym)
  | zeros (a : Args) (ir ql : List Sym)
  | denom (negative : Bool) (coeff : List Bool) (ir ql : List Sym)
  | div (s : Div.Cfg)

def beginOp (m x : List Bool) (sm sx : Bool) (k : List Bool) (z : List Unit) :=
  Core.mul ⟨xor sm sx,k,z⟩ (Mul.enter (outer false false [] x m))

def tick : Core → Core
  | .mul a s =>
    if s.l.isNone then
      let w := s.stk .out
      .rev {a with negative := a.negative && !w.isEmpty} w []
    else .mul a (mulNext s)
  | .rev a (b::w) t => .rev a w (b::t)
  | .rev a [] t => .push a t []
  | .push a (b::t) ir => .push a t (Sym.digit b :: ir)
  | .push a [] ir => .zeros a ir []
  | .zeros ⟨s,k,_::z⟩ ir ql => .zeros ⟨s,k,z⟩ ir (Sym.digit false :: ql)
  | .zeros ⟨s,k,[]⟩ ir ql => .denom s k ir ql
  | .denom s (b::k) ir ql => .denom s k ir (Sym.digit b :: ql)
  | .denom s [] ir ql => .div (hand s ir ql)
  | .div d => .div (divNext d)

def done : Core → Bool
  | .div s => s.l.isNone
  | _ => false

/-- The following four transport lemmas count the final dispatch out of
each phase as well as one transition per moved symbol. -/
private theorem rev_pass (a : Args) (w t : List Bool) {u : ℕ} {f : Core}
    (h : First tick done (.push a (w.reverse ++ t) []) u f) :
    First tick done (.rev a w t) (w.length+1+u) f := by
  induction w generalizing t with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,Nat.one_add]
    exact First.next rfl h
  | cons b w ih =>
    rw [List.reverse_cons,List.append_assoc] at h
    rw [List.length_cons, Nat.succ_add]
    exact First.next rfl (ih (b::t) h)

private theorem push_pass (a : Args) (t : List Bool) (ir : List Sym) {u : ℕ} {f : Core}
    (h : First tick done (.zeros a (t.reverse.map Sym.digit ++ ir) []) u f) :
    First tick done (.push a t ir) (t.length+1+u) f := by
  induction t generalizing ir with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,Nat.one_add]
    exact First.next rfl h
  | cons b t ih =>
    rw [List.reverse_cons,List.map_append,List.append_assoc] at h
    rw [List.length_cons, Nat.succ_add]
    exact First.next rfl (ih (Sym.digit b :: ir) h)

private theorem zeros_pass (s : Bool) (k : List Bool) (z : List Unit) (ir ql : List Sym)
    {u : ℕ} {f : Core} (h : First tick done (.denom s k ir
      (List.replicate z.length (Sym.digit false) ++ ql)) u f) :
    First tick done (.zeros ⟨s,k,z⟩ ir ql) (z.length+1+u) f := by
  induction z generalizing ql with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,Nat.one_add]
    exact First.next rfl h
  | cons _ z ih =>
    rw [List.length_cons,List.replicate_succ',List.append_assoc] at h
    rw [List.length_cons, Nat.succ_add]
    exact First.next rfl (ih (Sym.digit false :: ql) h)

private theorem denom_pass (s : Bool) (k : List Bool) (ir ql : List Sym) {u : ℕ} {f : Core}
    (h : First tick done (.div (hand s ir (k.reverse.map Sym.digit ++ ql))) u f) :
    First tick done (.denom s k ir ql) (k.length+1+u) f := by
  induction k generalizing ql with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,Nat.one_add]
    exact First.next rfl h
  | cons b k ih =>
    rw [List.reverse_cons,List.map_append,List.append_assoc] at h
    rw [List.length_cons, Nat.succ_add]
    exact First.next rfl (ih (Sym.digit b :: ql) h)

def denominator (k : List Bool) (z : List Unit) := k.reverse ++ List.replicate z.length false

theorem transport (s : Bool) (w k : List Bool) (z : List Unit) {u : ℕ} {f : Core}
    (h : First tick done (.div (Div.boot w (denominator k z) s false)) u f) :
    First tick done (.rev ⟨s,k,z⟩ w []) (2*w.length+z.length+k.length+4+u) f := by
  have e : hand s ((w.reverse ++ []).reverse.map Sym.digit ++ [])
      (k.reverse.map Sym.digit ++ (List.replicate z.length (Sym.digit false) ++ [])) =
      Div.boot w (denominator k z) s false := by
    rw [← hand_eq]
    simp [denominator]
  rw [← e] at h
  have a := denom_pass s k _ _ h
  have b := zeros_pass s k z _ [] a
  have c := push_pass ⟨s,k,z⟩ (w.reverse ++ []) [] b
  have d := rev_pass ⟨s,k,z⟩ w [] c
  rw [List.append_nil,List.length_reverse] at d
  convert d using 1
  omega

def product (m x : List Bool) :=
  Mul.canonical (finishWord x m []).reverse

def time (m x k : List Bool) (z : List Unit) :=
  let w := product m x
  Mul.clockTotal m x + (2*w.length+z.length+k.length+4+Div.prepClock w (denominator k z)+1)

theorem mul_first (m x : List Bool) :
    First mulNext (fun s => s.l.isNone) (Mul.enter (outer false false [] x m))
      (Mul.clockTotal m x) (Mul.phase none [] x (product m x)) := by
  have h := Mul.multiply_canonical m x
  refine ⟨mul_iter _ _ _ h.1,rfl,?_⟩
  intro i hi
  obtain ⟨v,e,hv⟩ := h.2.1 i hi
  rw [mul_iter _ _ _ e]
  cases hx : v.l with
  | none => contradiction
  | some _ => simp [hx]

theorem div_first (a : Div.Cfg) (u : ℕ) (b : Div.Cfg) (hb : b.l = none)
    (he : Div.runs u a = some b)
    (hl : ∀ i < u, ∃ v, Div.runs i a = some v ∧ v.l ≠ none) :
    First tick done (.div a) u (.div b) := by
  have h : First divNext (fun s => s.l.isNone) a u b := by
    refine ⟨div_iter _ _ _ he,by simp [hb],?_⟩
    intro i hi
    obtain ⟨v,e,hv⟩ := hl i hi
    rw [div_iter _ _ _ e]
    cases hx : v.l with
    | none => contradiction
    | some _ => simp [hx]
  have z : First tick done (.div b) 0 (.div b) :=
    ⟨rfl,by simp [done,hb],by simp⟩
  exact h.bind Core.div (fun _ _ => rfl) (fun _ e => e) z

theorem shift_value (k : List Bool) (z : List Unit) :
    num (denominator k z).reverse = valueLE k * 2^z.length := by
  rw [Native.value_num,denominator,List.reverse_append,List.reverse_reverse,List.reverse_replicate]
  induction z with
  | nil => simp
  | cons _ z ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append,valueLE,ih,pow_succ]
    simp
    ring

private theorem sign_rule (a b : ℤ) (w : List Bool)
    (hz : w = [] ↔ (a*b).natAbs = 0) :
    (xor (decide (a < 0)) (decide (b < 0)) && !w.isEmpty) = decide (a*b < 0) := by
  by_cases e : a*b = 0
  · have hw := hz.mpr (by simp [e])
    simp [hw,e]
  have hw : w ≠ [] := fun h => e (Int.natAbs_eq_zero.mp (hz.mp h))
  have hw' : w.isEmpty = false := by cases w <;> simp_all
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp e
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hb with hb|hb
  · simp [hw',ha,hb,not_lt_of_ge (mul_pos_of_neg_of_neg ha hb).le]
  · simp [hw',ha,not_lt_of_ge hb.le,mul_neg_of_neg_of_pos ha hb]
  · simp [hw',not_lt_of_ge ha.le,hb,mul_neg_of_pos_of_neg ha hb]
  · simp [hw',not_lt_of_ge ha.le,not_lt_of_ge hb.le,not_lt_of_ge (mul_pos ha hb).le]

/-- Quotient and sign are read from the same first halted machine. -/
theorem floor_first (m x k : List Bool) (z : List Unit) (a b : ℤ)
    (hm : valueLE m.reverse = a.natAbs) (hx : valueLE x = b.natAbs)
    (hk : 0 < valueLE k) :
    ∃ (out : Div.Cfg) (q : List Bool),
      First tick done (beginOp m x (decide (a<0)) (decide (b<0)) k z)
        (time m x k z) (.div out) ∧
      out.stk .qr = q.map Sym.digit ∧ out.stk .ql = [] ∧
      out.stk .il = (product m x).reverse.map Sym.digit ∧
      NoPECoefficientDivisionWriteback.decode out.var.a q =
        (a*b).fdiv ((valueLE k : ℤ)*2^z.length) := by
  let w := product m x
  let d : ℤ := (valueLE k : ℤ)*2^z.length
  have hd : 0 < d := by unfold d; positivity
  have numeq : num m.reverse * num x = (a*b).natAbs := by
    rw [Native.value_num,Native.value_num,hm,hx,Int.natAbs_mul]
  have hm' := Mul.multiply_canonical m x
  have hv : num w.reverse = (a*b).natAbs := hm'.2.2.1.trans numeq
  have hz : w = [] ↔ (a*b).natAbs = 0 := hm'.2.2.2.2.1.trans (iff_of_eq (congrArg (· = 0) numeq))
  have hden : num (denominator k z).reverse = d.natAbs := by
    rw [shift_value]
    dsimp only [d]
    rw [Int.natAbs_mul,Int.natAbs_pow]
    rfl
  obtain ⟨out,q,neg,hr,he,hl,hq,hi,hu,hs,hdec⟩ :=
    Div.native_prepared w (denominator k z) (a*b) d hd.ne' hv hden
      (fun e => hz.mpr (by rw [e]; rfl))
  have hdiv := div_first _ _ _ he hr hl
  rw [show decide (d < 0) = false by simp [not_lt_of_ge hd.le]] at hdiv
  refine ⟨out,q,?_,hq,hu,hi,hs.symm ▸ hdec⟩
  let args : Args := ⟨xor (decide (a < 0)) (decide (b < 0)), k,z⟩
  refine (mul_first m x).bind (Core.mul args) (fun s hs' => by simp [tick,hs'])
    (fun _ _ => rfl) (First.next rfl ?_)
  change First tick done (.rev ⟨xor (decide (a<0)) (decide (b<0)) && !w.isEmpty,k,z⟩ w [])
    (2*w.length+z.length+k.length+4+Div.prepClock w (denominator k z)) (.div out)
  rw [sign_rule a b w hz]
  exact transport _ _ _ _ hdiv

/-- A two-input length bound, including all intermediate stack moves. -/
theorem time_bound (m x k : List Bool) (z : List Unit) :
    let w := x.length + 2*m.length
    let d := k.length + z.length
    time m x k z ≤ m.length*(3*w+8)+1 + (2*w+2) +
      (2*w+z.length+k.length+4 + (2*w*d+8*w+3*d+9)+1) := by
  intro w d
  have h := (Mul.multiply_canonical m x).2.2.2.2.2
  have h₁ := h.1
  have h₂ := (NoPECoefficientMultiplyOuter.multiply m x).2.2.2.1
  have hw : (product m x).length ≤ w := by
    unfold product w
    omega
  have hd : (denominator k z).length = d := by simp [denominator,d]
  have ht := NoPECoefficientDivisionTM2Prep.row_clock_cap hw hd.le
  exact Nat.add_le_add h.2
    (Nat.add_le_add_right (Nat.add_le_add (by omega) ht) _)

/-- A D.2 Horner call with the signed multiplicands on real bit stacks.
The retained work after the native quotient is the addition of scale r
and the counter / tape management between two successive calls. -/
theorem horner_step (p : ℕ) (eps K : ℚ) (src : Tape) (o : Output) (a : Site)
    (Z H : ℤ) (s r i : ℕ) (m x k : List Bool) (z : List Unit)
    (hm : valueLE m.reverse = Z.natAbs) (hx : valueLE x = H.natAbs)
    (hk : valueLE k = i+1) (hz : z.length = s+1) :
    ∃ (out : Div.Cfg) (q : List Bool),
      First tick done (beginOp m x (decide (Z<0)) (decide (H<0)) k z)
        (time m x k z) (.div out) ∧
      out.stk .qr = q.map Sym.digit ∧ out.stk .ql = [] ∧
      out.stk .il = (product m x).reverse.map Sym.digit ∧
      step p eps K (.work src o (.exp a Z s r (i+1) H)) =
        .work src o (.exp a Z s r i (DyadicExpEnclosure.scale r +
          NoPECoefficientDivisionWriteback.decode out.var.a q)) := by
  obtain ⟨out,q,ht,hq,hu,hi,hv⟩ := floor_first m x k z Z H hm hx (by omega)
  refine ⟨out,q,ht,hq,hu,hi,?_⟩
  rw [hv,hk,hz]
  rfl

/-- The same two engines and transport, now on the square at the end
of an exponential. Only the decoded returned quotient is used here. -/
theorem square_step (p : ℕ) (eps K : ℚ) (src : Tape) (o : Output) (a : Site)
    (Z H : ℤ) (s r : ℕ) (m x : List Bool) (z : List Unit)
    (hm : valueLE m.reverse = H.natAbs) (hx : valueLE x = H.natAbs)
    (hz : z.length = r+8) :
    ∃ (out : Div.Cfg) (q : List Bool),
      First tick done (beginOp m x (decide (H<0)) (decide (H<0)) [true] z)
        (time m x [true] z) (.div out) ∧
      out.stk .qr = q.map Sym.digit ∧ out.stk .ql = [] ∧
      out.stk .il = (product m x).reverse.map Sym.digit ∧
      let v := NoPECoefficientDivisionWriteback.decode out.var.a q
      step p eps K (.work src o (.exp a Z s r 0 H)) =
        resume p eps K src o a ⟨v-16,v+16,r+8⟩ := by
  obtain ⟨out,q,ht,hq,hu,hi,hv⟩ := floor_first m x [true] z H H hm hx (by decide)
  refine ⟨out,q,ht,hq,hu,hi,?_⟩
  dsimp only
  rw [hv,hz,show valueLE [true] = 1 by rfl,Nat.cast_one,one_mul]
  rfl

end Floor

/-! ## Same-source pins for F.3

The setup is fixed at call entry. C+0 arrives through the entry argument.
The persistent bank is retained by the step, so the caller does not supply
C+0 a second time at the host boundary. -/
abbrev Call := Bank × Machine

def pinEntry (setup : Fin 16 → Tape) (src : Tape) : Call :=
  let a : Bank := ⟨src,setup⟩
  (a,start a)

def pinStep (p : ℕ) (eps K : ℚ) (u : Call) : Call :=
  (u.1,tick p eps K u.1 u.2)

def pinDone (u : Call) := stopped u.2

def pinView (u : Call) := view u.2

theorem bank_kept (p : ℕ) (eps K : ℚ) (a : Bank) (i : ℕ) :
    (pinStep p eps K)^[i] (pinEntry a.setup a.c0) =
      (a,(tick p eps K a)^[i] (start a)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    rfl

theorem rows_entry {a : Bank} {p n : ℕ} (h : Inputs a p n) (eps K : ℚ) :
    (tick p eps K a)^[bitTicks p n+1] (start a) =
      .rows (.work (pack n.bits) (suffixOut p eps K n n) (.row (plan p n) n)) := by
  have hb := bit_first h
  have aux (i : ℕ) (hi : i ≤ bitTicks p n) :
      (tick p eps K a)^[i] (start a) =
        .front (bitTick^[i] (bitEntry a)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega),before_host _ _ _ _ _ (hb.2.2 i hi),
          Function.iterate_succ_apply']
  rw [Function.iterate_succ_apply',aux _ le_rfl,hb.1,handoff h]

private theorem rows_iter (p : ℕ) (eps K : ℚ) (a : Bank) (s : State) (k : ℕ) :
    (tick p eps K a)^[k] (.rows s) = .rows ((step p eps K)^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    rfl

/-- The clock boundary after i whole rows lands on their actual suffix,
including the two residual table stacks. This is a mixed-step assertion. -/
theorem checkpoint {a : Bank} {p n : ℕ} (h : Inputs a p n) (eps K : ℚ)
    (i : ℕ) (hi : i ≤ n) :
    (pinStep p eps K)^[bitTicks p n+1+i*rowTime p eps K n] (pinEntry a.setup a.c0) =
      (a,.rows (.work a.c0 (suffixOut p eps K n (n-i)) (.row (plan p n) (n-i)))) := by
  induction i with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero,Nat.sub_zero,bank_kept,rows_entry h]
    exact congrArg (fun t => (a,Machine.rows (.work t (suffixOut p eps K n n)
      (.row (plan p n) n)))) h.1.symm
  | succ i ih =>
    have h₀ := ih (by omega)
    rw [bank_kept] at h₀
    have e := congrArg Prod.snd h₀
    dsimp only at e
    let j := n - (i+1)
    have he : n-i = j+1 := by unfold j; omega
    rw [he] at e
    rw [bank_kept,Nat.succ_mul,← Nat.add_assoc,Nat.add_comm _ (rowTime p eps K n),
      Function.iterate_add_apply,e,rows_iter,
      (row_walk p eps K a.c0 (suffixOut p eps K n (j+1)) n j).iterate.1]
    change (_, Machine.rows (.work _ _ _)) = (_, Machine.rows (.work _ (suffixOut p eps K n j) _))
    have hj : n-j = n-(j+1)+1 := by unfold j; omega
    simp only [suffixOut,hj,table_next,put]
    rfl

/-- One chunk per row. The first includes startup, the last includes
the transition to halt. For one row both charges occur in the same chunk. -/
def rowChunks (pre row : ℕ) : ℕ → List ℕ
  | 0 => [pre+row+1]
  | m+1 => (pre+row) :: (List.replicate m row ++ [row+1])

theorem chunks_spec (pre row m : ℕ) :
    let ts := rowChunks pre row m
    ts.length = m+1 ∧ ts.sum = pre + (m+1)*row + 1 ∧
    ∀ x ∈ ts, x ≤ pre+row+1 := by
  cases m with
  | zero => simp [rowChunks]
  | succ m =>
    simp only [rowChunks,List.length_cons,List.length_append,List.length_replicate,
      List.sum_cons,List.sum_append,List.sum_replicate,
      List.sum_nil,Nat.add_zero,smul_eq_mul]
    rw [Nat.succ_mul,Nat.succ_mul]
    refine ⟨rfl,by omega,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with e|e
    · omega
    rcases List.mem_append.mp e with h|h
    · have he := List.eq_of_mem_replicate h
      omega
    · have he := List.mem_singleton.mp h
      omega

def chunks (p : ℕ) (eps K : ℚ) (m : ℕ) :=
  rowChunks (bitTicks p (m+1)+1) (rowTime p eps K (m+1)) m

def chunkRate (p : ℕ) (eps K : ℚ) := 2*widthCoeff p+18 + rowRate p eps K + 1

theorem chunkRate_le (p : ℕ) (eps K : ℚ) : chunkRate p eps K ≤ rate p eps K := by
  unfold chunkRate rate widthCoeff Native.mulRate
  omega

theorem chunk_bound (p : ℕ) (eps K : ℚ) (n : ℕ) (hn : 0 < n) :
    bitTicks p n + 1 + rowTime p eps K n + 1 ≤
      chunkRate p eps K * (n+2)^4 * Nat.clog 2 (n+2) := by
  have hh := Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)
  have hb := (bit_bound (p := p) hn).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (show 0 < n+2 by omega) (by decide : 2 ≤ 4)))
  have hl := hb.trans (Nat.le_mul_of_pos_right _ hh)
  have hc := cap_bound p eps K n hn
  have ht : 0 < (n+2)^4 * Nat.clog 2 (n+2) := Nat.mul_pos (by positivity) hh
  rw [chunkRate,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.add_mul]
  omega

/-- Direct arguments to SharedLength.evaluations, with the same observable
terminal state as selected and singleton. Only the end state agrees with
the length-only route. The two clocks and their prefixes are different. -/
theorem pins_spec {a : Bank} {p m : ℕ} (h : Inputs a p (m+1)) (eps K : ℚ) :
    let n := m+1
    let ts := chunks p eps K m
    let f := pinStep p eps K
    let init := pinEntry a.setup a.c0
    ts.length ≤ n*(max (nodeBits p n) (weightBits p n)+1) ∧
    (∀ t ∈ ts, t ≤ chunkRate p eps K * (n+2)^4 * Nat.clog 2 (n+2)) ∧
    (∀ j < ts.sum, pinDone (f^[j] init) = false) ∧
    pinDone (f^[ts.sum] init) = true ∧
    pinView (f^[ts.sum] init) = terminal p eps K n a.c0 ∧
    ts.sum = mixedTicks p eps K n := by
  have h₀ := chunks_spec (bitTicks p (m+1)+1) (rowTime p eps K (m+1)) m
  have hs : (chunks p eps K m).sum = mixedTicks p eps K (m+1) := by
    rw [chunks,h₀.2.1,mixedTicks]
    omega
  have hf := first_stop h eps K
  dsimp only
  rw [hs,bank_kept,hf.1]
  refine ⟨h₀.1.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    fun t ht => (h₀.2.2 t ht).trans (chunk_bound _ _ _ _ (Nat.succ_pos _)),?_,rfl,?_,rfl⟩
  · intro j hj
    rw [bank_kept]
    exact hf.2.2 _ hj
  · rw [(inlet_spec p eps K h.1).2.2.2.2]
    change State.work (pack (m+1).bits) _ _ = _
    rw [h.1]
    rfl

/-! ## D.2 signed Horner registers

The native floor engine leaves its signed result on qr in LSB order.
Use the same fixed-width carry / borrow stream for the scale adjustment
and for decrementing the loop counter. The latter consumes a one-bit
subtrahend. No arithmetic field of the control stores a whole integer. -/
namespace Series
open F4ReciprocalBitStream (Glyph frame recordBit valueLE)
open NoPECoefficientDivisionTM2Writeback (Sym)
open NoPECoefficientDivisionWriteback (num)

def sign (neg : Bool) : ℤ := if neg then -1 else 1

def bit (x y c : Bool) := xor (xor x y) c

def carry (neg x y c : Bool) :=
  let u := xor neg x
  (u && y) || ((u || y) && c)

theorem carry_law (neg x y c : Bool) :
    (bit x y c).toNat + 2 * (sign neg * (carry neg x y c).toNat) =
      (x.toNat : ℤ) + sign neg * ((y.toNat : ℤ) + c.toNat) := by
  cases neg <;> cases x <;> cases y <;> cases c <;> decide

inductive Adjust where
  | scan (neg c : Bool) (xs : List Bool) (ys : List Sym) (rev : List Bool)
  | back (c : Bool) (rev out : List Bool)
  | halt (c : Bool) (out : List Bool)

def headBit : List Sym → Bool
  | .digit b :: _ => b
  | _ => false

def adjust : Adjust → Adjust
  | .scan n c (x::xs) ys r =>
    let y := headBit ys
    .scan n (carry n x y c) xs ys.tail (bit x y c::r)
  | .scan _ c [] _ r => .back c r []
  | .back c (b::r) w => .back c r (b::w)
  | .back c [] w => .halt c w
  | .halt c w => .halt c w

def adjusted : Adjust → Bool
  | .halt .. => true
  | _ => false

theorem back_first (c : Bool) (r w : List Bool) :
    First adjust adjusted (.back c r w) (r.length+1) (.halt c (r.reverse ++ w)) := by
  induction r generalizing w with
  | nil => exact First.next rfl (show First adjust adjusted (.halt c w) 0 (.halt c w)
      from ⟨rfl,rfl,by simp⟩)
  | cons b r ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact First.next rfl (ih (b::w))

private theorem scan_first (n c : Bool) (xs ys r : List Bool) :
    ∃ (z : List Bool) (d : Bool),
      First adjust adjusted (.scan n c xs (ys.map Sym.digit) r)
        (xs.length+(r.length+xs.length)+2) (.halt d (r.reverse ++ z)) ∧
      z.length = xs.length ∧
      (valueLE z : ℤ) + 2^xs.length * (sign n *
        ((valueLE (ys.drop xs.length) : ℤ) + d.toNat)) =
        (valueLE xs : ℤ) + sign n * ((valueLE ys : ℤ) + c.toNat) := by
  induction xs generalizing c ys r with
  | nil =>
    refine ⟨[],c,?_,rfl,?_⟩
    · simp only [List.length_nil,Nat.add_zero,Nat.zero_add,List.append_nil]
      have h := back_first c r []
      rw [List.append_nil] at h
      exact First.next rfl h
    · simp [valueLE]
  | cons x xs ih =>
    let y := ys.headD false
    let e := bit x y c
    have hv : (valueLE ys : ℤ) = y.toNat + 2 * (valueLE ys.tail : ℤ) := by
      cases ys with
      | nil => simp [y,valueLE]
      | cons b ys => cases b <;> simp [y,valueLE]
    have hx : (valueLE (x::xs) : ℤ) = x.toNat + 2 * (valueLE xs : ℤ) := by
      cases x <;> simp [valueLE]
    obtain ⟨z,d,h,hz,he⟩ := ih (carry n x y c) ys.tail (e::r)
    refine ⟨e::z,d,?_,by simp [hz],?_⟩
    · rw [List.length_cons] at h ⊢
      rw [show xs.length + 1 + (r.length + (xs.length + 1)) + 2 =
        xs.length + (r.length+1+xs.length) + 2 + 1 by omega]
      apply First.next rfl
      rw [List.reverse_cons,List.append_assoc] at h
      cases ys <;> exact h
    · have hv' : (valueLE (e::z) : ℤ) = e.toNat + 2 * (valueLE z : ℤ) := by
        cases e <;> simp [valueLE]
      have hd : ys.drop (xs.length+1) = ys.tail.drop xs.length := by cases ys <;> simp
      rw [List.length_cons,hd,pow_succ,hx,hv,hv']
      dsimp only [e]
      linear_combination 2 * he + carry_law n x y c

def addTime (x : List Bool) := x.length + (0+x.length) + 2

def subtractOne (x : List Bool) := Adjust.scan true false x [.digit true] []

/-- The high borrow is exactly the zero test, including a padded zero. -/
theorem dec_first (x : List Bool) (hx : 0 < x.length) :
    ∃ (y : List Bool), First adjust adjusted (subtractOne x) (addTime x)
        (.halt (decide (valueLE x = 0)) y) ∧ y.length = x.length ∧
      (0 < valueLE x → valueLE y + 1 = valueLE x) := by
  obtain ⟨y,c,h,hy,he⟩ := scan_first true false x [true] []
  have hz : ([true] : List Bool).drop x.length = [] := List.drop_eq_nil_of_le hx
  rw [hz] at he
  have hlt := NoPECoefficientDivisionWriteback.num_lt y
  rw [Native.value_num,hy] at hlt
  have hlt' : (valueLE y : ℤ) < 2^x.length := by exact_mod_cast hlt
  have hc : c = decide (valueLE x = 0) ∧ (0 < valueLE x → valueLE y + 1 = valueLE x) := by
    cases c <;> simp [valueLE,sign] at he ⊢ <;> omega
  rw [hc.1] at h
  exact ⟨y,h,hy,hc.2⟩

/-- The arithmetic guarantee is a result of reading the actual digit
stack. Arbitrarily many high padding digits outside the width are safe
when the resulting sum is in range. -/
theorem add_first (x q : List Bool) (neg : Bool)
    (hb : let v := (valueLE x : ℤ) + NoPECoefficientDivisionWriteback.decode neg q
          0 ≤ v ∧ v < 2^x.length) :
    ∃ (z : List Bool) (c : Bool),
      First adjust adjusted (.scan neg false x (q.map Sym.digit) []) (addTime x) (.halt c z) ∧
      z.length = x.length ∧
      (valueLE z : ℤ) = valueLE x + NoPECoefficientDivisionWriteback.decode neg q := by
  obtain ⟨z,c,h,hl,he⟩ := scan_first neg false x q []
  refine ⟨z,c,h,hl,?_⟩
  have hv : sign neg * ((valueLE q : ℤ) + Bool.toNat false) =
      NoPECoefficientDivisionWriteback.decode neg q := by
    cases neg <;> simp [sign,NoPECoefficientDivisionWriteback.decode,Native.value_num]
  rw [hv] at he
  have hlt := NoPECoefficientDivisionWriteback.num_lt z
  rw [Native.value_num,hl] at hlt
  have hlt' : (valueLE z : ℤ) < 2^x.length := by exact_mod_cast hlt
  have hm := congrArg (fun a : ℤ => a % 2^x.length) he
  dsimp only at hm hb
  rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by positivity) hlt',
    Int.emod_eq_of_lt hb.1 hb.2] at hm
  exact hm

/-- Count the actual padded counter down to zero, emitting both the
fixed-point unit and the unary shift needed for the final square. -/
inductive Seed where
  | plus (a : Add)
  | read (a : Reader)
  | count (saved t : List Bool) (marks : List Unit) (d : Adjust)
  | halt (saved t : List Bool) (marks : List Unit)

def seed (r : List Bool) := Seed.plus (.digit r 8 [3])

def seedNext : Seed → Seed
  | .plus (.endFrame u) => .read (.sign u)
  | .plus a => .plus (addTick a)
  | .read (.closed w _) => .count w [true,false] [] (subtractOne w)
  | .read a => .read (takeBit a)
  | .count w t z (.halt true _) => .halt w t z
  | .count w t z (.halt false y) => .count w (false::t) (()::z) (subtractOne y)
  | .count w t z a => .count w t z (adjust a)
  | .halt w t z => .halt w t z

def seeded : Seed → Bool
  | .halt .. => true
  | _ => false

private theorem counting (w t : List Bool) (z : List Unit) (i : ℕ)
    (x : List Bool) (hv : valueLE x = i) (hx : 0 < x.length) :
    First seedNext seeded (.count w t z (subtractOne x))
      ((i+1)*(addTime x+1))
      (.halt w (List.replicate i false ++ t) (List.replicate i () ++ z)) := by
  induction i generalizing t z x with
  | zero =>
    obtain ⟨y,h,_,_⟩ := dec_first x hx
    rw [hv] at h
    rw [Nat.zero_add,Nat.one_mul]
    refine h.bind (Seed.count w t z) ?_ (fun _ _ => rfl) (First.next rfl ?_)
    · intro b hb
      cases b <;> first | rfl | contradiction
    · exact ⟨rfl,rfl,by simp⟩
  | succ i ih =>
    obtain ⟨y,h,hy,he⟩ := dec_first x hx
    rw [hv,decide_eq_false (by omega)] at h
    have hn : valueLE y = i := by have := he (by omega); omega
    have hrec := ih (false::t) (()::z) y hn (by omega)
    have htime : addTime y = addTime x := by simp [addTime,hy]
    rw [htime] at hrec
    rw [List.replicate_succ',List.replicate_succ',List.append_assoc,List.append_assoc,
      Nat.succ_mul,show (i+1)*(addTime x+1)+(addTime x+1) =
        addTime x + ((i+1)*(addTime x+1)+1) by omega]
    refine h.bind (Seed.count w t z) ?_ (fun _ _ => rfl) (First.next rfl hrec)
    intro b hb
    cases b <;> first | rfl | contradiction

def unitWord (p : ℕ) := List.replicate p false ++ [true,false]

theorem unit_spec (p : ℕ) :
    valueLE (unitWord p) = 2^p ∧ (unitWord p).length = p+2 := by
  refine ⟨?_,by simp [unitWord]⟩
  induction p with
  | zero => rfl
  | succ p ih =>
    change valueLE (false :: unitWord p) = _
    rw [valueLE,ih,pow_succ]
    simp [Nat.mul_comm]

def seedTime (r : ℕ) :=
  let p := r+8
  (p.bits.length+1) + (p.bits.length+2 + ((p+1)*(addTime p.bits+1)+1) + 1)

theorem seed_first (r : ℕ) (u : List Bool)
    (hu : valueLE u = r) (hl : u.length ≤ (r+8).bits.length) :
    let p := r+8
    First seedNext seeded (seed u) (seedTime r)
      (.halt p.bits (unitWord p) (List.replicate p ())) := by
  let p := r+8
  have h₁ := Configured.add_first p u 8 [3] (by rw [hu]; rfl) hl
  have h₂ := read_first p.bits.reverse
  rw [List.length_reverse,List.reverse_reverse] at h₂
  have hp : 0 < p.bits.length := by
    by_contra! h
    have h' : p.bits = [] := List.length_eq_zero_iff.mp (by omega)
    have e := (bits_spec p).1
    rw [h',valueLE] at e
    unfold p at e
    omega
  have h₃ := counting p.bits [true,false] [] p p.bits (bits_spec _).1 hp
  rw [List.append_nil] at h₃
  refine h₁.bind Seed.plus ?_ (fun _ _ => rfl)
    (First.next rfl (h₂.bind Seed.read ?_ (fun _ _ => rfl) (First.next rfl h₃)))
  · intro b hb; cases b <;> first | rfl | contradiction
  · intro b hb; cases b <;> first | rfl | contradiction

/-- Integer form of the one-iteration bound, including floor at a
negative noninteger. All register widths are fixed at initialization. -/
theorem update_range (Z H : ℤ) (s p i : ℕ) (hz : |Z| ≤ 2^s)
    (hh : 0 ≤ H ∧ H ≤ 2*2^p) :
    let v := DyadicExpEnclosure.step Z (s+1) (2^p) (i+1) H
    0 ≤ v ∧ v ≤ 2*2^p := by
  let d : ℤ := ((i+1 : ℕ) : ℤ)*2^(s+1)
  have hd : 0 < d := by unfold d; positivity
  have hu : |Z*H| ≤ 2^p*d := by
    rw [abs_mul,abs_of_nonneg hh.1]
    calc
      _ ≤ (2 : ℤ)^s * (2*2^p) := mul_le_mul hz hh.2 hh.1 (by positivity)
      _ = (2 : ℤ)^p * 2^(s+1) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold d
        exact le_mul_of_one_le_left (by positivity) (by omega)
  rw [abs_le] at hu
  have h₁ : -(2:ℤ)^p ≤ (Z*H).fdiv d := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ hd.le,Int.le_ediv_iff_mul_le hd,neg_mul]
    exact hu.1
  have h₂ : (Z*H).fdiv d < (2:ℤ)^p+1 := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ hd.le,Int.ediv_lt_iff_lt_mul hd,add_mul,one_mul]
    omega
  change 0 ≤ 2^p+(Z*H).fdiv d ∧ 2^p+(Z*H).fdiv d ≤ 2*2^p
  omega

def floorCap (w : ℕ) :=
  let a := w + 2*w
  let d := w+w
  w*(3*a+8)+1+(2*a+2)+(2*a+w+w+4+(2*a*d+8*a+3*d+9)+1)

theorem floor_cap {m x k : List Bool} {z : List Unit} {w : ℕ}
    (hm : m.length ≤ w) (hx : x.length ≤ w) (hk : k.length ≤ w) (hz : z.length ≤ w) :
    Floor.time m x k z ≤ floorCap w := by
  apply (Floor.time_bound m x k z).trans
  unfold floorCap
  dsimp only
  gcongr

structure Argument where
  m : List Bool
  neg : Bool
  shifts : List Unit

/-- The input parameter m is kept MSB first, k and H are fixed-width
LSB-first stacks. A register assignment may retain a stack or reset it
to empty. Every arithmetic change to its digits goes through a bit step. -/
inductive Loop where
  | init (u : Seed)
  | dec (t : List Bool) (z : List Unit) (k h : List Bool) (u : Adjust)
  | mul (t : List Bool) (z : List Unit) (nextK : List Bool) (u : Floor.Core)
  | plus (t : List Bool) (z : List Unit) (nextK : List Bool) (u : Adjust)
  | rev (z : List Unit) (h w m : List Bool)
  | square (u : Floor.Core)

def atCounter (t : List Bool) (z : List Unit) (k h : List Bool) :=
  Loop.dec t z k h (subtractOne k)

def step (a : Argument) : Loop → Loop
  | .init (.halt k t z) => atCounter t z k t
  | .init u => .init (seedNext u)
  | .dec _ z _ h (.halt true _) => .rev z h h []
  | .dec t z k h (.halt false b) =>
    .mul t z b (Floor.beginOp a.m h a.neg false k a.shifts)
  | .dec t z k h u => .dec t z k h (adjust u)
  | .mul t z b u =>
    if Floor.done u then
      match u with
      | .div d => .plus t z b (.scan d.var.a false t (d.stk .qr) [])
      | _ => .mul t z b u
    else .mul t z b (Floor.tick u)
  | .plus t z b (.halt _ y) => atCounter t z b y
  | .plus t z b u => .plus t z b (adjust u)
  | .rev z h (d::w) m => .rev z h w (d::m)
  | .rev z h [] m => .square (Floor.beginOp m h false false [true] z)
  | .square u => .square (Floor.tick u)

def done : Loop → Bool
  | .square u => Floor.done u
  | _ => false

def start (r : List Bool) := Loop.init (seed r)

def roundCap (w : ℕ) := floorCap w + 5*w + 10

/-- The last pass uses the H left by the last addition on both multiplier
ports. Neither copy is reconstructed from the value of the polynomial. -/
private theorem square_first (a : Argument) (z : List Unit) (h w m : List Bool) {i : ℕ}
    {d : Floor.Div.Cfg} (f : First Floor.tick Floor.done
      (Floor.beginOp (w.reverse ++ m) h false false [true] z) i (.div d)) :
    First (step a) done (.rev z h w m) (i+w.length+1) (.square (.div d)) := by
  induction w generalizing m with
  | nil =>
    have e : First (step a) done (.square (.div d)) 0 (.square (.div d)) :=
      ⟨rfl,f.2.1,by simp⟩
    exact First.next rfl (f.bind Loop.square (fun _ _ => rfl) (fun _ hx => hx) e)
  | cons b w ih =>
    rw [List.reverse_cons,List.append_assoc] at f
    exact First.next rfl (ih (b::m) f)

theorem square (a : Argument) (p : ℕ) (z : List Unit) (h : List Bool)
    (hz : z.length = p) :
    let H := (valueLE h : ℤ)
    ∃ (d : Floor.Div.Cfg) (q : List Bool),
      First (step a) done (.rev z h h [])
        (Floor.time h.reverse h [true] z+h.length+1) (.square (.div d)) ∧
      d.stk .qr = q.map Sym.digit ∧ d.stk .ql = [] ∧
      NoPECoefficientDivisionWriteback.decode d.var.a q = (H*H).fdiv (2^p) := by
  have H0 : decide ((valueLE h : ℤ) < 0) = false := by simp
  obtain ⟨d,q,ht,hq,hu,_,hv⟩ := Floor.floor_first h.reverse h [true] z
    (valueLE h) (valueLE h) (by simp) (by simp) (by decide)
  rw [H0] at ht
  rw [hz,show valueLE [true] = 1 by rfl,Nat.cast_one,one_mul] at hv
  refine ⟨d,q,square_first _ _ _ _ _ ?_,hq,hu,hv⟩
  rw [List.append_nil]
  exact ht

theorem step_dec (a : Argument) (t : List Bool) (z : List Unit)
    (k h : List Bool) (u : Adjust) (e : adjusted u = false) :
    step a (.dec t z k h u) = .dec t z k h (adjust u) := by
  cases u <;> first | rfl | contradiction

theorem step_mul (a : Argument) (t : List Bool) (z : List Unit)
    (k : List Bool) (u : Floor.Core) (e : Floor.done u = false) :
    step a (.mul t z k u) = .mul t z k (Floor.tick u) := by simp [step,e]

theorem step_plus (a : Argument) (t : List Bool) (z : List Unit)
    (k : List Bool) (u : Adjust) (e : adjusted u = false) :
    step a (.plus t z k u) = .plus t z k (adjust u) := by
  cases u <;> first | rfl | contradiction

theorem step_init (a : Argument) (u : Seed) (e : seeded u = false) :
    step a (.init u) = .init (seedNext u) := by
  cases u <;> first | rfl | contradiction

def Valid (a : Argument) (Z : ℤ) (s : ℕ) :=
  valueLE a.m.reverse = Z.natAbs ∧ a.neg = decide (Z < 0) ∧
  a.shifts.length = s+1 ∧ |Z| ≤ 2^s

def Fits (a : Argument) (p w : ℕ) :=
  p+2 ≤ w ∧ a.m.length ≤ w ∧ a.shifts.length ≤ w

def current (p : ℕ) (k h : List Bool) :=
  atCounter (unitWord p) (List.replicate p ()) k h

def oneTime (a : Argument) (p : ℕ) (k h : List Bool) :=
  addTime k + (Floor.time a.m h k a.shifts + (addTime (unitWord p)+1+1)+1)

/-- A single round is composed through the returned registers, including
the sign, without an argument carrying the new H. -/
theorem round_call {a : Argument} {Z : ℤ} {s : ℕ} (ha : Valid a Z s)
    {p w : ℕ} (hw : Fits a p w)
    {k h : List Bool} {i : ℕ} (hk : valueLE k = i+1) (kw : k.length ≤ w)
    (kh : h.length = p+2) (hv : valueLE h ≤ 2*2^p) :
    let v := DyadicExpEnclosure.step Z (s+1) (2^p) (i+1) (valueLE h)
    ∃ (b y : List Bool),
      b.length = k.length ∧ valueLE b = i ∧ y.length = p+2 ∧
      (valueLE y : ℤ) = v ∧ valueLE y ≤ 2*2^p ∧
      oneTime a p k h ≤ roundCap w ∧
      ∀ (u : ℕ) (f : Loop), First (step a) done (current p b y) u f →
        First (step a) done (current p k h) (oneTime a p k h + u) f := by
  intro v
  have kp : 0 < k.length := by
    by_contra! e
    have he : k = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he,valueLE] at hk
    omega
  obtain ⟨b,hd,hl,he⟩ := dec_first k kp
  simp only [hk,Nat.succ_ne_zero,decide_false] at hd
  have hb : valueLE b = i := by have := he (by omega); omega
  obtain ⟨d,q,hm,hq,_,_,hval⟩ := Floor.floor_first a.m h k a.shifts Z (valueLE h)
    ha.1 (by simp) (by omega)
  rw [← ha.2.1,show decide ((valueLE h : ℤ) < 0) = false by simp] at hm
  rw [hk,ha.2.2.1] at hval
  have eq : ((valueLE (unitWord p) : ℤ) + NoPECoefficientDivisionWriteback.decode d.var.a q) =
      v := by
    rw [hval,(unit_spec _).1,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  have hn : 0 ≤ v ∧ v ≤ 2 * 2^p :=
    update_range Z _ s p i ha.2.2.2 ⟨by positivity,by exact_mod_cast hv⟩
  have bound : 0 ≤ v ∧ v < 2^(unitWord p).length := by
    rw [(unit_spec _).2,pow_add]
    have : 0 < (2 : ℤ)^p := by positivity
    norm_num
    omega
  obtain ⟨y,c,hs,hy,hy'⟩ := add_first (unitWord p) q d.var.a (by dsimp only; rw [eq]; exact bound)
  rw [eq] at hy'
  rw [(unit_spec _).2] at hy
  have hyb : valueLE y ≤ 2*2^p := by
    have h' : (valueLE y : ℤ) ≤ 2 * 2^p := hy'.le.trans hn.2
    exact_mod_cast h'
  refine ⟨b,y,hl,hb,hy,hy',hyb,?_,?_⟩
  · have hp := hw.1
    have ht := floor_cap hw.2.1 (show h.length ≤ w by omega) kw hw.2.2
    unfold oneTime addTime roundCap
    rw [(unit_spec _).2]
    omega
  · intro u f tail
    have ha' := hs.bind (Loop.plus (unitWord p) (List.replicate p ()) b)
      (step_plus a _ _ _) (fun _ _ => rfl) (First.next rfl tail)
    have hda : Floor.done (.div d) = true := hm.2.1
    have hm' : First (step a) done
        (.mul (unitWord p) (List.replicate p ()) b (.div d))
        (addTime (unitWord p)+(u+1)+1) f := by
      apply First.next rfl
      rw [step,if_pos hda]
      simp only [hq]
      exact ha'
    have hm'' := hm.bind (Loop.mul (unitWord p) (List.replicate p ()) b)
      (step_mul a _ _ _) (fun _ _ => rfl) hm'
    have hdec := hd.bind (Loop.dec (unitWord p) (List.replicate p ()) k h)
      (step_dec a _ _ _ _) (fun _ _ => rfl) (First.next rfl hm'')
    convert hdec using 1
    all_goals first | rfl | (simp only [current]) | (unfold oneTime; omega)

theorem loop_first {a : Argument} {Z : ℤ} {s : ℕ} (ha : Valid a Z s)
    {p w : ℕ} (hw : Fits a p w)
    (i : ℕ) (k h : List Bool) (hk : valueLE k = i) (kp : 0 < k.length)
    (kw : k.length ≤ w) (kh : h.length = p+2) (hv : valueLE h ≤ 2*2^p) :
    let H := DyadicExpEnclosure.horner Z (s+1) (2^p) i (valueLE h)
    ∃ (u : ℕ) (d : Floor.Div.Cfg) (q : List Bool),
      u ≤ (i+1)*roundCap w ∧
      First (step a) done (current p k h) u (.square (.div d)) ∧
      d.stk .qr = q.map Sym.digit ∧ d.stk .ql = [] ∧
      NoPECoefficientDivisionWriteback.decode d.var.a q = (H*H).fdiv (2^p) := by
  induction i generalizing k h with
  | zero =>
    obtain ⟨b,hd,_,_⟩ := dec_first k kp
    rw [hk] at hd
    obtain ⟨d,q,hs,hq,hu,he⟩ := square a p (List.replicate p ()) h (List.length_replicate ..)
    have hp := hw.1
    have ht := floor_cap (m := h.reverse) (x := h) (k := [true])
      (z := List.replicate p ()) (w := w) (by rw [List.length_reverse]; omega)
      (by omega) (by simp; omega) (by rw [List.length_replicate]; omega)
    refine ⟨_,d,q,?_,hd.bind (Loop.dec (unitWord p) (List.replicate p ()) k h)
      (step_dec a _ _ _ _) (fun _ _ => rfl) (First.next rfl hs),hq,hu,he⟩
    rw [Nat.zero_add,Nat.one_mul]
    unfold addTime roundCap
    omega
  | succ i ih =>
    obtain ⟨b,y,hb,hi,hy,hv',hb',ht,go⟩ := round_call ha hw hk kw kh hv
    obtain ⟨u,d,q,hu,h',hq,hl,he⟩ := ih b y hi (by omega) (by omega) hy hb'
    refine ⟨_,d,q,?_,go u _ h',hq,hl,?_⟩
    · rw [Nat.succ_mul]
      omega
    · rw [hv'] at he
      exact he

def width (a : Argument) (r : ℕ) := max (r+10) (max a.m.length a.shifts.length)

def cost (a : Argument) (r : ℕ) :=
  seedTime r + ((r+9)*roundCap (width a r)+1)

def result (d : Floor.Div.Cfg) (q : List Bool) :=
  NoPECoefficientDivisionWriteback.decode d.var.a q

theorem from_unit {a : Argument} {Z : ℤ} {s : ℕ} (ha : Valid a Z s) (r : ℕ) :
    let p := r+8
    ∃ (u : ℕ) (d : Floor.Div.Cfg) (q : List Bool),
      u ≤ (p+1)*roundCap (width a r) ∧
      First (step a) done (current p p.bits (unitWord p)) u (.square (.div d)) ∧
      d.stk .qr = q.map Sym.digit ∧ d.stk .ql = [] ∧
      result d q = DyadicExpEnclosure.centerNumerator Z s r := by
  intro p
  let w := width a r
  have hw : Fits a p w := by unfold Fits p w width; omega
  have hp : 0 < p.bits.length := by
    by_contra! e
    have hs := (bits_spec p).1
    rw [List.length_eq_zero_iff.mp (by omega : p.bits.length = 0),valueLE] at hs
    unfold p at hs
    omega
  have hk := (bits_spec p).2.1
  have hn := hw.1
  obtain ⟨t,d,q,ht,h,hq,hu,hv⟩ := loop_first ha hw p p.bits (unitWord p)
    (bits_spec p).1 hp (by omega) (unit_spec p).2 (by rw [(unit_spec p).1]; omega)
  rw [(unit_spec p).1,Nat.cast_pow,Nat.cast_ofNat] at hv
  exact ⟨t,d,q,ht,h,hq,hu,hv⟩

/-- Native Horner and final square, starting from the precision word.
The time is existential because the actual multiplication times depend
on the digits. The deterministic driver only checks the control state. -/
theorem run_first {a : Argument} {Z : ℤ} {s : ℕ} (ha : Valid a Z s)
    (r : ℕ) (x : List Bool) (hx : valueLE x = r) (hl : x.length ≤ (r+8).bits.length) :
    ∃ (t : ℕ) (d : Floor.Div.Cfg) (q : List Bool),
      t ≤ cost a r ∧ First (step a) done (start x) t (.square (.div d)) ∧
      d.stk .qr = q.map Sym.digit ∧ d.stk .ql = [] ∧
      result d q = DyadicExpEnclosure.centerNumerator Z s r := by
  obtain ⟨t,d,q,ht,h,hq,hu,hv⟩ := from_unit ha r
  have hs := seed_first r x hx hl
  exact ⟨_,d,q,Nat.add_le_add_left (Nat.succ_le_succ ht) _,
    hs.bind Loop.init (step_init a) (fun _ _ => rfl) (First.next rfl h),hq,hu,hv⟩

/-- Expose a stopping rule with no supplied clock: testing done is enough.
After the first halt the stored quotient and sign stay fixed. -/
theorem stable (a : Argument) (u : Loop) (h : done u = true) : step a u = u := by
  cases u <;> try contradiction
  case square f =>
    cases f <;> try contradiction
    case div d =>
      have e : d.l = none := Option.isNone_iff_eq_none.mp h
      cases d with
      | mk l r u =>
        change l = none at e
        subst l
        rw [step,Floor.tick,Floor.divNext,Floor.refreshDiv_eq]
        rfl

theorem cost_bound (a : Argument) (r : ℕ) :
    cost a r ≤ (r+10) * (128 * (width a r)^2) := by
  let p := r+8
  let w := width a r
  have hp : p+2 ≤ w := le_max_left _ _
  have h := (bits_spec p).2.1
  have hr : roundCap w ≤ 110*w^2 := by
    unfold roundCap floorCap
    dsimp only
    nlinarith [show 10 ≤ w by unfold p at hp; omega]
  have hb : seedTime r ≤ 5*w^2 := by
    change p.bits.length+1 + (p.bits.length+2 +
      ((p+1)*(addTime p.bits+1)+1) + 1) ≤ _
    unfold addTime
    have h1 : 8 ≤ p := by unfold p; omega
    nlinarith
  have h₁ := Nat.mul_le_mul_left (r+9) hr
  have h₂ : 0 < w := by omega
  change seedTime r + ((r+9)*roundCap w+1) ≤ (r+10) * (128*w^2)
  nlinarith [Nat.zero_le (r*w^2)]

/-- The two endpoints fit a common unsigned word. This uses the tight
domain of the exponential, including its negative endpoint. -/
theorem center_range (Z : ℤ) (s r : ℕ) (hZ : |Z| ≤ 2^s) :
    let q := DyadicExpEnclosure.centerNumerator Z s r
    (16 : ℤ) ≤ q ∧ q+16 < 2^(r+8+3) := by
  let x := (Z : ℝ) / 2^s
  let t := DyadicExpEnclosure.scale r
  have hp : (256 : ℤ) ≤ t := by
    change (2:ℤ)^8 ≤ 2^(r+8)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ht : (256 : ℝ) ≤ t := by exact_mod_cast hp
  have ht' : 0 < (t : ℝ) := by linarith
  have hx : |x| ≤ 1 := by
    unfold x
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^s)]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast hZ
  have hhalf : (1:ℝ)/2 ≤ Real.exp (-(1/2)) := by
    linarith [Real.add_one_le_exp (-(1/2 : ℝ))]
  have hlo : (1:ℝ)/4 ≤ Real.exp (-1) := by
    rw [show (-1:ℝ) = -(1/2) + -(1/2) by norm_num,Real.exp_add]
    nlinarith
  have hhi : Real.exp 1 ≤ 4 := by
    rw [Real.exp_neg,← one_div] at hlo
    have hh := (le_div_iff₀ (Real.exp_pos _)).mp hlo
    linarith
  obtain ⟨hl,hu⟩ := DyadicExpEnclosure.enclose_spec Z s r hx
  have ea := (div_le_iff₀ ht').mp (hl.trans
    ((Real.exp_le_exp.mpr (abs_le.mp hx).2).trans hhi))
  have eb := (le_div_iff₀ ht').mp (hlo.trans
    ((Real.exp_le_exp.mpr (abs_le.mp hx).1).trans hu))
  let q := DyadicExpEnclosure.centerNumerator Z s r
  change ((q - 16 : ℤ) : ℝ) ≤ 4 * (t : ℝ) at ea
  change (1:ℝ)/4 * t ≤ ((q+16 : ℤ) : ℝ) at eb
  push_cast at ea eb
  have ha : (16:ℝ) ≤ q := by linarith
  have hb : (q : ℝ) + 16 < t * (2:ℝ)^3 := by linarith
  dsimp only
  rw [pow_add]
  change 16 ≤ q ∧ q+16 < t*2^3
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩

/-- Finish the center by reading its actual qr stack at the new width.
The final two shifts of sixteen use the same carry/borrow unit. -/
def sixteen : List Sym := [false,false,false,false,true].map Sym.digit

inductive Ends where
  | pad (b : Bool) (q : List Sym) (z : List Unit) (x : List Bool)
  | copy (u : Adjust)
  | lower (x : List Bool) (u : Adjust)
  | upper (lo : List Bool) (u : Adjust)
  | halt (lo hi : List Bool)

def finish (d : Floor.Div.Cfg) (z : List Unit) :=
  Ends.pad d.var.a (d.stk .qr) z [false,false,false]

def endsTick : Ends → Ends
  | .pad b q (_::z) x => .pad b q z (false::x)
  | .pad b q [] x => .copy (.scan b false x q [])
  | .copy (.halt _ x) => .lower x (.scan true false x sixteen [])
  | .copy u => .copy (adjust u)
  | .lower x (.halt _ lo) => .upper lo (.scan false false x sixteen [])
  | .lower x u => .lower x (adjust u)
  | .upper lo (.halt _ hi) => .halt lo hi
  | .upper lo u => .upper lo (adjust u)
  | .halt lo hi => .halt lo hi

def endsDone : Ends → Bool
  | .halt .. => true
  | _ => false

private theorem pad_first (b : Bool) (q : List Sym) (z : List Unit) (x : List Bool)
    {u : ℕ} {f : Ends} (h : First endsTick endsDone
      (.copy (.scan b false (List.replicate z.length false ++ x) q [])) u f) :
    First endsTick endsDone (.pad b q z x) (z.length+1+u) f := by
  induction z generalizing x with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,Nat.one_add]
    exact First.next rfl h
  | cons _ z ih =>
    rw [List.length_cons,List.replicate_succ',List.append_assoc] at h
    rw [List.length_cons,Nat.succ_add]
    exact First.next rfl (ih (false::x) h)

def endTime (p : ℕ) := (p+1)+3*(2*(p+3)+3)

theorem finish_first (d : Floor.Div.Cfg) (q : List Bool) (z : List Unit)
    (hq : d.stk .qr = q.map Sym.digit)
    (hr : 16 ≤ result d q ∧ result d q + 16 < 2^(z.length+3)) :
    ∃ (lo hi : List Bool), First endsTick endsDone (finish d z) (endTime z.length)
      (.halt lo hi) ∧ lo.length = z.length+3 ∧ hi.length = z.length+3 ∧
      (valueLE lo : ℤ) = result d q - 16 ∧ (valueLE hi : ℤ) = result d q + 16 := by
  let zeros := List.replicate z.length false ++ [false,false,false]
  have lz : zeros.length = z.length+3 := by simp [zeros]
  have vz : valueLE zeros = 0 := by
    have hz (n : ℕ) : valueLE (List.replicate n false ++ [false,false,false]) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ,List.cons_append,valueLE,ih]; rfl
    exact hz _
  obtain ⟨x,c,hx,lx,vx⟩ := add_first zeros q d.var.a (by
    dsimp only; rw [lz,vz,Nat.cast_zero,zero_add]; unfold result at hr; omega)
  rw [vz,Nat.cast_zero,zero_add] at vx
  rw [lz] at lx
  change (valueLE x : ℤ) = result d q at vx
  let g := [false,false,false,false,true]
  obtain ⟨lo,b,hl,ll,vl⟩ := add_first x g true (by
    dsimp only; rw [vx,lx,show NoPECoefficientDivisionWriteback.decode true g = -16 by rfl]
    omega)
  obtain ⟨hi,u,hu,lu,vu⟩ := add_first x g false (by
    dsimp only; rw [vx,lx,show NoPECoefficientDivisionWriteback.decode false g = 16 by rfl]
    omega)
  rw [vx,show NoPECoefficientDivisionWriteback.decode true g = -16 by rfl] at vl
  rw [vx,show NoPECoefficientDivisionWriteback.decode false g = 16 by rfl] at vu
  refine ⟨lo,hi,?_,ll.trans lx,lu.trans lx,by omega,vu⟩
  have last : First endsTick endsDone (.upper lo (.halt u hi)) 1 (.halt lo hi) :=
    First.next rfl (show First endsTick endsDone (.halt lo hi) 0 (.halt lo hi)
      from ⟨rfl,rfl,by simp⟩)
  have last' := hu.bind (Ends.upper lo)
    (fun s hs => by cases s <;> first | rfl | contradiction) (fun _ _ => rfl) last
  have mid := hl.bind (Ends.lower x)
    (fun s hs => by cases s <;> first | rfl | contradiction) (fun _ _ => rfl) (First.next rfl last')
  have init := hx.bind Ends.copy
    (fun s hs => by cases s <;> first | rfl | contradiction) (fun _ _ => rfl) (First.next rfl mid)
  rw [finish,hq]
  convert pad_first d.var.a (q.map Sym.digit) z [false,false,false] init using 1
  unfold endTime addTime
  omega

/-- End-to-end exponent tape routine. It exposes the binary grid,
two unsigned padded numerators and nothing from the work phases. -/
inductive Exp where
  | setup (u : Seed)
  | body (p : List Bool) (z : List Unit) (u : Loop)
  | ends (p : List Bool) (u : Ends)

def expTick (a : Argument) : Exp → Exp
  | .setup (.halt p t z) => .body p z (atCounter t z p t)
  | .setup u => .setup (seedNext u)
  | .body p z u =>
    if done u then
      match u with
      | .square (.div d) => .ends p (finish d z)
      | _ => .body p z u
    else .body p z (step a u)
  | .ends p u => .ends p (endsTick u)

def expDone : Exp → Bool
  | .ends _ u => endsDone u
  | _ => false

def enter (x : List Bool) := Exp.setup (seed x)

def exit (p lo hi : List Bool) := Exp.ends p (.halt lo hi)

def cap (a : Argument) (r : ℕ) := cost a r + (endTime (r+8)+1)

theorem cap_bound (a : Argument) (r : ℕ) :
    cap a r ≤ (r+10) * (144 * (width a r)^2) := by
  have hw : r+10 ≤ width a r := le_max_left _ _
  have hp : 1 ≤ (width a r)^2 := Nat.one_le_pow _ _ (by omega)
  have h := cost_bound a r
  unfold cap endTime
  nlinarith [Nat.mul_le_mul_left r hp]

theorem exp_first {a : Argument} {Z : ℤ} {s : ℕ} (ha : Valid a Z s)
    (r : ℕ) (x : List Bool) (hx : valueLE x = r) (hl : x.length ≤ (r+8).bits.length) :
    let y := DyadicExpEnclosure.enclose Z s r
    ∃ (u : ℕ) (lo hi : List Bool),
      u ≤ cap a r ∧ First (expTick a) expDone (enter x) u (exit (r+8).bits lo hi) ∧
      lo.length = r+8+3 ∧ hi.length = r+8+3 ∧
      (valueLE lo : ℤ) = y.1 ∧ (valueLE hi : ℤ) = y.2 := by
  let p := r+8
  let z := List.replicate p ()
  obtain ⟨u,d,q,hu,hh,hq,_,hv⟩ := from_unit ha r
  have hs := seed_first r x hx hl
  have hz : z.length = p := List.length_replicate ..
  have hr := center_range Z s r ha.2.2.2
  obtain ⟨lo,hi,he,ll,lh,v₁,v₂⟩ := finish_first d q z hq (by rw [hz,hv]; exact hr)
  rw [hz] at he ll lh
  rw [hv] at v₁ v₂
  have last : First (expTick a) expDone (exit p.bits lo hi) 0 (exit p.bits lo hi) :=
    ⟨rfl,rfl,by simp⟩
  have h₀ := he.bind (Exp.ends p.bits) (fun _ _ => rfl) (fun _ h => h) last
  have h₁ : First (expTick a) expDone (.body p.bits z (.square (.div d)))
      (endTime p+1) (exit p.bits lo hi) := by
    apply First.next rfl
    rw [expTick,if_pos hh.2.1]
    exact h₀
  have h₂ := hh.bind (Exp.body p.bits z) (fun b e => by simp [expTick,e])
    (fun _ _ => rfl) h₁
  have h₃ := hs.bind Exp.setup (fun b e => by cases b <;> first | rfl | contradiction)
    (fun _ _ => rfl) (First.next rfl h₂)
  refine ⟨_,lo,hi,?_,h₃,ll,lh,v₁,v₂⟩
  unfold cap cost p
  change u ≤ (r+9)*roundCap (width a r) at hu
  omega

def one : Argument := ⟨[true],false,[()]⟩

theorem one_valid : Valid one 1 0 := by unfold Valid; decide

theorem binary_fit (r : ℕ) :
    (ConstantParserPrefixCost.binary r).reverse.length ≤ (r+8).bits.length := by
  have hi := NoPECoefficientDivisionWriteback.num_lt (r+8).bits
  rw [Native.value_num,(bits_spec _).1] at hi
  rw [List.length_reverse,ConstantParserPrefixCost.binary]
  split
  · rw [List.length_singleton]
    by_contra! h
    rw [show (r+8).bits.length = 0 by omega,pow_zero] at hi
    omega
  · rw [List.length_reverse]
    exact Native.bit_bound (by omega)

def interval (p lo hi : List Bool) : DyadicFingerprintEvaluation.DyadicInterval :=
  ⟨valueLE lo,valueLE hi,valueLE p⟩

theorem returned {a : Argument} {Z : ℤ} {s : ℕ} (ha : Valid a Z s)
    (r : ℕ) (x : List Bool) (hx : valueLE x = r) (hl : x.length ≤ (r+8).bits.length) :
    ∃ (u : ℕ) (lo hi : List Bool),
      u ≤ (r+10)*(144*(width a r)^2) ∧
      First (expTick a) expDone (enter x) u (exit (r+8).bits lo hi) ∧
      interval (r+8).bits lo hi = lowerExp Z s r := by
  obtain ⟨u,lo,hi,hu,he,_,_,hv,hw⟩ := exp_first ha r x hx hl
  refine ⟨u,lo,hi,hu.trans (cap_bound _ _),he,?_⟩
  simp only [interval,hv,hw,(bits_spec _).1,lowerExp]

/-- The unmodified W word actually read from slot 14 directly seeds
the loop. This includes singleton weight evaluation. -/
theorem weight_exp {a : Bank} {p n : ℕ} (h : Inputs a p n) :
    let W := ParameterEvaluationPrecision.weightBits p n
    ∃ (u : ℕ) (lo hi : List Bool),
      u ≤ (W+10)*(144*(W+10)^2) ∧
      First (expTick one) expDone (enter (data ((readTick^[readTicks p n]
        (cursors a)).weight))) u (exit (W+8).bits lo hi) ∧
      interval (W+8).bits lo hi = GeneratedMomentWeightRecord.expOne W := by
  intro W
  rw [(read_four h).1]
  obtain ⟨t,lo,hi,ht,he,hv⟩ := returned one_valid W _ (payload_value W) (binary_fit W)
  have hw : width one W = W+10 := by simp [width,one]
  rw [hw] at ht
  exact ⟨t,lo,hi,ht,he,hv⟩

/-! ## Precision words shared by the three exponential sites

A fixed offset is a string of markers in the program. Each pass uses
the existing bounded-carry table and frame reader. The number of passes
depends only on the fixed parameters, never on the input length. -/
open ConstantParserPrefixCost (binary)

inductive Raise where
  | select (x : List Bool) (u : List Unit)
  | increase (u : List Unit) (a : Add)
  | restore (u : List Unit) (a : Reader)

def raiseStep : Raise → Raise
  | .select x (_::u) => .increase u (.digit x 1 [3])
  | .increase u (.endFrame t) => .restore u (.sign t)
  | .increase u a => .increase u (addTick a)
  | .restore u (.closed t _) => .select t u
  | .restore u a => .restore u (takeBit a)
  | s => s

def raised : Raise → Bool
  | .select _ [] => true
  | _ => false

private theorem inc_width (b : ℕ) : (binary b).reverse.length ≤ (b+1).bits.length := by
  have hi := NoPECoefficientDivisionWriteback.num_lt (b+1).bits
  rw [Native.value_num,(bits_spec _).1] at hi
  rw [List.length_reverse,binary]
  split
  · rw [List.length_singleton]
    by_contra! h
    rw [show (b+1).bits.length = 0 by omega,pow_zero] at hi
    omega
  · rw [List.length_reverse]
    exact Native.bit_bound (by omega)

theorem raise_first (b : ℕ) (u : List Unit) :
    ∃ t, t ≤ u.length*(2*(b+u.length)+6) ∧
    First raiseStep raised (.select (binary b).reverse u) t
      (.select (binary (b+u.length)).reverse []) := by
  induction u generalizing b with
  | nil => exact ⟨0,Nat.zero_le _,rfl,rfl,by simp⟩
  | cons _ u ih =>
    have h₁ := Configured.add_first (b+1) (binary b).reverse 1 [3]
      (by rw [payload_value]; rfl) (inc_width b)
    have h₂ := read_first (b+1).bits.reverse
    rw [List.length_reverse,List.reverse_reverse] at h₂
    obtain ⟨t,ht,h⟩ := ih (b+1)
    rw [show (binary (b+1)).reverse = (b+1).bits by simp [binary]] at h
    have hr := h₂.bind (Raise.restore u)
      (fun a e => by cases a <;> first | rfl | contradiction)
      (fun _ _ => rfl) (First.next rfl h)
    have hg := h₁.bind (Raise.increase u)
      (fun a e => by cases a <;> first | rfl | contradiction)
      (fun _ _ => rfl) (First.next rfl hr)
    rw [List.length_cons,show b+(u.length+1) = b+1+u.length by omega]
    refine ⟨_,?_,First.next rfl hg⟩
    rw [Nat.succ_mul]
    have := (bits_spec (b+1)).2.1
    omega

inductive Call where
  | load (u : Raise)
  | execute (u : Exp)

def callStep (a : Argument) : Call → Call
  | .load (.select x []) => .execute (enter x)
  | .load u => .load (raiseStep u)
  | .execute u => .execute (expTick a u)

def callDone : Call → Bool
  | .execute u => expDone u
  | _ => false

def call (x : List Bool) (offset : ℕ) := Call.load (.select x (List.replicate offset ()))

def charge (a : Argument) (b offset : ℕ) :=
  offset * (2*(b+offset)+6) + ((b+offset+10)*(144*(width a (b+offset))^2)+1)

theorem call_tracks {a : Argument} {Z : ℤ} {s : ℕ} (ha : Valid a Z s) (b offset : ℕ) :
    ∃ (t : ℕ) (w x y : List Bool), t ≤ charge a b offset ∧
      First (callStep a) callDone (call (binary b).reverse offset) t
        (.execute (exit w x y)) ∧ x.length = b+offset+8+3 ∧ y.length = x.length ∧ w.length ≤ x.length ∧ interval w x y = lowerExp Z s (b+offset) := by
  obtain ⟨u,hu,h⟩ := raise_first b (List.replicate offset ())
  rw [List.length_replicate] at hu h
  obtain ⟨v,x,y,hv,g,hx,hy,h1,h2⟩ := exp_first ha (b+offset) _ (payload_value _) (binary_fit _)
  have last : First (callStep a) callDone (.execute (exit (b+offset+8).bits x y))
      0 (.execute (exit (b+offset+8).bits x y)) := ⟨rfl,rfl,by simp⟩
  have tail := g.bind Call.execute (fun _ _ => rfl) (fun _ hh => hh) last
  have enter' : ∀ z, raised z = false → callStep a (.load z) = .load (raiseStep z) := by
    intro z hz
    cases z with
    | select _ t => cases t <;> first | rfl | contradiction
    | _ => rfl
  refine ⟨_,_,x,y,Nat.add_le_add hu (Nat.succ_le_succ (hv.trans (cap_bound _ _))),
    h.bind Call.load enter' (fun _ _ => rfl) (First.next rfl tail),hx,hy.trans hx.symm,(bits_spec _).2.1.trans (by omega),?_⟩
  simp only [interval,h1,h2,(bits_spec _).1,lowerExp]


theorem call_full_sized {a : Argument} {Z : ℤ} {s : ℕ} (ha : Valid a Z s) (b offset : ℕ) :
    ∃ (t : ℕ) (w x y : List Bool), t ≤ charge a b offset ∧
      First (callStep a) callDone (call (binary b).reverse offset) t
        (.execute (exit w x y)) ∧ x.length = b+offset+8+3 ∧ y.length = x.length ∧ interval w x y = lowerExp Z s (b+offset) := by
  obtain ⟨t,w,x,y,ht,h,hx,hy,_,e⟩ := call_tracks ha b offset
  exact ⟨t,w,x,y,ht,h,hx,hy,e⟩
theorem call_full {a : Argument} {Z : ℤ} {s : ℕ} (ha : Valid a Z s) (b offset : ℕ) :
    ∃ (t : ℕ) (w x y : List Bool), t ≤ charge a b offset ∧
      First (callStep a) callDone (call (binary b).reverse offset) t
        (.execute (exit w x y)) ∧ x.length = b+offset+8+3 ∧ interval w x y = lowerExp Z s (b+offset) := by
  obtain ⟨t,w,x,y,ht,h,hx,_,e⟩ := call_full_sized ha b offset
  exact ⟨t,w,x,y,ht,h,hx,e⟩

theorem call_first {a : Argument} {Z : ℤ} {s : ℕ} (ha : Valid a Z s) (b offset : ℕ) :
    ∃ (t : ℕ) (w x y : List Bool), t ≤ charge a b offset ∧
      First (callStep a) callDone (call (binary b).reverse offset) t
        (.execute (exit w x y)) ∧ interval w x y = lowerExp Z s (b+offset) := by
  obtain ⟨t,w,x,y,ht,h,_,he⟩ := call_full ha b offset
  exact ⟨t,w,x,y,ht,h,he⟩

end Series

/-! ## Direct routing of the three exponential tapes

Only the two named endpoint maps below still interpret whole rationals.
Their invocations are distinguished from charged bit steps. Neither map
computes an exponential or receives the mathematical row as input. -/
namespace Routed
set_option maxHeartbeats 1200000
open ParameterEvaluationPrecision (nodeBits weightBits)
open ConstantParserPrefixCost (binary)
open DyadicFingerprintEvaluation (DyadicInterval)

abbrev Word := List Bool
abbrev Lanes := Four Word

def encodeArg (z : DyadicInterval) : Series.Argument :=
  ⟨z.lowerNumerator.natAbs.bits.reverse,decide (z.lowerNumerator < 0),
    List.replicate (z.bits+1) ()⟩

def keyEnd (p : ℕ) (eps K : ℚ) (b : Lanes) (j : Word) (e : DyadicInterval) :=
  encodeArg (nodeArgument p eps K (hostPlan b) (valueLE j) e)

def weightEnd (p : ℕ) (eps K : ℚ) (b : Lanes) (j : Word) (e : DyadicInterval) :=
  let r := valueLE b.weight
  let f := DyadicFingerprintEvaluation.evaluate (valueLE j + 1) e (r+3)
  let y := DyadicMomentWeightEvaluation.evaluate p eps K f.lower f.upper r
  digits (r+2) y.lowerNumerator

inductive Kind where
  | key | node | weight

inductive Control where
  | front (q : BitState)
  | down (b : Lanes) (o : Output) (q : Series.Adjust)
  | exp (b : Lanes) (o : Output) (j : Word) (k : Kind) (a : Series.Argument) (q : Series.Call)
  | key (b : Lanes) (o : Output) (j w lo hi : Word)
  | weight (b : Lanes) (o : Output) (j w lo hi : Word)
  | send (b : Lanes) (o : Output) (j : Word) (node : Bool) (marks x : Word)
  | halt (o : Output)

def appendTo (node : Bool) (o : Output) (t : Tape) : Output :=
  if node then {o with nodeStack := t ++ o.nodeStack}
  else {o with weightStack := t ++ o.weightStack}

def count (b : Lanes) (o : Output) (x : Word) :=
  Control.down b o (Series.subtractOne x)

def emit (b : Lanes) (o : Output) (j : Word) (node : Bool) (marks x : Word) :=
  Control.send b (appendTo node o [3]) j node marks x

def afterSend (b : Lanes) (o : Output) (j : Word) (node : Bool) :=
  if node then Control.exp b o j .weight Series.one (Series.call b.weight 0)
  else count b o j

def offset (p : ℕ) (eps K : ℚ) := DyadicKeyFromFingerprint.targetBits p eps K 0

def beginRow (p : ℕ) (eps K : ℚ) (b : Lanes) (o : Output) (j : Word) :=
  if single b.len then emit b o j true [true] [true]
  else Control.exp b o j .key Series.one (Series.call b.node (offset p eps K))

/-- Only the low P+1 bits are emitted from the padded P+3 node word.
The two-bit lookahead counts down in lockstep with the payload. -/
def returned (b : Lanes) (o : Output) (j : Word) (k : Kind) (w x y : Word) : Control :=
  match k with
  | .key => .key b o j w x y
  | .node => emit b o j true x.tail.tail x
  | .weight => .weight b o j w x y

def unpaid : Control → Bool
  | .key .. | .weight .. => true
  | _ => false

def done : Control → Bool
  | .halt _ => true
  | _ => false

variable (p : ℕ) (eps K : ℚ)

def tick : Control → Control
  | .front (.writing b (.endFrame s)) => count b ⟨s,[],[]⟩ b.len
  | .front q => .front (bitTick q)
  | .down _ o (.halt true _) => .halt o
  | .down b o (.halt false j) => beginRow p eps K b o j
  | .down b o q => .down b o (Series.adjust q)
  | .exp b o j k _ (.execute (.ends w (.halt x y))) => returned b o j k w x y
  | .exp b o j k a q => .exp b o j k a (Series.callStep a q)
  | .key b o j w x y => .exp b o j .node (keyEnd p eps K b j (Series.interval w x y))
      (Series.call b.node 4)
  | .weight b o j w x y =>
    let u := weightEnd p eps K b j (Series.interval w x y)
    emit b o j false u u
  | .send b o j node (_::ms) x =>
    .send b (appendTo node o [recordBit (x.headD false)]) j node ms x.tail
  | .send b o j node [] _ => afterSend b (appendTo node o [2]) j node
  | .halt o => .halt o

/-- Logs the number of unrefined returns separately. A return at a
rational endpoint contributes zero to the count of proved bit steps. -/
def holes (x : Control) : ℕ → ℕ
  | 0 => 0
  | t+1 => (unpaid x).toNat + holes (tick p eps K x) t

def Path (x y : Control) (t d : ℕ) :=
  (tick p eps K)^[t] x = y ∧
  (∀ i < t, done ((tick p eps K)^[i] x) = false) ∧ holes p eps K x t = d

variable {p : ℕ} {eps K : ℚ}

theorem Path.join {x y z : Control} {t u d e : ℕ}
    (h : Path p eps K x y t d) (g : Path p eps K y z u e) :
    Path p eps K x z (t+u) (d+e) := by
  have split (a : Control) (i : ℕ) :
      holes p eps K a (i+u) = holes p eps K a i + holes p eps K ((tick p eps K)^[i] a) u := by
    induction i generalizing a with
    | zero => simp [holes]
    | succ i ih => rw [Nat.succ_add,holes,holes,Function.iterate_succ_apply,ih,add_assoc]
  refine ⟨by rw [Nat.add_comm,Function.iterate_add_apply,h.1,g.1],?_,by
    rw [split,h.1,h.2.2,g.2.2]⟩
  intro i hi
  by_cases hz : i < t
  · exact h.2.1 i hz
  · rw [show i = i-t+t by omega,Function.iterate_add_apply,h.1]
    exact g.2.1 _ (by omega)

theorem singleStep {x : Control} (hx : done x = false) :
    Path p eps K x (tick p eps K x) 1 (unpaid x).toNat :=
  ⟨rfl,fun i hi => by rw [show i = 0 by omega]; exact hx,by simp [holes]⟩

theorem of_first {α : Type} {f : α → α} {stop : α → Bool} {a b : α} {t : ℕ}
    (h : First f stop a t b) (ι : α → Control)
    (go : ∀ x, stop x = false → tick p eps K (ι x) = ι (f x))
    (live : ∀ x, done (ι x) = false) (native : ∀ x, unpaid (ι x) = false) :
    Path p eps K (ι a) (ι b) t 0 := by
  have it (i : ℕ) (hi : i ≤ t) : (tick p eps K)^[i] (ι a) = ι (f^[i] a) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih (by omega),go _ (h.2.2 i hi),
        Function.iterate_succ_apply']
  refine ⟨by rw [it _ le_rfl,h.1],fun i hi => by rw [it i hi.le,live],?_⟩
  have zz (x : Control) (n : ℕ) (hh : ∀ i < n, unpaid ((tick p eps K)^[i] x) = false) :
      holes p eps K x n = 0 := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [holes,show unpaid x = false from hh 0 (Nat.succ_pos _), ih _ (fun i hi => by
        rw [← Function.iterate_succ_apply]; exact hh (i+1) (by omega))]
      rfl
  exact zz _ _ fun i hi => by rw [it i hi.le,native]

theorem afterOne {x y : Control} {t d : ℕ} (hx : done x = false) (h : unpaid x = false)
    (a : Path p eps K (tick p eps K x) y t d) : Path p eps K x y (t+1) d := by
  have hh := (singleStep hx).join a
  rw [h,show false.toNat = 0 from rfl,zero_add,add_comm 1] at hh
  exact hh

theorem count_pass {b : Lanes} {o : Output} {x y : Word} (c : Bool)
    (h : First Series.adjust Series.adjusted (Series.subtractOne x) (Series.addTime x)
      (.halt c y)) : Path p eps K (count b o x)
        (if c then .halt o else beginRow p eps K b o y) (Series.addTime x+1) 0 := by
  have hd : Path p eps K (count b o x) (.down b o (.halt c y)) (Series.addTime x) 0 :=
    of_first h (Control.down b o) (fun u hu => by cases u <;> first | rfl | contradiction)
      (fun _ => rfl) (fun _ => rfl)
  refine hd.join (e := 0) ?_
  cases c <;> exact singleStep (x := .down _ _ _) rfl

theorem invoke_tracks {b : Lanes} {o : Output} {j : Word} {k : Kind} {a : Series.Argument}
    {Z : ℤ} {s : ℕ} (ha : Series.Valid a Z s) (r d : ℕ) :
    ∃ (t : ℕ) (w x y : Word), t ≤ Series.charge a r d + 1 ∧
      Path p eps K (.exp b o j k a (Series.call (binary r).reverse d))
        (returned b o j k w x y) t 0 ∧
      x.length = r+d+8+3 ∧ y.length = x.length ∧ w.length ≤ x.length ∧ Series.interval w x y = lowerExp Z s (r+d) := by
  obtain ⟨t,w,x,y,ht,h,hx,hy,hw,e⟩ := Series.call_tracks ha r d
  have g : Path p eps K (.exp b o j k a (Series.call (binary r).reverse d))
      (.exp b o j k a (.execute (Series.exit w x y))) t 0 := by
    refine of_first h (Control.exp b o j k a) ?_ (fun _ => rfl) (fun _ => rfl)
    intro q hq
    cases q with
    | load => rfl
    | execute f =>
      cases f with
      | ends _ z => cases z <;> first | rfl | contradiction
      | _ => rfl
  exact ⟨_,w,x,y,Nat.succ_le_succ ht,g.join (singleStep rfl),hx,hy,hw,e⟩


theorem invoke_sized {b : Lanes} {o : Output} {j : Word} {k : Kind} {a : Series.Argument}
    {Z : ℤ} {s : ℕ} (ha : Series.Valid a Z s) (r d : ℕ) :
    ∃ (t : ℕ) (w x y : Word), t ≤ Series.charge a r d + 1 ∧
      Path p eps K (.exp b o j k a (Series.call (binary r).reverse d))
        (returned b o j k w x y) t 0 ∧
      x.length = r+d+8+3 ∧ y.length = x.length ∧ Series.interval w x y = lowerExp Z s (r+d) := by
  obtain ⟨t,w,x,y,ht,h,hx,hy,_,e⟩ := invoke_tracks (p := p) (eps := eps) (K := K)
    (b := b) (o := o) (j := j) (k := k) ha r d
  exact ⟨t,w,x,y,ht,h,hx,hy,e⟩
theorem invoke {b : Lanes} {o : Output} {j : Word} {k : Kind} {a : Series.Argument}
    {Z : ℤ} {s : ℕ} (ha : Series.Valid a Z s) (r d : ℕ) :
    ∃ (t : ℕ) (w x y : Word), t ≤ Series.charge a r d + 1 ∧
      Path p eps K (.exp b o j k a (Series.call (binary r).reverse d))
        (returned b o j k w x y) t 0 ∧
      x.length = r+d+8+3 ∧ Series.interval w x y = lowerExp Z s (r+d) := by
  obtain ⟨t,w,x,y,ht,h,hx,_,e⟩ := invoke_sized (p := p) (eps := eps) (K := K)
    (b := b) (o := o) (j := j) (k := k) ha r d
  exact ⟨t,w,x,y,ht,h,hx,e⟩

theorem append_twice (node : Bool) (o : Output) (u v : Tape) :
    appendTo node (appendTo node o v) u = appendTo node o (u ++ v) := by
  cases node <;> simp [appendTo,List.append_assoc]

theorem send_pass (b : Lanes) (o : Output) (j : Word) (node : Bool) (ms x : Word) :
    Path p eps K (.send b o j node ms x)
      (afterSend b (appendTo node o (2::(digits ms.length (valueLE x)).reverse.map recordBit)) j node)
        (ms.length+1) 0 := by
  induction ms generalizing o x with
  | nil => exact singleStep (x := .send b o j node [] x) rfl
  | cons a ms ih =>
    have hx : decide (valueLE x % 2 = 1) = x.headD false ∧ valueLE x / 2 = valueLE x.tail := by
      cases x with
      | nil => exact ⟨rfl,rfl⟩
      | cons z t => cases z <;> simp [valueLE,List.headD]; omega
    have h := ih (appendTo node o [recordBit (x.headD false)]) x.tail
    rw [append_twice] at h
    rw [List.length_cons,digits,hx.1,hx.2,List.reverse_cons,List.map_append,List.map_singleton]
    exact afterOne rfl rfl h

theorem emit_pass (b : Lanes) (o : Output) (j : Word) (node : Bool) (ms x : Word) :
    Path p eps K (emit b o j node ms x)
      (afterSend b (appendTo node o (pack (digits ms.length (valueLE x)))) j node)
        (ms.length+1) 0 := by
  have h := send_pass (p := p) (eps := eps) (K := K) b (appendTo node o [3]) j node ms x
  rw [append_twice] at h
  exact h

def zFor (p : ℕ) (eps K : ℚ) (n i : ℕ) :=
  nodeArgument p eps K (plan p n) i (lowerExp 1 0 (keyBits p eps K n))

theorem precision (p : ℕ) (eps K : ℚ) (n : ℕ) :
    nodeBits p n + offset p eps K = keyBits p eps K n := by
  simp [offset,keyBits,DyadicKeyFromFingerprint.targetBits]

theorem arg_range (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {n : ℕ} (i : Fin n) :
    let z := zFor p eps K n i.val;
    -(1/32 : ℝ) ≤ (z.lowerNumerator : ℝ) / 2^z.bits ∧
      (z.lowerNumerator : ℝ) / 2^z.bits ≤ 0 := by
  let u := DyadicKeyFromFingerprint.fromPosition p eps K (i.val+1) (keyBits p eps K n)
  have hp : 0 < p := by have := L.room; omega
  obtain ⟨_,⟨ha,hb⟩,_⟩ := DyadicKeyFromFingerprint.fromPosition_spec hp heps hK.1 i (nodeBits p n)
  obtain ⟨h0,h1,h2⟩ := BosBounds.positionKey_interval L heps hK (i.val+1)
  let g := ExponentialMomentNodes.queryGrid n
  have hg : 1 ≤ g := (ExponentialMomentNodes.queryGrid_bounds n).1
  have hr := DyadicNodeFromKey.argumentInterval_spec u.lower u.upper (nodeBits p n + 4)
    hg ha hb h0 (h1.trans h2)
  let z := zFor p eps K n i.val
  have hlo : -(1/32 : ℝ) ≤ (z.lower : ℝ) := hr.1
  have hhi : (z.lower : ℝ) ≤ 0 := hr.2.1.trans
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h0) (by positivity))
  simp only [DyadicInterval.lower,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
    at hlo hhi
  exact ⟨hlo,hhi⟩

theorem encode_valid (z : DyadicInterval) (h : |(z.lowerNumerator : ℝ) / 2^z.bits| ≤ 1) :
    Series.Valid (encodeArg z) z.lowerNumerator z.bits := by
  rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^z.bits),div_le_iff₀ (by positivity),
    one_mul] at h
  refine ⟨?_,rfl,List.length_replicate ..,by exact_mod_cast h⟩
  simp only [encodeArg,List.reverse_reverse,(bits_spec _).1]

theorem narrow (z : DyadicInterval) (h : Series.Valid (encodeArg z) z.lowerNumerator z.bits)
    (r : ℕ) (e : z.bits = r+5) : Series.width (encodeArg z) r = r+10 := by
  have hu : z.lowerNumerator.natAbs ≤ 2^z.bits := by
    have hh := h.2.2.2
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have hn := Native.bit_bound (k := z.bits+1) (a := z.lowerNumerator.natAbs) (by
    rw [pow_succ]; have : 0 < (2:ℕ)^z.bits := by positivity
    omega)
  simp only [Series.width,encodeArg,List.length_reverse,List.length_replicate]
  omega

/-- At the actual node argument the lower clamp never fires.
Consequently the router does not need a comparison or a new binary
encoding of the node, even at the minimum precision. -/
theorem above_half {Z : ℤ} {s : ℕ} (r : ℕ)
    (h₁ : -(1/32 : ℝ) ≤ (Z : ℝ)/2^s) (h₂ : (Z : ℝ)/2^s ≤ 0) :
    (2:ℤ)^(r+7) ≤ (DyadicExpEnclosure.enclose Z s r).1 := by
  have h := (DyadicExpEnclosure.enclose_spec Z s r (abs_le.mpr ⟨by linarith,by linarith⟩)).2
  have he := Real.add_one_le_exp ((Z : ℝ)/2^s)
  have hw := (DyadicExpEnclosure.enclose_width Z s r).1
  have hq : 1/(2:ℝ)^(r+3) ≤ 1/8 :=
    one_div_le_one_div_of_le (by norm_num)
      (by exact (show (8:ℝ) ≤ 2^(r+3) by
        rw [show (8:ℝ) = 2^3 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by omega)))
  have hl : (1/2 : ℝ) ≤ (DyadicExpEnclosure.enclose Z s r).1 /
      (DyadicExpEnclosure.scale r : ℝ) := by linarith
  simp only [DyadicExpEnclosure.scale,Int.cast_pow,Int.cast_ofNat] at hl
  rw [le_div_iff₀ (by positivity),show (2:ℝ)^(r+8) = 2^(r+7)*2 from pow_succ _ _] at hl
  exact_mod_cast (show (2:ℝ)^(r+7) ≤ (DyadicExpEnclosure.enclose Z s r).1 by linarith)

def weightStart (b : Lanes) (o : Output) (j : Word) :=
  Control.exp b o j .weight Series.one (Series.call b.weight 0)

def keyCalls (n : ℕ) := if n = 1 then 0 else 1

def nodeCap (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  let r := nodeBits p n
  if n = 1 then 2 else
    Series.charge Series.one r (offset p eps K) + 1 + 1 +
      (4 * (2*(r+4)+6) + ((r+4+10)*(144*(r+4+10)^2)+1) + 1) + (scaleBits p n+1+1)

def weightCap (p n : ℕ) :=
  Series.charge Series.one (weightBits p n) 0 + 1 + 1 + (weightBits p n+2+1)

theorem node_pass (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {n : ℕ} (i : Fin n) (o : Output) (j : Word)
    (hj : valueLE j = i.val) :
    ∃ t ≤ nodeCap p eps K n, Path p eps K (beginRow p eps K (words p n) o j)
      (weightStart (words p n) (appendTo true o (pack (xs p eps K n i.val))) j) t (keyCalls n) := by
  have e : single (words p n).len = decide (n=1) := single_bits n
  simp only [beginRow,e,decide_eq_true_eq]
  by_cases hn : n = 1
  · subst n
    rw [if_pos rfl]
    exact ⟨2,le_rfl,emit_pass (words p 1) o j true [true] [true]⟩
  rw [if_neg hn]
  let b := words p n
  let B := nodeBits p n
  let c := offset p eps K
  let z := zFor p eps K n i.val
  obtain ⟨hlo,hhi⟩ := arg_range L heps hK i
  change -(1/32 : ℝ) ≤ (z.lowerNumerator : ℝ) / 2^z.bits at hlo
  change (z.lowerNumerator : ℝ) / 2^z.bits ≤ 0 at hhi
  have hz : Series.Valid (encodeArg z) z.lowerNumerator z.bits :=
    encode_valid z (abs_le.mpr ⟨by linarith,by linarith⟩)
  obtain ⟨u,w,x,y,hu,ha,_,ea⟩ := invoke (p := p) (eps := eps) (K := K)
    (b := b) (o := o) (j := j) (k := .key) Series.one_valid B c
  have hb : Path p eps K (.key b o j w x y)
      (.exp b o j .node (encodeArg z) (Series.call b.node 4)) 1 1 := by
    have h := singleStep (p := p) (eps := eps) (K := K) (x := .key b o j w x y) rfl
    rw [tick,keyEnd,ea,hj,hostPlan_eq,precision] at h
    exact h
  obtain ⟨v,w',l,y',hv,hc,hl,ec⟩ := invoke (p := p) (eps := eps) (K := K)
    (b := b) (o := o) (j := j) (k := .node) hz B 4
  have hlen : l.tail.tail.length = scaleBits p n+1 := by
    rw [List.length_tail,List.length_tail,hl,scaleBits,if_neg hn]
    rfl
  have he : valueLE l = nodeWord p eps K n i.val := by
    have ht := congrArg DyadicInterval.lowerNumerator ec
    have hh := above_half (B+4) hlo hhi
    rw [nodeWord,if_neg hn]
    change valueLE l = (max ((2:ℤ)^(B+4+7))
      (DyadicExpEnclosure.enclose z.lowerNumerator z.bits (B+4)).1).toNat
    rw [max_eq_right hh]
    exact congrArg Int.toNat ht
  have hd := emit_pass (p := p) (eps := eps) (K := K) b o j true l.tail.tail l
  rw [hlen,he] at hd
  simp only [keyCalls,nodeCap,if_neg hn]
  refine ⟨_,?_,((ha.join hb).join hc).join hd⟩
  rw [Series.charge,narrow z hz (B+4) rfl] at hv
  exact Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ hu) hv) le_rfl

theorem weight_pass (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {m : ℕ} (i : Fin (m+1)) (o : Output) (j : Word)
    (hj : valueLE j = i.val) :
    let n := m+1
    ∃ t ≤ weightCap p n, Path p eps K (weightStart (words p n) o j)
      (count (words p n) (appendTo false o (pack (ys p eps K n i.val))) j) t 1 := by
  let n := m+1
  let b := words p n
  let W := weightBits p n
  obtain ⟨u,w,x,y,hu,ha,_,ea⟩ := invoke (p := p) (eps := eps) (K := K)
    (b := b) (o := o) (j := j) (k := .weight) Series.one_valid W 0
  have hb : Path p eps K (.weight b o j w x y)
      (emit b o j false (ys p eps K n i.val) (ys p eps K n i.val)) 1 1 := by
    have h := singleStep (p := p) (eps := eps) (K := K) (x := .weight b o j w x y) rfl
    have he : valueLE b.weight = W := payload_value _
    simp only [tick,weightEnd,ea,hj,he] at h
    exact h
  have hc := emit_pass (p := p) (eps := eps) (K := K) b o j false
    (ys p eps K n i.val) (ys p eps K n i.val)
  have hv : weightWord p eps K n i.val < 2^(weightBits p n + 2) :=
    (weightWord_spec L heps hK i).2.2
  simp only [ys,digits_length,digits_value hv] at hc
  exact ⟨_,Nat.add_le_add (Nat.succ_le_succ hu) le_rfl,(ha.join hb).join hc⟩

def rowCap (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  Series.addTime n.bits + 1 + nodeCap p eps K n + weightCap p n

theorem row_pass (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {m : ℕ} (i : Fin (m+1))
    (x : Word) (hx : valueLE x = i.val + 1) (lx : x.length = (m+1).bits.length) :
    let n := m+1
    ∃ (t : ℕ) (j : Word), valueLE j = i.val ∧ j.length = n.bits.length ∧
      t ≤ rowCap p eps K n ∧ Path p eps K
        (count (words p n) (suffixOut p eps K n (i.val+1)) x)
        (count (words p n) (suffixOut p eps K n i.val) j) t (keyCalls n+1) := by
  let n := m+1
  let b := words p n
  let o := suffixOut p eps K n (i.val+1)
  have hx' : 0 < x.length := by
    by_contra! hh
    rw [List.length_eq_zero_iff.mp (by omega : x.length = 0),valueLE] at hx
    omega
  obtain ⟨j,h,hj,hv⟩ := Series.dec_first x hx'
  rw [hx,show decide (i.val+1 = 0) = false by simp] at h
  have he : valueLE j = i.val := by have := hv (by omega); omega
  have h₀ := count_pass (p := p) (eps := eps) (K := K) (b := b) (o := o) false h
  obtain ⟨u,hu,ha⟩ := node_pass L heps hK i o j he
  obtain ⟨v,hv,hb⟩ := weight_pass L heps hK i (appendTo true o (pack (xs p eps K n i.val))) j he
  have ho : appendTo false (appendTo true o (pack (xs p eps K n i.val)))
      (pack (ys p eps K n i.val)) = suffixOut p eps K n i.val := by
    have hi : i.val < n := i.isLt
    simp only [appendTo,o,suffixOut,show n-i.val = n-(i.val+1)+1 by omega,table_next,
      if_true, Bool.false_eq_true,if_false]
  rw [ho] at hb
  have hpath := (h₀.join ha).join hb
  rw [zero_add] at hpath
  have hlen : Series.addTime x = Series.addTime n.bits := by rw [Series.addTime,Series.addTime,lx]
  rw [hlen] at hpath
  exact ⟨_,j,he,hj.trans lx,Nat.add_le_add (Nat.add_le_add le_rfl hu) hv,hpath⟩

def entry (a : Bank) := Control.front (bitEntry a)

def firstRow (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  count (words p n) (suffixOut p eps K n n) n.bits

theorem start_pass {a : Bank} {n : ℕ} (h : Inputs a p n) :
    Path p eps K (entry a) (firstRow p eps K n) (bitTicks p n+1) 0 := by
  have hh : Path p eps K (entry a) (.front (bitExit p n)) (bitTicks p n) 0 := by
    refine of_first (bit_first h) Control.front ?_ (fun _ => rfl) (fun _ => rfl)
    intro q hq
    cases q with
    | reading => rfl
    | writing b z => cases z <;> first | rfl | contradiction
  have hh' := hh.join (singleStep rfl)
  simp only [firstRow,suffixOut,Nat.sub_self,table]
  exact hh'

theorem rows_pass (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {m : ℕ} (k : ℕ) (hk : k ≤ m+1)
    (x : Word) (hx : valueLE x = k) (lx : x.length = (m+1).bits.length) :
    let n := m+1
    ∃ t ≤ k * rowCap p eps K n + (Series.addTime n.bits + 1),
      Path p eps K (count (words p n) (suffixOut p eps K n k) x)
        (.halt (suffixOut p eps K n 0)) t (k * (keyCalls n+1)) := by
  dsimp only
  induction k generalizing x with
  | zero =>
    have hh : 0 < x.length := by
      rw [lx]
      by_contra! hm
      have h := (bits_spec (m+1)).1
      rw [List.length_eq_zero_iff.mp (by omega : (m+1).bits.length = 0),valueLE] at h
      omega
    obtain ⟨j,h,_⟩ := Series.dec_first x hh
    rw [hx,show decide (0=0) = true from rfl] at h
    rw [Nat.zero_mul,Nat.zero_mul,zero_add]
    exact ⟨Series.addTime x+1,by rw [Series.addTime,Series.addTime,lx],
      count_pass (b := words p (m+1)) (o := suffixOut p eps K (m+1) 0) true h⟩
  | succ k ih =>
    obtain ⟨u,j,hj,lj,hu,ha⟩ := row_pass L heps hK (m := m) ⟨k,hk⟩ x hx lx
    obtain ⟨v,hv,hb⟩ := ih (by omega) j hj lj
    rw [Nat.succ_mul,Nat.succ_mul,add_comm (k * (keyCalls (m+1)+1))]
    refine ⟨_,?_,ha.join hb⟩
    omega

def routeCap (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  bitTicks p n + 1 + (n*rowCap p eps K n + (Series.addTime n.bits + 1))

theorem full_path (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {a : Bank} {m : ℕ} (h : Inputs a p (m+1)) :
    let n := m+1
    ∃ t ≤ routeCap p eps K n,
      Path p eps K (entry a) (.halt (suffixOut p eps K n 0)) t (n * (keyCalls n+1)) := by
  obtain ⟨t,ht,hp⟩ := rows_pass L heps hK (m := m) (m+1) le_rfl (m+1).bits
    (bits_spec _).1 rfl
  have a₁ := (start_pass h).join hp
  rw [zero_add] at a₁
  exact ⟨_,Nat.add_le_add le_rfl ht,a₁⟩

/-- Executable bit-only prefix. Its two suspended states expose all
the registers of an endpoint call. No return from either is free. -/
def native (p : ℕ) (eps K : ℚ) (s : Control) :=
  if unpaid s then s else tick p eps K s

def pause (s : Control) := unpaid s || done s

theorem Path.suspend {x y : Control} {t : ℕ}
    (h : Path p eps K x y t 0) (e : pause y = true) : First (native p eps K) pause x t y := by
  have prefix0 (z : Control) (k : ℕ) (hk : holes p eps K z k = 0) :
      ∀ i < k, unpaid ((tick p eps K)^[i] z) = false := by
    induction k generalizing z with
    | zero => simp
    | succ k ih =>
      rw [holes,Nat.add_eq_zero_iff] at hk
      intro i hi
      cases i with
      | zero =>
        have hv := hk.1
        change unpaid z = false
        cases e : unpaid z with
        | false => rfl
        | true => rw [e] at hv; contradiction
      | succ i => rw [Function.iterate_succ_apply]; exact ih _ hk.2 i (by omega)
  have hn := prefix0 x t h.2.2
  have it (i : ℕ) (hi : i ≤ t) : (native p eps K)^[i] x = (tick p eps K)^[i] x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega),native,hn i hi]
      rw [if_neg (by decide : ¬false = true),Function.iterate_succ_apply' (tick p eps K) i x]
  exact ⟨(it _ le_rfl).trans h.1,e,fun i hi => by
    rw [it i hi.le,pause,hn i hi,h.2.1 i hi]; rfl⟩

def initialRate (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  if n=1 then weightBits p n else keyBits p eps K n

def initialBound (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  bitTicks p n+1 + (Series.addTime n.bits+1) +
    (if n=1 then 2 + (Series.charge Series.one (weightBits p n) 0+1)
     else Series.charge Series.one (nodeBits p n) (offset p eps K)+1)

def firstRequest (p : ℕ) (eps K : ℚ) (n : ℕ) (j w x y : Word) :=
  let b := words p n
  let o := suffixOut p eps K n n
  if n=1 then Control.weight b (appendTo true o (pack [true])) j w x y
  else Control.key b o j w x y

/-- First suspended call from the four actual input frames. A singleton
has already emitted its basis and needs only the weight computation. -/
theorem first_request_sized (eps K : ℚ) {a : Bank} {m : ℕ} (h : Inputs a p (m+1)) :
    let n := m+1
    ∃ (t : ℕ) (j w x y : Word), t ≤ initialBound p eps K n ∧ valueLE j = m ∧
      First (native p eps K) pause (entry a) t (firstRequest p eps K n j w x y) ∧
      Series.interval w x y = lowerExp 1 0 (initialRate p eps K n) ∧
      x.length = initialRate p eps K n + 8 + 3 ∧ y.length = x.length ∧ j.length = n.bits.length := by
  let n := m+1
  let b := words p n
  let o := suffixOut p eps K n n
  have ln : 0 < n.bits.length := by
    by_contra! hn
    have hv := (bits_spec n).1
    rw [List.length_eq_zero_iff.mp (by omega : n.bits.length = 0),valueLE] at hv
    omega
  obtain ⟨j,hj,lj,hv⟩ := Series.dec_first n.bits ln
  rw [(bits_spec n).1,show decide (n=0) = false by simp [n]] at hj
  rw [(bits_spec n).1] at hv
  have he : valueLE j = m := Nat.succ.inj (hv (Nat.succ_pos _))
  have g := (start_pass (eps := eps) (K := K) h).join
    (count_pass (b := b) (o := o) false hj)
  have hs : single b.len = decide (n=1) := single_bits n
  change Path p eps K (entry a) (beginRow p eps K b o j) _ 0 at g
  simp only [beginRow,hs,decide_eq_true_eq] at g
  change ∃ (t : ℕ) (j w x y : Word), t ≤ initialBound p eps K n ∧ valueLE j = m ∧
    First (native p eps K) pause (entry a) t (firstRequest p eps K n j w x y) ∧
    Series.interval w x y = lowerExp 1 0 (initialRate p eps K n) ∧
    x.length = initialRate p eps K n + 8 + 3 ∧ y.length = x.length ∧ j.length = n.bits.length
  by_cases hn : n = 1
  · rw [if_pos hn] at g
    let o' := appendTo true o (pack [true])
    have h₁ : Path p eps K (emit b o j true [true] [true]) (weightStart b o' j) 2 0 :=
      emit_pass b o j true [true] [true]
    obtain ⟨u,w,x,y,hu,ha,hx,hy,hv⟩ := invoke_sized (p := p) (eps := eps) (K := K) (b := b)
      (o := o') (j := j) (k := .weight) Series.one_valid (weightBits p n) 0
    have ep := (g.join (h₁.join ha)).suspend rfl
    refine ⟨bitTicks p n+1+(Series.addTime n.bits+1)+(2+u),j,w,x,y,?_,he,?_,?_,?_,hy,lj⟩
    · simp only [initialBound,if_pos hn]
      exact Nat.add_le_add le_rfl (Nat.add_le_add le_rfl hu)
    · simp only [firstRequest,if_pos hn]
      exact ep
    · simpa only [initialRate,if_pos hn,Nat.add_zero] using hv
    · simpa only [initialRate,if_pos hn] using hx
  · rw [if_neg hn] at g
    obtain ⟨u,w,x,y,hu,ha,hx,hy,hv⟩ := invoke_sized (p := p) (eps := eps) (K := K) (b := b)
      (o := o) (j := j) (k := .key) Series.one_valid (nodeBits p n) (offset p eps K)
    rw [precision] at hx hv
    have ep := (g.join ha).suspend rfl
    refine ⟨bitTicks p n+1+(Series.addTime n.bits+1)+u,j,w,x,y,?_,he,?_,?_,?_,hy,lj⟩
    · simp only [initialBound,if_neg hn]
      exact Nat.add_le_add le_rfl hu
    · simp only [firstRequest,if_neg hn]
      exact ep
    · simpa only [initialRate,if_neg hn] using hv
    · simpa only [initialRate,if_neg hn] using hx

theorem first_request (eps K : ℚ) {a : Bank} {m : ℕ} (h : Inputs a p (m+1)) :
    let n := m+1
    ∃ (t : ℕ) (j w x y : Word), t ≤ initialBound p eps K n ∧ valueLE j = m ∧
      First (native p eps K) pause (entry a) t (firstRequest p eps K n j w x y) ∧
      Series.interval w x y = lowerExp 1 0 (initialRate p eps K n) ∧
      x.length = initialRate p eps K n + 8 + 3 := by
  obtain ⟨t,j,w,x,y,ht,hj,h,hv,hx,_⟩ := first_request_sized eps K h
  exact ⟨t,j,w,x,y,ht,hj,h,hv,hx⟩

/-- Bank-compatible output. The bank is immutable even during a
suspended call. Only halt exposes the output to the F.3 consumer. -/
abbrev Pins := Bank × Control

def openPins (setup : Fin 16 → Tape) (c0 : Tape) : Pins :=
  let a := Bank.mk c0 setup
  (a,entry a)

def advance (p : ℕ) (eps K : ℚ) (u : Pins) : Pins :=
  (u.1,tick p eps K u.2)

def stopped (u : Pins) := done u.2

def view (u : Pins) : State :=
  match u.2 with
  | .halt o => .work u.1.c0 o .halt
  | _ => .start u.1.c0

theorem keeps (p : ℕ) (eps K : ℚ) (a : Bank) (i : ℕ) :
    (advance p eps K)^[i] (openPins a.setup a.c0) =
      (a,(tick p eps K)^[i] (entry a)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    rfl

/-- The two whole-rational maps are evaluated here, not postulated.
The exact number of such calls is part of the conclusion. The bound
applies to the other steps and does not price these two maps. -/
theorem run_spec (L : BosRead.Layout p) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    {a : Bank} {m : ℕ} (h : Inputs a p (m+1)) :
    let n := m+1
    let init := openPins a.setup a.c0
    let d := n * (keyCalls n+1)
    ∃ u, u+d ≤ routeCap p eps K n ∧
      holes p eps K (entry a) (u+d) = d ∧
      First (advance p eps K) stopped init (u+d) (a,.halt (suffixOut p eps K n 0)) ∧
      let out := view ((advance p eps K)^[u+d] init)
      out = terminal p eps K n a.c0 ∧
      decode n out = GeneratedLoaderMomentRecords.records p eps K m ∧
      SourcedReferenceLoader.EvaluationBounds p (decode n out)
        (ExponentialMomentNodes.momentNodes p eps K n)
        (ReferenceMomentWeights.momentWeights p eps K n)
        (DecodePrecisionSchedule.precision (nodeBits p n))
        (DecodePrecisionSchedule.precision (weightBits p n)) := by
  obtain ⟨t,ht,hp⟩ := full_path L heps hK h
  have le (s : Control) (k : ℕ) : holes p eps K s k ≤ k := by
    induction k generalizing s with
    | zero => exact le_rfl
    | succ k ih =>
      rw [holes,add_comm]
      exact Nat.add_le_add (ih _) (by cases unpaid s <;> decide)
  have hd := le (entry a) t
  rw [hp.2.2] at hd
  dsimp only
  refine ⟨t - ((m+1)*(keyCalls (m+1)+1)),?_⟩
  rw [Nat.sub_add_cancel hd,keeps,hp.1]
  refine ⟨ht,hp.2.2,⟨by rw [keeps,hp.1],rfl,?_⟩,?_,?_⟩
  · intro i hi
    rw [keeps]
    exact hp.2.1 i hi
  · rw [(inlet_spec p eps K h.1).2.2.2.2]
    rfl
  · have eq : view (a,.halt (suffixOut p eps K (m+1) 0)) = finalState p eps K (m+1) := by
      change State.work a.c0 _ _ = _
      rw [h.1]
      rfl
    rw [eq,decoded_records L heps hK]
    exact ⟨rfl,GeneratedLoaderMomentRecords.generatedEvaluationBounds L heps hK⟩

/-! ## Per-position budgets for the native portion

A row is charged where it actually returns, without a posteriori
partition of the elapsed time. Endpoint work is still outstanding. -/
def factor (p : ℕ) (eps K : ℚ) := widthCoeff p + offset p eps K + 20

def perRate (p : ℕ) (eps K : ℚ) :=
  2*widthCoeff p + 18 + 2000 * (factor p eps K)^3

def rowBudget (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  bitTicks p n + 1 + rowCap p eps K n + (Series.addTime n.bits + 1)

theorem log_square (N : ℕ) (h : 1 < N) : (Nat.clog 2 N)^2 ≤ 4*N := by
  have aux (k : ℕ) : k^2 ≤ 2*2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      by_cases hk : 3 ≤ k
      · rw [pow_succ 2 k]
        nlinarith
      · interval_cases k <;> decide
  let l := Nat.clog 2 N
  have hl : 0 < l := by
    by_contra! he
    have hh := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp he
    omega
  have hu : 2^(l-1) < N := by
    by_contra! he
    have hh : l ≤ l-1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr he
    omega
  have he : 2^l = 2^(l-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hl]
  change l^2 ≤ _
  have := aux l
  omega

theorem charge_le (r d R : ℕ) (hr : r+d+10 ≤ R) :
    Series.charge Series.one r d ≤ 150*R^3 := by
  have hw : Series.width Series.one (r+d) = r+d+10 := by
    simp only [Series.width,Series.one,List.length_singleton]
    omega
  have h1 := Nat.mul_le_mul (by omega : d ≤ R) (by omega : 2*(r+d)+6 ≤ 2*R)
  have h2 := Nat.mul_le_mul hr (Nat.mul_le_mul_left 144 (Nat.pow_le_pow_left hr 2))
  rw [Series.charge,hw]
  have h3 : R* (2*R) ≤ 2*R^3 := by
    calc
      _ = 2*R^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by decide))
  rw [show R*(144*R^2) = 144*R^3 by ring] at h2
  have : 0 < R^3 := Nat.pow_pos (by omega)
  omega

theorem row_le {n : ℕ} (hn : 0 < n) (p : ℕ) (eps K : ℚ) :
    rowBudget p eps K n ≤ perRate p eps K * (n+2)^4 * Nat.clog 2 (n+2) := by
  let N := n+2
  let l := Nat.clog 2 N
  let c := factor p eps K
  let R := c*N*l
  have hl : 0 < l := by
    by_contra! he
    have hh : n+2 ≤ 2^0 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp he
    omega
  obtain ⟨hb,hw,_⟩ := ParameterEvaluationPrecision.requestWidths_le p n hn
  have he : max (nodeBits p n) (weightBits p n) ≤
      (n+6)*(12 + Nat.clog 2 p + 5*l)+2*n := max_le hb hw
  have hbase : 12+Nat.clog 2 p+5*l ≤ (17+Nat.clog 2 p)*l := by
    rw [Nat.add_mul]
    have := Nat.le_mul_of_pos_right (Nat.clog 2 p) hl
    omega
  have hmain := Nat.mul_le_mul (show n+6 ≤ 3*N by unfold N; omega) hbase
  have hN : n+2 ≤ N*l := Nat.le_mul_of_pos_right N hl
  have ho : offset p eps K ≤ offset p eps K * (N*l) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hR : R = 3*N*((17+Nat.clog 2 p)*l) + 23*(N*l) + offset p eps K*(N*l) := by
    unfold R c factor widthCoeff
    ring
  have hA := charge_le (nodeBits p n) (offset p eps K) R (by omega)
  have hB := charge_le (weightBits p n) 0 R (by omega)
  have hC := charge_le (nodeBits p n) 4 R (by omega)
  have hw' : Series.width Series.one (nodeBits p n+4) = nodeBits p n+4+10 := by
    simp only [Series.width,Series.one,List.length_singleton]
    omega
  rw [Series.charge,hw'] at hC
  have hrr : R ≤ R^3 := Nat.le_self_pow (by decide) _
  have h1 : nodeCap p eps K n ≤ 310*R^3 := by
    simp only [nodeCap,scaleBits]
    split <;> omega
  have h2 := (bits_spec n).2.1
  have h3 : rowBudget p eps K n ≤ bitTicks p n + 500 * R^3 := by
    unfold rowBudget rowCap weightCap Series.addTime
    omega
  have hc := log_square N (by unfold N; omega)
  have hn2 : N^2 ≤ N^4*l :=
    (Nat.pow_le_pow_right (by unfold N; omega) (by decide : 2 ≤ 4)).trans
      (Nat.le_mul_of_pos_right _ hl)
  have hb' : bitTicks p n ≤ (2*widthCoeff p + 18)*(N^4*l) :=
    (bit_bound hn).trans (Nat.mul_le_mul_left _ hn2)
  calc
    _ ≤ (2*widthCoeff p + 18)*(N^4*l) + 500 * R^3 := h3.trans (Nat.add_le_add hb' le_rfl)
    _ = (2*widthCoeff p + 18)*(N^4*l) + 500*c^3*N^3*l*l^2 := by unfold R; ring
    _ ≤ (2*widthCoeff p + 18)*(N^4*l) + 500*c^3*N^3*l*(4*N) :=
      Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hc)
    _ = _ := by unfold perRate; change _ = (2*widthCoeff p+18+2000*c^3)*N^4*l; ring

/-- Actual row durations, in descending position order. The front
dispatch is folded into the first duration, and only the last duration
includes the final borrow. A rational endpoint contributes one suspension
per call; its internal time is explicitly excluded from the bit count. -/
theorem schedule (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {m : ℕ} (k : ℕ) (hk : k+1 ≤ m+1)
    (x : Word) (hx : valueLE x = k+1) (lx : x.length = (m+1).bits.length)
    (s : Control) (pre : ℕ) (hp : pre ≤ bitTicks p (m+1)+1)
    (front : Path p eps K s
      (count (words p (m+1)) (suffixOut p eps K (m+1) (k+1)) x) pre 0) :
    let n := m+1
    ∃ ts : List ℕ, ts.length = k+1 ∧ (∀ t ∈ ts, t ≤ rowBudget p eps K n) ∧
      Path p eps K s (.halt (suffixOut p eps K n 0)) ts.sum ((k+1)*(keyCalls n+1)) ∧
      ∀ i < k, ∃ y : Word, y.length = n.bits.length ∧ valueLE y = k-i ∧
        Path p eps K s (count (words p n) (suffixOut p eps K n (k-i)) y)
          (ts.take (i+1)).sum ((i+1)*(keyCalls n+1)) := by
  dsimp only
  induction k generalizing s x pre with
  | zero =>
    obtain ⟨u,j,hj,lj,hu,ha⟩ := row_pass L heps hK (m := m) ⟨0,hk⟩ x hx lx
    obtain ⟨v,hv,hb⟩ := rows_pass L heps hK (m := m) 0 (Nat.zero_le _) j hj lj
    simp only [Nat.zero_mul,zero_add] at hb hv
    have h := (front.join ha).join hb
    rw [zero_add,Nat.add_zero] at h
    refine ⟨[pre+u+v],rfl,?_,by simpa only [List.sum_singleton,zero_add,one_mul] using h,
      fun i hi => by omega⟩
    intro t ht
    rw [List.mem_singleton] at ht
    unfold rowBudget
    omega
  | succ k ih =>
    obtain ⟨u,j,hj,lj,hu,ha⟩ := row_pass L heps hK (m := m) ⟨k+1,hk⟩ x hx lx
    let b := count (words p (m+1)) (suffixOut p eps K (m+1) (k+1)) j
    have idp : Path p eps K b b 0 0 := ⟨rfl,fun _ hi => by omega,rfl⟩
    obtain ⟨ts,hl,hu',hb,hp'⟩ := ih (by omega) j hj lj b 0 (Nat.zero_le _) idp
    have h := front.join ha
    rw [zero_add] at h
    refine ⟨(pre+u)::ts,by rw [List.length_cons,hl],?_,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with e|e
      · unfold rowBudget; omega
      exact hu' t e
    · rw [List.sum_cons,Nat.succ_mul (k+1),add_comm ((k+1)*_)]
      exact h.join hb
    · intro i hi
      cases i with
      | zero =>
        refine ⟨j,lj,hj,?_⟩
        simpa only [List.take_succ_cons,List.take_zero,List.sum_singleton,zero_add,one_mul,Nat.sub_zero]
          using h
      | succ i =>
        obtain ⟨z,lz,hz,hp''⟩ := hp' i (by omega)
        rw [Nat.succ_sub_succ_eq_sub]
        refine ⟨z,lz,hz,?_⟩
        rw [List.take_succ_cons,List.sum_cons,Nat.succ_mul (i+1),add_comm ((i+1)*_)]
        exact h.join hp''

/-- Arguments for the length-sharing caller. The caller can keep the
same terminal projection, while tracking the outstanding D.3 calls
separately from the time spent in the bit loops. -/
theorem pins_spec (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {m : ℕ} {a : Bank} (h : Inputs a p (m+1)) :
    let n := m+1
    let init := openPins a.setup a.c0
    let f := advance p eps K
    ∃ ts : List ℕ, ts.length = n ∧
      (∀ t ∈ ts, t ≤ perRate p eps K * (n+2)^4 * Nat.clog 2 (n+2)) ∧
      (∀ i < ts.sum, stopped (f^[i] init) = false) ∧
      stopped (f^[ts.sum] init) = true ∧
      view (f^[ts.sum] init) = terminal p eps K n a.c0 ∧
      holes p eps K (entry a) ts.sum = n*(keyCalls n+1) ∧
      (∀ i < m, ∃ y : Word, valueLE y = m-i ∧
        f^[(ts.take (i+1)).sum] init =
          (a,count (words p n) (suffixOut p eps K n (m-i)) y)) := by
  obtain ⟨ts,hl,hu,ha,hp⟩ := schedule L heps hK (m := m) m le_rfl (m+1).bits
    (bits_spec _).1 rfl (entry a) _ le_rfl (start_pass h)
  dsimp only
  refine ⟨ts,hl,fun t ht => (hu t ht).trans (row_le (Nat.succ_pos _) p eps K),
    ?_,?_,?_,ha.2.2,?_⟩
  · intro i hi
    rw [keeps]
    exact ha.2.1 i hi
  · rw [keeps,ha.1]; rfl
  · rw [keeps,ha.1,(inlet_spec p eps K h.1).2.2.2.2]; rfl
  · intro i hi
    obtain ⟨y,_,hy,hh⟩ := hp i hi
    exact ⟨y,hy,by rw [keeps,hh.1]⟩

/-! ## The integer contract of both suspension ports

There is no need to normalize the rational endpoints. Keep the actual
returned numerator A and the common P = 2^w for both calls. -/
namespace Fingerprint
open DyadicFingerprintEvaluation (DyadicInterval)

def numerator (m A P r : ℕ) : ℕ := m * (A-P) * 2^r
def denominator (m A P : ℕ) : ℕ := (m+1)*(m*P+A)

def down (m A P r : ℕ) : ℤ :=
  (numerator m A P r : ℤ).fdiv (denominator m A P)

def up (m A P r : ℕ) : ℤ :=
  -(- (numerator m A P r : ℤ)).fdiv (denominator m A P)

def fromWords (m : ℕ) (w x y : Word) (r : ℕ) : DyadicInterval :=
  let P := 2^valueLE w
  ⟨max 0 (4*down m (valueLE x) P r),min ((2:ℤ)^r) (4*up m (valueLE y) P r),r+2⟩

theorem raw (m A P r : ℕ) (hp : 0 < P) (ha : P ≤ A) :
    let z := (A : ℚ) / (P : ℚ)
    let k : ℤ := m
    let b : ℤ := z.den
    (↑(k * (z.num - b)) : ℚ) / (↑((k+1)*(k*b+z.num)) : ℚ) * 2^r =
      (numerator m A P r : ℚ) / (denominator m A P : ℚ) := by
  let z := (A : ℚ) / (P : ℚ)
  have hp' : 0 < (P : ℚ) := by exact_mod_cast hp
  have ha' : 0 < (A : ℚ) := by exact_mod_cast (hp.trans_le ha)
  have hd : 0 < (z.den : ℚ) := by exact_mod_cast z.pos
  have hz : (z.num : ℚ) = ((A : ℚ) / P) * z.den := (div_eq_iff hd.ne').mp (Rat.num_div_den z)
  dsimp only
  simp only [numerator,denominator,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_one,
    Int.cast_natCast,Nat.cast_mul,Nat.cast_sub ha,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    Nat.cast_ofNat]
  rw [hz]
  field_simp
  ring

theorem floor_eq (a : ℤ) (b : ℕ) :
    ⌊(a : ℚ) / (b : ℚ)⌋ = a.fdiv (b : ℤ) := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity),Rat.floor_intCast_div_natCast]

theorem bracket (r : ℕ) :
    (2:ℚ) ≤ (lowerExp 1 0 r).lower ∧ (lowerExp 1 0 r).upper ≤ 3 := by
  let u := lowerExp 1 0 r
  obtain ⟨_,hl,hh,hw⟩ := GeneratedMomentWeightRecord.expOne_spec r
  change (u.lower : ℝ) ≤ Real.exp 1 at hl
  change Real.exp 1 ≤ (u.upper : ℝ) at hh
  change u.upper - u.lower = _ at hw
  have hw' : u.upper-u.lower ≤ 1/8 := hw.le.trans (one_div_le_one_div_of_le (by norm_num)
    (by rw [show (8:ℚ) = 2^3 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by omega)))
  have hb : (u.upper : ℝ) - u.lower ≤ 1/8 := by
    have hh : ((u.upper-u.lower : ℚ) : ℝ) ≤ ((1/8 : ℚ) : ℝ) := Rat.cast_le.mpr hw'
    simpa using hh
  obtain ⟨ha,hc⟩ := LengthGap.exp_interval
  exact ⟨by exact_mod_cast (show (2:ℝ) ≤ (u.lower : ℝ) by linarith),
    by exact_mod_cast (show (u.upper : ℝ) ≤ 3 by linarith)⟩

theorem from_return {w x y : Word} {r : ℕ} (h : Series.interval w x y = lowerExp 1 0 r)
    (m t : ℕ) :
    fromWords m w x y t = DyadicFingerprintEvaluation.evaluate m (Series.interval w x y) t := by
  let P := 2^valueLE w
  let l := (valueLE x : ℚ) / P
  let u := (valueLE y : ℚ) / P
  obtain ⟨hl,hu⟩ := bracket r
  rw [← h] at hl hu
  change (2:ℚ) ≤ (valueLE x : ℤ) / (2:ℚ)^valueLE w at hl
  change ((valueLE y : ℤ) : ℚ) / (2:ℚ)^valueLE w ≤ 3 at hu
  have hp : 0 < P := by unfold P; positivity
  have hp' : (0:ℚ) < P := by exact_mod_cast hp
  have hx : (2:ℚ) ≤ l := by simpa only [l,P,Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast] using hl
  have hy : u ≤ (3:ℚ) := by simpa only [u,P,Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast] using hu
  have h₀ : P ≤ valueLE x := by
    have hh : (1:ℚ) ≤ l := le_trans (by norm_num) hx
    exact_mod_cast (show (P:ℚ) ≤ valueLE x by simpa using (le_div_iff₀ hp').mp hh)
  have h₁ : P ≤ valueLE y := by
    have hh := congrArg DyadicInterval.lowerNumerator h
    have he := congrArg DyadicInterval.upperNumerator h
    simp only [Series.interval,lowerExp,DyadicExpEnclosure.enclose] at hh he
    omega
  have he : (Series.interval w x y).lower = l := by simp [Series.interval,DyadicInterval.lower,l,P]
  have hf : (Series.interval w x y).upper = u := by simp [Series.interval,DyadicInterval.upper,u,P]
  rw [DyadicFingerprintEvaluation.evaluate,he,hf,max_eq_left hx,min_eq_left hy]
  have ha := raw m (valueLE x) P t hp h₀
  have hb := raw m (valueLE y) P t hp h₁
  dsimp only [P] at ha hb
  simp only [fromWords,down,up]
  congr 1
  · rw [← floor_eq,Int.cast_natCast,← ha]
    rfl
  · rw [← floor_eq,Int.cast_neg,Int.cast_natCast,neg_div,← hb,Int.floor_neg,neg_neg]
    rfl

end Fingerprint

namespace Digital
open NoPECoefficientDivisionTM2Writeback (Sym)
open NoPECoefficientDivisionWriteback (num)

/-! ## Composable tape procedures for D.3

A wire carries a stack pointer. The only composition step between two
subroutines selects pointers for the next one. The individual read and
write loops below account for changes to the digits themselves. -/

structure Box (X Y : Type) where
  St : Type
  init : X → St
  move : St → St
  stop : St → Bool
  out : St → Y

namespace Box
variable {X Y Z U : Type}

def Runs (f : Box X Y) (x : X) (t : ℕ) (y : Y) : Prop :=
  ∃ s, First f.move f.stop (f.init x) t s ∧ f.out s = y

def chain (f : Box X Y) (g : Box Y Z) : Box X Z where
  St := Sum f.St g.St
  init x := .inl (f.init x)
  move
    | .inl s => if f.stop s then .inr (g.init (f.out s)) else .inl (f.move s)
    | .inr u => .inr (g.move u)
  stop
    | .inl _ => false
    | .inr u => g.stop u
  out
    | .inl s => g.out (g.init (f.out s))
    | .inr u => g.out u

theorem Runs.chain {f : Box X Y} {g : Box Y Z} {x y z t u}
    (h : f.Runs x t y) (e : g.Runs y u z) : (f.chain g).Runs x (t+(u+1)) z := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := e
  have hz : First (f.chain g).move (f.chain g).stop (.inr b) 0 (.inr b) :=
    ⟨rfl,hb.2.1,by simp⟩
  have hu := hb.bind Sum.inr (fun _ _ => rfl) (fun _ h => h) hz
  refine ⟨.inr b,ha.bind Sum.inl ?_ (fun _ _ => rfl) (First.next rfl ?_),rfl⟩
  · intro s hs
    simp only [Box.chain,hs,Bool.false_eq_true,if_false]
  · simpa only [Box.chain,ha.2.1,if_true,Nat.add_zero] using hu

def left (f : Box X Y) (U : Type) : Box (X × U) (Y × U) where
  St := f.St × U
  init x := (f.init x.1,x.2)
  move s := (f.move s.1,s.2)
  stop s := f.stop s.1
  out s := (f.out s.1,s.2)

theorem Runs.left {f : Box X Y} {x y t} (h : f.Runs x t y) (a : U) :
    (f.left U).Runs (x,a) t (y,a) := by
  obtain ⟨s,hs,rfl⟩ := h
  have hz : First (f.left U).move (f.left U).stop (s,a) 0 (s,a) :=
    ⟨rfl,hs.2.1,by simp⟩
  exact ⟨(s,a),hs.bind (fun z => (z,a)) (fun _ _ => rfl) (fun _ e => e) hz,rfl⟩

def wire (f : Box X Y) (a : U → X) (b : Y → Z) : Box U Z where
  St := f.St
  init u := f.init (a u)
  move := f.move
  stop := f.stop
  out s := b (f.out s)

theorem Runs.wire {f : Box X Y} {x : U} {y t} (a : U → X) (b : Y → Z)
    (h : f.Runs (a x) t y) : (f.wire a b).Runs x t (b y) := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨s,hs,rfl⟩

def both (f : Box X Y) (g : Box X Z) : Box X (Y × Z) :=
  ((f.left X).wire (fun x => (x,x)) Prod.swap).chain
    ((g.left Y).wire id Prod.swap)

theorem Runs.both {f : Box X Y} {g : Box X Z} {x y z t u}
    (h : f.Runs x t y) (k : g.Runs x u z) : (f.both g).Runs x (t+(u+1)) (y,z) := by
  have h₁ := Runs.wire (x := x) (fun a => (a,a)) Prod.swap (h.left x)
  have h₂ := Runs.wire (x := (x,y)) id Prod.swap (k.left y)
  exact h₁.chain h₂

def port (a : X → Y) : Box X Y where
  St := Y
  init := a
  move := id
  stop _ := true
  out := id

theorem wire_only (a : X → Y) (x : X) : (port a).Runs x 0 (a x) :=
  ⟨a x,⟨rfl,rfl,by simp⟩,rfl⟩

end Box

/-- A full pass, including zero padding on either side. A borrow
causes the second pass to drain the reversed difference. -/
inductive Blend where
  | scan (neg c : Bool) (x y r : Word)
  | back (discard : Bool) (x z : Word)
  | halt (z : Word)

def blendStep : Blend → Blend
  | .scan n c [] [] r => .back (n && c) (c::r) []
  | .scan n c x y r =>
    let b := x.headD false
    let d := y.headD false
    .scan n (Series.carry n b d c) x.tail y.tail (Series.bit b d c :: r)
  | .back b (a::x) z => .back b x (if b then z else a::z)
  | .back _ [] z => .halt z
  | .halt z => .halt z

def blended : Blend → Bool
  | .halt _ => true
  | _ => false

def blend (n : Bool) : Box (Word × Word) Word where
  St := Blend
  init i := .scan n false i.1 i.2 []
  move := blendStep
  stop := blended
  out
    | .halt z => z
    | _ => []

theorem blend_back (b : Bool) (x z : Word) :
    First blendStep blended (.back b x z) (x.length+1)
      (.halt (if b then z else x.reverse ++ z)) := by
  induction x generalizing z with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,ite_self]
    exact First.next rfl (show First blendStep blended (.halt z) 0 (.halt z) from ⟨rfl,rfl,by simp⟩)
  | cons a x ih =>
    cases b
    · rw [List.reverse_cons,List.append_assoc]
      exact First.next rfl (ih (a::z))
    · exact First.next rfl (ih z)

def low (x : Word) := x.headD false

theorem split_value (x : Word) :
    (valueLE x : ℤ) = (low x).toNat + 2*(valueLE x.tail : ℤ) := by
  cases x with
  | nil => rfl
  | cons a x => cases a <;> simp [valueLE,low,List.headD]

theorem blend_scan (n c : Bool) (x y r : Word) :
    let k := max x.length y.length
    ∃ (b : Bool) (z : Word), z.length = k ∧
      (valueLE z : ℤ) + 2^k * (Series.sign n * (b.toNat:ℤ)) =
        (valueLE x : ℤ) + Series.sign n * ((valueLE y : ℤ)+c.toNat) ∧
      First blendStep blended (.scan n c x y r) (k+(r.length+k)+3)
        (.halt (if n && b then [] else r.reverse ++ z ++ [b])) := by
  dsimp only
  generalize hk : max x.length y.length = k
  induction k generalizing x y c r with
  | zero =>
    have hx := List.length_eq_zero_iff.mp (show x.length = 0 by omega)
    have hy := List.length_eq_zero_iff.mp (show y.length = 0 by omega)
    subst x y
    refine ⟨c,[],rfl,by simp [valueLE],?_⟩
    have h := blend_back (n && c) (c::r) []
    simp only [List.length_cons,List.reverse_cons,List.append_nil] at h
    simp only [List.append_nil,Nat.zero_add,Nat.add_zero]
    exact First.next rfl h
  | succ k ih =>
    have ht : max x.tail.length y.tail.length = k := by
      rw [List.length_tail,List.length_tail]
      omega
    let e := Series.bit (low x) (low y) c
    obtain ⟨b,z,hz,he,h⟩ := ih (Series.carry n (low x) (low y) c) x.tail y.tail (e::r) ht
    refine ⟨b,e::z,by rw [List.length_cons,hz],?_,?_⟩
    · rw [split_value (e::z),split_value x,split_value y,pow_succ]
      change (e.toNat:ℤ) + 2*valueLE z + _ = _
      unfold e
      linear_combination 2*he + Series.carry_law n (low x) (low y) c
    · rw [List.length_cons,List.reverse_cons,List.append_assoc r.reverse [e] z] at h
      rw [show k+1+(r.length+(k+1))+3 = k+(r.length+1+k)+3+1 by omega]
      apply First.next rfl
      cases x <;> cases y
      · simp at hk
      all_goals exact h

theorem append_high (x : Word) (a : Bool) :
    valueLE (x++[a]) = valueLE x + 2^x.length * a.toNat := by
  induction x with
  | nil => cases a <;> rfl
  | cons b x ih =>
    cases b <;> simp [valueLE,ih,pow_succ] <;> ring

theorem word_lt (x : Word) : valueLE x < 2^x.length := by
  rw [← Native.value_num]
  exact NoPECoefficientDivisionWriteback.num_lt x

theorem blend_runs (n : Bool) (x y : Word) :
    ∃ (t : ℕ) (z : Word), t ≤ 2*(x.length+y.length)+3 ∧
      (blend n).Runs (x,y) t z ∧ z.length ≤ x.length+y.length+1 ∧
      valueLE z = if n then valueLE x - valueLE y else valueLE x + valueLE y := by
  obtain ⟨b,z,hz,he,h⟩ := blend_scan n false x y []
  simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add] at h
  refine ⟨_,_,by omega,⟨_,h,rfl⟩,?_,?_⟩
  · change (if n && b then ([]:Word) else z++[b]).length ≤ _
    split <;> simp only [List.length_nil,List.length_append,List.length_singleton] <;> omega
  · have ht := word_lt z
    rw [hz] at ht
    change valueLE (if n && b then [] else z++[b]) = _
    have hp : (2:ℤ)^max x.length y.length = ((2^max x.length y.length : ℕ) : ℤ) := by norm_cast
    cases n <;> cases b <;> simp [Series.sign,append_high,hz,show valueLE [] = 0 from rfl] at he ⊢
    all_goals try rw [hp] at he
    all_goals omega

def reverseWord : Box Word Word where
  St := Blend
  init x := .back false x []
  move := blendStep
  stop := blended
  out
    | .halt z => z
    | _ => []

theorem reversed (x : Word) : reverseWord.Runs x (x.length+1) x.reverse := by
  have h := blend_back false x []
  rw [List.append_nil] at h
  exact ⟨_,h,rfl⟩

def rawMul : Box (Word × Word) Word where
  St := Floor.Mul.State
  init v := Floor.Mul.enter (NoPECoefficientMultiplyOuter.outer false false [] v.2 v.1)
  move := Floor.mulNext
  stop s := s.l.isNone
  out s := s.stk .out

def times := ((reverseWord.left Word).chain rawMul).chain reverseWord

theorem times_runs (x y : Word) :
    let a := y.length+2*x.length
    ∃ (t : ℕ) (z : Word), t ≤ x.length*(3*a+8)+1+(2*a+2)+a+x.length+5 ∧
      times.Runs (x,y) t z ∧ z.length ≤ a ∧ valueLE z = valueLE x * valueLE y := by
  let w := Floor.product x.reverse y
  have h : rawMul.Runs (x.reverse,y) (Floor.Mul.clockTotal x.reverse y) w :=
    ⟨_,Floor.mul_first x.reverse y,rfl⟩
  have g := (((reversed x).left y).chain h).chain (reversed w)
  obtain ⟨_,_,he,_,_,hl,ht⟩ := Floor.Mul.multiply_canonical x.reverse y
  have hd := (NoPECoefficientMultiplyOuter.multiply x.reverse y).2.2.2.1
  change w.length + _ = _ at hl
  change num w.reverse = _ at he
  rw [List.length_reverse] at ht hd
  rw [Native.value_num,Native.value_num,Native.value_num,List.reverse_reverse] at he
  dsimp only
  exact ⟨_,_,by omega,g,by rw [List.length_reverse]; omega,he⟩

namespace TapeDiv
open NoPECoefficientDivisionTM2Prep (primitiveCount Stmt bounded_code)
open Floor
open Turing

theorem step_height (q : Stmt) (v : NoPECoefficientDivisionTM2Cursor.Reg)
    (s : ∀ i, List (Div.A i)) (i : Div.Port) :
    ((TM2.stepAux q v s).stk i).length ≤ (s i).length + primitiveCount q := by
  induction q generalizing v s with
  | push j f q ih =>
    rw [TM2.stepAux,primitiveCount]
    apply (ih _ _).trans
    by_cases h : i = j
    · subst j; rw [Function.update_self,List.length_cons]; omega
    · rw [Function.update_of_ne h]; omega
  | pop j f q ih =>
    rw [TM2.stepAux,primitiveCount]
    apply (ih _ _).trans
    by_cases h : i = j
    · subst j; rw [Function.update_self,List.length_tail]; omega
    · rw [Function.update_of_ne h]; omega
  | peek j f q ih =>
    rw [TM2.stepAux,primitiveCount]
    exact (ih _ _).trans (by omega)
  | load f q ih =>
    rw [TM2.stepAux,primitiveCount]
    exact (ih _ _).trans (by omega)
  | branch f r t hr ht =>
    rw [TM2.stepAux,primitiveCount]
    have := hr v s
    have := ht v s
    cases f v <;> simp only [cond_true,cond_false] <;> omega
  | goto | halt => simp [TM2.stepAux,primitiveCount]

theorem height {s u : Div.Cfg} {t : ℕ} (h : Div.runs t s = some u) (i : Div.Port) :
    (u.stk i).length ≤ (s.stk i).length + 6*t := by
  induction t generalizing s with
  | zero =>
    have h₀ : s = u := Option.some.inj h
    rw [h₀]; exact Nat.le_add_right _ _
  | succ t ih =>
    cases s with
    | mk l v a =>
      cases l with
      | none => simp [Div.runs] at h
      | some l =>
        simp only [Div.runs,TM2.step,Option.bind_some] at h
        have hh : Div.runs t (TM2.stepAux (Div.code l) v a) = some u := h
        change (u.stk i).length ≤ (a i).length + _
        have h₁ := ih hh
        have h₂ := step_height (Div.code l) v a i
        have h₃ := bounded_code l
        omega

def Empty (d : Div.Cfg) : Bool :=
  (d.stk .rl).isEmpty && (d.stk .rr).isEmpty &&
  (d.stk .il).isEmpty && (d.stk .ir).isEmpty &&
  (d.stk .ql).isEmpty && (d.stk .qr).isEmpty

def drain (d : Div.Cfg) : Div.Cfg :=
  {d with stk := divPorts (d.stk .rl).tail (d.stk .rr).tail (d.stk .il).tail (d.stk .ir).tail (d.stk .ql).tail (d.stk .qr).tail}

theorem drained (d : Div.Cfg) (r : ℕ) (h : ∀ i, (d.stk i).length ≤ r) :
    ∃ (t : ℕ) (a : Div.Cfg), t ≤ r ∧ First drain Empty d t a ∧ ∀ i, a.stk i = [] := by
  induction r generalizing d with
  | zero =>
    have he : ∀ i, d.stk i = [] := fun i => List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h i))
    exact ⟨0,d,le_rfl,⟨rfl,by simp [Empty,he],by simp⟩,he⟩
  | succ r ih =>
    cases e : Empty d with
    | true =>
      refine ⟨0,d,Nat.zero_le _,⟨rfl,e,by simp⟩,?_⟩
      simp only [Empty,Bool.and_eq_true,List.isEmpty_iff] at e
      intro i
      cases i <;> tauto
    | false =>
      have hb (i : Div.Port) : ((drain d).stk i).length ≤ r := by
        have hh : (drain d).stk i = (d.stk i).tail := by cases i <;> rfl
        rw [hh,List.length_tail]
        have := h i
        omega
      obtain ⟨t,a,ht,ha,he⟩ := ih (drain d) hb
      exact ⟨t+1,a,Nat.succ_le_succ ht,First.next e ha,he⟩

def signed (up : Bool) : ℤ := if up then -1 else 1

def init (up : Bool) (x y : Word) := Floor.beginOp [true] x up false y []

def value (up : Bool) (x y : ℕ) := ((signed up * (x:ℤ)).fdiv (y:ℤ)).natAbs

theorem computed (up : Bool) (x y : Word) (hy : 0 < valueLE y) :
    let t := Floor.time [true] x y []
    ∃ (d : Div.Cfg) (q : Word), First Floor.tick Floor.done (init up x y) t (.div d) ∧
      d.stk .qr = q.map Sym.digit ∧ valueLE q = value up (valueLE x) (valueLE y) ∧
      ∀ i, (d.stk i).length ≤ x.length+2+y.length+6*t := by
  let w := Floor.product [true] x
  let a := signed up * (valueLE x : ℤ)
  let b := (valueLE y : ℤ)
  have hb : 0 < b := by unfold b; exact_mod_cast hy
  have hv : num w.reverse = a.natAbs := by
    rw [show num w.reverse = num [true].reverse * num x from
      (Mul.multiply_canonical [true] x).2.2.1,Native.value_num x]
    rw [show num [true].reverse = 1 from rfl]
    cases up <;> simp [a,signed]
  have hden : num (Floor.denominator y []).reverse = b.natAbs := by simp [shift_value,b]
  have hz : w = [] ↔ a = 0 := by
    rw [← Int.natAbs_eq_zero,← hv]
    have hm := Mul.multiply_canonical [true] x
    exact hm.2.2.2.2.1.trans (iff_of_eq (congrArg (· = 0) hm.2.2.1.symm))
  obtain ⟨d,q,neg,hr,he,hl,hq,_,_,_,hdec⟩ :=
    Div.native_prepared w (Floor.denominator y []) a b hb.ne' hv hden hz.mpr
  have hdiv := Floor.div_first _ _ _ he hr hl
  rw [show decide (b < 0) = false by simp [not_lt_of_ge hb.le]] at hdiv
  have sign : (xor up false && !w.isEmpty) = decide (a < 0) := by
    by_cases ha : a = 0
    · simp [hz.mpr ha,ha]
    have hw : w ≠ [] := mt hz.mp ha
    have hn : valueLE x ≠ 0 := by intro e; apply ha; simp [a,e]
    have hw' : w.isEmpty = false := by simpa using hw
    cases up <;> simp [hw',a,signed,show 0 < valueLE x by omega]
  refine ⟨d,q,?_,hq,?_,?_⟩
  · let args : Args := ⟨xor up false,y,[]⟩
    refine (mul_first [true] x).bind (Core.mul args) (fun s hs' => by simp [Floor.tick,hs'])
      (fun _ _ => rfl) (First.next rfl ?_)
    change First Floor.tick Floor.done (.rev ⟨xor up false && !w.isEmpty,y,[]⟩ w [])
      (2*w.length+0+y.length+4+Div.prepClock w (Floor.denominator y [])) (.div d)
    rw [sign]
    exact Floor.transport _ _ _ _ hdiv
  · change valueLE q = (a.fdiv b).natAbs
    rw [← hdec,NoPECoefficientDivisionWriteback.decode,Native.value_num]
    split <;> simp
  · intro i
    have hw : w.length ≤ x.length+2 := by
      have hm := (Mul.multiply_canonical [true] x).2.2.2.2.2.1
      have hd := (NoPECoefficientMultiplyOuter.multiply [true] x).2.2.2.1
      change w.length + _ = _ at hm
      rw [List.length_singleton] at hd
      omega
    have hu := height hr i
    have hi : ((Div.boot w (Floor.denominator y []) (decide (a<0)) (decide (b<0))).stk i).length ≤
        x.length+2+y.length := by
      cases i <;> simp [Div.boot,NoPECoefficientDivisionTM2Prep.ports,Floor.denominator]; omega
    apply hu.trans
    exact Nat.add_le_add hi (Nat.mul_le_mul_left _ (by simp only [Floor.time,← show w = Floor.product [true] x from rfl]; omega))

theorem magnitude (up : Bool) (x y : ℕ) (hy : 0 < y) :
    value up x y ≤ x := by
  have hb : 0 < (y:ℤ) := by exact_mod_cast hy
  have hm : (x:ℤ) ≤ x*(y:ℤ) := by nlinarith
  let z := signed up * (x:ℤ)
  have hz : -(x:ℤ) ≤ z ∧ z ≤ x := by cases up <;> simp [z,signed]
  have hl : -(x:ℤ) ≤ z / y := (Int.le_ediv_iff_mul_le hb).mpr (by rw [neg_mul]; omega)
  have hu : z / y < (x:ℤ)+1 := (Int.ediv_lt_iff_lt_mul hb).mpr (by rw [add_mul,one_mul]; omega)
  unfold value
  rw [Int.fdiv_eq_ediv_of_nonneg _ hb.le]
  change (z / y).natAbs ≤ x
  omega

/-- A fixed-width output lane is seeded with as many zeros as there
were numerator digits. The signed quotient is copied at that width
before draining each of the six actual divider stacks. -/
inductive Lane where
  | run (x : Word) (u : Floor.Core)
  | zeros (d : Div.Cfg) (x z : Word)
  | copy (d : Div.Cfg) (g : Series.Adjust)
  | wipe (z : Word) (d : Div.Cfg)
  | halt (z : Word)

def tickLane : Lane → Lane
  | .run x s =>
    if Floor.done s then
      match s with
      | .div d => .zeros d x []
      | _ => .run x s
    else .run x (Floor.tick s)
  | .zeros d (_::t) z => .zeros d t (false::z)
  | .zeros d [] z => .copy d (.scan false false z (d.stk .qr) [])
  | .copy d (.halt _ z) => .wipe z d
  | .copy d u => .copy d (Series.adjust u)
  | .wipe z d => if Empty d then .halt z else .wipe z (drain d)
  | .halt z => .halt z

def finished : Lane → Bool
  | .halt _ => true
  | _ => false

def quotient (up : Bool) : Box (Word × Word) Word where
  St := Lane
  init v := .run v.1 (init up v.1 v.2)
  move := tickLane
  stop := finished
  out
    | .halt z => z
    | _ => []

theorem seed_lane (d : Div.Cfg) (x z : Word) {s : Lane} {t : ℕ}
    (h : First tickLane finished (.zeros d [] (List.replicate x.length false ++ z)) t s) :
    First tickLane finished (.zeros d x z) (t+x.length) s := by
  induction x generalizing z with
  | nil => simpa using h
  | cons b x ih =>
    rw [List.length_cons,List.replicate_succ',List.append_assoc] at h
    exact First.next rfl (ih (false::z) h)

theorem quotient_runs (up : Bool) (x y : Word) (hy : 0 < valueLE y) :
    ∃ (t : ℕ) (z : Word), t ≤ 7*Floor.time [true] x y [] + 4*x.length+y.length+10 ∧
      (quotient up).Runs (x,y) t z ∧ z.length = x.length ∧
      valueLE z = value up (valueLE x) (valueLE y) := by
  obtain ⟨d,q,h,hq,hv,hi⟩ := computed up x y hy
  let v := List.replicate x.length false
  have vl : v.length = x.length := List.length_replicate ..
  have hz (n : ℕ) : valueLE (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,valueLE,ih]
  have he : NoPECoefficientDivisionWriteback.decode false q = (valueLE q : ℤ) := by
    simp [NoPECoefficientDivisionWriteback.decode,Native.value_num]
  have h0 : valueLE v = 0 := hz _
  have hlt : valueLE q < 2^x.length := (hv.le.trans (magnitude up _ _ hy)).trans_lt (word_lt _)
  obtain ⟨z,c,hz',l,ev⟩ := Series.add_first v q false (by
    dsimp only; rw [he,h0,Nat.cast_zero,zero_add,vl]
    exact ⟨by positivity,by exact_mod_cast hlt⟩)
  rw [he,h0,Nat.cast_zero,zero_add,hv] at ev
  obtain ⟨u,a,hu,ha,_⟩ := drained d _ hi
  have endL : First tickLane finished (.wipe z a) 1 (.halt z) := by
    apply First.next rfl
    rw [tickLane,if_pos ha.2.1]
    exact ⟨rfl,rfl,by simp⟩
  have wipe := ha.bind (Lane.wipe z) (fun s hs => by simp [tickLane,hs])
    (fun _ _ => rfl) endL
  have copy := hz'.bind (Lane.copy d) (fun s hs => by cases s <;> first | rfl | contradiction)
    (fun _ _ => rfl) (First.next rfl wipe)
  rw [← hq] at copy
  have initL : First tickLane finished (.zeros d [] (List.replicate x.length false ++ []))
      (Series.addTime v + (u+1+1)+1) (.halt z) := by
    rw [List.append_nil]; exact First.next rfl copy
  have fill := seed_lane d x [] initL
  have head : First tickLane finished (.run x (.div d))
      (Series.addTime v + (u+1+1)+1+x.length+1) (.halt z) := by
    apply First.next rfl
    rw [tickLane,if_pos h.2.1]
    exact fill
  have run := h.bind (Lane.run x) (fun s hs => by simp [tickLane,hs]) (fun _ _ => rfl) head
  exact ⟨_,z,by unfold Series.addTime; omega,⟨_,run,rfl⟩,l.trans vl,by exact_mod_cast ev⟩

end TapeDiv

namespace Gate
theorem gate_cost (x y : Word) :
    let k := x.length+y.length+1
    7*Floor.time [true] x y [] + 4*x.length+y.length+10 ≤ 1000*k^2 := by
  have ht := Floor.time_bound [true] x y []
  simp only [List.length_singleton,List.length_nil,Nat.add_zero,Nat.one_mul] at ht
  dsimp only
  nlinarith

end Gate

/-! Digit-pair integer square root. The running remainder e satisfies
P=m²+e with e≤2m for the prefix P consumed so far. A trial subtracts
4m+1 from 4e+d. An empty output is the borrow flag; a successful
subtraction always returns its high zero, even on exact squares. -/
namespace Square
abbrev Digits := List (Bool × Bool)

def digit (d : Bool × Bool) := d.1.toNat + 2*d.2.toNat

def prefixVal (a : ℕ) (ds : Digits) := ds.foldl (fun p d => 4*p + digit d) a

def next (d : Bool × Bool) (e : Word) := d.1::d.2::e
def test (m : Word) := true::false::m

inductive PC where
  | collect (bits : Word) (s : Digits)
  | read (s : Digits) (m e : Word)
  | trial (s : Digits) (m d : Word) (u : Blend)
  | wipe (m e : Word)
  | halt (m : Word)

def step : PC → PC
  | .collect (l::h::w) s => .collect w ((l,h)::s)
  | .collect [l] s => .collect [] ((l,false)::s)
  | .collect [] s => .read s [] []
  | .read (d::s) m e => .trial s m (next d e) (.scan true false (next d e) (test m) [])
  | .read [] m e => .wipe m e
  | .trial s m d (.halt []) => .read s (false::m) d
  | .trial s m _ (.halt (a::x)) => .read s (true::m) (a::x)
  | .trial s m d u => .trial s m d (blendStep u)
  | .wipe m (_::e) => .wipe m e
  | .wipe m [] => .halt m
  | .halt m => .halt m

def done : PC → Bool
  | .halt _ => true
  | _ => false

def machine : Box Word Word where
  St := PC
  init w := .collect w []
  move := step
  stop := done
  out
    | .halt x => x
    | _ => []

def Holds (p : ℕ) (m e : Word) :=
  p = valueLE m ^ 2 + valueLE e ∧ valueLE e ≤ 2*valueLE m

theorem bits (d : Bool × Bool) (e m : Word) :
    valueLE (next d e) = 4*valueLE e + digit d ∧
    valueLE (test m) = 4*valueLE m+1 ∧ digit d ≤ 3 := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> simp [next,test,valueLE,digit] <;> omega

theorem trial {p : ℕ} (m e : Word) (d : Bool × Bool) (hp : Holds p m e) :
    let x := next d e
    let y := test m
    let k := max x.length y.length
    ∃ (b : Bool) (v z : Word),
      First blendStep blended (.scan true false x y []) (k+k+3) (.halt v) ∧
      (if v.isEmpty then (false,x) else (true,v)) = (b,z) ∧ z.length ≤ k+1 ∧
      Holds (4*p+digit d) (b::m) z := by
  let x := next d e
  let y := test m
  let k := max x.length y.length
  obtain ⟨b,z,hl,he,hr⟩ := blend_scan true false x y []
  obtain ⟨h₁,h₂,h₃⟩ := bits d e m
  change valueLE x = _ at h₁
  change valueLE y = _ at h₂
  obtain ⟨hp,hm⟩ := hp
  dsimp only [List.length_nil,List.reverse_nil] at hr
  simp only [Nat.zero_add,List.nil_append] at hr
  have hx : x.length ≤ k := le_max_left _ _
  have hz : (valueLE z:ℤ) < 2^k := by
    have hu : valueLE z < 2^k := by rw [show k = z.length from hl.symm]; exact word_lt z
    exact_mod_cast hu
  cases b
  · refine ⟨true,_,z++[false],hr,?_,?_,?_⟩
    · simp
    · rw [List.length_append,hl]; exact le_rfl
    · simp [Series.sign] at he
      simp only [Holds,append_high,Bool.toNat_false,mul_zero,Nat.add_zero,valueLE]
      simp
      constructor <;> nlinarith
  · refine ⟨false,_,x,hr,rfl,hx.trans (Nat.le_succ _),?_⟩
    simp [Series.sign] at he
    have hv : valueLE x < valueLE y := by unfold k at hz; omega
    simp [Holds,valueLE]
    constructor <;> nlinarith

def HoldsRoot (q m : ℕ) := m^2 ≤ q ∧ q < (m+1)^2

theorem clear (m e : Word) : First step done (.wipe m e) (e.length+1) (.halt m) := by
  induction e with
  | nil => exact First.next rfl (show First step done (.halt m) 0 (.halt m) from ⟨rfl,rfl,by simp⟩)
  | cons _ _ ih => exact First.next rfl ih

theorem read_run (ds : Digits) (m e : Word) (p b : ℕ) (hp : Holds p m e)
    (h : max m.length e.length + 3*ds.length ≤ b) :
    ∃ (t : ℕ) (z : Word),
      t ≤ ds.length*(2*b+5)+b+2 ∧ First step done (.read ds m e) t (.halt z) ∧
      z.length = m.length+ds.length ∧ HoldsRoot (prefixVal p ds) (valueLE z) := by
  induction ds generalizing m e p with
  | nil =>
    obtain ⟨h₁,h₂⟩ := hp
    refine ⟨_,m,?_,First.next rfl (clear m e),rfl,?_⟩
    · rw [List.length_nil,Nat.zero_mul]; omega
    · change valueLE m ^ 2 ≤ p ∧ p < (valueLE m+1)^2
      constructor <;> nlinarith
  | cons d ds ih =>
    rw [List.length_cons] at h
    let x := next d e
    let y := test m
    let k := max x.length y.length
    obtain ⟨a,v,u,hv,ha,hu,hh⟩ := trial m e d hp
    have hk : k = max m.length e.length + 2 := by
      simp only [k,x,y,next,test,List.length_cons]
      omega
    change u.length ≤ k+1 at hu
    have h' : max (a::m).length u.length + 3*ds.length ≤ b := by rw [List.length_cons]; omega
    obtain ⟨t,z,ht,hz,hl,hr⟩ := ih (a::m) u (4*p+digit d) hh h'
    have last : First step done (.trial ds m x (.halt v)) (t+1) (.halt z) := by
      apply First.next rfl
      cases v with
      | nil =>
        change (false,x) = (a,u) at ha
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
        exact hz
      | cons l w =>
        change (true,l::w) = (a,u) at ha
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
        exact hz
    have h₀ := hv.bind (PC.trial ds m x)
      (fun q hq => by cases q <;> first | rfl | contradiction)
      (fun _ _ => rfl) last
    change First step done _ (k+k+3+(t+1)) _ at h₀
    exact ⟨_,z,by rw [List.length_cons,Nat.succ_mul]; omega,First.next rfl h₀,
      by rw [List.length_cons] at hl; rw [List.length_cons]; omega,hr⟩

theorem collect_run (x : Word) (ds : Digits) :
    ∃ (t : ℕ) (z : Word), t ≤
        (x.length+1)+((x.length+ds.length)*(2*(3*(x.length+ds.length))+5)+3*(x.length+ds.length)+2) ∧
      First step done (.collect x ds) t (.halt z) ∧
      z.length ≤ x.length+ds.length ∧ HoldsRoot (prefixVal (valueLE x) ds) (valueLE z) := by
  match x with
  | [] =>
    obtain ⟨t,z,ht,hz,hl,he⟩ := read_run ds [] [] 0 (3*ds.length)
      ⟨rfl,le_rfl⟩ (by simp)
    exact ⟨_,z,by simp only [List.length_nil,zero_add]; omega,First.next rfl hz,hl.le,he⟩
  | [l] =>
    obtain ⟨t,z,ht,hz,hl,he⟩ := collect_run [] ((l,false)::ds)
    have e : prefixVal (valueLE [l]) ds = prefixVal (valueLE []) ((l,false)::ds) := by
      cases l <;> rfl
    rw [e]
    simp only [List.length_cons,List.length_nil,zero_add] at ht hl
    simp only [List.length_singleton,add_comm 1 ds.length]
    exact ⟨_,z,by omega,First.next rfl hz,hl,he⟩
  | l::h::x =>
    obtain ⟨t,z,ht,hz,hl,he⟩ := collect_run x ((l,h)::ds)
    have e : prefixVal (valueLE (l::h::x)) ds = prefixVal (valueLE x) ((l,h)::ds) := by
      rw [show valueLE (l::h::x) = _ from (bits (l,h) x []).1]
      rfl
    rw [e]
    simp only [List.length_cons] at ht hl ⊢
    refine ⟨_,z,?_,First.next rfl hz,by omega,he⟩
    nlinarith
termination_by x.length

theorem runs (x : Word) :
    ∃ (t : ℕ) (z : Word), t ≤ 16*(x.length+1)^2 ∧ machine.Runs x t z ∧
      z.length ≤ x.length ∧ HoldsRoot (valueLE x) (valueLE z) := by
  obtain ⟨t,z,ht,hz,hl,he⟩ := collect_run x []
  simp only [List.length_nil,Nat.add_zero] at ht hl
  exact ⟨t,z,by nlinarith,⟨_,hz,rfl⟩,hl,he⟩

def root := (TapeDiv.quotient false).chain machine

theorem root_runs (x y : Word) (hy : 0 < valueLE y) :
    ∃ (t : ℕ) (z : Word), t ≤ 1020*(x.length+y.length+1)^2 ∧
      root.Runs (x,y) t z ∧ z.length ≤ x.length ∧
      HoldsRoot (valueLE x / valueLE y) (valueLE z) := by
  obtain ⟨u,q,hu,hq,hl,hv⟩ := TapeDiv.quotient_runs false x y hy
  obtain ⟨t,z,ht,hz,hzl,hze⟩ := runs q
  have ha := hu.trans (Gate.gate_cost x y)
  have e : valueLE q = valueLE x / valueLE y := by
    rw [hv]
    simp [TapeDiv.value,TapeDiv.signed,Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _),
      ← Int.natCast_ediv]
  rw [e] at hze
  rw [hl] at ht
  exact ⟨_,_,by nlinarith,hq.chain hz,hzl.trans hl.le,hze⟩

theorem index_eq {A B m : ℕ} (hB : 0 < B) (h : HoldsRoot (A/B) m) :
    m = DyadicSqrtEnclosure.rootIndex A B 0 := by
  have hf (i : ℕ) : i ≤ DyadicSqrtEnclosure.rootIndex A B 0 ↔ i^2 ≤ A/B := by
    rw [DyadicSqrtEnclosure.rootIndex_greatest A hB, pow_zero,one_mul,
      Nat.le_div_iff_mul_le hB,Nat.mul_comm B]
  apply le_antisymm ((hf m).mpr h.1)
  by_contra! he
  exact (not_le.mpr h.2) ((hf (m+1)).mp he)

theorem scaled {A B : ℕ} (hB : 0 < B) (r : ℕ) :
    DyadicSqrtEnclosure.rootIndex (4^r*A) B 0 = DyadicSqrtEnclosure.rootIndex A B r := by
  have hf (i : ℕ) : i ≤ DyadicSqrtEnclosure.rootIndex (4^r*A) B 0 ↔
      i ≤ DyadicSqrtEnclosure.rootIndex A B r := by
    rw [DyadicSqrtEnclosure.rootIndex_greatest _ hB,
      DyadicSqrtEnclosure.rootIndex_greatest A hB,pow_zero,one_mul]
  exact le_antisymm ((hf _).mp le_rfl) ((hf _).mpr le_rfl)

end Square

/-! Fixed expression trees are wiring diagrams. Every internal gate
executes its operands and dispatches the actual words to a bit machine.
Size bounds and mathematical interpretations are used only in proofs. -/

inductive Gate where
  | plus | minus | product | divide (up : Bool) | root

namespace Gate
def apply : Gate → Box (Word × Word) Word
  | .plus => blend false
  | .minus => blend true
  | .product => times
  | .divide u => TapeDiv.quotient u
  | .root => Square.root

def meaning (o : Gate) (x y : ℕ) : ℕ :=
  match o with
  | .plus => x + y
  | .minus => x - y
  | .product => x*y
  | .divide u => TapeDiv.value u x y
  | .root => DyadicSqrtEnclosure.rootIndex x y 0

def valid : Gate → ℕ → Prop
  | .divide _, y | .root, y => 0 < y
  | _, _ => True

theorem runs (o : Gate) (x y : Word) (h : o.valid (valueLE y)) :
    let k := x.length+y.length+1
    ∃ (t : ℕ) (z : Word), t ≤ 1020*k^2 ∧ o.apply.Runs (x,y) t z ∧
      z.length ≤ 2*k ∧ valueLE z = o.meaning (valueLE x) (valueLE y) := by
  dsimp only
  cases o with
  | plus =>
    obtain ⟨t,z,ht,hz,hl,hv⟩ := blend_runs false x y
    exact ⟨t,z,by nlinarith,hz,by omega,hv⟩
  | minus =>
    obtain ⟨t,z,ht,hz,hl,hv⟩ := blend_runs true x y
    exact ⟨t,z,by nlinarith,hz,by omega,hv⟩
  | product =>
    obtain ⟨t,z,ht,hz,hl,hv⟩ := times_runs x y
    exact ⟨t,z,by nlinarith,hz,by omega,hv⟩
  | divide u =>
    obtain ⟨t,z,ht,hz,hl,hv⟩ := TapeDiv.quotient_runs u x y h
    exact ⟨t,z,(ht.trans (gate_cost x y)).trans (Nat.mul_le_mul_right _ (by decide)),hz,by omega,hv⟩
  | root =>
    obtain ⟨t,z,ht,hz,hl,hv⟩ := Square.root_runs x y h
    exact ⟨t,z,ht,hz,by omega,Square.index_eq h hv⟩

end Gate

/-- One mark per source bit, optionally skipping a fixed prefix. -/
inductive Pulse where
  | skip (u : List Unit) (x : Word)
  | grow (x z : Word)
  | halt (z : Word)

def pulseStep : Pulse → Pulse
  | .skip (_::m) x => .skip m x.tail
  | .skip [] x => .grow x [true]
  | .grow (_::xs) z => .grow xs (false::z)
  | .grow [] z => .halt z
  | .halt z => .halt z

def pulsed : Pulse → Bool
  | .halt _ => true
  | _ => false

def power (c : ℕ) : Box Word Word where
  St := Pulse
  init x := .skip (List.replicate c ()) x
  move := pulseStep
  stop := pulsed
  out
    | .halt z => z
    | _ => []

theorem pulse_first (x z : Word) :
    ∃ y : Word, First pulseStep pulsed (.grow x z) (x.length+1) (.halt y) ∧
      y.length = z.length+x.length ∧ valueLE y = 2^x.length*valueLE z := by
  induction x generalizing z with
  | nil =>
    exact ⟨z,First.next rfl (show First pulseStep pulsed (.halt z) 0 (.halt z)
      from ⟨rfl,rfl,by simp⟩),rfl,by simp⟩
  | cons b x ih =>
    obtain ⟨y,h,hl,hv⟩ := ih (false::z)
    rw [List.length_cons] at hl
    exact ⟨y,First.next rfl h,by rw [List.length_cons]; omega,by
      rw [hv,List.length_cons,pow_succ,valueLE]; simp; ring⟩

theorem power_runs (c : ℕ) (x : Word) :
    ∃ z : Word, (power c).Runs x (x.length-c+2+c) z ∧
      z.length = 1+(x.length-c) ∧ valueLE z = 2^(x.length-c) := by
  have h (k : ℕ) (v : Word) (s : Pulse) (u : ℕ)
      (g : First pulseStep pulsed (.grow (v.drop k) [true]) u s) :
      First pulseStep pulsed (.skip (List.replicate k ()) v) (u+1+k) s := by
    induction k generalizing v with
    | zero => exact First.next rfl g
    | succ k ih =>
      rw [List.replicate_succ]
      exact First.next rfl (ih v.tail (by
        rw [show v.tail.drop k = v.drop (k+1) by cases v <;> simp]; exact g))
  obtain ⟨z,hz,hl,hv⟩ := pulse_first (x.drop c) [true]
  rw [List.length_drop] at hz hl hv
  rw [show valueLE [true] = 1 from rfl,mul_one] at hv
  exact ⟨z,⟨_,h c x _ _ hz,rfl⟩,hl,hv⟩

inductive Expr (ι : Type) where
  | literal (x : Word)
  | read (i : ι)
  | unitAt (i : ι) (skip : ℕ)
  | gate (o : Gate) (e f : Expr ι)

namespace Expr
variable {ι : Type}

def program : Expr ι → Box (ι → Word) Word
  | .literal x => Box.port (fun _ => x)
  | .read i => Box.port (fun a => a i)
  | .unitAt i k => (power k).wire (fun a => a i) id
  | .gate o e f => (e.program.both f.program).chain o.apply

def eval (a : ι → Word) : Expr ι → ℕ
  | .literal x => valueLE x
  | .read i => valueLE (a i)
  | .unitAt i k => 2^((a i).length-k)
  | .gate o e f => o.meaning (e.eval a) (f.eval a)

def valid (a : ι → Word) : Expr ι → Prop
  | .gate o e f => e.valid a ∧ f.valid a ∧ o.valid (f.eval a)
  | _ => True

def size : Expr ι → ℕ
  | .literal x => x.length+1
  | .read _ => 1
  | .unitAt _ k => k+2
  | .gate _ e f => 2*(e.size+f.size+1)

theorem gate_bound {t u v i j R S : ℕ}
    (ht : t ≤ 1020*i^2) (hu : u ≤ 1020*j^2) (hv : v ≤ 1020*(R+S+1)^2)
    (hi : R ≤ i) (hj : S ≤ j) :
    t+(u+1)+(v+1) ≤ 1020*(2*(i+j+1))^2 := by
  have he := Nat.pow_le_pow_left (by omega : R+S+1 ≤ i+j+1) 2
  nlinarith

theorem compiled (a : ι → Word) (b : ℕ) (hb : 0 < b) (hl : ∀ i, (a i).length ≤ b)
    (e : Expr ι) (h : e.valid a) :
    ∃ (t : ℕ) (z : Word), t ≤ 1020*(e.size*b)^2 ∧ e.program.Runs a t z ∧
      z.length ≤ e.size*b ∧ valueLE z = e.eval a := by
  induction e with
  | literal x =>
    exact ⟨0,x,Nat.zero_le _,Box.wire_only _ _,(Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hb),rfl⟩
  | read i =>
    exact ⟨0,a i,Nat.zero_le _,Box.wire_only _ _,by simpa only [size,one_mul] using hl i,rfl⟩
  | unitAt i k =>
    obtain ⟨z,hz,hr,he⟩ := power_runs k (a i)
    refine ⟨_,z,?_,Box.Runs.wire (x := a) (fun a => a i) id hz,?_,he⟩
    · have hm : b ≤ (k+2)*b := Nat.le_mul_of_pos_left _ (by omega)
      have hk : k+2 ≤ (k+2)*b := Nat.le_mul_of_pos_right _ hb
      have hh : (k+2)*b ≤ ((k+2)*b)^2 := Nat.le_self_pow (by decide) _
      rw [size]; have := hl i; omega
    · rw [size,hr,Nat.add_mul]
      have := hl i
      omega
  | gate o e f ih jh =>
    obtain ⟨h₁,h₂,ho⟩ := h
    obtain ⟨t,x,ht,hx,hxl,hxv⟩ := ih h₁
    obtain ⟨u,y,hu,hy,hyl,hyv⟩ := jh h₂
    rw [← hyv] at ho
    obtain ⟨v,z,hv,hz,hzl,hzv⟩ := o.runs x y ho
    have he : 2*(e.size*b+f.size*b+1) ≤ (gate o e f).size*b := by
      rw [size,Nat.mul_assoc,Nat.add_mul,Nat.add_mul,one_mul]
      omega
    exact ⟨_,z,(gate_bound ht hu hv hxl hyl).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)),
      (hx.both hy).chain hz,by omega,by rw [hzv,hxv,hyv,eval]⟩

def plus (e f : Expr ι) := gate .plus e f
def minus (e f : Expr ι) := gate .minus e f
def times (e f : Expr ι) := gate .product e f
def div (u : Bool) (e f : Expr ι) := gate (.divide u) e f
def low (e f : Expr ι) := e.minus (e.minus f)
def high (e f : Expr ι) := e.plus (f.minus e)

theorem low_eval (a : ι → Word) (e f : Expr ι) :
    (low e f).eval a = min (e.eval a) (f.eval a) := by
  simp only [low,minus,eval,Gate.meaning]
  omega

theorem high_eval (a : ι → Word) (e f : Expr ι) :
    (high e f).eval a = max (e.eval a) (f.eval a) := by
  simp only [high,minus,plus,eval,Gate.meaning]
  omega

end Expr

/-! ## Both endpoints of the D.3 position fingerprint -/
namespace Pair
open DyadicFingerprintEvaluation (DyadicInterval)

inductive Slot where
  | row | lower | upper
abbrev Data := Slot → Word
abbrev Term := Expr Slot

def input (j x y : Word) : Data
  | .row => j
  | .lower => x
  | .upper => y

def index : Term := (Expr.read .row).plus (.literal [true])
def unit : Term := .unitAt .lower 3
def scale (key : Bool) : Term := .unitAt .lower (if key then 11 else 8)
def precision (key : Bool) (r : ℕ) := if key then r else r+3

def side (up : Bool) : Term := .read (if up then .upper else .lower)

def frac (key up : Bool) : Term :=
  let a := side up
  let num := (index.times (a.minus unit)).times (scale key)
  let den := (index.plus (.literal [true])).times ((index.times unit).plus a)
  Expr.div up num den

def scaled (key up : Bool) : Term := (frac key up).times (.literal [false,false,true])
def cap (key : Bool) := (scale key).low (scaled key true)

def program (key : Bool) := ((scaled key false).program).both (cap key).program

theorem scale_eq (j x y : Word) (key : Bool) (r : ℕ) (hl : x.length = r+8+3) :
    (scale key).eval (input j x y) = 2^(precision key r) := by
  cases key <;> simp [scale,precision,Expr.eval,input,hl]

theorem terms_valid (j x y : Word) (key up : Bool) :
    (scaled key up).valid (input j x y) ∧ (cap key).valid (input j x y) := by
  simp only [scaled,cap,scale,frac,index,side,unit,Expr.low,Expr.minus,Expr.plus,Expr.times,Expr.div,
    Expr.valid,Gate.valid,Expr.eval,Gate.meaning,input,show valueLE [true] = 1 from rfl,
    true_and,and_true]
  constructor <;> positivity

theorem scaled_eval (j x y : Word) (key up : Bool) (r : ℕ)
    (hl : x.length = r+8+3) :
    let m := valueLE j+1
    let P := 2^(r+8)
    let A := valueLE (if up then y else x)
    let t := precision key r
    (scaled key up).eval (input j x y) = 4 * TapeDiv.value up
      (Fingerprint.numerator m A P t) (Fingerprint.denominator m A P) := by
  simp only [scaled,frac,index,side,unit,Expr.minus,Expr.plus,Expr.times,Expr.div,
    Expr.eval,Gate.meaning,scale_eq j x y key r hl,show valueLE [true] = 1 from rfl,
    show valueLE [false,false,true] = 4 from rfl,Fingerprint.numerator,Fingerprint.denominator]
  rw [Nat.mul_comm _ 4]
  cases up <;> simp [input,hl]

theorem down_eq (m A P t : ℕ) :
    (TapeDiv.value false (Fingerprint.numerator m A P t) (Fingerprint.denominator m A P) : ℤ) =
      Fingerprint.down m A P t := by
  simp only [TapeDiv.value,TapeDiv.signed,Bool.false_eq_true,if_false,one_mul,Int.natCast_natAbs,
    Fingerprint.down,Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _)]
  exact abs_of_nonneg (Int.ediv_nonneg (by positivity) (by positivity))

theorem up_eq (m A P t : ℕ) (hd : 0 < Fingerprint.denominator m A P) :
    (TapeDiv.value true (Fingerprint.numerator m A P t) (Fingerprint.denominator m A P) : ℤ) =
      Fingerprint.up m A P t := by
  simp only [TapeDiv.value,TapeDiv.signed,if_true,neg_one_mul,Int.natCast_natAbs,
    Fingerprint.up,Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _)]
  have h : (0:ℤ) < Fingerprint.denominator m A P := by exact_mod_cast hd
  exact abs_of_nonpos (Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul h).mpr (by
    rw [zero_add,one_mul]; have hv := Int.natCast_nonneg (Fingerprint.numerator m A P t); omega)))

def decoded (key : Bool) (r : ℕ) (z : Word × Word) : DyadicInterval :=
  ⟨valueLE z.1,valueLE z.2,precision key r+2⟩

theorem decoded_eq (key : Bool) (j w x y : Word) {r : ℕ} {z : Word × Word}
    (hv : Series.interval w x y = lowerExp 1 0 r)
    (hl : x.length = r+8+3)
    (h₁ : valueLE z.1 = (scaled key false).eval (input j x y))
    (h₂ : valueLE z.2 = (cap key).eval (input j x y)) :
    decoded key r z =
      DyadicFingerprintEvaluation.evaluate (valueLE j+1) (Series.interval w x y) (precision key r) := by
  have hw : valueLE w = r+8 := congrArg DyadicInterval.bits hv
  have hd : 0 < Fingerprint.denominator (valueLE j+1) (valueLE y) (2^(r+8)) := by
    unfold Fingerprint.denominator; positivity
  rw [cap,Expr.low_eval,scale_eq _ _ _ _ _ hl,scaled_eval _ _ _ _ _ _ hl] at h₂
  rw [scaled_eval _ _ _ _ _ _ hl] at h₁
  rw [← Fingerprint.from_return hv,decoded,h₁,h₂]
  simp only [Fingerprint.fromWords,hw,if_true,Bool.false_eq_true,if_false,Nat.cast_min,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,down_eq,up_eq _ _ _ _ hd]
  have hh : 0 ≤ Fingerprint.down (valueLE j+1) (valueLE x) (2^(r+8)) (precision key r) := by
    rw [← down_eq]
    positivity
  rw [max_eq_right (mul_nonneg (by norm_num : (0:ℤ) ≤ 4) hh)]

def coefficient (key : Bool) := (scaled key false).size + (cap key).size + 1

theorem runs (key : Bool) (j w x y : Word) {r b : ℕ}
    (hv : Series.interval w x y = lowerExp 1 0 r)
    (hl : x.length = r+8+3) (hj : j.length ≤ b) (hx : x.length ≤ b) (hy : y.length ≤ b) :
    ∃ (t : ℕ) (z : Word × Word), t ≤ 1020*(coefficient key*b)^2 ∧
      (program key).Runs (input j x y) t z ∧
      z.1.length ≤ coefficient key*b ∧ z.2.length ≤ coefficient key*b ∧
      decoded key r z = DyadicFingerprintEvaluation.evaluate (valueLE j+1)
        (Series.interval w x y) (precision key r) := by
  have hb : 0 < b := by omega
  have hu : ∀ i, (input j x y i).length ≤ b := by
    intro i
    cases i <;> assumption
  obtain ⟨h₀,h₁⟩ := terms_valid j x y key false
  obtain ⟨s,u,hs,ha,lu,eu⟩ := Expr.compiled _ b hb hu _ h₀
  obtain ⟨t,v,ht,hc,lv,ev⟩ := Expr.compiled _ b hb hu _ h₁
  refine ⟨_,(u,v),?_,ha.both hc,?_,?_,decoded_eq key j w x y hv hl eu ev⟩
  · rw [coefficient,Nat.add_mul,Nat.add_mul,one_mul]
    nlinarith
  · rw [coefficient,Nat.add_mul,Nat.add_mul]
    exact lu.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · rw [coefficient,Nat.add_mul,Nat.add_mul]
    exact lv.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

/-- Same four pins all the way to the first *computed* fingerprint.
The saved row and the unconsumed scale and output tapes remain on
the caller side of this interface. -/
def inputs : Control → Data
  | .key _ _ j _ x y | .weight _ _ j _ x y => input j x y
  | _ => input [] [] []

def isKey : Control → Bool
  | .key .. => true
  | _ => false

abbrev Result := Control × Word × Word

def dispatch : Box Control Result where
  St := Sigma fun s : Control => (program (isKey s)).St
  init s := ⟨s,(program (isKey s)).init (inputs s)⟩
  move s := ⟨s.1,(program (isKey s.1)).move s.2⟩
  stop s := (program (isKey s.1)).stop s.2
  out s := (s.1,(program (isKey s.1)).out s.2)

theorem dispatch_runs {s : Control} {u : ℕ} {v : Word × Word}
    (h : (program (isKey s)).Runs (inputs s) u v) :
    dispatch.Runs s u (s,v) := by
  obtain ⟨z,hz,rfl⟩ := h
  have last : First dispatch.move dispatch.stop ⟨s,z⟩ 0 ⟨s,z⟩ := ⟨rfl,hz.2.1,by simp⟩
  exact ⟨⟨s,z⟩,hz.bind (fun a => (⟨s,a⟩ : dispatch.St)) (fun _ _ => rfl) (fun _ e => e) last,rfl⟩

def inlet (p : ℕ) (eps K : ℚ) : Box Bank Control :=
  ⟨Control,entry,native p eps K,pause,id⟩

def readFirst (p : ℕ) (eps K : ℚ) := (inlet p eps K).chain dispatch

def firstWidth (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  max n.bits.length (initialRate p eps K n+8+3)

theorem first_on_bank {a : Bank} {p m : ℕ} (eps K : ℚ) (h : Inputs a p (m+1)) :
    let n := m+1
    let key := decide (n ≠ 1)
    let r := initialRate p eps K n
    let b := firstWidth p eps K n
    ∃ (t u : ℕ) (j w x y : Word) (z : Word × Word),
      t ≤ initialBound p eps K n ∧ u ≤ 1020*(coefficient key*b)^2 ∧
      valueLE j = m ∧ Series.interval w x y = lowerExp 1 0 r ∧
      (readFirst p eps K).Runs a (t+(u+1)) (firstRequest p eps K n j w x y,z) ∧
      decoded key r z = DyadicFingerprintEvaluation.evaluate (m+1)
        (GeneratedMomentWeightRecord.expOne r) (precision key r) := by
  let n := m+1
  let b := firstWidth p eps K n
  obtain ⟨t,j,w,x,y,ht,hj,ha,hv,hx,hy,lj⟩ := first_request_sized eps K h
  let s := firstRequest p eps K n j w x y
  have h₀ : (inlet p eps K).Runs a t s := ⟨s,ha,rfl⟩
  have hk : isKey s = decide (n ≠ 1) := by
    by_cases hn : n=1 <;> simp [s,firstRequest,hn,isKey]
  have he : inputs s = input j x y := by
    unfold s firstRequest
    dsimp only
    split <;> rfl
  obtain ⟨u,z,hu,hz,_,_,eq⟩ := runs (isKey s) j w x y hv hx (b := b)
    (by rw [lj]; exact le_max_left _ _) (by rw [hx]; exact le_max_right _ _)
    (by rw [hy,hx]; exact le_max_right _ _)
  rw [← he] at hz
  rw [hk] at hu eq
  rw [hj,hv] at eq
  exact ⟨t,u,j,w,x,y,z,ht,hu,hj,hv,h₀.chain (dispatch_runs hz),eq⟩

end Pair

/-! ## Unreduced natural radicands for both grid operations -/
namespace Endpoint
open DyadicSqrtEnclosure (rootIndex rootIndex_greatest)
open DyadicFingerprintEvaluation (DyadicInterval)

theorem ratio (v : ℚ) (h : 0 ≤ v) :
    (v.num.natAbs : ℚ) / v.den = v := by
  rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h),Rat.num_div_den]

theorem root_test (A B r i : ℕ) (hb : 0 < B) :
    i ≤ rootIndex A B r ↔ (i:ℚ)^2 ≤ (4:ℚ)^r * (A/B : ℚ) := by
  rw [rootIndex_greatest A hb,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm ((i:ℚ)^2)]
  norm_cast

theorem unreduce (A B r : ℕ) (v : ℚ) (hb : 0 < B)
    (h : (A:ℚ)/B = 4^r*v) : rootIndex A B 0 = rootIndex v.num.natAbs v.den r := by
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_right (by rw [← h]; positivity)
    (by positivity : (0:ℚ)<4^r)
  have e (i : ℕ) : i ≤ rootIndex A B 0 ↔ i ≤ rootIndex v.num.natAbs v.den r := by
    rw [root_test A B 0 i hb,root_test _ _ r i v.pos,ratio v hv,pow_zero,one_mul,h]
  exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)

def A (p : ℕ) (eps K : ℚ) := (K^2+eps)/p
def D (p : ℕ) (eps K : ℚ) := 2*A p eps K+eps^2
def strength (p : ℕ) (eps K : ℚ) := A p eps K / D p eps K

theorem fixed {eps : ℚ} (K : ℚ) {p : ℕ} (hp : 0 < p) (heps : 0 < eps) :
    0 < A p eps K ∧ 0 < D p eps K ∧ 0 < strength p eps K := by
  unfold strength D A
  exact ⟨by positivity,by positivity,by positivity⟩

def weightRad (c u : ℚ) := 1 / (4*(1+c*u^2))

def weightIndex (c : ℚ) (r U : ℕ) :=
  let g := 2^(r+5)
  let t := c.den * g^2
  rootIndex ((2^(r+1))^2 * t) (t + c.num.natAbs * U^2) 0

theorem weight_index (c : ℚ) (hc : 0 ≤ c) (r U : ℕ) :
    let v := weightRad c ((U:ℚ)/2^(r+5))
    weightIndex c r U = rootIndex v.num.natAbs v.den (r+2) := by
  let u := (U:ℚ)/2^(r+5)
  have hc' := ratio c hc
  have hd := c.pos
  apply unreduce _ _ _ (weightRad c u) (by positivity)
  unfold weightRad u
  conv_rhs => rw [← hc']
  push_cast
  rw [show (4:ℚ)^(r+2) = (2^(r+1))^2 * 4 by
    rw [← pow_mul,show (r+1)*2 = 2*(r+1) by omega,pow_mul]
    norm_num
    ring]
  field_simp

theorem clip (r U : ℕ) :
    (min (2^(r+3)) U : ℕ) / (2:ℚ)^(r+5) = min ((U:ℚ)/2^(r+5)) (1/4) := by
  rw [Nat.cast_min,Nat.cast_pow,Nat.cast_ofNat,← min_div_div_right (by positivity),min_comm]
  congr 1
  rw [show (2:ℚ)^(r+5) = 2^(r+3)*4 by rw [show r+5 = r+3+2 by omega,pow_add _ (r+3) 2]; norm_num]
  field_simp

def weightNat (c : ℚ) (r U : ℕ) := max (2^r) (weightIndex c r (min (2^(r+3)) U))

theorem weight_nat {p : ℕ} {eps : ℚ} (K : ℚ) (hp : 0 < p) (heps : 0 < eps)
    (r U : ℕ) (lo : ℚ) :
    weightNat (strength p eps K) r U =
    (DyadicMomentWeightEvaluation.evaluate p eps K lo ((U:ℚ)/2^(r+5)) r).lowerNumerator := by
  have hc := (fixed K hp heps).2.2.le
  rw [weightNat,weight_index _ hc]
  rw [clip]
  rfl

inductive Pin where
  | marks | lower | upper | grid

abbrev Data := Pin → Word
abbrev Term := Expr Pin

def lane (x : Word) (z : Word × Word) (grid : Word) : Data
  | .marks => x
  | .lower => z.1
  | .upper => z.2
  | .grid => grid

def lit (c : ℕ) : Term := .literal c.bits
def sqr (a : Term) := a.times a

theorem lit_eval (a : Data) (c : ℕ) : (lit c).eval a = c := (bits_spec c).1

def weight (c : ℚ) : Term :=
  let t := (lit c.den).times (sqr (.unitAt .marks 6))
  let u := Expr.low (Expr.unitAt Pin.marks 8) (.read .upper)
  let x := (sqr (.unitAt .marks 10)).times t
  let y := t.plus ((lit c.num.natAbs).times (sqr u))
  Expr.high (.unitAt .marks 11) (Expr.gate .root x y)

theorem weight_eval (c : ℚ) (x : Word) (z : Word × Word) (g : Word) {r : ℕ}
    (hx : x.length = r+8+3) :
    (weight c).eval (lane x z g) = weightNat c r (valueLE z.2) := by
  simp only [weight,Expr.high_eval,sqr,Expr.plus,Expr.times,Expr.eval,Gate.meaning,
    Expr.low_eval,lane,lit,(bits_spec _).1,weightNat,weightIndex,hx]
  simp only [sq,show r+8+3-11 = r by omega,show r+8+3-10 = r+1 by omega,
    show r+8+3-6 = r+5 by omega,show r+8+3-8 = r+3 by omega]

theorem weight_valid (c : ℚ) (a : Data) : (weight c).valid a := by
  have hh := c.pos
  simp only [weight,sqr,Expr.high,Expr.low,Expr.plus,Expr.minus,Expr.times,
    Expr.valid,Gate.valid,Expr.eval,Gate.meaning,true_and,and_true,lit,(bits_spec _).1]
  positivity

theorem on_weight (c : ℚ) (x : Word) (z : Word × Word) (g : Word) {r : ℕ}
    (hx : x.length = r+8+3)
    {b : ℕ} (hb : 0 < b) (hl : ∀ i, (lane x z g i).length ≤ b) :
    ∃ (t : ℕ) (v : Word), t ≤ 1020*((weight c).size*b)^2 ∧
      (weight c).program.Runs (lane x z g) t v ∧
      v.length ≤ (weight c).size*b ∧ valueLE v = weightNat c r (valueLE z.2) := by
  rw [← weight_eval c x z g hx]
  exact Expr.compiled _ b hb hl _ (weight_valid _ _)

/-- Write exactly as many little-endian bits as there are marker cells.
The source may carry arbitrary high padding or omit all leading zeros. -/
inductive Fit where
  | fill (width x z : Word)
  | turn (v : Blend)

def fitting : Fit → Fit
  | .fill (_::ms) x z => .fill ms x.tail (x.headD false :: z)
  | .fill [] _ z => .turn (.back false z [])
  | .turn v => .turn (blendStep v)

def fitted : Fit → Bool
  | .turn v => blended v
  | _ => false

def resize : Box (Word × Word) Word where
  St := Fit
  init x := .fill x.1 x.2 []
  move := fitting
  stop := fitted
  out
    | .turn (.halt z) => z
    | _ => []

theorem resize_first (width x z : Word) :
    First fitting fitted (.fill width x z) (width.length+(z.length+width.length)+2)
      (.turn (.halt (z.reverse ++ digits width.length (valueLE x)))) := by
  induction width generalizing x z with
  | nil =>
    have h := blend_back false z []
    rw [List.append_nil] at h
    have last : First fitting fitted (.turn (.halt z.reverse)) 0 (.turn (.halt z.reverse)) :=
      ⟨rfl,rfl,by simp⟩
    simp only [List.length_nil,Nat.zero_add,Nat.add_zero,digits,List.append_nil]
    exact First.next rfl (h.bind Fit.turn (fun _ _ => rfl) (fun _ hh => hh) last)
  | cons _ width ih =>
    have hx : decide (valueLE x % 2 = 1) = x.headD false ∧ valueLE x / 2 = valueLE x.tail := by
      cases x with
      | nil => exact ⟨rfl,rfl⟩
      | cons b t => cases b <;> simp [valueLE,List.headD]; omega
    have h := ih x.tail (x.headD false::z)
    rw [List.length_cons,List.reverse_cons,List.append_assoc] at h
    rw [List.length_cons,digits,hx.1,hx.2,show width.length+1+(z.length+(width.length+1))+2 =
      width.length+(z.length+1+width.length)+2+1 by omega]
    exact First.next rfl h

def writeWeight (c : ℚ) : Box Data Word :=
  (((weight c).program.left Word).wire (fun a : Data => (a,(a .marks).drop 9)) Prod.swap).chain resize

theorem weight_runs (c : ℚ) (x : Word) (z : Word × Word) (g : Word) {r : ℕ}
    (hx : x.length = r+8+3)
    {b : ℕ} (hb : 0 < b) (hl : ∀ i, (lane x z g i).length ≤ b) :
    ∃ t ≤ 1020*((weight c).size*b)^2 + (2*(r+2)+3),
      (writeWeight c).Runs (lane x z g) t (digits (r+2) (weightNat c r (valueLE z.2))) := by
  obtain ⟨u,v,hu,hv,_,ev⟩ := on_weight c x z g hx hb hl
  have h : resize.Runs (x.drop 9,v) (2*(r+2)+2) (digits (r+2) (weightNat c r (valueLE z.2))) := by
    have h₁ := resize_first (x.drop 9) v []
    rw [List.length_drop,hx,show r+8+3-9 = r+2 by omega,List.length_nil,Nat.zero_add,
      ev,show r+2+(r+2)+2 = 2*(r+2)+2 by omega] at h₁
    exact ⟨_,h₁,rfl⟩
  have h₂ := Box.Runs.wire (x := lane x z g) (fun a : Data => (a,(a .marks).drop 9))
    Prod.swap (hv.left (x.drop 9))
  exact ⟨_,Nat.add_le_add hu le_rfl,h₂.chain h⟩

def args : Pair.Result → Data
  | (.key b _ _ _ x _, z) => lane x z b.grid
  | (.weight _ _ _ _ x _, z) => lane x z []
  | _ => fun _ => []

/-- Five fixed scratch tracks are kept live until the endpoint has
returned. Pop their digits, then release one delimiter per track.
The row counter and the query grid are borrowed and are not in this list. -/
def pop : List Word → List Word
  | [] => []
  | []::v => v
  | (_::x)::v => x::v

def wash : Box (List Word) (List Word) :=
  ⟨List Word,id,pop,List.isEmpty,id⟩

def scrubTime : List Word → ℕ
  | [] => 0
  | x::v => scrubTime v+1+x.length

theorem wash_first (v : List Word) :
    First pop List.isEmpty v (scrubTime v) [] := by
  induction v with
  | nil => exact ⟨rfl,rfl,by simp [scrubTime]⟩
  | cons x v ih =>
    rw [scrubTime]
    induction x with
    | nil => exact First.next rfl ih
    | cons b x hx =>
      rw [List.length_cons,← add_assoc]
      exact First.next rfl hx

def dispose : Pair.Result → List Word
  | (.key _ _ _ w x y,z) | (.weight _ _ _ w x y,z) => [w,x,y,z.1,z.2]
  | _ => []

def returns {Y : Type} (f : Box Data Y) : Box Control Y :=
  let g := Pair.dispatch.wire id (fun q => (args q,dispose q))
  let u := g.chain (f.left (List Word))
  u.chain ((wash.left Y).wire Prod.swap Prod.snd)

theorem returns_run {Y : Type} {f : Box Data Y} {s : Control} {q : Pair.Result} {t u : ℕ} {y : Y}
    (h : Pair.dispatch.Runs s t q) (k : f.Runs (args q) u y) :
    (returns f).Runs s (t+(u+1)+(scrubTime (dispose q)+1)) y := by
  have h₁ := Box.Runs.wire (x := s) id (fun q => (args q,dispose q)) h
  have h₂ : wash.Runs (dispose q) (scrubTime (dispose q)) [] := ⟨[],wash_first _,rfl⟩
  exact (h₁.chain (k.left (dispose q))).chain
    (Box.Runs.wire (x := (y,dispose q)) Prod.swap Prod.snd (h₂.left y))

def cleaning (key : Bool) (b : ℕ) := 3*b+2*(Pair.coefficient key*b)+6

def weightBox (p : ℕ) (eps K : ℚ) :=
  returns (writeWeight (strength p eps K))

def fuel (b : ℕ) (key : Bool) (m : ℕ) :=
  1020*(Pair.coefficient key*b)^2 +
    (1020*(m*((Pair.coefficient key+1)*b))^2 + (2*b+3)+1)

theorem actual_weight {p : ℕ} {eps : ℚ} (K : ℚ) (hp : 0 < p) (heps : 0 < eps)
    (b : Lanes) (o : Output) (j w x y : Word) {r H : ℕ}
    (hw : valueLE b.weight = r) (hv : Series.interval w x y = lowerExp 1 0 r)
    (hx : x.length = r+8+3) (hy : y.length = x.length)
    (lw : w.length ≤ x.length) (hj : j.length ≤ H) (hl : x.length ≤ H) :
    ∃ t ≤ fuel H false (weight (strength p eps K)).size + cleaning false H,
      (weightBox p eps K).Runs (.weight b o j w x y) t
        (weightEnd p eps K b j (Series.interval w x y)) := by
  let s := Control.weight b o j w x y
  let k := Pair.coefficient false
  let B := (k+1)*H
  obtain ⟨t,z,ht,hz,h₁,h₂,hf⟩ := Pair.runs false j w x y hv hx hj hl (hy.le.trans hl)
  have h₀ : Pair.dispatch.Runs s t (s,z) := Pair.dispatch_runs (s := s) hz
  have hclean : scrubTime (dispose (s,z))+1 ≤ cleaning false H := by
    simp only [s,dispose,scrubTime,cleaning]
    omega
  have hpos : 0 < B := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hl' (i : Pin) : (lane x z [] i).length ≤ B := by
    unfold B k; rw [Nat.succ_mul]
    cases i <;> simp only [lane,List.length_nil] <;> omega
  obtain ⟨u,v,hu⟩ := weight_runs (strength p eps K) x z [] hx hpos hl'
  have eq : weightEnd p eps K b j (Series.interval w x y) =
      digits (r+2) (weightNat (strength p eps K) r (valueLE z.2)) := by
    change Pair.decoded false r z = DyadicFingerprintEvaluation.evaluate (valueLE j+1)
      (Series.interval w x y) (r+3) at hf
    simp only [weightEnd,hw,← hf]
    rw [weight_nat K hp heps _ _ (Pair.decoded false r z).lower]
    simp only [Pair.decoded,Pair.precision,DyadicInterval.upper,if_false,
      Bool.false_eq_true,Int.cast_natCast]
  rw [eq]
  exact ⟨_,Nat.add_le_add (Nat.add_le_add ht (Nat.succ_le_succ (v.trans
    (Nat.add_le_add le_rfl (by omega))))) hclean,returns_run h₀ hu⟩

/-! ### Key denominator on the actual grids

T is the working power of two. Keep the three separate downward
roundings before opening the lower root, including the shift by D.
-/

theorem down (x y : ℕ) :
    (TapeDiv.value false x y : ℤ) = ⌊(x : ℚ)/y⌋ := by
  rw [← Int.cast_natCast x, Fingerprint.floor_eq]
  simp only [TapeDiv.value,TapeDiv.signed,Bool.false_eq_true,if_false,one_mul,Int.natCast_natAbs,
    Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _)]
  exact abs_of_nonneg (Int.ediv_nonneg (by positivity) (by positivity))

theorem up (x y : ℕ) (hy : 0 < y) :
    (TapeDiv.value true x y : ℤ) = ⌈(x : ℚ)/y⌉ := by
  have h : (0 : ℤ) < y := by exact_mod_cast hy
  have e := Fingerprint.floor_eq (-(x:ℤ)) y
  rw [Int.cast_neg,Int.cast_natCast,neg_div,Int.floor_neg] at e
  simp only [TapeDiv.value,TapeDiv.signed,if_true,neg_one_mul,Int.natCast_natAbs,← e]
  rw [abs_neg,abs_of_nonneg (Int.ceil_nonneg (by positivity))]

def coarse (T L : ℕ) := TapeDiv.value false (L^2) (16*T)
def product (a : ℚ) (T L : ℕ) := TapeDiv.value false (a.num.natAbs*coarse T L) a.den
def bias (a d : ℚ) (T L : ℕ) :=
  TapeDiv.value false (d.num.natAbs*T+d.den*product a T L) d.den

def lowerRad (a d : ℚ) (T L : ℕ) :=
  let s := (T:ℚ)
  let x := (⌊((L:ℚ)/(4*s))^2*s⌋ : ℚ) / s
  let y := (⌊a*x*s⌋ : ℚ)/s
  max d ((⌊(d+y)*s⌋ : ℚ)/s)

theorem bias_eq (a d : ℚ) (T L : ℕ) (ha : 0 ≤ a) (hd : 0 < d) (ht : 0 < T) :
    lowerRad a d T L = max d ((bias a d T L : ℚ)/T) := by
  have h₁ : (coarse T L : ℤ) = ⌊((L:ℚ)/(4*T))^2*T⌋ := by
    rw [coarse,down]
    congr 1
    push_cast
    field_simp
    ring
  have h₂ : (product a T L : ℤ) = ⌊a*((coarse T L : ℚ)/T)*T⌋ := by
    rw [product,down]
    congr 1
    push_cast
    rw [mul_div_right_comm,ratio a ha,mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have h₃ : (bias a d T L : ℤ) = ⌊(d+(product a T L : ℚ)/T)*T⌋ := by
    rw [bias,down]
    congr 1
    push_cast
    rw [add_div,mul_div_right_comm,ratio d hd.le,mul_div_cancel_left₀ _ (by exact_mod_cast d.pos.ne'),
      add_mul,div_mul_cancel₀ _ (by positivity)]
  simp only [lowerRad,← h₁,Int.cast_natCast,← h₂,← h₃]

def lowerRoot (a d : ℚ) (T L : ℕ) :=
  rootIndex (max (d.num.natAbs*T^2) (d.den*T*bias a d T L)) d.den 0

theorem lower_root (a d : ℚ) (r L : ℕ) (ha : 0 ≤ a) (hd : 0 < d) :
    let v := lowerRad a d (2^r) L
    lowerRoot a d (2^r) L = rootIndex v.num.natAbs v.den r := by
  apply unreduce _ _ _ (lowerRad a d (2^r) L) d.pos
  rw [bias_eq a d _ L ha hd (by positivity)]
  push_cast
  rw [← max_div_div_right (by exact_mod_cast d.pos.le : (0:ℚ) ≤ d.den),mul_max_of_nonneg _ _ (by positivity)]
  rw [show (4:ℚ)^r = ((2:ℚ)^r)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
  congr 1
  · rw [mul_div_right_comm,ratio d hd.le,mul_comm]
  · have h : (0:ℚ) < d.den := by exact_mod_cast d.pos
    field_simp

def protectedGrid (a d : ℚ) (T L : ℕ) :=
  max (min d.den d.num.natAbs * T) (d.den * lowerRoot a d T L)

theorem protected_pos (a d : ℚ) (T L : ℕ) (hd : 0 < d) (ht : 0 < T) :
    0 < protectedGrid a d T L := by
  have hh : 0 < d.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hd).ne'
  exact lt_of_lt_of_le (Nat.mul_pos (lt_min d.pos hh) ht) (le_max_left _ _)

theorem protected_eq (a d : ℚ) (r L : ℕ) (ha : 0 ≤ a) (hd : 0 < d) :
    let v := lowerRad a d (2^r) L
    (protectedGrid a d (2^r) L : ℚ) / (d.den*2^r) =
      max (min 1 d) (DyadicSqrtEnclosure.enclose v.num.natAbs v.den r).1 := by
  let v := lowerRad a d (2^r) L
  have hv : 0 < v := hd.trans_le (le_max_left _ _)
  have hv' := Int.natAbs_pos.mpr (Rat.num_pos.mpr hv).ne'
  have he : 0 < (d.den:ℚ) := by exact_mod_cast d.pos
  dsimp only
  rw [protectedGrid,lower_root _ _ r L ha hd,DyadicSqrtEnclosure.enclose,if_neg hv'.ne']
  push_cast
  rw [← max_div_div_right (by positivity),mul_div_mul_right _ _ (by positivity : (2:ℚ)^r ≠ 0),
    ← min_div_div_right he.le,div_self he.ne',ratio d hd.le,mul_div_mul_left _ _ he.ne']

def ceilNum (s : ℚ) (U : ℕ) := TapeDiv.value true (s.num.natAbs*U) (4*s.den)
def highKey (a d s : ℚ) (T L U : ℕ) :=
  TapeDiv.value true (ceilNum s U * d.den * T) (protectedGrid a d T L)

theorem ceilNum_eq (s : ℚ) (hs : 0 ≤ s) (r U : ℕ) :
    (ceilNum s U : ℤ) = ⌈s*((U:ℚ)/2^(r+2))*2^r⌉ := by
  have hd := s.pos
  rw [ceilNum,up _ _ (by positivity)]
  congr 1
  push_cast
  conv_rhs => rw [← ratio s hs]
  rw [pow_add]
  field_simp
  ring

theorem high_eq (p : ℕ) (eps K : ℚ) (hp : 0 < p) (heps : 0 < eps) (hk : 0 ≤ K)
    (r L U : ℕ) :
    let fp : DyadicInterval := ⟨L,U,r+2⟩
    (highKey (A p eps K) (D p eps K) (K/p) (2^r) L U : ℤ) =
      (DyadicKeyFromFingerprint.evaluate p eps K fp r).upperNumerator := by
  let a := A p eps K
  let d := D p eps K
  let v := lowerRad a d (2^r) L
  obtain ⟨ha,hd,_⟩ := fixed K hp heps
  have h := protected_pos a d (2^r) L hd (by positivity)
  have he := protected_eq a d r L ha.le hd
  have hv : (2:ℚ)^(r+2) = 4*(↑((2:ℕ)^r):ℚ) := by rw [pow_add]; push_cast; ring
  let fp : DyadicInterval := ⟨L,U,r+2⟩
  have hv' : (DyadicKeyFromFingerprint.denominatorInterval p eps K fp r).1 =
      (protectedGrid a d (2^r) L : ℚ) / (d.den*2^r) := by
    rw [he]
    let rad (t u : ℚ) :=
      max d ((⌊(d+(⌊a*((⌊u^2*t⌋:ℚ)/t)*t⌋:ℚ)/t)*t⌋:ℚ)/t)
    let root (q : ℚ) := (DyadicSqrtEnclosure.enclose q.num.natAbs q.den r).1
    change max (min 1 d) (root (rad (2^r) fp.lower)) =
      max (min 1 d) (root (rad (↑((2:ℕ)^r):ℚ) ((L:ℚ)/(4*(↑((2:ℕ)^r):ℚ)))))
    simp only [fp, DyadicInterval.lower,Int.cast_natCast,hv,Nat.cast_pow,Nat.cast_ofNat]
  change (highKey a d (K/p) (2^r) L U : ℤ) =
    ⌈((⌈K/(p:ℚ)*fp.upper*2^r⌉:ℚ)/2^r) /
      (DyadicKeyFromFingerprint.denominatorInterval p eps K fp r).1*2^r⌉
  have hs : 0 ≤ K/(p:ℚ) := by positivity
  rw [hv',highKey,up _ _ h]
  simp only [fp,DyadicInterval.upper,Int.cast_natCast,← ceilNum_eq _ hs]
  congr 1
  push_cast
  have hh := d.pos
  field_simp

/-- Final negative grid. The upper key is used to form the lower
exponential argument. A positive ceiling followed by negation implements
the floor even at zero and at grid points. -/
def magnitude (a d s : ℚ) (T L U q E : ℕ) :=
  min E (32 * TapeDiv.value true (highKey a d s T L U * E) (8*q*T))

theorem magnitude_eq (p : ℕ) (eps K : ℚ) (hp : 0 < p) (heps : 0 < eps)
    (hk : 0 ≤ K) (r L U q b : ℕ) (hq : 0 < q) :
    let fp : DyadicInterval := ⟨L,U,r+2⟩
    let k := DyadicKeyFromFingerprint.evaluate p eps K fp r
    (DyadicNodeFromKey.argumentInterval k.lower k.upper q b).lowerNumerator =
      -(magnitude (A p eps K) (D p eps K) (K/p) (2^r) L U q (2^b) : ℤ) := by
  let N := highKey (A p eps K) (D p eps K) (K/p) (2^r) L U
  have h : ⌊(-((N:ℚ)/2^r)/(8*(q:ℚ)))*2^b⌋ =
      -(TapeDiv.value true (N*2^b) (8*q*2^r) : ℤ) := by
    rw [up _ _ (by positivity),← Int.floor_neg]
    congr 1
    push_cast
    field_simp
  simp only [DyadicNodeFromKey.argumentInterval,DyadicInterval.upper,
    ← high_eq _ _ _ hp heps hk,Int.cast_natCast,magnitude]
  unfold N at h
  rw [show (DyadicKeyFromFingerprint.evaluate p eps K ⟨L,U,r+2⟩ r).bits = r by rfl,h]
  push_cast
  omega

/-! ### Circuit on the four live input tracks -/

def key (a d s : ℚ) (c : ℕ) : Term :=
  let T : Term := .unitAt .marks 11
  let E : Term := .unitAt .marks (c+7)
  let j := Expr.div false (sqr (.read .lower)) ((lit 16).times T)
  let v := Expr.div false ((lit a.num.natAbs).times j) (lit a.den)
  let u := ((lit d.num.natAbs).times T).plus ((lit d.den).times v)
  let w := Expr.div false u (lit d.den)
  let l := (lit d.num.natAbs).times (sqr T)
  let h := ((lit d.den).times T).times w
  let m := Expr.gate .root (Expr.high l h) (lit d.den)
  let den := Expr.high ((lit (min d.den d.num.natAbs)).times T) ((lit d.den).times m)
  let num := Expr.div true ((lit s.num.natAbs).times (.read .upper)) ((lit 4).times (lit s.den))
  let k := Expr.div true ((num.times (lit d.den)).times T) den
  let z := Expr.div true (k.times E) (((lit 8).times (.read .grid)).times T)
  Expr.low E ((lit 32).times z)

theorem key_eval (a d s : ℚ) (c b : ℕ) (x : Word) (z : Word × Word) (g : Word)
    (hx : x.length = b+c+8+3) :
    (key a d s c).eval (lane x z g) =
      magnitude a d s (2^(b+c)) (valueLE z.1) (valueLE z.2) (valueLE g) (2^(b+4)) := by
  simp only [key,Expr.low_eval,Expr.high_eval,Expr.div,sqr,Expr.plus,Expr.times,Expr.eval,
    Gate.meaning,lane,lit,(bits_spec _).1,hx,show b+c+8+3-11 = b+c by omega,
    show b+c+8+3-(c+7) = b+4 by omega,magnitude,highKey,ceilNum,protectedGrid,
    lowerRoot,bias,product,coarse,sq]

theorem key_valid (a d s : ℚ) (c : ℕ) (f : Data) (hd : 0 < d) (hg : 0 < valueLE (f .grid)) :
    (key a d s c).valid f := by
  have hh : 0 < min d.den d.num.natAbs :=
    lt_min d.pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hd).ne')
  have ha := a.pos
  have hd' := d.pos
  have hs := s.pos
  simp only [key,sqr,Expr.low,Expr.plus,Expr.minus,Expr.times,Expr.div,
    Expr.valid,Gate.valid,Expr.high_eval,Expr.eval,Gate.meaning,true_and,and_true,lit,(bits_spec _).1]
  simp only [Expr.high,Expr.minus,Expr.plus,Expr.valid,Gate.valid,true_and,and_true,
    Expr.eval,Gate.meaning,(bits_spec _).1]
  repeat' apply And.intro
  all_goals first | assumption | positivity

/-- Turn an arbitrary padded LE payload and consume all high zeros.
The sign of a nonpositive argument can then be read from nonemptiness. -/
def strip : Box Word Word where
  St := Word
  init := id
  move x := x.tail
  stop x := x.headD true
  out := id

theorem full_digits (x : Word) : digits x.length (valueLE x) = x := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    have h : decide (valueLE (b::t) % 2 = 1) = b ∧ valueLE (b::t)/2 = valueLE t := by
      cases b <;> simp [valueLE]
      omega
    rw [List.length_cons,digits,h.1,h.2,ih]

theorem top (t : Word) : (valueLE (true::t).reverse).bits.reverse = true::t := by
  let x := (true::t).reverse
  have hh : 2^t.length ≤ valueLE x := by
    simp [x,List.reverse_cons,append_high]
  have hu := word_lt (valueLE x).bits
  rw [(bits_spec _).1] at hu
  have he : (valueLE x).bits.length = x.length := by
    apply le_antisymm (Native.bit_bound (word_lt x))
    have hx : x.length = t.length+1 := by simp [x]
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (valueLE x).bits.length ≤ t.length by omega)).trans hh)) hu
  have e := (bits_spec (valueLE x)).2.2
  rw [he,full_digits] at e
  change (valueLE x).bits.reverse = _
  rw [← e,List.reverse_reverse]

theorem strip_runs (x : Word) :
    ∃ t ≤ x.length, strip.Runs x t (valueLE x.reverse).bits.reverse := by
  induction x with
  | nil => exact ⟨0,le_rfl,[],⟨rfl,rfl,by simp⟩,by simp [strip,valueLE]⟩
  | cons b x ih =>
    cases b with
    | true =>
      rw [top]
      exact ⟨0,by omega,true::x,⟨rfl,rfl,by simp⟩,rfl⟩
    | false =>
      obtain ⟨t,ht,s,h,e⟩ := ih
      rw [List.reverse_cons,append_high,Bool.toNat_false,mul_zero,Nat.add_zero]
      exact ⟨t+1,Nat.succ_le_succ ht,s,First.next rfl h,e⟩

def canonical := reverseWord.chain strip

theorem canonical_runs (x : Word) :
    ∃ t ≤ 2*x.length+2, canonical.Runs x t (valueLE x).bits.reverse := by
  obtain ⟨t,ht,h⟩ := strip_runs x.reverse
  rw [List.reverse_reverse] at h
  rw [List.length_reverse] at ht
  exact ⟨_,by show x.length+1+(t+1) ≤ _; omega,(reversed x).chain h⟩

def marks : Box Word (List Unit) where
  St := Word × List Unit
  init x := (x,[])
  move v := (v.1.tail,()::v.2)
  stop v := v.1.isEmpty
  out := Prod.snd

theorem marks_first (x : Word) (z : List Unit) :
    First marks.move marks.stop (x,z) x.length ([],List.replicate x.length () ++ z) := by
  induction x generalizing z with
  | nil => exact ⟨rfl,rfl,by simp⟩
  | cons b x ih =>
    rw [List.length_cons,List.replicate_add,List.append_assoc]
    exact First.next rfl (ih (()::z))

def format (v : Word × List Unit) : Series.Argument :=
  ⟨v.1,!v.1.isEmpty,v.2⟩

def layout (m b : ℕ) : Series.Argument :=
  ⟨m.bits.reverse,decide (0 < m), List.replicate (b+10) ()⟩

theorem format_eq (m b : ℕ) :
    format (m.bits.reverse,List.replicate (b+10) ()) = layout m b := by
  have h : m.bits = [] ↔ m = 0 := by
    constructor
    · intro e
      have he := (bits_spec m).1
      rw [e,valueLE] at he
      exact he.symm
    · rintro rfl; simp
  simp [format,layout,Nat.pos_iff_ne_zero]
  cases e : m.bits <;> simp_all

def writeKey (a d s : ℚ) (c : ℕ) :=
  let f := (key a d s c).program.chain canonical
  let g := marks.wire (fun v : Data => (v .marks).drop (c+1)) id
  (f.both g).wire id format

def keyBudget (k b : ℕ) := 1020*(k*b)^2 + (2*(k*b)+3) + (b+1)

theorem key_runs (a d s : ℚ) (c b : ℕ) (x : Word) (z : Word × Word) (g : Word)
    (hd : 0 < d) (hg : 0 < valueLE g) (hx : x.length = b+c+8+3)
    {H : ℕ} (hh : 0 < H) (hl : ∀ i, (lane x z g i).length ≤ H) :
    ∃ t ≤ keyBudget (key a d s c).size H,
      (writeKey a d s c).Runs (lane x z g) t
        (layout (magnitude a d s (2^(b+c)) (valueLE z.1) (valueLE z.2) (valueLE g) (2^(b+4))) b) := by
  let v := lane x z g
  let f := key a d s c
  obtain ⟨u,y,hu,hy,hl',he⟩ := Expr.compiled v H hh hl f (key_valid _ _ _ _ _ hd hg)
  obtain ⟨w,hw,hw'⟩ := canonical_runs y
  have hm : marks.Runs (x.drop (c+1)) (b+10) (List.replicate (b+10) ()) := by
    have h := marks_first (x.drop (c+1)) []
    rw [List.length_drop,hx,show b+c+8+3-(c+1) = b+10 by omega,List.append_nil] at h
    exact ⟨_,h,rfl⟩
  have h₁ := Box.Runs.wire (x := v) (fun q : Data => (q .marks).drop (c+1)) id hm
  have h₂ := Box.Runs.wire (x := v) id format ((hy.chain hw').both h₁)
  dsimp only [id] at h₂
  rw [format_eq, he, key_eval a d s c b x z g hx] at h₂
  have hx' : x.length ≤ H := hl .marks
  unfold f at hl'
  exact ⟨_,Nat.add_le_add (Nat.add_le_add hu (by omega)) (by omega),h₂⟩

def keyBox (p : ℕ) (eps K : ℚ) :=
  returns
    (writeKey (A p eps K) (D p eps K) (K/p) (offset p eps K))

def keySize (p : ℕ) (eps K : ℚ) :=
  (key (A p eps K) (D p eps K) (K/p) (offset p eps K)).size

def paidKey (p : ℕ) (eps K : ℚ) (H : ℕ) :=
  1020*(Pair.coefficient true*H)^2 +
    (keyBudget (keySize p eps K) ((Pair.coefficient true+1)*H) + 1)

theorem actual_key {p : ℕ} {eps K : ℚ} (hp : 0 < p) (heps : 0 < eps) (hk : 0 ≤ K)
    (b : Lanes) (o : Output) (j w x y : Word) {r H : ℕ}
    (hw : valueLE b.node + offset p eps K = r) (hg : 0 < valueLE b.grid)
    (hv : Series.interval w x y = lowerExp 1 0 r)
    (hx : x.length = r+8+3) (hy : y.length = x.length)
    (lw : w.length ≤ x.length) (hj : j.length ≤ H) (hl : x.length ≤ H) (hlg : b.grid.length ≤ H) :
    ∃ t ≤ paidKey p eps K H + cleaning true H,
      (keyBox p eps K).Runs (.key b o j w x y) t
        (keyEnd p eps K b j (Series.interval w x y)) := by
  let s := Control.key b o j w x y
  let k := Pair.coefficient true
  let B := (k+1)*H
  obtain ⟨t,z,ht,hz,h₁,h₂,hf⟩ := Pair.runs true j w x y hv hx hj hl (hy.le.trans hl)
  have h₀ : Pair.dispatch.Runs s t (s,z) := Pair.dispatch_runs (s := s) hz
  have hclean : scrubTime (dispose (s,z))+1 ≤ cleaning true H := by
    simp only [s,dispose,scrubTime,cleaning]
    omega
  have hpos : 0 < B := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hl' (i : Pin) : (lane x z b.grid i).length ≤ B := by
    unfold B k; rw [Nat.succ_mul]
    cases i <;> simp only [lane] <;> omega
  have hr : DyadicKeyFromFingerprint.targetBits p eps K (valueLE b.node) = r := by
    rw [← hw]; simp [offset,DyadicKeyFromFingerprint.targetBits]
  obtain ⟨u,v,hu⟩ := key_runs (A p eps K) (D p eps K) (K/p) (offset p eps K) (valueLE b.node)
    x z b.grid (fixed K hp heps).2.1 hg (by omega) hpos hl'
  let m := magnitude (A p eps K) (D p eps K) (K/p) (2^r) (valueLE z.1) (valueLE z.2)
    (valueLE b.grid) (2^(valueLE b.node+4))
  have eq : keyEnd p eps K b j (Series.interval w x y) = layout m (valueLE b.node) := by
    change Pair.decoded true r z = DyadicFingerprintEvaluation.evaluate (valueLE j+1)
      (Series.interval w x y) r at hf
    simp only [keyEnd,nodeArgument,hostPlan,hr,← hf,Pair.decoded,Pair.precision,if_true,encodeArg,
      magnitude_eq _ _ _ hp heps hk _ _ _ _ _ hg]
    change (⟨(-(m:ℤ)).natAbs.bits.reverse,decide (-(m:ℤ) < 0),
      List.replicate (valueLE b.node+4+5+1) ()⟩ : Series.Argument) = _
    simp [layout]
  rw [hw] at hu
  rw [eq]
  exact ⟨_,Nat.add_le_add (Nat.add_le_add ht (Nat.succ_le_succ v)) hclean,returns_run h₀ hu⟩

end Endpoint

/-! ### A single interpreter from the four frames

A return selects a finite circuit, preserving the input cursors, output
tails and row register. The old tick is enabled only off both returns.
There is one entry transition and one exit transition per circuit. -/
namespace Executed

open Endpoint (keyBox weightBox)
open ParameterEvaluationPrecision (nodeBits weightBits)
open ConstantParserPrefixCost (binary)
open DyadicFingerprintEvaluation (DyadicInterval)

/-- The state sum does not depend on the implementations of the two circuits.
Keeping the payload types abstract avoids unfolding either box during the
generation of the inductive recursor. -/
inductive CircuitStateCore (Key Weight : Type) : Type where
  | go (s : Control)
  | key (b : Lanes) (o : Output) (j : Word) (q : Key)
  | weight (b : Lanes) (o : Output) (j : Word) (q : Weight)

abbrev CircuitState (p : ℕ) (eps K : ℚ) :=
  CircuitStateCore (keyBox p eps K).St (weightBox p eps K).St

variable {p : ℕ} {eps K : ℚ}

def step : CircuitState p eps K → CircuitState p eps K
  | .go (.key b o j w x y) => .key b o j ((keyBox p eps K).init (.key b o j w x y))
  | .go (.weight b o j w x y) => .weight b o j ((weightBox p eps K).init (.weight b o j w x y))
  | .go s => .go (native p eps K s)
  | .key b o j q =>
    let f := keyBox p eps K
    if f.stop q then .go (.exp b o j .node (f.out q) (Series.call b.node 4))
    else .key b o j (f.move q)
  | .weight b o j q =>
    let f := weightBox p eps K
    if f.stop q then .go (emit b o j false (f.out q) (f.out q))
    else .weight b o j (f.move q)

def finished : CircuitState p eps K → Bool
  | .go s => done s
  | _ => false

def Pass (p : ℕ) (eps K : ℚ) (x y : Control) (t : ℕ) : Prop :=
  let f := @step p eps K
  f^[t] (.go x) = .go y ∧
    ∀ i < t, finished (f^[i] (.go x)) = false

theorem Pass.join {x y z : Control} {u v : ℕ}
    (h : Pass p eps K x y u) (k : Pass p eps K y z v) : Pass p eps K x z (u+v) := by
  refine ⟨by rw [Nat.add_comm,Function.iterate_add_apply,h.1,k.1],?_⟩
  intro i hi
  by_cases hz : i < u
  · exact h.2 i hz
  rw [show i = i-u+u by omega,Function.iterate_add_apply,h.1]
  exact k.2 _ (by omega)

theorem of_path {x y : Control} {t : ℕ} (h : Path p eps K x y t 0) : Pass p eps K x y t := by
  induction t generalizing x with
  | zero => exact ⟨congrArg (fun q => (.go q : CircuitState p eps K)) h.1,by simp⟩
  | succ t ih =>
    obtain ⟨he,ha,hb⟩ := h
    rw [holes,Nat.add_eq_zero_iff] at hb
    have hx : unpaid x = false := by
      have h₀ := hb.1
      cases e : unpaid x with
      | false => rfl
      | true => rw [e] at h₀; contradiction
    have hs : step (.go x : CircuitState p eps K) = .go (tick p eps K x) := by
      cases x <;> first | rfl | contradiction
    rw [Function.iterate_succ_apply] at he
    have ht := ih (x := tick p eps K x) ⟨he,fun i hi => by
      rw [← Function.iterate_succ_apply]; exact ha _ (by omega),hb.2⟩
    refine ⟨by rw [Function.iterate_succ_apply,hs,ht.1],?_⟩
    intro i hi
    cases i with
    | zero => exact ha 0 (by omega)
    | succ i =>
      rw [Function.iterate_succ_apply,hs]
      exact ht.2 _ (by omega)

theorem call {X Y : Type} {f : Box X Y} {x : X} {t : ℕ} {y : Y}
    (h : f.Runs x t y) (c : Control) (live : done c = false)
    (wrap : f.St → CircuitState p eps K) (out : Y → Control)
    (start : step (.go c) = wrap (f.init x))
    (move : ∀ q, f.stop q = false → step (wrap q) = wrap (f.move q))
    (back : ∀ q, f.stop q = true → step (wrap q) = .go (out (f.out q)))
    (busy : ∀ q, finished (wrap q) = false) : Pass p eps K c (out y) (t+2) := by
  obtain ⟨z,hz,rfl⟩ := h
  have it (i : ℕ) (hi : i ≤ t) :
      step^[i] (wrap (f.init x)) = wrap (f.move^[i] (f.init x)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega),move _ (hz.2.2 i hi),
        Function.iterate_succ_apply']
  refine ⟨?_,?_⟩
  · rw [Function.iterate_succ_apply,start,Function.iterate_succ_apply',it _ le_rfl,
      hz.1,back _ hz.2.1]
  intro i hi
  cases i with
  | zero => exact live
  | succ i =>
    rw [Function.iterate_succ_apply,start,it _ (by omega),busy]

def width (p : ℕ) (eps K : ℚ) := 2*widthCoeff p+18+offset p eps K+11
def bound (p : ℕ) (eps K : ℚ) (n : ℕ) := width p eps K * (n+2)^2

theorem widths {n : ℕ} (hn : 0 < n) (p : ℕ) (eps K : ℚ) :
    let H := bound p eps K n
    n.bits.length ≤ H ∧ nodeBits p n+offset p eps K+8+3 ≤ H ∧
      weightBits p n+8+3 ≤ H ∧ (words p n).grid.length ≤ H := by
  have hh := width_bound p n hn
  unfold visitsWidth at hh
  have hl := (bits_spec n).2.1
  have ht := bit_bound (p := p) hn
  unfold bitTicks readTicks at ht
  have hw := Nat.le_mul_of_pos_right (offset p eps K+11) (by positivity : 0 < (n+2)^2)
  simp only [bound,width,Nat.add_mul,Nat.mul_assoc]
  simp only [Nat.add_mul,Nat.mul_assoc] at ht
  rw [Nat.add_mul] at hw
  omega

def kCost (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  Endpoint.paidKey p eps K (bound p eps K n) + Endpoint.cleaning true (bound p eps K n) + 1
def wCost (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  Endpoint.fuel (bound p eps K n) false (Endpoint.weight (Endpoint.strength p eps K)).size +
    Endpoint.cleaning false (bound p eps K n) + 1

theorem key_pass (hp : 0 < p) (heps : 0 < eps) (hk : 0 ≤ K) {n : ℕ} (hn : 0 < n)
    (o : Output) (j w x y : Word) (lj : j.length = n.bits.length)
    (hx : x.length = nodeBits p n+offset p eps K+8+3) (hy : y.length = x.length) (lw : w.length ≤ x.length)
    (hv : Series.interval w x y = lowerExp 1 0 (nodeBits p n+offset p eps K)) :
    let b := words p n
    ∃ t ≤ kCost p eps K n+1, Pass p eps K (.key b o j w x y)
      (.exp b o j .node (keyEnd p eps K b j (Series.interval w x y)) (Series.call b.node 4)) t := by
  let b := words p n
  obtain ⟨hu,hl,_,hg⟩ := widths hn p eps K
  have h : 0 < valueLE b.grid := by
    rw [show valueLE b.grid = ExponentialMomentNodes.queryGrid n from payload_value _,
        ExponentialMomentNodes.queryGrid]
    positivity
  obtain ⟨t,ht,g⟩ := Endpoint.actual_key hp heps hk b o j w x y
    (congrArg (· + offset p eps K) (payload_value _)) h hv hx hy lw (lj.le.trans hu) (hx.le.trans hl) hg
  exact ⟨_,Nat.add_le_add_right ht 2,call g _ rfl (.key b o j)
    (fun a => .exp b o j .node a (Series.call b.node 4))
    rfl (fun q hq => by simp only [step,hq,Bool.false_eq_true,if_false])
      (fun q hq => by simp only [step,hq,if_true]) (fun _ => rfl)⟩

theorem weight_call (hp : 0 < p) (heps : 0 < eps) (K : ℚ) {n : ℕ} (hn : 0 < n)
    (o : Output) (j w x y : Word) (lj : j.length = n.bits.length)
    (hx : x.length = weightBits p n+8+3) (hy : y.length = x.length) (lw : w.length ≤ x.length)
    (hv : Series.interval w x y = lowerExp 1 0 (weightBits p n)) :
    let b := words p n
    let u := weightEnd p eps K b j (Series.interval w x y)
    ∃ t ≤ wCost p eps K n+1, Pass p eps K (.weight b o j w x y) (emit b o j false u u) t := by
  let b := words p n
  obtain ⟨hu,_,hl,_⟩ := widths hn p eps K
  obtain ⟨t,ht,g⟩ := Endpoint.actual_weight K hp heps b o j w x y
    (payload_value _) hv hx hy lw (lj.le.trans hu) (hx.le.trans hl)
  exact ⟨_,Nat.add_le_add_right ht 2,call g _ rfl (.weight b o j)
    (fun u => emit b o j false u u)
    rfl (fun q hq => by simp only [step,hq,Bool.false_eq_true,if_false])
      (fun q hq => by simp only [step,hq,if_true]) (fun _ => rfl)⟩

theorem node_pass (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {n : ℕ} (i : Fin n) (o : Output) (j : Word)
    (hj : valueLE j = i.val) (lj : j.length = n.bits.length) :
    ∃ t ≤ nodeCap p eps K n + kCost p eps K n, Pass p eps K (beginRow p eps K (words p n) o j)
      (weightStart (words p n) (appendTo true o (pack (xs p eps K n i.val))) j) t := by
  have e : single (words p n).len = decide (n=1) := single_bits n
  simp only [beginRow,e,decide_eq_true_eq]
  by_cases hn : n = 1
  · subst n
    rw [if_pos rfl]
    exact ⟨2,Nat.le_add_right _ _,of_path (emit_pass (words p 1) o j true [true] [true])⟩
  rw [if_neg hn]
  let b := words p n
  let B := nodeBits p n
  let c := offset p eps K
  let z := zFor p eps K n i.val
  obtain ⟨hlo,hhi⟩ := arg_range L heps hK i
  change -(1/32 : ℝ) ≤ (z.lowerNumerator : ℝ) / 2^z.bits at hlo
  change (z.lowerNumerator : ℝ) / 2^z.bits ≤ 0 at hhi
  have hz : Series.Valid (encodeArg z) z.lowerNumerator z.bits :=
    encode_valid z (abs_le.mpr ⟨by linarith,by linarith⟩)
  obtain ⟨u,w,x,y,hu,ha,hx,hy,lw,ea⟩ := invoke_tracks (p := p) (eps := eps) (K := K)
    (b := b) (o := o) (j := j) (k := .key) Series.one_valid B c
  have hn' : 0 < n := Nat.zero_lt_of_lt i.isLt
  obtain ⟨t,ht,hb⟩ := key_pass (p := p) (K := K) (by have := L.room; omega) heps hK.1.le hn' o j w x y lj hx hy lw ea
  rw [keyEnd,ea,hj,hostPlan_eq,precision] at hb
  obtain ⟨v,w',l,y',hv,hc,hl,ec⟩ := invoke (p := p) (eps := eps) (K := K)
    (b := b) (o := o) (j := j) (k := .node) hz B 4
  have hlen : l.tail.tail.length = scaleBits p n+1 := by
    rw [List.length_tail,List.length_tail,hl,scaleBits,if_neg hn]
    rfl
  have he : valueLE l = nodeWord p eps K n i.val := by
    have ht := congrArg DyadicInterval.lowerNumerator ec
    have hh := above_half (B+4) hlo hhi
    rw [nodeWord,if_neg hn]
    change valueLE l = (max ((2:ℤ)^(B+4+7))
      (DyadicExpEnclosure.enclose z.lowerNumerator z.bits (B+4)).1).toNat
    rw [max_eq_right hh]
    exact congrArg Int.toNat ht
  have hd := emit_pass (p := p) (eps := eps) (K := K) b o j true l.tail.tail l
  rw [hlen,he] at hd
  simp only [nodeCap,if_neg hn]
  refine ⟨_,?_,(((of_path ha).join hb).join (of_path hc)).join (of_path hd)⟩
  rw [Series.charge,narrow z hz (B+4) rfl] at hv
  dsimp only [B,c] at hu hv
  omega

theorem weight_pass (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {m : ℕ} (i : Fin (m+1)) (o : Output) (j : Word)
    (hj : valueLE j = i.val) (lj : j.length = (m+1).bits.length) :
    let n := m+1
    ∃ t ≤ weightCap p n + wCost p eps K n, Pass p eps K (weightStart (words p n) o j)
      (count (words p n) (appendTo false o (pack (ys p eps K n i.val))) j) t := by
  let n := m+1
  let b := words p n
  let W := weightBits p n
  obtain ⟨u,w,x,y,hu,ha,hx,hy,lw,ea⟩ := invoke_tracks (p := p) (eps := eps) (K := K)
    (b := b) (o := o) (j := j) (k := .weight) Series.one_valid W 0
  obtain ⟨t,ht,hb⟩ := weight_call (p := p) (by have := L.room; omega) heps K
    (Nat.succ_pos m) o j w x y lj hx hy lw ea
  have he : valueLE (words p m.succ).weight = W := payload_value _
  simp only [weightEnd,ea,hj,he] at hb
  have hc := emit_pass (p := p) (eps := eps) (K := K) b o j false
    (ys p eps K n i.val) (ys p eps K n i.val)
  have hv : weightWord p eps K n i.val < 2^(weightBits p n + 2) :=
    (weightWord_spec L heps hK i).2.2
  simp only [ys,digits_length,digits_value hv] at hc
  refine ⟨_,?_,((of_path ha).join hb).join (of_path hc)⟩
  change t ≤ wCost p eps K n+1 at ht
  change u+t+(W+2+1) ≤ Series.charge Series.one W 0+1+1+(W+2+1)+wCost p eps K n
  omega

def rowCap (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  Series.addTime n.bits + 1 + (nodeCap p eps K n + kCost p eps K n) + (weightCap p n + wCost p eps K n)

theorem row_pass (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {m : ℕ} (i : Fin (m+1))
    (x : Word) (hx : valueLE x = i.val + 1) (lx : x.length = (m+1).bits.length) :
    let n := m+1
    ∃ (t : ℕ) (j : Word), valueLE j = i.val ∧ j.length = n.bits.length ∧
      t ≤ rowCap p eps K n ∧ Pass p eps K
        (count (words p n) (suffixOut p eps K n (i.val+1)) x)
        (count (words p n) (suffixOut p eps K n i.val) j) t := by
  let n := m+1
  let b := words p n
  let o := suffixOut p eps K n (i.val+1)
  have hx' : 0 < x.length := by
    by_contra! hh
    rw [List.length_eq_zero_iff.mp (by omega : x.length = 0),valueLE] at hx
    omega
  obtain ⟨j,h,hj,hv⟩ := Series.dec_first x hx'
  rw [hx,show decide (i.val+1 = 0) = false by simp] at h
  have he : valueLE j = i.val := by have := hv (by omega); omega
  have h₀ := count_pass (p := p) (eps := eps) (K := K) (b := b) (o := o) false h
  obtain ⟨u,hu,ha⟩ := node_pass L heps hK i o j he (hj.trans lx)
  obtain ⟨v,hv,hb⟩ := weight_pass L heps hK i (appendTo true o (pack (xs p eps K n i.val))) j he (hj.trans lx)
  have ho : appendTo false (appendTo true o (pack (xs p eps K n i.val)))
      (pack (ys p eps K n i.val)) = suffixOut p eps K n i.val := by
    have hi : i.val < n := i.isLt
    simp only [appendTo,o,suffixOut,show n-i.val = n-(i.val+1)+1 by omega,table_next,
      if_true, Bool.false_eq_true,if_false]
  rw [ho] at hb
  have hpath := ((of_path h₀).join ha).join hb
  have hlen : Series.addTime x = Series.addTime n.bits := by rw [Series.addTime,Series.addTime,lx]
  rw [hlen] at hpath
  exact ⟨_,j,he,hj.trans lx,Nat.add_le_add (Nat.add_le_add le_rfl hu) hv,hpath⟩

def rowBudget (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  bitTicks p n + 1 + rowCap p eps K n + (Series.addTime n.bits + 1)

def extra (p : ℕ) (eps K : ℚ) (H : ℕ) :=
  Endpoint.paidKey p eps K H + Endpoint.cleaning true H + 1 +
    (Endpoint.fuel H false (Endpoint.weight (Endpoint.strength p eps K)).size +
      Endpoint.cleaning false H + 1)

def perRate (p : ℕ) (eps K : ℚ) :=
  Routed.perRate p eps K + extra p eps K (width p eps K)

theorem extra_scale (p : ℕ) (eps K : ℚ) (w u : ℕ) (hu : 1 ≤ u) :
    extra p eps K (w*u) ≤ extra p eps K w * u^2 := by
  have e (i j k l : ℕ) :
      1020*(i*(w*u))^2+(1020*(k*((i+1)*(w*u)))^2+
        (2*(k*((i+1)*(w*u)))+3)+((i+1)*(w*u)+1)+1)+(3*(w*u)+2*(i*(w*u))+6)+1+
      (1020*(j*(w*u))^2+(1020*(l*((j+1)*(w*u)))^2+(2*(w*u)+3)+1)+(3*(w*u)+2*(j*(w*u))+6)+1) ≤
      (1020*(i*w)^2+(1020*(k*((i+1)*w))^2+
        (2*(k*((i+1)*w))+3)+((i+1)*w+1)+1)+(3*w+2*(i*w)+6)+1+
      (1020*(j*w)^2+(1020*(l*((j+1)*w))^2+(2*w+3)+1)+(3*w+2*(j*w)+6)+1))*u^2 := by
    have h : u ≤ u^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hu
    nlinarith only [Nat.mul_le_mul_left (2*(k*((i+1)*w))+(i+1)*w+8*w+2*(i*w)+2*(j*w)) h,hu.trans h]
  exact e (Pair.coefficient true) (Pair.coefficient false) (Endpoint.keySize p eps K)
    (Endpoint.weight (Endpoint.strength p eps K)).size

theorem row_le {n : ℕ} (hn : 0 < n) (p : ℕ) (eps K : ℚ) :
    rowBudget p eps K n ≤ perRate p eps K * (n+2)^4 * Nat.clog 2 (n+2) := by
  have hl : 0 < Nat.clog 2 (n+2) := by
    by_contra! he
    have hh : n+2 ≤ 2^0 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp he
    omega
  have h := extra_scale p eps K (width p eps K) ((n+2)^2) (by show 0 < (n+2)^2; positivity)
  rw [← pow_mul,show 2*2 = 4 by rfl] at h
  have e : rowBudget p eps K n = Routed.rowBudget p eps K n +
      extra p eps K (bound p eps K n) := by
    unfold rowBudget rowCap Routed.rowBudget Routed.rowCap kCost wCost extra
    omega
  rw [e,perRate,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Routed.row_le hn p eps K) (h.trans (Nat.le_mul_of_pos_right _ hl))

theorem schedule (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {m : ℕ} (k : ℕ) (hk : k+1 ≤ m+1)
    (x : Word) (hx : valueLE x = k+1) (lx : x.length = (m+1).bits.length)
    (s : Control) (pre : ℕ) (hp : pre ≤ bitTicks p (m+1)+1)
    (front : Pass p eps K s
      (count (words p (m+1)) (suffixOut p eps K (m+1) (k+1)) x) pre) :
    let n := m+1
    ∃ ts : List ℕ, ts.length = k+1 ∧ (∀ t ∈ ts, t ≤ rowBudget p eps K n) ∧
      Pass p eps K s (.halt (suffixOut p eps K n 0)) ts.sum ∧
      ∀ i < k, ∃ y : Word, y.length = n.bits.length ∧ valueLE y = k-i ∧
        Pass p eps K s (count (words p n) (suffixOut p eps K n (k-i)) y)
          (ts.take (i+1)).sum := by
  dsimp only
  induction k generalizing s x pre with
  | zero =>
    obtain ⟨u,j,hj,lj,hu,ha⟩ := row_pass L heps hK (m := m) ⟨0,hk⟩ x hx lx
    obtain ⟨v,hv,hb⟩ := rows_pass L heps hK (m := m) 0 (Nat.zero_le _) j hj lj
    simp only [Nat.zero_mul,zero_add] at hb hv
    have hb := of_path hb
    have h := (front.join ha).join hb
    refine ⟨[pre+u+v],rfl,?_,by simpa only [List.sum_singleton] using h,
      fun i hi => by omega⟩
    intro t ht
    rw [List.mem_singleton] at ht
    unfold rowBudget
    omega
  | succ k ih =>
    obtain ⟨u,j,hj,lj,hu,ha⟩ := row_pass L heps hK (m := m) ⟨k+1,hk⟩ x hx lx
    let b := count (words p (m+1)) (suffixOut p eps K (m+1) (k+1)) j
    have idp : Pass p eps K b b 0 := ⟨rfl,fun _ hi => by omega⟩
    obtain ⟨ts,hl,hu',hb,hp'⟩ := ih (by omega) j hj lj b 0 (Nat.zero_le _) idp
    have h := front.join ha
    refine ⟨(pre+u)::ts,by rw [List.length_cons,hl],?_,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with e|e
      · unfold rowBudget; omega
      exact hu' t e
    · rw [List.sum_cons]
      exact h.join hb
    · intro i hi
      cases i with
      | zero =>
        refine ⟨j,lj,hj,?_⟩
        simpa only [List.take_succ_cons,List.take_zero,List.sum_singleton,Nat.sub_zero]
          using h
      | succ i =>
        obtain ⟨z,lz,hz,hp''⟩ := hp' i (by omega)
        rw [Nat.succ_sub_succ_eq_sub]
        refine ⟨z,lz,hz,?_⟩
        rw [List.take_succ_cons,List.sum_cons]
        exact h.join hp''

abbrev Pins (p : ℕ) (eps K : ℚ) := Bank × CircuitState p eps K

def openPins (p : ℕ) (eps K : ℚ) (setup : Fin 16 → Tape) (c0 : Tape) : Pins p eps K :=
  let a := Bank.mk c0 setup
  (a,.go (entry a))

def advance (u : Pins p eps K) : Pins p eps K := (u.1,step u.2)

def stopped (u : Pins p eps K) := finished u.2

def view (u : Pins p eps K) : D3MomentRecordTape.State :=
  match u.2 with
  | .go (.halt o) => .work u.1.c0 o .halt
  | _ => .start u.1.c0

theorem keeps (p : ℕ) (eps K : ℚ) (a : Bank) (i : ℕ) :
    advance^[i] (openPins p eps K a.setup a.c0) =
      (a,step^[i] (.go (entry a))) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    rfl

/-- The complete digit interpreter. Every segment ends at a row
boundary or the first halt; both kinds of endpoint are paid for. -/
theorem pins_spec (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {m : ℕ} {a : Bank} (h : Inputs a p (m+1)) :
    let n := m+1
    let init := openPins p eps K a.setup a.c0
    let f := @advance p eps K
    ∃ ts : List ℕ, ts.length = n ∧
      (∀ t ∈ ts, t ≤ perRate p eps K * (n+2)^4 * Nat.clog 2 (n+2)) ∧
      (∀ i < ts.sum, stopped (f^[i] init) = false) ∧
      stopped (f^[ts.sum] init) = true ∧
      view (f^[ts.sum] init) = terminal p eps K n a.c0 ∧
      (∀ i < m, ∃ y : Word, valueLE y = m-i ∧
        f^[(ts.take (i+1)).sum] init =
          (a,.go (count (words p n) (suffixOut p eps K n (m-i)) y))) := by
  obtain ⟨ts,hl,hu,ha,hp⟩ := schedule L heps hK (m := m) m le_rfl (m+1).bits
    (bits_spec _).1 rfl (entry a) _ le_rfl (of_path (start_pass h))
  dsimp only
  refine ⟨ts,hl,fun t ht => (hu t ht).trans (row_le (Nat.succ_pos _) p eps K),
    ?_,?_,?_,?_⟩
  · intro i hi
    rw [keeps]
    exact ha.2 i hi
  · rw [keeps,ha.1]; rfl
  · rw [keeps,ha.1,(inlet_spec p eps K h.1).2.2.2.2]; rfl
  · intro i hi
    obtain ⟨y,_,hy,hh⟩ := hp i hi
    exact ⟨y,hy,by rw [keeps,hh.1]⟩

/-- Same clocks as the pin interface, with the mutable state at exit
specified in full. No endpoint computation is supplied by the caller. -/
theorem run_spec (L : BosRead.Layout p) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    {a : Bank} {m : ℕ} (h : Inputs a p (m+1)) :
    let n := m+1
    let init := openPins p eps K a.setup a.c0
    ∃ ts : List ℕ, ts.length = n ∧
      (∀ t ∈ ts, t ≤ perRate p eps K * (n+2)^4 * Nat.clog 2 (n+2)) ∧
      First advance stopped init ts.sum (a,.go (.halt (suffixOut p eps K n 0))) ∧
      let out := view (advance^[ts.sum] init)
      out = terminal p eps K n a.c0 ∧
      decode n out = GeneratedLoaderMomentRecords.records p eps K m ∧
      SourcedReferenceLoader.EvaluationBounds p (decode n out)
        (ExponentialMomentNodes.momentNodes p eps K n)
        (ReferenceMomentWeights.momentWeights p eps K n)
        (DecodePrecisionSchedule.precision (nodeBits p n))
        (DecodePrecisionSchedule.precision (weightBits p n)) := by
  obtain ⟨ts,hl,hu,ha,_⟩ := schedule L heps hK (m := m) m le_rfl (m+1).bits
    (bits_spec _).1 rfl (entry a) _ le_rfl (of_path (start_pass h))
  dsimp only
  refine ⟨ts,hl,fun t ht => (hu t ht).trans (row_le (Nat.succ_pos _) p eps K),
    ⟨by rw [keeps,ha.1],rfl,?_⟩,?_,?_⟩
  · intro i hi
    rw [keeps]
    exact ha.2 i hi
  · rw [keeps,ha.1,(inlet_spec p eps K h.1).2.2.2.2]; rfl
  · rw [keeps,ha.1]
    have eq : view (p := p) (eps := eps) (K := K) (a,.go (.halt (suffixOut p eps K (m+1) 0))) =
        finalState p eps K (m+1) := by
      change D3MomentRecordTape.State.work a.c0 _ _ = _
      rw [h.1]
      rfl
    rw [eq,decoded_records L heps hK]
    exact ⟨rfl,GeneratedLoaderMomentRecords.generatedEvaluationBounds L heps hK⟩

/-- The common prefix agrees at *every* tick up to and including the
former first suspension. In particular no new initialization is needed
between the exponential and either endpoint procedure. -/
theorem shared_request (eps K : ℚ) {a : Bank} {m : ℕ} (h : Inputs a p (m+1)) :
    let n := m+1
    let init := openPins p eps K a.setup a.c0
    ∃ (t : ℕ) (j w x y : Word), t ≤ initialBound p eps K n ∧ valueLE j = m ∧
      First (native p eps K) pause (entry a) t (firstRequest p eps K n j w x y) ∧
      Series.interval w x y = lowerExp 1 0 (initialRate p eps K n) ∧
      advance^[t] init = (a,.go (firstRequest p eps K n j w x y)) ∧
      ∀ i ≤ t, advance^[i] init = (a,.go ((native p eps K)^[i] (entry a))) := by
  obtain ⟨t,j,w,x,y,ht,hj,first,hv,_⟩ := first_request_sized eps K h
  have e (i : ℕ) (hi : i ≤ t) :
      advance^[i] (openPins p eps K a.setup a.c0) = (a,.go ((native p eps K)^[i] (entry a))) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega),Function.iterate_succ_apply']
      have h₁ := first.2.2 i hi
      generalize (native p eps K)^[i] (entry a) = s at h₁ ⊢
      cases s <;> first | rfl | contradiction
  exact ⟨t,j,w,x,y,ht,hj,first,hv,by rw [e t le_rfl,first.1],e⟩

end Executed

end Digital
end Routed
end Configured
end Coconut.D3MomentRecordTape

/-! ## Arithmetic calls in the actual stack program

The source of the divider is the configuration reached by the signed
floor routine. In particular the sign is cleared for a zero product.
The intervening stack transfers have their own clock. -/
namespace Coconut.D3MomentRecordTape.Configured.Floor.Physical

open NoPECoefficientDivisionTM2Writeback (Sym)
open NoPECoefficientMultiplyOuter (outer)
open Turing
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def copyTicks (w k : List Bool) (z : List Unit) :=
  2*w.length + z.length + k.length + 4

def divider (w k : List Bool) (z : List Unit) (sm sx : Bool) :=
  Div.boot w (denominator k z) (xor sm sx && !w.isEmpty) false

/-- Pointwise cuts of the existing transfer. Each iteration in the
four phases moves at most one digit or changes the control. -/
theorem copy_to_boot (s : Bool) (w k : List Bool) (z : List Unit) :
    tick^[copyTicks w k z] (.rev ⟨s,k,z⟩ w []) =
      .div (Div.boot w (denominator k z) s false) := by
  have r (a : Args) (v t : List Bool) :
      tick^[v.length+1] (.rev a v t) = .push a (v.reverse ++ t) [] := by
    induction v generalizing t with
    | nil => rfl
    | cons b v ih =>
      rw [List.length_cons, Function.iterate_succ_apply, tick, ih,
        List.reverse_cons, List.append_assoc]
      rfl
  have p (a : Args) (v : List Bool) (ir : List Sym) :
      tick^[v.length+1] (.push a v ir) = .zeros a (v.reverse.map Sym.digit ++ ir) [] := by
    induction v generalizing ir with
    | nil => rfl
    | cons b v ih =>
      rw [List.length_cons, Function.iterate_succ_apply, tick, ih,
        List.reverse_cons, List.map_append, List.append_assoc]
      rfl
  have h (u : List Unit) (ir ql : List Sym) :
      tick^[u.length+1] (.zeros ⟨s,k,u⟩ ir ql) =
        .denom s k ir (List.replicate u.length (Sym.digit false) ++ ql) := by
    induction u generalizing ql with
    | nil => rfl
    | cons b u ih =>
      rw [List.length_cons, Function.iterate_succ_apply, tick, ih,
        List.replicate_succ', List.append_assoc]
      rfl
  have d (v : List Bool) (ir ql : List Sym) :
      tick^[v.length+1] (.denom s v ir ql) =
        .div (hand s ir (v.reverse.map Sym.digit ++ ql)) := by
    induction v generalizing ql with
    | nil => rfl
    | cons b v ih =>
      rw [List.length_cons, Function.iterate_succ_apply, tick, ih,
        List.reverse_cons, List.map_append, List.append_assoc]
      rfl
  rw [show copyTicks w k z = (k.length+1) + ((z.length+1) +
    ((w.reverse.length+1) + (w.length+1))) by unfold copyTicks; rw [List.length_reverse]; omega,
    Function.iterate_add_apply, Function.iterate_add_apply tick (z.length+1),
    Function.iterate_add_apply tick (w.reverse.length+1),
    r, List.append_nil, p, List.reverse_reverse, List.append_nil, h, List.append_nil, d, ← hand_eq]
  simp [denominator]

def startDiv (m x k : List Bool) (z : List Unit) :=
  Mul.clockTotal m x + 1 + copyTicks (product m x) k z

theorem split_time (m x k : List Bool) (z : List Unit) :
    time m x k z = startDiv m x k z + Div.prepClock (product m x) (denominator k z) := by
  simp only [startDiv,time,copyTicks]
  omega

theorem enter_div (m x k : List Bool) (z : List Unit) (sm sx : Bool) :
    tick^[startDiv m x k z] (beginOp m x sm sx k z) =
      .div (divider (product m x) k z sm sx) := by
  let u := Mul.enter (outer false false [] x m)
  let a : Args := ⟨xor sm sx,k,z⟩
  have run := mul_first m x
  have inMul (i : ℕ) (hi : i ≤ Mul.clockTotal m x) :
      tick^[i] (beginOp m x sm sx k z) = .mul a (mulNext^[i] u) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega), tick, if_neg, Function.iterate_succ_apply']
      change ¬ (mulNext^[i] (Mul.enter (outer false false [] x m))).l.isNone = true
      have live := run.2.2 i hi
      dsimp only at live
      rw [live]; decide
  rw [startDiv, Nat.add_comm, Function.iterate_add_apply, Function.iterate_succ_apply',
    inMul _ le_rfl]
  unfold u
  rw [run.1]
  exact copy_to_boot _ _ _ _

theorem division_cut {m x k : List Bool} {z : List Unit} {sm sx : Bool} {d : Div.Cfg}
    (actual : First tick done (beginOp m x sm sx k z) (time m x k z) (.div d)) :
    First divNext (fun v => v.l.isNone) (divider (product m x) k z sm sx)
      (Div.prepClock (product m x) (denominator k z)) d := by
  let b := divider (product m x) k z sm sx
  let a := beginOp m x sm sx k z
  have cut (i : ℕ) : tick^[startDiv m x k z+i] a = .div (divNext^[i] b) := by
    induction i with
    | zero => exact enter_div m x k z sm sx
    | succ i ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      rfl
  rw [split_time] at actual
  refine ⟨Core.div.inj ((cut _).symm.trans actual.1), actual.2.1, ?_⟩
  intro i hi
  have live := actual.2.2 (startDiv m x k z+i) (Nat.add_lt_add_left hi _)
  rw [show beginOp m x sm sx k z = a from rfl, cut] at live
  exact live

open NativeStackCompiler (Segment Installed Separate boolCodec symCodec encode store
  first_return follow_getD primitiveCount)
open C7R6StackTable (Program run)
open NoPECoefficientMultiplyCarry (Reg)

theorem mul_bound (l : NoPECoefficientMultiplyNormalize.Label) :
    primitiveCount (Mul.table l) ≤ 8 := by
  have eq (q : NoPECoefficientMultiplyNormalize.Instr) :
      primitiveCount q = NoPECoefficientMultiplyNormalize.primitiveCount q := by
    induction q <;> simp_all only [primitiveCount, NoPECoefficientMultiplyNormalize.primitiveCount]
  rw [eq]
  exact NoPECoefficientMultiplyNormalize.bounded_table l

theorem div_bound (l : NoPECoefficientDivisionTM2Prep.PC) :
    primitiveCount (Div.code l) ≤ 6 := by
  have eq (q : NoPECoefficientDivisionTM2Prep.Stmt) :
      primitiveCount q = NoPECoefficientDivisionTM2Prep.primitiveCount q := by
    induction q <;> simp_all only [primitiveCount, NoPECoefficientDivisionTM2Prep.primitiveCount]
  rw [eq]
  exact NoPECoefficientDivisionTM2Prep.bounded_code l

variable {q r : ℕ} {P : Program q 4 r}
  {mp : NoPECoefficientMultiplyCarry.Port ↪ Fin r} {mc : NativeStackCompiler.PC Mul.table ↪ Fin q} {mr : Reg → Fin q}
  {dp : Div.Port ↪ Fin r} {dc : NativeStackCompiler.PC Div.code ↪ Fin q}
  {dr : NoPECoefficientDivisionTM2Cursor.Reg → Fin q}

/-- The product call also applies directly at the raw multiplication
gate. The returned port bank includes the surviving multiplier. -/
theorem product_return (inst : Installed boolCodec Mul.table mp mc mr P)
    (sep : Separate Mul.table mc mr) (base : NativeStackCompiler.Bank r)
    (m x : List Bool) :
    let a := Mul.enter (outer false false [] x m)
    let b := Mul.phase none [] x (product m x)
    let start := encode boolCodec Mul.table mp mc mr base a
    ∃ t, Mul.clockTotal m x ≤ t ∧ t ≤ 16 * Mul.clockTotal m x ∧
      Segment P mp mc start ⟨mr b.var, store boolCodec mp base b.stk⟩ t ∧
      ∀ i < t, ∀ v, (run P start i).pc ≠ mr v := by
  have first := mul_first m x
  have h : mulNext = fun s => (TM2.step Mul.table s).getD s := by
    funext s
    exact refreshMul_eq _
  rw [h] at first
  have tr := follow_getD Mul.table (Mul.enter (outer false false [] x m))
    (Mul.clockTotal m x) (by
      intro i hi eq
      have bad := first.2.2 i hi
      dsimp only at bad
      rw [eq] at bad
      contradiction)
  rw [first.1] at tr
  exact first_return boolCodec mr inst sep mul_bound base tr rfl

/-- The entry of this call comes from the very same signed operation,
after moving the product and adding the low zeros of its denominator. -/
theorem division_return (inst : Installed symCodec Div.code dp dc dr P)
    (sep : Separate Div.code dc dr) (base : NativeStackCompiler.Bank r)
    {m x k : List Bool} {z : List Unit} {sm sx : Bool} {d : Div.Cfg}
    (actual : First tick done (beginOp m x sm sx k z) (time m x k z) (.div d)) :
    let a := divider (product m x) k z sm sx
    let start := encode symCodec Div.code dp dc dr base a
    let cost := Div.prepClock (product m x) (denominator k z)
    ∃ t, cost ≤ t ∧ t ≤ 12 * cost ∧
      Segment P dp dc start ⟨dr d.var, store symCodec dp base d.stk⟩ t ∧
      ∀ i < t, ∀ v, (run P start i).pc ≠ dr v := by
  have first := division_cut actual
  have h : divNext = fun s => (TM2.step Div.code s).getD s := by
    funext s
    exact refreshDiv_eq _
  rw [h] at first
  have tr := follow_getD Div.code (divider (product m x) k z sm sx)
    (Div.prepClock (product m x) (denominator k z)) (by
      intro i hi eq
      have bad := first.2.2 i hi
      dsimp only at bad
      rw [eq] at bad
      contradiction)
  rw [first.1] at tr
  exact first_return symCodec dr inst sep div_bound base tr (Option.isNone_iff_eq_none.mp first.2.1)

open C7R6StackTable (Config Rule Act step instruction run_add)
open NativeStackCompiler (wire low store_at store_away)

/-- The product port is reused as the numerator. A bool digit and a
divider digit have exactly the same single-cell encoding. -/
theorem wire_digits (x : List Bool) :
    wire symCodec (x.map Sym.digit) = wire boolCodec x := by
  induction x with
  | nil => rfl
  | cons b x ih => rw [List.map_cons,NativeStackCompiler.wire_cons,ih]; rfl

theorem wire_bits (x : List Bool) : wire boolCodec x = x.map low := by
  induction x with
  | nil => rfl
  | cons b x ih => rw [NativeStackCompiler.wire_cons,ih]; rfl

abbrev Tops (r : ℕ) := Fin r → Option (Fin 4)

def tops (s : NativeStackCompiler.Bank r) : Tops r := fun i => (s i).head?

def shiftRule (src dst : Fin r) (here : Fin q) (exit : Tops r → Fin q)
    (head : Tops r) : Rule q 4 r :=
  match head src with
  | none => ⟨exit head, fun _ => .keep⟩
  | some a => ⟨here,fun i => if i = src then .pop else if i = dst then .push a else .keep⟩

def shifted (s : NativeStackCompiler.Bank r) (src dst : Fin r) :=
  Function.update (Function.update s src []) dst ((s src).reverse ++ s dst)

/-- A single installed row moves a whole stack, charging one step per
symbol plus one for dispatch. Other ports are never used as scratch. -/
theorem shift_run {src dst : Fin r} {here : Fin q} {exit : Tops r → Fin q}
    (neq : src ≠ dst)
    (install : ∀ h, P.table here h = some (shiftRule src dst here exit h))
    (s : NativeStackCompiler.Bank r) :
    let f := shifted s src dst
    run P ⟨here,s⟩ ((s src).length+1) = ⟨exit (tops f),f⟩ ∧
    (∀ j < (s src).length+1, (run P ⟨here,s⟩ j).pc = here) ∧
    ∀ j ≤ (s src).length+1, ∀ i, i ≠ src → i ≠ dst →
      (run P ⟨here,s⟩ j).stacks i = s i := by
  dsimp only
  generalize hh : s src = w
  induction w generalizing s with
  | nil =>
    have same : shifted s src dst = s := by
      funext i
      by_cases hs : i = src
      · subst i; simp [shifted,neq,hh]
      by_cases hd : i = dst
      · subst i; simp [shifted,hh]
      simp [shifted,hs,hd]
    have out : run P ⟨here,s⟩ 1 = ⟨exit (tops s),s⟩ := by
      change C7R6StackTable.step P ⟨here,s⟩ = _
      rw [C7R6StackTable.step,instruction,install]
      simp only [shiftRule,hh,List.head?_nil]
      rfl
    refine ⟨by rw [same]; exact out,?_,?_⟩
    · intro j hj
      change j < 1 at hj
      interval_cases j
      rfl
    intro j hj i _ _
    change j ≤ 1 at hj
    interval_cases j
    · rfl
    · rw [out]
  | cons a w ih =>
    let u := Function.update (Function.update s src w) dst (a :: s dst)
    have us : u src = w := by simp [u,neq]
    have ud : u dst = a :: s dst := by simp [u]
    have other (i : Fin r) (hs : i ≠ src) (hd : i ≠ dst) : u i = s i :=
      by simp [u,hs,hd]
    have step₁ : C7R6StackTable.step P ⟨here,s⟩ = ⟨here,u⟩ := by
      rw [C7R6StackTable.step,instruction,install]
      simp only [shiftRule,hh,List.head?_cons]
      congr 1
      funext i
      by_cases hs : i = src
      · subst i; simp [hh,us,Act.apply]
      by_cases hd : i = dst
      · subst i; simp [hs,ud,Act.apply]
      simp [hs,hd,other i hs hd,Act.apply]
    have eq : shifted u src dst = shifted s src dst := by
      funext i
      by_cases hs : i = src
      · subst i; simp [shifted,neq]
      by_cases hd : i = dst
      · subst i; simp [shifted,us,ud,hh,List.reverse_cons]
      simp [shifted,hs,hd,other i hs hd]
    have h := ih u us
    rw [eq] at h
    have more (j : ℕ) : run P ⟨here,s⟩ (j+1) = run P ⟨here,u⟩ j :=
      by rw [run,Function.iterate_succ_apply,step₁]; rfl
    refine ⟨by rw [List.length_cons,more]; exact h.1,?_,?_⟩
    · intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        rw [more]
        exact h.2.1 j (by rw [List.length_cons] at hj; omega)
    intro j hj i hs hd
    cases j with
    | zero => rfl
    | succ j =>
      rw [more]
      exact (h.2.2 j (by rw [List.length_cons] at hj; omega) i hs hd).trans (other i hs hd)

/-- Two additional dispatch rows, independent of the word lengths. -/
structure Bus (q r : ℕ) where
  shift : Fin r
  coeff : Fin r
  sign : Fin r
  loadBits : Fin q

def target (B : Bus q r) (dp : Div.Port ↪ Fin r)
    (dc : NativeStackCompiler.PC Div.code ↪ Fin q)
    (top : Tops r) : Fin q :=
  dc (NativeStackCompiler.entry Div.code (.inl .boot)
    ⟨false,false,(top B.sign).isSome && (top (dp .ir)).isSome,false,none⟩)

def Loaded (P : Program q 4 r) (B : Bus q r) (dp : Div.Port ↪ Fin r)
    (dc : NativeStackCompiler.PC Div.code ↪ Fin q) (here : Fin q) : Prop :=
  (∀ h, P.table here h = some (shiftRule B.shift (dp .ql) here (fun _ => B.loadBits) h)) ∧
  ∀ h, P.table B.loadBits h =
    some (shiftRule B.coeff (dp .ql) B.loadBits (target B dp dc) h)

def fed (B : Bus q r) (dp : Div.Port ↪ Fin r) (s : NativeStackCompiler.Bank r) :=
  shifted (shifted s B.shift (dp .ql)) B.coeff (dp .ql)

/-- Both dispatches preserve the unselected ports. The divider reads
the aliased product without sending it back and forth. -/
theorem feed_run {B : Bus q r} {here : Fin q}
    (load : Loaded P B dp dc here)
    (zc : B.shift ≠ B.coeff)
    (zq : B.shift ≠ dp .ql) (cq : B.coeff ≠ dp .ql)
    (s : NativeStackCompiler.Bank r) :
    let y := fed B dp s
    let t := (s B.shift).length+1 + ((s B.coeff).length+1)
    run P ⟨here,s⟩ t = ⟨target B dp dc (tops y),y⟩ ∧
    (∀ i < t, (run P ⟨here,s⟩ i).pc = here ∨ (run P ⟨here,s⟩ i).pc = B.loadBits) ∧
    ∀ j ≤ t, ∀ i, i ≠ B.shift → i ≠ B.coeff → i ≠ dp .ql →
      (run P ⟨here,s⟩ j).stacks i = s i := by
  let u := shifted s B.shift (dp .ql)
  have h := shift_run zq load.1 s
  have g := shift_run cq load.2 u
  have ec : u B.coeff = s B.coeff := by simp [u,shifted,zc.symm,cq]
  dsimp only at g ⊢
  rw [ec] at g
  refine ⟨by rw [run_add,h.1]; exact g.1,?_,?_⟩
  · intro i hi
    by_cases li : i < (s B.shift).length+1
    · exact Or.inl (h.2.1 i li)
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt li)
      rw [run_add,h.1]
      exact Or.inr (g.2.1 j (by omega))
  · intro j hj i iz ic iq
    by_cases lj : j ≤ (s B.shift).length+1
    · exact h.2.2 j lj i iz iq
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : (s B.shift).length+1 ≤ j)
      rw [run_add,h.1]
      exact (g.2.2 l (by omega) i ic iq).trans (by simp [u,shifted,iz,iq])

/-- The three argument ports are external to both arithmetic tables.
The only shared lane is the unaltered product. -/
structure Layout (B : Bus q r) (mp : NoPECoefficientMultiplyCarry.Port ↪ Fin r)
    (dp : Div.Port ↪ Fin r) : Prop where
  aliasOut : dp .ir = mp .out
  other : ∀ i, i ≠ .ir → ∀ j, mp j ≠ dp i
  sz : B.sign ≠ B.shift
  sc : B.sign ≠ B.coeff
  zc : B.shift ≠ B.coeff
  mulAway : ∀ j, mp j ≠ B.shift ∧ mp j ≠ B.coeff ∧ mp j ≠ B.sign
  divAway : ∀ i, dp i ≠ B.shift ∧ dp i ≠ B.coeff ∧ dp i ≠ B.sign

def Arguments (B : Bus q r) (dp : Div.Port ↪ Fin r) (base : NativeStackCompiler.Bank r)
    (k : List Bool) (z : List Unit) (neg : Bool) : Prop :=
  base B.shift = List.replicate z.length (low false) ∧
  base B.coeff = wire boolCodec k ∧ (base B.sign).head?.isSome = neg ∧
  ∀ i, i ≠ .ir → base (dp i) = []

noncomputable def afterMul (mp : NoPECoefficientMultiplyCarry.Port ↪ Fin r)
    (base : NativeStackCompiler.Bank r) (x w : List Bool) :=
  store boolCodec mp base (Mul.phase none [] x w).stk

theorem after_args {B : Bus q r} (layout : Layout B mp dp)
    {base : NativeStackCompiler.Bank r} {k w x : List Bool} {z : List Unit} {neg : Bool}
    (ha : Arguments B dp base k z neg) :
    Arguments B dp (afterMul mp base x w) k z neg ∧
      afterMul mp base x w (dp .ir) = wire boolCodec w := by
  unfold afterMul
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rw [store_away _ _ _ _ _ (fun j => (layout.mulAway j).1)]; exact ha.1
  · rw [store_away _ _ _ _ _ (fun j => (layout.mulAway j).2.1)]; exact ha.2.1
  · rw [store_away _ _ _ _ _ (fun j => (layout.mulAway j).2.2)]; exact ha.2.2.1
  · intro i hi
    rw [store_away _ _ _ _ _ (layout.other i hi)]
    exact ha.2.2.2 i hi
  · rw [layout.aliasOut,store_at]; rfl

theorem fed_eq {B : Bus q r} (layout : Layout B mp dp)
    (dc : NativeStackCompiler.PC Div.code ↪ Fin q)
    (dr : NoPECoefficientDivisionTM2Cursor.Reg → Fin q)
    {s : NativeStackCompiler.Bank r} {k w : List Bool} {z : List Unit} {sm sx : Bool}
    (args : Arguments B dp s k z (xor sm sx)) (prod : s (dp .ir) = wire boolCodec w) :
    let y := fed B dp s
    (⟨target B dp dc (tops y),y⟩ : Config q 4 r) =
      encode symCodec Div.code dp dc dr y (divider w k z sm sx) := by
  let y := fed B dp s
  have off (i : Div.Port) (hi : i ≠ .ql) : y (dp i) = s (dp i) := by
    have ne : dp i ≠ dp .ql := fun h => hi (dp.injective h)
    simp [y,fed,shifted,ne,(layout.divAway i).1,(layout.divAway i).2.1]
  have sign : y B.sign = s B.sign := by
    simp [y,fed,shifted,layout.sz,layout.sc,(layout.divAway .ql).2.2.symm]
  have sign' : (tops y B.sign).isSome = xor sm sx := by
    rw [tops,sign]; exact args.2.2.1
  have num : y (dp .ir) = wire boolCodec w := (off _ (by decide)).trans prod
  have num' : (tops y (dp .ir)).isSome = !w.isEmpty := by
    rw [tops,num,wire_bits]
    cases w <;> rfl
  have den : y (dp .ql) = wire boolCodec (denominator k z) := by
    simp only [y,fed,shifted,Function.update_self,Function.update_of_ne
      (layout.divAway .ql).2.1.symm,Function.update_of_ne layout.zc.symm,args.1,args.2.1,
      args.2.2.2 .ql (by decide),List.append_nil, List.reverse_replicate]
    simp [wire_bits,denominator]
  change (⟨target B dp dc (tops y),y⟩ : Config q 4 r) = _
  unfold encode
  congr 1
  · rw [target,sign',num']; rfl
  · funext i
    by_cases hi : ∃ j, dp j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [store_at]
      cases j with
      | ir => exact num.trans (wire_digits w).symm
      | ql => exact den.trans (wire_digits (denominator k z)).symm
      | _ => exact (off _ (by decide)).trans (args.2.2.2 _ (by decide))
    · exact (store_away _ _ _ _ _ (not_exists.mp hi)).symm

/-- All addresses that must be preserved when the old table is embedded
in a table with extra parallel stores. Return labels of the division
remain freely selectable by the caller. -/
def Active (B : Bus q r) (mc : NativeStackCompiler.PC Mul.table ↪ Fin q)
    (mr : Reg → Fin q) (dc : NativeStackCompiler.PC Div.code ↪ Fin q) (i : Fin q) :=
  (∃ a, i = mc a) ∨ i = mr ⟨false,false,none,none⟩ ∨ i = B.loadBits ∨ ∃ a, i = dc a

/-- From the actual multiplier entry to the division return
in one program. Only the two transfer rows are new. The per-tick bound
includes all transfer steps. -/
theorem floor_path {B : Bus q r} (layout : Layout B mp dp)
    (mul : Installed boolCodec Mul.table mp mc mr P) (ms : Separate Mul.table mc mr)
    (load : Loaded P B dp dc (mr ⟨false,false,none,none⟩))
    (div : Installed symCodec Div.code dp dc dr P) (ds : Separate Div.code dc dr)
    {base : NativeStackCompiler.Bank r} {m x k : List Bool} {z : List Unit} {sm sx : Bool}
    {d : Div.Cfg} (args : Arguments B dp base k z (xor sm sx))
    (actual : First tick done (beginOp m x sm sx k z) (time m x k z) (.div d)) :
    let start := encode boolCodec Mul.table mp mc mr base
      (Mul.enter (outer false false [] x m))
    let bank := fed B dp (afterMul mp base x (product m x))
    let finish : Config q 4 r := ⟨dr d.var, store symCodec dp bank d.stk⟩
    ∃ t, t ≤ 16 * time m x k z ∧ run P start t = finish ∧
      (∀ j < t, Active B mc mr dc (run P start j).pc) ∧
      (∀ j ≤ t, ∀ i, (∀ u, mp u ≠ i) → (∀ u, dp u ≠ i) →
        i ≠ B.shift → i ≠ B.coeff → (run P start j).stacks i = base i) := by
  let start := encode boolCodec Mul.table mp mc mr base
    (Mul.enter (outer false false [] x m))
  let mid := afterMul mp base x (product m x)
  let a : Config q 4 r := ⟨mr ⟨false,false,none,none⟩,mid⟩
  let bank := fed B dp mid
  let b := encode symCodec Div.code dp dc dr bank (divider (product m x) k z sm sx)
  let len := z.length+1+(k.length+1)
  obtain ⟨u,_,hu,first,_⟩ := product_return mul ms base m x
  have e₁ : run P start u = a := first.1
  obtain ⟨ha,prod⟩ := after_args (x := x) (w := product m x) layout args
  have feed := feed_run load layout.zc (layout.divAway .ql).1.symm
    (layout.divAway .ql).2.1.symm mid
  have len_eq : (mid B.shift).length+1+((mid B.coeff).length+1) = len := by
    unfold mid
    rw [ha.1,ha.2.1,wire_bits,List.length_replicate,List.length_map]
  dsimp only at feed
  rw [len_eq] at feed
  have e₂ : run P a len = b := feed.1.trans (fed_eq layout dc dr ha prod)
  obtain ⟨v,_,hv,last,_⟩ := division_return div ds bank actual
  have em (i : ℕ) : run P start (u+i) = run P a i := by rw [run_add,e₁]
  have ed (i : ℕ) : run P start (u+len+i) = run P b i := by rw [run_add,em,e₂]
  refine ⟨u+len+v,?_,by rw [ed]; exact last.1,?_,?_⟩
  · simp only [split_time,startDiv,copyTicks]
    unfold len
    omega
  · intro j hj
    by_cases jm : j < u
    · exact Or.inl (first.2.1 j jm).1
    by_cases jf : j < u+len
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt jm)
      rw [em]
      rcases feed.2.1 l (by omega) with e|e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt jf)
    rw [ed]
    exact Or.inr (Or.inr (Or.inr (last.2.1 l (by omega)).1))
  · intro j hj i hm hd iz ic
    have left (l : ℕ) (hl : l ≤ u) : (run P start l).stacks i = base i :=
      (first.2.2 l hl i hm).trans (store_away _ _ _ _ _ hm)
    by_cases jm : j ≤ u
    · exact left j jm
    have ea : a.stacks i = base i := by rw [← e₁]; exact left u le_rfl
    have middle (l : ℕ) (hl : l ≤ len) : (run P a l).stacks i = base i :=
      (feed.2.2 l hl i iz ic (hd .ql).symm).trans ea
    by_cases jf : j ≤ u+len
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : u ≤ j)
      rw [em]
      exact middle l (by omega)
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : u+len ≤ j)
    rw [ed]
    have eb : b.stacks i = base i := by rw [← e₂]; exact middle len le_rfl
    exact (last.2.2 l (by omega) i hd).trans eb

/-! A closed instance with 13 physical stacks. None of its addresses
or constants depends on the input lengths. -/
namespace Standalone
noncomputable section

abbrev MP := NoPECoefficientMultiplyCarry.Port
abbrev DR := NoPECoefficientDivisionTM2Cursor.Reg
abbrev M := NativeStackCompiler.PC Mul.table
abbrev D := NativeStackCompiler.PC Div.code
abbrev Address := M ⊕ Bool ⊕ D ⊕ DR
abbrev count := Fintype.card Address

def number := Fintype.equivFin Address
def mulPC : M ↪ Fin count := Function.Embedding.inl.trans number.toEmbedding
def divPC : D ↪ Fin count where
  toFun u := number (.inr (.inr (.inl u)))
  inj' := by intro a b h; simpa using h

def mulRet (_ : Reg) := number (.inr (.inl false))
def divRet (v : DR) := number (.inr (.inr (.inr v)))

def mulPort : MP ↪ Fin 13 where
  toFun
    | .x => 0
    | .y => 1
    | .save => 2
    | .out => 3
    | .keep => 4
  inj' := by intro a b; cases a <;> cases b <;> decide

def divPort : Div.Port ↪ Fin 13 where
  toFun
    | .rl => 5
    | .rr => 6
    | .il => 7
    | .ir => 3
    | .ql => 8
    | .qr => 9
  inj' := by intro a b; cases a <;> cases b <;> decide

def bus : Bus count 13 := ⟨10,11,12,number (.inr (.inl true))⟩

theorem layout : Layout bus mulPort divPort where
  aliasOut := rfl
  other := by intro i hi j; cases i <;> cases j <;> first | contradiction | decide
  sz := by change (12:Fin 13) ≠ 10; decide
  sc := by change (12:Fin 13) ≠ 11; decide
  zc := by change (10:Fin 13) ≠ 11; decide
  mulAway := by intro j; cases j <;> decide
  divAway := by intro i; cases i <;> decide

def table : Address → Tops 13 → Option (Rule count 4 13)
  | .inl i, h => some (NativeStackCompiler.rule boolCodec Mul.table mulPort mulPC mulRet i h)
  | .inr (.inl false), h =>
    some (shiftRule bus.shift (divPort .ql) (mulRet ⟨false,false,none,none⟩)
      (fun _ => bus.loadBits) h)
  | .inr (.inl true), h =>
    some (shiftRule bus.coeff (divPort .ql) bus.loadBits (target bus divPort divPC) h)
  | .inr (.inr (.inl i)), h =>
    some (NativeStackCompiler.rule symCodec Div.code divPort divPC divRet i h)
  | .inr (.inr (.inr _)), _ => none

def program : Program count 4 13 := ⟨fun i => table (number.symm i)⟩

theorem mul_installed : Installed boolCodec Mul.table mulPort mulPC mulRet program := by
  intro i h
  change table (number.symm (number (.inl i))) h = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem div_installed : Installed symCodec Div.code divPort divPC divRet program := by
  intro i h
  change table (number.symm (number (.inr (.inr (.inl i))))) h = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem load_installed : Loaded program bus divPort divPC (mulRet ⟨false,false,none,none⟩) := by
  constructor
  · intro h
    change table (number.symm (number (.inr (.inl false)))) h = _
    rw [Equiv.symm_apply_apply]
    rfl
  · intro h
    change table (number.symm (number (.inr (.inl true)))) h = _
    rw [Equiv.symm_apply_apply]
    rfl

theorem mul_separate : Separate Mul.table mulPC mulRet := by
  intro i v h
  cases number.injective (show number (.inl i) = number (.inr (.inl false)) from h)

theorem div_separate : Separate Div.code divPC divRet := by
  intro i v h
  cases number.injective (show number (.inr (.inr (.inl i))) =
    number (.inr (.inr (.inr v))) from h)

def input (k : List Bool) (z : List Unit) (neg : Bool) : NativeStackCompiler.Bank 13 :=
  fun i => if i = 10 then List.replicate z.length (low false)
    else if i = 11 then wire boolCodec k
    else if i = 12 && neg then [low true] else []

theorem args (k : List Bool) (z : List Unit) (neg : Bool) :
    Arguments bus divPort (input k z neg) k z neg := by
  refine ⟨rfl,rfl,?_,?_⟩
  · cases neg <;> rfl
  · intro i hi
    cases i <;> first | contradiction | rfl

def initial (m x k : List Bool) (z : List Unit) (sm sx : Bool) :=
  encode boolCodec Mul.table mulPort mulPC mulRet (input k z (xor sm sx))
    (Mul.enter (outer false false [] x m))

theorem active_not_ret (i : Fin count) (h : Active bus mulPC mulRet divPC i) (v : DR) :
    i ≠ divRet v := by
  rcases h with ⟨j,rfl⟩|rfl|rfl|⟨j,rfl⟩
  · intro e
    cases number.injective (show number (.inl j) = number (.inr (.inr (.inr v))) from e)
  · intro e
    cases number.injective (show number (.inr (.inl false)) = number (.inr (.inr (.inr v))) from e)
  · intro e
    cases number.injective (show number (.inr (.inl true)) = number (.inr (.inr (.inr v))) from e)
  · exact div_separate j v

theorem halt_at (v : DR) (s : NativeStackCompiler.Bank 13) :
    C7R6StackTable.halted program ⟨divRet v,s⟩ := by
  change table (number.symm (number (.inr (.inr (.inr v))))) (tops s) = none
  rw [Equiv.symm_apply_apply]
  rfl


theorem active_not_halt (x : Config count 4 13)
    (h : Active bus mulPC mulRet divPC x.pc) : ¬ C7R6StackTable.halted program x := by
  unfold C7R6StackTable.halted instruction
  rcases h with ⟨i,e⟩|e|e|⟨i,e⟩
  · rw [e,mul_installed i]; intro eq; contradiction
  · rw [e,load_installed.1]; intro eq; contradiction
  · rw [e,load_installed.2]; intro eq; contradiction
  · rw [e,div_installed i]; intro eq; contradiction

/-- One program and one physical trace for both arithmetic tables.
All three groups per instruction are included. The isolated program
halts at the label selected by the returned divider register. -/
theorem from_stop {m x k : List Bool} {z : List Unit} {sm sx : Bool} {d : Div.Cfg}
    (actual : First tick done (beginOp m x sm sx k z) (time m x k z) (.div d)) :
    let a := initial m x k z sm sx
    ∃ t, t ≤ 16 * time m x k z ∧
      (∀ i < t, ¬ C7R6StackTable.halted program (run program a i) ∧
        ∀ v, (run program a i).pc ≠ divRet v) ∧
      C7R6StackTable.halted program (run program a t) ∧
      (run program a t).pc = divRet d.var ∧
      (∀ j, (run program a t).stacks (divPort j) = wire symCodec (d.stk j)) ∧
      (NativeStackCompiler.passes program t).length ≤ 48 * time m x k z ∧
      Groups.run (NativeStackCompiler.passes program t) (C7R6StackTable.pack a 0) =
        C7R6StackTable.pack (run program a t) 0 := by
  intro a
  obtain ⟨t,fee,endpt,early,_⟩ := floor_path layout mul_installed mul_separate load_installed
    div_installed div_separate (args k z (xor sm sx)) actual
  have live (i : ℕ) (hi : i < t) :=
    active_not_halt (run program a i) (early i hi)
  refine ⟨t,fee,fun i hi => ⟨live i hi,active_not_ret _ (early i hi)⟩,?_,?_,?_,?_,
    NativeStackCompiler.passes_run program a t live⟩
  · unfold a initial
    rw [endpt]
    exact halt_at _ _
  · unfold a initial
    rw [endpt]
  · intro j
    unfold a initial
    rw [endpt]
    exact store_at _ _ _ _ j
  · rw [NativeStackCompiler.passes_length]
    omega

/-- Signed Euclidean quotient, including negative nonintegral products.
The only nonzero requirement is the unsigned denominator word. -/
theorem signed_run (m x k : List Bool) (z : List Unit) (a b : ℤ)
    (hm : F4ReciprocalBitStream.valueLE m.reverse = a.natAbs)
    (hx : F4ReciprocalBitStream.valueLE x = b.natAbs)
    (hk : 0 < F4ReciprocalBitStream.valueLE k) :
    let init := initial m x k z (decide (a<0)) (decide (b<0))
    ∃ t v w, (∀ i < t, ¬ C7R6StackTable.halted program (run program init i)) ∧
      C7R6StackTable.halted program (run program init t) ∧
      (run program init t).pc = divRet v ∧
      (run program init t).stacks (divPort .qr) = wire boolCodec w ∧
      (run program init t).stacks (divPort .ql) = [] ∧
      NoPECoefficientDivisionWriteback.decode v.a w =
        (a*b).fdiv ((F4ReciprocalBitStream.valueLE k : ℤ)*2^z.length) ∧
      (NativeStackCompiler.passes program t).length ≤ 48 * time m x k z ∧
      Groups.run (NativeStackCompiler.passes program t) (C7R6StackTable.pack init 0) =
        C7R6StackTable.pack (run program init t) 0 := by
  obtain ⟨d,w,run,hq,hl,_,decode⟩ := floor_first m x k z a b hm hx hk
  obtain ⟨t,_,before,stop,label,ports,cost,phys⟩ := from_stop run
  refine ⟨t,d.var,w,fun i hi => (before i hi).1,stop,label,?_,?_,decode,cost,phys⟩
  · rw [ports,hq,wire_digits]
  · rw [ports,hl]; rfl

/-- Both round-down and round-up endpoint gates use the same concrete
clock and program as the signed floor. -/
theorem quotient_gate (up : Bool) (x y : List Bool) (hy : 0 < F4ReciprocalBitStream.valueLE y) :
    let init := initial [true] x y [] up false
    ∃ t w, (∀ i < t, ¬ C7R6StackTable.halted program (run program init i)) ∧
      C7R6StackTable.halted program (run program init t) ∧
      (run program init t).stacks (divPort .qr) = wire boolCodec w ∧
      F4ReciprocalBitStream.valueLE w = Routed.Digital.TapeDiv.value up
        (F4ReciprocalBitStream.valueLE x) (F4ReciprocalBitStream.valueLE y) ∧
      (NativeStackCompiler.passes program t).length ≤ 48 * time [true] x y [] ∧
      Groups.run (NativeStackCompiler.passes program t) (C7R6StackTable.pack init 0) =
        C7R6StackTable.pack (run program init t) 0 := by
  obtain ⟨d,w,h,hw,hv,_⟩ := Routed.Digital.TapeDiv.computed up x y hy
  obtain ⟨t,_,before,stop,_,ports,cost,phys⟩ := from_stop (m := [true]) (x := x) (k := y)
    (z := []) (sm := up) (sx := false) h
  exact ⟨t,w,fun i hi => (before i hi).1,stop,
    (ports .qr).trans (by rw [hw,wire_digits]),hv,cost,phys⟩

end
end Standalone
end Coconut.D3MomentRecordTape.Configured.Floor.Physical
