import Coconut.Stack
import Coconut.F4HornerReplay

/-! A local fixed affine/ReLU construction on the native base-10 stack.
It assumes its quotient digits are already in the encoded stack. No global
state, normalized hidden carrier, KV cache or finite grid is modeled here. -/
namespace Coconut.F4EncodedPopGate
open Coconut

def glyph (b : Bool) : Fin 4 := if b then 1 else 0

noncomputable def encode (bits : List Bool) : ℝ :=
  Stack.encode (bits.map glyph)

/-- The first stage reads the two occupied top tags. On valid binary
inputs their sum is the continuation flag and the second tag is the bit. -/
noncomputable def zeroTag (s : ℝ) : ℝ := Stack.detector 4 1 s
noncomputable def oneTag (s : ℝ) : ℝ := Stack.detector 4 2 s

structure Output where
  stack : ℝ
  digit : ℝ
  active : ℝ
  accum : ℝ

/-- Both stages have fixed affine/ReLU formulas: the two Stack detectors
are differences of clips; the last two nonlinear gates update y only
when a top digit exists. In particular, empty is not interpreted as 0. -/
noncomputable def run (s A y : ℝ) : Output :=
  let z := zeroTag s
  let o := oneTag s
  let active := z + o
  ⟨10*s-z-2*o, o, active, y + (relu (A+o-1) - relu (y+active-1))/2⟩

noncomputable def score (k : ℕ) (s : ℝ) : ℝ :=
  (90*s-(9*((k:ℝ)-1)+4))/5

theorem threshold_score (k : ℕ) (s : ℝ) :
    Stack.threshold 4 k s = relu (score k s) - relu (score k s - 1) := by
  have h : (Stack.base 4 * s - ((k : ℝ) - 1 + Stack.cap 4)) /
      (1 - Stack.cap 4) = score k s := by
    norm_num [Stack.base, Stack.cap, score]
    ring
  rw [Stack.threshold, h]
  rfl

theorem tags_empty : zeroTag (encode []) = 0 ∧ oneTag (encode []) = 0 := by
  norm_num [zeroTag, oneTag, encode, Stack.detector_encode, Stack.top]

theorem tags_cons (b : Bool) (bits : List Bool) :
    zeroTag (encode (b::bits)) = (if b then 0 else 1) ∧
    oneTag (encode (b::bits)) = (if b then 1 else 0) := by
  cases b <;> norm_num [zeroTag, oneTag, encode, Stack.detector_encode, Stack.top, glyph]

theorem run_empty {A y : ℝ} (hA : A ≤ 1) (hy : y ≤ 1) :
    run (encode []) A y = ⟨0, 0, 0, y⟩ := by
  unfold run
  rw [tags_empty.1, tags_empty.2]
  have h₁ : A - 1 ≤ 0 := by linarith
  have h₂ : y - 1 ≤ 0 := by linarith
  simp [relu_of_nonpos h₁, relu_of_nonpos h₂, encode, Stack.encode]

theorem run_cons (b : Bool) (bits : List Bool) {A y : ℝ}
    (hA : 0 ≤ A ∧ A ≤ 1) (hy : 0 ≤ y) :
    run (encode (b::bits)) A y =
      ⟨encode bits, (if b then 1 else 0), 1, (y + (if b then A else 0))/2⟩ := by
  have hpop := Stack.pop_cons (glyph b) (bits.map glyph)
  rw [run, (tags_cons b bits).1, (tags_cons b bits).2]
  rcases b with _ | _
  · have ha : A+0-1 ≤ 0 := by linarith [hA.2]
    have hy₁ : 0 ≤ y+(1+0)-1 := by linarith
    simp only [Bool.false_eq_true, if_false, relu_of_nonpos ha, relu_of_nonneg hy₁]
    congr 1
    · change 10 * Stack.encode (glyph false :: bits.map glyph) - 1 - 2 * 0 =
        Stack.encode (bits.map glyph)
      norm_num [Stack.base, Stack.digit, glyph] at hpop ⊢
      exact hpop
    · norm_num
    · ring
  · have ha : 0 ≤ A+1-1 := by linarith [hA.1]
    have hy₁ : 0 ≤ y+(0+1)-1 := by linarith
    simp only [if_true, relu_of_nonneg ha, relu_of_nonneg hy₁]
    congr 1
    · change 10 * Stack.encode (glyph true :: bits.map glyph) - 0 - 2 * 1 =
        Stack.encode (bits.map glyph)
      norm_num [Stack.base, Stack.digit, glyph] at hpop ⊢
      exact hpop
    · norm_num
    · ring

def bitValue (b : Bool) (A : ℝ) : ℝ := if b then A else 0

noncomputable def reference (A : ℝ) : List Bool → ℝ → ℝ
  | [], y => y
  | b::bs, y => reference A bs ((y + bitValue b A)/2)

noncomputable def iterateGate (A : ℝ) : Nat → ℝ → ℝ → ℝ × ℝ
  | 0, s, y => (s,y)
  | k+1, s, y =>
    let next := run s A y
    iterateGate A k next.stack next.accum

theorem repeat_full (bits : List Bool) {A y : ℝ}
    (hA : 0 ≤ A ∧ A ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    iterateGate A bits.length (encode bits) y = (0,reference A bits y) ∧
    0 ≤ reference A bits y ∧ reference A bits y ≤ 1 := by
  induction bits generalizing y with
  | nil => simpa [iterateGate, reference, encode, Stack.encode] using hy
  | cons b bs ih =>
    have hb : 0 ≤ bitValue b A ∧ bitValue b A ≤ 1 := by
      cases b <;> simp [bitValue, hA.1, hA.2]
    have hnext : 0 ≤ (y + bitValue b A)/2 ∧ (y + bitValue b A)/2 ≤ 1 :=
      ⟨by linarith [hy.1,hb.1], by linarith [hy.2,hb.2]⟩
    simpa [iterateGate, reference, run_cons b bs hA hy.1, bitValue] using ih hnext

theorem repeat_empty {A y : ℝ} (k : Nat) (hA : A ≤ 1) (hy : y ≤ 1) :
    iterateGate A k (encode []) y = (0,y) := by
  induction k with
  | zero => simp [iterateGate, encode, Stack.encode]
  | succ k ih =>
    have h0 : encode [] = 0 := rfl
    rw [iterateGate, run_empty hA hy]
    change iterateGate A k 0 y = _ at ih
    exact ih

open Coconut.F4HornerReplay (Replay consume consume_spec)
open Coconut.F4ReciprocalBitStream (Records run_framed framedRecords digitBudget valueLE)

noncomputable def amount (A : ℝ) (s : Replay) : ℝ := A * (s.num : ℝ) / (s.den : ℝ)

theorem amount_step (A : ℝ) (s : Replay) (b : Bool) (hd : 0 < s.den) :
    amount A (Coconut.F4HornerReplay.step s b) = (amount A s + bitValue b A)/2 := by
  have hd' : (s.den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  cases b <;> simp [amount, Coconut.F4HornerReplay.step, bitValue, Nat.cast_add, Nat.cast_mul]
  all_goals field_simp [hd']

theorem amount_consume (A : ℝ) (bits : List Bool) (s : Replay) (hd : 0 < s.den) :
    amount A (consume s bits) = reference A bits (amount A s) := by
  induction bits generalizing s with
  | nil => rfl
  | cons b bs ih =>
    have hd₁ : 0 < (Coconut.F4HornerReplay.step s b).den := by
      change 0 < 2*s.den
      omega
    rw [consume, ih _ hd₁, amount_step A s b hd, reference]

/-- The returned stream from real digit-program records, if placed in the
native encoded coordinate, drives exactly the asserted local real gate run. -/
theorem stream_gate (n b t : List Bool) (tail : Records) {A : ℝ}
    (hn : 1 < valueLE n.reverse) (hA : 0 ≤ A ∧ A ≤ 1) :
    let size := valueLE n.reverse
    let u := digitBudget size (valueLE b.reverse) (valueLE t.reverse)
    ∃ out, Coconut.F4ReciprocalBitStream.run (framedRecords n b t tail) = some (.reciprocal out) ∧
      iterateGate A u (encode out.bits) 0 = (0, A * ((2^u / size : Nat) : ℝ) / ((2^u : Nat) : ℝ)) := by
  dsimp only
  obtain ⟨out, hr, _, _, hl, _, hv, _, _, _⟩ := run_framed n b t tail hn
  refine ⟨out, hr, ?_⟩
  have hzero : 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 := by norm_num
  have hrep := (repeat_full out.bits hA hzero).1
  rw [hl] at hrep
  rw [hrep]
  have he := amount_consume A out.bits ⟨0,1,0⟩ (by decide)
  rw [consume_spec] at he
  simp [amount, hl, hv] at he
  simp [← he]

example : iterateGate 1 2 (encode [true,false]) 0 = (0, (1:ℝ)/4) := by
  have hA : 0 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 1 := by norm_num
  have hy : 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1 := by norm_num
  convert (repeat_full [true,false] hA hy).1 using 1 <;>
    norm_num [reference, bitValue]

end Coconut.F4EncodedPopGate
