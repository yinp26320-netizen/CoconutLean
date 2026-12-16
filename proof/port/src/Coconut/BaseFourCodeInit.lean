import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix F.4, Lemma F.7 (136-page manuscript, p. 103).
Logical register assignments use the carrier normalized to one. The `Fin n → Bool`
argument follows prompt order; reversing it places the last input bit first
in the temporary base-four code of F.1. -/
noncomputable section
namespace Coconut.BaseFourCodeInit

def nextOffset (c : ℝ) : ℝ := (1 + c) / 4

def offset : ℕ → ℝ
  | 0 => 0
  | n + 1 => nextOffset (offset n)

theorem offset_eq_sum (n : ℕ) :
    offset n = ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ (i + 1) := by
  induction n with
  | zero => simp [offset]
  | succ n ih =>
    rw [offset, nextOffset, ih, Finset.sum_range_succ']
    simp only [pow_succ (1 / 4 : ℝ) (_ + 1), ← Finset.sum_mul]
    ring

def codeTolerance (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ n / 64

theorem codeTolerance_pos_le (n : ℕ) (hn : 0 < n) :
    0 < codeTolerance n ∧ codeTolerance n ≤ 1 / 256 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hpow : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor
  · exact div_pos (pow_pos (by norm_num) _) (by norm_num)
  · rw [codeTolerance, pow_succ]
    linarith

/-- The first list entry has weight 1/4. -/
def word (shift : ℝ) : List Bool → ℝ
  | [] => 0
  | b :: rest => (shift + (if b then 1 else 0) + word shift rest) / 4

def bitCode {n : ℕ} (bits : Fin n → Bool) : ℝ :=
  word 0 (List.ofFn bits).reverse

def trueCode {n : ℕ} (bits : Fin n → Bool) : ℝ :=
  word 1 (List.ofFn bits).reverse

private theorem word_weighted_sum (shift : ℝ) (bs : List Bool) (start : ℕ) :
    ((bs.zipIdx start).map (fun p =>
      (shift + (if p.1 then 1 else 0)) * (1/4 : ℝ)^(p.2+1))).sum =
      (1/4 : ℝ)^start * word shift bs := by
  induction bs generalizing start with
  | nil => simp [word]
  | cons b bs ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, word]
    simp only [pow_succ]
    ring

/-- F.1 in decoder order: zipIdx starts at zero on the reversed input. -/
theorem bitCode_eq_sum {n : ℕ} (bits : Fin n → Bool) :
    bitCode bits =
      (((List.ofFn bits).reverse.zipIdx).map (fun p =>
        (if p.1 then 1 else 0) * (1/4 : ℝ)^(p.2+1))).sum := by
  simpa only [bitCode, zero_add, pow_zero, one_mul] using
    (word_weighted_sum 0 (List.ofFn bits).reverse 0).symm

private theorem word_shift (bs : List Bool) :
    word 1 bs = offset bs.length + word 0 bs := by
  induction bs with
  | nil => simp [word, offset]
  | cons b bs ih =>
    simp only [word, List.length_cons, offset, nextOffset, ih]
    ring

theorem trueCode_eq_offset_add {n : ℕ} (bits : Fin n → Bool) :
    trueCode bits = offset n + bitCode bits := by
  simpa only [trueCode, bitCode, List.length_reverse, List.length_ofFn] using
    word_shift (List.ofFn bits).reverse

private theorem word_bounds (bs : List Bool) :
    0 ≤ word 1 bs ∧ word 1 bs ≤ 2/3 := by
  induction bs with
  | nil => norm_num [word]
  | cons b bs ih =>
    cases b <;> simp only [word, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith [ih.1, ih.2]

theorem trueCode_bounds {n : ℕ} (hn : 0 < n) (bits : Fin n → Bool) :
    1/4 ≤ trueCode bits ∧ trueCode bits ≤ 2/3 := by
  refine ⟨?_, (word_bounds _).2⟩
  unfold trueCode
  cases h : (List.ofFn bits).reverse with
  | nil =>
    have hlen := congrArg List.length h
    simp at hlen
    omega
  | cons b bs =>
    have htail := (word_bounds bs).1
    cases b <;> simp [word] <;> linarith

/-- Logical register values at the entry to Lemma F.7. The two stack slots
and bit-reading slot are carried through even for nonzero initial values. -/
structure Registers where
  ccode : ℝ
  zcode : ℝ
  accumulator : ℝ
  leftStack : ℝ
  rightStack : ℝ
  readBit : ℝ

/-- Reset ccode, then perform the indicated number of counter updates. -/
def runCounter : ℕ → Registers → Registers
  | 0, s => { s with ccode := 0 }
  | j+1, s =>
    let t := runCounter j s
    { t with ccode := nextOffset t.ccode }

theorem counter_state (j : ℕ) (s : Registers) :
    runCounter j s = { s with ccode := offset j } := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [runCounter, ih, offset]

/-- The final write reads the offset and accumulator from the last
counter state. -/
def initDecoder (n : ℕ) (s : Registers) : Registers :=
  let t := runCounter n s
  { t with zcode := t.ccode + t.accumulator }

/-- Source of the signed error: the encoder and the initialization write
the same digit offset. -/
theorem init_error_eq {n : ℕ} (bits : Fin n → Bool) (s : Registers) :
    (initDecoder n s).zcode - trueCode bits = s.accumulator - bitCode bits := by
  rw [trueCode_eq_offset_add, initDecoder, counter_state]
  change (offset n + s.accumulator) - (offset n + bitCode bits) = _
  ring

/-- F.7 on the reachable numerical input. The error and interval of the
true code suffice for the output bound, even without a separate bound
on the accumulator. The frame equalities also preserve the zero-entry
conditions of the loader. -/
theorem init_spec {n : ℕ} (hn : 0 < n) (bits : Fin n → Bool) (s : Registers)
    {δ : ℝ} (hδ : δ ≤ 1/256) (hacc : |s.accumulator - bitCode bits| < δ) :
    let out := initDecoder n s
    out.ccode = ∑ i ∈ Finset.range n, (1/4 : ℝ)^(i+1) ∧
    |out.zcode - trueCode bits| < δ ∧ |out.zcode| ≤ 1 ∧
    (out.accumulator, out.leftStack, out.rightStack, out.readBit) =
      (s.accumulator, s.leftStack, s.rightStack, s.readBit) := by
  dsimp only
  have herr : |(initDecoder n s).zcode - trueCode bits| < δ := by
    rwa [init_error_eq]
  obtain ⟨hslo, hshi⟩ := trueCode_bounds hn bits
  obtain ⟨helo, hehi⟩ := abs_lt.mp herr
  refine ⟨?_, herr, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  · simpa only [initDecoder, counter_state] using offset_eq_sum n
  · simp only [initDecoder, counter_state]

/-- Independent old workspace values: each assignment stays in its
advertised output interval and its absolute increment is at most 7/3. -/
theorem work_bounds (c oldZ acc : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1/3)
    (hz : |oldZ| ≤ 1) (ha : |acc| ≤ 1) :
    (1/4 ≤ nextOffset c ∧ nextOffset c ≤ 1/3) ∧ |nextOffset c - c| ≤ 7/3 ∧
    (-1 ≤ c + acc ∧ c + acc ≤ 4/3) ∧ |c + acc - oldZ| ≤ 7/3 := by
  obtain ⟨hz0, hz1⟩ := abs_le.mp hz
  obtain ⟨ha0, ha1⟩ := abs_le.mp ha
  unfold nextOffset
  rw [abs_le, abs_le]
  constructor
  · constructor <;> linarith
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩

example (b : Bool) : bitCode (fun _ : Fin 1 => b) = (if b then 1 else 0) / 4 ∧
    trueCode (fun _ : Fin 1 => b) = (1 + (if b then 1 else 0)) / 4 := by
  change word 0 [b] = _ ∧ word 1 [b] = _
  simp [word]

example : bitCode (fun i : Fin 3 => decide (i.val < 2)) = 5/64 ∧
    trueCode (fun i : Fin 3 => decide (i.val < 2)) = 26/64 := by
  change word 0 [false, true, true] = _ ∧ word 1 [false, true, true] = _
  norm_num [word]

-- An independent old Zcode at -1 attains the stated 7/3 increment.
example : |(1/3 : ℝ) + 1 - (-1)| = 7/3 := by norm_num

-- For n = 1 the boundary error is exactly δ, so the strict input
-- hypothesis of init_spec excludes it. The old scratch values are arbitrary.
example : let s : Registers := ⟨9, -3, 1/256, 0, 0, 0⟩
    |(initDecoder 1 s).zcode - trueCode (fun _ : Fin 1 => false)| = codeTolerance 1 := by
  change |(initDecoder 1 ⟨9, -3, 1/256, 0, 0, 0⟩).zcode - word 1 [false]| = _
  norm_num [initDecoder, runCounter, nextOffset, word, codeTolerance]

-- The full initialization on the paper's input 110, with the exact
-- accumulator 5/64, writes S_in = 26/64 after three updates.
example : (initDecoder 3 ⟨7, -2, 5/64, 0, 0, 0⟩).zcode = 26/64 := by
  norm_num [initDecoder, runCounter, nextOffset]

#print axioms offset_eq_sum
#print axioms codeTolerance_pos_le
#print axioms bitCode_eq_sum
#print axioms trueCode_eq_offset_add
#print axioms trueCode_bounds
#print axioms counter_state
#print axioms init_error_eq
#print axioms init_spec
#print axioms work_bounds

end Coconut.BaseFourCodeInit
