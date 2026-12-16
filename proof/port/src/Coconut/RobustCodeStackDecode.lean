import Coconut.BaseFourCodeInit
import Coconut.SignedAmplify
import Coconut.Stack

/-! Appendix F.4, Lemma F.8 (pp. 103–104). Three scalar passes per bit
recover the temporary base-four code. The right stack uses the separate
target-machine base from `Coconut.Stack`. -/
noncomputable section
namespace Coconut.RobustCodeStackDecode

open BaseFourCodeInit

def bitValue (b : Bool) : ℝ := if b then 1 else 0

def readBit (z : ℝ) : ℝ := 32 * relu (z - 7/16) - 32 * relu (z - 15/32)

private theorem word_range (bs : List Bool) : 0 ≤ word 1 bs ∧ word 1 bs ≤ 2/3 := by
  cases bs with
  | nil => norm_num [word]
  | cons b bs =>
    have h := trueCode_bounds (n := (b :: bs).reverse.length) (by simp) (b :: bs).reverse.get
    simp only [trueCode, List.ofFn_get, List.reverse_reverse] at h
    exact ⟨by linarith [h.1], h.2⟩

private theorem readBit_low {z : ℝ} (h : z ≤ 7/16) : readBit z = 0 := by
  rw [readBit, relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]
  ring

private theorem readBit_high {z : ℝ} (h : 15/32 ≤ z) : readBit z = 1 := by
  rw [readBit, relu_of_nonneg (by linarith), relu_of_nonneg (by linarith)]
  ring

theorem readPass_correct (b : Bool) (rest : List Bool) {z : ℝ}
    (he : |z - word 1 (b :: rest)| < 1/256) : readBit z = bitValue b := by
  obtain ⟨hl, hu⟩ := abs_lt.mp he
  obtain ⟨h0, h2⟩ := word_range rest
  cases b with
  | false =>
    simp only [word, Bool.false_eq_true, if_false] at hu
    exact readBit_low (by linarith)
  | true =>
    simp only [word, if_true] at hl
    exact readBit_high (by linarith)

theorem readBit_range (z : ℝ) : 0 ≤ readBit z ∧ readBit z ≤ 1 := by
  by_cases hl : z ≤ 7/16
  · rw [readBit_low hl]; norm_num
  by_cases hh : 15/32 ≤ z
  · rw [readBit_high hh]; norm_num
  rw [readBit, relu_of_nonneg (by linarith), relu_of_nonpos (by linarith)]
  constructor <;> linarith

private theorem codeTolerance_succ (n : ℕ) :
    4 * codeTolerance (n + 1) = codeTolerance n := by
  simp only [codeTolerance, pow_succ]
  ring

private theorem remaining_tolerance {j n : ℕ} (hj : j ≤ n) :
    (4 : ℝ)^j * codeTolerance n = codeTolerance (n - j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ, mul_assoc, codeTolerance_succ, ih (Nat.le_of_succ_le_succ hj)]
      simp

/-- Store the double-ReLU readout in the bit register. -/
structure Registers where
  zcode : ℝ
  readSlot : ℝ
  rightStack : ℝ
  leftStack : ℝ

def readPass (s : Registers) : Registers :=
  { s with readSlot := readBit s.zcode }

/-- The branch test consumes the stored bit from READ. -/
def samplePass (s : Registers) : Bool :=
  decide (1/2 ≤ s.readSlot)

def updatePass (m : ℕ) (s : Registers) : Registers :=
  { s with
    zcode := SignedAmplify.clamp (4*s.zcode - 1 - s.readSlot)
    rightStack := (s.rightStack + 1 + s.readSlot) / Stack.base m
    readSlot := 0 }

/-- Keep the branch selected by SAMPLE and perform the common update
with the same stored bit. The update clears that bit. -/
def step (m : ℕ) (s : Registers) : Bool × Registers :=
  let loaded := readPass s
  (samplePass loaded, updatePass m loaded)

def symbol {m : ℕ} (hm : 2 ≤ m) (b : Bool) : Fin m :=
  ⟨if b then 1 else 0, by cases b <;> simp <;> omega⟩

private theorem symbol_digit {m : ℕ} (hm : 2 ≤ m) (b : Bool) :
    Stack.digit (symbol hm b) = 1 + bitValue b := by
  cases b <;> norm_num [Stack.digit, symbol, bitValue]

private theorem sample_correct (s : Registers) (b : Bool) (h : s.readSlot = bitValue b) :
    samplePass s = b := by
  cases b <;> norm_num [samplePass, h, bitValue]

private theorem word_pop (b : Bool) (bs : List Bool) :
    4 * word 1 (b :: bs) - 1 - bitValue b = word 1 bs := by
  simp only [word, bitValue]
  ring

/-- The READ value is derived from the error window. The UPDATE prevalue
lies in the clipping interval and pushes the selected bit. -/
theorem step_correct {m : ℕ} (hm : 2 ≤ m) (s : Registers)
    (b : Bool) (bs : List Bool) (ds : List (Fin m))
    (hs : s.rightStack = Stack.encode ds)
    (he : |s.zcode - word 1 (b :: bs)| < 1/256) :
    let out := step m s
    out.1 = b ∧
    (-1 ≤ 4*s.zcode - 1 - (readPass s).readSlot ∧
      4*s.zcode - 1 - (readPass s).readSlot ≤ 1) ∧
    out.2.zcode - word 1 bs = 4 * (s.zcode - word 1 (b :: bs)) ∧
    out.2.rightStack = Stack.encode (symbol hm b :: ds) ∧
    out.2.leftStack = s.leftStack ∧ out.2.readSlot = 0 := by
  have hread : (readPass s).readSlot = bitValue b := readPass_correct b bs he
  have hshift := word_pop b bs
  have htail := word_range bs
  have herr := abs_lt.mp he
  have hclip : -1 ≤ 4*s.zcode - 1 - (readPass s).readSlot ∧
      4*s.zcode - 1 - (readPass s).readSlot ≤ 1 := by
    rw [hread]
    exact ⟨by linarith [htail.1, herr.1], by linarith [htail.2, herr.2]⟩
  refine ⟨sample_correct (readPass s) b hread, hclip, ?_, ?_, rfl, rfl⟩
  · change SignedAmplify.clamp (4*s.zcode - 1 - (readPass s).readSlot) - word 1 bs = _
    rw [SignedAmplify.clamp_inside hclip, hread]
    linarith
  · have hp := Stack.encode_cons (symbol hm b) ds
    rw [symbol_digit] at hp
    change (s.rightStack + 1 + (readPass s).readSlot) / Stack.base m = _
    rw [hs, hread, div_eq_iff (Stack.base_pos m).ne']
    linarith

/-- Execute exactly the given number of three-pass rounds, recording the
branches taken. The expected input is absent from the running program. -/
def run (m : ℕ) : ℕ → Registers → List Bool × Registers
  | 0, s => ([], s)
  | j+1, s =>
    let next := step m s
    let tail := run m j next.2
    (next.1 :: tail.1, tail.2)

/-- A prefix of the loop reads and pushes exactly its corresponding bits.
The register error relative to the unread suffix grows by four per round. -/
theorem prefix_correct {m : ℕ} (hm : 2 ≤ m) (j : ℕ)
    (bs : List Bool) (ds : List (Fin m)) (s : Registers)
    (hj : j ≤ bs.length) (hs : s.rightStack = Stack.encode ds)
    (he : |s.zcode - word 1 bs| < codeTolerance bs.length) :
    let out := run m j s
    out.1 = bs.take j ∧
    out.2.zcode - word 1 (bs.drop j) = (4:ℝ)^j * (s.zcode - word 1 bs) ∧
    out.2.rightStack = Stack.encode ((bs.take j).reverse.map (symbol hm) ++ ds) ∧
    out.2.leftStack = s.leftStack := by
  induction j generalizing bs ds s with
  | zero => simpa [run] using hs
  | succ j ih =>
    cases bs with
    | nil => simp at hj
    | cons b bs =>
      have hb : |s.zcode - word 1 (b :: bs)| < 1/256 :=
        he.trans_le (codeTolerance_pos_le _ (by simp)).2
      obtain ⟨hread, _, hstep, hpush, hleft, _⟩ := step_correct hm s b bs ds hs hb
      have hlen : j ≤ bs.length := by simpa using hj
      have hnext : |(step m s).2.zcode - word 1 bs| < codeTolerance bs.length := by
        rw [hstep, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
          ← codeTolerance_succ bs.length]
        exact mul_lt_mul_of_pos_left he (by norm_num)
      obtain ⟨hbits, herr, hstack, hleftTail⟩ :=
        ih bs (symbol hm b :: ds) (step m s).2 hlen hpush hnext
      dsimp only [run]
      refine ⟨?_, ?_, ?_, hleftTail.trans hleft⟩
      · simp [hread, hbits]
      · simp only [List.drop_succ_cons]
        rw [herr, hstep, pow_succ, mul_assoc]
      · simpa [List.reverse_cons, List.map_append, List.append_assoc] using hstack

/-- Starting from a base-four approximation, the decoder reads the prompt
backwards and leaves its target symbols on the right stack in prompt order. -/
theorem decode_correct {m n : ℕ} (hm : 2 ≤ m) (bits : Fin n → Bool) (s : Registers)
    (hs : s.rightStack = 0) (he : |s.zcode - trueCode bits| < codeTolerance n) :
    let out := run m n s
    out.1 = (List.ofFn bits).reverse ∧
    out.2.zcode = (4:ℝ)^n * (s.zcode - trueCode bits) ∧
    |out.2.zcode| < 1/64 ∧
    out.2.rightStack = Stack.encode ((List.ofFn bits).map (symbol hm)) ∧
    out.2.leftStack = s.leftStack := by
  let bs := (List.ofFn bits).reverse
  have hlen : bs.length = n := by simp [bs]
  have he' : |s.zcode - word 1 bs| < codeTolerance bs.length := by
    simpa only [hlen, bs, trueCode] using he
  obtain ⟨hbits, herr, hstack, hleft⟩ :=
    prefix_correct hm n bs [] s hlen.ge hs he'
  have ht : bs.take n = bs := List.take_of_length_le hlen.le
  have hd : bs.drop n = [] := List.drop_eq_nil_of_le hlen.le
  rw [ht] at hbits hstack
  rw [hd, word, sub_zero] at herr
  refine ⟨hbits, herr, ?_, ?_, hleft⟩
  · rw [herr, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 4^n)]
    calc
      (4:ℝ)^n * |s.zcode - word 1 bs| < (4:ℝ)^n * codeTolerance n :=
        mul_lt_mul_of_pos_left he (by positivity)
      _ = 1/64 := by simpa [codeTolerance] using (remaining_tolerance (j := n) (n := n) le_rfl)
  · simpa [bs] using hstack

/-- After the final push, clear the two decoder scratch registers. -/
def finish (s : Registers) : Registers :=
  { s with zcode := 0, readSlot := 0 }

theorem finish_correct {m n : ℕ} (hm : 2 ≤ m) (bits : Fin n → Bool) (s : Registers)
    (hs : s.rightStack = 0) (he : |s.zcode - trueCode bits| < codeTolerance n) :
    let out := finish (run m n s).2
    out.rightStack = Stack.encode ((List.ofFn bits).map (symbol hm)) ∧
    out.leftStack = s.leftStack ∧ out.zcode = 0 ∧ out.readSlot = 0 := by
  obtain ⟨_, _, _, hright, hleft⟩ := decode_correct hm bits s hs he
  exact ⟨hright, hleft, rfl, rfl⟩

/-- Independent input intervals for both read gates, the output, and its overwrite. -/
theorem read_work_bounds (z b : ℝ) (hz : -1 ≤ z ∧ z ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    (-23/16 ≤ z - 7/16 ∧ z - 7/16 ≤ 9/16) ∧
    (-47/32 ≤ z - 15/32 ∧ z - 15/32 ≤ 17/32) ∧
    (0 ≤ readBit z ∧ readBit z ≤ 1) ∧ |readBit z - b| ≤ 1 := by
  obtain ⟨hr0, hr1⟩ := readBit_range z
  exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩,
    ⟨by linarith [hz.1], by linarith [hz.2]⟩, ⟨hr0, hr1⟩,
    abs_le.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩⟩

/-- Independent inputs to UPDATE, including clipped and pushed coordinate increments. -/
theorem update_work_bounds {m : ℕ} (hm : 2 ≤ m) (z b R : ℝ)
    (hz : -1 ≤ z ∧ z ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hR : 0 ≤ R ∧ R ≤ Stack.cap m) :
    let y := 4*z - 1 - b
    let R' := (R + 1 + b) / Stack.base m
    (-6 ≤ y ∧ y ≤ 3) ∧ (-5 ≤ y+1 ∧ y+1 ≤ 4) ∧ (-7 ≤ y-1 ∧ y-1 ≤ 2) ∧
    (0 ≤ R' ∧ R' ≤ Stack.cap m) ∧
    |SignedAmplify.clamp y - z| ≤ 2 ∧ |R' - R| ≤ 2 := by
  dsimp only
  have hy : -6 ≤ 4*z - 1 - b ∧ 4*z - 1 - b ≤ 3 :=
    ⟨by linarith [hz.1, hb.2], by linarith [hz.2, hb.1]⟩
  have hpush0 : 0 ≤ (R + 1 + b) / Stack.base m :=
    div_nonneg (by linarith [hR.1, hb.1]) (Stack.base_pos m).le
  have hpush1 : (R + 1 + b) / Stack.base m ≤ Stack.cap m := by
    rw [div_le_iff₀ (Stack.base_pos m), mul_comm, Stack.cap_relation]
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith [hR.2, hb.2]
  obtain ⟨hc0, hc1⟩ := SignedAmplify.clamp_range (4*z - 1 - b)
  have hc := Stack.cap_lt_half m
  exact ⟨hy, ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    ⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨hpush0, hpush1⟩,
    abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩,
    abs_le.mpr ⟨by linarith [hR.2], by linarith [hR.1]⟩⟩

-- The plateaus include the threshold endpoints.
example : readBit (7/16) = 0 := readBit_low le_rfl
example : readBit (15/32) = 1 := readBit_high le_rfl

-- At the transition midpoint, the read function is not rounded until SAMPLE.
example : readBit (29/64) = 1/2 := by
  norm_num [readBit, relu, max_def]

-- A single true bit with negative input error is still pushed as digit two.
example : let s : Registers := ⟨1/2-1/512, 0, 0, 0⟩
    let out := run 2 1 s
    out.1 = [true] ∧ out.2.zcode = -(1/128) ∧ out.2.rightStack = 1/3 := by
  dsimp only
  let bs : Fin 1 → Bool := fun _ => true
  have hc : trueCode bs = 1/2 := by
    change word 1 [true] = _
    norm_num [word]
  have he : |(1/2-1/512 : ℝ) - trueCode bs| < codeTolerance 1 := by
    rw [hc]
    norm_num [codeTolerance, abs_of_nonpos]
  obtain ⟨hb, hz, _, hr, _⟩ := decode_correct (m := 2) le_rfl bs ⟨1/2-1/512, 0, 0, 0⟩ rfl he
  refine ⟨hb, ?_, ?_⟩
  · rw [hz, hc]
    norm_num
  · rw [hr]
    change Stack.encode [symbol le_rfl true] = _
    norm_num [Stack.encode, Stack.digit, Stack.base, symbol]

-- The paper's 110 input, with nonzero initial error, yields
-- reading order 011 and target stack (0.221) in base eight.
example : let s : Registers := ⟨26/64+1/8192, 0, 0, 0⟩
    let out := run 3 3 s
    out.1 = [false, true, true] ∧ out.2.zcode = 1/128 ∧
    (finish out.2).rightStack = 145/512 := by
  dsimp only
  let bs : Fin 3 → Bool := fun i => decide (i.val < 2)
  have hc : trueCode bs = 26/64 := by
    change word 1 [false, true, true] = _
    norm_num [word]
  have he : |(26/64+1/8192 : ℝ) - trueCode bs| < codeTolerance 3 := by
    rw [hc]
    norm_num [codeTolerance, abs_of_nonneg]
  have hm : 2 ≤ 3 := by decide
  obtain ⟨hb, hz, _, hr, _⟩ := decode_correct hm bs ⟨26/64+1/8192, 0, 0, 0⟩ rfl he
  refine ⟨hb, ?_, ?_⟩
  · rw [hz, hc]
    norm_num
  · change (run 3 3 _).2.rightStack = _
    rw [hr]
    change Stack.encode [symbol hm true, symbol hm true, symbol hm false] = _
    norm_num [Stack.encode, Stack.digit, Stack.base, symbol]

#print axioms readPass_correct
#print axioms readBit_range
#print axioms step_correct
#print axioms prefix_correct
#print axioms decode_correct
#print axioms finish_correct
#print axioms read_work_bounds
#print axioms update_work_bounds

end Coconut.RobustCodeStackDecode
