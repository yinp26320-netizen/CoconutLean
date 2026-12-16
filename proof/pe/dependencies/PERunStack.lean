import PETargetDetect
import PETargetCommit

/-! The finite-word semantics of the target stacks in A.1, A.2 and A.7.
The detector and candidate formulas come from the numerical circuit
checkpoint. This file connects them to arbitrary tape-alphabet words. -/

namespace CoconutDecember.PERunStack

open PETargetDetect

abbrev Symbol (m : ℕ) := Fin m
abbrev Stack (m : ℕ) := List (Symbol m)

variable {m p : ℕ}

/-- Every ordinary symbol, including the designated blank, has a positive digit. -/
def digit (symbol : Symbol m) : ℕ := symbol.val+1

theorem digit_pos (symbol : Symbol m) : 0 < digit symbol := Nat.succ_pos _
theorem digit_le (symbol : Symbol m) : digit symbol ≤ m := symbol.isLt

/-- B-ary fractional encoding, with the nearest tape cell first. -/
def encode {F : Type*} [Field F] : Stack m → F
  | [] => 0
  | d::ds => ((digit d : F) + encode ds) / stackBase m

/-- Tag zero means an absent cell. A materialized blank has a nonzero tag. -/
def top : Stack m → Fin (m+1)
  | [] => 0
  | d::_ => d.succ

def readTag (blank : Symbol m) (tag : Fin (m+1)) : Symbol m :=
  Fin.cases blank (fun d => d) tag

@[simp] theorem readTag_top (blank : Symbol m) (xs : Stack m) :
    readTag blank (top xs) = xs.headD blank := by
  cases xs <;> rfl

theorem read_digit (blank : Symbol m) (xs : Stack m) :
    (if (top xs).val = 0 then digit blank else (top xs).val) = digit (xs.headD blank) := by
  cases xs with
  | nil => rfl
  | cons d ds => simp [top, digit]

theorem encode_cast (xs : Stack m) : ((encode (F := ℚ) xs : ℚ) : ℝ) = encode xs := by
  induction xs with
  | nil => simp [encode]
  | cons d ds ih => simp [encode, ih, stackBase]

theorem encode_bounds (xs : Stack m) : 0 ≤ (encode xs : ℝ) ∧ (encode xs : ℝ) ≤ stackCap m := by
  induction xs with
  | nil => exact ⟨le_rfl, stackCap_nonneg m⟩
  | cons d ds ih =>
    have hB := stackBase_pos m
    have hd : (digit d : ℝ) ≤ m := by exact_mod_cast digit_le d
    unfold encode
    refine ⟨div_nonneg (add_nonneg (by positivity) ih.1) hB.le, (div_le_iff₀ hB).2 ?_⟩
    rw [mul_comm, stackBase_mul_cap]
    linarith [ih.2]

theorem base_mul_encode_cons (d : Symbol m) (ds : Stack m) :
    stackBase m * (encode (d::ds) : ℝ) = (digit d : ℝ) + encode ds := by
  rw [encode, mul_comm, div_mul_cancel₀ _ (stackBase_pos m).ne']

theorem encode_pos_cons (d : Symbol m) (ds : Stack m) : 0 < (encode (d::ds) : ℝ) := by
  have hd : (0:ℝ) < (digit d : ℝ) := by exact_mod_cast digit_pos d
  exact div_pos (add_pos_of_pos_of_nonneg hd (encode_bounds ds).1) (stackBase_pos m)

theorem encode_eq_zero_iff (xs : Stack m) : (encode xs : ℝ) = 0 ↔ xs = [] := by
  cases xs with
  | nil => simp [encode]
  | cons d ds => simp [(encode_pos_cons d ds).ne']

theorem explicit_blank_ne_empty (blank : Symbol m) :
    top [blank] ≠ 0 ∧ (encode [blank] : ℝ) ≠ encode ([] : Stack m) := by
  exact ⟨Fin.succ_ne_zero blank, (encode_pos_cons blank []).ne'⟩

theorem encode_legal (xs : Stack m) : legalTop m (encode xs) (top xs) := by
  cases xs with
  | nil => exact empty_legal m
  | cons d ds =>
    apply nonempty_legal m _ _ (by simp [top])
    · rw [base_mul_encode_cons]
      exact le_add_of_nonneg_right (encode_bounds ds).1
    · rw [base_mul_encode_cons]
      change (digit d : ℝ) + encode ds ≤ (digit d : ℝ) + stackCap m
      linarith [(encode_bounds ds).2]

theorem detector_near (xs : Stack m) (i : Fin (m+1)) (z : ℝ)
    (hz : |z - encode xs| ≤ buffer m / (2 * stackBase m)) :
    indicator m i 1 z = if i = top xs then 1 else 0 :=
  indicator_near m i (top xs) _ z (encode_legal xs) hz

theorem detector_scaled_near (xs : Stack m) (i : Fin (m+1)) (h x : ℝ) (hh : 0 < h)
    (hx : |x / h - encode xs| ≤ buffer m / (2 * stackBase m)) :
    indicator m i h x = if i = top xs then h else 0 :=
  indicator_scaled_near m i (top xs) h x _ hh (encode_legal xs) hx

/-- The same A.7 radius for the executable rational detector. -/
theorem detector_scaled_nearQ (xs : Stack m) (i : Fin (m+1)) (h x : ℚ) (hh : 0 < h)
    (hx : |(x : ℝ) / (h : ℝ) - encode xs| ≤ buffer m / (2 * stackBase m)) :
    indicator m i h x = if i = top xs then h else 0 := by
  have hr := detector_scaled_near xs i (h : ℝ) (x : ℝ) (by exact_mod_cast hh) hx
  rw [← indicator_cast] at hr
  by_cases he : i = top xs <;> simp only [he, if_true, if_false] at hr ⊢ <;> exact_mod_cast hr

theorem push_scaled (d : Symbol m) (xs : Stack m) (h : ℝ) :
    PETargetCommit.push (stackBase m : ℝ) (digit d) h (h * encode xs) = h * encode (d::xs) := by
  simp only [PETargetCommit.push, smul_eq_mul, encode, div_eq_mul_inv]
  ring

/-- The nil branch is the actual constant-zero pad in A.7's candidate. -/
theorem pop_scaled (xs : Stack m) (h : ℝ) :
    PETargetCommit.pop (stackBase m : ℝ) (top xs).val h (h * encode xs) = h * encode xs.tail := by
  cases xs with
  | nil => simp [PETargetCommit.pop, top, encode]
  | cons d ds =>
      have hn : (top (d::ds)).val ≠ 0 := by simp [top]
      simp only [PETargetCommit.pop, if_neg hn, smul_eq_mul, List.tail_cons]
      rw [show stackBase m * (h * encode (d::ds)) = h * (stackBase m * encode (d::ds)) by ring,
        base_mul_encode_cons]
      change h * ((digit d : ℝ) + encode ds) - (digit d : ℝ)*h = h * encode ds
      ring

/-- A.2's simultaneous list update. Reading an unstored cell uses `blank`,
and moving left makes that cell an explicit, positive digit on the right. -/
def moveWords (blank written : Symbol m) (motion : PETargetCommit.Motion)
    (left right : Stack m) : Stack m × Stack m :=
  match motion with
  | .right => (written::left, right.tail)
  | .left => (left.tail, left.headD blank::written::right.tail)
  | .stay => (left, written::right.tail)
  | .halt => (left, right)

theorem candidate_correct (blank written : Symbol m) (rule : PETargetCommit.Rule p)
    (left right : Stack m) (h : ℝ)
    (hl : rule.leftTop = (top left).val) (hr : rule.rightTop = (top right).val)
    (hw : rule.write = digit written) (side : Bool) :
    let result := moveWords blank written rule.motion left right
    PETargetCommit.candidate (stackBase m : ℝ) (digit blank) rule h
      (h*encode left) (h*encode right) side = h * encode (if side then result.2 else result.1) := by
  have hread : (if top left = 0 then digit blank else (top left).val) =
      digit (left.headD blank) := by simpa using read_digit blank left
  cases hm : rule.motion <;> cases side <;>
    simp [PETargetCommit.candidate, moveWords, hm, hl, hr, hw, push_scaled, pop_scaled, hread]

def bitSymbol (hm : 2 ≤ m) (b : Bool) : Symbol m :=
  if b then ⟨1, by omega⟩ else ⟨0, by omega⟩

def inputStack (hm : 2 ≤ m) {n : ℕ} (w : Fin n → Bool) : Stack m :=
  List.ofFn (fun j => bitSymbol hm (w j))

/-- The prior EOS right-stack reference is exactly an instance of this
arbitrary-word representation, including the empty input. -/
theorem encodeBits_eq_stackEncoding (hm : 2 ≤ m) {n : ℕ} (w : Fin n → Bool) :
    (encode (inputStack hm w) : ℝ) = PEGeometricReference.stackEncoding (stackBase m) w := by
  induction n with
  | zero => simp [inputStack, encode, PEGeometricReference.stackEncoding]
  | succ n ih =>
      rw [inputStack, List.ofFn_succ, encode, stackEncoding_cons]
      change ((digit (bitSymbol hm (w 0)) : ℝ) + encode (inputStack hm (fun j => w j.succ))) /
        stackBase m = _
      rw [ih]
      cases w 0 <;> simp [bitSymbol, digit, PEGeometricReference.digit]

/-- The length-weighted error used in Appendix K.1. -/
noncomputable def weightedError (xs : Stack m) (z : ℝ) : ℝ :=
  (stackBase m : ℝ)^xs.length * |z - encode xs|

theorem push_weighted (d : Symbol m) (xs : Stack m) (z : ℝ) :
    weightedError (d::xs) (PETargetCommit.push (stackBase m : ℝ) (digit d) (1:ℝ) z) =
      weightedError xs z := by
  have hB := stackBase_pos m
  have he : PETargetCommit.push (stackBase m : ℝ) (digit d) (1:ℝ) z - encode (d::xs) =
      (z - encode xs) / stackBase m := by
    simp only [PETargetCommit.push, smul_eq_mul, mul_one, encode, div_eq_mul_inv]
    ring
  simp only [weightedError, List.length_cons, pow_succ, he, abs_div, abs_of_pos hB]
  field_simp [hB.ne']

theorem pop_weighted (xs : Stack m) (z : ℝ) :
    weightedError xs.tail (PETargetCommit.pop (stackBase m : ℝ) (top xs).val (1:ℝ) z) ≤
      weightedError xs z := by
  cases xs with
  | nil => simp [weightedError, PETargetCommit.pop, encode, top]
  | cons d ds =>
    have hB := stackBase_pos m
    have hn : (top (d::ds)).val ≠ 0 := by simp [top]
    have he : PETargetCommit.pop (stackBase m : ℝ) (top (d::ds)).val (1:ℝ) z - encode ds =
        stackBase m * (z-encode (d::ds)) := by
      simp only [PETargetCommit.pop, if_neg hn, smul_eq_mul, mul_one]
      change stackBase m*z - (digit d:ℝ) - encode ds = _
      rw [mul_sub, base_mul_encode_cons]
      ring
    apply le_of_eq
    simp only [weightedError, List.tail_cons, List.length_cons, pow_succ, he, abs_mul, abs_of_pos hB]
    ring

/-- K.1 for a fixed selected A.2/A.7 branch. The hypothesis that the
selected tags are correct is separate from the perturbation in `x`/`y`.
Each stack's affine error is measured against its own new word length. -/
theorem candidate_weighted (blank written : Symbol m) (rule : PETargetCommit.Rule p)
    (left right : Stack m) (x y : ℝ)
    (hl : rule.leftTop = (top left).val) (hr : rule.rightTop = (top right).val)
    (hw : rule.write = digit written) (side : Bool) :
    let result := moveWords blank written rule.motion left right
    weightedError (if side then result.2 else result.1)
      (PETargetCommit.candidate (stackBase m : ℝ) (digit blank) rule (1:ℝ) x y side) ≤
      if side then weightedError right y else weightedError left x := by
  have hread : (if top left = 0 then digit blank else (top left).val) =
      digit (left.headD blank) := by simpa using read_digit blank left
  cases hm : rule.motion <;> cases side <;>
    simp [PETargetCommit.candidate, moveWords, hm, hl, hr, hw, hread, push_weighted, pop_weighted]

/-- A selected affine candidate has an unweighted Lipschitz bound of
`B` in the maximum old-stack error, at a common carrier. This also applies
to the identically zero empty-pop case and the absorbing halt. -/
theorem candidate_difference_le (B : ℝ) (hB : 1 ≤ B) (blank : ℕ)
    (rule : PETargetCommit.Rule p) (h left right leftRef rightRef : ℝ) (side : Bool) :
    |PETargetCommit.candidate B blank rule h left right side -
      PETargetCommit.candidate B blank rule h leftRef rightRef side| ≤
      B * max |left - leftRef| |right - rightRef| := by
  let e := max |left - leftRef| |right - rightRef|
  have he : 0 ≤ e := (abs_nonneg _).trans (le_max_left _ _)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have heB : e ≤ B * e := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hB he
  have hL : |left-leftRef| ≤ B*e := (le_max_left _ _).trans heB
  have hR : |right-rightRef| ≤ B*e := (le_max_right _ _).trans heB
  have push_le (d : ℕ) (u v : ℝ) :
      |PETargetCommit.push B d h u - PETargetCommit.push B d h v| ≤ |u-v| := by
    have hdiff : PETargetCommit.push B d h u - PETargetCommit.push B d h v = (u-v)/B := by
      simp only [PETargetCommit.push, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [hdiff, abs_div, abs_of_pos hBpos]
    exact div_le_self (abs_nonneg _) hB
  have pop_le (d : ℕ) (u v : ℝ) :
      |PETargetCommit.pop B d h u - PETargetCommit.pop B d h v| ≤ B*|u-v| := by
    by_cases hd : d = 0
    · simp only [PETargetCommit.pop, if_pos hd, sub_zero, abs_zero]
      exact mul_nonneg hB0 (abs_nonneg _)
    · have hdiff : PETargetCommit.pop B d h u - PETargetCommit.pop B d h v = B*(u-v) := by
        simp only [PETargetCommit.pop, if_neg hd, smul_eq_mul]
        ring
      rw [hdiff, abs_mul, abs_of_nonneg hB0]
  have popL : |PETargetCommit.pop B rule.leftTop h left - PETargetCommit.pop B rule.leftTop h leftRef| ≤
      B*e := (pop_le rule.leftTop left leftRef).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hB0)
  have popR : |PETargetCommit.pop B rule.rightTop h right - PETargetCommit.pop B rule.rightTop h rightRef| ≤
      B*e := (pop_le rule.rightTop right rightRef).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hB0)
  let u := PETargetCommit.pop B rule.rightTop h right
  let v := PETargetCommit.pop B rule.rightTop h rightRef
  have pushR : |PETargetCommit.push B rule.write h u - PETargetCommit.push B rule.write h v| ≤ B*e :=
    (push_le rule.write u v).trans popR
  cases hm : rule.motion <;> cases side
  · simpa only [PETargetCommit.candidate, hm] using (push_le rule.write left leftRef).trans hL
  · simpa only [PETargetCommit.candidate, hm] using popR
  · simpa only [PETargetCommit.candidate, hm] using popL
  · simpa only [PETargetCommit.candidate, hm] using
      (push_le (if rule.leftTop = 0 then blank else rule.leftTop)
        (PETargetCommit.push B rule.write h u) (PETargetCommit.push B rule.write h v)).trans pushR
  · simpa only [PETargetCommit.candidate, hm] using hL
  · simpa only [PETargetCommit.candidate, hm] using pushR
  · simpa only [PETargetCommit.candidate, hm] using hL
  · simpa only [PETargetCommit.candidate, hm] using hR

private def testBlank : Symbol 3 := 2
private def testWrite : Symbol 3 := 1
private def testRule (motion : PETargetCommit.Motion) : PETargetCommit.Rule 1 :=
  ⟨0, 0, 0, 0, 0, digit testWrite, motion⟩

-- The legal words and the actual rational candidate both materialize the
-- previously absent left blank as digit 3 on a left move from two empty stacks.
#guard (encode (F := ℚ) [testBlank]) = 3/8
#guard (encode (F := ℚ) (moveWords testBlank testWrite .left [] []).2) = 13/32
#guard PETargetCommit.candidate (8:ℚ) (digit testBlank) (testRule .left) (1:ℚ) 0 0 true = 13/32
#guard PETargetCommit.candidate (8:ℚ) (digit testBlank) (testRule .right) (1:ℚ) 0 0 false = 1/4
#guard PETargetCommit.candidate (8:ℚ) (digit testBlank) (testRule .right) (1:ℚ) 0 0 true = 0
#guard PETargetCommit.candidate (8:ℚ) (digit testBlank) (testRule .stay) (1:ℚ) 0 0 true = 1/4

#print axioms encode_cast
#print axioms encode_bounds
#print axioms explicit_blank_ne_empty
#print axioms encode_legal
#print axioms detector_scaled_near
#print axioms detector_scaled_nearQ
#print axioms push_scaled
#print axioms pop_scaled
#print axioms candidate_correct
#print axioms encodeBits_eq_stackEncoding
#print axioms push_weighted
#print axioms pop_weighted
#print axioms candidate_weighted
#print axioms candidate_difference_le

end CoconutDecember.PERunStack
