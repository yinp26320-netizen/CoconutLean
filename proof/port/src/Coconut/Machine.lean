import Coconut.Stack
import Coconut.Compiler

/-! Section 3.2: legal list configurations, an independent discrete step, and
the real ReLU branch-selection update. None in the table is an absorbing halt.
Every candidate, including unselected candidates, receives a fixed rational bound. -/
namespace Coconut.Machine

open scoped BigOperators
open Coconut.Stack

inductive Direction | left | right | stay
  deriving DecidableEq

structure Rule (q m : ℕ) where
  next : Fin q
  write : Fin m
  direction : Direction

structure Program (q m : ℕ) where
  blank : Fin m
  table : Fin q → Fin m → Option (Rule q m)

@[ext] structure Config (q m : ℕ) where
  state : Fin q
  left : List (Fin m)
  right : List (Fin m)

@[ext] structure Encoded (q : ℕ) where
  control : Fin q → ℝ
  left : ℝ
  right : ℝ

def oneHot {q : ℕ} (a : Fin q) : Fin q → ℝ := fun i => if i = a then 1 else 0

noncomputable def encodeConfig {q m : ℕ} (c : Config q m) : Encoded q :=
  ⟨oneHot c.state, encode c.left, encode c.right⟩

def Legal {q m : ℕ} (x : Encoded q) : Prop := ∃ c : Config q m, encodeConfig c = x

def applyRule {q m : ℕ} (blank : Fin m) (r : Rule q m) (c : Config q m) : Config q m :=
  match r.direction with
  | .right => ⟨r.next, r.write :: c.left, c.right.tail⟩
  | .left => ⟨r.next, c.left.tail, c.left.headD blank :: r.write :: c.right.tail⟩
  | .stay => ⟨r.next, c.left, r.write :: c.right.tail⟩

/-- Only the old control and old current symbol choose the instruction. -/
def step {q m : ℕ} (M : Program q m) (c : Config q m) : Config q m :=
  match M.table c.state (c.right.headD M.blank) with
  | none => c
  | some r => applyRule M.blank r c

theorem halt_identity {q m : ℕ} (M : Program q m) (c : Config q m)
    (h : M.table c.state (c.right.headD M.blank) = none) : step M c = c := by
  unfold step
  rw [h]

theorem alphabet_nonempty {q m : ℕ} (M : Program q m) : 0 < m := by
  have := M.blank.isLt
  omega

theorem control_nonempty {q m : ℕ} (c : Config q m) : 0 < q := by
  have := c.state.isLt
  omega

def tag {m : ℕ} (xs : List (Fin m)) : Fin (m + 1) :=
  ⟨top xs, Nat.lt_succ_of_le (top_le xs)⟩

def readTag {m : ℕ} (blank : Fin m) (u : Fin (m + 1)) : Fin m :=
  if h : u.val = 0 then blank else ⟨u.val - 1, by have := u.isLt; omega⟩

theorem readTag_tag {m : ℕ} (blank : Fin m) (xs : List (Fin m)) :
    readTag blank (tag xs) = xs.headD blank := by
  cases xs with
  | nil => simp [readTag, tag, top]
  | cons d ds =>
    simp [readTag, tag, top]

theorem pop_tag {m : ℕ} (xs : List (Fin m)) :
    base m * encode xs - ((tag xs).val : ℝ) = encode xs.tail := by
  cases xs with
  | nil => simp [tag, top, encode]
  | cons d ds => simpa [tag, top, digit, Nat.cast_add] using pop_cons d ds

theorem detector_tag {m : ℕ} (u : Fin (m + 1)) (xs : List (Fin m)) :
    detector m u.val (encode xs) = if u = tag xs then 1 else 0 := by
  simp [detector_encode, Fin.ext_iff, tag]

abbrev Branch (q m : ℕ) := Fin q × Fin (m + 1) × Fin (m + 1)

def active {q m : ℕ} (c : Config q m) : Branch q m := ⟨c.state, tag c.left, tag c.right⟩

noncomputable def flag {q m : ℕ} (x : Encoded q) (b : Branch q m) : ℝ :=
  relu (x.control b.1 + detector m b.2.1.val x.left + detector m b.2.2.val x.right - 2)

theorem flag_encode {q m : ℕ} (c : Config q m) (b : Branch q m) :
    flag (encodeConfig c) b = if b = active c then 1 else 0 := by
  rcases b with ⟨a, u, v⟩
  simp only [flag, encodeConfig, detector_tag, oneHot]
  by_cases ha : a = c.state <;> by_cases hu : u = tag c.left <;> by_cases hv : v = tag c.right
  all_goals norm_num [ha, hu, hv, active, Prod.mk.injEq, relu]

theorem flag_one_hot {q m : ℕ} (c : Config q m) :
    ∃! b : Branch q m, flag (encodeConfig c) b = 1 := by
  refine ⟨active c, ?_, ?_⟩
  · simp [flag_encode]
  · intro b hb
    by_contra h
    simp [flag_encode, h] at hb

noncomputable def candidate {q m : ℕ} (M : Program q m) (x : Encoded q)
    (b : Branch q m) : Encoded q :=
  match M.table b.1 (readTag M.blank b.2.2) with
  | none => ⟨oneHot b.1, x.left, x.right⟩
  | some r =>
    let pl := base m * x.left - (b.2.1.val : ℝ)
    let pr := base m * x.right - (b.2.2.val : ℝ)
    match r.direction with
    | .right => ⟨oneHot r.next, (digit r.write + x.left) / base m, pr⟩
    | .left => ⟨oneHot r.next, pl, (digit (readTag M.blank b.2.1) +
        (digit r.write + pr) / base m) / base m⟩
    | .stay => ⟨oneHot r.next, x.left, (digit r.write + pr) / base m⟩

theorem candidate_active {q m : ℕ} (M : Program q m) (c : Config q m) :
    candidate M (encodeConfig c) (active c) = encodeConfig (step M c) := by
  simp only [candidate, active, readTag_tag, step, encodeConfig]
  cases ht : M.table c.state (c.right.headD M.blank) with
  | none => rfl
  | some r =>
    cases hd : r.direction <;>
      simp [applyRule, hd, encode, ← pop_tag]

/-- The control multiplier in sourceStep is fixed by the finite table, not an
unknown real register. Thus its multiplication by the flag is a constant weight. -/
theorem candidate_control_independent {q m : ℕ} (M : Program q m) (b : Branch q m)
    (x y : Encoded q) : (candidate M x b).control = (candidate M y b).control := by
  unfold candidate
  cases ht : M.table b.1 (readTag M.blank b.2.2) with
  | none => rfl
  | some r => cases hd : r.direction <;> simp [hd]

def radius (m : ℕ) : ℚ := 5 * (m : ℚ) + 3

theorem radius_eq (m : ℕ) : (radius m : ℝ) = base m + 3 * (m : ℝ) + 1 := by
  simp [radius, base]
  ring

theorem abs_encode_le_one {m : ℕ} (xs : List (Fin m)) : |encode xs| ≤ 1 := by
  rw [abs_of_nonneg (encode_bounds xs).1]
  linarith [(encode_bounds xs).2, cap_lt_half m]

theorem tail_bound {m : ℕ} (xs : List (Fin m)) (u : Fin (m + 1)) :
    |base m * encode xs - (u.val : ℝ)| ≤ base m + (m : ℝ) := by
  have hu : (u.val : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt_succ u.isLt)
  calc
    _ ≤ |base m * encode xs| + |(u.val : ℝ)| := abs_sub _ _
    _ = base m * |encode xs| + (u.val : ℝ) := by
      rw [abs_mul, abs_of_pos (base_pos m),
        abs_of_nonneg (show 0 ≤ (u.val : ℝ) from Nat.cast_nonneg _)]
    _ ≤ base m + (m : ℝ) := by
      nlinarith [abs_encode_le_one xs, base_pos m]

theorem push_bound {m : ℕ} (d : Fin m) (x : ℝ) :
    |(digit d + x) / base m| ≤ (m : ℝ) + |x| := by
  calc
    _ = |digit d + x| / base m := by rw [abs_div, abs_of_pos (base_pos m)]
    _ ≤ |digit d + x| := div_le_self (abs_nonneg _) (le_of_lt (base_gt_one m))
    _ ≤ |digit d| + |x| := abs_add_le _ _
    _ ≤ (m : ℝ) + |x| := by rw [abs_of_pos (digit_pos d)]; exact add_le_add_left (digit_le d) _

theorem candidate_bounds {q m : ℕ} (M : Program q m) (c : Config q m) (b : Branch q m) :
    |(candidate M (encodeConfig c) b).left| ≤ (radius m : ℝ) ∧
    |(candidate M (encodeConfig c) b).right| ≤ (radius m : ℝ) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hb := base_pos m
  have hl := abs_encode_le_one c.left
  have hr := abs_encode_le_one c.right
  have hpl := tail_bound c.left b.2.1
  have hpr := tail_bound c.right b.2.2
  rw [radius_eq]
  unfold candidate
  cases ht : M.table b.1 (readTag M.blank b.2.2) with
  | none => simp only [encodeConfig]; constructor <;> linarith
  | some r =>
    have hp1 := push_bound r.write (encode c.left)
    have hp2 := push_bound r.write (base m * encode c.right - (b.2.2.val : ℝ))
    have hp3 := push_bound (readTag M.blank b.2.1)
      ((digit r.write + (base m * encode c.right - (b.2.2.val : ℝ))) / base m)
    cases hd : r.direction <;> simp only [hd, encodeConfig] <;> constructor <;> linarith

noncomputable def sourceStep {q m : ℕ} (M : Program q m) (x : Encoded q) : Encoded q :=
  ⟨fun i => ∑ b : Branch q m, flag x b * (candidate M x b).control i,
   ∑ b : Branch q m, gate (radius m) (candidate M x b).left (flag x b),
   ∑ b : Branch q m, gate (radius m) (candidate M x b).right (flag x b)⟩

theorem gated_left {q m : ℕ} (M : Program q m) (c : Config q m) (b : Branch q m) :
    gate (radius m) (candidate M (encodeConfig c) b).left (flag (encodeConfig c) b) =
      if b = active c then (candidate M (encodeConfig c) b).left else 0 := by
  rw [flag_encode]
  split_ifs
  · exact gate_one _ _
  · exact gate_zero (candidate_bounds M c b).1

theorem gated_right {q m : ℕ} (M : Program q m) (c : Config q m) (b : Branch q m) :
    gate (radius m) (candidate M (encodeConfig c) b).right (flag (encodeConfig c) b) =
      if b = active c then (candidate M (encodeConfig c) b).right else 0 := by
  rw [flag_encode]
  split_ifs
  · exact gate_one _ _
  · exact gate_zero (candidate_bounds M c b).2

theorem sourceStep_encode {q m : ℕ} (M : Program q m) (c : Config q m) :
    sourceStep M (encodeConfig c) = encodeConfig (step M c) := by
  rw [← candidate_active M c]
  apply Encoded.ext
  · funext i
    simp [sourceStep, flag_encode]
  · simp [sourceStep, gated_left]
  · simp [sourceStep, gated_right]

theorem sourceStep_legal {q m : ℕ} (M : Program q m) {x : Encoded q} (hx : Legal (m := m) x) :
    Legal (m := m) (sourceStep M x) := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨step M c, (sourceStep_encode M c).symm⟩

theorem sourceStep_bounds {q m : ℕ} (M : Program q m) (c : Config q m) :
    (0 ≤ (sourceStep M (encodeConfig c)).left ∧
      (sourceStep M (encodeConfig c)).left ≤ cap m) ∧
    (0 ≤ (sourceStep M (encodeConfig c)).right ∧
      (sourceStep M (encodeConfig c)).right ≤ cap m) := by
  rw [sourceStep_encode]
  exact ⟨encode_bounds (step M c).left, encode_bounds (step M c).right⟩

end Coconut.Machine
