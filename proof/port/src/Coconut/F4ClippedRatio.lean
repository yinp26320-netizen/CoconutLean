import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Appendix F.3, Lemma F.4. Executable numerical registers for the clipped ratio.
The square computes the D.5 interpolant directly on its dyadic cell.
The connection to physical D.4–D.6 calls and ordinary-mode return is external. -/
namespace Coconut.F4ClippedRatio

/-- The count in (F.5), including the anchor precision. -/
def rounds (b t : ℕ) : ℕ := b + Nat.clog 2 (t+2)

/-- The working precision used for initialization and all rounds. -/
def workBits (n b t : ℕ) : ℕ := t + 2 * rounds b t + Nat.clog 2 n + 6

noncomputable def dyadic (t : ℕ) : ℝ := 1 / (2 : ℝ)^t

def squareBits (u : ℕ) : ℕ := (u-1)/2

def productBits (u : ℕ) : ℕ := u/2

private theorem dyadic_le_iff (u v : ℕ) : dyadic u ≤ dyadic v ↔ v ≤ u := by
  simp only [dyadic, one_div_le_one_div (by positivity : 0 < (2:ℝ)^u)
    (by positivity : 0 < (2:ℝ)^v), pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)]

private theorem local_unit (k : ℕ) : 1 / (4:ℝ)^k / 4 = dyadic (2*k + 2) := by
  rw [dyadic, pow_add, pow_mul, div_div]
  norm_num

/-- This characterizes the smallest square interpolation parameter. -/
theorem squareBits_spec (u k : ℕ) :
    1/(4:ℝ)^k/4 ≤ dyadic u ↔ squareBits u ≤ k := by
  rw [local_unit, dyadic_le_iff, squareBits]
  omega

/-- The product parameter accounts for doubling at the commit. -/
theorem productBits_spec (u k : ℕ) :
    1/(4:ℝ)^k/4 ≤ dyadic u / 2 ↔ productBits u ≤ k := by
  have h : dyadic u / 2 = dyadic (u+1) := by simp only [dyadic, div_div, pow_succ]
  rw [h, local_unit, dyadic_le_iff, productBits]
  omega

private theorem round_budget (n b t : ℕ) :
    (4:ℝ)^(rounds b t) * dyadic (workBits n b t) < dyadic t / 2 := by
  have hge : (1:ℝ) ≤ 2 ^ Nat.clog 2 n := one_le_pow₀ (by norm_num)
  simp only [workBits, dyadic, pow_add, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
  have ht : (0:ℝ) < 2^t := by positivity
  have hl : (0:ℝ) < 4^(rounds b t) := by positivity
  have hn : (0:ℝ) < 2^Nat.clog 2 n := by positivity
  rw [mul_one_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hge (mul_nonneg ht.le hl.le)]

private theorem ideal_tail {B y : ℝ} (b t : ℕ) (hB : dyadic b ≤ B) (hB1 : B ≤ 1)
    (_hy0 : 0 ≤ y) (hy1 : y ≤ 1/2) :
    y * (1-B)^((2:ℕ)^rounds b t) < dyadic t / 2 := by
  let M := (2:ℕ)^rounds b t
  have hcast : (M : ℝ) = 2^b * 2^(Nat.clog 2 (t+2)) := by
    simp [M, rounds, pow_add]
  have hclog : (t:ℝ)+2 ≤ (2:ℝ)^Nat.clog 2 (t+2) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (t+2)
  have hmass : (t:ℝ)+2 ≤ (M:ℝ)*B := by
    have hbase := (div_le_iff₀ (by positivity : (0:ℝ)<2^b)).mp hB
    rw [hcast]
    nlinarith [mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ (2:ℝ)^Nat.clog 2 (t+2))]
  have hcmp : 1-B ≤ Real.exp (-B) := by linarith [Real.add_one_le_exp (-B)]
  have hpow : (1 - B)^M ≤ Real.exp (-((M:ℝ)*B)) := by
    simpa only [← Real.exp_nat_mul, mul_neg] using pow_le_pow_left₀ (sub_nonneg.mpr hB1) hcmp M
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hlt : (2:ℝ)^t < Real.exp ((M:ℝ)*B) := calc
    _ ≤ (Real.exp 1)^t := pow_le_pow_left₀ (by norm_num) he t
    _ = Real.exp (t:ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ < _ := Real.exp_lt_exp.mpr (by linarith)
  have hstrict : (1-B)^M < dyadic t := by
    rw [Real.exp_neg, ← one_div] at hpow
    exact hpow.trans_lt ((one_div_lt_one_div (Real.exp_pos _) (by positivity : (0:ℝ)<2^t)).mpr hlt)
  change y * (1-B)^M < _
  nlinarith [mul_le_mul_of_nonneg_right hy1 (pow_nonneg (sub_nonneg.mpr hB1) M)]

/-- Value of the chord of the square on the enclosing dyadic cell. -/
def square (k : ℕ) (x : ℚ) : ℚ :=
  let g := (2 : ℚ)^k
  let m := ⌊x*g⌋
  let a := (m : ℚ)/g
  let b := ((m : ℚ)+1)/g
  (a+b)*x-a*b

private theorem chord_error (k : ℕ) (x : ℚ) :
    0 ≤ square k x - x^2 ∧ square k x - x^2 ≤ 1/(2 : ℚ)^(2*k+2) := by
  let g := (2 : ℚ)^k
  let m := ⌊x*g⌋
  let a := (m : ℚ)/g
  let b := ((m : ℚ)+1)/g
  have hg : 0 < g := by dsimp [g]; positivity
  have ha : a ≤ x := (div_le_iff₀ hg).2 (Int.floor_le _)
  have hb : x < b := (lt_div_iff₀ hg).2 (Int.lt_floor_add_one _)
  have hgap : b - a = 1/g := by dsimp [a,b]; ring
  have hdev : square k x - x^2 = (x-a)*(b-x) := by
    change (a+b)*x - a*b - x^2 = _
    ring
  have hpow : (2 : ℚ)^(2*k+2) = g^2*4 := by
    rw [pow_add, Nat.mul_comm 2 k, pow_mul]
    rfl
  rw [hdev]
  refine ⟨mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le), ?_⟩
  calc
    (x-a)*(b-x) ≤ (b-a)^2/4 := by nlinarith only [sq_nonneg ((x-a)-(b-x))]
    _ = 1/(2 : ℚ)^(2*k+2) := by rw [hgap,hpow]; ring

theorem square_spec (k : ℕ) (x : ℚ) (_hx0 : 0 ≤ (x : ℝ)) (_hx1 : (x : ℝ) ≤ 1) :
    0 ≤ (square k x : ℝ)-(x : ℝ)^2 ∧
      (square k x : ℝ)-(x : ℝ)^2 ≤ 1/(2 : ℝ)^(2*k+2) := by
  obtain ⟨hl, hu⟩ := chord_error k x
  have hlR : ((0 : ℚ) : ℝ) ≤ ((square k x - x^2 : ℚ) : ℝ) := Rat.cast_le.mpr hl
  have huR : ((square k x - x^2 : ℚ) : ℝ) ≤ ((1/(2 : ℚ)^(2*k+2) : ℚ) : ℝ) := Rat.cast_le.mpr hu
  push_cast at hlR huR
  exact ⟨hlR, huR⟩

/-- Polarization using two one-sided chord approximations at the same grid. -/
def multiply (k : ℕ) (x y : ℚ) : ℚ :=
  square k (|x+y|/2) - square k (|x-y|/2)

theorem multiply_spec (k : ℕ) (x y : ℚ) (hx : |(x : ℝ)| ≤ 1) (hy : |(y : ℝ)| ≤ 1) :
    |(multiply k x y : ℝ) - (x : ℝ)*(y : ℝ)| ≤ 1/(2 : ℝ)^(2*k+2) := by
  have hplus : |(x : ℝ)+y|/2 ≤ 1 := by linarith [abs_add_le (x : ℝ) y]
  have hminus : |(x : ℝ)-y|/2 ≤ 1 := by
    have h := abs_sub (x : ℝ) (y : ℝ)
    linarith
  have hp := square_spec k (|x+y|/2) (by push_cast; positivity) (by push_cast; exact hplus)
  have hm := square_spec k (|x-y|/2) (by push_cast; positivity) (by push_cast; exact hminus)
  push_cast at hp hm
  rw [div_pow, sq_abs] at hp hm
  unfold multiply
  push_cast
  rw [abs_le]
  constructor <;> linarith only [hp.1, hp.2, hm.1, hm.2]

/-- Saturation on the unit interval. -/
def clip01 {α : Type*} [LinearOrder α] [Zero α] [One α] (z : α) : α :=
  min 1 (max 0 z)

theorem clip_range (z : ℝ) : clip01 z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem clip_rat_cast (z : ℚ) : (↑(clip01 z : ℚ) : ℝ) = clip01 (z : ℝ) := by
  simp [clip01, Rat.cast_min, Rat.cast_max]

/-- Saturation does not increase the distance to a point of the unit interval. -/
theorem clip_error (z t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |clip01 z - t| ≤ |z - t| := by
  by_cases hz0 : z ≤ 0
  · rw [clip01, max_eq_left hz0, min_eq_right (show (0 : ℝ) ≤ 1 by norm_num),
      abs_of_nonpos (sub_nonpos.mpr ht0), abs_of_nonpos (sub_nonpos.mpr (hz0.trans ht0))]
    linarith
  · have hz0' := (lt_of_not_ge hz0).le
    rw [clip01, max_eq_right hz0']
    by_cases hz1 : z ≤ 1
    · rw [min_eq_right hz1]
    · have hz1' := (lt_of_not_ge hz1).le
      rw [min_eq_left hz1', abs_of_nonneg (sub_nonneg.mpr ht1),
        abs_of_nonneg (sub_nonneg.mpr (ht1.trans hz1'))]
      linarith

private theorem clipped_bounds {x y a b X T e η : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hnextY : b * (1 + a) ∈ Set.Icc (0 : ℝ) 1)
    (heX : |x - a| ≤ e) (heY : |y - b| ≤ e)
    (hX : |X - x ^ 2| ≤ η) (hT : |T - y * (1 + x)| ≤ η) :
    |clip01 X - a ^ 2| ≤ 3 * e + η ∧
      |clip01 T - b * (1 + a)| ≤ 3 * e + η := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans heX
  have hsum : |x + a| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg hx.1 ha.1)]
    linarith only [hx.2, ha.2]
  have hSqLip : |x ^ 2 - a ^ 2| ≤ 2 * e := by
    rw [show x ^ 2 - a ^ 2 = (x - a) * (x + a) by ring, abs_mul]
    calc
      |x - a| * |x + a| ≤ e * 2 :=
        mul_le_mul heX hsum (abs_nonneg _) he0
      _ = 2 * e := mul_comm _ _
  have hone : |1 + x| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg zero_le_one hx.1)]
    linarith only [hx.2]
  have hfirst : |(y - b) * (1 + x)| ≤ 2 * e := by
    rw [abs_mul]
    calc
      |y - b| * |1 + x| ≤ e * 2 :=
        mul_le_mul heY hone (abs_nonneg _) he0
      _ = 2 * e := mul_comm _ _
  have hsecond : |b * (x - a)| ≤ e := by
    rw [abs_mul, abs_of_nonneg hb.1]
    calc
      b * |x - a| ≤ 1 * e := mul_le_mul hb.2 heX (abs_nonneg _) zero_le_one
      _ = e := one_mul _
  have hMulLip : |y * (1 + x) - b * (1 + a)| ≤ 3 * e := by
    rw [show y * (1 + x) - b * (1 + a) = (y - b) * (1 + x) + b * (x - a) by ring]
    calc
      _ ≤ |(y - b) * (1 + x)| + |b * (x - a)| := abs_add_le _ _
      _ ≤ 2 * e + e := add_le_add hfirst hsecond
      _ = 3 * e := by ring
  have haSq : a ^ 2 ≤ 1 := by
    simpa only [one_pow] using (pow_le_pow_left₀ ha.1 ha.2 2)
  constructor
  · calc
      |clip01 X - a ^ 2| ≤ |X - a ^ 2| := clip_error X (a ^ 2) (sq_nonneg _) haSq
      _ ≤ |X - x ^ 2| + |x ^ 2 - a ^ 2| := abs_sub_le _ _ _
      _ ≤ η + 2 * e := add_le_add hX hSqLip
      _ ≤ 3 * e + η := by linarith
  · calc
      |clip01 T - b * (1 + a)| ≤ |T - b * (1 + a)| := clip_error T _ hnextY.1 hnextY.2
      _ ≤ |T - y * (1 + x)| + |y * (1 + x) - b * (1 + a)| := abs_sub_le _ _ _
      _ ≤ η + 3 * e := add_le_add hT hMulLip
      _ = 3 * e + η := add_comm _ _

/-- Substitute the D.5 and D.6 outputs from one snapshot of the old
registers. The product has error at most `η / 2` before it is doubled. -/
theorem round_error {x y a b X Y e η : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hnextY : b * (1 + a) ∈ Set.Icc (0 : ℝ) 1)
    (heX : |x - a| ≤ e) (heY : |y - b| ≤ e)
    (hX : |X - x^2| ≤ η) (hY : |Y - y * ((1 + x) / 2)| ≤ η / 2) :
    |clip01 X - a^2| ≤ 3 * e + η ∧
      |clip01 (2 * Y) - b * (1 + a)| ≤ 3 * e + η := by
  have hDouble : |2 * Y - y * (1 + x)| ≤ η := by
    rw [show 2 * Y - y * (1 + x) = 2 * (Y - y * ((1 + x) / 2)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * (η / 2) := mul_le_mul_of_nonneg_left hY (by norm_num)
      _ = η := by ring
  exact clipped_bounds hx ha hb hnextY heX heY hX hDouble

/-- The two live registers and the three temporary numerical slots of F.4. -/
structure State where
  x : ℚ
  y : ℚ
  halfFactor : ℚ := 0
  squared : ℚ := 0
  product : ℚ := 0

/-- The numerical value provided by ratio initialization. -/
def initialized (n u : ℕ) (A B : ℚ) : State :=
  let scale := (2 : ℚ)^u
  let coeff := (⌊scale / (n : ℚ)⌋ : ℚ) / scale
  ⟨1 - B, if n = 1 then A else A * coeff, 0, 0, 0⟩

private theorem initialY_spec (n u : ℕ) (A B : ℚ) (hn : 0 < n)
    (hA : (A : ℝ) ∈ Set.Icc 0 1) :
    let y := ((initialized n u A B).y : ℝ)
    y ∈ Set.Icc 0 1 ∧ |y - (A : ℝ) / n| ≤ dyadic u := by
  by_cases hOne : n = 1
  · subst n
    simpa [initialized, dyadic] using
      (show (A : ℝ) ∈ Set.Icc 0 1 ∧ (0 : ℝ) ≤ 1 / (2 : ℝ)^u from ⟨hA, by positivity⟩)
  let scale := (2 : ℝ)^u
  let q := (2 : ℚ)^u / (n : ℚ)
  let m := ⌊q⌋
  let coeff := (m : ℝ) / scale
  have hScale : 0 < scale := by dsimp [scale]; positivity
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ : (q : ℝ) = scale / (n : ℝ) := by simp [q, scale]
  have hFloor : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast Int.floor_le q
  have hNext : (q : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one q
  have hFloor0 : 0 ≤ (m : ℝ) := by
    exact_mod_cast (Int.floor_nonneg.mpr (show (0 : ℚ) ≤ q by dsimp [q]; positivity))
  have hDivide : (q : ℝ) / scale = 1 / (n : ℝ) := by
    rw [hQ]
    field_simp
  have hCoeff0 : 0 ≤ coeff := div_nonneg hFloor0 hScale.le
  have hCoeff : coeff ≤ 1 / (n : ℝ) :=
    (div_le_div_of_nonneg_right hFloor hScale.le).trans_eq hDivide
  have hGap : 1 / (n : ℝ) - coeff ≤ 1 / scale := by
    have ht := div_lt_div_of_pos_right hNext hScale
    rw [add_div, hDivide] at ht
    linarith
  have hValue : ((initialized n u A B).y : ℝ) = (A : ℝ) * coeff := by
    simp [initialized, hOne, coeff, m, q, scale]
  dsimp only
  rw [hValue]
  constructor
  · refine ⟨mul_nonneg hA.1 hCoeff0, ?_⟩
    have hCoeff1 := hCoeff.trans (div_le_self (by norm_num) hN1)
    simpa using mul_le_mul hA.2 hCoeff1 hCoeff0 (by norm_num : (0 : ℝ) ≤ 1)
  · rw [show (A : ℝ) * coeff - (A : ℝ) / n =
        -((A : ℝ) * (1 / (n : ℝ) - coeff)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hA.1 (sub_nonneg.mpr hCoeff))]
    simpa [dyadic, scale] using mul_le_mul hA.2 hGap (sub_nonneg.mpr hCoeff)
      (by norm_num : (0 : ℝ) ≤ 1)

private def idealX (B : ℝ) (j : ℕ) : ℝ := (1 - B)^((2 : ℕ)^j)

private def idealY (B target : ℝ) (j : ℕ) : ℝ := target * (1 - idealX B j)

private theorem ideal_step (B target : ℝ) (j : ℕ) :
    idealX B (j+1) = (idealX B j)^2 ∧
      idealY B target (j+1) = idealY B target j * (1 + idealX B j) := by
  have hx : idealX B (j+1) = (idealX B j)^2 := by
    simp only [idealX, pow_succ (2 : ℕ), pow_mul]
  exact ⟨hx, by simp only [idealY, hx]; ring⟩

private theorem ideal_box {B target : ℝ} (hB : B ∈ Set.Icc 0 1)
    (ht : target ∈ Set.Icc 0 (1/2)) (j : ℕ) :
    idealX B j ∈ Set.Icc 0 1 ∧ idealY B target j ∈ Set.Icc 0 1 := by
  have hx : idealX B j ∈ Set.Icc 0 1 :=
    ⟨pow_nonneg (sub_nonneg.mpr hB.2) _, pow_le_one₀ (sub_nonneg.mpr hB.2) (by linarith [hB.1])⟩
  refine ⟨hx, mul_nonneg ht.1 (sub_nonneg.mpr hx.2), ?_⟩
  exact (mul_le_of_le_one_right ht.1 (by linarith [hx.1])).trans (ht.2.trans (by norm_num))

private theorem idealY_zero (n : ℕ) (A B : ℝ) (hn : 0 < n) (hB : 0 < B) :
    idealY B (A / ((n : ℝ) * B)) 0 = A / (n : ℝ) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [idealY, idealX, pow_zero, pow_one]
  field_simp
  ring

/-- All temporary numerical slots have been cleared. -/
def State.Clean (s : State) : Prop :=
  s.halfFactor = 0 ∧ s.squared = 0 ∧ s.product = 0

private def stage (u : ℕ) (old : State) : State :=
  let v := (1 + old.x) / 2
  { old with halfFactor := v
             squared := square (squareBits u) old.x
             product := multiply (productBits u) old.y v }

/-- Both candidates use the same old registers. Commit both clipped results
and clear all scratch slots. -/
def step (u : ℕ) (old : State) : State :=
  let saved := stage u old
  ⟨clip01 saved.squared, clip01 (2 * saved.product), 0, 0, 0⟩

private theorem step_box (u : ℕ) (old : State) :
    ((step u old).x : ℝ) ∈ Set.Icc 0 1 ∧ ((step u old).y : ℝ) ∈ Set.Icc 0 1 := by
  have bounded (z : ℚ) : (↑(clip01 z : ℚ) : ℝ) ∈ Set.Icc 0 1 := by
    rw [clip_rat_cast]
    exact clip_range _
  exact ⟨bounded _, bounded _⟩

private theorem stage_error (u : ℕ) (s : State)
    (hx : (s.x : ℝ) ∈ Set.Icc 0 1) (hy : (s.y : ℝ) ∈ Set.Icc 0 1) :
    |((stage u s).squared : ℝ) - (s.x : ℝ)^2| ≤ dyadic u ∧
      |((stage u s).product : ℝ) - (s.y : ℝ) * ((1 + (s.x : ℝ)) / 2)| ≤ dyadic u / 2 := by
  have hs := square_spec (squareBits u) s.x hx.1 hx.2
  refine ⟨?_, ?_⟩
  · change |(square (squareBits u) s.x : ℝ) - (s.x : ℝ)^2| ≤ _
    rw [abs_of_nonneg hs.1]
    have hPrecision := (squareBits_spec u (squareBits u)).2 le_rfl
    rw [local_unit] at hPrecision
    exact hs.2.trans hPrecision
  · let v : ℚ := (1+s.x)/2
    have hv : (v : ℝ) = (1 + (s.x : ℝ)) / 2 := by simp [v]
    have hvAbs : |(v : ℝ)| ≤ 1 := by
      rw [hv, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    have hp := multiply_spec (productBits u) s.y v
      (by rw [abs_of_nonneg hy.1]; exact hy.2) hvAbs
    have hPrecision := (productBits_spec u (productBits u)).2 le_rfl
    rw [local_unit] at hPrecision
    change |(multiply (productBits u) s.y v : ℝ) - (s.y : ℝ) * ((1 + (s.x : ℝ)) / 2)| ≤ _
    rw [← hv]
    exact hp.trans hPrecision

/-- Iterate the synchronous update for the prescribed number of rounds. -/
def iterate (u : ℕ) : ℕ → State → State
  | 0, s => s
  | j+1, s => step u (iterate u j s)

/-- Execute the F.4 numerical routine with the paper's count and working precision. -/
def run (n b t : ℕ) (A B : ℚ) : State :=
  let u := workBits n b t
  iterate u (rounds b t) (initialized n u A B)

private theorem propagate (u : ℕ) (B target : ℝ) (s : State)
    (hB : B ∈ Set.Icc 0 1) (ht : target ∈ Set.Icc 0 (1/2))
    (hx : (s.x : ℝ) ∈ Set.Icc 0 1)
    (hy : (s.y : ℝ) ∈ Set.Icc 0 1) (hc : s.Clean)
    (hxe : |(s.x : ℝ) - idealX B 0| ≤ dyadic u)
    (hye : |(s.y : ℝ) - idealY B target 0| ≤ dyadic u) (j : ℕ) :
    let out := iterate u j s
    (out.x : ℝ) ∈ Set.Icc 0 1 ∧ (out.y : ℝ) ∈ Set.Icc 0 1 ∧ out.Clean ∧
      |(out.x : ℝ) - idealX B j| ≤ (4 : ℝ)^j * dyadic u ∧
      |(out.y : ℝ) - idealY B target j| ≤ (4 : ℝ)^j * dyadic u := by
  induction j with
  | zero => simpa [iterate] using And.intro hx (And.intro hy (And.intro hc (And.intro hxe hye)))
  | succ j ih =>
    let old := iterate u j s
    obtain ⟨hxOld, hyOld, _, hxErr, hyErr⟩ := ih
    have hIdeal := ideal_box hB ht j
    have hIdealNext := ideal_box hB ht (j+1)
    have hEq := ideal_step B target j
    obtain ⟨hSq, hMul⟩ := stage_error u old hxOld hyOld
    have hyNext := hIdealNext.2
    rw [hEq.2] at hyNext
    have hError := round_error hxOld hIdeal.1 hIdeal.2 hyNext hxErr hyErr hSq hMul
    have hDyadic : 0 ≤ dyadic u := by unfold dyadic; positivity
    have hGrow : dyadic u ≤ (4 : ℝ)^j * dyadic u := by
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)) hDyadic
    have hBound : 3 * ((4 : ℝ)^j * dyadic u) + dyadic u ≤ (4 : ℝ)^(j+1) * dyadic u := by
      rw [pow_succ]
      nlinarith only [hGrow]
    have bounds := step_box u old
    refine ⟨bounds.1, bounds.2, ⟨rfl,rfl,rfl⟩, ?_, ?_⟩
    · change |(↑(clip01 (stage u old).squared : ℚ) : ℝ) - idealX B (j+1)| ≤ _
      rw [clip_rat_cast, hEq.1]
      exact hError.1.trans hBound
    · change |(↑(clip01 (2 * (stage u old).product) : ℚ) : ℝ) - idealY B target (j+1)| ≤ _
      rw [clip_rat_cast, Rat.cast_mul, Rat.cast_ofNat, hEq.2]
      exact hError.2.trans hBound

/-- F.4 gives a strictly accurate ratio in the unit box and a clean numerical
return state. The saved rational readings are supplied by the caller. -/
theorem run_spec (n b t : ℕ) (A B : ℚ) (hn : 0 < n)
    (hA : (A : ℝ) ∈ Set.Icc 0 1) (hB : (B : ℝ) ∈ Set.Icc 0 1)
    (hAnchor : dyadic b ≤ (B : ℝ))
    (hTarget : (A : ℝ) / ((n : ℝ) * (B : ℝ)) ∈ Set.Icc 0 (1/2)) :
    let out := run n b t A B
    (out.x : ℝ) ∈ Set.Icc 0 1 ∧ (out.y : ℝ) ∈ Set.Icc 0 1 ∧ out.Clean ∧
       |(out.y : ℝ) - (A : ℝ) / ((n : ℝ) * (B : ℝ))| < dyadic t := by
  let u := workBits n b t
  let target := (A : ℝ) / ((n : ℝ) * (B : ℝ))
  let s := initialized n u A B
  let out := run n b t A B
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le (by unfold dyadic; positivity) hAnchor
  have hInitX : (s.x : ℝ) = 1 - (B : ℝ) := by simp [s, initialized]
  have hx : (s.x : ℝ) ∈ Set.Icc 0 1 := by
    rw [hInitX]
    exact ⟨sub_nonneg.mpr hB.2, by linarith [hB.1]⟩
  have hClean : s.Clean := ⟨rfl,rfl,rfl⟩
  have hxe : |(s.x : ℝ) - idealX (B : ℝ) 0| ≤ dyadic u := by
    rw [hInitX]
    simp only [idealX, pow_zero, pow_one, sub_self, abs_zero]
    unfold dyadic
    positivity
  obtain ⟨hy, hye⟩ := initialY_spec n u A B hn hA
  have hyError : |(s.y : ℝ) - idealY (B : ℝ) target 0| ≤ dyadic u := by
    rw [idealY_zero n (A : ℝ) (B : ℝ) hn hBpos]
    exact hye
  obtain ⟨hxRun, hyRun, hClear, _, hError⟩ :=
    propagate u (B : ℝ) target s hB hTarget hx hy hClean hxe hyError (rounds b t)
  have hTail : |idealY (B : ℝ) target (rounds b t) - target| < dyadic t / 2 := by
    have h := ideal_tail b t hAnchor hB.2 hTarget.1 hTarget.2
    have hpos : 0 ≤ target * idealX (B : ℝ) (rounds b t) :=
      mul_nonneg hTarget.1 (ideal_box hB hTarget _).1.1
    rw [show idealY (B : ℝ) target (rounds b t) - target =
      -(target * idealX (B : ℝ) (rounds b t)) by unfold idealY; ring, abs_neg, abs_of_nonneg hpos]
    exact h
  refine ⟨hxRun, hyRun, hClear, ?_⟩
  calc
    |(out.y : ℝ) - target| ≤
      |(out.y : ℝ) - idealY (B : ℝ) target (rounds b t)| +
        |idealY (B : ℝ) target (rounds b t) - target| := abs_sub_le _ _ _
    _ < dyadic t / 2 + dyadic t / 2 :=
      add_lt_add (hError.trans_lt (round_budget n b t)) hTail
    _ = _ := by ring

#guard rounds 0 0 == 1
#guard workBits 3 0 0 == 10
#guard (run 1 0 0 (1/2) 1).y == 1/2
#guard (run 3 0 0 1 1).y == 341/1024
#guard (run 3 3 0 0 (1/8)).y == 0
#guard (let out := run 3 2 2 (1/4) (1/4);
        out.y = 725661955215/2199023255552 ∧
          out.halfFactor = 0 ∧ out.squared = 0 ∧ out.product = 0)

end Coconut.F4ClippedRatio
