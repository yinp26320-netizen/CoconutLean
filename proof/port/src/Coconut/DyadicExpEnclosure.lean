import Mathlib.Data.Rat.Floor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Appendix D.2.1. The integer state is stored on the 2^P grid.
The Horner factors are visited from k=K down to k=1. -/
namespace Coconut.DyadicExpEnclosure

def step (Z : ℤ) (R : ℕ) (T : ℤ) (k : ℕ) (H : ℤ) : ℤ :=
  T + (Z*H).fdiv ((k : ℤ)*2^R)

def horner (Z : ℤ) (R : ℕ) (T : ℤ) : ℕ → ℤ → ℤ
  | 0, H => H
  | k+1, H => horner Z R T k (step Z R T (k+1) H)

noncomputable def exactHorner (y : ℝ) : ℕ → ℝ → ℝ
  | 0, h => h
  | k+1, h => exactHorner y k (1 + (y / ((k+1 : ℕ) : ℝ)) * h)

private theorem fdiv_bounds (a b : ℤ) (hb : 0 < b) :
    ((a.fdiv b : ℤ) : ℝ) ≤ (a : ℝ)/(b : ℝ) ∧
      (a : ℝ)/(b : ℝ) < ((a.fdiv b : ℤ) : ℝ)+1 := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Int.fdiv_eq_ediv_of_nonneg a hb.le]
  constructor
  · apply (le_div_iff₀ hbr).2
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  · apply (div_lt_iff₀ hbr).2
    exact_mod_cast Int.lt_ediv_add_one_mul_self a hb

private theorem step_range (Z : ℤ) (R : ℕ) (T : ℤ) (k : ℕ) (H : ℤ)
    (hT : 0 < T) (hk : 0 < k) (hz : |(Z : ℝ)/2^R| ≤ 1/2)
    (hh : 0 ≤ H ∧ H ≤ 2*T) : 0 ≤ step Z R T k H ∧ step Z R T k H ≤ 2*T := by
  let b : ℤ := (k : ℤ) * 2^R
  have hb : 0 < b := by dsimp [b]; positivity
  have hrk : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrh : (0 : ℝ) ≤ H := by exact_mod_cast hh.1
  have hrh2 : (H : ℝ) ≤ 2*(T : ℝ) := by exact_mod_cast hh.2
  have hid : ((Z*H : ℤ) : ℝ)/(b : ℝ) = ((Z : ℝ)/2^R) * (H : ℝ) / k := by
    dsimp [b]
    push_cast
    ring
  have habs : |((Z*H : ℤ) : ℝ)/(b : ℝ)| ≤ (T : ℝ) := by
    rw [hid, abs_div, abs_mul, abs_of_nonneg hrh, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k)]
    apply (div_le_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_right hz hrh
    have htt : (T : ℝ) ≤ (T : ℝ)*k := by
      simpa using mul_le_mul_of_nonneg_left hrk (by positivity : (0 : ℝ) ≤ T)
    linarith
  obtain ⟨hl, hu⟩ := abs_le.mp habs
  obtain ⟨hfloor, hnext⟩ := fdiv_bounds (Z*H) b hb
  have li : -T < (Z*H).fdiv b + 1 := by exact_mod_cast (lt_of_le_of_lt hl hnext)
  have ui : (Z*H).fdiv b ≤ T := by exact_mod_cast hfloor.trans hu
  change 0 ≤ T + (Z*H).fdiv b ∧ T + (Z*H).fdiv b ≤ 2*T
  omega

/-- The bound applies after every suffix of the descending iteration. -/
theorem horner_range (Z : ℤ) (R : ℕ) (T : ℤ) (hT : 0 < T)
    (hy : |(Z : ℝ)/(2 : ℝ)^R| ≤ 1/2) (k : ℕ) (H : ℤ)
    (hH : 0 ≤ H ∧ H ≤ 2*T) :
    0 ≤ horner Z R T k H ∧ horner Z R T k H ≤ 2*T := by
  induction k generalizing H with
  | zero => exact hH
  | succ k ih =>
    exact ih _ (step_range Z R T (k+1) H hT (Nat.succ_pos _) hy hH)

private theorem step_error (Z : ℤ) (R : ℕ) (T : ℤ) (k : ℕ) (H : ℤ) (h : ℝ)
    (hT : 0 < T) (hk : 0 < k) (hy : |(Z : ℝ)/(2 : ℝ)^R| ≤ 1/2) :
    |(step Z R T k H : ℝ)/(T : ℝ) - (1 + ((Z : ℝ)/(2 : ℝ)^R)/(k : ℝ)*h)| <
      (1/2 : ℝ) * |(H : ℝ)/(T : ℝ) - h| + 1/(T : ℝ) := by
  let t := (T : ℝ)
  let y := (Z : ℝ)/(2 : ℝ)^R
  let d := (k : ℤ)*2^R
  let q := (Z*H).fdiv d
  let u := (Z*H : ℤ) / (d : ℝ)
  have ht : 0 < t := by
    change (0 : ℝ) < (T : ℝ)
    exact_mod_cast hT
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hbase : (0 : ℝ) < (2 : ℝ)^R := by positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hfloor : (q : ℝ) ≤ u ∧ u < (q : ℝ) + 1 := fdiv_bounds _ _ hd
  have hstep : (step Z R T k H : ℝ) / t = 1 + (q : ℝ)/t := by
    change ((T + q : ℤ) : ℝ) / t = _
    rw [Int.cast_add, add_div]
    rw [div_self ht.ne']
  have hexact : 1 + y/(k : ℝ)*((H : ℝ)/t) = 1 + u/t := by
    dsimp [u, d, y]
    push_cast
    field_simp
  have hround0 : |(q : ℝ) - u| < 1 :=
    abs_lt.mpr ⟨by linarith [hfloor.2], by linarith [hfloor.1]⟩
  have hround : |(step Z R T k H : ℝ)/t - (1 + y/(k : ℝ)*((H : ℝ)/t))| < 1/t := by
    rw [hstep, hexact, show (1 + (q : ℝ)/t) - (1 + u/t) = ((q : ℝ)-u)/t by rw [sub_div]; ring,
      abs_div, abs_of_pos ht]
    exact div_lt_div_of_pos_right hround0 ht
  have hmult : |y/(k : ℝ)| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hk']
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact (div_le_div_of_nonneg_right hy hk'.le).trans (div_le_self (by norm_num) hk1)
  have hcont :
      |(1 + y/(k : ℝ)*((H : ℝ)/t)) - (1 + y/(k : ℝ)*h)| ≤
        (1/2 : ℝ)*|(H : ℝ)/t-h| := by
    rw [show (1 + y/(k : ℝ)*((H : ℝ)/t)) - (1 + y/(k : ℝ)*h) =
      y/(k : ℝ)*((H : ℝ)/t-h) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hmult (abs_nonneg _)
  let a := (step Z R T k H : ℝ)/t
  let b := 1 + y/(k : ℝ)*((H : ℝ)/t)
  let c := 1 + y/(k : ℝ)*h
  change |a-c| < (1/2 : ℝ)*|(H : ℝ)/t-h| + 1/t
  calc
    _ = |(a-b)+(b-c)| := by ring_nf
    _ ≤ |a-b|+|b-c| := abs_add_le _ _
    _ < 1/t + (1/2 : ℝ)*|(H : ℝ)/t-h| := add_lt_add_of_lt_of_le hround hcont
    _ = _ := add_comm _ _

/-- The half-contraction and one grid-unit rounding loss preserve a
strict two-unit error throughout the loop. -/
theorem horner_error (Z : ℤ) (R : ℕ) (T : ℤ) (hT : 0 < T)
    (hy : |(Z : ℝ)/(2 : ℝ)^R| ≤ 1/2) (k : ℕ) (H : ℤ) (h : ℝ)
    (hclose : |(H : ℝ)/(T : ℝ)-h| < 2/(T : ℝ)) :
    |(horner Z R T k H : ℝ)/(T : ℝ)-exactHorner ((Z : ℝ)/(2 : ℝ)^R) k h| < 2/(T : ℝ) := by
  induction k generalizing H h with
  | zero => exact hclose
  | succ k ih =>
    unfold horner exactHorner
    apply ih
    refine (step_error Z R T (k+1) H h hT (Nat.succ_pos _) hy).trans ?_
    calc
      _ < (1/2 : ℝ) * (2/(T : ℝ)) + 1/(T : ℝ) :=
        add_lt_add_left (mul_lt_mul_of_pos_left hclose (by norm_num)) _
      _ = _ := by ring

private theorem exactHorner_expand (y : ℝ) (k : ℕ) (h : ℝ) :
    exactHorner y k h = (∑ i ∈ Finset.range k, y^i / (i.factorial : ℝ)) +
      y^k / (k.factorial : ℝ) * h := by
  induction k generalizing h with
  | zero => simp [exactHorner]
  | succ k ih =>
    rw [exactHorner, ih, Finset.sum_range_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hk : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
    field_simp
    ring

private theorem exactHorner_tail (y : ℝ) (K : ℕ) (hy : |y| ≤ 1/2) :
    |exactHorner y K 1 - Real.exp y| ≤ 1 / (2 : ℝ)^K := by
  have hsum : exactHorner y K 1 = ∑ i ∈ Finset.range (K+1), y^i / (i.factorial : ℝ) := by
    rw [exactHorner_expand, Finset.sum_range_succ, mul_one]
  have hf : (1 : ℝ) ≤ ((K+1).factorial : ℝ) := by
    exact_mod_cast (Nat.factorial_pos (K+1))
  have hk : (1 : ℝ) ≤ ((K+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K+1)
  have hratio : ((K+1).succ : ℝ) / (((K+1).factorial : ℝ) * (K+1 : ℕ)) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).2
    push_cast
    push_cast at hk
    nlinarith [mul_nonneg (sub_nonneg.mpr hf) (by positivity : (0 : ℝ) ≤ (K:ℝ)+1)]
  rw [hsum, abs_sub_comm]
  calc
    _ ≤ _ := Real.exp_bound (show |y| ≤ 1 by linarith) (by omega : 0 < K+1)
    _ ≤ (1/2 : ℝ)^(K+1) * 2 :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hy _) hratio (by positivity) (by positivity)
    _ = 1 / (2 : ℝ)^K := by rw [pow_succ, div_pow, one_pow]; ring

private theorem exp_half_range (y : ℝ) (hy : |y| ≤ 1/2) : Real.exp y ≤ 2 := by
  have hy' : y ≤ 1/2 := (le_abs_self y).trans hy
  calc
    Real.exp y ≤ Real.exp (1/2) := Real.exp_le_exp.mpr hy'
    _ ≤ 1 / (1 - (1/2 : ℝ)) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ = 2 := by norm_num

private theorem squareFloorError {T H q : ℤ} {e : ℝ}
    (hT : 0 < T) (hH : 0 ≤ H ∧ H ≤ 2*T) (he : 0 ≤ e ∧ e ≤ 2)
    (herr : |(H : ℝ) / (T : ℝ) - e| < 3 / (T : ℝ))
    (hfloor : (q : ℝ) ≤ (H : ℝ)^2 / (T : ℝ) ∧
      (H : ℝ)^2 / (T : ℝ) < (q : ℝ) + 1) :
    |(q : ℝ)/(T : ℝ) - e^2| < 13/(T : ℝ) := by
  let u := (H : ℝ)/(T : ℝ)
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hu0 : 0 ≤ u := div_nonneg (by exact_mod_cast hH.1) ht.le
  have hu2 : u ≤ 2 := (div_le_iff₀ ht).2 (by exact_mod_cast hH.2)
  have hscale : u^2 * (T : ℝ) = (H : ℝ)^2 / (T : ℝ) := by
    dsimp [u]
    field_simp
  have hlow : (q : ℝ)/(T : ℝ) ≤ u^2 := (div_le_iff₀ ht).2 (hscale ▸ hfloor.1)
  have hhigh : u^2 < ((q : ℝ)+1)/(T : ℝ) := by
    apply (lt_div_iff₀ ht).2
    rw [hscale]
    exact hfloor.2
  have hround : |(q : ℝ)/(T : ℝ) - u^2| < 1/(T : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hlow)]
    rw [add_div] at hhigh
    linarith
  have hsum : |u + e| ≤ 4 := by
    rw [abs_of_nonneg (add_nonneg hu0 he.1)]
    linarith [he.2]
  have hsquare : |u^2 - e^2| ≤ |u-e| * 4 := by
    rw [show u^2-e^2 = (u-e)*(u+e) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  have hlinear : |u-e| * 4 < (3/(T : ℝ))*4 := mul_lt_mul_of_pos_right herr (by norm_num)
  calc
    |(q : ℝ)/(T : ℝ) - e^2| ≤ |(q : ℝ)/(T : ℝ) - u^2| + |u^2-e^2| :=
      abs_sub_le _ _ _
    _ < 1/(T : ℝ) + (3/(T : ℝ))*4 := add_lt_add hround (lt_of_le_of_lt hsquare hlinear)
    _ = 13/(T : ℝ) := by ring

private theorem squareFloorInterval {T q : ℤ} {e : ℝ} (hT : 0 < T)
    (herr : |(q : ℝ)/(T : ℝ) - e^2| < 13/(T : ℝ)) :
    ((q : ℝ)-16)/(T : ℝ) ≤ e^2 ∧ e^2 ≤ ((q : ℝ)+16)/(T : ℝ) := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨hl, hr⟩ := abs_lt.mp herr
  have hpad : (13 : ℝ)/(T : ℝ) ≤ 16/(T : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) ht.le
  rw [sub_div, add_div]
  constructor <;> linarith

/-- The integer scale for the working precision P = r + 8. -/
def scale (r : ℕ) : ℤ := 2^(r+8)

/-- Square the final Horner state and round down on the same grid. -/
def centerNumerator (Z : ℤ) (s r : ℕ) : ℤ :=
  let T := scale r
  let H := horner Z (s+1) T (r+8) T
  (H*H).fdiv T

/-- Return the two integer endpoints on the grid with denominator `scale r`. -/
def enclose (Z : ℤ) (s r : ℕ) : ℤ × ℤ :=
  let q := centerNumerator Z s r
  (q - 16, q + 16)

private theorem scale_cast (r : ℕ) : (scale r : ℝ) = (2 : ℝ)^(r+8) := by
  simp [scale]

/-- The output interval has width 32 grid units, strictly below 2^(-r). -/
theorem enclose_width (Z : ℤ) (s r : ℕ) :
    (enclose Z s r).2 / (scale r : ℝ) - (enclose Z s r).1 / (scale r : ℝ) =
      1 / (2 : ℝ)^(r+3) ∧ 1 / (2 : ℝ)^(r+3) < 1 / (2 : ℝ)^r := by
  have hp : 0 < (2 : ℝ)^r := by positivity
  constructor
  · simp only [enclose, Int.cast_add, Int.cast_sub, Int.cast_ofNat, ← sub_div, scale_cast]
    rw [pow_add (2 : ℝ) r 8, pow_add (2 : ℝ) r 3]
    norm_num
    field_simp
    ring
  · rw [pow_add (2 : ℝ) r 3]
    apply one_div_lt_one_div_of_lt hp
    norm_num

/-- The output encloses exp (Z/2^s) for every input in [-1,1]. -/
theorem enclose_spec (Z : ℤ) (s r : ℕ) (hz : |(Z : ℝ) / (2 : ℝ)^s| ≤ 1) :
    (enclose Z s r).1 / (scale r : ℝ) ≤ Real.exp ((Z : ℝ) / (2 : ℝ)^s) ∧
      Real.exp ((Z : ℝ) / (2 : ℝ)^s) ≤ (enclose Z s r).2 / (scale r : ℝ) := by
  let y := (Z : ℝ) / (2 : ℝ)^(s+1)
  let T := scale r
  let H := horner Z (s+1) T (r+8) T
  let q := centerNumerator Z s r
  have hhalve : y = ((Z : ℝ) / (2 : ℝ)^s) / 2 := by
    simp [y, pow_succ, div_div]
  have hy : |y| ≤ 1/2 := by
    rw [hhalve, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hz (by norm_num)
  have hT : 0 < T := by dsimp [T, scale]; positivity
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hH : 0 ≤ H ∧ H ≤ 2*T :=
    horner_range Z (s+1) T hT hy (r+8) T ⟨hT.le, by omega⟩
  have hseed : |(T : ℝ) / (T : ℝ)-1| < 2/(T : ℝ) := by
    rw [div_self ht.ne', sub_self, abs_zero]
    positivity
  have hround : |(H : ℝ) / (T : ℝ) - exactHorner y (r+8) 1| < 2/(T : ℝ) :=
    horner_error Z (s+1) T hT hy (r+8) T 1 hseed
  have htail : |exactHorner y (r+8) 1 - Real.exp y| ≤ 1/(T : ℝ) := by
    simpa only [T, scale_cast] using exactHorner_tail y (r+8) hy
  have herr : |(H : ℝ) / (T : ℝ) - Real.exp y| < 3/(T : ℝ) := calc
    _ ≤ _ := abs_sub_le _ (exactHorner y (r+8) 1) _
    _ < 2/(T : ℝ) + 1/(T : ℝ) := add_lt_add_of_lt_of_le hround htail
    _ = _ := by ring
  have hfloor : (q : ℝ) ≤ (H : ℝ)^2 / (T : ℝ) ∧
      (H : ℝ)^2 / (T : ℝ) < (q : ℝ) + 1 := by
    simpa only [q, centerNumerator, H, T, Int.cast_mul, pow_two] using fdiv_bounds (H*H) T hT
  have hcenter := squareFloorError hT hH ⟨(Real.exp_pos _).le, exp_half_range y hy⟩ herr hfloor
  have hsq : (Real.exp y)^2 = Real.exp ((Z : ℝ)/(2 : ℝ)^s) := by
    rw [pow_two, ← Real.exp_add, hhalve]
    congr 1
    ring
  have h := squareFloorInterval hT hcenter
  rw [hsq] at h
  simpa only [enclose, q, T, Int.cast_sub, Int.cast_add, Int.cast_ofNat] using h

#guard enclose (-1) 0 0 == (77, 109)
#guard enclose 0 0 0 == (240, 272)
#guard enclose 1 0 0 == (679, 711)
#guard enclose (-1) 0 4 == (1490, 1522)
#guard enclose 2 1 0 == (679, 711)

end Coconut.DyadicExpEnclosure
