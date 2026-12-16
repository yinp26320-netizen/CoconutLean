import Coconut.DyadicExpEnclosure

/-! The interval-input construction of Appendix D.2.1. Both returned
numerators use the working precision of the same pointwise evaluator. -/
namespace Coconut.DyadicExpInterval

open Coconut.DyadicExpEnclosure (enclose enclose_spec enclose_width scale)

/-- The real value of an input endpoint with its own dyadic denominator. -/
noncomputable def dyadicValue (numerator : ℤ) (bits : ℕ) : ℝ :=
  (numerator : ℝ) / (2 : ℝ)^bits

/-- Take the lower bound at the left endpoint and the upper bound at the right endpoint.
The returned numerators have denominator `DyadicExpEnclosure.scale r`. -/
def encloseInterval (aNum : ℤ) (aBits : ℕ) (bNum : ℤ) (bBits r : ℕ) : ℤ × ℤ :=
  ((enclose aNum aBits r).1, (enclose bNum bBits r).2)

/-- On an ordered argument interval in [-1, 1], the output contains every exponential value. -/
theorem encloseInterval_spec (aNum : ℤ) (aBits : ℕ) (bNum : ℤ) (bBits r : ℕ) (z : ℝ)
    (ha : -1 ≤ dyadicValue aNum aBits) (haz : dyadicValue aNum aBits ≤ z)
    (hzb : z ≤ dyadicValue bNum bBits) (hb : dyadicValue bNum bBits ≤ 1) :
    (encloseInterval aNum aBits bNum bBits r).1 / (scale r : ℝ) ≤ Real.exp z ∧
      Real.exp z ≤ (encloseInterval aNum aBits bNum bBits r).2 / (scale r : ℝ) := by
  have hab := haz.trans hzb
  have haPoint := enclose_spec aNum aBits r (abs_le.mpr ⟨ha, hab.trans hb⟩)
  have hbPoint := enclose_spec bNum bBits r (abs_le.mpr ⟨ha.trans hab, hb⟩)
  exact ⟨haPoint.1.trans (Real.exp_le_exp.mpr haz), (Real.exp_le_exp.mpr hzb).trans hbPoint.2⟩

private theorem exp_sub_le_three_mul {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    Real.exp b - Real.exp a ≤ 3 * (b - a) := by
  have hOne := (abs_le.mp (Real.abs_exp_sub_one_le (x := 1) (by norm_num))).2
  have hThree : Real.exp b ≤ 3 := (Real.exp_le_exp.mpr hb).trans (by norm_num at hOne; linarith)
  have hTangent := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b))
    (Real.exp_pos b).le
  rw [← Real.exp_add, show b + (a - b) = a by ring] at hTangent
  calc
    Real.exp b - Real.exp a ≤ Real.exp b - Real.exp b * (a - b + 1) :=
      sub_le_sub_left hTangent _
    _ = Real.exp b * (b - a) := by ring
    _ ≤ 3 * (b - a) := mul_le_mul_of_nonneg_right hThree (sub_nonneg.mpr hab)

/-- The width consists of the exponential variation and two pointwise approximation errors. -/
theorem encloseInterval_width (aNum : ℤ) (aBits : ℕ) (bNum : ℤ) (bBits r : ℕ)
    (ha : -1 ≤ dyadicValue aNum aBits) (hab : dyadicValue aNum aBits ≤ dyadicValue bNum bBits)
    (hb : dyadicValue bNum bBits ≤ 1) :
    (encloseInterval aNum aBits bNum bBits r).2 / (scale r : ℝ) -
        (encloseInterval aNum aBits bNum bBits r).1 / (scale r : ℝ) <
      3 * (dyadicValue bNum bBits - dyadicValue aNum aBits) + 2 / (2 : ℝ)^r := by
  let a := dyadicValue aNum aBits
  let b := dyadicValue bNum bBits
  let lower := (enclose aNum aBits r).1 / (scale r : ℝ)
  let upper := (enclose bNum bBits r).2 / (scale r : ℝ)
  have haPoint := enclose_spec aNum aBits r (abs_le.mpr ⟨ha, hab.trans hb⟩)
  have hbPoint := enclose_spec bNum bBits r (abs_le.mpr ⟨ha.trans hab, hb⟩)
  have haWidth := enclose_width aNum aBits r
  have hbWidth := enclose_width bNum bBits r
  have hLeft : Real.exp a - lower < 1 / (2 : ℝ)^r := calc
    _ ≤ _ := sub_le_sub_right haPoint.2 lower
    _ = _ := haWidth.1
    _ < _ := haWidth.2
  have hRight : upper - Real.exp b < 1 / (2 : ℝ)^r := calc
    _ ≤ _ := sub_le_sub_left hbPoint.1 upper
    _ = _ := hbWidth.1
    _ < _ := hbWidth.2
  change upper - lower < 3 * (b - a) + 2 / (2 : ℝ)^r
  calc
    upper - lower = (upper - Real.exp b) + (Real.exp b - Real.exp a) + (Real.exp a - lower) :=
      by ring
    _ < 1 / (2 : ℝ)^r + 3 * (b - a) + 1 / (2 : ℝ)^r :=
      add_lt_add (add_lt_add_of_lt_of_le hRight (exp_sub_le_three_mul hab hb)) hLeft
    _ = _ := by ring

#guard encloseInterval (-3) 2 (-1) 1 0 == (105, 170)
#guard encloseInterval (-3) 2 (-1) 1 3 == (950, 1258)
#guard encloseInterval (-3) 3 1 1 2 == (687, 1702)
#guard encloseInterval (-1) 1 (-4) 3 0 == (138, 170)
#guard encloseInterval (-1) 0 1 0 0 == (77, 711)

end Coconut.DyadicExpInterval
