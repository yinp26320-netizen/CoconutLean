import CertifiedHead
import Mathlib.Data.Rat.Lemmas

/-! Bounds on the canonical numerator and denominator of the actual
Lean rational used by J.3. The exponent bounds magnitude; an endpoint
equal to the power of two uses one extra binary digit. -/
namespace CoconutDecember.PEJ3Size

def Fits (bits : ℕ) (x : ℚ) : Prop :=
  x.num.natAbs ≤ 2^bits ∧ x.den ≤ 2^bits

theorem reduced_le_of_fraction {x : ℚ} {a : ℤ} {d : ℕ}
    (h : x = (a : ℚ)/(d:ℚ)) (hd : 0 < d) :
    x.num.natAbs ≤ a.natAbs ∧ x.den ≤ d := by
  have hr : x = Rat.divInt a (d:ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
    exact h
  have hdiv : x.den ∣ d := by
    rw [hr]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd a (d:ℤ))
  have hb := Nat.le_of_dvd hd hdiv
  have hdq : (d:ℚ) ≠ 0 := by positivity
  have hxq : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have he : (x.num:ℚ)/(x.den:ℚ) = (a:ℚ)/(d:ℚ) := x.num_div_den.trans h
  have hint : x.num * (d:ℤ) = a * (x.den:ℤ) := by
    exact_mod_cast (div_eq_div_iff hxq hdq).mp he
  have hn := congrArg Int.natAbs hint
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hn
  have hmul : x.num.natAbs * d ≤ a.natAbs * d :=
    hn.le.trans (Nat.mul_le_mul_left _ hb)
  exact ⟨Nat.le_of_mul_le_mul_right hmul hd, hb⟩

theorem fits_of_fraction {bits d : ℕ} {x : ℚ} {a : ℤ}
    (h : x = (a : ℚ)/(d:ℚ)) (hd : 0 < d)
    (ha : a.natAbs ≤ 2^bits) (hden : d ≤ 2^bits) : Fits bits x :=
  let h' := reduced_le_of_fraction h hd
  ⟨h'.1.trans ha, h'.2.trans hden⟩

theorem Fits.mono {a b : ℕ} {x : ℚ} (hx : Fits a x) (hab : a ≤ b) : Fits b x :=
  let hp : (2:ℕ)^a ≤ 2^b := Nat.pow_le_pow_right (by decide) hab
  ⟨hx.1.trans hp, hx.2.trans hp⟩

/-- One ordinary cross-multiplication addition before gcd reduction.
The first two bounds are on individual unreduced products. -/
theorem raw_add_bounds {a b : ℕ} {x y : ℚ} (hx : Fits a x) (hy : Fits b y) :
    (x.num * (y.den : ℤ)).natAbs ≤ 2^(a+b) ∧
    (y.num * (x.den : ℤ)).natAbs ≤ 2^(a+b) ∧
    (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)).natAbs ≤ 2^(a+b+1) ∧
    x.den * y.den ≤ 2^(a+b) := by
  have hxy : x.num.natAbs * y.den ≤ 2^(a+b) := by
    rw [pow_add]
    exact Nat.mul_le_mul hx.1 hy.2
  have hyx : y.num.natAbs * x.den ≤ 2^(a+b) := by
    rw [add_comm a b, pow_add]
    exact Nat.mul_le_mul hy.1 hx.2
  have hden : x.den*y.den ≤ 2^(a+b) := by
    rw [pow_add]
    exact Nat.mul_le_mul hx.2 hy.2
  rw [← Int.natAbs_natCast y.den, ← Int.natAbs_mul] at hxy
  rw [← Int.natAbs_natCast x.den, ← Int.natAbs_mul] at hyx
  refine ⟨hxy, hyx, ?_, hden⟩
  exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add hxy hyx).trans_eq (by rw [pow_succ]; omega))

/-- Scratch magnitudes for the arithmetic expressions in the pinned
`Rat.add` and `Rat.sub` implementations. If `g=1`, both cofactors reduce
to the original denominators and the secondary gcd is unused. Otherwise
the implementation divides the signed result and denominator by that gcd. -/
theorem native_add_sub_bounds {a b : ℕ} {x y : ℚ} (hx : Fits a x) (hy : Fits b y) :
    let g := x.den.gcd y.den
    let xd := x.den / g
    let yd := y.den / g
    let left := x.num * (yd : ℤ)
    let right := y.num * (xd : ℤ)
    g ≤ min (2^a) (2^b) ∧ xd ≤ 2^a ∧ yd ≤ 2^b ∧
      left.natAbs ≤ 2^(a+b) ∧ right.natAbs ≤ 2^(a+b) ∧
      xd * y.den ≤ 2^(a+b) ∧
      (left+right).natAbs ≤ 2^(a+b+1) ∧ (left-right).natAbs ≤ 2^(a+b+1) ∧
      (left+right).natAbs.gcd g ≤ g ∧ (left-right).natAbs.gcd g ≤ g := by
  dsimp only
  let g := x.den.gcd y.den
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ x.den_pos
  have hg_le : g ≤ min (2^a) (2^b) :=
    le_min ((Nat.gcd_le_left _ x.den_pos).trans hx.2)
      ((Nat.gcd_le_right _ y.den_pos).trans hy.2)
  have hxd : x.den / g ≤ 2^a := (Nat.div_le_self _ _).trans hx.2
  have hyd : y.den / g ≤ 2^b := (Nat.div_le_self _ _).trans hy.2
  let left := x.num * ((y.den / g : ℕ) : ℤ)
  let right := y.num * ((x.den / g : ℕ) : ℤ)
  have hleft : left.natAbs ≤ 2^(a+b) := by
    dsimp only [left]
    rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
    exact Nat.mul_le_mul hx.1 hyd
  have hright : right.natAbs ≤ 2^(a+b) := by
    dsimp only [right]
    rw [Int.natAbs_mul, Int.natAbs_natCast, add_comm a b, pow_add]
    exact Nat.mul_le_mul hy.1 hxd
  have hden : (x.den/g)*y.den ≤ 2^(a+b) := by
    rw [pow_add]
    exact Nat.mul_le_mul hxd hy.2
  have hsum : left.natAbs+right.natAbs ≤ 2^(a+b+1) :=
    (Nat.add_le_add hleft hright).trans_eq (by rw [pow_succ]; omega)
  exact ⟨hg_le,hxd,hyd,hleft,hright,hden,
    (Int.natAbs_add_le _ _).trans hsum,(Int.natAbs_sub_le _ _).trans hsum,
    Nat.gcd_le_right _ hg,Nat.gcd_le_right _ hg⟩

/-- The two cross-gcds and their four quotient factors in native
`Rat.mul`, with the exact reduced products determined by that code. -/
theorem native_mul_bounds {a b : ℕ} {x y : ℚ} (hx : Fits a x) (hy : Fits b y) :
    let g₁ := x.num.natAbs.gcd y.den
    let g₂ := y.num.natAbs.gcd x.den
    let xn := x.num.tdiv (g₁:ℤ)
    let yn := y.num.tdiv (g₂:ℤ)
    let xd := x.den/g₂
    let yd := y.den/g₁
    g₁ ≤ 2^b ∧ g₂ ≤ 2^a ∧ xn.natAbs ≤ 2^a ∧ yn.natAbs ≤ 2^b ∧
      xd ≤ 2^a ∧ yd ≤ 2^b ∧ (xn*yn).natAbs ≤ 2^(a+b) ∧ xd*yd ≤ 2^(a+b) ∧
      (x*y).num = xn*yn ∧ (x*y).den = xd*yd := by
  dsimp only
  let g₁ := x.num.natAbs.gcd y.den
  let g₂ := y.num.natAbs.gcd x.den
  let xn := x.num.tdiv (g₁:ℤ)
  let yn := y.num.tdiv (g₂:ℤ)
  have hxa : xn.natAbs ≤ 2^a := (Int.natAbs_tdiv_le_natAbs _ _).trans hx.1
  have hyb : yn.natAbs ≤ 2^b := (Int.natAbs_tdiv_le_natAbs _ _).trans hy.1
  have hxd : x.den/g₂ ≤ 2^a := (Nat.div_le_self _ _).trans hx.2
  have hyd : y.den/g₁ ≤ 2^b := (Nat.div_le_self _ _).trans hy.2
  refine ⟨(Nat.gcd_le_right _ y.den_pos).trans hy.2,
    (Nat.gcd_le_right _ x.den_pos).trans hx.2,hxa,hyb,hxd,hyd,?_,?_,?_,?_⟩
  · rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul hxa hyb
  · rw [pow_add]
    exact Nat.mul_le_mul hxd hyd
  · change (Rat.mul x y).num = _
    delta Rat.mul
    simp only [Int.divExact_eq_tdiv]
  · change (Rat.mul x y).den = _
    delta Rat.mul
    simp only [Nat.divExact_eq_div]

theorem native_mul_fits {a b : ℕ} {x y : ℚ} (hx : Fits a x) (hy : Fits b y) :
    Fits (a+b) (x*y) := by
  obtain ⟨_,_,_,_,_,_,hnum,hden,he₁,he₂⟩ := native_mul_bounds hx hy
  dsimp only [Fits]
  rw [he₁,he₂]
  exact ⟨hnum,hden⟩

/-- A positive mass takes the sign-free branch of native reciprocal.
The same operands then satisfy the cross-gcd multiplication bounds. -/
theorem native_positive_div_fits {a b : ℕ} {x y : ℚ} (hx : Fits a x) (hy : Fits b y)
    (hpos : 0 < y) :
    (y⁻¹).num.natAbs = y.den ∧ (y⁻¹).den = y.num.natAbs ∧ Fits (a+b) (x/y) := by
  have hn := Rat.num_pos.mpr hpos
  have he₁ : (y⁻¹).num.natAbs = y.den := by
    rw [Rat.num_inv, Int.sign_eq_one_of_pos hn, one_mul, Int.natAbs_natCast]
  have he₂ : (y⁻¹).den = y.num.natAbs := by
    rw [Rat.den_inv, if_neg hn.ne']
  have hi : Fits b y⁻¹ := ⟨he₁.le.trans hy.2,he₂.le.trans hy.1⟩
  exact ⟨he₁,he₂,native_mul_fits hx hi⟩

#print axioms reduced_le_of_fraction
#print axioms fits_of_fraction
#print axioms Fits.mono
#print axioms raw_add_bounds
#print axioms native_add_sub_bounds
#print axioms native_mul_bounds
#print axioms native_mul_fits
#print axioms native_positive_div_fits

end CoconutDecember.PEJ3Size
