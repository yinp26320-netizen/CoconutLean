import Coconut.DyadicSqrtEnclosure
import Coconut.DyadicFingerprintEvaluation
import Coconut.GeneratedMomentWeightRecord

/-!
The D.3 position-key program rounds the nonnegative radicand outward,
opens its two integer roots, and protects the denominator before division.
The node exponential and physical work tapes use separate interfaces.
-/

namespace Coconut.DyadicKeyFromFingerprint

open DyadicFingerprintEvaluation (DyadicInterval)

private def gridInterval (r : ℕ) (lo hi : ℚ) : DyadicFingerprintEvaluation.DyadicInterval :=
  ⟨⌊lo * (2 : ℚ)^r⌋, ⌈hi * (2 : ℚ)^r⌉, r⟩

private theorem grid_bounds (r : ℕ) (lo hi : ℚ) :
    let out := gridInterval r lo hi
    out.lower ≤ lo ∧ hi ≤ out.upper ∧ out.upper - out.lower ≤ hi-lo+2*(1/(2 : ℚ)^r) := by
  let g := (2 : ℚ)^r
  have hg : 0 < g := by dsimp [g]; positivity
  change (⌊lo*g⌋ : ℚ)/g ≤ lo ∧ hi ≤ (⌈hi*g⌉ : ℚ)/g ∧
    (⌈hi*g⌉ : ℚ)/g - (⌊lo*g⌋ : ℚ)/g ≤ hi-lo+2*(1/g)
  refine ⟨(div_le_iff₀ hg).2 (Int.floor_le _), (le_div_iff₀ hg).2 (Int.le_ceil _), ?_⟩
  have hLo : lo < (⌊lo*g⌋ : ℚ)/g + 1/g := by
    rw [← add_div, lt_div_iff₀ hg]; exact Int.lt_floor_add_one _
  have hHi : (⌈hi*g⌉ : ℚ)/g < hi + 1/g := by
    apply (div_lt_iff₀ hg).2
    rw [add_mul, div_mul_cancel₀ _ hg.ne']; exact Int.ceil_lt_add_one _
  linarith only [hLo, hHi]

private theorem grid_lower_nonneg (r : ℕ) (lo hi : ℚ) (hlo : 0 ≤ lo) :
    0 ≤ (gridInterval r lo hi).lower := by
  have hf : 0 ≤ ⌊lo*(2 : ℚ)^r⌋ := Int.floor_nonneg.mpr (mul_nonneg hlo (by positivity))
  change 0 ≤ (⌊lo*(2 : ℚ)^r⌋ : ℚ)/(2 : ℚ)^r
  exact div_nonneg (by exact_mod_cast hf) (by positivity)

private theorem grid_zero (r : ℕ) :
    (gridInterval r 0 0).lower = 0 ∧ (gridInterval r 0 0).upper = 0 := by
  simp [gridInterval, DyadicFingerprintEvaluation.DyadicInterval.lower,
    DyadicFingerprintEvaluation.DyadicInterval.upper]

private def radicands (r : ℕ) (A D lo hi : ℚ) : ℚ × ℚ :=
  let square := gridInterval r (lo^2) (hi^2)
  let scaled := gridInterval r (A*square.lower) (A*square.upper)
  let shifted := gridInterval r (D+scaled.lower) (D+scaled.upper)
  (max D shifted.lower, min (D+A/16) shifted.upper)

private theorem radicands_spec (r : ℕ) (A D lo hi : ℚ) (f : ℝ)
    (hA : 0 ≤ A) (hlo : 0 ≤ lo) (hhi : hi ≤ 1/4)
    (hfL : (lo : ℝ) ≤ f) (hfU : f ≤ (hi : ℝ))
    (hwidth : hi-lo ≤ 3*(1/(2 : ℚ)^r)) :
    let out := radicands r A D lo hi
    D ≤ out.1 ∧ ((out.1 : ℝ) ≤ (D : ℝ)+(A : ℝ)*f^2 ∧
      (D : ℝ)+(A : ℝ)*f^2 ≤ (out.2 : ℝ)) ∧
      out.2-out.1 ≤ (7*A/2+4)*(1/(2 : ℚ)^r) := by
  let unit := 1/(2 : ℚ)^r
  let square := gridInterval r (lo^2) (hi^2)
  let scaled := gridInterval r (A*square.lower) (A*square.upper)
  let shifted := gridInterval r (D+scaled.lower) (D+scaled.upper)
  have hLoHi : lo ≤ hi := by exact_mod_cast hfL.trans hfU
  have hAreal : (0 : ℝ) ≤ A := by exact_mod_cast hA
  have hLoReal : (0 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hHiReal : (hi : ℝ) ≤ 1/4 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hhi
  have hf0 := hLoReal.trans hfL
  have hSq := grid_bounds r (lo^2) (hi^2)
  have hSc := grid_bounds r (A*square.lower) (A*square.upper)
  have hSh := grid_bounds r (D+scaled.lower) (D+scaled.upper)
  have hLowerSquare : (square.lower : ℝ) ≤ f^2 := by
    apply le_trans _ (pow_le_pow_left₀ hLoReal hfL 2)
    exact_mod_cast hSq.1
  have hUpperSquare : f^2 ≤ (square.upper : ℝ) := by
    apply le_trans (pow_le_pow_left₀ hf0 hfU 2)
    exact_mod_cast hSq.2.1
  have hLowerScaled : (scaled.lower : ℝ) ≤ (A : ℝ)*f^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hLowerSquare hAreal)
    exact_mod_cast hSc.1
  have hUpperScaled : (A : ℝ)*f^2 ≤ scaled.upper := by
    apply le_trans (mul_le_mul_of_nonneg_left hUpperSquare hAreal)
    exact_mod_cast hSc.2.1
  have hLowerShifted : (shifted.lower : ℝ) ≤ D+(A : ℝ)*f^2 := by
    apply le_trans _ (add_le_add_right hLowerScaled (D : ℝ))
    exact_mod_cast hSh.1
  have hUpperShifted : (D : ℝ)+(A : ℝ)*f^2 ≤ shifted.upper := by
    apply le_trans (add_le_add_right hUpperScaled (D : ℝ))
    exact_mod_cast hSh.2.1
  change D ≤ max D shifted.lower ∧ _ ∧ _
  refine ⟨le_max_left _ _, ⟨?_, ?_⟩, ?_⟩
  · change ((max D shifted.lower : ℚ) : ℝ) ≤ _
    rw [Rat.cast_max]
    exact max_le (le_add_of_nonneg_right (mul_nonneg hAreal (sq_nonneg f))) hLowerShifted
  · change _ ≤ ((min (D+A/16) shifted.upper : ℚ) : ℝ)
    rw [Rat.cast_min]; push_cast
    have hbound := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf0 (hfU.trans hHiReal) 2) hAreal
    exact le_min (by linarith only [hbound]) hUpperShifted
  · have hSquareRaw : hi^2-lo^2 ≤ 3*unit/2 := by
      calc
        hi^2-lo^2 = (hi-lo)*(hi+lo) := by ring
        _ ≤ (hi-lo)*(1/2) := mul_le_mul_of_nonneg_left (by linarith only [hhi, hLoHi]) (sub_nonneg.mpr hLoHi)
        _ ≤ 3*unit/2 := by linarith only [hwidth]
    have hSquareWidth : square.upper-square.lower ≤ 7*unit/2 := by
      have h : square.upper-square.lower ≤ hi^2-lo^2+2*unit := hSq.2.2
      linarith only [h, hSquareRaw]
    have hScaledWidth := mul_le_mul_of_nonneg_left hSquareWidth hA
    have hScW : scaled.upper-scaled.lower ≤ A*square.upper-A*square.lower+2*unit := hSc.2.2
    have hShW : shifted.upper-shifted.lower ≤ (D+scaled.upper)-(D+scaled.lower)+2*unit := hSh.2.2
    apply (sub_le_sub (min_le_right _ _) (le_max_right _ _)).trans
    nlinarith only [hScaledWidth, hScW, hShW]

private def rationalRoot (q : ℚ) (r : ℕ) : ℚ × ℚ :=
  DyadicSqrtEnclosure.enclose q.num.natAbs q.den r

private theorem rationalRoot_spec {q : ℚ} (hq : 0 ≤ q) (r : ℕ) :
    ((rationalRoot q r).1 : ℝ) ≤ Real.sqrt (q : ℝ) ∧
      Real.sqrt (q : ℝ) ≤ ((rationalRoot q r).2 : ℝ) ∧
      (rationalRoot q r).2 - (rationalRoot q r).1 ≤ 1 / (2 : ℚ)^r := by
  have habs : (q.num.natAbs : ℤ) = q.num :=
    Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
  have hqQ : (q.num.natAbs : ℚ) / (q.den : ℚ) = q := by
    rw [← Int.cast_natCast, habs]
    exact q.num_div_den
  have hqR := congrArg (fun t : ℚ => (t : ℝ)) hqQ
  push_cast at hqR
  obtain ⟨hl, hu, hw⟩ := DyadicSqrtEnclosure.enclose_spec q.num.natAbs q.pos r
  rw [hqR] at hl hu
  exact ⟨hl, hu, hw⟩

private def rootBrackets (r : ℕ) (lo hi c : ℚ) : ℚ × ℚ :=
  (max c (rationalRoot lo r).1, (rationalRoot hi r).2)

private theorem rootBrackets_spec (r : ℕ) (D lo hi : ℚ) (v : ℝ)
    (hD : 0 < D) (hlo : D ≤ lo) (hloV : (lo : ℝ) ≤ v) (hvHi : v ≤ (hi : ℝ)) :
    let c := min 1 D
    let roots := rootBrackets r lo hi c
    0 < c ∧ c ≤ roots.1 ∧
      ((roots.1 : ℝ) ≤ Real.sqrt v ∧ Real.sqrt v ≤ (roots.2 : ℝ)) ∧
      roots.2 - roots.1 ≤ (hi-lo)/(2*c) + 2*(1/(2:ℚ)^r) := by
  let c : ℚ := min 1 D
  have hc : 0 < c := lt_min (by norm_num) hD
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast (min_le_left 1 D)
  have hclo : (c : ℝ) ≤ lo := by exact_mod_cast ((min_le_right 1 D).trans hlo)
  have hlo0 : 0 ≤ lo := hD.le.trans hlo
  have hlohiR := hloV.trans hvHi
  have hlohi : lo ≤ hi := by exact_mod_cast hlohiR
  have hcRoot : (c : ℝ) ≤ Real.sqrt (lo : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    calc
      (c : ℝ)^2 = (c : ℝ)*c := sq _
      _ ≤ (c : ℝ)*1 := mul_le_mul_of_nonneg_left hc1 hcR.le
      _ = (c : ℝ) := mul_one _
      _ ≤ (lo : ℝ) := hclo
  have hrmono := Real.sqrt_le_sqrt hlohiR
  have hroots : Real.sqrt (hi : ℝ) - Real.sqrt (lo : ℝ) ≤
      ((hi : ℝ) - lo)/(2*(c : ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(c : ℝ))).2
    have hs : 2*(c : ℝ) ≤ Real.sqrt (hi : ℝ) + Real.sqrt (lo : ℝ) := by linarith
    have hp := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hrmono)
    have hLoR : 0 ≤ (lo : ℝ) := by exact_mod_cast hlo0
    nlinarith [Real.sq_sqrt hLoR, Real.sq_sqrt (hLoR.trans hlohiR)]
  let l := rationalRoot lo r
  let u := rationalRoot hi r
  obtain ⟨hlL, hlU, hlW⟩ := rationalRoot_spec hlo0 r
  obtain ⟨huL, huU, huW⟩ := rationalRoot_spec (hlo0.trans hlohi) r
  change 0 < c ∧ c ≤ max c l.1 ∧
    (((max c l.1 : ℚ) : ℝ) ≤ Real.sqrt v ∧ Real.sqrt v ≤ (u.2 : ℝ)) ∧
    u.2 - max c l.1 ≤ (hi-lo)/(2*c) + 2*(1/(2:ℚ)^r)
  refine ⟨hc, le_max_left _ _, ⟨?_, (Real.sqrt_le_sqrt hvHi).trans huU⟩, ?_⟩
  · rw [Rat.cast_max]
    exact (max_le hcRoot hlL).trans (Real.sqrt_le_sqrt hloV)
  · apply (sub_le_sub_left (le_max_right c l.1) u.2).trans
    let mesh := 1 / (2 : ℚ)^r
    change l.2-l.1 ≤ mesh at hlW
    change u.2-u.1 ≤ mesh at huW
    change u.2-l.1 ≤ (hi-lo)/(2*c) + 2*mesh
    have hlW' : (l.2 : ℝ) - l.1 ≤ (mesh : ℝ) := by exact_mod_cast hlW
    have huW' : (u.2 : ℝ) - u.1 ≤ (mesh : ℝ) := by exact_mod_cast huW
    change Real.sqrt (lo : ℝ) ≤ (l.2 : ℝ) at hlU
    change (u.1 : ℝ) ≤ Real.sqrt (hi : ℝ) at huL
    have h : (u.2 : ℝ) - l.1 ≤ ((hi : ℝ)-lo)/(2*(c : ℝ)) + 2*(mesh : ℝ) := by
      linarith
    exact_mod_cast h

private theorem quotient_gap {a b d e c M X Y : ℚ}
    (ha : 0 ≤ a) (hM : a ≤ M) (hab : a ≤ b) (hc : 0 < c)
    (hcd : c ≤ d) (hde : d ≤ e) (hX : b-a ≤ X) (hY : e-d ≤ Y) :
    b/d-a/e ≤ X/c + M*Y/c^2 := by
  have hd := hc.trans_le hcd
  have he := hd.trans_le hde
  have hcc : c ^ 2 ≤ d * e := by
    rw [pow_two]
    exact mul_le_mul hcd (hcd.trans hde) hc.le hd.le
  have hnum : (b-a)/d ≤ X/c :=
    (div_le_div_of_nonneg_right hX hd.le).trans
      (div_le_div_of_nonneg_left ((sub_nonneg.mpr hab).trans hX) hc hcd)
  have hden : (e-d)/(d*e) ≤ Y/c^2 :=
    (div_le_div_of_nonneg_right hY (mul_nonneg hd.le he.le)).trans
      (div_le_div_of_nonneg_left ((sub_nonneg.mpr hde).trans hY) (sq_pos_of_pos hc) hcc)
  calc
    b/d-a/e = (b-a)/d + a*((e-d)/(d*e)) := by
      field_simp [hd.ne', he.ne']
      ring
    _ ≤ X/c + M*(Y/c^2) := add_le_add hnum
      (mul_le_mul hM hden (div_nonneg (sub_nonneg.mpr hde) (mul_nonneg hd.le he.le)) (ha.trans hM))
    _ = X/c + M*Y/c^2 := by ring

private theorem quotient_contains {a b d e x u : ℝ}
    (ha : 0 ≤ a) (hx : a ≤ x ∧ x ≤ b) (hd : 0 < d) (hu : d ≤ u ∧ u ≤ e) :
    a/e ≤ x/u ∧ x/u ≤ b/d := by
  have hu0 := hd.trans_le hu.1
  constructor
  · exact (div_le_div_of_nonneg_left ha hu0 hu.2).trans
      (div_le_div_of_nonneg_right hx.1 hu0.le)
  · exact (div_le_div_of_nonneg_right hx.2 hu0.le).trans
      (div_le_div_of_nonneg_left ((ha.trans hx.1).trans hx.2) hd hu.1)

private def scaleCoeff (p : ℕ) (eps K : ℚ) : ℚ := (K^2 + eps) / p

private def baseDenominator (p : ℕ) (eps K : ℚ) : ℚ :=
  2 * scaleCoeff p eps K + eps^2

private def numeratorCoeff (p : ℕ) (K : ℚ) : ℚ := K / p

private def denominatorFloor (p : ℕ) (eps K : ℚ) : ℚ :=
  min 1 (baseDenominator p eps K)

/-- Open the two integer roots and protect the lower denominator before
taking reciprocals. The rational clamp is exact, including on a coarse grid. -/
def denominatorInterval (p : ℕ) (eps K : ℚ) (fp : DyadicInterval) (r : ℕ) : ℚ × ℚ :=
  let rad := radicands r (scaleCoeff p eps K) (baseDenominator p eps K) fp.lower fp.upper
  rootBrackets r rad.1 rad.2 (denominatorFloor p eps K)

/-- D.3's final outward rounding on the working grid. -/
def evaluate (p : ℕ) (eps K : ℚ) (fp : DyadicInterval) (r : ℕ) : DyadicInterval :=
  let den := denominatorInterval p eps K fp r
  let s := numeratorCoeff p K
  let num := gridInterval r (s*fp.lower) (s*fp.upper)
  gridInterval r (num.lower/den.2) (num.upper/den.1)

/-- Width in units of the working grid, independent of the position. -/
def widthFactor (p : ℕ) (eps K : ℚ) : ℚ :=
  let A := scaleCoeff p eps K
  let c := denominatorFloor p eps K
  let s := numeratorCoeff p K
  let U := (7*A/2+4)/(2*c)+2
  2 + (3*s+2)/c + s*U/(4*c^2)

private theorem real_denominator (p : ℕ) (eps K : ℚ) (m : ℕ) :
    BosBounds.denominator p eps K m =
      (baseDenominator p eps K : ℝ) + (scaleCoeff p eps K : ℝ) * BosRead.fingerprint m^2 := by
  simp only [BosBounds.denominator, baseDenominator, scaleCoeff, Rat.cast_add, Rat.cast_mul,
    Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
  ring

private theorem real_key (p : ℕ) (eps K : ℚ) (m : ℕ) :
    BosBounds.positionKey p eps K m =
      (numeratorCoeff p K : ℝ) * BosRead.fingerprint m /
        Real.sqrt ((baseDenominator p eps K : ℝ) +
          (scaleCoeff p eps K : ℝ)*BosRead.fingerprint m^2) := by
  unfold BosBounds.positionKey BosBounds.kappa
  rw [real_denominator]
  simp only [numeratorCoeff, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]
  ring

/-- A certified fingerprint interval suffices to compute both real-key bounds.
The denominator protection is checked on the actual endpoints used. -/
theorem evaluate_spec {p : ℕ} (hp : 0 < p) {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K) (m : ℕ) (fp : DyadicInterval) (r : ℕ)
    (hlo : 0 ≤ fp.lower) (hhi : fp.upper ≤ 1/4)
    (hfL : (fp.lower : ℝ) ≤ BosRead.fingerprint m)
    (hfU : BosRead.fingerprint m ≤ (fp.upper : ℝ))
    (hfWidth : fp.upper - fp.lower ≤ 3 * (1/(2 : ℚ)^r)) :
    let out := evaluate p eps K fp r
    out.bits = r ∧ 0 < (denominatorInterval p eps K fp r).1 ∧
      ((out.lower : ℝ) ≤ BosBounds.positionKey p eps K m ∧
        BosBounds.positionKey p eps K m ≤ (out.upper : ℝ)) ∧
      out.upper - out.lower ≤ widthFactor p eps K * (1/(2 : ℚ)^r) := by
  let A := scaleCoeff p eps K
  let D := baseDenominator p eps K
  let c := denominatorFloor p eps K
  let s := numeratorCoeff p K
  let δ := 1/(2 : ℚ)^r
  let f := BosRead.fingerprint m
  let v := (D : ℝ) + (A : ℝ)*f^2
  let rad := radicands r A D fp.lower fp.upper
  let den := denominatorInterval p eps K fp r
  let num := gridInterval r (s*fp.lower) (s*fp.upper)
  let out := evaluate p eps K fp r
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hA : 0 < A := div_pos (add_pos_of_nonneg_of_pos (sq_nonneg K) heps) hpQ
  have hD : 0 < D := add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hA) (sq_nonneg eps)
  have hs : 0 < s := div_pos hK hpQ
  have hfpOrder : fp.lower ≤ fp.upper := by exact_mod_cast hfL.trans hfU
  obtain ⟨hRadD, ⟨hRadL, hRadU⟩, hRadWidth⟩ :=
    radicands_spec r A D fp.lower fp.upper f hA.le hlo hhi hfL hfU hfWidth
  obtain ⟨hc, hDenLower, hDen, hDenWidth⟩ :=
    rootBrackets_spec r D rad.1 rad.2 v hD hRadD hRadL hRadU
  change 0 < c at hc
  change c ≤ den.1 at hDenLower
  change (den.1 : ℝ) ≤ Real.sqrt v ∧ Real.sqrt v ≤ (den.2 : ℝ) at hDen
  change den.2 - den.1 ≤ (rad.2-rad.1)/(2*c) + 2*δ at hDenWidth
  have hDenPos := hc.trans_le hDenLower
  have hDenOrder : den.1 ≤ den.2 := by exact_mod_cast hDen.1.trans hDen.2
  have hDenWidth' : den.2 - den.1 ≤ ((7*A/2+4)/(2*c)+2)*δ := calc
    _ ≤ (rad.2-rad.1)/(2*c) + 2*δ := hDenWidth
    _ ≤ (7*A/2+4)*δ/(2*c) + 2*δ :=
      add_le_add_left (div_le_div_of_nonneg_right hRadWidth (by positivity : 0 ≤ 2*c)) _
    _ = _ := by ring
  obtain ⟨hNumL, hNumU, hNumWidth⟩ := grid_bounds r (s*fp.lower) (s*fp.upper)
  change num.lower ≤ s*fp.lower at hNumL
  change s*fp.upper ≤ num.upper at hNumU
  change num.upper - num.lower ≤ s*fp.upper - s*fp.lower + 2*δ at hNumWidth
  have hNum0 : 0 ≤ num.lower := grid_lower_nonneg r _ _ (mul_nonneg hs.le hlo)
  have hNumOrder : num.lower ≤ num.upper :=
    hNumL.trans ((mul_le_mul_of_nonneg_left hfpOrder hs.le).trans hNumU)
  have hNumMax : num.lower ≤ s/4 := calc
    _ ≤ s*fp.lower := hNumL
    _ ≤ s*(1/4) := mul_le_mul_of_nonneg_left (hfpOrder.trans hhi) hs.le
    _ = _ := by ring
  have hNumWidth' : num.upper - num.lower ≤ (3*s+2)*δ := calc
    _ ≤ s*fp.upper - s*fp.lower + 2*δ := hNumWidth
    _ = s*(fp.upper-fp.lower)+2*δ := by ring
    _ ≤ s*(3*δ)+2*δ :=
      add_le_add_left (mul_le_mul_of_nonneg_left hfWidth hs.le) _
    _ = _ := by ring
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs.le
  have hNumLR : (num.lower : ℝ) ≤ (s : ℝ)*(fp.lower : ℝ) := by exact_mod_cast hNumL
  have hNumUR : (s : ℝ)*(fp.upper : ℝ) ≤ (num.upper : ℝ) := by exact_mod_cast hNumU
  have hNum :
      (num.lower : ℝ) ≤ (s : ℝ)*f ∧ (s : ℝ)*f ≤ (num.upper : ℝ) :=
    ⟨hNumLR.trans (mul_le_mul_of_nonneg_left hfL hsR),
      (mul_le_mul_of_nonneg_left hfU hsR).trans hNumUR⟩
  have hNum0R : (0 : ℝ) ≤ num.lower := by exact_mod_cast hNum0
  have hDenPosR : (0 : ℝ) < den.1 := by exact_mod_cast hDenPos
  have hQuot := quotient_contains hNum0R hNum hDenPosR hDen
  have hwidth := quotient_gap hNum0 hNumMax hNumOrder hc hDenLower hDenOrder
    hNumWidth' hDenWidth'
  obtain ⟨hOutL, hOutU, hOutWidth⟩ := grid_bounds r (num.lower/den.2) (num.upper/den.1)
  change out.lower ≤ num.lower/den.2 at hOutL
  change num.upper/den.1 ≤ out.upper at hOutU
  change out.upper-out.lower ≤ num.upper/den.1-num.lower/den.2 + 2*δ at hOutWidth
  have hOutLR : (out.lower : ℝ) ≤ (num.lower : ℝ)/(den.2 : ℝ) := by exact_mod_cast hOutL
  have hOutUR : (num.upper : ℝ)/(den.1 : ℝ) ≤ (out.upper : ℝ) := by exact_mod_cast hOutU
  change out.bits = r ∧ 0 < den.1 ∧ _ ∧ _
  rw [real_key]
  refine ⟨rfl, hDenPos, ⟨hOutLR.trans hQuot.1, hQuot.2.trans hOutUR⟩, ?_⟩
  calc
    _ ≤ num.upper/den.1-num.lower/den.2 + 2*δ := hOutWidth
    _ ≤ (3*s+2)*δ/c + (s/4)*(((7*A/2+4)/(2*c)+2)*δ)/c^2 + 2*δ :=
      add_le_add_left hwidth _
    _ = widthFactor p eps K * δ := by
      change _ = (2 + (3*s+2)/c + s*((7*A/2+4)/(2*c)+2)/(4*c^2))*δ
      ring

/-- Choose enough working bits for a requested output width `2⁻ᵇ`. -/
def targetBits (p : ℕ) (eps K : ℚ) (b : ℕ) : ℕ :=
  b + Nat.clog 2 (max 1 ⌈widthFactor p eps K⌉₊)

theorem targetBits_spec (p : ℕ) (eps K : ℚ) (b : ℕ) :
    widthFactor p eps K * (1/(2 : ℚ)^(targetBits p eps K b)) ≤ 1/(2 : ℚ)^b := by
  let C := widthFactor p eps K
  let cap := max 1 ⌈C⌉₊
  let t := Nat.clog 2 cap
  have hCcap : C ≤ (cap : ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈C⌉₊))
  have hcap : cap ≤ 2^t := Nat.le_pow_clog (by decide) _
  have hCt : C ≤ (2 : ℚ)^t := hCcap.trans (by exact_mod_cast hcap)
  have hb : (0 : ℚ) < (2 : ℚ)^b := by positivity
  have ht : (0 : ℚ) < (2 : ℚ)^t := by positivity
  change C * (1/(2 : ℚ)^(b+t)) ≤ 1/(2 : ℚ)^b
  rw [pow_add, mul_one_div]
  apply (div_le_iff₀ (mul_pos hb ht)).2
  calc
    C ≤ (2 : ℚ)^t := hCt
    _ = 1/(2 : ℚ)^b * ((2 : ℚ)^b * (2 : ℚ)^t) := by
      rw [← mul_assoc, one_div, inv_mul_cancel₀ hb.ne', one_mul]

/-- Reuse the already implemented D.2 computation at one, and D.3's
fingerprint endpoints. Zero is BOS in the repository's position numbering. -/
def fromPosition (p : ℕ) (eps K : ℚ) (m r : ℕ) : DyadicInterval :=
  let e := GeneratedMomentWeightRecord.expOne r
  evaluate p eps K (DyadicFingerprintEvaluation.evaluate m e r) r

theorem fromPosition_bos (p : ℕ) (eps K : ℚ) (r : ℕ) :
    (fromPosition p eps K 0 r).lower = 0 ∧ (fromPosition p eps K 0 r).upper = 0 := by
  obtain ⟨hlo, hhi⟩ := DyadicFingerprintEvaluation.evaluate_bos (GeneratedMomentWeightRecord.expOne r) r
  unfold fromPosition evaluate
  dsimp only
  simp only [hlo, hhi, mul_zero, (grid_zero r).1, (grid_zero r).2, zero_div]
  exact ⟨True.intro, True.intro⟩

/-- Use the actual position `i.val+1` for an input token. This supplies the
key endpoints for the node evaluator at the requested output precision. -/
theorem fromPosition_spec {p n : ℕ} (hp : 0 < p) {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K) (i : Fin n) (b : ℕ) :
    let out := fromPosition p eps K (i.val+1) (targetBits p eps K b)
    out.bits = targetBits p eps K b ∧
      ((out.lower : ℝ) ≤ BosBounds.positionKey p eps K (i.val+1) ∧
        BosBounds.positionKey p eps K (i.val+1) ≤ (out.upper : ℝ)) ∧
      out.upper-out.lower ≤ 1/(2 : ℚ)^b := by
  let r := targetBits p eps K b
  let e := GeneratedMomentWeightRecord.expOne r
  obtain ⟨_, heL, heU, heWidth⟩ := GeneratedMomentWeightRecord.expOne_spec r
  have hscale : (0 : ℚ) < (2 : ℚ)^r := by positivity
  have heWorking : e.upper-e.lower ≤ 1/(2 : ℚ)^r := calc
    _ = 1/(2 : ℚ)^(r+3) := heWidth
    _ ≤ 1/(2 : ℚ)^r := by
      apply one_div_le_one_div_of_le hscale
      rw [pow_add]
      norm_num
  obtain ⟨_, ⟨hlo, hhi⟩, ⟨hfL, hfU⟩, hwidth⟩ :=
    DyadicFingerprintEvaluation.evaluate_spec (i.val+1) e r heL heU heWorking
  obtain ⟨hbits, _, hin, hgap⟩ :=
    evaluate_spec hp heps hK (i.val+1) (DyadicFingerprintEvaluation.evaluate (i.val+1) e r) r
      hlo hhi hfL hfU (by simpa only [mul_one_div] using hwidth)
  exact ⟨hbits, hin, hgap.trans (targetBits_spec p eps K b)⟩

#print axioms evaluate_spec
#print axioms targetBits_spec
#print axioms fromPosition_bos
#print axioms fromPosition_spec

#guard (fromPosition 1 1 1 0 0).lower == 0
#guard (fromPosition 1 1 1 0 0).upper == 0
#guard
  let fp : DyadicInterval := ⟨0, 1, 2⟩
  let p := 1
  let eps : ℚ := 1/16
  let K : ℚ := 1/4
  let rad := radicands 0 (scaleCoeff p eps K) (baseDenominator p eps K) fp.lower fp.upper
  let raw := DyadicSqrtEnclosure.enclose rad.1.num.natAbs rad.1.den 0
  let guardedLower := (denominatorInterval p eps K fp 0).1
  raw.1 == 0 && guardedLower == denominatorFloor p eps K && decide (0 < guardedLower)
#guard
  let r := targetBits 4 1 8 4
  let i : Fin 3 := 0
  let out := fromPosition 4 1 8 (i.val+1) r
  out.lower == 5/64 && out.upper == 41/512 && decide (out.upper - out.lower ≤ (1/16 : ℚ))
#guard
  let r := targetBits 4 1 8 4
  let i := Fin.last 2
  let out := fromPosition 4 1 8 (i.val+1) r
  out.lower == 39/512 && out.upper == 5/64 && decide (out.upper - out.lower ≤ (1/16 : ℚ))

example :
    let out := fromPosition 4 1 8 1 (targetBits 4 1 8 4)
    (out.lower : ℝ) ≤ BosBounds.positionKey 4 1 8 1 ∧
      BosBounds.positionKey 4 1 8 1 ≤ (out.upper : ℝ) := by
  exact (fromPosition_spec (by norm_num) (by norm_num) (by norm_num) (0 : Fin 1) 4).2.1

end Coconut.DyadicKeyFromFingerprint
