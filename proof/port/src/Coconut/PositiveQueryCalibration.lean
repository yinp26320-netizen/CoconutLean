import Coconut.CaptureCoefficients
import Coconut.DyadicSqrtEnclosure
import Coconut.OffGridReferenceCapture

/-! # Positive-target calibration at the L₂ read

The executable preparation uses a certified rational lower approximation
to the radicand from Lemma E.5. Its square-root lower endpoint comes from
the integer program of D.3. The physical proof begins at the existing
positive-capable READY/WAIT entry; PREP record generation and the write
of the calculated magnitude to qprep are caller premises. The existing
raw PREP path writes zero. At a stage-14 state with a supplied magnitude,
SeedFeedback.reaches_prepared can produce the logical READY premise;
the capture theorem takes its paired scale invariant at READY entry.
-/

namespace Coconut.PositiveQueryCalibration

open DecodePrecisionSchedule (precision)

def localBits (p t : ℕ) : ℕ := t + 12 + 2 * Nat.clog 2 p

/-- Compute the nonnegative magnitude copied into the PREP record.
The request ℓ may be supplied as a dyadic rational. A/B is the
preparation's certified lower approximation to the radicand. -/
def prepareMagnitude (p t : ℕ) (ℓ : ℚ) (A B : ℕ) : ℚ :=
  2 * ℓ * (DyadicSqrtEnclosure.enclose A B (localBits p t + 1)).1

noncomputable def radicand (α H ℓ : ℝ) : ℝ := H / (4 * (1 - α * ℓ^2))

private theorem precision_eq_inv (t : ℕ) : precision t = 1 / (2 : ℝ)^t := by
  simp [precision, zpow_neg, one_div]

private theorem precision_pos (t : ℕ) : 0 < precision t := by
  rw [precision_eq_inv]
  positivity

theorem local_precision_le {p : ℕ} (hp : 0 < p) (t : ℕ) :
    precision (localBits p t) ≤ precision t / (4096 * (p : ℝ)^2) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hc : (p : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 p := by exact_mod_cast SeedCounter.ceil_log_spec p
  have hs := pow_le_pow_left₀ hp'.le hc 2
  have h2 : (2 : ℝ) ^ (2 * Nat.clog 2 p) = ((2 : ℝ) ^ Nat.clog 2 p)^2 := by
    rw [Nat.mul_comm, pow_mul]
  rw [precision_eq_inv, precision_eq_inv, div_div, one_div_le_one_div (by positivity) (by positivity)]
  unfold localBits
  rw [pow_add, pow_add, h2]
  norm_num
  simpa only [mul_assoc] using
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ (2 : ℝ)^t * 4096 by positivity))

private theorem precision_le_one (t : ℕ) : precision t ≤ 1 := by
  rw [precision_eq_inv, div_le_iff₀ (by positivity), one_mul]
  exact one_le_pow₀ (by norm_num)

private theorem small_precision {p : ℕ} (hp : 4 ≤ p) (t : ℕ) :
    precision (localBits p t) ≤ 1 / (4 * (p : ℝ)) := by
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
  calc
    _ ≤ precision t / (4096 * (p : ℝ)^2) := local_precision_le (by omega) t
    _ ≤ 1 / (4096 * (p : ℝ)^2) := div_le_div_of_nonneg_right (precision_le_one t) (by positivity)
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith

private theorem denominator_factor {p : ℕ} (hp : 4 ≤ p) {α ℓ : ℝ}
    (hα : α ∈ Set.Icc 0 (2 / (p : ℝ))) (hℓ : ℓ ∈ Set.Icc (0 : ℝ) (1/8)) :
    1 / 2 ≤ 1 - α * ℓ^2 := by
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have ha : α ≤ 1/2 := hα.2.trans (by
    apply (div_le_iff₀ (by positivity : 0 < (p : ℝ))).2
    linarith)
  have hℓ2 : ℓ^2 ≤ (1/8 : ℝ)^2 := pow_le_pow_left₀ hℓ.1 hℓ.2 2
  have h := mul_le_mul ha hℓ2 (sq_nonneg ℓ) (by norm_num : (0 : ℝ) ≤ 1/2)
  norm_num at h
  linarith

private theorem radicand_bounds {p : ℕ} (hp : 4 ≤ p) {α H ℓ : ℝ}
    (hα : α ∈ Set.Icc 0 (2 / (p : ℝ))) (hH : H ∈ Set.Icc (1 / (p : ℝ)) 2)
    (hℓ : ℓ ∈ Set.Icc (0 : ℝ) (1/8)) : radicand α H ℓ ∈ Set.Ioc 0 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hH0 : 0 < H := (by positivity : 0 < 1 / (p : ℝ)).trans_le hH.1
  have hd := denominator_factor hp hα hℓ
  refine ⟨div_pos hH0 (by linarith), (div_le_iff₀ (by linarith : 0 < 4 * (1 - α * ℓ^2))).2 ?_⟩
  linarith [hH.2]

private theorem sqrt_approx_error {p : ℕ} (hp : 4 ≤ p) {x lo δ : ℝ}
    (hlo : 1 / (8 * (p : ℝ)) ≤ lo) (hx : lo ≤ x) (herr : x - lo ≤ 4 * δ) :
    1 / (4 * (p : ℝ)) ≤ Real.sqrt lo ∧ Real.sqrt x - Real.sqrt lo ≤ 8 * (p : ℝ) * δ := by
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hlo0 : 0 ≤ lo := (by positivity : (0 : ℝ) ≤ 1 / (8 * (p : ℝ))).trans hlo
  have hx0 : 0 ≤ x := hlo0.trans hx
  have hb : 1 / (4 * (p : ℝ)) ≤ Real.sqrt lo := by
    apply (Real.le_sqrt (by positivity) hlo0).2
    apply le_trans _ hlo
    rw [div_pow, one_pow]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hs := Real.sqrt_le_sqrt hx
  have hsum : 1 / (2 * (p : ℝ)) ≤ Real.sqrt x + Real.sqrt lo := by
    have hh : (1 : ℝ) / (2 * p) = 2 * (1 / (4 * p)) := by ring
    rw [hh]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hs)
  have he : (Real.sqrt x - Real.sqrt lo) / (2 * (p : ℝ)) ≤ 4 * δ := by
    rw [div_eq_mul_one_div]
    calc
      _ ≤ (Real.sqrt x - Real.sqrt lo) * (Real.sqrt x + Real.sqrt lo) := hmul
      _ = x - lo := by nlinarith only [Real.sq_sqrt hx0, Real.sq_sqrt hlo0]
      _ ≤ _ := herr
  refine ⟨hb, ?_⟩
  have hh := (div_le_iff₀ (by positivity : 0 < 2 * (p : ℝ))).mp he
  linarith

/-- The exact rational program gives a positive legal q and the E.7
one-sided magnitude error. The rational lower record is an E.5 premise. -/
theorem prepareMagnitude_spec {p : ℕ} (hp : 4 ≤ p) (t : ℕ) {ℓ : ℚ}
    (hℓ : (ℓ : ℝ) ∈ Set.Ioc (0 : ℝ) (1/8)) {α H : ℝ}
    (hα : α ∈ Set.Icc 0 (2 / (p : ℝ))) (hH : H ∈ Set.Icc (1 / (p : ℝ)) 2)
    (A : ℕ) {B : ℕ} (hB : 0 < B)
    (hlo : 1 / (8 * (p : ℝ)) ≤ (A : ℝ) / B)
    (hunder : (A : ℝ) / B ≤ radicand α H ℓ)
    (herr : radicand α H ℓ - (A : ℝ) / B ≤ 4 * precision (localBits p t)) :
    let q : ℝ := prepareMagnitude p t ℓ A B
    let qStar := 2 * (ℓ : ℝ) * Real.sqrt (radicand α H ℓ)
    q ∈ Set.Ioc (0 : ℝ) (1/4) ∧ q ≤ qStar ∧ qStar - q ≤ 3 * (p : ℝ) * precision (localBits p t) := by
  dsimp only
  let L := (DyadicSqrtEnclosure.enclose A B (localBits p t + 1)).1
  let U := (DyadicSqrtEnclosure.enclose A B (localBits p t + 1)).2
  obtain ⟨hL, hU, hwidth⟩ := DyadicSqrtEnclosure.enclose_spec A hB (localBits p t + 1)
  have hwidth' : (U : ℝ) - (L : ℝ) ≤ 1 / (2 : ℝ)^(localBits p t + 1) := by
    simpa only [L, U, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hwidth
  have hround : Real.sqrt ((A : ℝ) / B) - (L : ℝ) ≤ precision (localBits p t) / 2 := by
    rw [precision_eq_inv, div_div, ← pow_succ]
    exact (sub_le_sub_right hU _).trans hwidth'
  obtain ⟨hmin, herror⟩ := sqrt_approx_error hp hlo hunder herr
  have hℓ0 := hℓ.1
  have hLpos : (0 : ℝ) < L := by
    have hδ := small_precision hp t
    linarith [show 0 < 1/(4*(p : ℝ)) by positivity]
  have hx := radicand_bounds hp hα hH ⟨hℓ.1.le,hℓ.2⟩
  have hroot := hL.trans (Real.sqrt_le_sqrt hunder)
  have hL1 : (L : ℝ) ≤ 1 := hroot.trans (by simpa using Real.sqrt_le_sqrt hx.2)
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hδ := (precision_pos (localBits p t)).le
  simp only [prepareMagnitude, Rat.cast_mul, Rat.cast_ofNat]
  change 2 * (ℓ : ℝ) * (L : ℝ) ∈ Set.Ioc (0 : ℝ) (1/4) ∧
    2 * (ℓ : ℝ) * (L : ℝ) ≤ 2 * (ℓ : ℝ) * Real.sqrt (radicand α H ℓ) ∧ _
  refine ⟨⟨by positivity, ?_⟩, mul_le_mul_of_nonneg_left hroot (by positivity), ?_⟩
  · calc
      _ ≤ 2 * (ℓ : ℝ) * 1 := mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ ≤ _ := by linarith [hℓ.2]
  · have hd : Real.sqrt (radicand α H ℓ) - (L : ℝ) ≤
        8 * (p : ℝ) * precision (localBits p t) + precision (localBits p t) / 2 := by
      linarith
    rw [← mul_sub]
    calc
      _ ≤ (1 / 4) *
          (8 * (p : ℝ) * precision (localBits p t) + precision (localBits p t) / 2) :=
        mul_le_mul (by linarith [hℓ.2]) hd (sub_nonneg.mpr hroot) (by norm_num)
      _ ≤ _ := by nlinarith [mul_nonneg hδ (show 0 ≤ (p : ℝ) - 1/8 by linarith)]


/-- The limiting read magnitude with zero inherited scale term. -/
noncomputable def scaleResponse (α H q : ℝ) : ℝ := q / Real.sqrt (H + α * q^2)

private theorem ideal_response {p : ℕ} (hp : 4 ≤ p) {α H ℓ : ℝ}
    (hα : α ∈ Set.Icc 0 (2 / (p : ℝ))) (hH : H ∈ Set.Icc (1 / (p : ℝ)) 2)
    (hℓ : ℓ ∈ Set.Icc (0 : ℝ) (1/8)) :
    scaleResponse α H (2 * ℓ * Real.sqrt (radicand α H ℓ)) = ℓ := by
  let x := radicand α H ℓ
  let z := 2 * ℓ * Real.sqrt x
  have hx : 0 < x := (radicand_bounds hp hα hH hℓ).1
  have hfactor := denominator_factor hp hα hℓ
  have he : 4 * x * (1 - α * ℓ^2) = H := by
    change 4 * (H / (4 * (1 - α * ℓ^2))) * (1 - α * ℓ^2) = H
    field_simp [show 1 - α * ℓ^2 ≠ 0 by linarith]
  have hz : z^2 = 4 * ℓ^2 * x := by
    simp only [z, mul_pow, Real.sq_sqrt hx.le]
    norm_num
  have hden : H + α * z^2 = 4 * x := by
    rw [hz]
    linarith only [he]
  change z / Real.sqrt (H + α * z^2) = ℓ
  rw [hden, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs, div_eq_iff (by positivity : 2 * Real.sqrt x ≠ 0)]
  unfold z
  ring

private theorem scaleResponse_le {α H x y : ℝ} (hα : 0 ≤ α) (hH : 0 < H)
    (hx : 0 ≤ x) (hxy : x ≤ y) : scaleResponse α H x ≤ scaleResponse α H y := by
  have hy := hx.trans hxy
  have ha : 0 < H + α * x^2 := by positivity
  have hb : 0 < H + α * y^2 := by positivity
  unfold scaleResponse
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)).2
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have hsq := pow_le_pow_left₀ hx hxy 2
  nlinarith only [mul_nonneg hH.le (sub_nonneg.mpr hsq)]

private theorem scaleResponse_sub_le {p : ℕ} (hp : 1 ≤ p) {α H x y : ℝ}
    (hα : 0 ≤ α) (hH : 1 / (p : ℝ) ≤ H) (hx : 0 ≤ x) (hxy : x ≤ y) :
    scaleResponse α H y - scaleResponse α H x ≤ (p : ℝ) * (y - x) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hH0 : 0 < H := (by positivity : 0 < 1 / (p : ℝ)).trans_le hH
  have ha : 0 < H + α * x^2 := by positivity
  have hb : 0 < H + α * y^2 := by positivity
  have hab : Real.sqrt (H + α * x^2) ≤ Real.sqrt (H + α * y^2) := by
    apply Real.sqrt_le_sqrt
    exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) hα) _
  have h₁ := div_le_div_of_nonneg_left hx (Real.sqrt_pos.2 ha) hab
  have hi : 1 / (p : ℝ) ≤ Real.sqrt (H + α * y^2) := by
    apply (Real.le_sqrt (by positivity) hb.le).2
    calc
      _ = 1 / (p : ℝ)^2 := by rw [div_pow, one_pow]
      _ ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le hp0 (by nlinarith)
      _ ≤ _ := le_trans hH (by nlinarith [mul_nonneg hα (sq_nonneg y)])
  unfold scaleResponse
  calc
    _ ≤ y / Real.sqrt (H + α * y^2) - x / Real.sqrt (H + α * y^2) := sub_le_sub_left h₁ _
    _ = (y - x) / Real.sqrt (H + α * y^2) := (sub_div ..).symm
    _ ≤ (y - x) / (1 / (p : ℝ)) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (by positivity) hi
    _ = _ := by rw [div_div_eq_mul_div, div_one, mul_comm]

private theorem remainder_loss {p : ℕ} (hp : 0 < p) {α H q R : ℝ}
    (hα : 0 ≤ α) (hH : 1 / (p : ℝ) ≤ H) (hR : 0 ≤ R)
    (hm : scaleResponse α H q ≤ 1/8) :
    scaleResponse α H q - q / Real.sqrt (H + α * q^2 + R) ≤ (p : ℝ) * R / 16 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  let D := H + α * q^2
  let a := Real.sqrt D
  let b := Real.sqrt (D + R)
  have hD : 1 / (p : ℝ) ≤ D := by dsimp [D]; nlinarith [mul_nonneg hα (sq_nonneg q)]
  have hD0 : 0 < D := (by positivity : 0 < 1 / (p : ℝ)).trans_le hD
  have ha : 0 < a := Real.sqrt_pos.2 hD0
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hab : a ≤ b := Real.sqrt_le_sqrt (le_add_of_nonneg_right hR)
  have hsq : a^2 = D := Real.sq_sqrt hD0.le
  have hprod : R = (b - a) * (b + a) := by
    have hb2 : b^2 = D + R := Real.sq_sqrt (by positivity)
    nlinarith only [hsq, hb2]
  have hbot : 2 / (p : ℝ) ≤ b * (b + a) := by
    calc
      _ = 2 * (1 / (p : ℝ)) := by ring
      _ ≤ 2 * D := mul_le_mul_of_nonneg_left hD (by norm_num)
      _ = a * (a + a) := by rw [← hsq]; ring
      _ ≤ _ := mul_le_mul hab (add_le_add_left hab _) (by positivity) hb.le
  have hratio : R / (b * (b + a)) ≤ (p : ℝ) * R / 2 := by
    calc
      _ ≤ R / (2 / (p : ℝ)) := div_le_div_of_nonneg_left hR (by positivity) hbot
      _ = _ := by rw [div_div_eq_mul_div, mul_comm R]
  change q / a - q / b ≤ _
  calc
    _ = (q / a) * (R / (b * (b + a))) := by
      rw [hprod]
      field_simp [ha.ne', hb.ne', (add_pos hb ha).ne']
    _ ≤ (1 / 8) * ((p : ℝ) * R / 2) :=
      mul_le_mul hm hratio (by positivity) (by norm_num)
    _ = _ := by ring

theorem residual_precision_le {p : ℕ} (hp : 0 < p) (t : ℕ) {R : ℝ}
    (hR : R ≤ 2 * (1/16 : ℝ) ^ SeedCounter.rounds p t) :
    R ≤ precision t / (64 * (p : ℝ)) := by
  let a := Nat.clog 2 p
  let m := SeedCounter.rounds p t
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hc : (p : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast SeedCounter.ceil_log_spec p
  have hm : t + a + 8 ≤ 2 * m := by
    simp only [m, SeedCounter.rounds, a]
    omega
  have hdec := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num) hm
  calc
    _ ≤ 2 * (1/16 : ℝ)^m := hR
    _ ≤ 4 * (1/2 : ℝ)^(2*m) := by
      rw [pow_mul]
      norm_num
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/16) (by norm_num : (1/16 : ℝ) ≤ 1/4) m
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/4) m]
    _ ≤ 4 * (1/2 : ℝ)^(t+a+8) := mul_le_mul_of_nonneg_left hdec (by norm_num)
    _ = precision t / (64 * (2 : ℝ)^a) := by
      rw [precision_eq_inv, pow_add, pow_add, one_div_pow, one_div_pow]
      norm_num
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (precision_pos t).le (by positivity)
      (mul_le_mul_of_nonneg_left hc (by norm_num))

/-- Equation (E.2), with the two separate precision terms. -/
theorem calibrated_query {p : ℕ} (hp : 4 ≤ p) (t : ℕ) {α H ℓ q R : ℝ}
    (hα : α ∈ Set.Icc 0 (2 / (p : ℝ))) (hH : H ∈ Set.Icc (1 / (p : ℝ)) 2)
    (hℓ : ℓ ∈ Set.Icc (0 : ℝ) (1/8)) (hq : 0 ≤ q)
    (hqUnder : q ≤ 2 * ℓ * Real.sqrt (radicand α H ℓ))
    (hqError : 2 * ℓ * Real.sqrt (radicand α H ℓ) - q ≤ 3 * (p : ℝ) * precision (localBits p t))
    (hR0 : 0 ≤ R) (hR : R ≤ precision t / (64 * (p : ℝ))) :
    let query := -q / Real.sqrt (H + α * q^2 + R)
    query ∈ Set.Icc (-ℓ) 0 ∧ |query + ℓ| ≤ (7/4096 : ℝ) * precision t := by
  dsimp only
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hH0 : 0 < H := (by positivity : 0 < 1 / (p : ℝ)).trans_le hH.1
  have hα0 := hα.1
  have hD : 0 < H + α * q^2 := by positivity
  have hd := Real.sqrt_pos.2 hD
  have hi := ideal_response hp hα hH hℓ
  have hg := scaleResponse_le hα0 hH0 hq hqUnder
  rw [hi] at hg
  have hshift := scaleResponse_sub_le (show 1 ≤ p by omega) hα0 hH.1 hq hqUnder
  rw [hi] at hshift
  have hs : q / Real.sqrt (H + α * q^2 + R) ≤ scaleResponse α H q :=
    div_le_div_of_nonneg_left hq hd (Real.sqrt_le_sqrt (le_add_of_nonneg_right hR0))
  have hnonneg : 0 ≤ q / Real.sqrt (H + α * q^2 + R) := by positivity
  have hone := remainder_loss (show 0 < p by omega) hα0 hH.1 hR0 (hg.trans hℓ.2)
  have hprep : (p : ℝ) * (2 * ℓ * Real.sqrt (radicand α H ℓ) - q) ≤
      (3/4096 : ℝ) * precision t := by
    calc
      _ ≤ (p : ℝ) * (3 * (p : ℝ) * precision (localBits p t)) :=
        mul_le_mul_of_nonneg_left hqError hp'.le
      _ ≤ (p : ℝ) * (3 * (p : ℝ) * (precision t / (4096 * (p : ℝ)^2))) := by
        gcongr
        exact local_precision_le (show 0 < p by omega) t
      _ = _ := by field_simp
  have hwait : (p : ℝ) * R / 16 ≤ (1/1024 : ℝ) * precision t := by
    calc
      _ ≤ (p : ℝ) * (precision t / (64 * (p : ℝ))) / 16 := by gcongr
      _ = _ := by field_simp; ring
  rw [neg_div]
  refine ⟨⟨by linarith only [hs, hg], by linarith only [hnonneg]⟩, ?_⟩
  rw [abs_of_nonneg (by linarith only [hs, hg])]
  linarith only [hshift, hone, hprep, hwait]


open SeedSlots

private abbrev queryAlpha {p : ℕ} (L : Layout p) (eps θ : ℚ) (t : ℕ) : ℝ :=
  (CaptureEntry.coeff L eps (SeedBudget.gain L θ eps) θ (SeedCounter.rounds p t)).1

private noncomputable abbrev queryBase {p : ℕ} (L : Layout p) (eps θ : ℚ) (t : ℕ) (v : Vec p) : ℝ :=
  CaptureCoefficients.H L eps (SeedBudget.gain L θ eps) θ (SeedCounter.rounds p t) v

/-- Input obligations on an already written PREP record. The real saved bank
determines H; the integer pair (A,B) approximates the resulting radicand. -/
structure PrepRecord {p : ℕ} (L : Layout p) (eps θ : ℚ) (t : ℕ)
    (ℓ : ℚ) (A B : ℕ) (v : Vec p) : Prop where
  target : (ℓ : ℝ) ∈ Set.Ioc (0 : ℝ) (1/8)
  denominator : 0 < B
  lower : 1 / (8 * (p : ℝ)) ≤ (A : ℝ) / B
  under : (A : ℝ) / B ≤ radicand (queryAlpha L eps θ t) (queryBase L eps θ t v) ℓ
  error : radicand (queryAlpha L eps θ t) (queryBase L eps θ t v) ℓ - (A : ℝ) / B ≤
    4 * precision (localBits p t)
  stored : v (ReadySlots.qprep (rl L)) = (prepareMagnitude p t ℓ A B : ℝ)

/-- On the fixed Seed network, READY commits the calculated magnitude and
the m+1 subsequent passes reach the positive capture. The inverse-square
bounds are derived from the entry scale invariant and the actual READY pass. -/
theorem prepared_capture_spec {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (t : ℕ) (ℓ : ℚ) (A B : ℕ)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps (SeedBudget.gain L θ eps) c θ heps) j)
    (heads : SeedNetwork.EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps s.caches)
    (v : Vec p) (hv : ReadyNetwork.Prepared (rl L) (SeedCounter.rounds p t) v)
    (box : WaitClock.Box v) (record : PrepRecord L eps θ t ℓ A B v)
    {a₀ : ℝ} (hi : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a₀)
    (hidden : s.hidden = a₀ • pair v) :
    let K := SeedBudget.gain L θ eps
    let bs := SeedNetwork.network L eps K c θ heps
    let terminal := Prefill.continueRun bs (Prefill.continueRun bs s 1) (SeedCounter.rounds p t + 1)
    let inp := CaptureScale.readInput L eps K c θ heps terminal
    0 < inp (EosRead.pos (nl L).base.reader 9) ∧
      inp (EosRead.pos (nl L).base.reader 8) ∈ Set.Ico (-(ℓ : ℝ)) 0 ∧
      |inp (EosRead.pos (nl L).base.reader 8) + (ℓ : ℝ)| < precision t := by
  dsimp only
  let K := SeedBudget.gain L θ eps
  let bs := SeedNetwork.network L eps K c θ heps
  let m := SeedCounter.rounds p t
  let commit := Prefill.continueRun bs s 1
  let terminal := Prefill.continueRun bs commit (m+1)
  let inp := CaptureScale.readInput L eps K c θ heps terminal
  let a₁ := SeedScale.passScale L eps K θ a₀ v
  have hp : 4 ≤ p := by have := (nl L).base.room; omega
  have hK : 0 < K := SeedBudget.gain_pos L θ eps heps
  obtain ⟨a,r,ha,hr,hcomm,hread,hinv,hden,_,hquery,hready⟩ :=
    CaptureEntry.from_prepared L eps K c θ heps hK s heads v hv box hi.1 hidden
  have hgroup := SeedSuppression.compiled_ready L θ v box hv.carrier hv.branch hv.waiting hv.clock
  have hw := (ReadyNetwork.prepared_waiting (rl L) m v hv).box
  have hcommit : commit.hidden = a₁ • pair (ReadyReset.reset (rl L) v) := by
    rw [SeedPassBudget.one_hidden, hidden]
    simpa only [hgroup] using
      SeedScale.pass_pair L eps K c θ heps hK s.caches heads v hv.initialized hv.capture_zero hi.1
  have hcarrier : ReadyReset.reset (rl L) v (reg L 0) = 1 := by
    simpa [ReadyReset.reset_reg] using hv.carrier
  have haeq : a = a₁ :=
    SeedPassBudget.same_scale _ _ _ hcarrier hcarrier _ _ (hcomm.symm.trans hcommit)
  have haInv : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a :=
    haeq ▸ SeedPassBudget.pass_invariant L θ eps heps v box hv.initialized hv.carrier hi
  have ha2 : a⁻¹^2 ≤ 2 :=
    haeq ▸ SeedPassBudget.pass_commit L θ eps heps v box hv.initialized hv.carrier (by rwa [hgroup]) hi
  let R := CaptureEntry.residual L eps K m a
  let α := queryAlpha L eps θ t
  let H := queryBase L eps θ t v
  have hAlpha := CaptureCoefficients.alpha L θ eps heps m
  have hα0 : 0 ≤ α := (by positivity : (0 : ℝ) ≤ 1/(p : ℝ)).trans hAlpha.1
  have hα : α ∈ Set.Icc 0 (2 / (p : ℝ)) := ⟨hα0,hAlpha.2⟩
  obtain ⟨hR0,_,hR⟩ := CaptureBudget.residual_decay L θ eps heps m a ha2
  have hdecomp : CaptureEntry.denominator L eps K θ m v a =
      H + α * v (ReadySlots.qprep (rl L))^2 + R :=
    CaptureEntry.paper_decomposition L eps K θ m v a
  have hH : H ∈ Set.Icc (1 / (p : ℝ)) 2 := by
    refine ⟨CaptureCoefficients.H_lower L θ eps heps m v, ?_⟩
    have hu := CaptureCoefficients.read_inverse_upper L θ eps heps v hv haInv ha2
    rw [CaptureScale.read_inverse L eps K θ heps hK v hv ha] at hu
    change CaptureEntry.denominator L eps K θ m v a ≤ 2 at hu
    rw [hdecomp] at hu
    linarith [mul_nonneg hα0 (sq_nonneg (v (ReadySlots.qprep (rl L)))), hR0]
  obtain ⟨hq,hqUnder,hqError⟩ :=
    prepareMagnitude_spec hp t record.target hα hH A record.denominator
      record.lower record.under record.error
  have hCal := calibrated_query hp t hα hH ⟨record.target.1.le,record.target.2⟩
    hq.1.le hqUnder hqError hR0 (residual_precision_le (show 0 < p by omega) t hR)
  change inp (Sum.inl (reg L 8)) = _ at hquery
  have hbnd : inp (Sum.inl (reg L 8)) ∈ Set.Icc (-(ℓ : ℝ)) 0 ∧
      |inp (Sum.inl (reg L 8)) + (ℓ : ℝ)| ≤ (7/4096 : ℝ) * precision t := by
    rw [hquery, hdecomp, record.stored]
    exact hCal
  have hneg : inp (Sum.inl (reg L 8)) < 0 := by
    rw [hquery, record.stored]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hq.1) (Real.sqrt_pos.2 hden)
  have hctrl : 0 < inp (Sum.inl (reg L 9)) := by
    change inp = _ at hread
    rw [hread]
    change 0 < r * WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (m+1) (reg L 9)
    rw [hready.capture,mul_one]
    exact hr
  exact ⟨hctrl, ⟨hbnd.1.1,hneg⟩, hbnd.2.trans_lt (by
    have h := mul_lt_mul_of_pos_right (by norm_num : (7/4096 : ℝ) < 1) (precision_pos t)
    simpa only [one_mul] using h)⟩

/-- Identifies the physical query with the slot in the same raw-word
history, so the scheduled bound can be consumed by the capture-ratio
interface. The supplied READY representation belongs to this history. -/
theorem captureQuery_bounds {p n : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) (r : Fin n) (ℓ : ℚ) (A B : ℕ)
    (target : -(ℓ : ℝ) = ReferenceRawMoments.idealQuery n r.val)
    (v : Vec p) (hv : ReadyNetwork.Prepared (rl L)
      (SeedCounter.rounds p (DecodePrecisionSchedule.queryBits p n)) v)
    (box : WaitClock.Box v) (record : PrepRecord L eps θ (DecodePrecisionSchedule.queryBits p n) ℓ A B v)
    {a₀ : ℝ} (hi : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a₀)
    (hidden : (SeedHistory.state L eps (SeedBudget.gain L θ eps) c θ heps seed
      (BootSampleInput.prompt bits) k).hidden = a₀ • pair v) :
    let K := SeedBudget.gain L θ eps
    let t := DecodePrecisionSchedule.queryBits p n
    let pass := k + (1 + (SeedCounter.rounds p t + 1))
    0 < ReferenceRawMoments.captureInput L eps K c θ heps seed bits pass
      (EosRead.pos (nl L).base.reader 9) ∧
    OffGridReferenceCapture.captureQuery L eps K c θ heps seed bits pass ≤ 0 ∧
    |OffGridReferenceCapture.captureQuery L eps K c θ heps seed bits pass -
      ReferenceRawMoments.idealQuery n r.val| ≤ precision t ∧
    |ReferenceRawMoments.readoutMoment L eps K c θ heps seed bits pass -
      SourcedReferenceLoader.idealReadout p eps K bits r.val| ≤ precision t / 16 := by
  dsimp only
  let K := SeedBudget.gain L θ eps
  let t := DecodePrecisionSchedule.queryBits p n
  let m := SeedCounter.rounds p t
  let bs := SeedNetwork.network L eps K c θ heps
  let tokens := BootSampleInput.prompt bits
  let s := SeedHistory.state L eps K c θ heps seed tokens k
  let pass := k + (1 + (m + 1))
  have heads : SeedNetwork.EqualHeads L eps K c θ heps s.caches :=
    SeedNetwork.continue_heads L eps K c θ heps seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j)) k
  have hc := prepared_capture_spec L eps c θ heps t ℓ A B s heads v hv box record hi hidden
  dsimp only at hc
  have hobs := FeedbackComposition.observe_eq bs
    (fun _ => CaptureScale.readInput L eps K c θ heps)
    (by omega) _ _
    (FeedbackComposition.continue_three bs
      (Prefill.prefill bs seed (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j)))
      k 1 (m+1))
  change CaptureScale.readInput L eps K c θ heps
      (Prefill.continueRun bs (Prefill.continueRun bs s 1) (m+1)) =
    CaptureScale.readInput L eps K c θ heps (SeedHistory.state L eps K c θ heps seed tokens pass) at hobs
  rw [SeedHistory.current] at hobs
  change _ = ReferenceRawMoments.captureInput L eps K c θ heps seed bits pass at hobs
  rw [hobs] at hc
  have hctrl := hc.1
  have hneg : OffGridReferenceCapture.captureQuery L eps K c θ heps seed bits pass ≤ 0 :=
    hc.2.1.2.le
  have herr : |OffGridReferenceCapture.captureQuery L eps K c θ heps seed bits pass -
      ReferenceRawMoments.idealQuery n r.val| ≤ precision t := by
    rw [← target, sub_neg_eq_add]
    exact hc.2.2.le
  have hGain : BosBounds.GainBudget eps K :=
    ScaleBudget.reader_budget (SeedBudget.bound_one L θ) heps
  refine ⟨hctrl,hneg,herr,?_⟩
  exact (OffGridReferenceCapture.readoutMoment_sub_ideal_le L eps K c θ heps hGain seed bits pass r
    hctrl hneg).trans (div_le_div_of_nonneg_right herr (by norm_num))

end Coconut.PositiveQueryCalibration
