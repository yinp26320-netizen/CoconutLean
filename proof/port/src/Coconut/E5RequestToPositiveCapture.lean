import Coconut.PositivePrepCompile
import Mathlib.Data.Rat.Floor
import Coconut.F4SquareProductGates
import Coconut.F4ReciprocalBitStream
import Coconut.F4ReturnInitPC
import Coconut.F4FixedFeedbackSchedule

/-! E.4–E.7 for one call. The real-to-rational quantizer specifies
the missing digital encoding of the saved analogue values. -/
namespace Coconut.E5RequestToPositiveCapture

open scoped BigOperators
open SeedSlots PositiveQueryCalibration DecodePrecisionSchedule
set_option maxHeartbeats 650000

/-- Dyadic target and precision taken from the caller's request. -/
structure Request where
  numerator : ℕ
  fractionalBits : ℕ
  precisionBits : ℕ

def Request.target (r : Request) : ℚ := r.numerator / (2 : ℚ)^r.fractionalBits

private theorem precision_eq (bits : ℕ) :
    precision bits = 1 / (2 : ℝ)^bits := by
  simp [precision, zpow_neg, one_div]

/-- Mathematical downward conversion of an analogue value to a digital
record. Implementing this operation in the feedback circuit is separate. -/
noncomputable def lowerCode (bits : ℕ) (x : ℝ) : ℚ :=
  (⌊(2 : ℝ)^bits * x⌋ : ℤ) / (2 : ℚ)^bits

theorem lowerCode_spec (bits : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (lowerCode bits x : ℝ) ∧ (lowerCode bits x : ℝ) ≤ x ∧
      x - (lowerCode bits x : ℝ) ≤ precision bits := by
  let scale := (2 : ℝ)^bits
  have hs : 0 < scale := by dsimp [scale]; positivity
  have hf : 0 ≤ ⌊scale * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hs.le hx)
  simp only [lowerCode, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, precision_eq]
  change 0 ≤ (⌊scale*x⌋ : ℤ) / scale ∧
    (⌊scale*x⌋ : ℤ) / scale ≤ x ∧ x - (⌊scale*x⌋ : ℤ) / scale ≤ 1 / scale
  refine ⟨div_nonneg (by exact_mod_cast hf) hs.le, (div_le_iff₀ hs).2 ?_, ?_⟩
  · simpa only [mul_comm] using Int.floor_le (scale*x)
  · apply (le_div_iff₀ hs).2
    have h := (Int.lt_floor_add_one (scale*x)).le
    rw [sub_mul, div_mul_cancel₀ _ hs.ne']
    linarith

private theorem lowerCode_half (bits : ℕ) (hb : 0 < bits) {x : ℝ} (hx : 1/2 ≤ x) :
    1/2 ≤ (lowerCode bits x : ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  simp only [lowerCode, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  apply (le_div_iff₀ (show (0 : ℝ) < 2^(k+1) by positivity)).2
  have he : (1/2 : ℝ) * 2^(k+1) = (((2^k : ℕ) : ℤ) : ℝ) := by
    push_cast
    rw [pow_succ]
    ring
  rw [he]
  have hf : ((2^k : ℕ) : ℤ) ≤ ⌊(2 : ℝ)^(k+1) * x⌋ := by
    apply Int.le_floor.2
    rw [← he]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_right hx (show (0 : ℝ) ≤ 2^(k+1) by positivity)
  exact_mod_cast hf

/-- The normalized lower norm uses the saved addresses of this call. -/
noncomputable def normalizedLower {p : ℕ} (L : Layout p) (bits : ℕ) (v : Vec p) : ℚ :=
  (4 + ∑ i, if ReadySlots.Shadow (rl L) i then lowerCode bits (v i ^ 2) else 0) / p

theorem normalizedLower_spec {p : ℕ} (L : Layout p) (bits : ℕ) (v : Vec p) :
    let z := (4+WaitNorm.saved (rl L) v)/(p : ℝ)
    let zLower : ℝ := normalizedLower L bits v
    0 ≤ zLower ∧ zLower ≤ z ∧ z-zLower ≤ precision bits := by
  dsimp only [normalizedLower, WaitNorm.saved]
  push_cast
  let square (i : Fin p) : ℝ := if ReadySlots.Shadow (rl L) i then v i ^ 2 else 0
  let lower (i : Fin p) : ℝ := ((if ReadySlots.Shadow (rl L) i then lowerCode bits (v i ^ 2) else 0 : ℚ) : ℝ)
  change let z := (4+∑ i, square i)/(p : ℝ)
         let zLower := (4+∑ i, lower i)/(p : ℝ)
         0 ≤ zLower ∧ zLower ≤ z ∧ z-zLower ≤ precision bits
  dsimp only
  have hp : 0 < p := by have := (nl L).base.reader.room; omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h (i : Fin p) : 0 ≤ lower i ∧ lower i ≤ square i ∧ square i - lower i ≤ precision bits := by
    by_cases hi : ReadySlots.Shadow (rl L) i
    · simpa only [lower, square, if_pos hi] using lowerCode_spec bits (sq_nonneg (v i))
    · simp [lower, square, hi, precision_eq]
  have h0 : 0 ≤ ∑ i, lower i := Finset.sum_nonneg (fun i _ => (h i).1)
  have hle : ∑ i, lower i ≤ ∑ i, square i := Finset.sum_le_sum (fun i _ => (h i).2.1)
  have herr : (∑ i, square i) - (∑ i, lower i) ≤ (p : ℝ) * precision bits := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _i : Fin p, precision bits := Finset.sum_le_sum (fun i _ => (h i).2.2)
      _ = _ := by simp
  refine ⟨div_nonneg (by linarith) hp0.le, div_le_div_of_nonneg_right (by linarith) hp0.le, ?_⟩
  rw [← sub_div]
  apply (div_le_iff₀ hp0).2
  linarith

private theorem shadow_eq {p : ℕ} (L : Layout p) {v w : Vec p}
    (same : ∀ j : Fin 6, w (PrepareSlots.shadow (pl L) j) = v (PrepareSlots.shadow (pl L) j))
    (i : Fin p) (hi : ReadySlots.Shadow (rl L) i) : w i = v i := by
  change NoPELayout.shadowStart (nl L) ≤ i.val ∧ i.val < NoPELayout.analogStart (nl L) at hi
  rw [NoPELayout.analogStart, (pl L).shadows] at hi
  let j : Fin 6 := ⟨i.val - NoPELayout.shadowStart (nl L), by omega⟩
  have hj : PrepareSlots.shadow (pl L) j = i := by
    apply Fin.ext
    change NoPELayout.shadowStart (nl L) + (i.val - NoPELayout.shadowStart (nl L)) = i.val
    omega
  exact hj ▸ same j

private theorem saved_eq {p : ℕ} (L : Layout p) {v w : Vec p}
    (same : ∀ j : Fin 6, w (PrepareSlots.shadow (pl L) j) = v (PrepareSlots.shadow (pl L) j)) :
    WaitNorm.saved (rl L) w = WaitNorm.saved (rl L) v := by
  unfold WaitNorm.saved
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ReadySlots.Shadow (rl L) i
  · simp only [hi, if_true, shadow_eq L same i hi]
  · simp [hi]

private abbrev gain {p : ℕ} (L : Layout p) (eps θ : ℚ) := SeedBudget.gain L θ eps

private noncomputable abbrev H {p : ℕ} (L : Layout p) (eps θ : ℚ) (t : ℕ) (v : Vec p) : ℝ :=
  CaptureCoefficients.H L eps (gain L eps θ) θ (SeedCounter.rounds p t) v

/-- H depends only on the real backup. For the upper bound we evaluate the
checked WAIT estimate with this same backup and a zero query. -/
theorem H_upper {p : ℕ} (L : Layout p) (eps θ : ℚ) (heps : 0 < eps)
    (t : ℕ) (v : Vec p) (hv : PrepareData.State (pl L) 6 v) : H L eps θ t v ≤ 2 := by
  let K := gain L eps θ
  let m := SeedCounter.rounds p t
  let u := PrepareSource.target (pl L) 2 v
  let w := SeedSource.assign L 7 0 (WaitClock.seed m) u
  have hu : PrepareData.State (pl L) 11 u := PrepareData.target_state (pl L) 2 v hv
  have hz := WaitClock.seed_bounds m
  have hw : PrepareData.State (pl L) 7 w := SeedSource.assign_state L 11 7 0
    (WaitClock.seed m) u hu (by norm_num) ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hq : w (ReadySlots.qprep (rl L)) = 0 := by
    simp only [w,SeedLoop.assign_query,u,PrepareData.target_query,if_true]
  have hready : ReadyNetwork.Prepared (rl L) m w := by
    refine ⟨hw.initialized, hw.carrier, ?_, hw.idle 10 (by decide), hw.idle 9 (by decide),
      hw.idle 11 (by decide), ?_, SeedSource.assign_seed L 7 _ _ _, fun i _ => hw.box i⟩
    · rw [← PrepareCompile.pc_ready (pl L), PrepareData.control_pc (pl L) _ _ hw.control]
      simp
    · rw [hq]
      norm_num
  have hp : 0 < p := by have := (nl L).base.reader.room; omega
  have hI : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) 1 :=
    ScaleBounds.initial_invariant hp (by exact_mod_cast SeedBudget.bound_one L θ)
  have hK := SeedBudget.gain_pos L θ eps heps
  have hread := CaptureCoefficients.read_inverse_upper L θ eps heps w hready hI (by norm_num)
  rw [CaptureScale.read_inverse L eps K θ heps hK w hready hI.1] at hread
  have he := CaptureEntry.paper_decomposition L eps K θ m w 1
  have hR := CaptureEntry.residual_positive L eps K heps hK m 1
  rw [hq] at he
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at he
  change CaptureEntry.denominator L eps K θ m w 1 ≤ 2 at hread
  rw [he] at hread
  change H L eps θ t w + _ ≤ 2 at hread
  have hs : WaitNorm.saved (rl L) w = WaitNorm.saved (rl L) v := by
    apply saved_eq L
    intro j
    simp only [w,SeedLoop.assign_shadow,u,PrepareData.target_shadow,if_neg (by decide : (2 : Fin 5) ≠ 1)]
  have hW : H L eps θ t w = H L eps θ t v := by
    unfold H CaptureCoefficients.H
    rw [hs]
  have hw2 : H L eps θ t w ≤ 2 := by linarith
  exact hW ▸ hw2


/-- The E.5 coefficient truncations and positive clamping of the radicand. -/
noncomputable def lowerRadicand (p bits : ℕ) (zLower : ℚ) (α γ ℓ : ℝ) : ℚ :=
  let a := lowerCode bits ((p : ℝ)*α/2)
  let b := lowerCode bits (γ/2)
  let e := lowerCode bits (1/(2*(1-α*ℓ^2)))
  e * max (a*zLower+b) (1/(4*(p : ℚ)))

/-- E.5 can keep the lower input in an analogue slot until the root
routine, as in the manuscript. -/
noncomputable def analogueRadicand (p bits : ℕ) (zLower α γ ℓ : ℝ) : ℝ :=
  let a : ℝ := lowerCode bits ((p : ℝ)*α/2)
  let b : ℝ := lowerCode bits (γ/2)
  let e : ℝ := lowerCode bits (1/(2*(1-α*ℓ^2)))
  e * max (a*zLower+b) (1/(4*(p : ℝ)))


theorem analogueRadicand_spec {p bits : ℕ} (hp : 4 ≤ p) (hb : 0 < bits)
    {α γ ℓ z Hval : ℝ} {zLower : ℝ}
    (hα : α ∈ Set.Icc (1/(p : ℝ)) (2/(p : ℝ)))
    (hγ : 0 ≤ γ) (hℓ : ℓ ∈ Set.Icc (0 : ℝ) (1/8))
    (hH : Hval ∈ Set.Icc (1/(p : ℝ)) 2) (hbase : Hval = α*((p : ℝ)*z)+γ)
    (hz : 0 ≤ zLower ∧ zLower ≤ z ∧ z-zLower ≤ precision bits) :
    let x := radicand α Hval ℓ
    let low := analogueRadicand p bits zLower α γ ℓ
    1/(8*(p : ℝ)) ≤ low ∧ low ≤ x ∧ x ≤ 1 ∧ x-low ≤ (11/3)*precision bits := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast hp
  let a := (p : ℝ)*α/2
  let b := γ/2
  let D := 1-α*ℓ^2
  let e := 1/(2*D)
  let al : ℝ := lowerCode bits a
  let bl : ℝ := lowerCode bits b
  let el : ℝ := lowerCode bits e
  let J0 := al*zLower+bl
  let J := max J0 (1/(4*(p : ℝ)))
  let τ := precision bits
  have hτ : 0 ≤ τ := by simp only [τ,precision_eq]; positivity
  have hα0 : 0 ≤ α := (by positivity : 0 ≤ 1/(p : ℝ)).trans hα.1
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ 1 := by
    have hh := (le_div_iff₀ hp0).mp hα.2
    dsimp [a]
    linarith [mul_comm (p : ℝ) α]
  have hap : 1/2 ≤ a := by
    have hh := (div_le_iff₀ hp0).mp hα.1
    dsimp [a]
    linarith [mul_comm (p : ℝ) α]
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hbase' : Hval/2 = a*z+b := by rw [hbase]; dsimp [a,b]; ring
  have hz2 : zLower ≤ 2 := by
    have hz0 : 0 ≤ z := hz.1.trans hz.2.1
    have h1 := mul_le_mul_of_nonneg_right hap hz0
    linarith [hH.2]
  have hαhalf : α ≤ 1/2 := hα.2.trans ((div_le_iff₀ hp0).2 (by linarith))
  have hd : 3/4 ≤ D ∧ D ≤ 1 := by
    have hl2 : ℓ^2 ≤ (1/8 : ℝ)^2 := pow_le_pow_left₀ hℓ.1 hℓ.2 2
    have hprod := mul_le_mul hαhalf hl2 (sq_nonneg ℓ) (by norm_num : (0 : ℝ) ≤ 1/2)
    have hnon := mul_nonneg hα0 (sq_nonneg ℓ)
    dsimp [D]
    constructor <;> linarith
  have hd0 : 0 < D := lt_of_lt_of_le (by norm_num) hd.1
  have he : 1/2 ≤ e ∧ e ≤ 2/3 := by
    have hd2 : 0 < 2*D := by positivity
    constructor
    · apply (le_div_iff₀ hd2).2
      calc
        (1/2 : ℝ)*(2*D) = D := by ring
        _ ≤ 1 := hd.2
    · apply (div_le_iff₀ hd2).2
      calc
        (1 : ℝ) = (4/3)*(3/4) := by norm_num
        _ ≤ (4/3)*D := mul_le_mul_of_nonneg_left hd.1 (by norm_num)
        _ = _ := by ring
  have hA : 0 ≤ al ∧ al ≤ a ∧ a-al ≤ τ := lowerCode_spec bits ha0
  have hB : 0 ≤ bl ∧ bl ≤ b ∧ b-bl ≤ τ := lowerCode_spec bits hb0
  have hE : 0 ≤ el ∧ el ≤ e ∧ e-el ≤ τ := lowerCode_spec bits (by linarith [he.1])
  have heLow : 1/2 ≤ el := lowerCode_half bits hb he.1
  have hJ0 : J0 ≤ Hval/2 := by
    rw [hbase']
    have hm := mul_le_mul hA.2.1 hz.2.1 hz.1 ha0
    dsimp [J0]
    linarith [hB.2.1]
  have hJ0err : Hval/2-J0 ≤ 4*τ := calc
    _ = a*(z-zLower)+(a-al)*zLower+(b-bl) := by rw [hbase']; dsimp [J0]; ring
    _ ≤ 1*τ + τ*2 + τ := by
      have h1 := mul_le_mul hab hz.2.2 (sub_nonneg.mpr hz.2.1) (by norm_num : (0 : ℝ) ≤ 1)
      have h2 := mul_le_mul hA.2.2 hz2 hz.1 hτ
      linarith [hB.2.2]
    _ = _ := by ring
  have hJfloor : 1/(4*(p : ℝ)) ≤ Hval/2 := by
    have hHp := (div_le_iff₀ hp0).mp hH.1
    apply (div_le_iff₀ (by positivity : 0 < 4*(p : ℝ))).2
    nlinarith
  have hJ : 1/(4*(p : ℝ)) ≤ J ∧ J ≤ Hval/2 :=
    ⟨le_max_right _ _, max_le hJ0 hJfloor⟩
  have hJpos : 0 ≤ J := (by positivity : 0 ≤ 1/(4*(p : ℝ))).trans hJ.1
  have hJerr : Hval/2 - J ≤ 4*τ := by
    have hh : J0 ≤ J := le_max_left _ _
    exact (sub_le_sub_left hh _).trans hJ0err
  have hx : radicand α Hval ℓ = e*(Hval/2) := by
    change Hval/(4*D) = (1/(2*D))*(Hval/2)
    field_simp [hd0.ne']
    ring_nf
  have hlow : analogueRadicand p bits zLower α γ ℓ = el*J := rfl
  have hHalf : Hval/2 ≤ 1 := by linarith only [hH.2]
  dsimp only
  rw [hx,hlow]
  refine ⟨?_, mul_le_mul hE.2.1 hJ.2 hJpos (by linarith [he.1]), ?_, ?_⟩
  · have hm := mul_le_mul heLow hJ.1 (by positivity : 0 ≤ 1/(4*(p : ℝ))) hE.1
    calc
      1/(8*(p : ℝ)) = (1/2)*(1/(4*(p : ℝ))) := by field_simp; norm_num
      _ ≤ _ := hm
  · have hm := mul_le_mul he.2 hHalf
      (hJpos.trans hJ.2) (by norm_num : (0 : ℝ) ≤ 2/3)
    linarith
  · calc
      _ = e*(Hval/2-J) + (e-el)*J := by ring
      _ ≤ (2/3)*(4*τ) + τ*1 := by
        have h1 := mul_le_mul he.2 hJerr (sub_nonneg.mpr hJ.2) (by norm_num : (0 : ℝ) ≤ 2/3)
        have h2 := mul_le_mul hE.2.2 (hJ.2.trans hHalf) hJpos hτ
        linarith
      _ ≤ _ := by linarith


theorem lowerRadicand_spec {p bits : ℕ} (hp : 4 ≤ p) (hb : 0 < bits)
    {α γ ℓ z Hval : ℝ} {zLower : ℚ}
    (hα : α ∈ Set.Icc (1/(p : ℝ)) (2/(p : ℝ)))
    (hγ : 0 ≤ γ) (hℓ : ℓ ∈ Set.Icc (0 : ℝ) (1/8))
    (hH : Hval ∈ Set.Icc (1/(p : ℝ)) 2) (hbase : Hval = α*((p : ℝ)*z)+γ)
    (hz : 0 ≤ (zLower : ℝ) ∧ (zLower : ℝ) ≤ z ∧ z-(zLower : ℝ) ≤ precision bits) :
    let x := radicand α Hval ℓ
    let low : ℝ := lowerRadicand p bits zLower α γ ℓ
    1/(8*(p : ℝ)) ≤ low ∧ low ≤ x ∧ x ≤ 1 ∧ x-low ≤ 4*precision bits := by
  dsimp only
  have he : (lowerRadicand p bits zLower α γ ℓ : ℝ) =
      analogueRadicand p bits zLower α γ ℓ := by
    unfold lowerRadicand analogueRadicand
    dsimp only
    push_cast
    rfl
  rw [he]
  obtain ⟨h1,h2,h3,h4⟩ := analogueRadicand_spec hp hb hα hγ hℓ hH hbase hz
  have hθ : 0 ≤ precision bits := by rw [precision_eq]; positivity
  exact ⟨h1,h2,h3,h4.trans (by linarith only [hθ])⟩

private def scaleCoefficients {p : ℕ} (L : Layout p) (eps θ : ℚ) (t : ℕ) : ℚ × ℚ :=
  CaptureEntry.coeff L eps (gain L eps θ) θ (SeedCounter.rounds p t)

/-- The integer pair for the digital root is read from this rational
lower bound rather than supplied as an unrelated caller premise. -/
noncomputable def radicandCode {p : ℕ} (L : Layout p) (eps θ : ℚ) (r : Request) (v : Vec p) : ℚ :=
  let bits := localBits p r.precisionBits
  let co := scaleCoefficients L eps θ r.precisionBits
  lowerRadicand p bits (normalizedLower L bits v) co.1 co.2 r.target

noncomputable def queryMagnitude {p : ℕ} (L : Layout p) (eps θ : ℚ) (r : Request) (v : Vec p) : ℚ :=
  let x := radicandCode L eps θ r v
  prepareMagnitude p r.precisionBits r.target x.num.toNat x.den

private theorem radicandCode_spec {p : ℕ} (L : Layout p) (eps θ : ℚ) (heps : 0 < eps)
    (r : Request) (v : Vec p) (hv : PrepareData.State (pl L) 6 v)
    (hr : (r.target : ℝ) ∈ Set.Ioc (0 : ℝ) (1/8)) :
    let c := scaleCoefficients L eps θ r.precisionBits
    let x := radicand c.1 (H L eps θ r.precisionBits v) r.target
    let q := radicandCode L eps θ r v
    1/(8*(p : ℝ)) ≤ (q : ℝ) ∧ (q : ℝ) ≤ x ∧
      x-(q : ℝ) ≤ 4*precision (localBits p r.precisionBits) := by
  dsimp only
  let t := r.precisionBits
  let c := scaleCoefficients L eps θ t
  let bits := localBits p t
  have hp : 4 ≤ p := by have := (nl L).base.reader.room; omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hbits : 0 < bits := by simp [bits,localBits]
  have hα := CaptureCoefficients.alpha L θ eps heps (SeedCounter.rounds p t)
  have hH : H L eps θ t v ∈ Set.Icc (1/(p : ℝ)) 2 := ⟨CaptureCoefficients.H_lower L θ eps heps (SeedCounter.rounds p t) v,
    H_upper L eps θ heps t v hv⟩
  have hK := CaptureCoefficients.fixed_coefficients L θ eps heps
  have hγq := CaptureCoefficients.gamma_nonnegative p eps (gain L eps θ) hK.1 hK.2.2.1 _
    (CaptureCoefficients.read_rows_nonnegative (SeedNorm.body L θ).length (SeedCounter.rounds p t))
  have hγ : (0 : ℝ) ≤ c.2 := by
    exact_mod_cast hγq
  have hbase : H L eps θ t v = (c.1 : ℝ)*((p : ℝ)*((4+WaitNorm.saved (rl L) v)/p)) + c.2 := by
    change (c.1 : ℝ)*(4+WaitNorm.saved (rl L) v)+c.2 = _
    field_simp [hp0.ne']
  have h := lowerRadicand_spec hp hbits hα hγ ⟨hr.1.le,hr.2⟩ hH hbase
    (normalizedLower_spec L bits v)
  exact ⟨h.1,h.2.1,h.2.2.2⟩

private theorem cast_pair {q : ℚ} (hq : (0 : ℝ) ≤ q) :
    (q.num.toNat : ℝ) / (q.den : ℝ) = (q : ℝ) := by
  have hq' : (0 : ℚ) ≤ q := by exact_mod_cast hq
  have hnum := Rat.num_nonneg.mpr hq'
  rw [Rat.cast_def]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg hnum

private theorem pc11_shadow {p : ℕ} (L : Layout p) (v : Vec p) (j : Fin 6) :
    PositivePrepCompile.pc11Vector L v (PrepareSlots.shadow (pl L) j) =
      v (PrepareSlots.shadow (pl L) j) := by
  have hsh : ∀ i : Fin (nl L).analogCount,
      PrepareSlots.shadow (pl L) j ≠ NoPELayout.analog (nl L) i :=
    fun i => NoPELayout.shadow_ne_analog (nl L) _ i
  unfold PositivePrepCompile.pc11Vector PositivePrepReadyEntry.suppliedPC11
  simp only [if_neg (show PrepareSlots.shadow (pl L) j ≠ ReadySlots.qprep (rl L) from hsh _), if_neg (show PrepareSlots.shadow (pl L) j ≠ seedprep L from hsh _), PrepareData.target_shadow, Fin.reduceEq, if_false]

/-- Numerics and the actual PC11 destination agree once the compiler's
positive copy reads the calculated magnitude from its input slot. -/
theorem prepare_record {p : ℕ} (L : Layout p) (eps θ : ℚ) (heps : 0 < eps)
    (r : Request) (v : Vec p) (hv : PrepareData.State (pl L) 6 v)
    (hr : (r.target : ℝ) ∈ Set.Ioc (0 : ℝ) (1/8))
    (written : v (PositivePrepCompile.magnitudeSource L) = (queryMagnitude L eps θ r v : ℝ)) :
    let q := radicandCode L eps θ r v
    let w := PositivePrepCompile.pc11Vector L v
    PrepRecord L eps θ r.precisionBits r.target q.num.toNat q.den w ∧
      H L eps θ r.precisionBits w ≤ 2 := by
  dsimp only
  let x := radicandCode L eps θ r v
  let t := r.precisionBits
  let w := PositivePrepCompile.pc11Vector L v
  have h := radicandCode_spec L eps θ heps r v hv hr
  have hp := (nl L).base.reader.room
  have hx0 : (0 : ℝ) ≤ x := (by positivity : 0 ≤ 1/(8*(p : ℝ))).trans h.1
  have hx := cast_pair hx0
  have hs : H L eps θ t w = H L eps θ t v := by
    unfold H CaptureCoefficients.H
    rw [saved_eq L (pc11_shadow L v)]
  have hstore : w (ReadySlots.qprep (rl L)) = (queryMagnitude L eps θ r v : ℝ) :=
    (PositivePrepReadyEntry.suppliedPC11_values L _ _ _).1.trans written
  refine ⟨⟨hr,x.den_pos,?_,?_,?_,hstore⟩, hs ▸ H_upper L eps θ heps t v hv⟩
  · change 1/(8*(p : ℝ)) ≤ (x.num.toNat : ℝ)/(x.den : ℝ)
    rw [hx]
    exact h.1
  · change (x.num.toNat : ℝ)/(x.den : ℝ) ≤
      radicand (scaleCoefficients L eps θ t).1 (H L eps θ t w) r.target
    rw [hx,hs]
    exact h.2.1
  · change radicand (scaleCoefficients L eps θ t).1 (H L eps θ t w) r.target -
      (x.num.toNat : ℝ)/(x.den : ℝ) ≤ 4*precision (localBits p t)
    rw [hx,hs]
    exact h.2.2


open PositivePrepCompile (network EqualHeads pc11Vector positiveFlag magnitudeSource seedSource)

private abbrev positiveNetwork {p : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps) :=
  network L eps (gain L eps θ) c θ heps

/-- Before PC6 the ordinary PREP phases, scales and both reader histories
are certified on the positive-query network itself. -/
private theorem before_pc6 {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (k : Fin 5) (hk : PrepareSlots.phase k ≠ 6)
    (s : FeedbackPrefix.State (positiveNetwork L eps c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) (PrepareSlots.phase k) v)
    (heads : EqualHeads L eps (gain L eps θ) c θ heps s)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hidden : s.hidden = a • pair v) :
    let w := PrepareSource.target (pl L) k v
    let after := Prefill.continueRun (positiveNetwork L eps c θ heps) s 1
    PrepareData.State (pl L) (PrepareSlots.successor k) w ∧
    EqualHeads L eps (gain L eps θ) c θ heps after ∧
    ∃ b, ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) b ∧ after.hidden = b • pair w := by
  dsimp only
  let K := gain L eps θ
  let ar := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v
  have hoff : v (pc L 6) = 0 := by
    rw [PrepareData.control_pc (pl L) _ _ hv.control, if_neg (Ne.symm hk)]
  have hc := PositivePrepCompile.commit_disabled L θ v hv.carrier (Or.inl hoff) hv.box
  have hrun : Groups.run (PositivePrepCompile.groups L θ) v = PrepareSource.target (pl L) k v := by
    calc
      _ = Groups.run (SeedCommit.groups L θ) v := by
        rw [PositivePrepCompile.groups, SeedBudget.decomposition, Groups.run_append, Groups.run_append,
          PrepareCommit.run_one, PrepareCommit.run_one, hc]
      _ = _ := SeedCompile.compiled_phase L θ v k hv
  have hscale : Groups.runScale eps K (PositivePrepCompile.groups L θ) ar v =
      SeedScale.passScale L eps K θ a v := by
    change _ = Groups.runScale eps K (SeedCommit.groups L θ) ar v
    rw [PositivePrepCompile.groups, SeedBudget.decomposition, ScaleBudget.scale_append,
      ScaleBudget.scale_append]
    simp only [Groups.runScale, nextScale]
    simp only [Groups.eval] at hc
    rw [hc]
  refine ⟨PrepareData.target_state (pl L) k v hv,PositivePrepCompile.pass_heads L eps K c θ heps s heads,
    SeedScale.passScale L eps K θ a v,
    SeedPassBudget.pass_invariant L θ eps heps v hv.box hv.initialized hv.carrier ha,?_⟩
  rw [SeedPassBudget.one_hidden,hidden]
  have h := ReaderScale.tail_pair (sl L) eps K c heps (SeedBudget.gain_pos L θ eps heps)
    (PositivePrepCompile.groups L θ) s.caches heads v hv.initialized (hv.idle 9 (by decide)) ha.1
  change _ = Groups.runScale eps K (PositivePrepCompile.groups L θ) ar v •
    pair (Groups.run (PositivePrepCompile.groups L θ) v) at h
  rwa [hscale,hrun] at h

/-- A caller that already supplies a lawful request at PC5 gets this
same-network SAVE step, with all six saved fields tied to that caller. -/
theorem save_step {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (positiveNetwork L eps c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) 5 v)
    (heads : EqualHeads L eps (gain L eps θ) c θ heps s)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hidden : s.hidden = a • pair v) :
    let w := PrepareSource.target (pl L) 1 v
    let after := Prefill.continueRun (positiveNetwork L eps c θ heps) s 1
    PrepareData.State (pl L) 6 w ∧
      EqualHeads L eps (gain L eps θ) c θ heps after ∧
      (∃ b, ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) b ∧ after.hidden = b • pair w) ∧
      (∀ i : Fin 6, w (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.caller (pl L) i)) ∧
      w (magnitudeSource L) = v (magnitudeSource L) ∧
      w (seedSource L) = v (seedSource L) ∧
      w (positiveFlag L) = v (positiveFlag L) := by
  dsimp only
  obtain ⟨hw,hnext,hphysical⟩ := before_pc6 L eps c θ heps 1 (by decide) s v hv heads ha hidden
  refine ⟨hw,hnext,hphysical,?_,?_,?_,?_⟩
  · intro i
    simp only [PrepareData.target_shadow, if_true]
  · simp [magnitudeSource,PrepareData.target_analog]
  · simp [seedSource,PrepareData.target_analog]
  · simp [positiveFlag,PrepareData.target_analog]


/-- The positive reader's native SAVE boundary. The same network is used
on either side of SAVE, so old entries are retained at their own layer,
head and time indices. -/
theorem native_save_pc6 {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (positiveNetwork L eps c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) 5 v)
    (heads : EqualHeads L eps (gain L eps θ) c θ heps s)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hidden : s.hidden = a • pair v) :
    let bs := positiveNetwork L eps c θ heps
    let w := PrepareSource.target (pl L) 1 v
    let after := Prefill.continueRun bs s 1
    PrepareData.State (pl L) 6 w ∧
      EqualHeads L eps (gain L eps θ) c θ heps after ∧
      (∃ b, ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) b ∧ after.hidden = b • pair w) ∧
      (∀ i : Fin 6, w (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.caller (pl L) i)) ∧
      ∀ (layer : Fin bs.length) (head : Fin 2) (i : Fin j),
        CausalNetwork.cacheAt bs after.caches layer head (i.castAdd 1) =
          CausalNetwork.cacheAt bs s.caches layer head i := by
  dsimp only
  obtain ⟨hw,hheads,hpair,hshadow,_,_,_⟩ := save_step L eps c θ heps s v hv heads ha hidden
  exact ⟨hw,hheads,hpair,hshadow,PositivePrepCompile.old_cache_frozen L eps (gain L eps θ) c θ heps s 1⟩


/-- The old ISSUE operation writes the fixed request word. SAVE copies
that word to the backup and leaves all three positive input slots alone. -/
theorem issue_saves_zero_request {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (positiveNetwork L eps c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) 9 v)
    (heads : EqualHeads L eps (gain L eps θ) c θ heps s)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hidden : s.hidden = a • pair v) :
    let issued := PrepareSource.target (pl L) 0 v
    let w := PrepareSource.target (pl L) 1 issued
    let after := Prefill.continueRun (positiveNetwork L eps c θ heps) s 2
    PrepareData.State (pl L) 6 w ∧
      EqualHeads L eps (gain L eps θ) c θ heps after ∧
      (∃ b, ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) b ∧ after.hidden = b • pair w) ∧
      w (PrepareSlots.shadow (pl L) 2) = Stack.encode PrepareSlots.requestWord ∧
      w (magnitudeSource L) = v (magnitudeSource L) ∧
      w (seedSource L) = v (seedSource L) ∧
      w (positiveFlag L) = v (positiveFlag L) := by
  dsimp only
  let issued := PrepareSource.target (pl L) 0 v
  let s₁ := Prefill.continueRun (positiveNetwork L eps c θ heps) s 1
  obtain ⟨hu,h₁,b,hb,he⟩ := before_pc6 L eps c θ heps 0 (by decide) s v hv heads ha hidden
  obtain ⟨hw,h₂,hphysical⟩ := before_pc6 L eps c θ heps 1 (by decide) s₁ issued hu h₁ hb he
  refine ⟨hw,h₂,hphysical,?_,?_,?_,?_⟩
  · rw [PrepareData.target_shadow, if_pos rfl]
    change issued (NoPELayout.dreq (nl L)) = _
    unfold issued NoPELayout.dreq
    rw [PrepareData.target_digital]
    simp only [and_self, if_true, hv.carrier, mul_one,PrepareSlots.requestCode_cast]
  · simp [magnitudeSource,PrepareData.target_analog]
  · simp [seedSource,PrepareData.target_analog]
  · simp [positiveFlag,PrepareData.target_analog]

/-- In particular, ISSUE and SAVE cannot turn an unarmed zero entry
into the positive branch of the fixed network. -/
theorem issue_cannot_arm {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (positiveNetwork L eps c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) 9 v)
    (heads : EqualHeads L eps (gain L eps θ) c θ heps s)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hidden : s.hidden = a • pair v) (unarmed : v (positiveFlag L) = 0) :
    let issued := PrepareSource.target (pl L) 0 v
    let w := PrepareSource.target (pl L) 1 issued
    w (positiveFlag L) ≠ 1 := by
  intro issued w
  have h := issue_saves_zero_request L eps c θ heps s v hv heads ha hidden
  have hflag : w (positiveFlag L) = v (positiveFlag L) := h.2.2.2.2.2.2
  rw [hflag,unarmed]
  norm_num


/-- The checked suffix accepts a record from any certified root-input conversion. -/
theorem capture_after_checked_record {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (r : Request) (A B : ℕ) (s : FeedbackPrefix.State (positiveNetwork L eps c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) 6 v)
    (hr : (r.target : ℝ) ∈ Set.Ioc (0 : ℝ) (1/8))
    (enabled : v (positiveFlag L) = 1)
    (rec : PrepRecord L eps θ r.precisionBits r.target A B (pc11Vector L v))
    (hH : H L eps θ r.precisionBits (pc11Vector L v) ≤ 2)
    (seeded : v (seedSource L) = precision r.precisionBits)
    (heads : EqualHeads L eps (gain L eps θ) c θ heps s)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hidden : s.hidden = a • pair v) :
    let K := gain L eps θ
    let bs := positiveNetwork L eps c θ heps
    let t := r.precisionBits
    let m := SeedCounter.rounds p t
    let after := Prefill.continueRun bs s 1
    let ready := Prefill.continueRun bs after (PositivePrepReadyEntry.feedbackSteps p)
    let atRead := Prefill.continueRun bs ready (1+(m+1))
    let x := PositivePrepCompile.readInput L eps K c θ heps atRead
    (PositivePrepReadyEntry.readyVector L (pc11Vector L v)) (seedprep L) = WaitClock.seed m ∧
    (0 < x (EosRead.pos (nl L).base.reader 9) ∧
      x (EosRead.pos (nl L).base.reader 8) ∈ Set.Ico (-(r.target : ℝ)) 0 ∧
      |x (EosRead.pos (nl L).base.reader 8) + (r.target : ℝ)| < precision t) ∧
    PositivePrepCompile.observed L eps K c θ heps atRead =
      CaptureObservation.observed L eps K c θ heps
        (Prefill.continueRun (SeedNetwork.network L eps K c θ heps)
          (PositivePrepCompile.seedView L eps K c θ heps ready) (1+(m+1))) := by
  dsimp only
  let K := gain L eps θ
  let t := r.precisionBits
  let m := SeedCounter.rounds p t
  let w := pc11Vector L v
  have hp : 4 ≤ p := by have := (nl L).base.reader.room; omega
  have hα := CaptureCoefficients.alpha L θ eps heps m
  have hα0 : (0 : ℝ) ≤ (scaleCoefficients L eps θ t).1 := (by positivity : 0 ≤ 1/(p : ℝ)).trans hα.1
  have hpH : H L eps θ t w ∈ Set.Icc (1/(p : ℝ)) 2 :=
    ⟨CaptureCoefficients.H_lower L θ eps heps m w,hH⟩
  have hm := prepareMagnitude_spec hp t hr
    (show ((scaleCoefficients L eps θ t).1 : ℝ) ∈ Set.Icc 0 (2/(p : ℝ)) from ⟨hα0,hα.2⟩)
    hpH A (B := B) rec.denominator rec.lower rec.under rec.error
  have hq : 0 ≤ v (magnitudeSource L) := by
    have hw := (PositivePrepReadyEntry.suppliedPC11_values L
      (PrepareSource.target (pl L) 2 v) (v (magnitudeSource L)) (v (seedSource L))).1
    exact hm.1.1.le.trans (hw.symm.trans rec.stored).ge
  obtain ⟨hready,hrec⟩ := PositivePrepCompile.pc6_to_ready L eps c θ heps s v hv enabled hq
    t r.target A B seeded rec hH heads ha hidden
  have hread := PositivePrepCompile.ready_capture L eps c θ heps t r.target A B _ _ hready hrec
  exact ⟨hready.prepared.seed,hread⟩


/-- This is the physical suffix after the arithmetic results are loaded
into the three specified input slots. H and the root record are proved here
from the same backup and request; they are not supplied by the caller. -/
theorem capture_after_prepared_slots {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (r : Request) (s : FeedbackPrefix.State (positiveNetwork L eps c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) 6 v)
    (hr : (r.target : ℝ) ∈ Set.Ioc (0 : ℝ) (1/8))
    (enabled : v (positiveFlag L) = 1)
    (written : v (magnitudeSource L) = (queryMagnitude L eps θ r v : ℝ))
    (seeded : v (seedSource L) = precision r.precisionBits)
    (heads : EqualHeads L eps (gain L eps θ) c θ heps s)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hidden : s.hidden = a • pair v) :
    let K := gain L eps θ
    let bs := positiveNetwork L eps c θ heps
    let t := r.precisionBits
    let m := SeedCounter.rounds p t
    let after := Prefill.continueRun bs s 1
    let ready := Prefill.continueRun bs after (PositivePrepReadyEntry.feedbackSteps p)
    let atRead := Prefill.continueRun bs ready (1+(m+1))
    let x := PositivePrepCompile.readInput L eps K c θ heps atRead
    (PositivePrepReadyEntry.readyVector L (pc11Vector L v)) (seedprep L) = WaitClock.seed m ∧
    (0 < x (EosRead.pos (nl L).base.reader 9) ∧
      x (EosRead.pos (nl L).base.reader 8) ∈ Set.Ico (-(r.target : ℝ)) 0 ∧
      |x (EosRead.pos (nl L).base.reader 8) + (r.target : ℝ)| < precision t) ∧
    PositivePrepCompile.observed L eps K c θ heps atRead =
      CaptureObservation.observed L eps K c θ heps
        (Prefill.continueRun (SeedNetwork.network L eps K c θ heps)
          (PositivePrepCompile.seedView L eps K c θ heps ready) (1+(m+1))) := by
  obtain ⟨rec,hH⟩ := prepare_record L eps θ heps r v hv hr written
  exact capture_after_checked_record L eps c θ heps r _ _ s v hv hr enabled rec hH seeded heads ha hidden

open FiniteCircuit F4SquareProductGates

/-- D.8 corrects the upper interpolant in Z using the actual returned scale a_s. -/
def squareLowerReturn {p : ℕ} (L : SquareLayout p) : Groups.Group p 4 where
  A i := if i = L 2 then 0 else basis i
  C j := if j = 0 then basis (L 2) - (1 / 4 : ℚ) • basis (L 3) else 0
  D i := if i = L 2 then basis 0 else 0

theorem squareLowerReturn_eval {p : ℕ} (L : SquareLayout p) (v : Vec p) (i : Fin p) :
    Groups.eval (squareLowerReturn L) v i =
      if i = L 2 then relu (v (L 2) - v (L 3) / 4) else v i := by
  change dot ((squareLowerReturn L).A i) v +
    dot ((squareLowerReturn L).D i) (fun j => relu (dot ((squareLowerReturn L).C j) v)) = _
  by_cases hz : i = L 2 <;> simp [squareLowerReturn, hz, div_eq_mul_inv, mul_comm]

noncomputable def lowerSquareGroups {p : ℕ} (L : SquareLayout p) (k : ℕ) :
    List (Groups.Group p 4) := squareGroups L k ++ [squareLowerReturn L]

theorem lowerSquareGroups_output {p : ℕ} (L : SquareLayout p) (k : ℕ) (v : Vec p)
    (hc : v (L 0) = 1) (hx : v (L 1) ∈ Set.Icc (0 : ℝ) 1) :
    Groups.run (lowerSquareGroups L k) v (L 2) =
      relu ((squareTrace (v (L 1)) k).f - (1 / 4 : ℝ)^k / 4) := by
  obtain ⟨hf, ha, _⟩ := square_run_spec L k v hc hx.1 hx.2
  simp only [lowerSquareGroups, Groups.run_append, Groups.run, squareLowerReturn_eval,
    ↓reduceIte, hf, ha]

/-- The returned analogue square stays below the true square, with D.8's one-sided error. -/
theorem lowerSquareGroups_spec {p : ℕ} (L : SquareLayout p) (k : ℕ) (v : Vec p)
    (hc : v (L 0) = 1) (hx : v (L 1) ∈ Set.Icc (0 : ℝ) 1) :
    let y := Groups.run (lowerSquareGroups L k) v (L 2)
    let x := v (L 1)
    0 ≤ y ∧ y ≤ x^2 ∧ x^2 - y ≤ (1 / 4 : ℝ)^k / 4 := by
  dsimp only
  rw [lowerSquareGroups_output L k v hc hx]
  obtain ⟨_, _, _, _, _, hlo, hhi⟩ := squareTrace_spec (v (L 1)) k hx.1 hx.2
  unfold relu
  constructor
  · exact le_max_right _ _
  constructor
  · apply max_le
    · linarith
    · exact sq_nonneg _
  · linarith [le_max_left ((squareTrace (v (L 1)) k).f - (1/4 : ℝ)^k/4) 0]

theorem lowerSquareGroups_keeps {p : ℕ} (L : SquareLayout p) (k : ℕ) (v : Vec p) (i : Fin p)
    (hz : i ≠ L 2) (ha : i ≠ L 3) (hh : i ≠ L 4) (hf : i ≠ L 5) :
    Groups.run (lowerSquareGroups L k) v i = v i := by
  simp only [lowerSquareGroups, Groups.run_append, Groups.run, squareLowerReturn_eval, if_neg hz]
  exact square_run_keeps L k v i hz ha hh hf

/-- Both normalizations of every group preserve one positive common carrier. -/
theorem lowerSquareGroups_physical {p : ℕ} (L : SquareLayout p) (k : ℕ) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) {a : ℝ} (ha : 0 < a) (v : Vec p) :
    ∃ b : ℝ, 0 < b ∧ Groups.runBlocks eps K (lowerSquareGroups L k) (a • pair v) =
      b • pair (Groups.run (lowerSquareGroups L k) v) := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le (L 0).val) (L 0).isLt
  exact ⟨_, Groups.runScale_pos eps K heps hK _ ha v,
    Groups.runBlocks_pair hp eps K heps hK _ ha v⟩

theorem lowerSquareGroups_zero_rounds {p : ℕ} (L : SquareLayout p) (v : Vec p)
    (hc : v (L 0) = 1) (hx : v (L 1) ∈ Set.Icc (0 : ℝ) 1) :
    Groups.run (lowerSquareGroups L 0) v (L 2) = relu (v (L 1) - 1/4) := by
  simpa [squareTrace, squareInit] using lowerSquareGroups_output L 0 v hc hx

theorem lowerSquareGroups_at_zero {p : ℕ} (L : SquareLayout p) (k : ℕ) (v : Vec p)
    (hc : v (L 0) = 1) (hx : v (L 1) = 0) :
    Groups.run (lowerSquareGroups L k) v (L 2) = 0 := by
  obtain ⟨h0, h1, _⟩ := lowerSquareGroups_spec L k v hc (by rw [hx]; exact ⟨le_rfl, zero_le_one⟩)
  rw [hx] at h1
  exact le_antisymm (by simpa using h1) h0

theorem lowerSquareGroups_at_one {p : ℕ} (L : SquareLayout p) (k : ℕ) (v : Vec p)
    (hc : v (L 0) = 1) (hx : v (L 1) = 1) :
    Groups.run (lowerSquareGroups L k) v (L 2) = 1 - (1/4 : ℝ)^k / 4 := by
  have hunit : v (L 1) ∈ Set.Icc (0 : ℝ) 1 := by rw [hx]; exact ⟨zero_le_one, le_rfl⟩
  rw [lowerSquareGroups_output L k v hc hunit, hx]
  obtain ⟨_, _, _, _, hu, hl, _⟩ := squareTrace_spec 1 k zero_le_one le_rfl
  have hone : (squareTrace 1 k).f = 1 := by norm_num at hl; linarith
  rw [hone, relu_of_nonneg]
  have hpow : (1/4 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- Work slots for E.4, disjoint from the six registers written by SAVE. -/
structure SavedNormLayout {p : ℕ} (L : Layout p) where
  square : SquareLayout p
  accumulator : Fin p
  carrier : square 0 = reg L 0
  outsideSquare : ∀ j, accumulator ≠ square j
  squareFrame : ∀ j i, square j ≠ PrepareSlots.shadow (pl L) i
  accumulatorFrame : ∀ i, accumulator ≠ PrepareSlots.shadow (pl L) i

private def normWork {p : ℕ} (L : Layout p) (i : Fin 6) : Fin p :=
  NoPELayout.analog (nl L) ⟨31+i.val,by have := (nl L).analog_ge; omega⟩

private theorem normWork_injective {p : ℕ} (L : Layout p) : Function.Injective (normWork L) := by
  intro i j h
  apply Fin.ext
  have hval := congrArg Fin.val h
  change NoPELayout.analogStart (nl L)+ (31+i.val) =
    NoPELayout.analogStart (nl L)+ (31+j.val) at hval
  omega

private theorem carrier_before_shadow {p : ℕ} (L : Layout p) :
    (reg L 0).val < NoPELayout.shadowStart (nl L) := by
  have h := ReadySlots.bounds (rl L)
  have h₁ : 24 ≤ (Initialization.boot (nl L).base).val := h.1
  have h₂ : (Initialization.boot (nl L).base).val + (nl L).base.controls = NoPELayout.digitalStart (nl L) := h.2.1
  have h₃ : NoPELayout.digitalStart (nl L) ≤ NoPELayout.shadowStart (nl L) := h.2.2.1
  change 0 < NoPELayout.shadowStart (nl L)
  omega

private theorem normWork_ne_carrier {p : ℕ} (L : Layout p) (i : Fin 6) :
    normWork L i ≠ reg L 0 := by
  intro he
  have h := congrArg Fin.val he
  have h₀ := carrier_before_shadow L
  change NoPELayout.analogStart (nl L)+ (31+i.val) = (reg L 0).val at h
  unfold NoPELayout.analogStart at h
  omega

/-- The existing zero register supplies the carrier. Analogue offsets
31 through 36 are available for this E.4 work bank. -/
def savedNormLayout {p : ℕ} (L : Layout p) : SavedNormLayout L where
  square :=
    ⟨fun i => if i = 0 then reg L 0 else normWork L i, by
      intro i j h
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · exact hi.trans hj.symm
      · simp only [hi,hj,if_true,if_false] at h
        exact (normWork_ne_carrier L j h.symm).elim
      · simp only [hi,hj,if_true,if_false] at h
        exact (normWork_ne_carrier L i h).elim
      · simp only [hi,hj,if_false] at h
        exact normWork_injective L h⟩
  accumulator := normWork L 0
  carrier := rfl
  outsideSquare := by
    intro j
    change normWork L 0 ≠ (if j = 0 then reg L 0 else normWork L j)
    by_cases h : j = 0
    · simp only [h,if_true]
      exact normWork_ne_carrier L 0
    · simp only [h,if_false]
      exact fun hEq => h ((normWork_injective L hEq).symm)
  squareFrame := by
    intro j i
    change (if j = 0 then reg L 0 else normWork L j) ≠ PrepareSlots.shadow (pl L) i
    by_cases hj : j = 0
    · simp only [hj,if_true]
      intro he
      have h := congrArg Fin.val he
      have h₀ := carrier_before_shadow L
      change (reg L 0).val = NoPELayout.shadowStart (nl L) + i.val at h
      omega
    · simp only [hj,if_false]
      exact (NoPELayout.shadow_ne_analog _ _ _).symm
  accumulatorFrame := fun _ => (NoPELayout.shadow_ne_analog _ _ _).symm


private def absoluteCopy {p : ℕ} (dst src : Fin p) : Groups.Group p 4 where
  A i := if i = dst then 0 else basis i
  C j := if j = 0 then basis src else if j = 1 then -basis src else 0
  D i := if i = dst then basis 0 + basis 1 else 0

private theorem absoluteCopy_eval {p : ℕ} (dst src : Fin p) (v : Vec p) (i : Fin p) :
    Groups.eval (absoluteCopy dst src) v i = if i = dst then |v src| else v i := by
  change dot ((absoluteCopy dst src).A i) v +
      dot ((absoluteCopy dst src).D i) (fun j => relu (dot ((absoluteCopy dst src).C j) v)) = _
  by_cases h : i = dst
  · simp only [absoluteCopy, h, if_true, dot_zero, dot_add, dot_basis, Fin.reduceEq,
      if_false, dot_neg, zero_add]
    by_cases hx : 0 ≤ v src
    · rw [abs_of_nonneg hx, relu_of_nonneg hx, relu_of_nonpos (neg_nonpos.mpr hx), add_zero]
    · have hneg : v src ≤ 0 := le_of_not_ge hx
      rw [abs_of_nonpos hneg, relu_of_nonpos hneg, relu_of_nonneg (neg_nonneg.mpr hneg), zero_add]
  · simp [absoluteCopy, h]

private noncomputable def normTermGroups {p : ℕ} {L : Layout p}
    (F : SavedNormLayout L) (k : ℕ) (j : Fin 6) : List (Groups.Group p 4) :=
  [absoluteCopy (F.square 1) (PrepareSlots.shadow (pl L) j)] ++ lowerSquareGroups F.square k ++
    [writeGroup F.accumulator (basis F.accumulator + (1 / (p : ℚ)) • basis (F.square 2))]

private noncomputable def lowerSquareValue (k : ℕ) (y : ℝ) : ℝ :=
  relu ((squareTrace |y| k).f - (1 / 4 : ℝ)^k / 4)

private theorem lowerSquareValue_bounds (k : ℕ) {y : ℝ} (hy : |y| ≤ 1) :
    0 ≤ lowerSquareValue k y ∧ lowerSquareValue k y ≤ y^2 ∧
      y^2 - lowerSquareValue k y ≤ (1 / 4 : ℝ)^k / 4 := by
  obtain ⟨_,_,_,_,_,hlo,hhi⟩ := squareTrace_spec |y| k (abs_nonneg _) hy
  rw [sq_abs] at hlo hhi
  unfold lowerSquareValue relu
  exact ⟨le_max_right _ _, max_le (by linarith) (sq_nonneg _),
    by linarith [le_max_left ((squareTrace |y| k).f - (1/4 : ℝ)^k/4) 0]⟩

private theorem normTerm {p : ℕ} {L : Layout p} (F : SavedNormLayout L) (k : ℕ) (j : Fin 6)
    (v : Vec p) (hc : v (F.square 0) = 1) (hj : |v (PrepareSlots.shadow (pl L) j)| ≤ 1) :
    let w := Groups.run (normTermGroups F k j) v
    w F.accumulator = v F.accumulator + lowerSquareValue k (v (PrepareSlots.shadow (pl L) j)) / p ∧
      w (F.square 0) = 1 ∧
      ∀ i : Fin 6, w (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.shadow (pl L) i) := by
  dsimp only
  let sq := F.square
  let source := PrepareSlots.shadow (pl L) j
  let x := Groups.eval (absoluteCopy (sq 1) source) v
  let u := Groups.run (lowerSquareGroups sq k) x
  let A := F.accumulator
  have hx (i : Fin p) (hi : i ≠ sq 1) : x i = v i := by
    rw [show x i = _ from absoluteCopy_eval (sq 1) source v i, if_neg hi]
  have hcarrier : x (sq 0) = 1 := (hx _ (sq.injective.ne (by decide))).trans hc
  have hxval : x (sq 1) = |v source| := by
    exact (absoluteCopy_eval (sq 1) source v (sq 1)).trans (if_pos rfl)
  have hinput : x (sq 1) ∈ Set.Icc (0 : ℝ) 1 := by rw [hxval]; exact ⟨abs_nonneg _, hj⟩
  have houtput : u (sq 2) = lowerSquareValue k (v source) := by
    change Groups.run (lowerSquareGroups sq k) x (sq 2) = _
    rw [lowerSquareGroups_output sq k x hcarrier hinput, hxval]
    rfl
  have hacc : u A = v A :=
    (lowerSquareGroups_keeps sq k x A (F.outsideSquare 2) (F.outsideSquare 3)
      (F.outsideSquare 4) (F.outsideSquare 5)).trans (hx _ (F.outsideSquare 1))
  have hu0 : u (sq 0) = 1 :=
    (lowerSquareGroups_keeps sq k x _ (sq.injective.ne (by decide)) (sq.injective.ne (by decide))
      (sq.injective.ne (by decide)) (sq.injective.ne (by decide))).trans hcarrier
  have hu (i : Fin 6) : u (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.shadow (pl L) i) :=
    (lowerSquareGroups_keeps sq k x _ (F.squareFrame 2 i).symm (F.squareFrame 3 i).symm
      (F.squareFrame 4 i).symm (F.squareFrame 5 i).symm).trans (hx _ (F.squareFrame 1 i).symm)
  unfold normTermGroups
  simp only [Groups.run_append, Groups.run, writeGroup_eval, if_true]
  change dot (basis A + (1 / (p : ℚ)) • basis (sq 2)) u = _ ∧
    (if sq 0 = A then dot _ u else u (sq 0)) = 1 ∧
    ∀ i : Fin 6, (if PrepareSlots.shadow (pl L) i = A then dot _ u else u (PrepareSlots.shadow (pl L) i)) = _
  refine ⟨?_,?_,?_⟩
  · simp only [dot_add, dot_basis, dot_smul, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, hacc, houtput]
    ring
  · rw [if_neg (F.outsideSquare 0).symm,hu0]
  · intro i
    rw [if_neg (F.accumulatorFrame i).symm,hu i]

private noncomputable def normSumGroups {p : ℕ} {L : Layout p}
    (F : SavedNormLayout L) (k : ℕ) : List (Fin 6) → List (Groups.Group p 4)
  | [] => []
  | j :: js => normTermGroups F k j ++ normSumGroups F k js

private theorem normSum {p : ℕ} {L : Layout p} (F : SavedNormLayout L)
    (k : ℕ) (js : List (Fin 6)) (v : Vec p) (hc : v (F.square 0) = 1)
    (hbox : ∀ i, |v (PrepareSlots.shadow (pl L) i)| ≤ 1) :
    let w := Groups.run (normSumGroups F k js) v
    w F.accumulator =
      v F.accumulator + (js.map (fun j => lowerSquareValue k (v (PrepareSlots.shadow (pl L) j)))).sum / p ∧
      w (F.square 0) = 1 ∧
      ∀ i : Fin 6, w (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.shadow (pl L) i) := by
  induction js generalizing v with
  | nil => simp [normSumGroups, Groups.run, hc]
  | cons j js ih =>
    let u := Groups.run (normTermGroups F k j) v
    obtain ⟨ha,hcarry,hs⟩ := normTerm F k j v hc (hbox j)
    change u F.accumulator = _ at ha
    change ∀ i : Fin 6, u (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.shadow (pl L) i) at hs
    have hbox' (i : Fin 6) : |u (PrepareSlots.shadow (pl L) i)| ≤ 1 := by rw [hs i]; exact hbox i
    obtain ⟨hb,hc',hs'⟩ := ih u hcarry hbox'
    have hmap : (js.map (fun i => lowerSquareValue k (u (PrepareSlots.shadow (pl L) i)))) =
        js.map (fun i => lowerSquareValue k (v (PrepareSlots.shadow (pl L) i))) := by
      congr 1
      funext i
      rw [hs i]
    simp only [normSumGroups, Groups.run_append, List.map_cons, List.sum_cons]
    refine ⟨?_,hc',fun i => (hs' i).trans (hs i)⟩
    rw [hb,hmap,ha,add_div]
    ring

/-- This finite gate sequence for E.4 begins with the actual six saved fields.
The arithmetic scratch is overwritten while the backup stays read-only. -/
noncomputable def savedNormGroups {p : ℕ} {L : Layout p} (F : SavedNormLayout L) (k : ℕ) :
    List (Groups.Group p 4) :=
  [writeGroup F.accumulator ((4/(p : ℚ)) • basis (F.square 0))] ++
    normSumGroups F k (List.ofFn (fun i : Fin 6 => i))

theorem savedNormGroup_formula {p : ℕ} {L : Layout p} (F : SavedNormLayout L)
    (k : ℕ) (v : Vec p) (hc : v (reg L 0) = 1)
    (hbox : ∀ i, |v (PrepareSlots.shadow (pl L) i)| ≤ 1) :
    let w := Groups.run (savedNormGroups F k) v
    w F.accumulator = (4+∑ i, lowerSquareValue k (v (PrepareSlots.shadow (pl L) i)))/p ∧
      w (reg L 0) = 1 ∧
      ∀ i : Fin 6, w (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.shadow (pl L) i) := by
  let u := Groups.eval (writeGroup F.accumulator ((4/(p : ℚ)) • basis (F.square 0))) v
  have hi (i : Fin p) (h : i ≠ F.accumulator) : u i = v i := by
    simp [u,writeGroup_eval,h]
  have hu0 : u (F.square 0) = 1 := (hi _ (F.outsideSquare 0).symm).trans (by rwa [F.carrier])
  have hu (i : Fin 6) : u (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.shadow (pl L) i) :=
    hi _ (F.accumulatorFrame i).symm
  have huA : u F.accumulator = 4/(p : ℝ) := by
    simp [u,writeGroup_eval,F.carrier,hc]
  have hbox' (i : Fin 6) : |u (PrepareSlots.shadow (pl L) i)| ≤ 1 := by rw [hu]; exact hbox i
  obtain ⟨ha,hc',hs⟩ := normSum F k (List.ofFn (fun i : Fin 6 => i)) u hu0 hbox'
  simp only [savedNormGroups, Groups.run_append, Groups.run]
  refine ⟨?_, F.carrier ▸ hc', fun i => (hs i).trans (hu i)⟩
  rw [ha,huA,List.map_ofFn,List.sum_ofFn,add_div]
  apply congrArg (fun x : ℝ => 4 / ↑p + x / ↑p)
  exact Finset.sum_congr rfl (fun i _ => by simp only [Function.comp_apply,hu i])

private theorem shadow_exists {p : ℕ} (L : Layout p) (i : Fin p) (hi : ReadySlots.Shadow (rl L) i) :
    ∃ j : Fin 6, PrepareSlots.shadow (pl L) j = i := by
  change NoPELayout.shadowStart (nl L) ≤ i.val ∧ i.val < NoPELayout.analogStart (nl L) at hi
  rw [NoPELayout.analogStart,(pl L).shadows] at hi
  refine ⟨⟨i.val - NoPELayout.shadowStart (nl L),by omega⟩,?_⟩
  apply Fin.ext
  change NoPELayout.shadowStart (nl L) + (i.val - NoPELayout.shadowStart (nl L)) = i.val
  omega

private theorem saved_as_sum {p : ℕ} (L : Layout p) (v : Vec p) :
    WaitNorm.saved (rl L) v = ∑ i : Fin 6, v (PrepareSlots.shadow (pl L) i)^2 := by
  unfold WaitNorm.saved
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun i _ => PrepareSlots.shadow (pl L) i)
  · intro i _
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using PrepareData.shadow_mem (pl L) i
  · intro i _ j _ hij
    apply Fin.ext
    have h := congrArg Fin.val hij
    change NoPELayout.shadowStart (nl L) + i.val = NoPELayout.shadowStart (nl L) + j.val at h
    omega
  · intro i hi
    obtain ⟨j,hj⟩ := shadow_exists L i (Finset.mem_filter.mp hi).2
    exact ⟨j,Finset.mem_univ _,hj⟩
  · intro _ _
    rfl

theorem savedNorm_physical {p : ℕ} {L : Layout p} (F : SavedNormLayout L)
    (k : ℕ) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    {a : ℝ} (ha : 0 < a) (v : Vec p) (hc : v (reg L 0) = 1)
    (hbox : ∀ i, |v (PrepareSlots.shadow (pl L) i)| ≤ 1) :
    let w := Groups.run (savedNormGroups F k) v
    let z := (4+WaitNorm.saved (rl L) v)/(p : ℝ)
    (∃ b : ℝ, 0 < b ∧ Groups.runBlocks eps K (savedNormGroups F k) (a • pair v) = b • pair w) ∧
    0 ≤ w F.accumulator ∧ w F.accumulator ≤ z ∧ z ≤ 1 ∧
    z-w F.accumulator ≤ (1/4 : ℝ)^k/4 ∧
    w (reg L 0) = 1 ∧
    ∀ i : Fin 6, w (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.shadow (pl L) i) := by
  dsimp only
  have hp17 : 17 ≤ p := (nl L).base.reader.room
  have hp : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hp6 : (6 : ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  have hp10 : (10 : ℝ) ≤ p := by exact_mod_cast (show 10 ≤ p by omega)
  obtain ⟨h,hc',hs⟩ := savedNormGroup_formula F k v hc hbox
  let y (i : Fin 6) := v (PrepareSlots.shadow (pl L) i)
  let f (i : Fin 6) := lowerSquareValue k (y i)
  change Groups.run (savedNormGroups F k) v F.accumulator = (4+∑ i, f i)/p at h
  have hf (i : Fin 6) := lowerSquareValue_bounds k (hbox i)
  have hsum : 0 ≤ ∑ i, f i := Finset.sum_nonneg (fun i _ => (hf i).1)
  have hbelow : (∑ i, f i) ≤ ∑ i, (y i)^2 := Finset.sum_le_sum (fun i _ => (hf i).2.1)
  have hn : (∑ i, (y i)^2) ≤ 6 := by
    calc
      _ ≤ ∑ _i : Fin 6, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
        have hbox' : |y i| ≤ 1 := hbox i
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg (y i)) hbox' 2)
      _ = _ := by simp
  let err := (1/4 : ℝ)^k/4
  have hδ : (∑ i, (y i)^2) - (∑ i, f i) ≤ (p : ℝ)*err := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _i : Fin 6, err := Finset.sum_le_sum (fun i _ => (hf i).2.2)
      _ = (6 : ℝ)*err := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hp6 (by dsimp [err]; positivity)
  refine ⟨⟨_,Groups.runScale_pos eps K heps hK _ ha v,Groups.runBlocks_pair hp eps K heps hK _ ha v⟩,?_⟩
  rw [h,saved_as_sum]
  change 0 ≤ (4 + ∑ i, f i) / (p : ℝ) ∧
    (4 + ∑ i, f i) / (p : ℝ) ≤ (4 + ∑ i, y i ^ 2) / (p : ℝ) ∧
    (4 + ∑ i, y i ^ 2) / (p : ℝ) ≤ 1 ∧
    (4+∑ i, y i^2)/(p : ℝ)-(4+∑ i, f i)/(p : ℝ) ≤ err ∧ _ ∧ _
  refine ⟨div_nonneg (by linarith) hpR.le,div_le_div_of_nonneg_right (by linarith) hpR.le,
    (div_le_iff₀ hpR).2 (by linarith),?_,hc',hs⟩
  rw [← sub_div]
  apply (div_le_iff₀ hpR).2
  linarith


/-- One E.5 group applies the three truncated coefficients to the
already computed lower norm. The carrier supplies the constant terms. -/
def radicandGroup {p : ℕ} (dst norm carrier : Fin p) (a b e : ℚ) : Groups.Group p 4 where
  A i := if i = dst then (e * (1/(4*(p : ℚ)))) • basis carrier else basis i
  C j := if j = 0 then a • basis norm + (b-1/(4*(p : ℚ))) • basis carrier else 0
  D i := if i = dst then e • basis 0 else 0

theorem radicandGroup_eval {p : ℕ} (dst norm carrier : Fin p) (a b e : ℚ)
    (v : Vec p) (hc : v carrier = 1) (i : Fin p) :
    Groups.eval (radicandGroup dst norm carrier a b e) v i =
      if i = dst then (e : ℝ)*max ((a : ℝ)*v norm+(b : ℝ)) (1/(4*(p : ℝ))) else v i := by
  change dot ((radicandGroup dst norm carrier a b e).A i) v +
    dot ((radicandGroup dst norm carrier a b e).D i)
      (fun j => relu (dot ((radicandGroup dst norm carrier a b e).C j) v)) = _
  by_cases hi : i = dst
  · simp only [radicandGroup, hi, if_true, dot_smul, dot_basis, dot_add, hc, mul_one]
    push_cast
    rw [show (a : ℝ)*v norm+(b - 1/(4*(p : ℝ))) =
      (a : ℝ)*v norm + b - 1/(4*(p : ℝ)) by ring]
    unfold relu
    by_cases h : (a : ℝ)*v norm + b ≤ 1/(4*(p : ℝ))
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
      ring
    · have hl := le_of_not_ge h
      rw [max_eq_left hl, max_eq_left (sub_nonneg.mpr hl)]
      ring
  · simp [radicandGroup,hi]

private def truncateRational (bits : ℕ) (x : ℚ) : ℚ :=
  (⌊(2 : ℚ)^bits * x⌋ : ℤ) / (2 : ℚ)^bits

private theorem truncateRational_eq (bits : ℕ) (x : ℚ) :
    truncateRational bits x = lowerCode bits (x : ℝ) := by
  unfold truncateRational lowerCode
  have hs : (2 : ℝ)^bits * (x : ℝ) = (((2 : ℚ)^bits*x : ℚ) : ℝ) := by push_cast; rfl
  rw [hs,Rat.floor_cast]

/-- A configured E.4–E.5 gate sequence. Coefficients are determined by
the decoded request and the fixed reader parameters. The result stays
in one analogue slot for the subsequent square-root routine. -/
noncomputable def savedRadicandGroups {p : ℕ} {L : Layout p} (F : SavedNormLayout L)
    (dst : Fin p) (eps θ : ℚ) (r : Request) : List (Groups.Group p 4) :=
  let t := r.precisionBits
  let bits := localBits p t
  let co := scaleCoefficients L eps θ t
  let a := truncateRational bits ((p : ℚ)*co.1/2)
  let b := truncateRational bits (co.2/2)
  let e := truncateRational bits (1/(2*(1-co.1*r.target^2)))
  savedNormGroups F (squarePrecision bits) ++ [radicandGroup dst F.accumulator (reg L 0) a b e]

/-- E.4 and E.5 through the actual two-LN blocks, from the same saved bank.
The next phase still needs to consume the real-valued root input. -/
theorem savedRadicand_physical {p : ℕ} {L : Layout p} (F : SavedNormLayout L)
    (dst : Fin p) (hframe : ∀ i, dst ≠ PrepareSlots.shadow (pl L) i) (hd : dst ≠ reg L 0)
    (eps θ : ℚ) (heps : 0 < eps) (r : Request) (v : Vec p)
    (hv : PrepareData.State (pl L) 6 v)
    (hr : (r.target : ℝ) ∈ Set.Ioc (0 : ℝ) (1/8)) {a : ℝ} (ha : 0 < a) :
    let t := r.precisionBits
    let co := scaleCoefficients L eps θ t
    let x := radicand co.1 (H L eps θ t v) r.target
    let K := gain L eps θ
    let steps := savedRadicandGroups F dst eps θ r
    let w := Groups.run steps v
    (∃ b : ℝ, 0 < b ∧ Groups.runBlocks eps K steps (a • pair v) = b • pair w) ∧
      1/(8*(p : ℝ)) ≤ w dst ∧ w dst ≤ x ∧ x ≤ 1 ∧
      x-w dst ≤ (11/3)*precision (localBits p t) ∧ w (reg L 0) = 1 ∧
      ∀ i : Fin 6, w (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.shadow (pl L) i) := by
  dsimp only
  let t := r.precisionBits
  let bits := localBits p t
  let co := scaleCoefficients L eps θ t
  let K := gain L eps θ
  let u := Groups.run (savedNormGroups F (squarePrecision bits)) v
  let z := (4+WaitNorm.saved (rl L) v)/(p : ℝ)
  let w := Groups.run (savedRadicandGroups F dst eps θ r) v
  have hp : 4 ≤ p := by have := (nl L).base.reader.room; omega
  have hpn : 0 < p := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpn
  have hK := SeedBudget.gain_pos L θ eps heps
  have hbox (i : Fin 6) : |v (PrepareSlots.shadow (pl L) i)| ≤ 1 := abs_le.mpr (hv.box _)
  obtain ⟨_,hz0,hzlo,_,hzerr,hc,hs⟩ :=
    savedNorm_physical F (squarePrecision bits) eps K heps hK ha v hv.carrier hbox
  have hδ : (1/4 : ℝ)^squarePrecision bits / 4 ≤ precision bits := by
    simpa only [precision_eq,one_div,inv_pow] using (square_precision_min bits (squarePrecision bits)).2 le_rfl
  have hz : 0 ≤ u F.accumulator ∧ u F.accumulator ≤ z ∧
      z-u F.accumulator ≤ precision bits := ⟨hz0,hzlo,hzerr.trans hδ⟩
  have hα := CaptureCoefficients.alpha L θ eps heps (SeedCounter.rounds p t)
  have hH : H L eps θ t v ∈ Set.Icc (1/(p : ℝ)) 2 :=
    ⟨CaptureCoefficients.H_lower L θ eps heps (SeedCounter.rounds p t) v,H_upper L eps θ heps t v hv⟩
  have hcoef := CaptureCoefficients.fixed_coefficients L θ eps heps
  have hγq := CaptureCoefficients.gamma_nonnegative p eps K hcoef.1 hcoef.2.2.1 _
    (CaptureCoefficients.read_rows_nonnegative (SeedNorm.body L θ).length (SeedCounter.rounds p t))
  have hγ : (0 : ℝ) ≤ co.2 := by exact_mod_cast hγq
  have hbase : H L eps θ t v = (co.1 : ℝ)*((p : ℝ)*z)+co.2 := by
    change (co.1 : ℝ)*(4+WaitNorm.saved (rl L) v)+co.2 = _
    dsimp [z]
    field_simp [hp0.ne']
  have hbits : 0 < bits := by simp [bits,localBits]
  have hrange := analogueRadicand_spec hp hbits hα hγ ⟨hr.1.le,hr.2⟩ hH hbase hz
  have hw (i : Fin p) : w i =
      if i = dst then analogueRadicand p bits (u F.accumulator) co.1 co.2 r.target else u i := by
    simp only [w,savedRadicandGroups,Groups.run_append,Groups.run]
    change Groups.eval (radicandGroup dst F.accumulator (reg L 0)
      (truncateRational bits ((p : ℚ)*co.1/2)) (truncateRational bits (co.2/2))
      (truncateRational bits (1/(2*(1-co.1*r.target^2))))) u i = _
    rw [radicandGroup_eval _ _ _ _ _ _ u hc]
    simp only [truncateRational_eq,analogueRadicand]
    push_cast
    rfl
  refine ⟨⟨_,Groups.runScale_pos eps K heps hK _ ha v,Groups.runBlocks_pair hpn eps K heps hK _ ha v⟩,?_⟩
  let x := radicand co.1 (H L eps θ t v) r.target
  change 1/(8*(p : ℝ)) ≤ w dst ∧ w dst ≤ x ∧ x ≤ 1 ∧
    x-w dst ≤ (11/3)*precision bits ∧ w (reg L 0) = 1 ∧
    ∀ i : Fin 6, w (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.shadow (pl L) i)
  rw [hw dst,if_pos rfl]
  refine ⟨hrange.1,hrange.2.1,hrange.2.2.1,hrange.2.2.2,?_,?_⟩
  · rw [hw,if_neg hd.symm]
    exact hc
  · intro i
    rw [hw,if_neg (hframe i).symm]
    exact hs i


namespace SavedRequestPorts

open SeedSlots FiniteCircuit
open F4ReciprocalBitStream (frame Glyph)

abbrev saved {p : ℕ} (L : Layout p) := PrepareSlots.shadow (pl L) 2

/-- Four ramps test the saved three-digit prefix [2,1,3]. -/
def markerGroup {p : ℕ} (L : Layout p) : Groups.Group p 4 where
  A i := if i = positiveFlag L then 0 else basis i
  C j := (2000 : ℚ) • basis (saved L) - (647 + j.val : ℚ) • basis (reg L 0)
  D i := if i = positiveFlag L then basis 0 - basis 1 - basis 2 + basis 3 else 0

noncomputable def marker (x : ℝ) : ℝ :=
  relu (2000*x-647) - relu (2000*x-648) - relu (2000*x-649) + relu (2000*x-650)

theorem marker_eval {p : ℕ} (L : Layout p) (v : Vec p) (hc : v (reg L 0) = 1) (i : Fin p) :
    Groups.eval (markerGroup L) v i = if i = positiveFlag L then marker (v (saved L)) else v i := by
  change dot ((markerGroup L).A i) v + dot ((markerGroup L).D i)
    (fun j => relu (dot ((markerGroup L).C j) v)) = _
  by_cases hi : i = positiveFlag L
  · subst i
    norm_num [markerGroup, marker, hc, dot_smul, dot_sub, dot_add, Fin.coe_ofNat_eq_mod]
  · simp [markerGroup, hi]

theorem marker_zero : marker (Stack.encode PrepareSlots.requestWord) = 0 := by
  norm_num [marker, PrepareSlots.requestWord, Stack.encode, Stack.digit, Stack.base, relu, Fin.coe_ofNat_eq_mod]

theorem marker_first (tail : List Glyph) : marker (Stack.encode (frame [true] ++ tail)) = 1 := by
  change marker (Stack.encode ((2 : Fin 4) :: 1 :: 3 :: tail)) = 1
  have ht := Stack.encode_bounds tail
  have hcap := Stack.cap_lt_half 4
  have h₁ : 648 ≤ 2000 * Stack.encode ((2 : Fin 4) :: 1 :: 3 :: tail) := by
    norm_num only [Stack.encode, Stack.digit, Stack.base, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.cast_add]
    linarith [ht.1]
  have h₂ : 2000 * Stack.encode ((2 : Fin 4) :: 1 :: 3 :: tail) ≤ 649 := by
    norm_num only [Stack.encode, Stack.digit, Stack.base, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.cast_add]
    linarith [ht.2]
  unfold marker
  rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith),
    relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]
  ring

/-- The ordinary computation has put its two nonnegative outputs in m and z.
On a zero request the query is zero and 2^(-0) is one. -/
def portsGroup {p : ℕ} (L : Layout p) (m z : Fin p) : Groups.Group p 4 where
  A i := if i = magnitudeSource L then 0 else if i = seedSource L then basis (reg L 0) - basis (positiveFlag L) else basis i
  C j := (if j = 0 then basis m else basis z) + basis (positiveFlag L) - basis (reg L 0)
  D i := if i = magnitudeSource L then basis 0 else if i = seedSource L then basis 1 else 0

theorem ports_eval {p : ℕ} (L : Layout p) (m z : Fin p) (v : Vec p) (i : Fin p) :
    Groups.eval (portsGroup L m z) v i =
      if i = magnitudeSource L then relu (v m + v (positiveFlag L) - v (reg L 0))
      else if i = seedSource L then
        v (reg L 0) - v (positiveFlag L) + relu (v z + v (positiveFlag L) - v (reg L 0))
      else v i := by
  change dot ((portsGroup L m z).A i) v + dot ((portsGroup L m z).D i)
    (fun j => relu (dot ((portsGroup L m z).C j) v)) = _
  by_cases hi : i = magnitudeSource L
  · simp only [portsGroup, if_pos hi, dot_basis, dot_zero, dot_add, dot_sub, zero_add, if_true]
  · by_cases hj : i = seedSource L
    · simp only [portsGroup, if_neg hi, if_pos hj, dot_basis, dot_add, dot_sub, Fin.reduceEq, if_false]
    · simp only [portsGroup, if_neg hi, if_neg hj, dot_basis, dot_zero, add_zero]

def groups {p : ℕ} (L : Layout p) (m z : Fin p) :=
  [markerGroup L, portsGroup L m z]

private theorem flag_ne_carrier {p : ℕ} (L : Layout p) : reg L 0 ≠ positiveFlag L := by
  intro h
  have e := congrArg Fin.val h
  change 0 = NoPELayout.analogStart (nl L) + 30 at e
  omega

/-- All positions, including the two ports, the flag and the unchanged coordinates. -/
theorem ports_run {p : ℕ} (L : Layout p) (m z : Fin p) (v : Vec p)
    (hc : v (reg L 0) = 1) (hm : m ≠ positiveFlag L) (hz : z ≠ positiveFlag L)
    (mBox : v m ∈ Set.Icc (0 : ℝ) 1) (zBox : v z ∈ Set.Icc (0 : ℝ) 1)
    (b : Bool) (branch : if b then ∃ tail, v (saved L) = Stack.encode (frame [true] ++ tail)
      else v (saved L) = Stack.encode PrepareSlots.requestWord) (i : Fin p) :
    Groups.run (groups L m z) v i =
      if i = magnitudeSource L then (if b then v m else 0)
      else if i = seedSource L then (if b then v z else 1)
      else if i = positiveFlag L then (if b then 1 else 0) else v i := by
  change Groups.eval (portsGroup L m z) (Groups.eval (markerGroup L) v) i = _
  rw [ports_eval]
  simp only [marker_eval L v hc, hm, hz, flag_ne_carrier L, if_true, hc]
  cases b with
  | false =>
    change v (saved L) = Stack.encode PrepareSlots.requestWord at branch
    rw [branch, marker_zero]
    simp [relu_of_nonpos (sub_nonpos.mpr mBox.2), relu_of_nonpos (sub_nonpos.mpr zBox.2)]
  | true =>
    obtain ⟨tail, htail⟩ : ∃ tail, v (saved L) = Stack.encode (frame [true] ++ tail) := branch
    rw [htail, marker_first]
    simp [relu_of_nonneg mBox.1, relu_of_nonneg zBox.1]

theorem physical {p : ℕ} (L : Layout p) (m z : Fin p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) {a : ℝ} (ha : 0 < a) (v : Vec p) :
    ∃ b : ℝ, 0 < b ∧ Groups.runBlocks eps K (groups L m z) (a • pair v) =
      b • pair (Groups.run (groups L m z) v) := by
  exact ⟨_, Groups.runScale_pos eps K heps hK _ ha v,
    Groups.runBlocks_pair (by have := (nl L).base.room; omega) eps K heps hK _ ha v⟩

theorem saved_marker {p : ℕ} (L : Layout p) (v : Vec p) (b : Bool)
    (word : if b then ∃ tail, v (PrepareSlots.caller (pl L) 2) = Stack.encode (frame [true] ++ tail)
      else v (PrepareSlots.caller (pl L) 2) = Stack.encode PrepareSlots.requestWord) :
    marker (PrepareSource.target (pl L) 1 v (saved L)) = if b then 1 else 0 := by
  rw [show PrepareSource.target (pl L) 1 v (saved L) = v (PrepareSlots.caller (pl L) 2) by
    simpa using PrepareData.target_shadow (pl L) 1 v 2]
  cases b with
  | false => exact (congrArg marker word).trans marker_zero
  | true =>
    obtain ⟨tail, h⟩ : ∃ tail, v (PrepareSlots.caller (pl L) 2) = Stack.encode (frame [true] ++ tail) := word
    exact (congrArg marker h).trans (marker_first tail)

/-- A computation between SAVE and this pair of groups may change ordinary output
ports. It must preserve the saved request word and supply both outputs in [0,1]. -/
theorem physical_saved_ports {p : ℕ} (L : Layout p) (m z : Fin p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) {a : ℝ} (ha : 0 < a) (beforeSave v : Vec p)
    (hkeep : v (saved L) = PrepareSource.target (pl L) 1 beforeSave (saved L))
    (hc : v (reg L 0) = 1) (hm : m ≠ positiveFlag L) (hz : z ≠ positiveFlag L)
    (mBox : v m ∈ Set.Icc (0 : ℝ) 1) (zBox : v z ∈ Set.Icc (0 : ℝ) 1)
    (b : Bool) (word : if b then ∃ tail,
      beforeSave (PrepareSlots.caller (pl L) 2) = Stack.encode (frame [true] ++ tail)
      else beforeSave (PrepareSlots.caller (pl L) 2) = Stack.encode PrepareSlots.requestWord) :
    ∃ s : ℝ, 0 < s ∧ Groups.runBlocks eps K (groups L m z) (a • pair v) =
      s • pair (fun i => if i = magnitudeSource L then (if b then v m else 0)
        else if i = seedSource L then (if b then v z else 1)
        else if i = positiveFlag L then (if b then 1 else 0) else v i) := by
  have hread : v (saved L) = beforeSave (PrepareSlots.caller (pl L) 2) :=
    hkeep.trans (PrepareData.target_shadow (pl L) 1 beforeSave 2)
  have hword : if b then ∃ tail, v (saved L) = Stack.encode (frame [true] ++ tail)
      else v (saved L) = Stack.encode PrepareSlots.requestWord := by
    rw [hread]
    exact word
  obtain ⟨s, hs, hphys⟩ := physical L m z eps K heps hK ha v
  exact ⟨s, hs, hphys.trans (congrArg (fun u : Vec p => s • pair u)
    (funext (ports_run L m z v hc hm hz mBox zBox b hword)))⟩


end SavedRequestPorts

private theorem withTail_length_atLeastTwo {p : ℕ} (L : SampleSlots.Layout p)
    (eps K c : ℚ) (heps : 0 < eps) (gs : List (Groups.Group p 2)) :
    2 ≤ (BootSampleNetwork.withTail L eps K c heps gs).length := by
  simp [BootSampleNetwork.withTail]

private theorem oneBlock_ne_withTail {p : ℕ} (sender : CausalNetwork.Network p 2 p 2)
    (hs : sender.length = 1) (L : SampleSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (gs : List (Groups.Group p 2)) :
    sender ≠ BootSampleNetwork.withTail L eps K c heps gs := by
  intro eq
  have ht := withTail_length_atLeastTwo L eps K c heps gs
  rw [← eq, hs] at ht
  omega

theorem positivePrep_depth {p : ℕ} (L : SeedSlots.Layout p)
    (eps K c θ : ℚ) (heps : 0 < eps) :
    (PositivePrepCompile.network L eps K c θ heps).length = 6 * SeedSlots.width L + 51 :=
  (PositivePrepCompile.network_length L eps K c θ heps).trans
    (SeedNetwork.fixed_depth L eps K c θ heps)

theorem positivePrep_depth_ge {p : ℕ} (L : SeedSlots.Layout p)
    (eps K c θ : ℚ) (heps : 0 < eps) :
    579 ≤ (PositivePrepCompile.network L eps K c θ heps).length := by
  let layout := SeedSlots.nl L
  have controls : 15 ≤ layout.base.controls := L.base.controls
  have shadows : layout.shadowCount = 6 := L.base.shadows
  have digital := layout.digital_ge
  have analog := layout.analog_ge
  rw [positivePrep_depth]
  change 579 ≤ 6 * (24 + layout.base.states + layout.base.controls + layout.digitalCount +
    layout.shadowCount + layout.analogCount) + 51
  omega

theorem oneGroupTail_length {p : ℕ} (L : BootTransition.Layout p)
    (eps K : ℚ) (heps : 0 < eps) (g : Groups.Group p 2) :
    (BootNetwork.tail L eps K heps [g]).length = 1 := rfl

theorem oneBlock_ne_positivePrep {p : ℕ} (sender : CausalNetwork.Network p 2 p 2)
    (hs : sender.length = 1) (L : SeedSlots.Layout p) (eps K c θ : ℚ)
    (heps : 0 < eps) : sender ≠ PositivePrepCompile.network L eps K c θ heps :=
  oneBlock_ne_withTail sender hs _ eps K c heps _

theorem oneBlock_noSurjectiveLayerMap {p : ℕ} (sender : CausalNetwork.Network p 2 p 2)
    (hs : sender.length = 1) (L : SeedSlots.Layout p) (eps K c θ : ℚ)
    (heps : 0 < eps) (f : Fin sender.length → Fin (PositivePrepCompile.network L eps K c θ heps).length) :
    ¬ Function.Surjective f := by
  intro surj
  have h := Fintype.card_le_of_surjective f surj
  simp only [Fintype.card_fin, hs, positivePrep_depth] at h
  omega


/-- Feed the hidden output of the actual PC5 SAVE directly into the E.4–E.5
blocks. Every preserved backup coordinate is identified with the old caller
by the SAVE instruction. The cache statement refers to the SAVE pass. -/
theorem save_to_lower_radicand {p j : ℕ} (L : Layout p) (F : SavedNormLayout L)
    (dst : Fin p) (hframe : ∀ i, dst ≠ PrepareSlots.shadow (pl L) i) (hd : dst ≠ reg L 0)
    (eps c θ : ℚ) (heps : 0 < eps) (r : Request)
    (hr : (r.target : ℝ) ∈ Set.Ioc (0 : ℝ) (1/8))
    (s : FeedbackPrefix.State (positiveNetwork L eps c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) 5 v)
    (heads : EqualHeads L eps (gain L eps θ) c θ heps s)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hidden : s.hidden = a • pair v) :
    let t := r.precisionBits
    let co := scaleCoefficients L eps θ t
    let saved := PrepareSource.target (pl L) 1 v
    let after := Prefill.continueRun (positiveNetwork L eps c θ heps) s 1
    let steps := savedRadicandGroups F dst eps θ r
    let w := Groups.run steps saved
    let x := radicand co.1 (H L eps θ t saved) r.target
    EqualHeads L eps (gain L eps θ) c θ heps after ∧
      (∃ b : ℝ, 0 < b ∧ Groups.runBlocks eps (gain L eps θ) steps after.hidden = b • pair w) ∧
      1/(8*(p : ℝ)) ≤ w dst ∧ w dst ≤ x ∧ x ≤ 1 ∧
      x-w dst ≤ (11/3)*precision (localBits p t) ∧ w (reg L 0) = 1 ∧
      ∀ i : Fin 6, w (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.caller (pl L) i) := by
  dsimp only
  obtain ⟨hSave,hheads,⟨scale,hscale,hhidden⟩,hshadow,_⟩ :=
    native_save_pc6 L eps c θ heps s v hv heads ha hidden
  obtain ⟨⟨b,hb,hEq⟩,hlo,hunder,hhi,he,hcarrier,hw⟩ :=
    savedRadicand_physical F dst hframe hd eps θ heps r (PrepareSource.target (pl L) 1 v)
      hSave hr hscale.1
  refine ⟨hheads,⟨b,hb,?_⟩,hlo,hunder,hhi,he,hcarrier,fun i => (hw i).trans (hshadow i)⟩
  rw [hhidden]
  exact hEq

/-- Numerical specification of the digital root input for an analogue lower bound.
Realizing the floor operation on the running network is a separate obligation. -/
noncomputable def encodeRootLower (p bits : ℕ) (xlo : ℝ) : ℚ :=
  max (lowerCode (bits + 2) xlo) (1 / (8 * (p : ℚ)))

/-- Two extra fractional bits leave enough room inside the E.5 error budget. -/
theorem encodeRootLower_spec (p bits : ℕ) {xlo x : ℝ}
    (hmin : 1 / (8 * (p : ℝ)) ≤ xlo) (hunder : xlo ≤ x)
    (herr : x - xlo ≤ (11 / 3 : ℝ) * precision bits) :
    let q := encodeRootLower p bits xlo
    1 / (8 * (p : ℝ)) ≤ (q : ℝ) ∧ (q : ℝ) ≤ x ∧
      x - (q : ℝ) ≤ 4 * precision bits ∧
      0 < q.den ∧ (q.num.toNat : ℝ) / (q.den : ℝ) = (q : ℝ) := by
  let q := encodeRootLower p bits xlo
  change 1 / (8 * (p : ℝ)) ≤ (q : ℝ) ∧ _
  have hxlo : 0 ≤ xlo := le_trans (by positivity) hmin
  obtain ⟨_, hlo, hgap⟩ := lowerCode_spec (bits + 2) hxlo
  have heq : (q : ℝ) = max (lowerCode (bits + 2) xlo : ℝ) (1 / (8 * (p : ℝ))) := by
    simp [q, encodeRootLower]
  have hbase : 1 / (8 * (p : ℝ)) ≤ (q : ℝ) := heq ▸ le_max_right _ _
  have hfloor : (lowerCode (bits + 2) xlo : ℝ) ≤ (q : ℝ) := heq ▸ le_max_left _ _
  have hqlo : (q : ℝ) ≤ xlo := heq ▸ max_le hlo hmin
  have hstep : precision (bits + 2) = precision bits / 4 := by
    simp only [precision, zpow_neg, zpow_natCast, pow_add, mul_inv_rev]
    norm_num
    ring
  rw [hstep] at hgap
  have hprec : 0 ≤ precision bits := by unfold precision; positivity
  exact ⟨hbase,hqlo.trans hunder,by linarith,q.den_pos,cast_pair (le_trans (by positivity) hbase)⟩

/-- Use the carrier-normalized output of the physical E.4–E.5 gates as
the input to the numerical root-encoding certificate. -/
theorem read_lower_root_code {p : ℕ} {L : Layout p} (F : SavedNormLayout L)
    (dst : Fin p) (hframe : ∀ i, dst ≠ PrepareSlots.shadow (pl L) i) (hd : dst ≠ reg L 0)
    (eps θ : ℚ) (heps : 0 < eps) (r : Request) (v : Vec p)
    (hv : PrepareData.State (pl L) 6 v) (hr : (r.target : ℝ) ∈ Set.Ioc (0 : ℝ) (1/8))
    {a : ℝ} (ha : 0 < a) :
    let K := gain L eps θ
    let t := r.precisionBits
    let co := scaleCoefficients L eps θ t
    let steps := savedRadicandGroups F dst eps θ r
    let y := Groups.runBlocks eps K steps (a • pair v)
    let x := radicand co.1 (H L eps θ t v) r.target
    let q := encodeRootLower p (localBits p t) (y (.inl dst) / y (.inl (reg L 0)))
    let A := q.num.toNat
    let B := q.den
    0 < y (.inl (reg L 0)) ∧ 0 < B ∧
      1/(8*(p : ℝ)) ≤ (A : ℝ)/(B : ℝ) ∧ (A : ℝ)/(B : ℝ) ≤ x ∧
      x-(A : ℝ)/(B : ℝ) ≤ 4*precision (localBits p t) := by
  let t := r.precisionBits
  let steps := savedRadicandGroups F dst eps θ r
  let y := Groups.runBlocks eps (gain L eps θ) steps (a • pair v)
  let w := Groups.run steps v
  let x := radicand (scaleCoefficients L eps θ t).1 (H L eps θ t v) r.target
  obtain ⟨⟨b,hb,he⟩,hMin,hunder,_,herr,hc,_⟩ :=
    savedRadicand_physical F dst hframe hd eps θ heps r v hv hr ha
  have hy : y = b • pair w := he
  have hcarrier : y (.inl (reg L 0)) = b := by
    rw [hy]
    change w (reg L 0) = 1 at hc
    change b*w (reg L 0) = b
    rw [hc,mul_one]
  have hquery : y (.inl dst) / y (.inl (reg L 0)) = w dst := by
    rw [hcarrier,hy]
    change b*w dst / b = w dst
    exact mul_div_cancel_left₀ _ hb.ne'
  change 0 < y (.inl (reg L 0)) ∧ _
  refine ⟨by rwa [hcarrier],?_⟩
  change let q := encodeRootLower p (localBits p t) (y (.inl dst) / y (.inl (reg L 0)))
         0 < q.den ∧ 1/(8*(p : ℝ)) ≤ (q.num.toNat : ℝ)/(q.den : ℝ) ∧
           (q.num.toNat : ℝ)/(q.den : ℝ) ≤ x ∧ x-(q.num.toNat : ℝ)/(q.den : ℝ) ≤ 4*precision (localBits p t)
  rw [hquery]
  obtain ⟨h1,h2,h3,hden,hpair⟩ := encodeRootLower_spec p (localBits p t) hMin hunder herr
  dsimp only
  rw [hpair]
  exact ⟨hden,h1,h2,h3⟩

/-- A checked root-input code and the computed magnitude in the source
slot determine the record used by the physical PC6 copy. -/
theorem prepare_record_from_root_code {p : ℕ} (L : Layout p) (eps θ : ℚ) (heps : 0 < eps)
    (r : Request) (v : Vec p) (hv : PrepareData.State (pl L) 6 v)
    (hr : (r.target : ℝ) ∈ Set.Ioc (0 : ℝ) (1/8)) (A B : ℕ) (hB : 0 < B)
    (hlo : 1/(8*(p : ℝ)) ≤ (A : ℝ)/(B : ℝ))
    (hunder : (A : ℝ)/(B : ℝ) ≤
      radicand (scaleCoefficients L eps θ r.precisionBits).1 (H L eps θ r.precisionBits v) r.target)
    (herr : radicand (scaleCoefficients L eps θ r.precisionBits).1 (H L eps θ r.precisionBits v) r.target -
      (A : ℝ)/(B : ℝ) ≤ 4*precision (localBits p r.precisionBits))
    (written : v (magnitudeSource L) = (prepareMagnitude p r.precisionBits r.target A B : ℝ)) :
    PrepRecord L eps θ r.precisionBits r.target A B (pc11Vector L v) ∧
      H L eps θ r.precisionBits (pc11Vector L v) ≤ 2 := by
  let t := r.precisionBits
  let w := pc11Vector L v
  have hs : H L eps θ t w = H L eps θ t v := by
    unfold H CaptureCoefficients.H
    rw [saved_eq L (pc11_shadow L v)]
  have hw := (PositivePrepReadyEntry.suppliedPC11_values L
    (PrepareSource.target (pl L) 2 v) (v (magnitudeSource L)) (v (seedSource L))).1
  refine ⟨⟨hr,hB,hlo,?_,?_,hw.trans written⟩, hs ▸ H_upper L eps θ heps t v hv⟩
  · change (A : ℝ)/(B : ℝ) ≤ radicand (scaleCoefficients L eps θ t).1 (H L eps θ t w) r.target
    rwa [hs]
  · change radicand (scaleCoefficients L eps θ t).1 (H L eps θ t w) r.target -
      (A : ℝ)/(B : ℝ) ≤ 4*precision (localBits p t)
    rwa [hs]


/-- Read the numerical E.5 root certificate from the actual SAVE hidden
output after the configured E.4–E.5 blocks. The six backup locations are
identified with the caller, including the saved request at index 2. -/
theorem saved_request_root_code {p j : ℕ} (L : Layout p) (F : SavedNormLayout L)
    (dst : Fin p) (hframe : ∀ i, dst ≠ PrepareSlots.shadow (pl L) i) (hd : dst ≠ reg L 0)
    (eps c θ : ℚ) (heps : 0 < eps) (decode : List (Fin 4) → Option Request)
    (word : List (Fin 4)) (r : Request) (identified : decode word = some r)
    (hr : (r.target : ℝ) ∈ Set.Ioc (0 : ℝ) (1/8))
    (s : FeedbackPrefix.State (positiveNetwork L eps c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) 5 v)
    (sourceWord : v (PrepareSlots.caller (pl L) 2) = Stack.encode word)
    (heads : EqualHeads L eps (gain L eps θ) c θ heps s)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hidden : s.hidden = a • pair v) :
    let K := gain L eps θ
    let t := r.precisionBits
    let after := Prefill.continueRun (positiveNetwork L eps c θ heps) s 1
    let saved := PrepareSource.target (pl L) 1 v
    let y := Groups.runBlocks eps K (savedRadicandGroups F dst eps θ r) after.hidden
    let x := radicand (scaleCoefficients L eps θ t).1 (H L eps θ t saved) r.target
    let q := encodeRootLower p (localBits p t) (y (.inl dst) / y (.inl (reg L 0)))
    let A := q.num.toNat
    let B := q.den
    after.hidden (.inl (PrepareSlots.shadow (pl L) 2)) / after.hidden (.inl (reg L 0)) = Stack.encode word ∧
      decode word = some r ∧
      (∀ i : Fin 6, saved (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.caller (pl L) i)) ∧
      0 < y (.inl (reg L 0)) ∧ 0 < B ∧
      1/(8*(p : ℝ)) ≤ (A : ℝ)/(B : ℝ) ∧ (A : ℝ)/(B : ℝ) ≤ x ∧
      x-(A : ℝ)/(B : ℝ) ≤ 4*precision (localBits p t) := by
  dsimp only
  obtain ⟨hw,_,⟨b,hb,hhidden⟩,hshadow,_⟩ :=
    native_save_pc6 L eps c θ heps s v hv heads ha hidden
  let saved := PrepareSource.target (pl L) 1 v
  have hword : saved (PrepareSlots.shadow (pl L) 2) = Stack.encode word :=
    (hshadow 2).trans sourceWord
  have hcarrier : saved (reg L 0) = 1 := hw.carrier
  refine ⟨?_, identified, hshadow, ?_⟩
  · rw [hhidden]
    change b*saved (PrepareSlots.shadow (pl L) 2)/(b*saved (reg L 0)) = Stack.encode word
    rw [hcarrier,mul_one,mul_div_cancel_left₀ _ hb.1.ne',hword]
  · rw [hhidden]
    exact read_lower_root_code F dst hframe hd eps θ heps r saved hw hr hb.1

/-- The actual merged ordinary prefix retains every persistent analogue
coordinate at the input to the final commit. -/
theorem mergePrefix_analog {p : ℕ} (D : ReturnSlots.Layout p) (θ : ℚ)
    (v : Vec p) (i : Fin (ReturnSlots.nl D).analogCount) :
    Groups.run (F4ReturnInitPC.mergePrefix D θ) v (NoPELayout.analog (ReturnSlots.nl D) i) =
      v (NoPELayout.analog (ReturnSlots.nl D) i) := by
  let x := NoPELayout.analog (ReturnSlots.nl D) i
  have hx := (NoPELayout.analog_range (ReturnSlots.nl D) i).2
  have hb := ReturnSlots.persistent_before D x hx
  have hsel : Groups.run (DispatchMergeCommit.selectedPrefix D θ) v =
      DispatchMergeCommit.selected D θ v := by
    rw [DispatchMergeCommit.selectedPrefix,Groups.run_append]
    rfl
  unfold F4ReturnInitPC.mergePrefix
  rw [Groups.run_append,hsel,DispatchMergeOrdinary.groups_before _ _ _ _ _ hb,
    DispatchMergeCommit.selected_before D θ v x hb,DispatchMergeFront.pending_persistent D θ v x hx]
  apply ReadyCommit.clocked_high
  have bounds := ReadySlots.bounds (ReturnSlots.rl D)
  have h0 : 24 ≤ (Initialization.boot (ReturnSlots.nl D).base).val := bounds.1
  have h1 : (Initialization.boot (ReturnSlots.nl D).base).val + (ReturnSlots.nl D).base.controls =
      NoPELayout.digitalStart (ReturnSlots.nl D) := bounds.2.1
  have h2 : NoPELayout.digitalStart (ReturnSlots.nl D) ≤ NoPELayout.shadowStart (ReturnSlots.nl D) :=
    bounds.2.2.1
  have h3 : NoPELayout.shadowStart (ReturnSlots.nl D) ≤ NoPELayout.analogStart (ReturnSlots.nl D) :=
    bounds.2.2.2.1
  change 17 ≤ NoPELayout.analogStart (ReturnSlots.nl D) + i.val
  omega

theorem mergePrefix_positive_inputs {p : ℕ} (D : ReturnSlots.Layout p) (θ : ℚ) (v : Vec p) :
    let w := Groups.run (F4ReturnInitPC.mergePrefix D θ) v
    w (pc D.base 6) = v (pc D.base 6) ∧
    w (reg D.base 0) = v (reg D.base 0) ∧
    w (magnitudeSource D.base) = v (magnitudeSource D.base) ∧
    w (seedSource D.base) = v (seedSource D.base) ∧
    w (positiveFlag D.base) = v (positiveFlag D.base) := by
  exact ⟨F4ReturnInitPC.prefix_pc D θ v 6,F4ReturnInitPC.prefix_carrier D θ v,
    mergePrefix_analog D θ v _,mergePrefix_analog D θ v _,mergePrefix_analog D θ v _⟩


section FinalBlock

open CausalNetwork
variable {p H d r n : ℕ}

/-- A final-block replacement retains every existing cache index. -/
def reframeFinal {B B' : AttentionBlock.Parameters p H d r} :
    (pre : Network p H d r) → Caches (pre ++ [B]) n → Caches (pre ++ [B']) n
  | [], cs => cs
  | _ :: pre, cs => (cs.1, reframeFinal (B := B) (B' := B') pre cs.2)

theorem reframeFinal_cacheAt {B B' : AttentionBlock.Parameters p H d r}
    (pre : Network p H d r) (cs : Caches (pre ++ [B]) n) (i : Fin (pre ++ [B]).length) :
    cacheAt (pre ++ [B']) (reframeFinal (B' := B') pre cs) (i.cast (by simp)) =
      cacheAt (pre ++ [B]) cs i := by
  induction pre with
  | nil => rfl
  | cons a pre ih => exact Fin.cases rfl (fun j => ih cs.2 j) i

/-- Exact physical inputs at every layer on a single position. The final
FFN is downstream of the birth of its own key/value entries. -/
theorem reframeFinal_passInput {B B' : AttentionBlock.Parameters p H d r}
    (pre : Network p H d r) (cs : Caches (pre ++ [B]) n) (x : Phys p)
    (i : Fin (pre ++ [B]).length) :
    passInput (pre ++ [B']) (reframeFinal (B' := B') pre cs) x (i.cast (by simp)) =
      passInput (pre ++ [B]) cs x i := by
  induction pre generalizing x with
  | nil => rfl
  | cons a pre ih =>
    exact Fin.cases rfl (fun j => ih cs.2 (AttentionBlock.step a cs.1 x).1 j) i

/-- The same actual input produces corresponding cache updates at every
layer, including the replacement final layer when its heads are retained. -/
theorem reframeFinal_pass_caches {B B' : AttentionBlock.Parameters p H d r}
    (sameHeads : B'.heads = B.heads) (pre : Network p H d r)
    (cs : Caches (pre ++ [B]) n) (x : Phys p) :
    (pass (pre ++ [B']) (reframeFinal (B' := B') pre cs) x).2 =
      reframeFinal (B' := B') pre (pass (pre ++ [B]) cs x).2 := by
  induction pre generalizing x with
  | nil =>
    have hw : AttentionBlock.write B' cs.1 x = AttentionBlock.write B cs.1 x := by
      unfold AttentionBlock.write
      rw [sameHeads]
    exact congrArg (fun z => (z,PUnit.unit)) hw
  | cons a pre ih =>
    exact congrArg (fun z => ((AttentionBlock.step a cs.1 x).2,z))
      (ih cs.2 (AttentionBlock.step a cs.1 x).1)

private theorem reframeFinal_history {B B' : AttentionBlock.Parameters p H d r}
    (sameHeads : B'.heads = B.heads) (pre : Network p H d r) (xs : AttentionPrefix.Stream p) :
    history (pre ++ [B']) xs n = reframeFinal (B' := B') pre (history (pre ++ [B]) xs n) := by
  induction pre generalizing xs with
  | nil =>
    have hw : AttentionBlock.history B' xs n = AttentionBlock.history B xs n := by
      unfold AttentionBlock.history
      rw [sameHeads]
    exact congrArg (fun z => (z,PUnit.unit)) hw
  | cons a pre ih =>
    exact congrArg (fun z => (AttentionBlock.history a xs n,z)) (ih (AttentionBlock.full a xs))

theorem reframeFinal_prefill_caches {B B' : AttentionBlock.Parameters p H d r}
    (sameHeads : B'.heads = B.heads) (pre : Network p H d r) (seed : Phys p) (xs : Fin n → Phys p) :
    (Prefill.prefill (pre ++ [B']) seed xs).caches =
      reframeFinal (B' := B') pre (Prefill.prefill (pre ++ [B]) seed xs).caches := by
  rw [Prefill.prefill_caches,Prefill.prefill_caches]
  exact reframeFinal_history sameHeads pre _

end FinalBlock


namespace Fend
open SeedSlots FiniteCircuit PositivePrepCompile

/-- The old two rows and the PC6 correction rows share one feed-forward layer. -/
def group {p : ℕ} (L : Layout p) (g : Groups.Group p 2) : Groups.Group p 4 where
  A := g.A
  C := Fin.append g.C (commit L).C
  D i := Fin.append (g.D i) ((commit L).D i)

private noncomputable def nonlinear {p r : ℕ} (g : Groups.Group p r) (v : Vec p) (i : Fin p) : ℝ :=
  dot (g.D i) (fun j => relu (dot (g.C j) v))

private theorem nonlinear_group {p : ℕ} (L : Layout p) (g : Groups.Group p 2)
    (v : Vec p) (i : Fin p) :
    nonlinear (group L g) v i = nonlinear g v i + nonlinear (commit L) v i := by
  unfold nonlinear
  change (∑ j : Fin (2+2), ((Fin.append (g.D i) ((commit L).D i) j : ℚ) : ℝ) *
    relu (dot (Fin.append g.C (commit L).C j) v)) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

noncomputable def shift {p : ℕ} (L : Layout p) (v : Vec p) : ℝ :=
  2 * (v (pc L 6) + v (positiveFlag L) - 2 * v (reg L 0))

noncomputable def correction {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) : ℝ :=
  if i = ReadySlots.qprep (rl L) then relu (v (magnitudeSource L) + shift L v)
  else if i = seedprep L then -relu (v (reg L 0) - v (seedSource L) + shift L v)
  else 0

private theorem nonlinear_commit {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) :
    nonlinear (commit L) v i = correction L v i := by
  let row : Fin p → ℚ := (2 : ℚ) • (basis (pc L 6) + basis (positiveFlag L) - (2 : ℚ) • basis (reg L 0))
  have hrow : dot row v = shift L v := by simp [row, shift, dot_smul, dot_sub, dot_add]
  have h := PositivePrepCompile.commit_eval L v i
  change dot ((SeedCommit.commit L).A i) v + nonlinear (commit L) v i =
    (dot ((SeedCommit.commit L).A i) v + dot (0 : Fin 2 → ℚ) _) +
    (if i = ReadySlots.qprep (rl L) then relu (v (magnitudeSource L) + dot row v)
     else if i = seedprep L then -relu (v (reg L 0) - v (seedSource L) + dot row v)
     else 0) at h
  rw [dot_zero, add_zero, hrow] at h
  exact add_left_cancel h

theorem group_eval {p : ℕ} (L : Layout p) (g : Groups.Group p 2) (v : Vec p) (i : Fin p) :
    Groups.eval (group L g) v i = Groups.eval g v i + correction L v i := by
  change dot (g.A i) v + nonlinear (group L g) v i =
    (dot (g.A i) v + nonlinear g v i) + correction L v i
  rw [nonlinear_group, nonlinear_commit, add_assoc]

/-- Conditions concern the actual input at the last group, including the two source ports. -/
theorem group_disabled {p : ℕ} (L : Layout p) (g : Groups.Group p 2) (v : Vec p)
    (h : v (reg L 0) = 1) (hoff : v (pc L 6) + v (positiveFlag L) ≤ 1)
    (hq : v (magnitudeSource L) ≤ 2) (hs : -1 ≤ v (seedSource L)) :
    Groups.eval (group L g) v = Groups.eval g v := by
  have hshift : shift L v ≤ -2 := by unfold shift; rw [h]; linarith
  have hm : v (magnitudeSource L) + shift L v ≤ 0 := by linarith
  have hz : v (reg L 0) - v (seedSource L) + shift L v ≤ 0 := by rw [h]; linarith
  funext i
  rw [group_eval, correction, relu_of_nonpos hm, relu_of_nonpos hz]
  split_ifs <;> ring

theorem group_disabled_box {p : ℕ} (L : Layout p) (g : Groups.Group p 2) (v : Vec p)
    (h : v (reg L 0) = 1) (hoff : v (pc L 6) = 0 ∨ v (positiveFlag L) = 0)
    (box : WaitClock.Box v) :
    Groups.eval (group L g) v = Groups.eval g v := by
  apply group_disabled L g v h _ (le_trans (box _).2 (by norm_num)) (box _).1
  rcases hoff with hpc | hf
  · rw [hpc, zero_add]; exact (box _).2
  · rw [hf, add_zero]; exact (box _).2

/-- Ordinary Fend must produce its zero query and unit seed for the PC6
branch on this input. All coordinates other than the two retain its output. -/
theorem group_enabled {p : ℕ} (L : Layout p) (g : Groups.Group p 2) (v : Vec p)
    (h : v (reg L 0) = 1) (pc6 : v (pc L 6) = 1) (flag : v (positiveFlag L) = 1)
    (q s : ℝ) (loadQ : v (magnitudeSource L) = q) (loadS : v (seedSource L) = s)
    (hq : 0 ≤ q) (hs : s ≤ 1)
    (oldQ : Groups.eval g v (ReadySlots.qprep (rl L)) = 0)
    (oldS : Groups.eval g v (seedprep L) = 1) :
    Groups.eval (group L g) v = PositivePrepReadyEntry.suppliedPC11 L (Groups.eval g v) q s := by
  have hshift : shift L v = 0 := by rw [shift, h, pc6, flag]; norm_num
  funext i
  rw [group_eval, correction, hshift, h, loadQ, loadS, add_zero, add_zero,
    relu_of_nonneg hq, relu_of_nonneg (sub_nonneg.mpr hs)]
  unfold PositivePrepReadyEntry.suppliedPC11
  split_ifs with hqi hsi
  · subst i; rw [oldQ, zero_add]
  · subst i; rw [oldS]; ring
  · exact add_zero _


end Fend

namespace PrefixPadding
open CausalNetwork F4FixedFeedbackSchedule.GuardedBlock

theorem zero_layer_quiet {p H d r s t : ℕ} (bs : Network p H d r)
    (cs : Caches bs t) (x : Phys p) : LayerQuiet (s := s) (fun _ => 0) bs cs x := by
  induction bs generalizing x with
  | nil => trivial
  | cons B bs ih =>
    exact ⟨fun j => by simp [qmul], ih cs.2 _⟩

theorem zero_prompt_quiet {p H d r s n : ℕ} (bs : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) : PromptQuiet (s := s) (fun _ => 0) bs seed n x := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih _, zero_layer_quiet _ _ _⟩

theorem padded_step {p H d r s t : ℕ} (B : AttentionBlock.Parameters p H d r)
    (past : AttentionBlock.History H t d) (x : Phys p) :
    AttentionBlock.step (withNeurons (s := s) B 0 0) past x = AttentionBlock.step B past x :=
  block_off B _ _ past x (fun _ => by simp [qmul])

theorem padded_pass {p H d r s n : ℕ} (bs : Network p H d r) (cs : Caches bs n)
    (x : Phys p) :
    pass (extendNetwork (s := s) (fun _ => 0) (fun _ => 0) bs)
      (extendCaches _ _ bs cs) x =
      ((pass bs cs x).1, extendCaches _ _ bs (pass bs cs x).2) :=
  pass_off _ _ bs cs x (zero_layer_quiet bs cs x)

theorem padded_empty {p H d r s : ℕ} (bs : Network p H d r) :
    empty (extendNetwork (s := s) (fun _ => 0) (fun _ => 0) bs) =
      extendCaches _ _ bs (empty bs) := by
  induction bs with
  | nil => rfl
  | cons B bs ih => exact Prod.ext rfl ih

theorem padded_prefill {p H d r s n : ℕ} (bs : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) :
    Prefill.prefill (extendNetwork (s := s) (fun _ => 0) (fun _ => 0) bs) seed x =
      extendState _ _ bs (Prefill.prefill bs seed x) :=
  prefill_off _ _ bs seed x (zero_prompt_quiet bs seed x)

theorem padded_continue {p H d r s t : ℕ} (bs : Network p H d r)
    (st : FeedbackPrefix.State bs t) (k : ℕ) :
    Prefill.continueRun (extendNetwork (s := s) (fun _ => 0) (fun _ => 0) bs)
      (extendState _ _ bs st) k =
      extendState _ _ bs (Prefill.continueRun bs st k) :=
  continue_off _ _ bs st k (fun _ _ => zero_layer_quiet bs _ _)

theorem cacheAt_extend {p H d r s n : ℕ} (input : InputPlan p H d r s)
    (output : OutputPlan p H d r s) (bs : Network p H d r) (cs : Caches bs n)
    (i : Fin bs.length) :
    cacheAt (extendNetwork input output bs) (extendCaches input output bs cs)
      ⟨i.val, by simp [extendNetwork]⟩ = cacheAt bs cs i := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons B bs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · exact ih cs.2 k

theorem padded_pass_current {p H d r s n : ℕ} (bs : Network p H d r)
    (cs : Caches bs n) (x : Phys p) (i : Fin bs.length) (a : Fin H) :
    cacheAt (extendNetwork (s := s) (fun _ => 0) (fun _ => 0) bs)
      (pass _ (extendCaches _ _ bs cs) x).2
      ⟨i.val, by simp [extendNetwork]⟩ a (Fin.last n) =
      bornKV (layerHead bs i a) (passInput bs cs x i) := by
  rw [padded_pass]
  change cacheAt _ (extendCaches _ _ bs (pass bs cs x).2) _ a (Fin.last n) = _
  rw [cacheAt_extend]
  exact pass_current bs cs x i a


end PrefixPadding

namespace Fend

open F4FixedFeedbackSchedule.GuardedBlock

/-- The two added channels read the positive PC6 sources. Other parameters
and the original two length/issue channels stay in the host block. -/
def extraInput {p : ℕ} (L : Layout p) : Matrix (Fin 2) (Fin p ⊕ Fin p) ℚ :=
  fun j => Sum.elim ((PositivePrepCompile.commit L).C j) (fun _ => 0)

def extraOutput {p : ℕ} (L : Layout p) : Matrix (Fin p ⊕ Fin p) (Fin 2) ℚ :=
  Sum.elim (PositivePrepCompile.commit L).D (fun i => -(PositivePrepCompile.commit L).D i)

def block {p H d : ℕ} (L : Layout p) (B : AttentionBlock.Parameters p H d 2) :
    AttentionBlock.Parameters p H d 4 :=
  withNeurons B (extraInput L) (extraOutput L)

private theorem extraInput_pair {p : ℕ} (L : Layout p) (v : Vec p) (j : Fin 2) :
    qmul (extraInput L) (pair v) j = dot ((PositivePrepCompile.commit L).C j) v := by
  simp [extraInput,qmul,pair,Fintype.sum_sum_type,dot]

private theorem extra_pair {p : ℕ} (L : Layout p) (v : Vec p) :
    qmul (extraOutput L) (fun j => relu (qmul (extraInput L) (pair v) j)) = pair (correction L v) := by
  let y := fun j => relu (dot ((PositivePrepCompile.commit L).C j) v)
  simp only [extraInput_pair]
  funext i
  cases i with
  | inl i => exact nonlinear_commit L v i
  | inr i =>
    change dot (-(PositivePrepCompile.commit L).D i) y = -correction L v i
    rw [dot_neg]
    exact congrArg Neg.neg (nonlinear_commit L v i)

private theorem extra_scaled {p : ℕ} (L : Layout p) (v : Vec p) {a : ℝ} (ha : 0 < a) :
    qmul (extraOutput L) (fun j => relu (qmul (extraInput L) (a • pair v) j)) =
      a • pair (correction L v) := by
  rw [qmul_smul]
  change qmul (extraOutput L) (fun j => relu (a * _)) = _
  simp only [relu_mul ha.le]
  rw [← extra_pair L v]
  exact qmul_smul _ _ _

/-- One actual last-layer step retains its attention, writes its own same
born KVs and uses the two added channels before its original second LN. -/
theorem block_step {p H d n : ℕ} (L : Layout p) (B : AttentionBlock.Parameters p H d 2)
    (past : AttentionBlock.History H n d) (x : Phys p) (v : Vec p)
    {a : ℝ} (ha : 0 < a) (hz : attended B past x = a • pair v) :
    let z := attended B past x
    AttentionBlock.step (block L B) past x =
      (layerNorm B.eps (z + (AttentionBlock.feedForward B z + a • pair (correction L v))),
        AttentionBlock.write B past x) := by
  apply Prod.ext
  · change layerNorm B.eps (attended B past x +
        AttentionBlock.feedForward (withNeurons B (extraInput L) (extraOutput L)) (attended B past x)) = _
    rw [feedForward_withNeurons,hz,extra_scaled L v ha]
  · rfl

theorem block_step_disabled {p H d n : ℕ} (L : Layout p) (B : AttentionBlock.Parameters p H d 2)
    (past : AttentionBlock.History H n d) (x : Phys p) (v : Vec p)
    {a : ℝ} (ha : 0 < a) (hz : attended B past x = a • pair v)
    (carrier : v (reg L 0) = 1) (off : v (pc L 6) = 0 ∨ v (positiveFlag L) = 0)
    (box : WaitClock.Box v) :
    AttentionBlock.step (block L B) past x = AttentionBlock.step B past x := by
  have hCorr : correction L v = 0 := by
    funext i
    have h := congrFun (group_disabled_box L (PositivePrepCompile.commit L) v carrier off box) i
    rw [group_eval] at h
    exact add_eq_left.mp h
  rw [block_step L B past x v ha hz,hCorr]
  have hzero : pair (0 : Vec p) = 0 := by funext i; cases i <;> simp [pair]
  rw [hzero,smul_zero,add_zero]
  rfl

end Fend


section FinalExtension

open CausalNetwork F4FixedFeedbackSchedule.GuardedBlock
variable {p H d n : ℕ}

private def paddedPrefix (pre : Network p H d 2) : Network p H d 4 :=
  extendNetwork (s := 2) (fun _ => 0) (fun _ => 0) pre

/-- The old layers retain their order and two channels. Only the final
block receives the positive PREP channels. This is a single fixed list. -/
def extendFinalForPositivePrep (L : Layout p) (pre : Network p H d 2)
    (B : AttentionBlock.Parameters p H d 2) : Network p H d 4 :=
  paddedPrefix pre ++ [Fend.block L B]

theorem extendFinalForPositivePrep_length (L : Layout p) (pre : Network p H d 2)
    (B : AttentionBlock.Parameters p H d 2) :
    (extendFinalForPositivePrep L pre B).length = (pre ++ [B]).length := by
  simp [extendFinalForPositivePrep,paddedPrefix,extendNetwork]

private def paddedFinalCaches (B : AttentionBlock.Parameters p H d 2) :
    (pre : Network p H d 2) → Caches (pre ++ [B]) n →
      Caches (paddedPrefix pre ++ [withNeurons (s := 2) B 0 0]) n
  | [], cs => cs
  | _ :: pre, cs => (cs.1,paddedFinalCaches B pre cs.2)

def extendFinalCaches (L : Layout p) (pre : Network p H d 2)
    (B : AttentionBlock.Parameters p H d 2) (cs : Caches (pre ++ [B]) n) :
    Caches (extendFinalForPositivePrep L pre B) n :=
  reframeFinal (B' := Fend.block L B) (paddedPrefix pre) (paddedFinalCaches B pre cs)

private theorem paddedFull (B : AttentionBlock.Parameters p H d 2) (x : AttentionPrefix.Stream p) :
    AttentionBlock.full (withNeurons (s := 2) B 0 0) x = AttentionBlock.full B x := by
  funext t
  have h := PrefixPadding.padded_step (s := 2) B (AttentionBlock.history B x t) (x t)
  change AttentionBlock.step (withNeurons (s := 2) B 0 0)
      (AttentionBlock.history (withNeurons (s := 2) B 0 0) x t) (x t) = _ at h
  rw [AttentionBlock.step_history,AttentionBlock.step_history] at h
  exact congrArg Prod.fst h

private theorem paddedFinal_history (pre : Network p H d 2)
    (B : AttentionBlock.Parameters p H d 2) (xs : AttentionPrefix.Stream p) :
    history (paddedPrefix pre ++ [withNeurons (s := 2) B 0 0]) xs n =
      paddedFinalCaches B pre (history (pre ++ [B]) xs n) := by
  induction pre generalizing xs with
  | nil => rfl
  | cons a pre ih =>
    change (AttentionBlock.history a xs n,
      history (paddedPrefix pre ++ [withNeurons (s := 2) B 0 0])
        (AttentionBlock.full (withNeurons (s := 2) a 0 0) xs) n) =
        (AttentionBlock.history a xs n,paddedFinalCaches B pre
          (history (pre ++ [B]) (AttentionBlock.full a xs) n))
    rw [paddedFull,ih]

/-- For the same raw prompt, the caches of the actual extended-network
prefill are the original births at precisely the same layer indices. -/
theorem extendFinalForPositivePrep_prefill_caches (L : Layout p) (pre : Network p H d 2)
    (B : AttentionBlock.Parameters p H d 2) (seed : Phys p) (xs : Fin n → Phys p) :
    (Prefill.prefill (extendFinalForPositivePrep L pre B) seed xs).caches =
      extendFinalCaches L pre B (Prefill.prefill (pre ++ [B]) seed xs).caches := by
  unfold extendFinalForPositivePrep
  rw [reframeFinal_prefill_caches (B := withNeurons (s := 2) B 0 0) (B' := Fend.block L B)
    rfl (paddedPrefix pre) seed xs]
  rw [Prefill.prefill_caches,Prefill.prefill_caches,paddedFinal_history]
  rfl

private theorem paddedFinal_pass (pre : Network p H d 2)
    (B : AttentionBlock.Parameters p H d 2) (cs : Caches (pre ++ [B]) n) (x : Phys p) :
    pass (paddedPrefix pre ++ [withNeurons (s := 2) B 0 0]) (paddedFinalCaches B pre cs) x =
      ((pass (pre ++ [B]) cs x).1,paddedFinalCaches B pre (pass (pre ++ [B]) cs x).2) := by
  induction pre generalizing x with
  | nil =>
    have h := PrefixPadding.padded_step (s := 2) B cs.1 x
    exact congrArg (fun z => (z.1,z.2,PUnit.unit)) h
  | cons a pre ih =>
    let y := AttentionBlock.step a cs.1 x
    change
      (let z := AttentionBlock.step (withNeurons (s := 2) a 0 0) cs.1 x
       let rest := pass (paddedPrefix pre ++ [withNeurons (s := 2) B 0 0]) (paddedFinalCaches B pre cs.2) z.1
       (rest.1,z.2,rest.2)) = _
    rw [PrefixPadding.padded_step]
    dsimp only
    rw [ih cs.2 y.1]
    rfl

/-- At any actual pass with the same input, the extended network writes
corresponding current KVs and retains all past entries. -/
theorem extendFinalForPositivePrep_pass_caches (L : Layout p) (pre : Network p H d 2)
    (B : AttentionBlock.Parameters p H d 2) (cs : Caches (pre ++ [B]) n) (x : Phys p) :
    (pass (extendFinalForPositivePrep L pre B) (extendFinalCaches L pre B cs) x).2 =
      extendFinalCaches L pre B (pass (pre ++ [B]) cs x).2 := by
  unfold extendFinalForPositivePrep extendFinalCaches
  rw [reframeFinal_pass_caches (B := withNeurons (s := 2) B 0 0) (B' := Fend.block L B)
    rfl (paddedPrefix pre) (paddedFinalCaches B pre cs) x,paddedFinal_pass]

end FinalExtension


/-- The native merged-prefix variant with the supplied length/ISSUE Fend.
Only its last block receives two additional neurons. -/
def mergedPositiveNetwork {p : ℕ} (D : ReturnSlots.Layout p) (eps K c θ : ℚ)
    (heps : 0 < eps) (guard : Groups.Group p 2) : CausalNetwork.Network p 2 p 4 :=
  extendFinalForPositivePrep D.base
    (BootSampleNetwork.withTail (ReturnSlots.sl D) eps K c heps (F4ReturnInitPC.mergePrefix D θ))
    (BootNetwork.computation (ReturnSlots.sl D).base eps K heps guard)

theorem mergedPositive_prefill_caches {p n : ℕ} (D : ReturnSlots.Layout p) (eps K c θ : ℚ)
    (heps : 0 < eps) (guard : Groups.Group p 2) (seed : Phys p) (xs : Fin n → Phys p) :
    let pre := BootSampleNetwork.withTail (ReturnSlots.sl D) eps K c heps (F4ReturnInitPC.mergePrefix D θ)
    let last := BootNetwork.computation (ReturnSlots.sl D).base eps K heps guard
    (Prefill.prefill (mergedPositiveNetwork D eps K c θ heps guard) seed xs).caches =
      extendFinalCaches D.base pre last (Prefill.prefill (pre ++ [last]) seed xs).caches :=
  extendFinalForPositivePrep_prefill_caches D.base _ _ seed xs

/-- On the actual merged prefix, the only new PC6 Fend changes replace
the old zero query and unit seed. The caller's original Fend retains
its remaining result, including control and all backup fields. -/
theorem mergedPositive_fend_pc6 {p : ℕ} (D : ReturnSlots.Layout p) (θ : ℚ)
    (g : Groups.Group p 2) (v : Vec p)
    (hv : PrepareData.State (ReturnSlots.pl D) 6 v)
    (hflag : v (positiveFlag D.base) = 1)
    (hq : 0 ≤ v (magnitudeSource D.base)) (hs : v (seedSource D.base) ≤ 1)
    (legacy : Groups.eval g (Groups.run (F4ReturnInitPC.mergePrefix D θ) v) =
      PrepareSource.target (ReturnSlots.pl D) 2 v) :
    Groups.eval (Fend.group D.base g) (Groups.run (F4ReturnInitPC.mergePrefix D θ) v) =
      pc11Vector D.base v := by
  let w := Groups.run (F4ReturnInitPC.mergePrefix D θ) v
  obtain ⟨hpc,hc,hmag,hseed,hf⟩ := mergePrefix_positive_inputs D θ v
  have hp : v (pc D.base 6) = 1 :=
    (PrepareData.control_pc (ReturnSlots.pl D) v 6 hv.control 6).trans (if_pos rfl)
  have hOldQ : Groups.eval g w (ReadySlots.qprep (rl D.base)) = 0 :=
    (congrFun legacy _).trans ((PrepareData.target_query (ReturnSlots.pl D) 2 v).trans (if_pos rfl))
  have hOldS : Groups.eval g w (seedprep D.base) = 1 := by
    apply (congrFun legacy _).trans
    exact (PrepareData.target_seed (ReturnSlots.pl D) 2 v).trans ((if_pos rfl).trans hv.carrier)
  have hnew := Fend.group_enabled D.base g w (hc.trans hv.carrier) (hpc.trans hp) (hf.trans hflag)
    _ _ hmag hseed hq hs hOldQ hOldS
  rw [legacy] at hnew
  exact hnew


section FinalContinuation

open CausalNetwork F4FixedFeedbackSchedule.GuardedBlock
variable {p H d n : ℕ}

/-- The exact attended vector at the original final layer determines
whether the two positive PREP channels are inactive on this pass. -/
def finalQuiet (L : Layout p) (B : AttentionBlock.Parameters p H d 2) :
    (pre : Network p H d 2) → Caches (pre ++ [B]) n → Phys p → Prop
  | [], cs, x => ∀ i, qmul (Fend.extraInput L) (attended B cs.1 x) i ≤ 0
  | g :: pre, cs, x => finalQuiet L B pre cs.2 (AttentionBlock.step g cs.1 x).1

theorem extendFinal_pass_of_quiet (L : Layout p) (B : AttentionBlock.Parameters p H d 2)
    (pre : Network p H d 2) (cs : Caches (pre ++ [B]) n) (x : Phys p)
    (quiet : finalQuiet L B pre cs x) :
    pass (extendFinalForPositivePrep L pre B) (extendFinalCaches L pre B cs) x =
      ((pass (pre ++ [B]) cs x).1,extendFinalCaches L pre B (pass (pre ++ [B]) cs x).2) := by
  induction pre generalizing x with
  | nil =>
    have h : AttentionBlock.step (Fend.block L B) cs.1 x = AttentionBlock.step B cs.1 x :=
      block_off B _ _ cs.1 x quiet
    exact congrArg (fun y => (y.1,y.2,PUnit.unit)) h
  | cons g pre ih =>
    let y := AttentionBlock.step g cs.1 x
    have h := ih cs.2 y.1 quiet
    change
      (let z := AttentionBlock.step (withNeurons (s := 2) g 0 0) cs.1 x
       let rest := pass (extendFinalForPositivePrep L pre B) (extendFinalCaches L pre B cs.2) z.1
       (rest.1,z.2,rest.2)) = _
    rw [PrefixPadding.padded_step]
    dsimp only
    rw [h]
    rfl

/-- Only the history type changes at the boundary of an idle extension.
Use the prefill and pass correspondence theorems to justify this state. -/
def extendFinalState (L : Layout p) (pre : Network p H d 2) (B : AttentionBlock.Parameters p H d 2)
    (s : FeedbackPrefix.State (pre ++ [B]) n) :
    FeedbackPrefix.State (extendFinalForPositivePrep L pre B) n :=
  ⟨s.hidden,extendFinalCaches L pre B s.caches⟩

theorem extendFinal_continue_of_quiet (L : Layout p) (pre : Network p H d 2)
    (B : AttentionBlock.Parameters p H d 2) (s : FeedbackPrefix.State (pre ++ [B]) n) (k : ℕ)
    (quiet : ∀ j < k,
      let z := Prefill.continueRun (pre ++ [B]) s j
      finalQuiet L B pre z.caches z.hidden) :
    Prefill.continueRun (extendFinalForPositivePrep L pre B) (extendFinalState L pre B s) k =
      extendFinalState L pre B (Prefill.continueRun (pre ++ [B]) s k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Prefill.continueRun]
    rw [ih (fun j hj => quiet j (by omega))]
    unfold FeedbackPrefix.advance extendFinalState
    rw [extendFinal_pass_of_quiet L B pre _ _ (quiet k (by omega))]

end FinalContinuation


end Coconut.E5RequestToPositiveCapture
