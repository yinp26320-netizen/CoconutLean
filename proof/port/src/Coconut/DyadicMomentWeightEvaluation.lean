import Coconut.DyadicSqrtEnclosure
import Coconut.ReferenceMomentWeights
import Coconut.ParameterEvaluationPrecision

/-! Lemma D.3, pp. 78–80 of the 139-page draft. The weight is a single
square root of a positive rational expression in the fingerprint.
Evaluate its two endpoints before returning the lower grid point. -/

namespace Coconut.DyadicMomentWeightEvaluation

private def scaleCoeff (p : ℕ) (eps K : ℚ) : ℚ := (K^2 + eps) / p

private def strength (p : ℕ) (eps K : ℚ) : ℚ :=
  scaleCoeff p eps K / (2 * scaleCoeff p eps K + eps^2)

private def squaredWeight (c f : ℚ) : ℚ := 1 / (4 * (1 + c * f^2))

private noncomputable def realDen (c f : ℝ) : ℝ := 4 * (1 + c * f^2)

private noncomputable def modelWeight (c f : ℝ) : ℝ := Real.sqrt (1 / realDen c f)

private theorem strength_bounds (p : ℕ) {eps K : ℚ} (heps : 0 < eps) :
    0 ≤ strength p eps K ∧ strength p eps K ≤ 1/2 := by
  have ha : 0 ≤ scaleCoeff p eps K := by unfold scaleCoeff; positivity
  have hd : 0 < 2 * scaleCoeff p eps K + eps^2 := by positivity
  unfold strength
  refine ⟨div_nonneg ha hd.le, (div_le_iff₀ hd).mpr ?_⟩
  nlinarith [sq_nonneg eps]

private theorem realDen_pos {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : 0 < realDen c x := by
  unfold realDen
  positivity

private theorem model_sq {c x : ℝ} (hc : 0 ≤ c) : modelWeight c x ^ 2 = 1 / realDen c x :=
  Real.sq_sqrt (by have := realDen_pos hc x; positivity)

private theorem model_mono {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    modelWeight c y ≤ modelWeight c x := by
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) hc
  unfold modelWeight
  apply Real.sqrt_le_sqrt
  apply one_div_le_one_div_of_le (realDen_pos hc x)
  unfold realDen
  linarith

private theorem model_lower {c x : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1/2)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/4) : 1/4 ≤ modelWeight c x := by
  have hsq := pow_le_pow_left₀ hx hx1 2
  have hprod := mul_le_mul hc1 hsq (sq_nonneg x) (by norm_num : (0 : ℝ) ≤ 1/2)
  have hden : realDen c x ≤ 16 := by unfold realDen; nlinarith
  unfold modelWeight
  apply Real.le_sqrt_of_sq_le
  have h := one_div_le_one_div_of_le (realDen_pos hc x) hden
  norm_num at h ⊢
  exact h

/-- The weight varies by at most the width of its fingerprint interval. -/
private theorem model_width {c x y : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1/2)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/4) :
    modelWeight c x - modelWeight c y ≤ y-x := by
  have hD (z : ℝ) : 4 ≤ realDen c z := by
    unfold realDen
    nlinarith [mul_nonneg hc (sq_nonneg z)]
  have hDx := realDen_pos hc x
  have hDy := realDen_pos hc y
  have hd : (16 : ℝ) ≤ realDen c x * realDen c y := by
    simpa only [show (4 : ℝ) * 4 = 16 by norm_num] using
      mul_le_mul (hD x) (hD y) (by norm_num) hDx.le
  have hs : 4*c*(y+x) ≤ 1 := by
    have h := mul_le_mul hc1 (show y+x ≤ 1/2 by linarith) (by linarith : 0 ≤ y+x)
      (by norm_num : (0:ℝ) ≤ 1/2)
    linarith
  have hnum : realDen c y - realDen c x ≤ y-x := by
    calc
      _ = 4*c*(y+x)*(y-x) := by unfold realDen; ring
      _ ≤ 1*(y-x) := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hxy)
      _ = _ := one_mul _
  have hdiff : 1/realDen c x - 1/realDen c y ≤ (y-x)/16 := by
    calc
      _ = (realDen c y - realDen c x) / (realDen c x * realDen c y) := by
        field_simp [hDx.ne', hDy.ne']
      _ ≤ (y-x)/(realDen c x * realDen c y) :=
        div_le_div_of_nonneg_right hnum (mul_nonneg hDx.le hDy.le)
      _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (by norm_num) hd
  have hmono := model_mono hc hx hxy
  have hsum : (1/2 : ℝ) ≤ modelWeight c x + modelWeight c y := by
    linarith [model_lower hc hc1 hx (hxy.trans hy), model_lower hc hc1 (hx.trans hxy) hy]
  have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hmono)
  have hxSq : modelWeight c x ^ 2 = 1 / realDen c x := model_sq hc
  have hySq : modelWeight c y ^ 2 = 1 / realDen c y := model_sq hc
  nlinarith only [hmul, hdiff, hxSq, hySq, sub_nonneg.mpr hxy]


private theorem reference_eq_model (p : ℕ) {eps K : ℚ} (heps : 0 < eps) (hK : 0 < K)
    (i : ℕ) :
    ReferenceMomentWeights.rawWeight p eps K i =
      modelWeight (strength p eps K : ℝ) (BosRead.fingerprint i) := by
  let D₀ := BosBounds.denominator p eps K 0
  let Dᵢ := BosBounds.denominator p eps K i
  let a := ((K : ℝ)^2 + (eps : ℝ)) / (p : ℝ)
  let c := (strength p eps K : ℝ)
  have h0 : 0 < D₀ := BosBounds.denominator_pos heps 0
  have hi : 0 < Dᵢ := BosBounds.denominator_pos heps i
  have hg : (0 : ℝ) < K := by exact_mod_cast hK
  have hc : 0 ≤ c := by
    dsimp only [c]
    exact_mod_cast (strength_bounds p (K := K) heps).1
  have hbase : D₀ = 2*a + (eps : ℝ)^2 := by
    simp [D₀, a, BosBounds.denominator, BosRead.fingerprint_zero, mul_comm]
  have hcVal : c = a/D₀ := by
    unfold c strength scaleCoeff
    push_cast
    rw [hbase]
  have hden : Dᵢ = D₀*(1+c*(BosRead.fingerprint i)^2) := by
    rw [hcVal]
    dsimp only [Dᵢ, BosBounds.denominator]
    change a * (2+(BosRead.fingerprint i)^2) + (eps:ℝ)^2 = _
    field_simp [h0.ne']
    rw [hbase]
    ring
  have hw : ReferenceMomentWeights.rawWeight p eps K i = Real.sqrt (D₀/Dᵢ)/2 := by
    unfold ReferenceMomentWeights.rawWeight BosBounds.kappa
    change ((K : ℝ) / Real.sqrt Dᵢ)/(2*((K : ℝ)/Real.sqrt D₀)) = _
    rw [Real.sqrt_div h0.le]
    field_simp [(Real.sqrt_pos.2 h0).ne', (Real.sqrt_pos.2 hi).ne', hg.ne']
  rw [hw]
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [div_pow, Real.sq_sqrt (by positivity)]
  change (D₀/Dᵢ)/2^2 = modelWeight c (BosRead.fingerprint i)^2
  rw [model_sq hc, hden]
  unfold realDen
  have hpos : 0 < 1+c*(BosRead.fingerprint i)^2 := by positivity
  field_simp [h0.ne', hpos.ne']
  ring

private def rootIndex (v : ℚ) (bits : ℕ) : ℕ :=
  DyadicSqrtEnclosure.rootIndex v.num.natAbs v.den bits

private theorem rootIndex_brackets (v : ℚ) (hv : 0 < v) (bits : ℕ) :
    let m := rootIndex v bits
    (m : ℝ) / (2 : ℝ)^bits ≤ Real.sqrt (v : ℝ) ∧
      Real.sqrt (v : ℝ) < ((m : ℝ)+1) / (2 : ℝ)^bits := by
  have hnum : 0 < v.num := Rat.num_pos.mpr hv
  have habs : (v.num.natAbs : ℤ) = v.num := Int.natAbs_of_nonneg hnum.le
  have hA : 0 < v.num.natAbs := by exact_mod_cast (show 0 < (v.num.natAbs : ℤ) by rwa [habs])
  have hvQ : (v.num.natAbs : ℚ)/(v.den : ℚ) = v := by
    rw [← Int.cast_natCast, habs]
    exact v.num_div_den
  have hvR := congrArg (fun v : ℚ => (v : ℝ)) hvQ
  push_cast at hvR
  obtain ⟨hl, hu, _⟩ := DyadicSqrtEnclosure.enclose_positive_spec hA v.pos bits
  simp only [DyadicSqrtEnclosure.enclose, if_neg hA.ne', Rat.cast_div, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one, hvR] at hl hu
  exact ⟨hl, hu⟩

/-- Both endpoints use one denominator. The lower numerator and the
exponent can be passed directly as the F.3 dyadic weight record. -/
structure WeightInterval where
  lowerNumerator : ℕ
  upperNumerator : ℕ
  bits : ℕ

def WeightInterval.lower (out : WeightInterval) : ℚ :=
  (out.lowerNumerator : ℚ) / (2 : ℚ)^out.bits

def WeightInterval.upper (out : WeightInterval) : ℚ :=
  (out.upperNumerator : ℚ) / (2 : ℚ)^out.bits

/-- Clip the supplied fingerprint bracket before evaluating the two
decreasing weight endpoints. Clip the results on the shared output grid. -/
def evaluate (p : ℕ) (eps K lo hi : ℚ) (bits : ℕ) : WeightInterval :=
  let c := strength p eps K
  let r := bits+2
  let low := rootIndex (squaredWeight c (min hi (1/4))) r
  let high := rootIndex (squaredWeight c (max lo 0)) r + 1
  ⟨max (2^bits) low, min (2^(bits+1)) high, r⟩


private theorem model_brackets (c f : ℚ) (hc : 0 ≤ c) (r : ℕ) :
    let m := rootIndex (squaredWeight c f) r
    (m : ℝ)/(2 : ℝ)^r ≤ modelWeight (c : ℝ) (f : ℝ) ∧
      modelWeight (c : ℝ) (f : ℝ) < ((m : ℝ)+1)/(2 : ℝ)^r := by
  have hq : 0 < squaredWeight c f := by unfold squaredWeight; positivity
  simpa only [modelWeight, realDen, squaredWeight, Rat.cast_div, Rat.cast_one,
    Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_pow] using
    rootIndex_brackets (squaredWeight c f) hq r

/-- From a certified input fingerprint bracket, compute a dyadic enclosure
of the actual reference weight. The width hypothesis is on the clipped
fingerprint, and requires half of one requested weight-grid unit. -/
theorem evaluate_spec {p n : ℕ} {eps K : ℚ} (heps : 0 < eps) (hK : 0 < K)
    (j : Fin n) (lo hi : ℚ) (bits : ℕ)
    (hlo : (lo : ℝ) ≤ BosRead.fingerprint (j.val+1))
    (hhi : BosRead.fingerprint (j.val+1) ≤ (hi : ℝ))
    (hwidth : min hi (1/4) - max lo 0 ≤ 1/(2 : ℚ)^(bits+1)) :
    let out := evaluate p eps K lo hi bits
    let w := ReferenceMomentWeights.momentWeights p eps K n j
    out.bits = bits+2 ∧
      (1/4 ≤ (out.lower : ℝ) ∧ (out.upper : ℝ) ≤ 1/2) ∧
      ((out.lower : ℝ) ≤ w ∧ w ≤ (out.upper : ℝ)) ∧
      (out.upper : ℝ) - (out.lower : ℝ) ≤ 1/(2 : ℝ)^bits := by
  let c := strength p eps K
  let l := max lo 0
  let u := min hi (1/4)
  let r := bits+2
  let P := (2 : ℝ)^r
  let mL := rootIndex (squaredWeight c u) r
  let mU := rootIndex (squaredWeight c l) r
  let out := evaluate p eps K lo hi bits
  let w := ReferenceMomentWeights.momentWeights p eps K n j
  let f := BosRead.fingerprint (j.val+1)
  have hP : 0 < P := by dsimp [P]; positivity
  have hl : 0 ≤ (l : ℝ) := by dsimp [l]; rw [Rat.cast_max, Rat.cast_zero]; exact le_max_right _ _
  have hu : (u : ℝ) ≤ 1/4 := by
    dsimp [u]
    rw [Rat.cast_min, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact min_le_right _ _
  have hlF : (l : ℝ) ≤ f := by
    dsimp only [l]
    rw [Rat.cast_max, Rat.cast_zero]
    exact max_le hlo (BosBounds.fingerprint_nonneg _)
  have hFu : f ≤ (u : ℝ) := by
    dsimp only [u]
    rw [Rat.cast_min, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact le_min hhi (BosBounds.fingerprint_lt_quarter _).le
  have hlu : (l : ℝ) ≤ (u : ℝ) := hlF.trans hFu
  obtain ⟨hcQ, hcQ1⟩ := strength_bounds p (K := K) heps
  have hc : (0 : ℝ) ≤ c := by exact_mod_cast hcQ
  have hc1 : (c : ℝ) ≤ 1/2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hcQ1
    push_cast at h
    exact h
  have hw : w = modelWeight (c : ℝ) f := reference_eq_model p heps hK (j.val+1)
  have hwRange : w ∈ Set.Icc (1/3 : ℝ) (1/2) :=
    ReferenceMomentWeights.weight_interval heps hK j
  obtain ⟨hmL, hmLnext⟩ := model_brackets c u hcQ r
  obtain ⟨hmU, hmUnext⟩ := model_brackets c l hcQ r
  have hgridL : (2 : ℝ)^bits/P = 1/4 := by
    dsimp [P, r]
    rw [pow_add]
    norm_num
    field_simp
  have hgridU : (2 : ℝ)^(bits+1)/P = 1/2 := by
    dsimp [P, r]
    rw [pow_add, pow_add]
    norm_num
    field_simp
    ring
  have houtL : (out.lower : ℝ) = max (1/4) ((mL : ℝ)/P) := by
    change ((((max (2^bits) mL : ℕ) : ℚ) / (2 : ℚ)^r : ℚ) : ℝ) = _
    push_cast
    rw [← max_div_div_right hP.le, hgridL]
  have houtU : (out.upper : ℝ) = min (1/2) (((mU : ℝ)+1)/P) := by
    change ((((min (2^(bits+1)) (mU+1) : ℕ) : ℚ) / (2 : ℚ)^r : ℚ) : ℝ) = _
    push_cast
    rw [← min_div_div_right hP.le, hgridU]
  have hmodelL := model_mono hc (BosBounds.fingerprint_nonneg (j.val+1)) hFu
  have hmodelU := model_mono hc hl hlF
  have hchange := model_width hc hc1 hl hlu hu
  have hwidthR : (u : ℝ) - (l : ℝ) ≤ 1/(2 : ℝ)^(bits+1) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hwidth
    push_cast at h
    dsimp only [u, l]
    push_cast
    exact h
  have hdiffU : ((mU : ℝ)+1)/P - modelWeight (c : ℝ) (l : ℝ) ≤ 1/P := by
    change (mU : ℝ)/P ≤ _ at hmU
    rw [add_div]
    linarith
  have hdiffL : modelWeight (c : ℝ) (u : ℝ) - (mL : ℝ)/P ≤ 1/P := by
    change _ < ((mL : ℝ)+1)/P at hmLnext
    rw [add_div] at hmLnext
    linarith
  have hunits : 1/P + 1/P + 1/(2 : ℝ)^(bits+1) = 1/(2 : ℝ)^bits := by
    dsimp [P, r]
    rw [pow_add, pow_add]
    norm_num
    field_simp
    ring
  change out.bits = bits+2 ∧ _
  rw [houtL, houtU]
  refine ⟨rfl, ⟨le_max_left _ _, min_le_left _ _⟩, ⟨?_, ?_⟩, ?_⟩
  · exact max_le (by linarith [hwRange.1]) (hmL.trans (hmodelL.trans_eq hw.symm))
  · exact le_min hwRange.2 (hw.trans_le (hmodelU.trans hmUnext.le))
  · linarith only [min_le_right (1/2 : ℝ) (((mU : ℝ)+1)/P), le_max_right (1/4 : ℝ) ((mL : ℝ)/P),
      hdiffU, hdiffL, hchange, hwidthR, hunits]

/-- Read the position's fingerprint record and use the G.3 weight request. -/
def scheduled {n : ℕ} (p : ℕ) (eps K : ℚ) (fingerprints : Fin n → ℚ × ℚ)
    (j : Fin n) : WeightInterval :=
  evaluate p eps K (fingerprints j).1 (fingerprints j).2 (ParameterEvaluationPrecision.weightBits p n)

/-- The selected lower grid point is the one-sided F.3 weight approximation. -/
theorem scheduled_spec {p n : ℕ} (hp : 0 < p) {eps K : ℚ} (heps : 0 < eps) (hK : 0 < K)
    (fingerprints : Fin n → ℚ × ℚ) (j : Fin n)
    (hlo : ((fingerprints j).1 : ℝ) ≤ BosRead.fingerprint (j.val+1))
    (hhi : BosRead.fingerprint (j.val+1) ≤ ((fingerprints j).2 : ℝ))
    (hwidth : min (fingerprints j).2 (1/4) - max (fingerprints j).1 0 ≤
      1/(2 : ℚ)^(ParameterEvaluationPrecision.weightBits p n+1)) :
    let out := scheduled p eps K fingerprints j
    let w := ReferenceMomentWeights.momentWeights p eps K n j
    let τ := DecodePrecisionSchedule.precision (ParameterEvaluationPrecision.weightBits p n)
    out.bits = ParameterEvaluationPrecision.weightBits p n+2 ∧
      (out.lower : ℝ) ∈ Set.Icc (1/4 : ℝ) (1/2) ∧
      0 ≤ w - (out.lower : ℝ) ∧ w - (out.lower : ℝ) ≤ τ ∧
      τ ≤ DecodePrecisionSchedule.precision (DecodePrecisionSchedule.coefficientBits n) /
        (192 * (n : ℝ) * ((2 / (1/(640*(p : ℝ)*((n : ℝ)+2)^5)))^(n-1)+1)) := by
  let b := ParameterEvaluationPrecision.weightBits p n
  obtain ⟨hbits, hrange, hin, hgap⟩ := evaluate_spec (p := p) heps hK j
    (fingerprints j).1 (fingerprints j).2 b hlo hhi hwidth
  have hτ : DecodePrecisionSchedule.precision b = 1/(2 : ℝ)^b := by
    rw [DecodePrecisionSchedule.precision, zpow_neg, zpow_natCast, ← one_div]
  exact ⟨hbits, ⟨hrange.1, hin.1.trans (hin.2.trans hrange.2)⟩, sub_nonneg.mpr hin.1,
    ((sub_le_sub_right hin.2 _).trans hgap).trans_eq hτ.symm,
    (ParameterEvaluationPrecision.requests_fit hp (Nat.zero_lt_of_lt j.isLt)).2.2.2.2⟩

#print axioms evaluate_spec
#print axioms scheduled_spec

-- Coarse precision still respects the two-bit minimum grid.
#guard (evaluate 1 1 1 0 0 0).lower == 1/2
#guard (evaluate 1 1 1 0 0 0).upper == 1/2
#guard (evaluate 1 1 1 (1/4) (1/4) 2).lower == 7/16
#guard (evaluate 1 1 1 (1/4) (1/4) 2).upper == 1/2
#guard (evaluate 1 1 1 (-1) 1 0).lower == 1/4
-- The sole scheduled position reads the given fingerprint record.
#guard (scheduled 1 1 1 (fun _ : Fin 1 => (0, 0)) 0).bits ==
    ParameterEvaluationPrecision.weightBits 1 1 + 2

-- The first input position is nonempty even for a single-bit prompt.
example :
    let out := evaluate 1 1 1 0 (1/4) 0
    (out.lower : ℝ) ≤ ReferenceMomentWeights.momentWeights 1 1 1 1 (0 : Fin 1) ∧
      ReferenceMomentWeights.momentWeights 1 1 1 1 (0 : Fin 1) ≤ (out.upper : ℝ) := by
  exact (evaluate_spec (p := 1) (eps := 1) (K := 1) (by norm_num) (by norm_num)
    (0 : Fin 1) 0 (1/4) 0
    (by simpa using BosBounds.fingerprint_nonneg 1)
    (by simpa using (BosBounds.fingerprint_lt_quarter 1).le)
    (by norm_num)).2.2.1

end Coconut.DyadicMomentWeightEvaluation
