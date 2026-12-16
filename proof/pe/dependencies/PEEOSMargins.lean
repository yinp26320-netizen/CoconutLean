import PEFirstFeedback

/-! B.4 and K, pp.52 and 135: turn two EOS coordinate error bounds into
the cleanup conditions and quantitative handoff bounds. -/
namespace CoconutDecember.PEEOSMargins
open scoped BigOperators
open A7 PECleanup PEFirstFeedback J1
noncomputable section

variable {p : ℕ}

/-- A rational lower bound for the reference carrier after the cleanup
block's first LayerNorm. The assumptions are the reference scale margin
of B.3 and the legal boundary moment of A.7. -/
theorem reference_entrance_scale (eps κ moment : ℝ)
    (hε : 0 < eps) (hκ : 0 < κ) (hm : 0 ≤ moment) (hm1 : moment ≤ 1)
    (hκ2 : κ⁻¹ ^ 2 ≤ 2) :
    1 / (2 + 2*eps) ≤ scale eps 1 κ moment := by
  let u := scale eps 1 κ moment
  have hu : 0 < u := by
    dsimp [u, scale]
    exact mul_pos zero_lt_one (div_pos hκ (Real.sqrt_pos.2 (by positivity)))
  have hsq := invSq_scale eps 1 κ moment hε zero_lt_one hκ hm
  change u⁻¹ ^ 2 = _ at hsq
  simp only [one_pow, div_one] at hsq
  have hsq' : u⁻¹ ^ 2 ≤ 1 + 2*eps := by
    rw [hsq]
    nlinarith only [hm1, mul_le_mul_of_nonneg_left hκ2 hε.le]
  have hden : 0 < 2 + 2*eps := by positivity
  have hrec : u⁻¹ ≤ 2 + 2*eps := by
    by_contra! h
    have hpow := pow_lt_pow_left₀ h hden.le (by norm_num : (2:ℕ) ≠ 0)
    nlinarith only [hpow, hsq', hε, sq_nonneg eps]
  apply (div_le_iff₀ hden).2
  calc
    (1 : ℝ) = u⁻¹*u := (inv_mul_cancel₀ hu.ne').symm
    _ ≤ (2+2*eps)*u := mul_le_mul_of_nonneg_right hrec hu.le
    _ = u*(2+2*eps) := mul_comm _ _

/-- Choose one rational handoff target from the model's ε and number of
control slots. The same target supplies the entrance and output margins. -/
def handoffTarget (eps : ℚ) (controlCount : ℕ) : ℚ :=
  min (1/4) ((1 / (2 + 2*eps)) / (32 * ((controlCount : ℚ) + 1)))

theorem handoffTarget_bounds (eps : ℚ) (controlCount : ℕ) (h : ℝ)
    (heps : 0 < eps) (hh : 1 / (2 + 2*(eps : ℝ)) ≤ h) :
    0 < handoffTarget eps controlCount ∧
    (handoffTarget eps controlCount : ℝ) ≤ 1/4 ∧
    (handoffTarget eps controlCount : ℝ) ≤ h / (32 * ((controlCount : ℝ) + 1)) := by
  refine ⟨lt_min (by norm_num) (by positivity), ?_, ?_⟩
  · have hb : handoffTarget eps controlCount ≤ (1/4 : ℚ) := min_le_left _ _
    have hc := (Rat.cast_le (K := ℝ)).2 hb
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hc
  · have hb := min_le_right (1/4 : ℚ)
      ((1 / (2+2*eps)) / (32*((controlCount : ℚ)+1)))
    change handoffTarget eps controlCount ≤ _ at hb
    have hb' : (handoffTarget eps controlCount : ℝ) ≤
        (1 / (2+2*(eps : ℝ))) / (32*((controlCount : ℝ)+1)) := by
      exact_mod_cast hb
    exact hb'.trans (div_le_div_of_nonneg_right hh (by positivity))

/-- The full physical pre-FFN error bounds its half difference by the
same amount, even if the two numerical coordinates erred independently. -/
theorem halfDiff_error (z ref : V (p+p)) (ε : ℝ)
    (he : ∀ i, |z i - ref i| ≤ ε) (j : Fin p) :
    |halfDiff z j - halfDiff ref j| ≤ ε := by
  have h : halfDiff z j - halfDiff ref j =
      ((z (Fin.castAdd p j) - ref (Fin.castAdd p j)) -
        (z (Fin.natAdd p j) - ref (Fin.natAdd p j))) / 2 := by
    unfold halfDiff
    ring
  rw [h, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
  refine (abs_sub_le _ 0 _).trans ?_
  simp only [sub_zero, zero_sub, abs_neg]
  linarith [he (Fin.castAdd p j), he (Fin.natAdd p j)]

/-- The relevant part of the B.4 reference last-FFN input. The physical
reference is paired. Its half-vector has positive carrier, one active
target control, and the reference fields outside carrier/stacks/control/
ACCEPT already at their geometric target values. -/
structure Reference (l : Layout p) (q : Fin p) (ref : V p) : Prop where
  active : q ∈ l.controls
  positive : 0 < ref l.carrier
  control : ∀ j ∈ l.controls, ref j = if j = q then ref l.carrier else 0
  other : ∀ j, ¬kept l j → j ≠ l.accept → j ∉ l.controls →
    ref j = base l j * ref l.carrier

/-- If the exact EOS commit has the target fields, the first LayerNorm of
the added cleanup block preserves its shape and supplies a uniform positive
carrier at the last-FFN entrance. This leaves the preceding commit as the
reference-trajectory obligation. -/
theorem reference_after_layerNorm [NeZero p] (l : Layout p) (q : Fin p)
    (w : V p) (eps κ : ℝ) (hw : Reference l q w) (hone : w l.carrier = 1)
    (heps : 0 < eps) (hκ : 0 < κ) (hκ2 : κ⁻¹ ^ 2 ≤ 2) (hm : halfMoment w ≤ 1) :
    let v := halfDiff (PldrLlm.lnEps eps (fun _ => 1) (fun _ => 0)
      (κ • pair w))
    Reference l q v ∧ 1 / (2 + 2*eps) ≤ v l.carrier := by
  let t := scale eps 1 κ (halfMoment w)
  have hLN : PldrLlm.lnEps eps (fun _ => 1) (fun _ => 0) (κ • pair w) =
      t • pair w := paired_layerNorm w eps 1 κ
  dsimp only
  rw [hLN, halfDiff_scaled_pair]
  have ht : 1 / (2 + 2*eps) ≤ t :=
    reference_entrance_scale eps κ (halfMoment w) heps hκ
      (by unfold halfMoment; positivity) hm hκ2
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  refine ⟨⟨hw.active, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [Pi.smul_apply, smul_eq_mul, hone, mul_one] using htpos
  · intro j hj
    simp only [Pi.smul_apply, smul_eq_mul, hw.control j hj]
    split_ifs <;> simp
  · intro j hk ha hj
    simp only [Pi.smul_apply, smul_eq_mul, hw.other j hk ha hj]
    ring
  · simpa only [Pi.smul_apply, smul_eq_mul, hone, mul_one] using ht

/-- The actual input lands in each of the A.7 plateaus, including the
strict lower bound for the sum of the perturbed target control slots. -/
structure Plateaus (l : Layout p) (q : Fin p) (v : V p) : Prop where
  positive : 0 < v l.carrier
  total_gt : v l.carrier / 2 < total l v
  control : ∀ j ∈ l.controls,
    |v j - (if j = q then v l.carrier else 0)| ≤ v l.carrier / 8
  other : ∀ j, ¬kept l j → j ≠ l.accept → j ∉ l.controls →
    |v j - base l j * v l.carrier| < 2 * v l.carrier

theorem plateaus_of_half_error (l : Layout p) (q : Fin p) (v ref : V p) (ε : ℝ)
    (hr : Reference l q ref) (he : ∀ i, |v i - ref i| ≤ ε)
    (hε : ε ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1))) :
    Plateaus l q v := by
  let c : ℝ := l.controls.card
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hε' : ε * (32 * (c + 1)) ≤ ref l.carrier :=
    (le_div_iff₀ (by positivity)).1 hε
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (he l.carrier)
  have hprod := mul_nonneg hc hε0
  have hsmall : 32 * ε ≤ ref l.carrier := by nlinarith only [hε', hprod]
  have hcarrier := abs_le.mp (he l.carrier)
  have hh : 0 < v l.carrier := by linarith [hr.positive, hsmall]
  have htotref : total l ref = ref l.carrier := by
    unfold total
    calc
      _ = ∑ j : Fin p, if j = q then ref l.carrier else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ l.controls
        · simp [hj, hr.control j hj]
        · have hne : j ≠ q := fun eq => hj (eq ▸ hr.active)
          simp [hj, hne]
      _ = _ := by simp
  have htot : total l ref - total l v ≤ c * ε := by
    unfold total
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j : Fin p, if j ∈ l.controls then ε else 0 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j ∈ l.controls
        · simp only [hj, if_true]
          linarith [(abs_le.mp (he j)).1]
        · simp [hj]
      _ = c * ε := by simp [c, nsmul_eq_mul]
  rw [htotref] at htot
  have hT : v l.carrier/2 < total l v := by
    nlinarith only [htot, hcarrier.2, hε', hε0, hr.positive, hprod]
  refine ⟨hh, hT, ?_, ?_⟩
  · intro j hj
    by_cases hq : j = q
    · have heq := (hr.control j hj).trans (if_pos hq)
      have hb : |v j - v l.carrier| ≤ ε + ε := by
        calc
          _ ≤ |v j - ref j| + |ref j - v l.carrier| := abs_sub_le _ _ _
          _ ≤ ε + ε := by
            rw [heq, abs_sub_comm (ref l.carrier)]
            exact add_le_add (heq ▸ he j) (he _)
      rw [if_pos hq]
      exact hb.trans (by linarith [hcarrier.1, hsmall])
    · have hb := he j
      rw [hr.control j hj, if_neg hq] at hb
      simp only [hq, if_false]
      exact hb.trans (by linarith [hcarrier.1, hsmall])
  · intro j hk ha hj
    have hv := hr.other j hk ha hj
    by_cases hrun : j = l.run
    · rw [base, if_pos hrun, one_mul] at hv ⊢
      calc
        _ ≤ |v j - ref j| + |ref j - v l.carrier| := abs_sub_le _ _ _
        _ ≤ ε + ε := by
          rw [hv, abs_sub_comm (ref l.carrier)]
          exact add_le_add (hv ▸ he j) (he _)
        _ < _ := by linarith [hcarrier.1, hsmall, hh]
    · rw [base, if_neg hrun, zero_mul] at hv ⊢
      have hb := he j
      rw [hv] at hb
      exact hb.trans_lt (by linarith [hcarrier.1, hsmall, hh])

theorem plateaus_of_physical_error (l : Layout p) (q : Fin p) (z : V (p+p))
    (ref : V p) (ε : ℝ) (hr : Reference l q ref)
    (he : ∀ i, |z i - pair ref i| ≤ ε)
    (hε : ε ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1))) :
    Plateaus l q (halfDiff z) := by
  apply plateaus_of_half_error l q _ ref ε hr _ hε
  intro j
  have h := halfDiff_error z (pair ref) ε he j
  have hh : halfDiff (pair ref) j = ref j := by
    simp only [halfDiff, pair, Fin.append_left, Fin.append_right]
    ring
  simpa only [hh] using h

theorem Plateaus.leading_zero {l : Layout p} {q : Fin p} {z : V (p+p)}
    (hp : Plateaus l q (halfDiff z)) (K : ℝ) (s : ℕ) (den : {a : ℝ // 0 < a})
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val)
    (j : Fin p) (hj : j.val < 5) :
    stored l K z s den (Fin.castAdd p j) = 0 ∧
      stored l K z s den (Fin.natAdd p j) = 0 := by
  obtain ⟨hk, ha, hc, hr⟩ := leading_reserved l hlayout j hj
  have hv := hp.other j hk ha hc
  simp only [base, if_neg hr, zero_mul, sub_zero] at hv
  exact stored_reserved_zero l K z s den j ⟨hk, ha, hc, hr⟩ hp.positive hp.total_gt hv

/-- The common grid preserves a cleaned Boolean slot exactly relative
to the actual stored carrier. -/
theorem stored_boolean (l : Layout p) (K : ℝ) (z : V (p+p)) (s : ℕ)
    (den : {a : ℝ // 0 < a}) (j : Fin p) (b : Prop) [Decidable b]
    (hj : clean l (halfDiff z) j = if b then halfDiff z l.carrier else 0) :
    positive (stored l K z s den) j =
      if b then positive (stored l K z s den) l.carrier else 0 := by
  unfold positive
  by_cases hb : b
  · rw [if_pos hb] at hj ⊢
    exact stored_equal_carrier l K z s den j hj
  · rw [if_neg hb] at hj ⊢
    rw [stored_positive_half, hj, mul_zero, zero_div, roundDown_zero]

theorem Plateaus.stored_control {l : Layout p} {q : Fin p} {z : V (p+p)}
    (hp : Plateaus l q (halfDiff z)) (K : ℝ) (s : ℕ) (den : {a : ℝ // 0 < a})
    (j : Fin p) (hk : ¬kept l j) (ha : j ≠ l.accept) (hc : j ∈ l.controls) :
    PEFirstFeedback.positive (stored l K z s den) j =
      if j = q then PEFirstFeedback.positive (stored l K z s den) l.carrier else 0 := by
  apply stored_boolean
  simpa only [clean, hk, ha, hc, if_false, if_true] using
    controls_of_plateau l (halfDiff z) q hp.positive hp.control j hc

theorem Plateaus.stored_other {l : Layout p} {q : Fin p} {z : V (p+p)}
    (hp : Plateaus l q (halfDiff z)) (K : ℝ) (s : ℕ) (den : {a : ℝ // 0 < a})
    (j : Fin p) (hk : ¬kept l j) (ha : j ≠ l.accept) (hc : j ∉ l.controls) :
    PEFirstFeedback.positive (stored l K z s den) j =
      if j = l.run then PEFirstFeedback.positive (stored l K z s den) l.carrier else 0 := by
  apply stored_boolean
  rw [clean_other_plateau l _ j hk ha hc hp.positive hp.total_gt (hp.other j hk ha hc)]
  by_cases hrun : j = l.run <;> simp [base, hrun]

/-- The stack ratio estimate uses the actual stored carrier. The same
bound applies to an empty reference stack and permits signed errors. -/
theorem stack_ratio_error (x h κ S ε : ℝ) (hh : 1/4 ≤ h) (hS : |S| ≤ 1)
    (hx : |x - κ*S| ≤ ε) (he : |h - κ| ≤ ε) : |x/h - S| ≤ 8*ε := by
  have hh' : 0 < h := by linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans hx
  have hn : |x - h*S| ≤ 2*ε := by
    rw [show x - h*S = (x - κ*S) + (κ-h)*S by ring]
    calc
      _ ≤ |x - κ*S| + |(κ-h)*S| := abs_add_le _ _
      _ ≤ ε + ε := by
        rw [abs_mul, abs_sub_comm κ h]
        exact add_le_add hx ((mul_le_mul he hS (abs_nonneg _) hε).trans_eq (mul_one _))
      _ = _ := by ring
  rw [show x/h - S = (x - h*S)/h by field_simp, abs_div, abs_of_pos hh']
  apply (div_le_iff₀ hh').2
  exact hn.trans (by nlinarith only [mul_nonneg hε (sub_nonneg.mpr hh)])

/-- K's handoff requires the output estimate independently of the
pre-FFN error. These three coordinates suffice for the ratio bound. -/
theorem output_handoff (l : Layout p) (y : V (p+p)) (κ left right ε : ℝ)
    (hκ : 1/2 ≤ κ) (hε : ε ≤ 1/4) (hl : |left| ≤ 1) (hr : |right| ≤ 1)
    (hh : |positive y l.carrier - κ| ≤ ε)
    (hleft : |positive y l.leftStack - κ*left| ≤ ε)
    (hright : |positive y l.rightStack - κ*right| ≤ ε) :
    1/4 ≤ positive y l.carrier ∧
      |positive y l.leftStack / positive y l.carrier - left| ≤ 8*ε ∧
      |positive y l.rightStack / positive y l.carrier - right| ≤ 8*ε := by
  have hc : 1/4 ≤ positive y l.carrier := by linarith [(abs_le.mp hh).1]
  exact ⟨hc, stack_ratio_error _ _ κ _ _ hc hl hleft hh,
    stack_ratio_error _ _ κ _ _ hc hr hright hh⟩

/-- K's base case uses either stack's reference length. At EOS that length
is at most n, so the weighted error keeps four powers of B in reserve. -/
theorem initial_weighted_error (B target err : ℝ) (n len : ℕ)
    (hB : 1 ≤ B) (htarget : 0 ≤ target) (hLen : len ≤ n)
    (herr : err ≤ 8 * (target / B^(n+4))) :
    B^len * err ≤ 8 * target / B^4 := by
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one hB
  calc
    _ ≤ B^len * (8 * (target / B^(n+4))) :=
      mul_le_mul_of_nonneg_left herr (by positivity)
    _ ≤ B^n * (8 * (target / B^(n+4))) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hLen) (by positivity)
    _ = _ := by
      rw [pow_add]
      field_simp

/-- A positive stored carrier on the final dyadic grid must be at least
one unit; therefore its exact normalized value before the floor is as
well. This recovers the input required by stored_carrier_pos. -/
theorem prefloor_carrier_ge_unit (l : Layout p) (K : ℝ) (z : V (p+p)) (s : ℕ)
    (den : {a : ℝ // 0 < a}) (hz : 0 < positive (stored l K z s den) l.carrier) :
    (1 : ℝ) / 2^s ≤ K * halfDiff z l.carrier / den.val := by
  let u := K * halfDiff z l.carrier / den.val
  change 0 < stored l K z s den (Fin.castAdd p l.carrier) at hz
  rw [stored_positive_half, clean_preserves l _ _ (Or.inl rfl)] at hz
  change 0 < roundDown s u at hz
  have hp : (0:ℝ) < (2:ℝ)^s := by positivity
  have hf : (0:ℝ) < (⌊(2:ℝ)^s * u⌋ : ℝ) := by
    unfold roundDown at hz
    exact (lt_div_iff₀ hp).1 hz |>.trans_eq' (zero_mul _)
  have hfi : (0:ℤ) < ⌊(2:ℝ)^s * u⌋ := by exact_mod_cast hf
  have hf1 : (1:ℤ) ≤ ⌊(2:ℝ)^s * u⌋ := by omega
  have hf1' : (1:ℝ) ≤ (⌊(2:ℝ)^s * u⌋ : ℝ) := by exact_mod_cast hf1
  change (1 : ℝ) / 2^s ≤ u
  apply (div_le_iff₀ hp).2
  rw [mul_comm u]
  exact hf1'.trans (Int.floor_le ((2:ℝ)^s * u))

#print axioms halfDiff_error
#print axioms reference_entrance_scale
#print axioms handoffTarget_bounds
#print axioms reference_after_layerNorm
#print axioms plateaus_of_physical_error
#print axioms Plateaus.leading_zero
#print axioms Plateaus.stored_control
#print axioms Plateaus.stored_other
#print axioms stack_ratio_error
#print axioms output_handoff
#print axioms initial_weighted_error
#print axioms prefloor_carrier_ge_unit
end
end CoconutDecember.PEEOSMargins
