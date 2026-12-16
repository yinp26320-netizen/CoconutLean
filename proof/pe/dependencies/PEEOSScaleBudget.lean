import PEEOSReferenceLoad
import PEFirstBlockError

/-! B.26–B.29. The concrete reference read at EOS satisfies the paper's
initial inverse-square scale bound with a fixed gain. The subsequent
pure-computation estimate consumes the logical moment bounds of A.7. -/
namespace CoconutDecember.PEEOSScaleBudget

open A7 PECleanup PEEOSReferenceLoad
open scoped BigOperators

noncomputable section

/-- B.14's concrete binary stack has magnitude at most one for B≥3.
In particular this holds for B=2m+2 when the tape alphabet has m≥2. -/
theorem stackEncoding_bounds {n : ℕ} (B : ℝ) (hB : 3 ≤ B) (w : Fin n → Bool) :
    0 ≤ PEGeometricReference.stackEncoding B w ∧
      PEGeometricReference.stackEncoding B w ≤ 1 := by
  open PEGeometricReference in
  have hB0 : 0 < B := by linarith
  have hd (b : Bool) : 0 ≤ digit b ∧ digit b ≤ 2 := by cases b <;> norm_num [digit]
  have hden : 0 ≤ denominator B n := by unfold denominator; positivity
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hd _).1 (by positivity)), ?_⟩
  calc
    _ ≤ (2*B⁻¹) * denominator B n := by
      rw [stackEncoding, denominator, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd _).2 (by positivity))
        (by positivity)
    _ ≤ (1-B⁻¹) * denominator B n := by
      apply mul_le_mul_of_nonneg_right _ hden
      simp only [← one_div, ← mul_div_assoc]
      have hinv : (1 : ℝ)/B + 2/B ≤ 1 := by
        rw [← add_div, div_le_iff₀ hB0]
        linarith
      linarith
    _ ≤ 1 := by rw [denominator_telescope]; linarith [pow_nonneg (inv_nonneg.mpr hB0.le) n]

variable {p : ℕ}

/-- B.16 at EOS, with the three nonzero half-vector positions exposed. -/
theorem eosHalf_moment (hp : 5 ≤ p) (uN uB : ℝ) :
    halfMoment (eosHalf hp uN uB) = (1+uN^2+uB^2)/(p : ℝ) := by
  unfold halfMoment
  have hsq (i : Fin p) : (eosHalf hp uN uB i)^2 =
      unit (eosSlot hp) i + uN^2 * unit (obsNSlot hp) i + uB^2 * unit (obsBSlot hp) i := by
    by_cases h0 : i = eosSlot hp
    · subst i
      simp [eosHalf, unit, PEBirthRange.observations, eosSlot, obsNSlot, obsBSlot]
    by_cases hN : i = obsNSlot hp
    · subst i
      simp [eosHalf, unit, PEBirthRange.observations, eosSlot, obsNSlot, obsBSlot]
    by_cases hB : i = obsBSlot hp
    · subst i
      simp [eosHalf, unit, PEBirthRange.observations, eosSlot, obsNSlot, obsBSlot]
    simp [eosHalf, unit, PEBirthRange.observations, h0, hN, hB]
  simp [hsq, unit, Finset.sum_add_distrib]

theorem eosHalf_moment_le (hp : 5 ≤ p) (uN uB : ℝ)
    (hN : 0 ≤ uN ∧ uN ≤ 1) (hB : 0 ≤ uB ∧ uB ≤ 1) :
    halfMoment (eosHalf hp uN uB) ≤ 3/(p : ℝ) := by
  rw [eosHalf_moment]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  have hN' := mul_nonneg hN.1 (sub_nonneg.mpr hN.2)
  have hB' := mul_nonneg hB.1 (sub_nonneg.mpr hB.2)
  nlinarith only [hN', hB', hN.2, hB.2]

/-- The slots that carry the nonzero entries of the EOS INIT state.
Their injectivity states that these program fields are physically distinct. -/
def initSlots (l : Layout p) (q0 init : Fin p) : Fin 5 → Fin p :=
  ![l.carrier, q0, init, l.accept, l.rightStack]

private theorem abs_basisCombination_le {q : ℕ} (slots : Fin q → Fin p)
    (hinj : Function.Injective slots) (c : Fin q → ℝ) (hc : ∀ j, |c j| ≤ 1) (i : Fin p) :
    |∑ j, c j * unit (slots j) i| ≤ 1 := by
  by_cases hi : ∃ j, slots j = i
  · obtain ⟨j, hj⟩ := hi
    subst i
    have hsum : (∑ k, c k * unit (slots k) (slots j)) = c j := by
      calc
        _ = ∑ k, if k = j then c k else 0 := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases h : k = j
          · subst k
            simp [unit]
          · have hs : slots j ≠ slots k := fun eq => h (hinj eq.symm)
            simp [unit, h, hs]
        _ = _ := by simp
    simpa only [hsum] using hc j
  · apply (le_of_eq ?_).trans zero_le_one
    have he (j : Fin q) : i ≠ slots j := fun eq => hi ⟨j, eq.symm⟩
    simp [unit, he]

theorem initState_moment_le (hp : 5 ≤ p) (l : Layout p) (q0 init : Fin p)
    (S : ℝ) (hS : |S| ≤ 1) (hslots : Function.Injective (initSlots l q0 init)) :
    halfMoment (initialState (initTag l q0 init) (unit l.rightStack) S) ≤ 1 := by
  let c : Fin 5 → ℝ := ![1,1,1,(if q0 ∈ l.accepting then 1 else 0),S]
  have hc (j : Fin 5) : |c j| ≤ 1 := by
    fin_cases j <;> simp [c, hS]
    split_ifs <;> norm_num
  have hc_state (i : Fin p) :
      initialState (initTag l q0 init) (unit l.rightStack) S i =
        ∑ j, c j * unit (initSlots l q0 init j) i := by
    simp [initialState, initTag, initSlots, c, Fin.sum_univ_succ]
    ring
  unfold halfMoment
  apply (div_le_iff₀ (show (0 : ℝ) < p by exact_mod_cast (show 0 < p by omega))).2
  simp only [one_mul]
  calc
    _ ≤ ∑ _ : Fin p, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hc_state]
      have ha := abs_basisCombination_le (initSlots l q0 init) hslots c hc i
      simpa using sq_le_sq.mpr (show |∑ j, c j * unit (initSlots l q0 init j) i| ≤ |(1:ℝ)| by
        simpa using ha)
    _ = _ := by simp

/-- The exact identity in B.26, before using any moment majorants. -/
theorem load_inverseSquare (eps K uB μraw μinit : ℝ) (heps : 0 < eps)
    (hK : 0 < K) (huB : 0 < uB) (hr : 0 ≤ μraw) (hs : 0 ≤ μinit) :
    let lambdaN := scale eps 1 1 μraw
    let κ := scale eps 1 (lambdaN * K * uB) μinit
    κ⁻¹^2 = μinit + eps * (μraw + eps)/(K^2*uB^2) := by
  let lambdaN := scale eps 1 1 μraw
  have hlambdaN : 0 < lambdaN := by unfold lambdaN scale; positivity
  have hi := invSq_scale eps 1 1 μraw heps zero_lt_one zero_lt_one hr
  change lambdaN⁻¹^2 = _ at hi
  simp only [one_pow, inv_one, mul_one, div_one] at hi
  have hm : (lambdaN*K*uB)⁻¹^2 = lambdaN⁻¹^2/(K^2*uB^2) := by
    field_simp [hlambdaN.ne', hK.ne', huB.ne']
  change (scale eps 1 (lambdaN*K*uB) μinit)⁻¹^2 = _
  rw [invSq_scale eps 1 _ μinit heps zero_lt_one (by positivity) hs, one_pow, div_one, hm, hi]
  ring

private theorem halfMoment_nonneg (v : V p) : 0 ≤ halfMoment v := by
  unfold halfMoment
  positivity

/-- The four rational thresholds in B.28, with `Craw = 3/p`. -/
def gainThresholdSq (p : ℕ) (eps B : ℚ) : ℚ :=
  max (eps*(3/(p:ℚ)+eps)/((B-1)/B)^2)
    (max (4*eps) (max (4*eps*(2/(p:ℚ)+eps)) (eps*(2+16*(1+eps)))))

/-- A sufficient positive integer chosen once for the model. Its choice
does not depend on the input, deadline, or trajectory. -/
def fixedGain (p : ℕ) (eps B : ℚ) : ℕ := max 1 ⌈gainThresholdSq p eps B⌉₊

theorem fixedGain_pos (p : ℕ) (eps B : ℚ) : 0 < fixedGain p eps B :=
  (show (0:ℕ) < 1 by decide).trans_le (le_max_left _ _)

theorem fixedGain_B28 (p : ℕ) (eps B : ℚ) :
    gainThresholdSq p eps B ≤ ((fixedGain p eps B : ℕ) : ℚ)^2 := by
  have hK1 : (1:ℚ) ≤ (fixedGain p eps B : ℚ) := by
    exact_mod_cast (show 1 ≤ fixedGain p eps B from le_max_left _ _)
  calc
    _ ≤ (⌈gainThresholdSq p eps B⌉₊ : ℚ) := Nat.le_ceil _
    _ ≤ (fixedGain p eps B : ℚ) := by
      exact_mod_cast (show ⌈gainThresholdSq p eps B⌉₊ ≤ fixedGain p eps B from le_max_right _ _)
    _ ≤ _ := by simpa only [pow_two, one_mul] using
      mul_le_mul_of_nonneg_right hK1 (zero_le_one.trans hK1)

theorem fixedGain_loading_condition (p : ℕ) (eps B : ℚ) (hB : 1 < B) :
    (eps : ℝ)*(3/(p:ℝ)+(eps:ℝ)) ≤ (fixedGain p eps B : ℝ)^2 *
      (((B:ℝ)-1)/(B:ℝ))^2 := by
  have hAnchor : 0 < ((B-1)/B : ℚ) := by positivity
  have hG : eps*(3/(p:ℚ)+eps)/((B-1)/B)^2 ≤ ((fixedGain p eps B : ℕ) : ℚ)^2 :=
    (le_max_left _ _).trans (fixedGain_B28 p eps B)
  have h := (Rat.cast_le (K := ℝ)).2 ((div_le_iff₀ (sq_pos_of_pos hAnchor)).mp hG)
  push_cast at h
  exact h

theorem fixedGain_pure_conditions (p : ℕ) (eps B : ℚ) (heps : 0 < eps) :
    4*(eps:ℝ) ≤ (fixedGain p eps B : ℝ)^2 ∧
      4*(eps:ℝ)^2 ≤ (fixedGain p eps B : ℝ)^2 := by
  have hb := fixedGain_B28 p eps B
  simp only [gainThresholdSq, max_le_iff] at hb
  obtain ⟨_,h₁,h₂,_⟩ := hb
  have h₃ : 4*eps^2 ≤ (fixedGain p eps B : ℚ)^2 := by
    apply LE.le.trans _ h₂
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  constructor
  · have h := (Rat.cast_le (K := ℝ)).2 h₁
    push_cast at h
    exact h
  · have h := (Rat.cast_le (K := ℝ)).2 h₃
    push_cast at h
    exact h

/-- Convert the paper's invariant on inverse-square scale to B.29's lower
bound on the physical carrier. -/
theorem carrier_lower_of_inverseSquare (κ : ℝ) (hκ : 0 < κ) (hκ2 : κ⁻¹^2 ≤ 2) :
    1 / Real.sqrt 2 ≤ κ := by
  have hi := Real.le_sqrt_of_sq_le hκ2
  have hmul := mul_le_mul_of_nonneg_right hi hκ.le
  rw [inv_mul_cancel₀ hκ.ne'] at hmul
  exact (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).2 (by simpa only [mul_comm] using hmul)

/-- Concrete B.24 and B.26. The gain hypothesis is the first inequality
in B.28. It uses `3/p` as the fixed raw moment majorant. -/
theorem prompt_reference_load_margin {n : ℕ} (hp : 5 ≤ p) (l : Layout p)
    (q0 init : Fin p) (w : Fin n → Bool) (m B eps K : ℝ)
    (hm : 2 ≤ m) (hB : 3 ≤ B) (heps : 0 < eps) (hK : 0 < K)
    (hslots : Function.Injective (initSlots l q0 init))
    (hgain : eps * (3/(p : ℝ) + eps) ≤ K^2 * ((B-1)/B)^2) :
    let u := PEGeometricReference.observations m B w
    let S := PEGeometricReference.stackEncoding B w
    let s := initialState (initTag l q0 init) (unit l.rightStack) S
    let lambdaN := scale eps 1 1 (halfMoment (eosHalf hp u.1 u.2))
    let κ := scale eps 1 (lambdaN*K*u.2) (halfMoment s)
    readBlock hp l q0 init eps K m (PEGeometricReference.offset B (n+1)) u.1 u.2 = κ • pair s ∧
      0 < κ ∧ κ⁻¹^2 ≤ 2 := by
  let u := PEGeometricReference.observations m B w
  let S := PEGeometricReference.stackEncoding B w
  let s := initialState (initTag l q0 init) (unit l.rightStack) S
  let v := eosHalf hp u.1 u.2
  let lambdaN := scale eps 1 1 (halfMoment v)
  let κ := scale eps 1 (lambdaN * K * u.2) (halfMoment s)
  have hB1 : 1 < B := by linarith
  have hAnchor : 0 < (B-1)/B := by positivity
  obtain ⟨hN0,hN1,hB0,hBu,_⟩ := PEGeometricReference.eos_observation_bounds m B hm hB1 w
  have hu : 0 < u.2 := hAnchor.trans_le hB0
  obtain ⟨hload,hκ⟩ := prompt_reference_load hp l q0 init w m B eps K hm hB1 heps hK
  have hs := initState_moment_le hp l q0 init S (by
    obtain ⟨hSL,hSU⟩ := stackEncoding_bounds B hB w
    exact (abs_of_nonneg hSL).trans_le hSU) hslots
  have hv := eosHalf_moment_le hp u.1 u.2 ⟨hN0,hN1⟩ ⟨hu.le,hBu⟩
  have he := load_inverseSquare eps K u.2 (halfMoment v) (halfMoment s) heps hK hu
    (halfMoment_nonneg v) (halfMoment_nonneg s)
  change κ⁻¹^2 = _ at he
  have hratio : eps * (halfMoment v + eps)/(K^2*u.2^2) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add hv le_rfl) heps.le).trans
      (hgain.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hAnchor.le hB0 2) (sq_nonneg K)))
  exact ⟨hload,hκ,by rw [he]; linarith only [hs, hratio]⟩

/-- B.3's pure computation recurrence. A.7 supplies the two half-moment
bounds when this is applied to the reference target layers. -/
theorem pureCompute_margin [NeZero p] (v w : V p) (eps K κ : ℝ)
    (heps : 0 < eps) (hK : 0 < K) (hκ : 0 < κ)
    (hv : halfMoment v ≤ 1) (hw : halfMoment w ≤ 1)
    (hg : 4*eps ≤ K^2) (hge : 4*eps^2 ≤ K^2) (hκ2 : κ⁻¹^2 ≤ 2) :
    let κ' := scale eps 1 (scale eps K κ (halfMoment v)) (halfMoment w)
    κ'⁻¹^2 ≤ 5/4 + κ⁻¹^2/4 ∧ κ'⁻¹^2 ≤ 2 := by
  dsimp only
  rw [doublePostLN_A5 v w eps K κ heps hK hκ]
  have h₁ : eps/K^2 ≤ 1/4 := (div_le_iff₀ (by positivity)).2 (by linarith only [hg])
  have h₂ : eps/K^2*eps ≤ 1/4 := by
    rw [div_mul_eq_mul_div, ← pow_two]
    exact (div_le_iff₀ (by positivity)).2 (by linarith only [hge])
  have ha := mul_le_mul_of_nonneg_left hv (show 0 ≤ eps/K^2 by positivity)
  have hb := mul_le_mul_of_nonneg_right h₂ (sq_nonneg κ⁻¹)
  have h : halfMoment w + eps/K^2 * (halfMoment v + eps * κ⁻¹^2) ≤
      5/4 + κ⁻¹^2/4 := by
    rw [mul_add, ← mul_assoc]
    linarith only [hw, ha, h₁, hb]
  exact ⟨h,h.trans (by linarith only [hκ2])⟩

/-- The same length-independent gain works for the actual numerical read
and the exact B.24 load witness with the B.29 scale margin. -/
theorem eosOnline_fixedGain_loading {n L : ℕ} (hp : 5 ≤ p)
    (plan : PEGeometricPrefix.Plan p L) (w : Fin n → Bool) (B Cpe : ℚ)
    (l : Layout p) (q0 init : Fin p) (eps : ℚ)
    (hB : 3 ≤ B) (hCpe : 1 ≤ Cpe) (hr : 0 < plan.r) (hpSq : p = plan.r^2)
    (hm : 2 ≤ plan.m) (heps : 0 < eps) (hmax : p+p ≤ plan.dmax)
    (hC : 1 ≤ plan.C (n+2)) (hM : ∀ i : Fin L, 1 ≤ plan.M (n+2) i)
    (hR : 0 ≤ plan.radius (n+2)) (hslots : Function.Injective (initSlots l q0 init)) :
    let K := (fixedGain p eps B : ℚ)
    let δ : ℝ := 1 / (2:ℝ)^(plan.a*(n+2)^2)
    let s := initialState (initTag l q0 init) (unit l.rightStack)
      (PEGeometricReference.stackEncoding (B : ℝ) w)
    ∃ κ : ℝ, 0 < κ ∧ κ⁻¹^2 ≤ 2 ∧
      dist (I10.realVector (PEGeometricOnline.eosOnline hp plan w B Cpe l q0 init eps K).2)
        (WithLp.toLp 2 (κ • pair s)) ≤
        (PEFirstBlockError.concreteErrorGain hp plan.r eps K plan.m l q0 init : ℝ) * δ := by
  let K := (fixedGain p eps B : ℚ)
  have hB1 : 1 < B := lt_of_lt_of_le (by norm_num) hB
  have hK : 0 < (fixedGain p eps B : ℝ) := by exact_mod_cast fixedGain_pos p eps B
  have hRef := prompt_reference_load_margin hp l q0 init w (plan.m : ℝ) (B : ℝ)
    (eps : ℝ) (fixedGain p eps B : ℝ) (by exact_mod_cast hm) (by exact_mod_cast hB)
    (by exact_mod_cast heps) hK hslots (fixedGain_loading_condition p eps B hB1)
  have hOut := PEFirstBlockError.eosOnline_firstBlock_dyadic_error hp plan w B Cpe l q0 init eps K
    hB1 hCpe hr hpSq hm heps hmax hC hM hR
  dsimp only at hRef hOut ⊢
  have hcast : (K : ℝ) = (fixedGain p eps B : ℝ) := by simp [K]
  rw [hcast, hRef.1] at hOut
  exact ⟨_, hRef.2.1, hRef.2.2, hOut⟩

#guard fixedGain 16 1 8 = 34

#print axioms stackEncoding_bounds
#print axioms eosHalf_moment
#print axioms eosHalf_moment_le
#print axioms initState_moment_le
#print axioms load_inverseSquare
#print axioms fixedGain_B28
#print axioms fixedGain_loading_condition
#print axioms fixedGain_pure_conditions
#print axioms carrier_lower_of_inverseSquare
#print axioms prompt_reference_load_margin
#print axioms pureCompute_margin
#print axioms eosOnline_fixedGain_loading

end
end CoconutDecember.PEEOSScaleBudget
