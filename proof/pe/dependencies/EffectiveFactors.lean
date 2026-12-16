import OnlineNormalize
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Rational substitutions in (I.9)–(I.11), pp. 125–127. The exact
same-query head inequality and LayerNorm Lipschitz inequality are upstream
analytic inputs to (I.4); this file bounds their scalar coefficients. -/

namespace CoconutDecember.I4
open scoped BigOperators

structure HeadBounds where
  aQ : ℚ
  aK : ℚ
  aV : ℚ
  Q : ℚ
  K : ℚ
  V : ℚ

def HeadBounds.Nonneg (H : HeadBounds) : Prop :=
  0 ≤ H.aQ ∧ 0 ≤ H.aK ∧ 0 ≤ H.aV ∧ 0 ≤ H.Q ∧ 0 ≤ H.K ∧ 0 ≤ H.V

def HeadBounds.G (H : HeadBounds) : ℚ := 1 + 2 * H.V * H.Q
def HeadBounds.D (H : HeadBounds) : ℚ :=
  H.aV + 2 * H.V * (H.K * H.aQ + H.Q * H.aK)

def HeadBounds.analyticG (H : HeadBounds) (σ : ℝ) : ℝ := 1 + 2 * H.V * σ * H.Q
def HeadBounds.analyticD (H : HeadBounds) (σ : ℝ) : ℝ :=
  H.aV + 2 * H.V * σ * (H.K * H.aQ + H.Q * H.aK)

theorem HeadBounds.G_bounds (H : HeadBounds) (h : H.Nonneg) (σ : ℝ) (hσ : σ ∈ Set.Icc 0 1) :
    0 ≤ H.analyticG σ ∧ H.analyticG σ ≤ (H.G : ℝ) := by
  obtain ⟨_, _, _, hQ, _, hV⟩ := h
  have hQ' : 0 ≤ (H.Q : ℝ) := by exact_mod_cast hQ
  have hV' : 0 ≤ (H.V : ℝ) := by exact_mod_cast hV
  have hσ0 : 0 ≤ σ := hσ.1
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hσ.2 (show 0 ≤ 2 * (H.V : ℝ) by positivity)) hQ'
  constructor
  · unfold HeadBounds.analyticG
    positivity
  · unfold HeadBounds.analyticG HeadBounds.G
    push_cast
    linarith only [hstep]

theorem HeadBounds.D_bounds (H : HeadBounds) (h : H.Nonneg) (σ : ℝ) (hσ : σ ∈ Set.Icc 0 1) :
    0 ≤ H.analyticD σ ∧ H.analyticD σ ≤ (H.D : ℝ) := by
  obtain ⟨hQ, hK, hV, hQr, hKr, hVr⟩ := h
  have hQ' : 0 ≤ (H.aQ : ℝ) := by exact_mod_cast hQ
  have hK' : 0 ≤ (H.aK : ℝ) := by exact_mod_cast hK
  have hV' : 0 ≤ (H.aV : ℝ) := by exact_mod_cast hV
  have hQr' : 0 ≤ (H.Q : ℝ) := by exact_mod_cast hQr
  have hKr' : 0 ≤ (H.K : ℝ) := by exact_mod_cast hKr
  have hVr' : 0 ≤ (H.V : ℝ) := by exact_mod_cast hVr
  have hσ0 : 0 ≤ σ := hσ.1
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hσ.2 (show 0 ≤ 2 * (H.V : ℝ) by positivity))
    (show 0 ≤ (H.K : ℝ) * (H.aQ : ℝ) + (H.Q : ℝ) * (H.aK : ℝ) by positivity)
  constructor
  · unfold HeadBounds.analyticD
    positivity
  · unfold HeadBounds.analyticD HeadBounds.D
    push_cast
    linarith only [hstep]

private theorem sqrt_sqsum_le_sum {h : ℕ} (x y : Fin h → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hxy : ∀ j, x j ≤ y j) :
    Real.sqrt (∑ j, (x j)^2) ≤ ∑ j, y j := by
  have hs : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ => hx j
  exact ((Real.sqrt_le_left hs).2
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hx i))).trans
    (Finset.sum_le_sum fun i _ => hxy i)

private theorem sqrt_nat_le (h : ℕ) : Real.sqrt (h : ℝ) ≤ h := by
  apply (Real.sqrt_le_left (by positivity)).2
  have hn : h ≤ h^2 := by cases h <;> simp [pow_two, Nat.mul_succ]
  exact_mod_cast hn

/-- I.5 uses max(1, ε⁻¹) in place of the real inverse square root. -/
theorem invSqrt_le_rational (eps : ℝ) (heps : 0 < eps) :
    1 / Real.sqrt eps ≤ max 1 (1 / eps) := by
  by_cases h : eps ≤ 1
  · apply (one_div_le_one_div_of_le heps ?_).trans (le_max_right _ _)
    apply Real.le_sqrt_of_sq_le
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right h heps.le
  · have hs : 1 ≤ Real.sqrt eps := by simpa using Real.sqrt_le_sqrt (le_of_not_ge h)
    exact ((one_div_le_one_div_of_le zero_lt_one hs).trans_eq (by simp)).trans (le_max_left _ _)

def residualGain (w1 w2 : ℚ) : ℚ := 1 + w2 * w1
def twoNormGain (eps w1 w2 : ℚ) : ℚ := residualGain w1 w2 / eps

def upperA {h : ℕ} (eps o w1 w2 : ℚ) (H : Fin h → HeadBounds) : ℚ :=
  twoNormGain eps w1 w2 * (1 + o * ∑ j, (H j).D)

def upperM {h : ℕ} (eps o w1 w2 : ℚ) (H : Fin h → HeadBounds) : ℚ :=
  3 + twoNormGain eps w1 w2 * o * ((∑ j, (H j).G) + h) +
    max 1 (1 / eps) * residualGain w1 w2

noncomputable def analyticA {h : ℕ} (eps o w1 w2 : ℚ) (H : Fin h → HeadBounds) (σ : Fin h → ℝ) : ℝ :=
  (twoNormGain eps w1 w2 : ℝ) * (1 + (o : ℝ) * Real.sqrt (∑ j, ((H j).analyticD (σ j))^2))

noncomputable def analyticM {h : ℕ} (eps o w1 w2 : ℚ) (H : Fin h → HeadBounds) (σ : Fin h → ℝ) : ℝ :=
  3 + (twoNormGain eps w1 w2 : ℝ) * (o : ℝ) *
    (Real.sqrt (∑ j, ((H j).analyticG (σ j))^2) + Real.sqrt (h : ℝ)) +
    (1 / Real.sqrt (eps : ℝ)) * (residualGain w1 w2 : ℝ)

theorem twoNormGain_nonneg (eps w1 w2 : ℚ)
    (heps : 0 ≤ eps) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) :
    0 ≤ twoNormGain eps w1 w2 := by unfold twoNormGain residualGain; positivity

theorem upperA_nonneg {h : ℕ} (eps o w1 w2 : ℚ) (H : Fin h → HeadBounds)
    (heps : 0 ≤ eps) (ho : 0 ≤ o) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (hh : ∀ j, (H j).Nonneg) : 0 ≤ upperA eps o w1 w2 H := by
  have hD : ∀ j, 0 ≤ (H j).D := fun j => by
    obtain ⟨hQ, hK, hV, hQr, hKr, hVr⟩ := hh j
    unfold HeadBounds.D
    positivity
  have hf := twoNormGain_nonneg eps w1 w2 heps h1 h2
  have hs : 0 ≤ ∑ j, (H j).D := Finset.sum_nonneg fun j _ => hD j
  unfold upperA
  positivity

theorem upperM_ge_three {h : ℕ} (eps o w1 w2 : ℚ) (H : Fin h → HeadBounds)
    (heps : 0 ≤ eps) (ho : 0 ≤ o) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (hh : ∀ j, (H j).Nonneg) : 3 ≤ upperM eps o w1 w2 H := by
  have hG : ∀ j, 0 ≤ (H j).G := fun j => by
    obtain ⟨_, _, _, hQ, _, hV⟩ := hh j
    unfold HeadBounds.G
    positivity
  have hf := twoNormGain_nonneg eps w1 w2 heps h1 h2
  have hs : 0 ≤ ∑ j, (H j).G := Finset.sum_nonneg fun j _ => hG j
  have hR : 0 ≤ residualGain w1 w2 := by unfold residualGain; positivity
  have hm : (0 : ℚ) ≤ max 1 (1 / eps) := zero_le_one.trans (le_max_left _ _)
  unfold upperM
  have hterm : 0 ≤ twoNormGain eps w1 w2 * o * ((∑ j, (H j).G) + h) := by positivity
  have hffn : 0 ≤ max 1 (1 / eps) * residualGain w1 w2 := mul_nonneg hm hR
  linarith only [hterm, hffn]

theorem analyticA_le_upperA {h : ℕ} (eps o w1 w2 : ℚ) (H : Fin h → HeadBounds)
    (σ : Fin h → ℝ) (heps : 0 ≤ eps) (ho : 0 ≤ o) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (hh : ∀ j, (H j).Nonneg) (hs : ∀ j, σ j ∈ Set.Icc 0 1) :
    analyticA eps o w1 w2 H σ ≤ (upperA eps o w1 w2 H : ℝ) := by
  have hf : 0 ≤ (twoNormGain eps w1 w2 : ℝ) := by
    exact_mod_cast twoNormGain_nonneg eps w1 w2 heps h1 h2
  have ho' : 0 ≤ (o : ℝ) := by exact_mod_cast ho
  have hd j := (H j).D_bounds (hh j) (σ j) (hs j)
  have hsum := sqrt_sqsum_le_sum _ _ (fun j => (hd j).1) (fun j => (hd j).2)
  unfold analyticA upperA
  push_cast [Rat.cast_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum ho')) hf

theorem analyticM_le_upperM {h : ℕ} (eps o w1 w2 : ℚ) (H : Fin h → HeadBounds)
    (σ : Fin h → ℝ) (heps : 0 < eps) (ho : 0 ≤ o) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (hh : ∀ j, (H j).Nonneg) (hs : ∀ j, σ j ∈ Set.Icc 0 1) :
    analyticM eps o w1 w2 H σ ≤ (upperM eps o w1 w2 H : ℝ) := by
  have hf : 0 ≤ (twoNormGain eps w1 w2 : ℝ) := by
    exact_mod_cast twoNormGain_nonneg eps w1 w2 heps.le h1 h2
  have ho' : 0 ≤ (o : ℝ) := by exact_mod_cast ho
  have hR : 0 ≤ (residualGain w1 w2 : ℝ) := by unfold residualGain; push_cast; positivity
  have hε' : 0 < (eps : ℝ) := by exact_mod_cast heps
  have hg j := (H j).G_bounds (hh j) (σ j) (hs j)
  have hsum := sqrt_sqsum_le_sum _ _ (fun j => (hg j).1) (fun j => (hg j).2)
  unfold analyticM upperM
  push_cast [Rat.cast_sum]
  apply add_le_add
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add hsum (sqrt_nat_le h)) (mul_nonneg hf ho'))
  · exact mul_le_mul_of_nonneg_right (invSqrt_le_rational _ hε') hR

/-- I.11: the same-input hidden-error coefficient M−1 and every new
KV write, each charged at ζ = ξ/M, both fit the common layer budget ξ. -/
theorem layer_budget_fits (M xi : ℝ) (hM : 1 ≤ M) (hxi : 0 ≤ xi) :
    (M - 1) * (xi / M) ≤ xi ∧ xi / M ≤ xi := by
  have hpos : 0 < M := zero_lt_one.trans_le hM
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ hpos]
    nlinarith only [hxi]
  · exact div_le_self hxi hM

/-- The I.4 per-operation budget leaves room in I.1's unit margins. -/
theorem noPEBudget_le_one_sixth (q : ℕ) (C M : ℚ) (hq : 1 ≤ q)
    (hC : 1 ≤ C) (hM : 3 ≤ M) : J5.noPEBudget q C M ≤ 1/6 := by
  have hpow : (2 : ℚ) ≤ 2^q := by
    simpa only [pow_one] using (pow_le_pow_right₀ (show (1 : ℚ) ≤ 2 by norm_num) hq)
  have hη : J5.rowUnit q ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  change J5.rowUnit q / C / M ≤ _
  have hxi : J5.rowUnit q / C ≤ 1/2 :=
    (div_le_self (by unfold J5.rowUnit; positivity) hC).trans hη
  apply (div_le_iff₀ (show 0 < M by linarith)).2
  linarith only [hxi, hM]

theorem peBudget_le_one_sixth (q : ℕ) (C M : ℚ) (hq : 1 ≤ q)
    (hC : 1 ≤ C) (hM : 3 ≤ M) : J5.peBudget q C M ≤ 1/6 := by
  have hη : J5.rowUnit q / 2 ≤ J5.rowUnit q :=
    div_le_self (by unfold J5.rowUnit; positivity) (by norm_num)
  have hC0 : 0 ≤ C := by linarith
  have hM0 : 0 ≤ M := by linarith
  exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hη hC0) hM0).trans
    (noPEBudget_le_one_sixth q C M hq hC hM)

#print axioms noPEBudget_le_one_sixth
#print axioms peBudget_le_one_sixth

#print axioms HeadBounds.G_bounds
#print axioms HeadBounds.D_bounds
#print axioms invSqrt_le_rational
#print axioms analyticA_le_upperA
#print axioms analyticM_le_upperM
#print axioms layer_budget_fits

end CoconutDecember.I4
