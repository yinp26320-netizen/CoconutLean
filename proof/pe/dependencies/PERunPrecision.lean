import PERunTailStability

/-! Uniform precision for the final A.7 plateaux and the injected K.1 error
on generated geometric rows. The coefficients depend on the fixed matrices
and dimension. The evaluated work-grid factors can grow with the row. -/
namespace CoconutDecember.PERunPrecision

open J5

noncomputable section

def rowErrorUnit (a n i : ℕ) : ℝ := (rowUnit (rowPrecision a 2 n i) : ℝ)

theorem rowErrorUnit_eq (a n i : ℕ) :
    rowErrorUnit a n i = 1 / (2 : ℝ) ^ (a * (n+i+2)^2) := by
  simp only [rowErrorUnit, rowUnit, rowPrecision, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
    Rat.cast_ofNat]

theorem rowErrorUnit_nonneg (a n i : ℕ) : 0 ≤ rowErrorUnit a n i := by
  rw [rowErrorUnit_eq]
  positivity

theorem rowErrorUnit_le (a₀ a n i : ℕ) (ha : a₀ ≤ a) :
    rowErrorUnit a n i ≤ 1 / (2 : ℝ)^a₀ := by
  rw [rowErrorUnit_eq]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  exact ha.trans (by
    have h : 1 ≤ (n+i+2)^2 := Nat.one_le_pow 2 (n+i+2) (by omega)
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left a h)

def cleanupDelta (A D : ℝ) (p a n i : ℕ) : ℝ :=
  max 0 A * (Real.sqrt (p+p : ℕ) * rowErrorUnit a n (i-1)) +
    max 0 D * rowErrorUnit a n i

/-- Instantiate the first bound with the opposite-pair storage defect of
the preceding row, and the second with the actual J.5 entrance comparison. -/
theorem entrance_error_le (A D r e : ℝ) (p a n i : ℕ) (hr₀ : 0 ≤ r)
    (hr : r ≤ Real.sqrt (p+p : ℕ) * rowErrorUnit a n (i-1))
    (he : e ≤ A*r + D*rowErrorUnit a n i) :
    e ≤ cleanupDelta A D p a n i := by
  unfold cleanupDelta
  exact he.trans (add_le_add
    ((mul_le_mul_of_nonneg_right (le_max_right 0 A) hr₀).trans
      (mul_le_mul_of_nonneg_left hr (le_max_left 0 A)))
    (mul_le_mul_of_nonneg_right (le_max_right 0 D) (rowErrorUnit_nonneg a n i)))

def cleanupEta (p a n i : ℕ) (C M K eps : ℚ) (δ : ℝ) : ℝ :=
  (peBudget (rowPrecision a 2 n i) C M : ℝ) +
    Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * δ) / Real.sqrt eps

def cleanupEnvelope (A D : ℝ) (p : ℕ) : ℝ :=
  max 0 A * Real.sqrt (p+p : ℕ) + max 0 D

def outputEnvelope (A D : ℝ) (p : ℕ) (K eps : ℚ) : ℝ :=
  1 + (Real.sqrt (p+p : ℕ) * |(K : ℝ)| / Real.sqrt eps) * cleanupEnvelope A D p

theorem cleanupEnvelope_nonneg (A D : ℝ) (p : ℕ) :
    0 ≤ cleanupEnvelope A D p :=
  add_nonneg (mul_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)) (le_max_left _ _)

theorem outputEnvelope_nonneg (A D : ℝ) (p : ℕ) (K eps : ℚ) :
    0 ≤ outputEnvelope A D p K eps := by
  unfold outputEnvelope
  exact add_nonneg zero_le_one (mul_nonneg (by positivity) (cleanupEnvelope_nonneg A D p))

private theorem rowErrorSum_nonneg (a n i : ℕ) :
    0 ≤ rowErrorUnit a n (i-1) + rowErrorUnit a n i :=
  add_nonneg (rowErrorUnit_nonneg ..) (rowErrorUnit_nonneg ..)

theorem cleanup_delta_le (A D : ℝ) (p a n i : ℕ) :
    cleanupDelta A D p a n i ≤
      cleanupEnvelope A D p * (rowErrorUnit a n (i-1) + rowErrorUnit a n i) := by
  have hA : 0 ≤ max 0 A * Real.sqrt (p+p : ℕ) :=
    mul_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)
  have hD : 0 ≤ max 0 D := le_max_left _ _
  have hcross₁ := mul_nonneg hA (rowErrorUnit_nonneg a n i)
  have hcross₂ := mul_nonneg hD (rowErrorUnit_nonneg a n (i-1))
  unfold cleanupDelta cleanupEnvelope
  nlinarith only [hcross₁, hcross₂]

/-- Fixed coefficients suffice even with evaluated row-dependent J.5/J.6 budgets. -/
theorem cleanup_eta_le (A D : ℝ) (p a n i : ℕ) (C M K eps : ℚ)
    (hC : 1 ≤ C) (hM : 1 ≤ M) :
    cleanupEta p a n i C M K eps (cleanupDelta A D p a n i) ≤
      outputEnvelope A D p K eps * (rowErrorUnit a n (i-1) + rowErrorUnit a n i) := by
  let q := rowPrecision a 2 n i
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hτQ : peBudget q C M ≤ rowUnit q := by
    have hu : 0 ≤ rowUnit q := by unfold rowUnit; positivity
    unfold peBudget
    exact (div_le_self (by positivity : 0 ≤ rowUnit q / 2 / C) hM).trans
      ((div_le_self (by positivity : 0 ≤ rowUnit q / 2) hC).trans
        (div_le_self hu (by norm_num)))
  have hτ : (peBudget q C M : ℝ) ≤ rowErrorUnit a n i := by
    unfold rowErrorUnit
    exact_mod_cast hτQ
  let S := rowErrorUnit a n (i-1) + rowErrorUnit a n i
  let g := Real.sqrt (p+p : ℕ) * |(K : ℝ)| / Real.sqrt eps
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hτS : (peBudget q C M : ℝ) ≤ S :=
    hτ.trans (by dsimp only [S]; linarith only [rowErrorUnit_nonneg a n (i-1)])
  change (peBudget q C M : ℝ) +
      Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * _) / Real.sqrt eps ≤ _
  calc
    _ = (peBudget q C M : ℝ) + g * cleanupDelta A D p a n i := by
      dsimp only [g]
      ring
    _ ≤ S + g * (cleanupEnvelope A D p * S) :=
      add_le_add hτS (mul_le_mul_of_nonneg_left (cleanup_delta_le A D p a n i) hg)
    _ = _ := by unfold outputEnvelope; dsimp only [g, S]; ring

private theorem entrance_scale_lower (eps γ : ℝ) (heps : 0 < eps) (hγ : 0 < γ)
    (hγ₂ : γ⁻¹ ^ 2 ≤ 1 + 3*eps) :
    1 / (2 + 3*eps) ≤ γ := by
  have hden : 0 < 2 + 3*eps := by positivity
  have hrec : γ⁻¹ ≤ 2 + 3*eps := by
    by_contra! h
    have hpow := pow_lt_pow_left₀ h hden.le (by norm_num : (2 : ℕ) ≠ 0)
    nlinarith only [hpow, hγ₂, heps, sq_nonneg eps]
  apply (div_le_iff₀ hden).2
  calc
    (1 : ℝ) = γ⁻¹ * γ := (inv_mul_cancel₀ hγ.ne').symm
    _ ≤ (2+3*eps) * γ := mul_le_mul_of_nonneg_right hrec hγ.le
    _ = γ * (2+3*eps) := mul_comm _ _

/-- A single lower bound on the quadratic coefficient works at all prompt
lengths and all generated positions. Both the entrance plateau and the
post-write ratio tolerance follow from the actual error envelope. -/
theorem cleanup_eta_fixed (A D : ℝ) (p controls : ℕ) (K eps : ℚ) (heps : 0 < eps) :
    ∃ a₀ : ℕ, ∀ a n i : ℕ, a₀ ≤ a → ∀ C M : ℚ, 1 ≤ C → 1 ≤ M →
      ∀ γ : ℝ, 0 < γ → γ⁻¹ ^ 2 ≤ 1 + 3*(eps : ℝ) →
        let δ := cleanupDelta A D p a n i
        δ ≤ γ / (32 * ((controls : ℝ) + 1)) ∧
          cleanupEta p a n i C M K eps δ ≤ 1/4 := by
  have he : 0 < (eps : ℝ) := by exact_mod_cast heps
  let G := max (cleanupEnvelope A D p) (outputEnvelope A D p K eps)
  let θ := (1 / (2+3*(eps : ℝ))) / (32 * ((controls : ℝ)+1))
  let tol : ℝ := min θ (1/4)
  have hG : 0 ≤ G :=
    (cleanupEnvelope_nonneg A D p).trans (le_max_left _ _)
  have ht : 0 < tol := lt_min (by dsimp [θ]; positivity) (by norm_num)
  obtain ⟨a₀, ha₀⟩ := exists_nat_gt (G*2/tol)
  refine ⟨a₀, ?_⟩
  intro a n i ha C M hC hM γ hγ hγ₂
  dsimp only
  have hpow : (a₀ : ℝ) ≤ 2^a₀ := by exact_mod_cast (Nat.lt_two_pow_self (n := a₀)).le
  have hsmall : G * (2 / (2 : ℝ)^a₀) ≤ tol := by
    have h := ((div_lt_iff₀ ht).1 ha₀).le.trans
      (mul_le_mul_of_nonneg_right hpow ht.le)
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).2 (h.trans_eq (mul_comm _ _))
  let S := rowErrorUnit a n (i-1) + rowErrorUnit a n i
  have hS : S ≤ 2 / (2 : ℝ)^a₀ := by
    have h := add_le_add (rowErrorUnit_le a₀ a n (i-1) ha) (rowErrorUnit_le a₀ a n i ha)
    rw [← add_div, one_add_one_eq_two] at h
    exact h
  have hGS := (mul_le_mul_of_nonneg_left hS hG).trans hsmall
  have hS₀ : 0 ≤ S := rowErrorSum_nonneg a n i
  have hδ := (cleanup_delta_le A D p a n i).trans
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hS₀).trans hGS)
  have hη := (cleanup_eta_le A D p a n i C M K eps hC hM).trans
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hS₀).trans hGS)
  refine ⟨hδ.trans ((min_le_left _ _).trans ?_), hη.trans (min_le_right _ _)⟩
  exact div_le_div_of_nonneg_right (entrance_scale_lower _ _ he hγ hγ₂) (by positivity)

#print axioms rowErrorUnit_eq
#print axioms rowErrorUnit_nonneg
#print axioms rowErrorUnit_le
#print axioms entrance_error_le
#print axioms cleanupEnvelope_nonneg
#print axioms outputEnvelope_nonneg
#print axioms cleanup_delta_le
#print axioms cleanup_eta_le
#print axioms cleanup_eta_fixed

end
end CoconutDecember.PERunPrecision
