import GridWrite
import SqrtBisection

/-! §J.4 pp. 129–130, with the §J.1 floor write.
All data used by the evaluator below are rational. The comparison is with
PLDR's real LayerNorm on the same incoming row, with unit gain and zero bias. -/

namespace CoconutDecember.J4
open PldrLlm J1
open scoped BigOperators

def rationalMean {n : ℕ} (x : Fin n → ℚ) : ℚ :=
  (∑ i, x i) / n

def centered {n : ℕ} (x : Fin n → ℚ) (i : Fin n) : ℚ :=
  x i - rationalMean x

def radicand {n : ℕ} (eps : ℚ) (x : Fin n → ℚ) : ℚ :=
  (∑ i, (centered x i)^2) / n + eps

def sharedDenominator {n : ℕ} (eps : ℚ) (x : Fin n → ℚ)
    (L U δ : ℚ) (steps : ℕ) : ℚ :=
  (sqrtBracket (radicand eps x) δ L U steps).2

def normalize {n : ℕ} (eps : ℚ) (x : Fin n → ℚ)
    (L U δ : ℚ) (steps s : ℕ) : Fin n → ℚ :=
  let den := sharedDenominator eps x L U δ steps
  fun i => roundDown s (centered x i / den)

theorem centered_cast {n : ℕ} (x : Fin n → ℚ) (i : Fin n) :
    (centered x i : ℝ) = (x i : ℝ) - rowMean (fun j => (x j : ℝ)) := by
  simp [centered, rationalMean, rowMean, Rat.cast_sum]

theorem radicand_cast {n : ℕ} (eps : ℚ) (x : Fin n → ℚ) :
    (radicand eps x : ℝ) = rowVar (fun j => (x j : ℝ)) + eps := by
  simp [radicand, rowVar, Rat.cast_sum, centered_cast]

theorem eps_le_radicand {n : ℕ} (eps : ℚ) (x : Fin n → ℚ) :
    eps ≤ radicand eps x := by
  unfold radicand
  exact le_add_of_nonneg_left (by positivity)

theorem sharedDenominator_spec {n : ℕ} (eps : ℚ) (x : Fin n → ℚ)
    (L U δ : ℚ) (steps : ℕ)
    (hL : 0 < L) (hLU : L ≤ U) (hlo : L^2 ≤ eps) (hhi : radicand eps x ≤ U^2)
    (hδ : 0 ≤ δ) (hsteps : (U - L) / 2^steps ≤ δ) :
    let t := Real.sqrt (radicand eps x : ℝ)
    let den : ℝ := sharedDenominator eps x L U δ steps
    (L : ℝ) ≤ t ∧ t ≤ den ∧ den - t ≤ δ := by
  exact sqrtBracket_upper (radicand eps x) δ L U steps hL hLU
    (hlo.trans (eps_le_radicand eps x)) hhi hδ hsteps

theorem roundDown_cast (s : ℕ) (y : ℚ) :
    ((roundDown s y : ℚ) : ℝ) = roundDown s (y : ℝ) := by
  simp [roundDown]
  norm_cast

/-- The rational execution realizes the previously verified J.1 write over reals. -/
theorem normalize_eq_writeRow {n : ℕ} (eps : ℚ) (x : Fin n → ℚ)
    (L U δ : ℚ) (steps s : ℕ)
    (hden : 0 < (sharedDenominator eps x L U δ steps : ℝ)) (i : Fin n) :
    (normalize eps x L U δ steps s i : ℝ) =
      writeRow s ⟨(sharedDenominator eps x L U δ steps : ℝ), hden⟩ (fun j => (x j : ℝ)) i := by
  simp only [normalize, roundDown_cast, Rat.cast_div, centered_cast, writeRow]

/-- The scalar inequality used in (J.8), before the grid write. -/
theorem divide_error (u L t den δ : ℝ)
    (hL : 0 < L) (hLt : L ≤ t) (htden : t ≤ den) (hwidth : den - t ≤ δ) :
    |u / t - u / den| ≤ |u| * δ / L^2 := by
  have ht := hL.trans_le hLt
  have hd := ht.trans_le htden
  have hgap := sub_nonneg.mpr htden
  have hδ := hgap.trans hwidth
  have hprod : L^2 ≤ t * den := by
    simpa only [pow_two] using
      mul_le_mul hLt (hLt.trans htden) hL.le ht.le
  have heq : u / t - u / den = u * (den - t) / (t * den) := by
    field_simp
  rw [heq, abs_div, abs_mul, abs_of_nonneg hgap, abs_of_pos (mul_pos ht hd)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth (abs_nonneg u))
    (mul_nonneg ht.le hd.le)).trans
      (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg u) hδ) (sq_pos_of_pos hL) hprod)

/-- A J.4 coordinate error theorem. The paper's bound on the centered
Euclidean norm also bounds each centered coordinate by Uu. The grid
hypothesis here is the scalar half-budget. -/
theorem normalize_error {n : ℕ} (eps : ℚ) (x : Fin n → ℚ)
    (L U δ : ℚ) (steps s : ℕ) (τ Uu : ℝ)
    (hL : 0 < L) (hLU : L ≤ U) (hlo : L^2 ≤ eps) (hhi : radicand eps x ≤ U^2)
    (hδ : 0 ≤ δ) (hsteps : (U - L) / 2^steps ≤ δ)
    (hbudget : (δ : ℝ) ≤ τ * (L : ℝ)^2 / (2 * max 1 Uu))
    (hgrid : (1 : ℝ) / 2^s ≤ τ / 2)
    (i : Fin n) (hu : |(centered x i : ℝ)| ≤ Uu) :
    |(normalize eps x L U δ steps s i : ℝ) -
      lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun j => (x j : ℝ)) i| ≤ τ := by
  let t := Real.sqrt (radicand eps x : ℝ)
  let den := sharedDenominator eps x L U δ steps
  let u := centered x i
  obtain ⟨hLt, htden, hwidth⟩ := sharedDenominator_spec eps x L U δ steps hL hLU hlo hhi hδ hsteps
  have hL' : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hM : 0 < max 1 Uu := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbis : |(u : ℝ) / t - (u : ℝ) / (den : ℝ)| ≤ τ / 2 := by
    apply (divide_error _ _ _ _ _ hL' hLt htden hwidth).trans
    apply (div_le_iff₀ (sq_pos_of_pos hL')).2
    have h1 := mul_le_mul_of_nonneg_right (hu.trans (le_max_right 1 Uu)) hδ'
    have h2 := (le_div_iff₀ (mul_pos two_pos hM)).1 hbudget
    nlinarith only [h1, h2]
  have hround : |(u : ℝ) / (den : ℝ) - ((roundDown s (u / den) : ℚ) : ℝ)| ≤ τ / 2 := by
    rw [roundDown_cast, Rat.cast_div]
    obtain ⟨ha, hb⟩ := roundDown_error s ((u : ℝ) / (den : ℝ))
    rw [abs_of_nonneg ha]
    exact hb.le.trans hgrid
  have hexact : lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun j => (x j : ℝ)) i =
      (u : ℝ) / t := by
    simp only [lnEps, one_mul, add_zero, u, t, centered_cast, radicand_cast]
  rw [hexact, abs_sub_comm]
  change |(u : ℝ) / t - ((roundDown s (u / den) : ℚ) : ℝ)| ≤ τ
  calc
    _ ≤ |(u : ℝ) / t - (u : ℝ) / (den : ℝ)| +
        |(u : ℝ) / (den : ℝ) - ((roundDown s (u / den) : ℚ) : ℝ)| := abs_sub_le _ _ _
    _ ≤ τ / 2 + τ / 2 := add_le_add hbis hround
    _ = τ := by ring

/-- J.7 supplies a deterministic bound on the loop. The caller supplies the
row's root tolerance and grid from its error budget. -/
theorem normalize_auto_error {n : ℕ} (eps : ℚ) (x : Fin n → ℚ)
    (L U δ : ℚ) (s : ℕ) (τ Uu : ℝ)
    (hL : 0 < L) (hLU : L ≤ U) (hlo : L^2 ≤ eps) (hhi : radicand eps x ≤ U^2)
    (hδ : 0 < δ)
    (hbudget : (δ : ℝ) ≤ τ * (L : ℝ)^2 / (2 * max 1 Uu))
    (hgrid : (1 : ℝ) / 2^s ≤ τ / 2)
    (i : Fin n) (hu : |(centered x i : ℝ)| ≤ Uu) :
    |(normalize eps x L U δ (bisectionFuel δ L U) s i : ℝ) -
      lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun j => (x j : ℝ)) i| ≤ τ :=
  normalize_error eps x L U δ _ s τ Uu hL hLU hlo hhi hδ.le
    (bisectionFuel_sufficient δ L U hδ) hbudget hgrid i hu

-- Midpoint equality and the non-square case exercise the rational evaluator
-- and negative floor write through the same entry point as the theorem.
#guard normalize 3 (![1, -1] : Fin 2 → ℚ) 1 3 (1/4)
    (bisectionFuel (1/4) 1 3) 2 1 = -(1/2)

#guard normalize 1 (![1, -1] : Fin 2 → ℚ) 1 2 (1/4)
    (bisectionFuel (1/4) 1 2) 2 1 = -(3/4)

#print axioms sharedDenominator_spec
#print axioms normalize_eq_writeRow
#print axioms divide_error
#print axioms normalize_error
#print axioms normalize_auto_error

end CoconutDecember.J4
