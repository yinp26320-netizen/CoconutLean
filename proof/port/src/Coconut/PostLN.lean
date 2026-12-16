import Coconut.Compiler
import Mathlib.Analysis.Real.Sqrt

/-! Full-coordinate POST-LN for the zero-output-projection computation block.
The two normalizations are explicit. Epsilon and every weight are rational;
runtime values and square roots are exact reals. No homogeneity of LN is assumed. -/
namespace Coconut

open scoped BigOperators

noncomputable def mean {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (∑ i, x i) / (Fintype.card ι : ℝ)

noncomputable def variance {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  mean (fun i => (x i - mean x) ^ 2)

noncomputable def layerNorm {ι : Type*} [Fintype ι] (eps : ℚ) (x : ι → ℝ) : ι → ℝ :=
  fun i => (x i - mean x) / Real.sqrt (variance x + (eps : ℝ))

noncomputable def energy {p : ℕ} (v : Vec p) : ℝ := (∑ i, v i ^ 2) / (p : ℝ)

noncomputable def scale {p : ℕ} (eps : ℚ) (c : ℝ) (v : Vec p) : ℝ :=
  c / Real.sqrt (c ^ 2 * energy v + (eps : ℝ))

theorem mean_pair_smul {p : ℕ} (c : ℝ) (v : Vec p) : mean (c • pair v) = 0 := by
  simp [mean, pair, Fintype.sum_sum_type, mul_neg, Finset.sum_neg_distrib]

theorem energy_nonneg {p : ℕ} (v : Vec p) : 0 ≤ energy v := by
  unfold energy
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg p)

theorem variance_pair_smul {p : ℕ} (hp : 0 < p) (c : ℝ) (v : Vec p) :
    variance (c • pair v) = c ^ 2 * energy v := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hs : (∑ i, ((c • pair v) i) ^ 2) = 2 * c ^ 2 * ∑ i, v i ^ 2 := by
    simp [pair, Fintype.sum_sum_type, mul_pow, ← Finset.mul_sum]
    ring
  simp only [variance, mean_pair_smul, sub_zero]
  unfold mean
  rw [hs]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  unfold energy
  field_simp
  ring

theorem layerNorm_pair {p : ℕ} (hp : 0 < p) (eps : ℚ) (c : ℝ) (v : Vec p) :
    layerNorm eps (c • pair v) = scale eps c v • pair v := by
  funext i
  simp only [layerNorm, mean_pair_smul, variance_pair_smul hp, sub_zero, scale,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem scale_pos {p : ℕ} {eps : ℚ} (heps : 0 < eps) {c : ℝ} (hc : 0 < c) (v : Vec p) :
    0 < scale eps c v := by
  have heps' : (0 : ℝ) < eps := by exact_mod_cast heps
  apply div_pos hc
  apply Real.sqrt_pos.mpr
  nlinarith [mul_nonneg (sq_nonneg c) (energy_nonneg v)]

/-- A standard block with attention output projection zero, followed by the
actual affine-ReLU-affine matrices with zero biases and a second complete LN. -/
noncomputable def computationBlock {p r : ℕ} (eps K : ℚ)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) (x : Phys p) : Phys p :=
  let y := layerNorm eps (x + 0)
  layerNorm eps (y + ffn K A C D y)

noncomputable def nextScale {p r : ℕ} (eps K : ℚ)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) (c : ℝ) (v : Vec p) : ℝ :=
  scale eps (scale eps c v * (K : ℝ)) (source A C D v)

theorem computationBlock_pair {p r : ℕ} (hp : 0 < p) {eps K : ℚ}
    (heps : 0 < eps) (_hK : 0 < K)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) {c : ℝ} (hc : 0 < c) (v : Vec p) :
    computationBlock eps K A C D (c • pair v) =
      nextScale eps K A C D c v • pair (source A C D v) := by
  have hl : 0 < scale eps c v := scale_pos heps hc v
  simp only [computationBlock, add_zero, layerNorm_pair hp]
  rw [← pair_smul, residual_ffn_pair, source_smul A C D (le_of_lt hl),
    smul_smul, mul_comm (K : ℝ), pair_smul, layerNorm_pair hp]
  rfl

theorem nextScale_pos {p r : ℕ} {eps K : ℚ} (heps : 0 < eps) (hK : 0 < K)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) {c : ℝ} (hc : 0 < c) (v : Vec p) :
    0 < nextScale eps K A C D c v := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  exact scale_pos heps (mul_pos (scale_pos heps hc v) hK') _

theorem scale_inverse_square {p : ℕ} {eps : ℚ} (heps : 0 < eps)
    {c : ℝ} (hc : 0 < c) (v : Vec p) :
    (scale eps c v)⁻¹ ^ 2 = energy v + (eps : ℝ) * c⁻¹ ^ 2 := by
  have heps' : (0 : ℝ) < eps := by exact_mod_cast heps
  have ha : 0 ≤ c ^ 2 * energy v + (eps : ℝ) :=
    le_of_lt (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg c) (energy_nonneg v)) heps')
  have hc' : c ≠ 0 := ne_of_gt hc
  simp only [scale, inv_div, div_pow, Real.sq_sqrt ha]
  field_simp

/-- Equation (3.4), derived from two actual normalizations. -/
theorem nextScale_inverse_square {p r : ℕ} {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) {c : ℝ} (hc : 0 < c) (v : Vec p) :
    (nextScale eps K A C D c v)⁻¹ ^ 2 =
      energy (source A C D v) + (eps : ℝ) / (K : ℝ) ^ 2 *
        (energy v + (eps : ℝ) * c⁻¹ ^ 2) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  unfold nextScale
  rw [scale_inverse_square heps (mul_pos (scale_pos heps hc v) hK'), mul_inv, mul_pow,
    scale_inverse_square heps hc]
  ring

end Coconut
