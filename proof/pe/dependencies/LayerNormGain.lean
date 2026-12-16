import ProjectionRadii

/-! The positive-epsilon LayerNorm gain used in the I.4 comparison. -/

namespace CoconutDecember.I4
open PldrLlm
open scoped BigOperators

private noncomputable def centerRow {d : ℕ} (x : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => x j - rowMean x)

private theorem centerRow_sub {d : ℕ} (x y : Fin d → ℝ) :
    centerRow x - centerRow y = centerRow (x-y) := by
  have hm : rowMean (x-y) = rowMean x - rowMean y := by
    simp only [rowMean, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]
  ext j
  change (x j - rowMean x) - (y j - rowMean y) = (x j - y j) - rowMean (x-y)
  rw [hm]
  ring

private theorem norm_centerRow_le {d : ℕ} [NeZero d] (x : Fin d → ℝ) :
    ‖centerRow x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let m := rowMean x
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hs : ∑ j, x j = (d : ℝ) * m := by
    symm
    dsimp [m, rowMean]
    field_simp
  change (∑ j, (x j-m)^2) ≤ ∑ j, (x j)^2
  calc
    _ = ∑ j, (x j^2 - 2*m*x j + m^2) := by
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ j, x j^2) - (d : ℝ)*m^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := sub_le_self _ (by positivity)

private theorem radial_scaled_norm_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (n eps a b : ℝ) (hn : 0 ≤ n) (heps : 0 < eps)
    (ha : 0 < a) (hb : 0 < b)
    (hae : Real.sqrt eps ≤ a) (hbe : Real.sqrt eps ≤ b)
    (hu : ‖u‖ ^ 2 = n * (a^2 - eps))
    (hv : ‖v‖ ^ 2 = n * (b^2 - eps)) :
    ‖a⁻¹ • u - b⁻¹ • v‖ ≤ ‖u - v‖ / Real.sqrt eps := by
  let w := a⁻¹ • u - b⁻¹ • v
  have hdiff : ‖u - v‖^2 - a*b*‖w‖^2 = n*(a-b)^2*(1+eps/(a*b)) := by
    dsimp [w]
    rw [norm_sub_sq_real u v, norm_sub_sq_real (a⁻¹ • u) (b⁻¹ • v)]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha), abs_of_pos (inv_pos.mpr hb)]
    rw [real_inner_smul_left, real_inner_smul_right]
    simp only [mul_pow, hu, hv]
    field_simp [ne_of_gt ha, ne_of_gt hb]
    ring
  have hpos : 0 ≤ n*(a-b)^2*(1+eps/(a*b)) := by positivity
  have hcomp : a*b*‖w‖^2 ≤ ‖u-v‖^2 := by linarith only [hdiff, hpos]
  have hab : eps ≤ a*b := by
    calc
      eps = Real.sqrt eps * Real.sqrt eps := (Real.mul_self_sqrt heps.le).symm
      _ ≤ a*b := mul_le_mul hae hbe (Real.sqrt_nonneg eps) ha.le
  have hsq : ‖w‖^2 ≤ ‖u-v‖^2 / eps :=
    (le_div_iff₀ heps).2 (by
      simpa only [mul_comm] using (mul_le_mul_of_nonneg_right hab (sq_nonneg ‖w‖)).trans hcomp)
  apply le_of_sq_le_sq _ (by positivity)
  rwa [div_pow, Real.sq_sqrt heps.le]

/-- PLDR LayerNorm with unit gain and zero bias has gain at most the reciprocal root of epsilon. -/
theorem layerNorm_dist_le {d : ℕ} [NeZero d] (eps : ℝ) (heps : 0 < eps)
    (x y : Fin d → ℝ) :
    dist (WithLp.toLp 2 (lnEps eps (fun _ => 1) (fun _ => 0) x) : EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (lnEps eps (fun _ => 1) (fun _ => 0) y)) ≤
      dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) / Real.sqrt eps := by
  let s (z : Fin d → ℝ) := Real.sqrt (rowVar z + eps)
  have hs z : 0 < s z := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (rowVar_nonneg z) heps)
  have hl z : Real.sqrt eps ≤ s z := Real.sqrt_le_sqrt (le_add_of_nonneg_left (rowVar_nonneg z))
  have hn z : ‖centerRow z‖ ^ 2 = (d : ℝ) * ((s z)^2 - eps) := by
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    change ‖centerRow z‖^2 = (d : ℝ) * ((Real.sqrt (rowVar z + eps))^2 - eps)
    rw [Real.sq_sqrt (add_nonneg (rowVar_nonneg _) heps.le), add_sub_cancel_right]
    unfold rowVar
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ j, (z j-rowMean z)^2) = (d : ℝ) * ((∑ j, (z j-rowMean z)^2) / d)
    field_simp
  have heq z :
      (WithLp.toLp 2 (lnEps eps (fun _ => 1) (fun _ => 0) z) : EuclideanSpace ℝ (Fin d)) =
        (s z)⁻¹ • centerRow z := by
    ext i
    change 1 * ((z i - rowMean z) / s z) + 0 = (s z)⁻¹ * (z i - rowMean z)
    simp only [one_mul, add_zero, div_eq_mul_inv, mul_comm]
  rw [heq x, heq y, dist_eq_norm, dist_eq_norm]
  exact (radial_scaled_norm_sub (centerRow x) (centerRow y) d eps (s x) (s y)
      (Nat.cast_nonneg d) heps (hs x) (hs y) (hl x) (hl y) (hn x) (hn y)).trans
    (div_le_div_of_nonneg_right (by rw [centerRow_sub]; exact norm_centerRow_le (x-y))
      (Real.sqrt_nonneg eps))

#print axioms layerNorm_dist_le
end CoconutDecember.I4
