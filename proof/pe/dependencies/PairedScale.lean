import PldrLlmMathFoundations.LayerNorm

/-! December 1 manuscript (136 pp.), Appendix A, equation (A.5).
The dependency is the exact real-valued ε-LayerNorm, not floating-point LN.
The FFN's algebraic realization of the input/output residual update is separate.
-/

namespace CoconutDecember
open scoped BigOperators
open PldrLlm

def pair {p : ℕ} (v : Fin p → ℝ) : Fin (p + p) → ℝ :=
  Fin.append v (fun j => -v j)

noncomputable def halfMoment {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  (∑ i, (v i) ^ 2) / (p : ℝ)

theorem mean_scaled_pair {p : ℕ} (v : Fin p → ℝ) (k : ℝ) :
    rowMean (fun i => k * pair v i) = 0 := by
  unfold rowMean
  rw [Fin.sum_univ_add]
  simp only [pair, Fin.append_left, Fin.append_right, mul_neg, Finset.sum_neg_distrib, add_neg_cancel, zero_div]

theorem variance_scaled_pair {p : ℕ} [NeZero p] (v : Fin p → ℝ) (k : ℝ) :
    rowVar (fun i => k * pair v i) = k ^ 2 * halfMoment v := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  unfold rowVar halfMoment
  rw [mean_scaled_pair, Fin.sum_univ_add, Nat.cast_add]
  simp only [sub_zero, pair, Fin.append_left, Fin.append_right, mul_neg, neg_sq, mul_pow]
  rw [← Finset.mul_sum]
  field_simp

noncomputable def scale (eps gain k moment : ℝ) : ℝ :=
  gain * (k / Real.sqrt (k ^ 2 * moment + eps))

theorem paired_layerNorm {p : ℕ} [NeZero p] (v : Fin p → ℝ)
    (eps gain k : ℝ) :
    lnEps eps (fun _ => gain) (fun _ => 0) (fun i => k * pair v i) =
      fun i => scale eps gain k (halfMoment v) * pair v i := by
  funext i
  unfold lnEps scale
  rw [mean_scaled_pair, variance_scaled_pair, sub_zero, add_zero]
  ring

theorem invSq_scale (eps gain k moment : ℝ) (he : 0 < eps)
    (hg : 0 < gain) (hk : 0 < k) (hv : 0 ≤ moment) :
    (scale eps gain k moment)⁻¹ ^ 2 =
      (moment + eps * (k⁻¹)^2) / gain^2 := by
  have hx : 0 < k ^ 2 * moment + eps :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hv) he
  have hs : Real.sqrt (k ^ 2 * moment + eps) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hx)
  have hk' : k ≠ 0 := ne_of_gt hk
  have hg' : gain ≠ 0 := ne_of_gt hg
  unfold scale
  rw [inv_pow, mul_pow, div_pow, Real.sq_sqrt hx.le]
  field_simp

/-- The first normalization has unit gain; k₁ includes the K factor
from the FFN residual. The second normalization has unit gain.
The caller supplies the two logical vectors straddling the FFN residual. -/
theorem doublePostLN_A5 {p : ℕ} [NeZero p] (v w : Fin p → ℝ)
    (eps K k : ℝ) (he : 0 < eps) (hK : 0 < K) (hk : 0 < k) :
    let k₁ := scale eps K k (halfMoment v)
    let k₂ := scale eps 1 k₁ (halfMoment w)
    k₂⁻¹ ^ 2 = halfMoment w + (eps / K^2) * (halfMoment v + eps * (k⁻¹)^2) := by
  have hm (z : Fin p → ℝ) : 0 ≤ halfMoment z := by
    unfold halfMoment
    positivity
  have hs : 0 < scale eps K k (halfMoment v) := by
    unfold scale
    exact mul_pos hK (div_pos hk (Real.sqrt_pos.2
      (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (hm v)) he)))
  dsimp only
  rw [invSq_scale eps 1 _ _ he zero_lt_one hs (hm w),
      invSq_scale eps K k _ he hK hk (hm v)]
  simp; ring

/-- The common-mode geometric positional shift cancels in a normalization
of a row with this form. This does not say that it cancels from attention. -/
theorem paired_layerNorm_shift {p : ℕ} [NeZero p] (v : Fin p → ℝ)
    (eps gain k shift : ℝ) :
    lnEps eps (fun _ => gain) (fun _ => 0) (fun i => k * pair v i + shift) =
      fun i => scale eps gain k (halfMoment v) * pair v i := by
  have hp := NeZero.ne p
  let _ : NeZero (p + p) := ⟨by omega⟩
  rw [lnEps_shift]
  exact paired_layerNorm v eps gain k

/-- E.1 algebra, once the wait program's logical boundary moments have
been established independently. x, d₀ and d₁ here are already divided by p. -/
theorem waitRecurrence_E1 (eps K c x d₀ d₁ : ℝ) (hK : K ≠ 0) :
    (x + d₁) + (eps / K^2) * ((x + d₀) + eps * c) =
      (eps^2 / K^2) * c + ((1 + eps/K^2)*x + d₁ + (eps/K^2)*d₀) := by
  field_simp; ring

/-- Connect the scale identity to both calls of the upstream row
operator. This assumes, but does not prove, the FFN residual contract
at the first normalized row. -/
theorem block_A5_from_residual {p : ℕ} [NeZero p] (v w : Fin p → ℝ)
    (residual : (Fin (p+p) → ℝ) → (Fin (p+p) → ℝ))
    (eps K k : ℝ) (he : 0 < eps) (hK : 0 < K) (hk : 0 < k)
    (hr : residual (fun i => scale eps 1 k (halfMoment v) * pair v i) =
      fun i => (scale eps 1 k (halfMoment v) * K) * pair w i) :
    ∃ k' : ℝ,
      lnEps eps (fun _ => 1) (fun _ => 0)
        (residual (lnEps eps (fun _ => 1) (fun _ => 0) (fun i => k * pair v i))) =
        (fun i => k' * pair w i) ∧
      k' > 0 ∧
      k'⁻¹ ^ 2 = halfMoment w + (eps / K^2) * (halfMoment v + eps * (k⁻¹)^2) := by
  have hgain : scale eps 1 k (halfMoment v) * K = scale eps K k (halfMoment v) := by
    unfold scale
    ring
  have hm (z : Fin p → ℝ) : 0 ≤ halfMoment z := by
    unfold halfMoment
    positivity
  have posScale (gain a m : ℝ) (hg : 0 < gain) (ha : 0 < a)
      (hm' : 0 ≤ m) : 0 < scale eps gain a m := by
    unfold scale
    exact mul_pos hg (div_pos ha (Real.sqrt_pos.2
      (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hm') he)))
  refine ⟨scale eps 1 (scale eps K k (halfMoment v)) (halfMoment w), ?_, ?_, ?_⟩
  · rw [paired_layerNorm, hr, hgain, paired_layerNorm]
  · exact posScale 1 _ _ zero_lt_one (posScale K k _ hK hk (hm v)) (hm w)
  · exact doublePostLN_A5 v w eps K k he hK hk

#print axioms mean_scaled_pair
#print axioms variance_scaled_pair
#print axioms paired_layerNorm
#print axioms doublePostLN_A5
#print axioms paired_layerNorm_shift
#print axioms waitRecurrence_E1
#print axioms block_A5_from_residual

end CoconutDecember
