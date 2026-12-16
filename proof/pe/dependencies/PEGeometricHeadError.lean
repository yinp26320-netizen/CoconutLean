import PEGeometricNumeric
import PEGeometricReference

/-! B.4, B.8–B.15 and I.5. Compare the executed rational first head on
its post-write cache with the exact geometric prompt at EOS. -/
namespace CoconutDecember.PEGeometricHeadError
open PldrLlm I10 I4 J3 J5 PEGeometricNumeric
open scoped BigOperators InnerProductSpace
noncomputable section

variable {p L : ℕ}

/-- With square head width and the fixed query bias the exact logit is
the stored key's active coordinate. This holds for arbitrary frozen keys. -/
theorem score_eq_key_lane {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (hr : 0 < r) (hsq : p = r^2)
    (x : Fin (p+p) → ℚ) (c : ℚ) (cache : Fin N → KV p p) (j : Fin N) :
    headScores (1 / Real.sqrt (p : ℝ))
      (realVector (projectQuery (weights hp r) (shifted x c)))
      (fun k => realVector (cache k).key) j = ((cache j).key (digitLane hp) : ℝ) := by
  let q : Fin p → ℚ := projectQuery (weights hp r) (shifted x c)
  have hq : (fun i : Fin p => (q i : ℝ)) =
      fun i => if i = digitLane hp then (r : ℝ) else 0 := by
    funext i
    have he : q i = if i = digitLane hp then (r : ℚ) else 0 :=
      projectQuery_const hp r x c i
    rw [he]
    split_ifs <;> simp
  have hs : (p : ℝ) = (r : ℝ)^2 := by exact_mod_cast hsq
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  change headScores (1 / Real.sqrt (p : ℝ)) (realVector q)
      (fun k => realVector (cache k).key) j = _
  simp only [headScores, realVector, hq, EuclideanSpace.inner_toLp_toLp, dotProduct,
    Pi.star_apply, star_trivial]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs, Real.sqrt_sq hr'.le]
  field_simp [hr'.ne']

def laneSum {N : ℕ} (s v : Fin N → ℝ) : ℝ := ∑ k, softmax s k * v k

/-- At a fixed lane, absolute value perturbation and softmax L1
perturbation account for independent key and value changes. -/
theorem laneSum_error {N : ℕ} [NeZero N] (s t v w : Fin N → ℝ) (eKey eValue : ℝ)
    (hk0 : 0 ≤ eKey) (hk : ∀ i, |s i - t i| ≤ eKey)
    (hv : ∀ i, |v i - w i| ≤ eValue) (hw : ∀ i, |w i| ≤ 1) :
    |laneSum s v - laneSum t w| ≤ eValue + 2*eKey := by
  have hValue : |laneSum s v - laneSum s w| ≤ eValue := by
    unfold laneSum
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |softmax s i * v i - softmax s i * w i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, softmax s i * eValue := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_sub, abs_mul, abs_of_nonneg (softmax_pos s i).le]
        exact mul_le_mul_of_nonneg_left (hv i) (softmax_pos s i).le
      _ = _ := by rw [← Finset.sum_mul, softmax_sum_one, one_mul]
  have hKey : |laneSum s w - laneSum t w| ≤ 2*eKey := by
    unfold laneSum
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |softmax s i * w i - softmax t i * w i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |softmax s i - softmax t i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sub_mul, abs_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
      _ ≤ _ := softmax_l1_le s t eKey hk0 hk
  exact (abs_sub_le _ _ _).trans (add_le_add hValue hKey)

private theorem readHead_lane {N : ℕ} (σ : ℝ) (q : Fin p → ℚ)
    (cache : Fin N → KV p p) (i : Fin p) :
    readHead σ (realVector q) cache i =
      laneSum (headScores σ (realVector q) (fun j => realVector (cache j).key))
        (fun j => ((cache j).value i : ℝ)) := by
  unfold readHead mixture laneSum
  change (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin p => ℝ) i) (∑ j, _) = _
  rw [map_sum]
  rfl

/-- Local prefill error from the actual executed current-row head. Input
errors are measured on the full post-write cache, so old birth grids do
not get replaced by a common grid. On the reference side one may use
the ideal BOS/digit histories and exact geometric scores. -/
theorem firstHead_lane_error {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (hr : 0 < r) (hsq : p = r^2)
    (R : ℚ) (x : Fin (p+p) → ℚ) (c : ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (ell : Fin L) (past : Fin N → KV p p)
    (t w : Fin (N+1) → ℝ) (i : Fin p) (eKey eValue : ℝ)
    (hC : 0 < C (N+1)) (hM : 0 < M (N+1) ell) (hk0 : 0 ≤ eKey)
    (hw : ∀ j, |w j| ≤ 1) :
    let result := firstHead hp r R x c a n dmax C M ell past
    let τ := peBudget (rowPrecision a 2 n (N+1)) (C (N+1)) (M (N+1) ell)
    (∀ j, ‖realVector (result.1 j).value‖ ≤ ((weights hp r).bounds R).V) →
    (∀ j, |((result.1 j).key (digitLane hp) : ℝ) - t j| ≤ eKey) →
    (∀ j, |((result.1 j).value i : ℝ) - w j| ≤ eValue) →
    |(result.2 i : ℝ) - laneSum t w| ≤ (τ : ℝ) + eValue + 2*eKey := by
  dsimp only
  intro hNorm hKey hValue
  let result := firstHead hp r R x c a n dmax C M ell past
  let q : Fin p → ℚ := projectQuery (weights hp r) (shifted x c)
  let σ := 1 / Real.sqrt (p : ℝ)
  let τ := peBudget (rowPrecision a 2 n (N+1)) (C (N+1)) (M (N+1) ell)
  have hτ : 0 < τ := by dsimp [τ, peBudget, rowUnit]; positivity
  have hDist : dist (realVector result.2) (readHead σ (realVector q) result.1) ≤ (τ : ℝ) :=
    certifiedHead_error τ ((weights hp r).bounds R).V q result.1 (show 0 < p by omega) hτ hNorm
  have hc : |(result.2 i : ℝ) - readHead σ (realVector q) result.1 i| ≤ (τ : ℝ) := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le (realVector result.2) (readHead σ (realVector q) result.1) i).trans hDist
  have hs : headScores σ (realVector q) (fun j => realVector (result.1 j).key) =
      fun j => ((result.1 j).key (digitLane hp) : ℝ) := by
    funext j
    exact score_eq_key_lane hp r hr hsq x c result.1 j
  have hb : |readHead σ (realVector q) result.1 i - laneSum t w| ≤ eValue + 2*eKey := by
    rw [readHead_lane, hs]
    exact laneSum_error _ _ _ _ eKey eValue hk0 hKey hValue hw
  exact (abs_sub_le _ _ _).trans ((add_le_add hc hb).trans_eq (by ring))

#print axioms score_eq_key_lane
#print axioms laneSum_error
#print axioms firstHead_lane_error
end
end CoconutDecember.PEGeometricHeadError
