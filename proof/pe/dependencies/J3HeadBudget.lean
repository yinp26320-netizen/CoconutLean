import SameRowAttention
import RationalHeadRead
import J3Weights

/-! J.3 pp. 128–129. Once the scaled scores and the per-term exponential
approximator are available, use the least admissible exponential and output
precision, normalize the rational weights, and round the head output once. -/
namespace CoconutDecember.J3
open I10 I4 J5 PldrLlm
open scoped BigOperators

def exponentialBits (m : ℕ) (τ V : ℚ) : ℕ :=
  dyadicBits (τ / (8 * (m : ℚ) * max 1 V))

theorem exponentialBits_le_iff (m : ℕ) (τ V : ℚ) (b : ℕ)
    (hm : 0 < m) (hτ : 0 < τ) :
    exponentialBits m τ V ≤ b ↔ rowUnit b ≤ τ / (8 * (m : ℚ) * max 1 V) :=
  dyadicBits_le_iff _ _ (by positivity)

/-- The approximator is called at the chosen exponential precision for
each negative shifted score. The zero and nonnegative rules are in expWeights. -/
def rationalHead {n d : ℕ} (approx : ℕ → ℚ → ℚ) (τ V : ℚ) (scores : Fin (n+1) → ℚ)
    (values : Fin (n+1) → Fin d → ℚ) : Fin d → ℚ :=
  let b := exponentialBits (n+1) τ V
  let z := ratioRead (expWeights (approx b) scores) values
  fun j => J1.roundDown (vectorBits d τ) (z j)

theorem rationalHead_error {n d : ℕ} (approx : ℕ → ℚ → ℚ) (τ V : ℚ)
    (scores : Fin (n+1) → ℚ) (values : Fin (n+1) → Fin d → ℚ) (hτ : 0 < τ)
    (hV : ∀ j, ‖realVector (values j)‖ ≤ (V : ℝ))
    (hExp : ∀ j, |(expWeights (approx (exponentialBits (n+1) τ V)) scores j : ℝ) -
        Real.exp (shiftScores scores j : ℝ)| ≤ (rowUnit (exponentialBits (n+1) τ V) : ℝ)) :
    dist (realVector (rationalHead approx τ V scores values))
      (mixture (softmax (fun j => (scores j : ℝ))) (fun j => realVector (values j))) ≤
      3 * (τ : ℝ) / 4 := by
  let b := exponentialBits (n+1) τ V
  let wq := expWeights (approx b) scores
  let w := fun j => Real.exp (shiftScores scores j : ℝ)
  let wa := fun j => (wq j : ℝ)
  let y := fun j => realVector (values j)
  let s := vectorBits d τ
  have hw (j : Fin (n+1)) : 0 ≤ w j := (Real.exp_pos _).le
  have hS : 0 < ∑ k, w k := softmax_denom_pos (fun j => (shiftScores scores j : ℝ))
  have hSa : 1 ≤ ∑ k, wa k := by
    change (1 : ℝ) ≤ ∑ k, (wq k : ℝ)
    exact_mod_cast expWeights_total_ge_one (approx b) scores
  have hSa0 : 0 < ∑ k, wa k := zero_lt_one.trans_le hSa
  have hpa (j : Fin (n+1)) : 0 ≤ normalizedWeight wa j := by
    apply div_nonneg _ hSa0.le
    change 0 ≤ (wq j : ℝ)
    exact_mod_cast expWeights_nonneg (approx b) scores j
  have hpaSum : ∑ k, normalizedWeight wa k = 1 := by
    simp only [normalizedWeight, ← Finset.sum_div, div_self hSa0.ne']
  have hvar : ∑ j, |normalizedWeight wa j - normalizedWeight w j| ≤
      2 * ∑ j, |wa j - w j| := normalizedWeight_l1_error w wa hw hS hSa
  have hV0 : 0 ≤ (V : ℝ) := (norm_nonneg _).trans (hV (Fin.last n))
  have hmError : ∑ j, |wa j - w j| ≤ (↑(n+1) : ℝ) * (rowUnit b : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin (n+1), (rowUnit b : ℝ) := Finset.sum_le_sum fun j _ => hExp j
      _ = _ := by simp [nsmul_eq_mul]
  have hbq : rowUnit b ≤ τ / (8 * (↑(n+1) : ℚ) * max 1 V) :=
    (exponentialBits_le_iff (n+1) τ V b (by omega) hτ).1 le_rfl
  have hb : (rowUnit b : ℝ) ≤ (τ : ℝ) / (8 * (↑(n+1) : ℝ) * max 1 (V : ℝ)) := by
    exact_mod_cast hbq
  have hunit : 0 ≤ (rowUnit b : ℝ) := by unfold rowUnit; push_cast; positivity
  have hMb : (0 : ℝ) ≤ (↑(n+1) : ℝ) * (rowUnit b : ℝ) := by positivity
  have hbudget : (V : ℝ) * (2 * ((↑(n+1) : ℝ) * (rowUnit b : ℝ))) ≤ (τ : ℝ) / 4 := by
    have hcompare := mul_le_mul_of_nonneg_right (le_max_right 1 (V : ℝ)) hMb
    have hfull := (le_div_iff₀
      (show (0 : ℝ) < 8 * (↑(n+1) : ℝ) * max 1 (V : ℝ) by positivity)).1 hb
    nlinarith only [hcompare, hfull]
  have hshift : normalizedWeight w = softmax (fun j => (scores j : ℝ)) := by
    change softmax (fun j => (shiftScores scores j : ℝ)) = _
    have he : (fun j => (shiftScores scores j : ℝ)) =
        (fun j => (scores j : ℝ) + -(maxScore scores : ℝ)) := by
      funext j
      simp [shiftScores, sub_eq_add_neg]
    rw [he, softmax_shift]
  have hMix : dist (realVector (ratioRead wq values))
        (mixture (softmax (fun j => (scores j : ℝ))) y) ≤ (τ : ℝ) / 4 := by
    rw [realVector_ratioRead, ← hshift, dist_eq_norm]
    have h := mixture_perturb_le (normalizedWeight w) (normalizedWeight wa) y y
      0 (V : ℝ) hpa hpaSum (fun j => by simp) hV
    simp only [zero_add] at h
    exact h.trans ((mul_le_mul_of_nonneg_left
      (hvar.trans (mul_le_mul_of_nonneg_left hmError (by norm_num))) hV0).trans hbudget)
  have hround : dist (realVector (rationalHead approx τ V scores values))
      (realVector (ratioRead wq values)) ≤ (τ : ℝ)/2 :=
    (roundedVector_dist_le s (ratioRead wq values)).trans (vectorBits_spec d τ hτ)
  exact (dist_triangle _ _ _).trans ((add_le_add hround hMix).trans_eq (by ring))

/-- The remaining quarter in (J.6) is for the scaled scores; the current theorem
uses its bound on the head output as an explicit prerequisite. -/
theorem rationalHead_total_error {n d : ℕ} (approx : ℕ → ℚ → ℚ) (τ V : ℚ)
    (scores : Fin (n+1) → ℚ) (values : Fin (n+1) → Fin d → ℚ)
    (ref : EuclideanSpace ℝ (Fin d)) (hτ : 0 < τ)
    (hV : ∀ j, ‖realVector (values j)‖ ≤ (V : ℝ))
    (hExp : ∀ j, |(expWeights (approx (exponentialBits (n+1) τ V)) scores j : ℝ) -
        Real.exp (shiftScores scores j : ℝ)| ≤ (rowUnit (exponentialBits (n+1) τ V) : ℝ))
    (hScore : dist (mixture (softmax (fun j => (scores j : ℝ))) (fun j => realVector (values j)))
      ref ≤ (τ : ℝ) / 4) :
    dist (realVector (rationalHead approx τ V scores values)) ref ≤ (τ : ℝ) :=
  (dist_triangle _ _ _).trans
    ((add_le_add (rationalHead_error approx τ V scores values hτ hV hExp) hScore).trans_eq (by ring))

/-- Compare an actual rational J.3 output on the just-written cache to
the exact read of the unrounded current K/V. The score and exponential
certificates are separate obligations on the approximator. -/
theorem rationalHead_after_write_error {n k d : ℕ} (s : ℕ) (approx : ℕ → ℚ → ℚ)
    (τ V : ℚ) (σ Q : ℝ) (q : EuclideanSpace ℝ (Fin k))
    (past : Fin n → KV k d) (fresh : KV k d) (scores : Fin (n+1) → ℚ)
    (hτ : 0 < τ) (hσ : 0 ≤ σ) (hQ : ‖q‖ ≤ Q)
    (hVwrite : ∀ j, ‖realVector (writeCache s past fresh j).value‖ ≤ (V : ℝ))
    (hVexact : ∀ j, ‖realVector (idealCache past fresh j).value‖ ≤ (V : ℝ))
    (hk : dist (realVector (roundKV s fresh).key) (realVector fresh.key) ≤ (τ : ℝ))
    (hv : dist (realVector (roundKV s fresh).value) (realVector fresh.value) ≤ (τ : ℝ))
    (hExp : ∀ j, |(expWeights (approx (exponentialBits (n+1) τ V)) scores j : ℝ) -
        Real.exp (shiftScores scores j : ℝ)| ≤ (rowUnit (exponentialBits (n+1) τ V) : ℝ))
    (hScore : dist (mixture (softmax (fun j => (scores j : ℝ)))
        (fun j => realVector (writeCache s past fresh j).value))
      (writeAndReadHead s σ q past fresh).2 ≤ (τ : ℝ) / 4) :
    dist (realVector (rationalHead approx τ V scores (fun j => (writeCache s past fresh j).value)))
      (readHead σ q (idealCache past fresh)) ≤ ((1 + 2 * (V : ℝ) * σ * Q) + 1) * (τ : ℝ) :=
  head_eval_error _ _ _ _ _
    (rationalHead_total_error approx τ V scores _ _ hτ hVwrite hExp hScore)
    (head_error_after_write s σ Q V τ q past fresh hσ hQ hVexact hk hv)

#guard rationalHead (fun _ _ => 0) 1 2 (![0, 0]) (![![-1], ![2]]) 0 = 1/2

#print axioms exponentialBits_le_iff
#print axioms rationalHead_error
#print axioms rationalHead_total_error
#print axioms rationalHead_after_write_error

end CoconutDecember.J3
