import HeadScores
import SameRowCache

/-! J.3 (pp. 128–129) and J.4 (p. 130): perform the dot products on
the rational cache, then scale all scores with one rational reciprocal.
The endpoint search uses the integer radicand d_h and bracket [1,d_h+1]. -/
namespace CoconutDecember.J3
open I10 J4 J5
open scoped BigOperators InnerProductSpace

def scoreTolerance (τ V : ℚ) : ℚ := τ / (8 * max 1 V)

theorem scoreTolerance_pos (τ V : ℚ) (hτ : 0 < τ) : 0 < scoreTolerance τ V := by
  unfold scoreTolerance
  exact div_pos hτ (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

def rationalDot {k : ℕ} (q key : Fin k → ℚ) : ℚ := ∑ i, q i * key i

theorem rationalDot_cast {k : ℕ} (q key : Fin k → ℚ) :
    (rationalDot q key : ℝ) = ⟪realVector q, realVector key⟫_ℝ := by
  simp [rationalDot, realVector, PiLp.inner_apply, Rat.cast_sum, mul_comm]

/-- D₀ is an effective upper bound on every absolute logit before scaling. -/
def dotBound {n k v : ℕ} (q : Fin k → ℚ) (cache : Fin n → KV k v) : ℚ :=
  ∑ j, |rationalDot q (cache j).key|

theorem dot_le_bound {n k v : ℕ} (q : Fin k → ℚ) (cache : Fin n → KV k v) (j : Fin n) :
    |rationalDot q (cache j).key| ≤ dotBound q cache :=
  Finset.single_le_sum (f := fun p => |rationalDot q (cache p).key|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)

def scaleWidth (tol D₀ : ℚ) : ℚ := rowUnit (dyadicBits (tol / max 1 D₀))

def scaleDen (d : ℕ) (δ : ℚ) : ℚ :=
  (sqrtBracket d δ 1 ((d : ℚ)+1) (bisectionFuel δ 1 ((d : ℚ)+1))).2

def headScale (d : ℕ) (tol D₀ : ℚ) : ℚ := 1 / scaleDen d (scaleWidth tol D₀)

/-- The computed scale meets the absolute reciprocal error in J.3. -/
theorem headScale_error (d : ℕ) (tol D₀ : ℚ) (hd : 0 < d) (hTol : 0 < tol) :
    |(headScale d tol D₀ : ℝ) - 1 / Real.sqrt (d : ℝ)| ≤ ((tol / max 1 D₀ : ℚ) : ℝ) := by
  let δ := scaleWidth tol D₀
  have hM : (0 : ℚ) < max 1 D₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hδ : 0 < δ := by dsimp [δ, scaleWidth, rowUnit]; positivity
  have htol : δ ≤ tol / max 1 D₀ := dyadicBits_spec _ (div_pos hTol hM)
  have hdq : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hd0 : (0 : ℚ) ≤ (d : ℚ) := by positivity
  have hhi : (d : ℚ) ≤ ((d : ℚ) + 1)^2 := by nlinarith only [hd0, sq_nonneg (d : ℚ)]
  obtain ⟨hlo, hupper, hw⟩ := sqrtBracket_upper d δ 1 ((d : ℚ)+1) _ zero_lt_one
    (by linarith) (by simpa using hdq) hhi hδ.le (bisectionFuel_sufficient δ 1 ((d : ℚ)+1) hδ)
  have hL : 1 ≤ Real.sqrt (d : ℝ) := by exact_mod_cast hlo
  have hU : Real.sqrt (d : ℝ) ≤ (scaleDen d δ : ℝ) := by simpa only [scaleDen, Rat.cast_natCast] using hupper
  have hW : (scaleDen d δ : ℝ) - Real.sqrt (d : ℝ) ≤ δ := by simpa only [scaleDen, Rat.cast_natCast] using hw
  have hrecip := divide_error 1 1 _ _ _ zero_lt_one hL hU hW
  have hδ' : (δ : ℝ) ≤ ((tol / max 1 D₀ : ℚ) : ℝ) := by exact_mod_cast htol
  unfold headScale
  rw [Rat.cast_div, Rat.cast_one, abs_sub_comm]
  exact (by simpa only [abs_one, one_mul, one_pow, div_one] using hrecip :
    |1 / Real.sqrt (d : ℝ) - 1 / (scaleDen d δ : ℝ)| ≤ (δ : ℝ)) |>.trans hδ'

def headRationalScores {n k v : ℕ} (τ V : ℚ) (q : Fin k → ℚ)
    (cache : Fin n → KV k v) (j : Fin n) : ℚ :=
  headScale k (scoreTolerance τ V) (dotBound q cache) * rationalDot q (cache j).key

/-- The reference uses the same rational query and cached keys as the
algorithm, including a newly rounded key if the caller supplied writeCache. -/
theorem headRationalScores_error {n k v : ℕ} (τ V : ℚ) (q : Fin k → ℚ)
    (cache : Fin n → KV k v) (hk : 0 < k) (hτ : 0 < τ) (j : Fin n) :
    |(headRationalScores τ V q cache j : ℝ) -
       headScores (1 / Real.sqrt (k : ℝ)) (realVector q) (fun p => realVector (cache p).key) j| ≤
      (scoreTolerance τ V : ℝ) := by
  let tol := scoreTolerance τ V
  let D₀ := dotBound q cache
  have hscale := headScale_error k tol D₀ hk (scoreTolerance_pos τ V hτ)
  have hM : (0 : ℚ) < max 1 D₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdot := (dot_le_bound q cache j).trans (le_max_right 1 D₀)
  have hdot' : |(rationalDot q (cache j).key : ℝ)| ≤ ((max 1 D₀ : ℚ) : ℝ) := by
    exact_mod_cast hdot
  have hq : (0 : ℚ) ≤ tol / max 1 D₀ := (div_pos (scoreTolerance_pos τ V hτ) hM).le
  have hm : ((tol / max 1 D₀ : ℚ) : ℝ) * ((max 1 D₀ : ℚ) : ℝ) = (tol : ℝ) := by
    exact_mod_cast div_mul_cancel₀ tol hM.ne'
  unfold headRationalScores headScores
  rw [Rat.cast_mul, ← rationalDot_cast, ← sub_mul, abs_mul]
  exact (mul_le_mul hscale hdot' (abs_nonneg _) (by exact_mod_cast hq)).trans_eq hm

#print axioms rationalDot_cast
#print axioms headScale_error
#print axioms headRationalScores_error

end CoconutDecember.J3
