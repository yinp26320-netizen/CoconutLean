import Coconut.MomentAccError

/-! Appendix F.3, Lemma F.5. The accumulator starts at zero. Each completed
round adds its signed, scaled product, using the coefficient and reading
of that same round. -/
namespace Coconut.MomentAccPrefix

open Finset
open scoped BigOperators

variable {K : Type*} [Field K]

def acc (approx t : ℕ → K) (E : K) : ℕ → K
  | 0 => 0
  | r + 1 => acc approx t E r + approx r * t r / E

private theorem unscale (approx t : ℕ → K) (E : K) (hne : E ≠ 0) (r : ℕ) :
    E * acc approx t E r = ∑ j ∈ range r, approx j * t j := by
  induction r with
  | zero => simp [acc]
  | succ r ih =>
    rw [acc, mul_add, ih, sum_range_succ, mul_comm E (_ / E), div_mul_cancel₀ _ hne]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Only readings and coefficients with index strictly below the cut r
are needed. The scale lower bound uses the planned length n. -/
theorem accPrefix_spec (n r : ℕ) (hn : 0 < n) (hr : r ≤ n)
    (approx t : ℕ → K) (C E : K) (hC : 0 ≤ C)
    (hscale : 4 * (n : K) * (C+1) ≤ E)
    (ha : ∀ j < r, |approx j| ≤ C+1)
    (ht : ∀ j < r, 0 ≤ t j ∧ t j ≤ 1) :
    E * acc approx t E r = (∑ j ∈ range r, approx j * t j) ∧
      |acc approx t E r| ≤ 1/4 := by
  have hn' : (0 : K) < n := by exact_mod_cast hn
  have hC1 : 0 < C+1 := by linarith
  have hE : 0 < E := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hn') hC1) hscale
  have hsum := unscale approx t E hE.ne' r
  refine ⟨hsum, ?_⟩
  refine le_of_mul_le_mul_left ?_ hE
  calc
    E * |acc approx t E r| = |∑ j ∈ range r, approx j * t j| := by
      rw [← hsum, abs_mul, abs_of_pos hE]
    _ ≤ ∑ j ∈ range r, |approx j * t j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range r, (C+1) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨h0, h1⟩ := ht j (mem_range.mp hj)
      rw [abs_mul, abs_of_nonneg h0]
      simpa using mul_le_mul (ha j (mem_range.mp hj)) h1 h0 hC1.le
    _ = (r : K) * (C+1) := by simp [nsmul_eq_mul]
    _ ≤ (n : K) * (C+1) := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hC1.le
    _ ≤ E * (1/4) := by nlinarith only [hscale]

/-- At the full prefix, substitute the unscaled accumulator for the
approximate sum in the previously certified error estimate (F.6). -/
theorem accFinal_error (n : ℕ) (hn : 0 < n) (a approx m t : ℕ → K)
    (C E ν ξ θ δ : K) (hmass : (∑ j ∈ range n, |a j|) ≤ C)
    (hscale : 4 * (n : K) * (C+1) ≤ E) (happrox : ∀ j < n, |approx j| ≤ C+1)
    (ht : ∀ j < n, 0 ≤ t j ∧ t j ≤ 1)
    (hm : ∀ j < n, |t j - m j| ≤ ν + ξ / 16)
    (ha : ∀ j < n, |approx j - a j| ≤ θ)
    (hδ : 0 < δ) (hν : 0 ≤ ν) (hξ : ξ = ν)
    (hprec : ν ≤ δ / (8 * (C + 1))) (hθ : 0 ≤ θ) (hcoef : θ ≤ δ / (4 * (n : K))) :
    |E * acc approx t E n - ∑ j ∈ range n, a j * m j| ≤ C * (ν + ξ / 16) + (n : K) * θ ∧
      C * (ν + ξ / 16) + (n : K) * θ ≤ 49 * δ / 128 ∧ 49 * δ / 128 < δ := by
  have hC := (sum_nonneg fun j _ => abs_nonneg (a j)).trans hmass
  rw [(accPrefix_spec n n hn le_rfl approx t C E hC hscale happrox ht).1]
  exact MomentAccError.momentAcc_error n hn a approx m t C ν ξ θ δ hmass ht hm ha
    hδ hν hξ hprec hθ hcoef

-- Three signed rounds with a dyadic scale. The final coefficient has error 2⁻¹⁶.
private def sampleCoeff (j : ℕ) : ℚ :=
  if j = 0 then -(1/2) else if j = 1 then 1/4 else 1/4 + 1/65536

example (a t : ℕ → ℚ) (E : ℚ) : acc a t E 0 = 0 := rfl
example : acc sampleCoeff (fun _ => 1) 32 1 = -(1/64) := by norm_num [acc, sampleCoeff]
example : acc sampleCoeff (fun _ => 1) 32 2 = -(1/128) := by norm_num [acc, sampleCoeff]
example : 32 * acc sampleCoeff (fun _ => 1) 32 3 = 1/65536 := by norm_num [acc, sampleCoeff]

-- The quarter bound can be attained by a signed update.
example : |acc (fun _ => (-2 : ℚ)) (fun _ => 1) 8 1| = 1/4 := by
  rw [abs_of_nonpos (by norm_num [acc])]
  norm_num [acc]

#print axioms accPrefix_spec
#print axioms accFinal_error

end Coconut.MomentAccPrefix
