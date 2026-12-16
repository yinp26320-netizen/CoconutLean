import PEJ3TaylorBits
import CertifiedHead

/-! An integer replay of J.2. The common denominator is fixed by the
row's score denominator and maximum Taylor degree. Each Horner step
multiplies the accumulator by the signed score numerator. -/
namespace CoconutDecember.PEJ3Horner

open PEJ3TaylorBits J2

private def coefficient (D M k : ℕ) : ℤ :=
  (D : ℤ) ^ (M-k) * ((M.factorial/k.factorial : ℕ) : ℤ)

private theorem factorialQuotient_step {M k : ℕ} (h : k+1 ≤ M) :
    M.factorial / k.factorial = (k+1) * (M.factorial / (k+1).factorial) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k)
  rw [Nat.div_mul_cancel (Nat.factorial_dvd_factorial (show k ≤ M by omega))]
  calc
    _ = (M.factorial / (k+1).factorial) * (k+1).factorial :=
      (Nat.div_mul_cancel (Nat.factorial_dvd_factorial h)).symm
    _ = _ := by rw [Nat.factorial_succ]; ring

private theorem coefficient_step (D : ℕ) {M k : ℕ} (h : k+1 ≤ M) :
    coefficient D M k = (D : ℤ) * (k+1 : ℕ) * coefficient D M (k+1) := by
  have he : M-k = (M-(k+1))+1 := by omega
  unfold coefficient
  rw [he, pow_succ, factorialQuotient_step h]
  push_cast
  ring

/-- Move down from coefficient `c_M = 1`. At index `t`, the current
coefficient is `c_(M-t)`. -/
def seed (D M : ℕ) : ℕ → ℤ
  | 0 => 1
  | t+1 => (D : ℤ) * (M-t : ℕ) * seed D M t

private theorem seed_eq (D M t : ℕ) (ht : t ≤ M) :
    seed D M t = coefficient D M (M-t) := by
  induction t with
  | zero => simp [seed, coefficient, Nat.factorial_ne_zero]
  | succ t ih =>
      have h₁ : M-(t+1)+1 ≤ M := by omega
      have h₂ : M-(t+1)+1 = M-t := by omega
      rw [seed, ih (by omega), coefficient_step D h₁, h₂]

/-- The current coefficient and accumulator after `t` Horner steps.
There are `m` steps after initialization at `c_m`. -/
def steps (a : ℤ) (D M m : ℕ) : ℕ → ℤ × ℤ
  | 0 => let c := seed D M (M-m); (c,c)
  | t+1 =>
      let state := steps a D M m t
      let c := (D : ℤ) * (m-t : ℕ) * state.1
      (c, a * state.2 + c)

def numerator (a : ℤ) (D M m : ℕ) : ℤ := (steps a D M m m).2

private theorem steps_coefficient (a : ℤ) (D M m t : ℕ) (hm : m ≤ M) (ht : t ≤ m) :
    (steps a D M m t).1 = coefficient D M (m-t) := by
  induction t with
  | zero =>
      simp only [steps, Nat.sub_zero]
      rw [seed_eq D M (M-m) (by omega), show M-(M-m) = m by omega]
  | succ t ih =>
      have h₁ : m-(t+1)+1 ≤ M := by omega
      have h₂ : m-(t+1)+1 = m-t := by omega
      rw [steps, coefficient_step D h₁, h₂]
      exact congrArg (fun z => (D : ℤ) * (m-t : ℕ) * z) (ih (by omega))

/-- At each stage the accumulator, multiplied by the remaining power,
is exactly the high-degree part of the current Taylor numerator. -/
theorem steps_scaled_eq (a : ℤ) (D M m t : ℕ) (hm : m ≤ M) (ht : t ≤ m) :
    (steps a D M m t).2 * a^(m-t) =
      ∑ k ∈ Finset.range (t+1), termNumerator a D M (m-k) := by
  induction t with
  | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
      change seed D M (M-m) * a^m = termNumerator a D M m
      rw [seed_eq D M (M-m) (by omega), show M-(M-m) = m by omega]
      unfold coefficient termNumerator
      ring
  | succ t ih =>
      have he : m-t = (m-(t+1))+1 := by omega
      have hc : (D : ℤ) * (m-t : ℕ) * (steps a D M m t).1 =
          coefficient D M (m-(t+1)) := by
        have h := steps_coefficient a D M m (t+1) hm ht
        exact h
      rw [Finset.sum_range_succ, ← ih (by omega)]
      change (a * (steps a D M m t).2 + (D : ℤ) * (m-t : ℕ) * (steps a D M m t).1) *
          a^(m-(t+1)) = (steps a D M m t).2 * a^(m-t) + termNumerator a D M (m-(t+1))
      rw [hc, he, pow_succ]
      unfold coefficient termNumerator
      ring

private theorem coefficient_bound (D M k B : ℕ) (hD : D ≤ B) :
    (coefficient D M k).natAbs ≤ B^(M-k) * M.factorial := by
  simp only [coefficient, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hD _) (Nat.div_le_self _ _)

/-- A bound on the actual Horner intermediate accumulator, before
multiplication by the remaining power. `B` bounds both short operands. -/
theorem steps_bound (a : ℤ) (D M m t B : ℕ) (ha : a.natAbs ≤ B) (hD : D ≤ B)
    (hm : m ≤ M) (ht : t ≤ m) :
    (steps a D M m t).2.natAbs ≤ (t+1) * (B^(M-(m-t)) * M.factorial) := by
  induction t with
  | zero =>
      simp only [steps, Nat.sub_zero, Nat.zero_add, one_mul]
      rw [seed_eq D M (M-m) (by omega), show M-(M-m) = m by omega]
      exact coefficient_bound D M m B hD
  | succ t ih =>
      have he : M-(m-(t+1)) = (M-(m-t))+1 := by omega
      let c := (steps a D M m (t+1)).1
      let v := (steps a D M m t).2
      have hc : c.natAbs ≤ B^(M-(m-(t+1))) * M.factorial := by
        unfold c
        rw [steps_coefficient a D M m (t+1) hm ht]
        exact coefficient_bound D M (m-(t+1)) B hD
      have hv : (a*v).natAbs ≤ (t+1) * (B^(M-(m-(t+1))) * M.factorial) := by
        rw [Int.natAbs_mul]
        refine (Nat.mul_le_mul ha (ih (by omega))).trans_eq ?_
        rw [he, pow_succ]
        ring
      change (a*v+c).natAbs ≤ _
      refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add hv hc).trans_eq ?_)
      ring

theorem numerator_eq_prefix (a : ℤ) (D M m : ℕ) (hm : m ≤ M) :
    numerator a D M m = prefixNumerator a D M (m+1) := by
  unfold numerator prefixNumerator
  have h := steps_scaled_eq a D M m m hm (le_refl _)
  rw [Nat.sub_self, pow_zero, mul_one] at h
  exact h.trans (by simpa using
    Finset.sum_range_reflect (fun k => termNumerator a D M k) (m+1))

theorem numerator_div_eq_taylor (a : ℤ) {D M m : ℕ} (hD : 0 < D) (hm : m ≤ M) :
    (numerator a D M m : ℚ) / (commonDen D M : ℚ) =
      taylor (m+1) ((a : ℚ) / (D : ℚ)) := by
  rw [numerator_eq_prefix a D M m hm]
  exact (taylor_prefix_eq a hD (by omega)).symm

/-- Independent candidate implementation. Branch selection, the exact
truncation degree and the position of clipping agree with `rationalExp`. -/
def replayExp (b : ℕ) (a : ℤ) (D M : ℕ) : ℚ :=
  let x := (a : ℚ) / (D : ℚ)
  if x = 0 then 1 else if x < -(b : ℚ) then 0 else
    max 0 (min 1 ((numerator a D M (6*b+2) : ℚ) / (commonDen D M : ℚ)))

theorem replayExp_eq (b : ℕ) (a : ℤ) {D M : ℕ} (hD : 0 < D) (hM : 6*b+2 ≤ M) :
    replayExp b a D M = rationalExp b ((a : ℚ) / (D : ℚ)) := by
  unfold replayExp rationalExp
  rw [numerator_div_eq_taylor a hD hM]
  rfl

/-- Changes only the exponential evaluator. It preserves the inclusive
weight sum, final quotient and the specified single output-grid write. -/
def replayHead {n d : ℕ} (τ V : ℚ) (D M : ℕ) (scoreNum : Fin (n+1) → ℤ)
    (values : Fin (n+1) → Fin d → ℚ) : Fin d → ℚ :=
  let b := J3.exponentialBits (n+1) τ V
  fun j => J1.roundDown (J5.vectorBits d τ)
    (I10.ratioRead (fun i => replayExp b (scoreNum i) D M) values j)

theorem replayHead_eq {n d : ℕ} (τ V : ℚ) (D M : ℕ) (scoreNum : Fin (n+1) → ℤ)
    (scores : Fin (n+1) → ℚ) (values : Fin (n+1) → Fin d → ℚ)
    (hD : 0 < D) (hM : 6*J3.exponentialBits (n+1) τ V+2 ≤ M)
    (hs : ∀ i, I10.shiftScores scores i = (scoreNum i : ℚ)/(D : ℚ)) :
    replayHead τ V D M scoreNum values = J3.rationalHead rationalExp τ V scores values := by
  let b := J3.exponentialBits (n+1) τ V
  have hw : (fun i => replayExp b (scoreNum i) D M) = I10.expWeights (rationalExp b) scores := by
    funext i
    rw [replayExp_eq b (scoreNum i) hD hM, ← hs i]
    unfold I10.expWeights
    dsimp only
    split
    · rename_i hzero
      rw [hzero, rationalExp_zero]
    · exact (max_eq_right (rationalExp_nonneg b (I10.shiftScores scores i))).symm
  unfold replayHead J3.rationalHead
  exact congrArg (fun weights => fun j => J1.roundDown (J5.vectorBits d τ)
    (I10.ratioRead weights values j)) hw

/-- The candidate uses the original cache update and includes that entry
in the read. The comparison covers the two components of the row output. -/
def replayHeadStep {n k d : ℕ} (bits : ℕ) (τ V : ℚ) (D M : ℕ)
    (scoreNum : Fin (n+1) → ℤ) (past : Fin n → I10.KV k d) (fresh : I10.KV k d) :
    (Fin (n+1) → I10.KV k d) × (Fin d → ℚ) :=
  let stored := I10.writeCache bits past fresh
  (stored, replayHead τ V D M scoreNum (fun i => (stored i).value))

theorem replayHeadStep_eq {n k d : ℕ} (bits : ℕ) (τ V : ℚ) (D M : ℕ)
    (scoreNum : Fin (n+1) → ℤ) (q : Fin k → ℚ) (past : Fin n → I10.KV k d)
    (fresh : I10.KV k d) (hD : 0 < D) (hM : 6*J3.exponentialBits (n+1) τ V+2 ≤ M)
    (hs : ∀ i, I10.shiftScores (J3.headRationalScores τ V q (I10.writeCache bits past fresh)) i =
      (scoreNum i : ℚ)/(D : ℚ)) :
    replayHeadStep bits τ V D M scoreNum past fresh = J3.certifiedHeadStep bits τ V q past fresh := by
  unfold replayHeadStep J3.certifiedHeadStep J3.certifiedHead
  exact congrArg (fun v => (I10.writeCache bits past fresh, v))
    (replayHead_eq τ V D M scoreNum _ _ hD hM hs)

#print axioms steps_scaled_eq
#print axioms steps_bound
#print axioms numerator_eq_prefix
#print axioms numerator_div_eq_taylor
#print axioms replayExp_eq
#print axioms replayHead_eq
#print axioms replayHeadStep_eq

end CoconutDecember.PEJ3Horner
