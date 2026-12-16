import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Lemma D.3 (139-page draft, p. 79). The executable search compares
natural-number products. It doubles from one to the first failure, then
bisects the resulting integer interval to adjacent indices. -/

namespace Coconut.DyadicSqrtEnclosure

def squareValue (denominator m : ℕ) : ℕ := denominator * m^2

private theorem squareValue_mono (denominator : ℕ) : Monotone (squareValue denominator) := by
  intro a b hab
  unfold squareValue
  gcongr

/-- A fuel cap limits only the number of doublings. An answer always
comes from an actual failed comparison, including the last trial. -/
private def trialSearch (denominator limit : ℕ) : ℕ → ℕ → Option ℕ
  | 0, trial => if squareValue denominator trial ≤ limit then none else some trial
  | fuel + 1, trial =>
    if squareValue denominator trial ≤ limit then
      trialSearch denominator limit fuel (2*trial)
    else some trial

private theorem trialSearch_spec (denominator limit fuel trial : ℕ)
    (hcap : limit < squareValue denominator (trial*2^fuel)) :
    ∃ j ≤ fuel, trialSearch denominator limit fuel trial = some (trial*2^j) ∧
      limit < squareValue denominator (trial*2^j) ∧
      ∀ k < j, squareValue denominator (trial*2^k) ≤ limit := by
  induction fuel generalizing trial with
  | zero =>
    simp only [pow_zero, mul_one] at hcap
    refine ⟨0, le_rfl, ?_, ?_, ?_⟩
    · simp [trialSearch, not_le.mpr hcap]
    · simpa using hcap
    · omega
  | succ fuel ih =>
    by_cases h : squareValue denominator trial ≤ limit
    · have hstep (k : ℕ) : (2*trial)*2^k = trial*2^(k+1) := by
        rw [pow_succ]
        ring
      have hcap' : limit < squareValue denominator ((2*trial)*2^fuel) := by
        rwa [hstep]
      obtain ⟨j, hj, hrun, hfail, hprev⟩ := ih (2*trial) hcap'
      rw [hstep] at hrun hfail
      refine ⟨j+1, by omega, ?_, hfail, ?_⟩
      · simpa only [trialSearch, if_pos h] using hrun
      · intro k hk
        cases k with
        | zero => simpa using h
        | succ k =>
          rw [← hstep]
          exact hprev k (by omega)
    · refine ⟨0, Nat.zero_le _, ?_, ?_, ?_⟩
      · simp [trialSearch, h]
      · simpa using lt_of_not_ge h
      · omega

def doublingUpper (denominator limit : ℕ) : ℕ :=
  (trialSearch denominator limit (Nat.clog 2 (limit+1)) 1).getD 1

/-- The returned trial is the first power of two whose square fails the
comparison. The natural logarithm cap never cuts off a valid search. -/
theorem doublingUpper_spec {denominator : ℕ} (hB : 0 < denominator) (limit : ℕ) :
    ∃ j : ℕ, doublingUpper denominator limit = 2^j ∧
      limit < squareValue denominator (2^j) ∧
      ∀ k < j, squareValue denominator (2^k) ≤ limit := by
  let fuel := Nat.clog 2 (limit+1)
  have hpow : limit+1 ≤ 2^fuel :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).1 le_rfl
  have hpos : 1 ≤ 2^fuel := by omega
  have hB' : 1 ≤ denominator := by omega
  have hsq : 2^fuel ≤ (2^fuel : ℕ)^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_right (2^fuel) hpos
  have hval : (2^fuel : ℕ)^2 ≤ squareValue denominator (2^fuel) := by
    unfold squareValue
    simpa using Nat.mul_le_mul_right ((2^fuel : ℕ)^2) hB'
  have hcap : limit < squareValue denominator (1*2^fuel) := by
    simp only [one_mul]
    exact (Nat.lt_succ_self limit).trans_le ((hpow.trans hsq).trans hval)
  obtain ⟨j, _, hrun, hfail, hprev⟩ := trialSearch_spec denominator limit fuel 1 hcap
  simp only [one_mul] at hrun hfail hprev
  refine ⟨j, ?_, hfail, hprev⟩
  change (trialSearch denominator limit fuel 1).getD 1 = 2^j
  rw [hrun]
  rfl

/-- Integer midpoint search. A gap of one terminates the recursion. -/
def bisect (denominator limit : ℕ) (lo hi : ℕ) : ℕ :=
  if lo + 1 < hi then
    let mid := lo + (hi-lo)/2
    if squareValue denominator mid ≤ limit then bisect denominator limit mid hi
    else bisect denominator limit lo mid
  else lo
termination_by hi-lo
decreasing_by all_goals omega

private theorem bisect_spec (denominator limit lo hi : ℕ) (hlt : lo < hi)
    (hlo : squareValue denominator lo ≤ limit) (hhi : limit < squareValue denominator hi) :
    let out := bisect denominator limit lo hi
    squareValue denominator out ≤ limit ∧ limit < squareValue denominator (out+1) := by
  rw [bisect]
  by_cases h : lo+1 < hi
  · simp only [if_pos h]
    set mid := lo + (hi-lo)/2 with hmid
    by_cases hm : squareValue denominator mid ≤ limit
    · simp only [if_pos hm]
      exact bisect_spec denominator limit mid hi (by omega) hm hhi
    · simp only [if_neg hm]
      exact bisect_spec denominator limit lo mid (by omega) hlo (lt_of_not_ge hm)
  · simp only [if_neg h]
    have hadj : lo+1 = hi := by omega
    exact ⟨hlo, by rwa [hadj]⟩
termination_by hi-lo
decreasing_by all_goals omega

def rootIndex (A B r : ℕ) : ℕ :=
  let limit := 4^r*A
  bisect B limit 0 (doublingUpper B limit)

/-- Both sides of the integer comparison at the returned grid index. -/
theorem rootIndex_spec (A : ℕ) {B : ℕ} (hB : 0 < B) (r : ℕ) :
    let m := rootIndex A B r
    B*m^2 ≤ 4^r*A ∧ 4^r*A < B*(m+1)^2 := by
  obtain ⟨j, hupper, hfail, _⟩ := doublingUpper_spec hB (4^r*A)
  have hpos : 0 < doublingUpper B (4^r*A) := by rw [hupper]; positivity
  exact bisect_spec B (4^r*A) 0 _ hpos (by simp [squareValue]) (by rwa [hupper])

theorem rootIndex_greatest (A : ℕ) {B : ℕ} (hB : 0 < B) (r k : ℕ) :
    k ≤ rootIndex A B r ↔ B*k^2 ≤ 4^r*A := by
  obtain ⟨hlo, hhi⟩ := rootIndex_spec A hB r
  constructor
  · intro hk
    exact (squareValue_mono B hk).trans hlo
  · intro hk
    by_contra h
    have hge : rootIndex A B r + 1 ≤ k := by omega
    exact (not_le_of_gt hhi) ((squareValue_mono B hge).trans hk)


/-- The nonzero case returns adjacent dyadic grid points. Zero is returned
exactly without invoking either search. -/
def enclose (A B r : ℕ) : ℚ × ℚ :=
  if A = 0 then (0, 0)
  else
    let m := rootIndex A B r
    ((m : ℚ) / 2^r, ((m : ℚ)+1) / 2^r)

theorem enclose_zero (B r : ℕ) : enclose 0 B r = (0, 0) := rfl

theorem enclose_positive_spec {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (r : ℕ) :
    let out := enclose A B r
    (out.1 : ℝ) ≤ Real.sqrt ((A : ℝ)/B) ∧
      Real.sqrt ((A : ℝ)/B) < (out.2 : ℝ) ∧
      out.2 - out.1 = 1/(2 : ℚ)^r := by
  let m := rootIndex A B r
  obtain ⟨hlo, hhi⟩ := rootIndex_spec A hB r
  have hloR : (B : ℝ)*(m : ℝ)^2 ≤ (4 : ℝ)^r*(A : ℝ) := by exact_mod_cast hlo
  have hhiR : (4 : ℝ)^r*(A : ℝ) < (B : ℝ)*((m : ℝ)+1)^2 := by exact_mod_cast hhi
  have hpow : ((2 : ℝ)^r)^2 = (4 : ℝ)^r := by
    rw [← pow_mul, Nat.mul_comm r 2, pow_mul]
    norm_num
  have hscale : 0 < (4 : ℝ)^r := by positivity
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hL : ((m : ℝ)/(2 : ℝ)^r)^2 ≤ (A : ℝ)/B := by
    rw [div_pow, hpow, div_le_div_iff₀ hscale hBR]
    simpa only [mul_comm] using hloR
  have hU : (A : ℝ)/B < (((m : ℝ)+1)/(2 : ℝ)^r)^2 := by
    rw [div_pow, hpow, div_lt_div_iff₀ hBR hscale]
    simpa only [mul_comm] using hhiR
  simp only [enclose, if_neg hA.ne', Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_add, Rat.cast_one]
  refine ⟨Real.le_sqrt_of_sq_le hL, (Real.sqrt_lt' (by positivity)).2 hU, ?_⟩
  rw [← sub_div]
  congr 1
  ring

/-- Sound enclosure and width bound including the zero radicand. -/
theorem enclose_spec (A : ℕ) {B : ℕ} (hB : 0 < B) (r : ℕ) :
    let out := enclose A B r
    (out.1 : ℝ) ≤ Real.sqrt ((A : ℝ)/B) ∧
      Real.sqrt ((A : ℝ)/B) ≤ (out.2 : ℝ) ∧
      out.2 - out.1 ≤ 1/(2 : ℚ)^r := by
  cases A with
  | zero =>
    simp [enclose_zero]
  | succ A =>
    obtain ⟨hl, hu, hw⟩ := enclose_positive_spec (Nat.succ_pos A) hB r
    exact ⟨hl, hu.le, hw.le⟩

#print axioms doublingUpper_spec
#print axioms rootIndex_spec
#print axioms rootIndex_greatest
#print axioms enclose_zero
#print axioms enclose_positive_spec
#print axioms enclose_spec

#guard enclose 0 7 4 == (0, 0)
#guard doublingUpper 3 32 == 4
#guard rootIndex 1 4 1 == 1
-- Even on an exact positive grid point the upper endpoint is the next point.
#guard enclose 1 4 1 == (1/2, 1)
#guard enclose 24 4 1 == (2, 5/2)
#guard enclose 25 4 1 == (5/2, 3)
#guard enclose 26 4 1 == (5/2, 3)
#guard enclose 1 5 0 == (0, 1)

end Coconut.DyadicSqrtEnclosure
