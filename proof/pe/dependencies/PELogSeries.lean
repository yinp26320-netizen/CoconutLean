import RowBudget
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.BigOperators

/-! Appendix J.6, (J.11): executable rational odd series for `log B`
and its certificate. A finite linear cap bounds the search for the first
term count whose rational tail bound meets the requested tolerance. -/

namespace CoconutDecember.PELogSeries

open scoped BigOperators
open Finset Set J5

def argument (B : ℚ) : ℚ := (B - 1) / (B + 1)

theorem argument_bounds (B : ℚ) (hB : 1 < B) :
    0 < argument B ∧ argument B < 1 := by
  have hp : 0 < B + 1 := by linarith
  exact ⟨div_pos (by linarith) hp, (div_lt_iff₀ hp).2 (by linarith)⟩

def logSeries (B : ℚ) (R : ℕ) : ℚ :=
  2 * ∑ r ∈ range R, argument B ^ (2*r + 1) / (2*(r : ℚ) + 1)

def tailBound (B : ℚ) (R : ℕ) : ℚ :=
  2 * argument B ^ (2*R+1) / ((2*(R : ℚ)+1) * (1 - argument B ^ 2))

/-- Mathlib's derivative of the half-log remainder gives the sharp J.11
bound by comparing it to a function with a larger derivative on `[0,z]`. -/
private theorem halfLog_remainder_le (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) (R : ℕ) :
    (1/2 : ℝ) * Real.log ((1+z)/(1-z)) -
      (∑ r ∈ range R, z ^ (2*r+1) / (2*(r : ℝ)+1)) ≤
        z ^ (2*R+1) / (2*(R : ℝ)+1) / (1-z^2) := by
  let F (x : ℝ) := (1/2 : ℝ) * Real.log ((1+x)/(1-x)) -
    ∑ r ∈ range R, x ^ (2*r+1) / (2*(r : ℝ)+1)
  let G (x : ℝ) := x ^ (2*R+1) / (2*(R : ℝ)+1) / (1-x^2)
  let H (x : ℝ) := G x - F x
  let D (x : ℝ) := (x ^ (2*R+1) / (2*(R : ℝ)+1) * (2*x)) / (1-x^2)^2
  have hstep (y : ℝ) (hy : y ∈ Icc 0 z) : HasDerivAt H (D y) y := by
    have hy1 : y < 1 := hy.2.trans_lt hz1
    have hym1 : -1 < y := (by norm_num : (-1 : ℝ) < 0).trans_le hy.1
    have hy2 : 0 < 1-y^2 := by
      have := mul_pos (sub_pos.mpr hy1) (by linarith [hy.1] : 0 < 1+y)
      nlinarith only [this]
    have hF : HasDerivAt F ((y^2)^R / (1-y^2)) y :=
      Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range R hym1 hy1
    have hNum : HasDerivAt (fun x : ℝ => x ^ (2*R+1) / (2*(R : ℝ)+1))
        (y^(2*R)) y := by
      refine ((hasDerivAt_pow (2*R+1) y).div_const (2*(R : ℝ)+1)).congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp
    have hDen : HasDerivAt (fun x : ℝ => 1-x^2) (-(2*y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_sub (1 : ℝ)
    refine ((hNum.div hDen hy2.ne').sub hF).congr_deriv ?_
    dsimp only [D]
    rw [← pow_mul]
    field_simp [hy2.ne']
    ring
  have hmono : MonotoneOn H (Icc 0 z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y hy => (hstep y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hstep y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hy0 := (show y ∈ Icc 0 z from interior_subset hy).1
    unfold D
    positivity
  have h0 : H 0 = 0 := by simp [H, G, F]
  have hm := hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
  rw [h0] at hm
  exact sub_nonneg.mp hm

/-- The rational partial sum and the rational J.11 bound enclose `log B`,
with the manuscript's factor `2R+1` in the denominator. -/
theorem logSeries_enclosure (B : ℚ) (hB : 1 < B) (R : ℕ) :
    (logSeries B R : ℝ) < Real.log (B : ℝ) ∧
    Real.log (B : ℝ) - (logSeries B R : ℝ) ≤ (tailBound B R : ℝ) := by
  let z := (argument B : ℝ)
  have hz : 0 < z := by
    dsimp only [z]
    exact_mod_cast (argument_bounds B hB).1
  have hz1 : z < 1 := by
    dsimp only [z]
    exact_mod_cast (argument_bounds B hB).2
  have hBr : (1 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBplus : (B : ℝ)+1 ≠ 0 := ne_of_gt (by linarith)
  have hzEq : z = ((B : ℝ)-1)/((B : ℝ)+1) := by simp [z, argument]
  have harg : (1+z)/(1-z) = (B : ℝ) := by
    apply (div_eq_iff (sub_pos.mpr hz1).ne').2
    rw [hzEq]
    field_simp [hBplus]
    ring
  have hlo := Real.sum_range_le_log_div hz.le hz1 (R+1)
  rw [Finset.sum_range_succ] at hlo
  have hnext : 0 < z^(2*R+1) / (2*(R : ℝ)+1) := by positivity
  have hhi := halfLog_remainder_le z hz.le hz1 R
  rw [harg] at hlo hhi
  push_cast [logSeries, tailBound]
  change 2 * (∑ r ∈ range R, z ^ (2*r+1) / (2*(r : ℝ)+1)) < Real.log (B : ℝ) ∧
    Real.log (B : ℝ) - 2 * (∑ r ∈ range R, z ^ (2*r+1) / (2*(r : ℝ)+1)) ≤
      2*z^(2*R+1) / ((2*(R : ℝ)+1)*(1-z^2))
  constructor
  · linarith only [hlo, hnext]
  · have hf : 2*z^(2*R+1) / ((2*(R : ℝ)+1)*(1-z^2)) =
        2 * (z^(2*R+1) / (2*(R : ℝ)+1) / (1-z^2)) := by
      rw [div_div, mul_div_assoc]
    rw [hf]
    linarith only [hhi]

/-- A fixed block of this many terms halves the geometric envelope. -/
def block (B : ℚ) : ℕ := ⌈B + 1⌉₊

private theorem power_block_le_half (B : ℚ) (hB : 1 < B) :
    argument B ^ block B ≤ 1/2 := by
  have hz := (argument_bounds B hB).1
  have hBlock : B+1 ≤ (block B : ℚ) := Nat.le_ceil _
  have hde : 0 < B-1 := sub_pos.mpr hB
  have hinv : (argument B)⁻¹ - 1 = 2/(B-1) := by
    unfold argument
    rw [inv_div]
    field_simp
    ring
  have ha : (1 : ℚ) ≤ (block B : ℚ) * ((argument B)⁻¹ - 1) := by
    rw [hinv, ← mul_div_assoc]
    apply (le_div_iff₀ hde).2
    linarith only [hBlock, hB]
  have hp : (2 : ℚ) ≤ ((argument B)⁻¹) ^ block B := by
    have hinv_nonneg : 0 ≤ (argument B)⁻¹ := inv_nonneg.mpr hz.le
    have hprem : (-1 : ℚ) ≤ (argument B)⁻¹ := by linarith only [hinv_nonneg]
    refine le_trans ?_ (one_add_mul_sub_le_pow hprem (block B))
    linarith only [ha]
  rw [inv_pow] at hp
  rw [one_div]
  exact (le_inv_comm₀ two_pos (pow_pos hz _)).1 hp

/-- The first successful term count is no larger than a function linear in
the requested precision, for each fixed rational base. -/
def termCap (B : ℚ) (bits : ℕ) : ℕ := block B * (bits + guardBits (B+1))

private theorem tailBound_le_power (B : ℚ) (hB : 1 < B) (R : ℕ) :
    tailBound B R ≤ (B+1) * argument B ^ R := by
  let z := argument B
  obtain ⟨hz, hz1⟩ := argument_bounds B hB
  have hB1 : 0 < B+1 := by linarith
  have hden : 0 < 1-z^2 := by
    have hp := mul_pos (sub_pos.mpr hz1) (show 0 < 1+z from by positivity)
    nlinarith only [hp]
  have hzsq : z^2 ≤ z := by
    exact (pow_two z).symm ▸ mul_le_of_le_one_right hz.le hz1.le
  have hId : (B+1) * (1-z) = 2 := by
    dsimp [z, argument]
    field_simp
    ring
  have hscale : 2 ≤ (B+1) * ((2*(R : ℚ)+1)*(1-z^2)) := by
    calc
      (2:ℚ) = (B+1) * (1-z) := hId.symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hB1.le
        have hR : (1:ℚ) ≤ 2*(R : ℚ)+1 := by
          linarith [show (0:ℚ) ≤ (R : ℚ) from Nat.cast_nonneg R]
        exact (sub_le_sub_left hzsq _).trans (le_mul_of_one_le_left hden.le hR)
  have hPow : z^(2*R+1) ≤ z^R := pow_le_pow_of_le_one hz.le hz1.le (by omega)
  unfold tailBound
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ 2 * z^R := mul_le_mul_of_nonneg_left hPow two_pos.le
    _ ≤ ((B+1) * ((2*(R : ℚ)+1)*(1-z^2))) * z^R :=
      mul_le_mul_of_nonneg_right hscale (pow_nonneg hz.le _)
    _ = _ := by ring

theorem termCap_sufficient (B : ℚ) (hB : 1 < B) (bits : ℕ) :
    tailBound B (termCap B bits) ≤ rowUnit bits := by
  let c := guardBits (B+1)
  have hz := (argument_bounds B hB).1
  have hc : B+1 ≤ (2:ℚ)^c := guardBits_spec _
  have hpow : argument B ^ termCap B bits ≤ (1/2 : ℚ)^(bits+c) := by
    unfold termCap
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hz.le _) (power_block_le_half B hB) _
  calc
    _ ≤ (B+1) * argument B ^ termCap B bits := tailBound_le_power B hB _
    _ ≤ (2:ℚ)^c * (1/2 : ℚ)^(bits+c) :=
      mul_le_mul hc hpow (pow_nonneg hz.le _) (by positivity)
    _ = rowUnit bits := by
      rw [rowUnit, one_div_pow, pow_add]
      field_simp

/-- J.11's first successful comparison of the exact rational tail bound. -/
private theorem terms_exists (B : ℚ) (hB : 1 < B) (bits : ℕ) :
    ∃ R, tailBound B R ≤ rowUnit bits :=
  ⟨termCap B bits, termCap_sufficient B hB bits⟩

def terms (B : ℚ) (hB : 1 < B) (bits : ℕ) : ℕ := Nat.find (terms_exists B hB bits)

theorem terms_spec (B : ℚ) (hB : 1 < B) (bits : ℕ) :
    tailBound B (terms B hB bits) ≤ rowUnit bits ∧
    ∀ R < terms B hB bits, rowUnit bits < tailBound B R := by
  refine ⟨Nat.find_spec (terms_exists B hB bits), ?_⟩
  intro R hR
  exact lt_of_not_ge (Nat.find_min (terms_exists B hB bits) hR)

theorem terms_le_cap (B : ℚ) (hB : 1 < B) (bits : ℕ) : terms B hB bits ≤ termCap B bits :=
  Nat.find_min' (terms_exists B hB bits) (termCap_sufficient B hB bits)

def logApprox (B : ℚ) (bits : ℕ) : ℚ :=
  if hB : 1 < B then logSeries B (terms B hB bits) else 0

theorem logApprox_error (B : ℚ) (hB : 1 < B) (bits : ℕ) :
    |(logApprox B bits : ℝ) - Real.log (B : ℝ)| ≤ (rowUnit bits : ℝ) := by
  rw [logApprox, dif_pos hB]
  obtain ⟨hL, hU⟩ := logSeries_enclosure B hB (terms B hB bits)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hL.le)]
  exact hU.trans (by exact_mod_cast (terms_spec B hB bits).1)

/-- Multiplying by the number of previously processed positions gives the
error of the shared positional offset at the current row. -/
theorem offset_error (B : ℚ) (hB : 1 < B) (bits past : ℕ) :
    |((-((past : ℚ) * logApprox B bits) : ℚ) : ℝ) -
        (-((past : ℝ) * Real.log (B : ℝ)))| ≤ (past : ℝ) * (rowUnit bits : ℝ) := by
  push_cast
  rw [neg_sub_neg, abs_sub_comm,
    show (past : ℝ) * (logApprox B bits : ℝ) - (past : ℝ) * Real.log (B : ℝ) =
      (past : ℝ) * ((logApprox B bits : ℝ) - Real.log (B : ℝ)) from by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg past)]
  exact mul_le_mul_of_nonneg_left (logApprox_error B hB bits) (Nat.cast_nonneg past)

-- For z=1/5, four bits suffice at R=1 and fail at R=0.
#guard terms (3/2) (by norm_num) 4 = 1
#guard logApprox (3/2) 4 = 2/5

#print axioms logSeries_enclosure
#print axioms termCap_sufficient
#print axioms terms_spec
#print axioms terms_le_cap
#print axioms logApprox_error
#print axioms offset_error

end CoconutDecember.PELogSeries
