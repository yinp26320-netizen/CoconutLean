import PEJ3BornWords
import PEJ3ReadBits

/-! Magnitude bounds for the actual birth numerators and their aligned J.3
key coordinates. The dyadic integer bounds charge the stated inclusive
power-of-two endpoint. -/
namespace CoconutDecember.PEJ3KeyWidth

open I10 PEJ3BornWords PEJ3ScoreBits

variable {N k v : ℕ}

private theorem natAbs_le_pow_of_dyadic {a : ℤ} {s K : ℕ}
    (h : |(a : ℚ)/(2 : ℚ)^s| ≤ (2 : ℚ)^K) :
    a.natAbs ≤ 2^(s+K) := by
  have ha := PEJ3ReadBits.lifted_int_abs_le h
  rw [← Int.natCast_natAbs] at ha
  exact_mod_cast ha

theorem keyNum_natAbs_le (birth : Fin N → ℕ) (cache : Fin N → KV k v)
    (hgrid : ∀ j, OnKVGrid (birth j) (cache j))
    (j : Fin N) (l : Fin k) (K : ℕ) (hkey : |(cache j).key l| ≤ (2 : ℚ)^K) :
    (keyNum birth cache j l).natAbs ≤ 2^(birth j+K) := by
  apply natAbs_le_pow_of_dyadic (s := birth j) (K := K)
  rwa [← keyNum_spec birth cache hgrid j l]

theorem liftKey_natAbs_le (birth : Fin N → ℕ) (cache : Fin N → KV k v)
    (hgrid : ∀ j, OnKVGrid (birth j) (cache j))
    (j : Fin N) (l : Fin k) (S K : ℕ) (hbirth : birth j ≤ S)
    (hkey : |(cache j).key l| ≤ (2 : ℚ)^K) :
    (liftKey S (birth j) (keyNum birth cache j l)).natAbs ≤ 2^(S+K) := by
  apply natAbs_le_pow_of_dyadic (s := S) (K := K)
  rwa [liftKey_eq S (birth j) _ hbirth, ← keyNum_spec birth cache hgrid j l]

/-- On the birth grid, an integer quotient from the actual reduced
rational limbs gives the same numerator as the specified floor. -/
theorem birthNum_eq_ediv (birth : ℕ) (x : ℚ)
    (hx : ∃ a : ℤ, x = (a : ℚ)/(2 : ℚ)^birth) :
    birthNum birth x = (x.num * ((2^birth : ℕ) : ℤ)) / (x.den : ℤ) := by
  have hrep := x.num_div_den.trans (birthNum_spec hx)
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hpow : (2 : ℚ)^birth ≠ 0 := by positivity
  have hcross : x.num * ((2^birth : ℕ) : ℤ) = birthNum birth x * (x.den : ℤ) := by
    exact_mod_cast (div_eq_div_iff hden hpow).mp hrep
  rw [hcross, Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr x.den_ne_zero)]

/-- Bounds for the operands and the raw numerator product of the explicit
integer extraction equation. This counts magnitudes of intermediates. -/
theorem birthExtraction_width (birth K : ℕ) (x : ℚ)
    (hx : ∃ a : ℤ, x = (a : ℚ)/(2 : ℚ)^birth)
    (hsize : |x| ≤ (2 : ℚ)^K) :
    x.den ≤ 2^birth ∧ x.num.natAbs ≤ 2^(birth+K) ∧
      (x.num * ((2^birth : ℕ) : ℤ)).natAbs ≤ 2^(2*birth+K) := by
  have hrep := birthNum_spec hx
  have hnum : (birthNum birth x).natAbs ≤ 2^(birth+K) := by
    apply natAbs_le_pow_of_dyadic (s := birth) (K := K)
    rwa [← hrep]
  have hred := PEJ3Size.reduced_le_of_fraction
    (d := 2^birth) (by push_cast; exact hrep) (by positivity)
  refine ⟨hred.2, hred.1.trans hnum, ?_⟩
  rw [Int.natAbs_mul, Int.natAbs_natCast, show 2*birth+K = (birth+K)+birth by omega, pow_add]
  exact Nat.mul_le_mul_right _ (hred.1.trans hnum)

#print axioms keyNum_natAbs_le
#print axioms liftKey_natAbs_le
#print axioms birthNum_eq_ediv
#print axioms birthExtraction_width

end CoconutDecember.PEJ3KeyWidth
