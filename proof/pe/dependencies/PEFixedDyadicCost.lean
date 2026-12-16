import PEFixedBudgets

/-! A storage-size bound for the actual J.1 floor write. A signed
numerator and the grid exponent suffice to represent the written value. -/
namespace CoconutDecember.PEFixedDyadicCost

open I10

/-- A rounded rational with an input magnitude bounded by `2^r` admits
a dyadic code whose numerator magnitude fits in `s+r+1` bits. -/
theorem roundDown_dyadic_code (s r : ℕ) (x : ℚ) (hx : |x| ≤ (2 : ℚ)^r) :
    ∃ z : ℤ, J1.roundDown s x = (z : ℚ)/(2:ℚ)^s ∧ z.natAbs < 2^(s+r+1) := by
  let z : ℤ := ⌊(2:ℚ)^s * x⌋
  let A : ℚ := (2:ℚ)^s
  let R : ℚ := (2:ℚ)^r
  have hA : 0 ≤ A := by unfold A; positivity
  have hAR : 1 ≤ A*R := by
    unfold A R
    rw [← pow_add]
    exact one_le_pow₀ (by norm_num)
  have hscale : -(A*R) ≤ A*x ∧ A*x ≤ A*R := by
    obtain ⟨hl, hh⟩ := abs_le.mp hx
    exact ⟨by simpa only [mul_neg] using mul_le_mul_of_nonneg_left hl hA,
      mul_le_mul_of_nonneg_left hh hA⟩
  have hhigh : (z:ℚ) ≤ A*R := (Int.floor_le _).trans hscale.2
  have hlow : -(A*R) < (z:ℚ)+1 := hscale.1.trans_lt (Int.lt_floor_add_one _)
  have hpos : |(z:ℚ)| < (2:ℚ)^(s+r+1) := by
    rw [pow_succ, pow_add]
    apply abs_lt.mpr
    change -(A*R*2) < (z:ℚ) ∧ (z:ℚ) < A*R*2
    exact ⟨by linarith only [hlow,hAR], by linarith only [hhigh,hAR]⟩
  refine ⟨z, rfl, ?_⟩
  have hcast : (z.natAbs : ℚ) = |(z:ℚ)| := by
    calc
      (z.natAbs : ℚ) = ((z.natAbs : ℤ) : ℚ) := by rfl
      _ = ((|z| : ℤ) : ℚ) := congrArg (fun n : ℤ => (n : ℚ)) (Int.natCast_natAbs z)
      _ = |(z : ℚ)| := by push_cast; rfl
  have hn : (z.natAbs : ℚ) < (2:ℚ)^(s+r+1) := hcast.trans_lt hpos
  exact_mod_cast hn

/-- Both projections of the actual rounded birth record use the same
grid. Bounds for older records apply at their own birth grids. -/
theorem roundKV_dyadic_code {k v : ℕ} (s r : ℕ) (fresh : KV k v)
    (hkey : ∀ j, |fresh.key j| ≤ (2:ℚ)^r) (hvalue : ∀ j, |fresh.value j| ≤ (2:ℚ)^r) :
    (∀ j, ∃ z : ℤ, (roundKV s fresh).key j = (z:ℚ)/(2:ℚ)^s ∧ z.natAbs < 2^(s+r+1)) ∧
      (∀ j, ∃ z : ℤ, (roundKV s fresh).value j = (z:ℚ)/(2:ℚ)^s ∧ z.natAbs < 2^(s+r+1)) :=
  ⟨fun j => roundDown_dyadic_code s r (fresh.key j) (hkey j),
    fun j => roundDown_dyadic_code s r (fresh.value j) (hvalue j)⟩

#print axioms roundDown_dyadic_code
#print axioms roundKV_dyadic_code

end CoconutDecember.PEFixedDyadicCost
