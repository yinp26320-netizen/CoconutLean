import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Fin

/-! Give all coordinates of the actual rational query one positive denominator.
The construction uses products of existing denominators. The numerator for
one coordinate multiplies by the denominators of the other coordinates.
The cost of the host integer arithmetic is outside this specification. -/
namespace CoconutDecember.PEJ3QueryGrid

open scoped BigOperators

def denominator {k : ℕ} (q : Fin k → ℚ) : ℕ :=
  ∏ i, (q i).den

private def complement {k : ℕ} (q : Fin k → ℚ) (i : Fin k) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, (q j).den

def numerator {k : ℕ} (q : Fin k → ℚ) (i : Fin k) : ℤ :=
  (q i).num * (complement q i : ℤ)

theorem denominator_pos {k : ℕ} (q : Fin k → ℚ) : 0 < denominator q :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (q i).den_nz)

theorem numerator_div {k : ℕ} (q : Fin k → ℚ) (i : Fin k) :
    (numerator q i : ℚ) / (denominator q : ℚ) = q i := by
  have hfactor : (q i).den * complement q i = denominator q :=
    Finset.mul_prod_erase _ (fun j => (q j).den) (Finset.mem_univ i)
  have hcomp : complement q i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (q j).den_nz
  rw [numerator, ← hfactor, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hcomp), Rat.num_div_den]

#print axioms denominator_pos
#print axioms numerator_div

end CoconutDecember.PEJ3QueryGrid
