import PEJ3QueryGrid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! Magnitude bounds for the exact common query grid, in terms of the
reduced input numerator and denominator of each rational coordinate. -/
namespace CoconutDecember.PEJ3QueryWidth

open scoped BigOperators

/-- The same bound applies to any partial product of the query denominators. -/
theorem denominator_product_le {k qDenExp : ℕ} (q : Fin k → ℚ)
    (hDen : ∀ i, (q i).den ≤ 2^qDenExp) (lanes : Finset (Fin k)) :
    (∏ i ∈ lanes, (q i).den) ≤ 2^(lanes.card * qDenExp) := by
  calc
    (∏ i ∈ lanes, (q i).den) ≤ ∏ _i ∈ lanes, (2 : ℕ)^qDenExp :=
      Finset.prod_le_prod' (fun i _ => hDen i)
    _ = _ := by rw [Finset.prod_const, Nat.mul_comm lanes.card, Nat.pow_mul]

theorem denominator_le {k qDenExp : ℕ} (q : Fin k → ℚ)
    (hDen : ∀ i, (q i).den ≤ 2^qDenExp) :
    PEJ3QueryGrid.denominator q ≤ 2^(k * qDenExp) := by
  simpa only [PEJ3QueryGrid.denominator, Finset.card_univ, Fintype.card_fin] using
    denominator_product_le q hDen Finset.univ

theorem complement_le {k qDenExp : ℕ} (q : Fin k → ℚ)
    (hDen : ∀ i, (q i).den ≤ 2^qDenExp) (i : Fin k) :
    (∏ j ∈ Finset.univ.erase i, (q j).den) ≤ 2^((k-1) * qDenExp) := by
  simpa only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin] using denominator_product_le q hDen (Finset.univ.erase i)

theorem numerator_natAbs_le {k qNumExp qDenExp : ℕ} (q : Fin k → ℚ)
    (hNum : ∀ i, (q i).num.natAbs ≤ 2^qNumExp)
    (hDen : ∀ i, (q i).den ≤ 2^qDenExp) (i : Fin k) :
    (PEJ3QueryGrid.numerator q i).natAbs ≤ 2^(qNumExp + (k-1) * qDenExp) := by
  change ((q i).num * ((∏ j ∈ Finset.univ.erase i, (q j).den : ℕ) : ℤ)).natAbs ≤ _
  rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.pow_add]
  exact Nat.mul_le_mul (hNum i) (complement_le q hDen i)

#print axioms denominator_product_le
#print axioms denominator_le
#print axioms complement_le
#print axioms numerator_natAbs_le

end CoconutDecember.PEJ3QueryWidth
