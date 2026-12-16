import PEJ11ProductSum
import PELogSeries

/-! Appendix J.6 (J.11), pp. 131–132. The unreduced integer accumulator
evaluates the rational log series at the model's actual argument. -/
namespace CoconutDecember.PEJ11SeriesBridge

/-- Identify the list sum used by the integer evaluator with the finset
sum used by the geometric PE log approximation. -/
theorem partialSum_eq_logSeries (B : ℚ) (R : ℕ) :
    PEJ11Denominator.partialSum (PELogSeries.argument B) R = PELogSeries.logSeries B R := by
  unfold PEJ11Denominator.partialSum PELogSeries.logSeries
  congr 1
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

/-- For every truncation order, the quotient of the actual unreduced
output registers is the partial sum used by the geometric PE evaluator. -/
theorem productSum_eq_logSeries (B : ℚ) (hB : 1 < B) (R : ℕ) :
    let z := PELogSeries.argument B
    let p := PEJ11ProductSum.productSum z.num.toNat z.den R
    (p.1 : ℚ) / (p.2 : ℚ) = PELogSeries.logSeries B R := by
  let z := PELogSeries.argument B
  have hz : 0 < z := (PELogSeries.argument_bounds B hB).1
  have hrepr : mkRat (z.num.toNat : Int) z.den = z := by
    rw [Int.toNat_of_nonneg (Rat.num_pos.mpr hz).le, Rat.mkRat_self]
  apply (PEJ11ProductSum.productSum_value z.num.toNat z.den R z.den_pos).2.trans
  rw [hrepr]
  exact partialSum_eq_logSeries B R

-- For B = 2 the actual series argument is 1/3.
#guard PELogSeries.argument 2 == mkRat 1 3
#guard PELogSeries.logSeries 2 0 == 0
#guard PELogSeries.logSeries 2 2 == mkRat 56 81
#guard PEJ11ProductSum.productSum 1 3 2 == (56, 81)

#print axioms partialSum_eq_logSeries
#print axioms productSum_eq_logSeries

end CoconutDecember.PEJ11SeriesBridge
