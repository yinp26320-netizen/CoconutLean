import PEJ11FirstStop
import PEJ11SeriesBridge

/-! Appendix J.6 (J.11), p. 131. Evaluate the rational series at the first
term count accepted by the integer tail test. -/
namespace CoconutDecember.PEJ11CertifiedReturn

/-- Run the bounded integer search and decode the unreduced product-sum
registers for its first accepted order. A failed search propagates `none`. -/
def certifiedReturn (B : ℚ) (bits : ℕ) : Option ℚ :=
  (PEJ11FirstStop.firstStop B bits).map fun R =>
    let z := PELogSeries.argument B
    let p := PEJ11ProductSum.productSum z.num.toNat z.den R
    (p.1 : ℚ) / (p.2 : ℚ)

private theorem return_at_stop (B : ℚ) (hB : 1 < B) (bits R : ℕ)
    (stop : PEJ11FirstStop.firstStop B bits = some R) :
    certifiedReturn B bits = some (PELogSeries.logSeries B R) := by
  unfold certifiedReturn
  rw [stop]
  exact congrArg some (PEJ11SeriesBridge.productSum_eq_logSeries B hB R)

/-- The search succeeds for every admissible base and returns the same
value as the geometric PE log approximation at the requested precision. -/
theorem certifiedReturn_eq_logApprox (B : ℚ) (hB : 1 < B) (bits : ℕ) :
    certifiedReturn B bits = some (PELogSeries.logApprox B bits) := by
  rw [PELogSeries.logApprox, dif_pos hB]
  exact return_at_stop B hB bits _ (PEJ11FirstStop.firstStop_eq_terms B hB bits)

/-- The dyadic error bound is on the rational value actually returned. -/
theorem certifiedReturn_error (B : ℚ) (hB : 1 < B) (bits : ℕ) {q : ℚ}
    (returned : certifiedReturn B bits = some q) :
    |(q : ℝ) - Real.log (B : ℝ)| ≤ (J5.rowUnit bits : ℝ) := by
  have hq := Option.some.inj ((certifiedReturn_eq_logApprox B hB bits).symm.trans returned)
  rw [← hq]
  exact PELogSeries.logApprox_error B hB bits

/-- Equality at the first successful threshold already returns the sum
at that order. In particular, at order zero the prior-failure condition
is vacuous. -/
theorem certifiedReturn_at_threshold (B : ℚ) (hB : 1 < B) (bits R : ℕ)
    (equal : PELogSeries.tailBound B R = J5.rowUnit bits)
    (earlier : ∀ j < R, J5.rowUnit bits < PELogSeries.tailBound B j) :
    certifiedReturn B bits = some (PELogSeries.logSeries B R) :=
  return_at_stop B hB bits R ((PEJ11FirstStop.firstStop_eq_some_iff B hB bits R).2
    ⟨equal.le, earlier⟩)

-- Empty, one-term, and three-term returns through the actual search.
#guard certifiedReturn (3/2) 0 == some 0
#guard certifiedReturn (3/2) 4 == some (mkRat 2 5)
#guard certifiedReturn 3 3 == some 1
#guard certifiedReturn 3 6 == some (mkRat 263 240)

#print axioms certifiedReturn_eq_logApprox
#print axioms certifiedReturn_error
#print axioms certifiedReturn_at_threshold

end CoconutDecember.PEJ11CertifiedReturn
