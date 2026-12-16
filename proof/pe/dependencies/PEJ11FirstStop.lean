import PELogSeries
import PEJ11TailTest

/-! Appendix J.6, (J.11), p. 131. Scan the integer tail-test cursor from zero
through the certified cap, including both endpoints. -/
namespace CoconutDecember.PEJ11FirstStop

open PEJ11TailTest PELogSeries

/-- Test the current cursor first. `remaining` is the number of further
advances allowed after this test. -/
def scan (toleranceDen uSq vSq : ℕ) : ℕ → ℕ → Cursor → Option ℕ
  | 0, r, c => if accept toleranceDen uSq vSq c then some r else none
  | remaining + 1, r, c =>
    if accept toleranceDen uSq vSq c then some r
    else scan toleranceDen uSq vSq remaining (r+1) (advance uSq vSq c)

/-- Start at the first omitted odd power, preparing the three integer
comparison constants once for all iterations. -/
def firstStop (B : ℚ) (bits : ℕ) : Option ℕ :=
  let z := PELogSeries.argument B
  let u := z.num.toNat
  let v := z.den
  scan (2^bits) (u^2) (v^2) (PELogSeries.termCap B bits) 0 (cursor u v 0)

private theorem scan_first {u v d target : ℕ}
    (hit : accept d (u^2) (v^2) (cursor u v target) = true)
    (miss : ∀ j < target, accept d (u^2) (v^2) (cursor u v j) = false)
    (remaining r : ℕ) (lo : r ≤ target) (hi : target ≤ r + remaining) :
    scan d (u^2) (v^2) remaining r (cursor u v r) = some target := by
  induction remaining generalizing r with
  | zero =>
    have h : r = target := by omega
    subst r
    simp [scan, hit]
  | succ k ih =>
    by_cases h : r = target
    · subst r
      simp [scan, hit]
    · have hr : r < target := by omega
      simpa only [scan, miss r hr, Bool.false_eq_true, if_false, cursor] using
        ih (r+1) (by omega) (by omega)

/-- At the actual rational argument, the integer gate accepts precisely
when the existing geometric tail bound meets the dyadic tolerance. -/
theorem cursorAccept_iff (B : ℚ) (hB : 1 < B) (bits r : ℕ) :
    let z := argument B
    accept (2^bits) (z.num.toNat^2) (z.den^2) (cursor z.num.toNat z.den r) = true ↔
      tailBound B r ≤ J5.rowUnit bits := by
  let z := argument B
  obtain ⟨h0, h1⟩ := argument_bounds B hB
  have hn : 0 ≤ z.num := Rat.num_nonneg.mpr h0.le
  have hz : (z.num.toNat : ℚ) / (z.den : ℚ) = z := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Rat.num_div_den]
  have huv : z.num.toNat < z.den := by
    have h : (z.num.toNat : ℚ) / (z.den : ℚ) < 1 := by
      rw [hz]
      exact h1
    have hv : (0 : ℚ) < z.den := by exact_mod_cast z.den_pos
    exact_mod_cast (show (z.num.toNat : ℚ) < z.den by simpa using (div_lt_iff₀ hv).mp h)
  simpa [hz, tailBound, J5.rowUnit, z] using accept_iff_tail_le z.num.toNat z.den r bits huv

/-- Every comparison uses the integer cursor. The returned index agrees
with the existing least term count for the rational tail bound. -/
theorem firstStop_eq_terms (B : ℚ) (hB : 1 < B) (bits : ℕ) :
    firstStop B bits = some (PELogSeries.terms B hB bits) := by
  let t := PELogSeries.terms B hB bits
  obtain ⟨ht, hmin⟩ := PELogSeries.terms_spec B hB bits
  apply scan_first (target := t)
  · exact (cursorAccept_iff B hB bits t).2 ht
  · intro j hj
    apply Bool.eq_false_iff.mpr
    intro hx
    exact (not_le_of_gt (hmin j hj)) ((cursorAccept_iff B hB bits j).1 hx)
  · exact Nat.zero_le _
  · simpa only [Nat.zero_add] using PELogSeries.terms_le_cap B hB bits

/-- Characterize the successful return using exactly the manuscript's
inclusive comparison and strict failure at every earlier index. -/
theorem firstStop_eq_some_iff (B : ℚ) (hB : 1 < B) (bits R : ℕ) :
    firstStop B bits = some R ↔
      PELogSeries.tailBound B R ≤ J5.rowUnit bits ∧
      ∀ j < R, J5.rowUnit bits < PELogSeries.tailBound B j := by
  rw [firstStop_eq_terms B hB bits, Option.some.injEq]
  obtain ⟨ht, hmin⟩ := PELogSeries.terms_spec B hB bits
  constructor
  · rintro rfl
    exact ⟨ht, hmin⟩
  · rintro ⟨hr, hprev⟩
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => (not_le_of_gt (hmin R h)) hr)
    · exact Nat.le_of_not_gt (fun h => (not_le_of_gt (hprev _ h)) ht)

-- Equality in the actual dyadic tail bound is sufficient at the first hit.
example (B : ℚ) (hB : 1 < B) (bits R : ℕ)
    (heq : PELogSeries.tailBound B R = J5.rowUnit bits)
    (hprev : ∀ j < R, J5.rowUnit bits < PELogSeries.tailBound B j) :
    firstStop B bits = some R :=
  (firstStop_eq_some_iff B hB bits R).2 ⟨heq.le, hprev⟩

-- Zero can be the first successful index for an actual geometric base.
#guard firstStop (3/2) 0 == some 0
#guard firstStop 3 3 == some 1
#guard scan 1 1 25 0 0 (cursor 1 5 0) == some 0
-- For z = 1/2, the first two bounds are 4/3 and 1/9.
-- At an inclusive cap of one, equality with tolerance 1/9 succeeds;
-- increasing the denominator to ten rejects both tested indices.
#guard scan 8 1 4 1 0 (cursor 1 2 0) == some 1
#guard scan 9 1 4 1 0 (cursor 1 2 0) == some 1
#guard scan 10 1 4 1 0 (cursor 1 2 0) == none
#guard scan 9 1 4 0 0 (cursor 1 2 0) == none

#print axioms cursorAccept_iff
#print axioms firstStop_eq_terms
#print axioms firstStop_eq_some_iff

end CoconutDecember.PEJ11FirstStop
