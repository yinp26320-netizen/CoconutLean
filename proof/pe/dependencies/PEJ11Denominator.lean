import Std

/-! Appendix J.6, (J.11), pp. 131–132.  For the rational odd series at
`z = (B - 1) / (B + 1)`, put every summand over the manuscript's common
denominator before reducing the sum.  The arithmetic works for any rational
`z`; the approximation to the real logarithm uses the separate bound
`PELogSeries.logSeries_enclosure`. -/
namespace CoconutDecember.PEJ11Denominator

/-- The least common multiple of the integers from 1 through `n`. -/
def lcmThrough : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (lcmThrough n) (n+1)

private theorem dvd_lcmThrough {k n : Nat} (hk : 0 < k) (h : k ≤ n) : k ∣ lcmThrough n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : k = n+1
    · subst k
      exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

private theorem lcmThrough_pos (n : Nat) : 0 < lcmThrough n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.lcm_pos ih (Nat.succ_pos n)

def commonDen (v R : Nat) : Nat :=
  v ^ (2*R-1) * lcmThrough (2*R-1)

def termDen (v r : Nat) : Nat := v ^ (2*r+1) * (2*r+1)

/-- Scale the denominator of a single summand to the fixed denominator
of the full R-term sum. -/
def liftFactor (v R r : Nat) : Nat := commonDen v R / termDen v r

theorem termDen_mul_lift {v R r : Nat} (hr : r < R) :
    termDen v r * liftFactor v R r = commonDen v R := by
  have h : 2*r+1 ≤ 2*R-1 := by omega
  exact Nat.mul_div_cancel' (Nat.mul_dvd_mul (Nat.pow_dvd_pow v h)
    (dvd_lcmThrough (by omega) h))

private theorem commonDen_pos {v : Nat} (hv : 0 < v) (R : Nat) : 0 < commonDen v R :=
  Nat.mul_pos (Nat.pow_pos hv) (lcmThrough_pos _)

/-- The finite rational expression on the left of (J.11), before comparing
it to log B. The empty sum is zero. -/
def partialSum (z : Rat) (R : Nat) : Rat :=
  2 * ((List.range R).map (fun r => z ^ (2*r+1) / ((2*r+1 : Nat) : Rat))).sum

private theorem term_fraction (z : Rat) (k : Nat) :
    z^k / (k : Rat) = mkRat (z.num^k) (z.den^k*k) := by
  rw [Rat.div_def, Rat.inv_def, ← Rat.mkRat_self (z^k)]
  change mkRat _ _ * mkRat 1 k = _
  rw [Rat.mkRat_mul_mkRat]
  simp only [Rat.num_pow, Rat.den_pow, Int.mul_one]

private theorem term_lift (z : Rat) {r R : Nat} (hr : r < R) :
    z ^ (2*r+1) / ((2*r+1 : Nat) : Rat) =
      mkRat (z.num^(2*r+1) * (liftFactor z.den R r : Int)) (commonDen z.den R) := by
  have h := termDen_mul_lift (v := z.den) hr
  have hpos := commonDen_pos z.den_pos R
  have hn : liftFactor z.den R r ≠ 0 := by
    intro hz
    rw [hz, Nat.mul_zero] at h
    omega
  rw [term_fraction]
  change mkRat _ (termDen z.den r) = _
  calc
    _ = mkRat _ (termDen z.den r * liftFactor z.den R r) := (Rat.mkRat_mul_right hn).symm
    _ = _ := by rw [h]

private theorem sum_commonDen (xs : List Int) {D : Nat} (hD : D ≠ 0) :
    (xs.map (fun a => mkRat a D)).sum = mkRat xs.sum D := by
  induction xs with
  | nil => exact (Rat.zero_mkRat _).symm
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Rat.mkRat_add_mkRat _ _ hD hD, ← Int.add_mul, Rat.mkRat_mul_right hD]

/-- The integer sum of the lifted numerators, with the factor two of (J.11). -/
def numerator (z : Rat) (R : Nat) : Int :=
  2 * ((List.range R).map (fun r => z.num^(2*r+1) * (liftFactor z.den R r : Int))).sum

theorem partialSum_eq_mkRat (z : Rat) (R : Nat) :
    partialSum z R = mkRat (numerator z R) (commonDen z.den R) := by
  let ns := (List.range R).map (fun r => z.num^(2*r+1) * (liftFactor z.den R r : Int))
  have hm : (List.range R).map (fun r => z^(2*r+1) / ((2*r+1 : Nat) : Rat)) =
      ns.map (fun a => mkRat a (commonDen z.den R)) := by
    simp only [ns, List.map_map]
    apply List.map_congr_left
    intro r hr
    exact term_lift z (List.mem_range.mp hr)
  rw [partialSum, hm, sum_commonDen ns (Nat.ne_of_gt (commonDen_pos z.den_pos R))]
  change mkRat 2 1 * mkRat ns.sum (commonDen z.den R) = _
  rw [Rat.mkRat_mul_mkRat, Nat.one_mul]
  rfl

/-- The reduced denominator of the R-term rational sum divides
`v^(2R-1) * lcm(1,...,2R-1)`, with `v` the reduced denominator of `z`. -/
theorem partialSum_den_dvd (z : Rat) (R : Nat) :
    (partialSum z R).den ∣ commonDen z.den R := by
  rw [partialSum_eq_mkRat, Rat.den_mkRat, if_neg (Nat.ne_of_gt (commonDen_pos z.den_pos R))]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

/-- An input fraction may also be supplied before reducing it. -/
theorem partialSum_mkRat_den_dvd (u : Int) {v : Nat} (hv : v ≠ 0) (R : Nat) :
    (partialSum (mkRat u v) R).den ∣ commonDen v R := by
  have hd : (mkRat u v).den ∣ v := by
    rw [Rat.den_mkRat, if_neg hv]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  obtain ⟨c, hc⟩ := hd
  apply Nat.dvd_trans (partialSum_den_dvd _ _)
  apply Nat.mul_dvd_mul_right
  exact ⟨c^(2*R-1), (congrArg (fun t : Nat => t^(2*R-1)) hc).trans (Nat.mul_pow ..)⟩

#guard partialSum (mkRat 1 5) 0 == 0
#guard partialSum (mkRat 1 5) 1 == mkRat 2 5
#guard partialSum (mkRat 1 5) 2 == mkRat 152 375
#guard commonDen 5 2 == 750
#guard termDen 5 0 * liftFactor 5 2 0 == 750
#guard termDen 5 1 * liftFactor 5 2 1 == 750

#guard (partialSum (mkRat 2 10) 2).den == 375
#guard (partialSum (mkRat (-1) 5) 2) == mkRat (-152) 375
#guard (partialSum 0 3).den == 1

#print axioms termDen_mul_lift
#print axioms partialSum_eq_mkRat
#print axioms partialSum_den_dvd
#print axioms partialSum_mkRat_den_dvd

end CoconutDecember.PEJ11Denominator