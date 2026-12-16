import PEJ11Denominator

/-! Appendix J.6, pp. 131–132. Accumulate the odd logarithm series by
integer products and additions, leaving reduction until the end. -/
namespace CoconutDecember.PEJ11ProductSum

open PEJ11Denominator (partialSum)

/-- After a nonempty prefix, `num / den` is the partial sum and
`weight / den` is the last unweighted odd power. -/
structure Acc where
  num : Nat
  den : Nat
  weight : Nat
  deriving Repr, DecidableEq

/-- Move from the previous odd exponent to `odd`, two powers higher. -/
def advance (u v odd : Nat) (s : Acc) : Acc :=
  ⟨s.num * (v^2 * odd) + 2*s.weight*u^2, s.den * (v^2 * odd), s.weight * (u^2 * odd)⟩

/-- State at the end of the first `n + 1` terms. -/
def nonempty (u v : Nat) : Nat → Acc
  | 0 => ⟨2*u, v, u⟩
  | n+1 => advance u v (2*n+3) (nonempty u v n)

/-- Return the unreduced numerator and the odd-product denominator. -/
def productSum (u v : Nat) : Nat → Nat × Nat
  | 0 => (0, 1)
  | n+1 => let s := nonempty u v n; (s.num, s.den)

private abbrev frac (a d : Nat) := mkRat (a : Int) d

private theorem frac_mul (a b c d : Nat) :
    frac a b * frac c d = frac (a*c) (b*d) := by
  simp only [frac, Rat.mkRat_mul_mkRat, Int.natCast_mul]

private theorem frac_add_same (a b : Nat) {d : Nat} (hd : d ≠ 0) :
    frac a d + frac b d = frac (a+b) d := by
  simp only [frac, Rat.mkRat_add_mkRat _ _ hd hd, ← Int.add_mul,
    Rat.mkRat_mul_right hd, Int.natCast_add]

private theorem frac_scale (a d : Nat) {k : Nat} (hk : k ≠ 0) :
    frac (a*k) (d*k) = frac a d := by
  simp only [frac, Int.natCast_mul, Rat.mkRat_mul_right hk]

private theorem div_nat (x : Rat) (d : Nat) : x / (d : Rat) = x * frac 1 d := by
  rw [Rat.div_def, Rat.inv_def]
  rfl

private theorem frac_sq (u v : Nat) : (frac u v)^2 = frac (u^2) (v^2) := by
  simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul, frac_mul, Nat.pow_succ,
    Nat.pow_zero, Nat.one_mul]

private theorem partialSum_succ (z : Rat) (r : Nat) :
    partialSum z (r+1) = partialSum z r + 2 * (z^(2*r+1) / ((2*r+1 : Nat) : Rat)) := by
  simp [partialSum, List.range_succ, List.map_append, List.sum_append, Rat.mul_add, Rat.add_zero]

private theorem advance_values (s : Acc) (u v odd : Nat) (hd : 0 < s.den)
    (hv : 0 < v) (ho : 0 < odd) :
    let t := advance u v odd s
    0 < t.den ∧
    frac t.weight t.den = frac s.weight s.den * (frac u v)^2 ∧
    frac t.num t.den = frac s.num s.den +
      2 * ((frac s.weight s.den * (frac u v)^2) / (odd : Rat)) := by
  have hf : 0 < v^2 * odd := Nat.mul_pos (Nat.pow_pos hv) ho
  have hD := Nat.mul_pos hd hf
  refine ⟨hD, ?_, ?_⟩
  · simp only [advance, frac_sq, frac_mul, ← Nat.mul_assoc, frac_scale _ _ (Nat.ne_of_gt ho)]
  · rw [div_nat, frac_sq]
    change _ = frac s.num s.den +
      frac 2 1 * ((frac s.weight s.den * frac (u^2) (v^2)) * frac 1 odd)
    simp only [frac_mul, Nat.mul_one, Nat.one_mul]
    rw [← frac_scale s.num s.den (Nat.ne_of_gt hf)]
    simp only [Nat.mul_assoc]
    rw [frac_add_same _ _ (Nat.ne_of_gt hD)]
    simp only [advance, Nat.mul_assoc]

private theorem nonempty_values (u v : Nat) (hv : 0 < v) (n : Nat) :
    let s := nonempty u v n
    0 < s.den ∧ frac s.weight s.den = (frac u v)^(2*n+1) ∧
      frac s.num s.den = partialSum (frac u v) (n+1) := by
  induction n with
  | zero =>
    refine ⟨hv, ?_, ?_⟩
    · simp [nonempty]
    · rw [partialSum_succ]
      simp only [Nat.mul_zero, Nat.zero_add, Rat.pow_one, partialSum, List.range_zero,
        List.map_nil, List.sum_nil, Rat.mul_zero, Rat.zero_add, div_nat]
      change frac (2*u) v = frac 2 1 * (frac u v * frac 1 1)
      simp only [frac_mul, Nat.mul_one, Nat.one_mul]
  | succ n ih =>
    obtain ⟨hd, hw, hn⟩ := ih
    have h := advance_values (nonempty u v n) u v (2*n+3) hd hv (by omega)
    obtain ⟨hD, hW, hN⟩ := h
    have he : 2*(n+1)+1 = (2*n+1)+1+1 := by omega
    have hp : (frac u v)^(2*(n+1)+1) = (frac u v)^(2*n+1) * (frac u v)^2 := by
      rw [he, Rat.pow_succ, Rat.pow_succ (frac u v) (2*n+1)]
      simp only [Rat.pow_succ _ 1, Rat.pow_one, Rat.mul_assoc]
    refine ⟨hD, ?_, ?_⟩
    · simpa only [nonempty, hw, hp] using hW
    · rw [partialSum_succ, hp]
      simpa only [nonempty, hw, hn, show 2*(n+1)+1 = 2*n+3 by omega] using hN

/-- For any positive denominator, decoding the integer result gives the
existing finite rational J.11 partial sum, including the empty prefix. -/
theorem productSum_value (u v R : Nat) (hv : 0 < v) :
    let p := productSum u v R
    0 < p.2 ∧ (p.1 : Rat) / (p.2 : Rat) = partialSum (mkRat u v) R := by
  cases R with
  | zero =>
    exact ⟨Nat.zero_lt_one, by
      change (0 : Rat) / 1 = 2 * (List.sum ([] : List Rat))
      simp only [Rat.div_def, Rat.zero_mul, List.sum_nil, Rat.mul_zero]⟩
  | succ r =>
    obtain ⟨hd, _, hs⟩ := nonempty_values u v hv r
    exact ⟨hd, (Rat.mkRat_eq_div _ _).symm.trans hs⟩

/-- Product of the first `R` positive odd numbers. -/
def oddProduct : Nat → Nat
  | 0 => 1
  | r+1 => oddProduct r * (2*r+1)

/-- The denominator actually generated before the final reduction. -/
theorem productSum_denominator (u v R : Nat) :
    (productSum u v R).2 = v^(2*R-1) * oddProduct R := by
  cases R with
  | zero => simp [productSum, oddProduct]
  | succ n =>
    change (nonempty u v n).den = _
    induction n with
    | zero => simp [nonempty, oddProduct]
    | succ n ih =>
      change (nonempty u v n).den * (v^2 * (2*n+3)) = _
      rw [ih]
      change _ = v^(2*(n+1+1)-1) * (oddProduct (n+1) * (2*(n+1)+1))
      rw [show 2*(n+1+1)-1 = (2*(n+1)-1)+2 by omega, Nat.pow_add,
        show 2*(n+1)+1 = 2*n+3 by omega]
      ac_rfl

/-- Bits sufficient for one update. With `v` fixed, the dependence on
the horizon `R` is logarithmic. -/
def stepBits (v R : Nat) : Nat :=
  ((v+1).log2+1)*2 + ((R+3).log2+1) + 1

private theorem stepFactor_le (v R : Nat) :
    (v+1)^2 * (2*(R+3)) ≤ 2^(stepBits v R) := by
  have hv : v+1 ≤ 2^((v+1).log2+1) := Nat.le_of_lt Nat.lt_log2_self
  have hR : R+3 ≤ 2^((R+3).log2+1) := Nat.le_of_lt Nat.lt_log2_self
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) (Nat.mul_le_mul_left 2 hR)
  simpa [stepBits, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

private theorem nonempty_width_aux (u v R : Nat) (hu : u ≤ v) (k : Nat) (hk : k < R) :
    let s := nonempty u v k
    let cap := (2^(stepBits v R))^(k+1)
    s.num ≤ cap ∧ s.den ≤ cap ∧ s.weight ≤ cap := by
  dsimp only
  let A := (v+1)^2
  let B := 2^(stepBits v R)
  have hF : A * (2*(R+3)) ≤ B := stepFactor_le v R
  have hvA : v ≤ A := by
    dsimp [A]
    calc v ≤ v+1 := by omega
         _ = (v+1)*1 := by simp
         _ ≤ (v+1)*(v+1) := Nat.mul_le_mul_left _ (by omega)
         _ = _ := by simp [Nat.pow_succ]
  have hv2 : v^2 ≤ A := Nat.pow_le_pow_left (Nat.le_succ v) 2
  have hu2 : u^2 ≤ A := Nat.le_trans (Nat.pow_le_pow_left hu 2) hv2
  induction k with
  | zero =>
    have h2 : 2*v ≤ B := calc
      2*v = v*2 := Nat.mul_comm _ _
      _ ≤ A*(2*(R+3)) := Nat.mul_le_mul hvA (by omega)
      _ ≤ _ := hF
    simp only [nonempty, Nat.zero_add, Nat.pow_one]
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left 2 hu) h2, by omega, by omega⟩
  | succ k ih =>
    obtain ⟨hn, hd, hw⟩ := ih (by omega)
    let s := nonempty u v k
    let cap := B^(k+1)
    let odd := 2*k+3
    have ho : odd+2 ≤ 2*(R+3) := by dsimp [odd]; omega
    have hCap : cap * (A*(odd+2)) ≤ cap*B :=
      Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left A ho) hF)
    have hvOdd : v^2*odd ≤ A*odd := Nat.mul_le_mul_right _ hv2
    have huOdd : u^2*odd ≤ A*odd := Nat.mul_le_mul_right _ hu2
    have hSmall : cap*(A*odd) ≤ cap*(A*(odd+2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    change (advance u v odd s).num ≤ B^((k+1)+1) ∧
      (advance u v odd s).den ≤ B^((k+1)+1) ∧ (advance u v odd s).weight ≤ B^((k+1)+1)
    rw [Nat.pow_succ]
    refine ⟨?_, Nat.le_trans (Nat.mul_le_mul hd hvOdd) (Nat.le_trans hSmall hCap),
      Nat.le_trans (Nat.mul_le_mul hw huOdd) (Nat.le_trans hSmall hCap)⟩
    calc (advance u v odd s).num
        = s.num*(v^2*odd) + s.weight*(u^2*2) := by simp [advance, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ cap*(A*odd) + cap*(A*2) :=
          Nat.add_le_add (Nat.mul_le_mul hn hvOdd) (Nat.mul_le_mul hw (Nat.mul_le_mul_right _ hu2))
      _ = cap*(A*(odd+2)) := by simp [Nat.mul_add]
      _ ≤ _ := hCap

/-- The integer registers used to form each nonempty partial sum fit this
width; the running power weight is covered along with the two outputs. -/
theorem nonempty_width (u v R k : Nat) (hu : u ≤ v) (hk : k < R) :
    let s := nonempty u v k
    let bits := stepBits v R * R + 1
    s.num < 2^bits ∧ s.den < 2^bits ∧ s.weight < 2^bits := by
  obtain ⟨hn, hd, hw⟩ := nonempty_width_aux u v R hu k hk
  have h : (2^(stepBits v R))^(k+1) < 2^(stepBits v R * R + 1) := by
    rw [← Nat.pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    have hmul := Nat.mul_le_mul_left (stepBits v R) (show k+1 ≤ R by omega)
    omega
  exact ⟨Nat.lt_of_le_of_lt hn h, Nat.lt_of_le_of_lt hd h, Nat.lt_of_le_of_lt hw h⟩

/-- Every unreduced output up to and including the requested horizon fits
in the same explicit number of bits, including the empty sum at horizon zero. -/
theorem productSum_width (u v R k : Nat) (hu : u ≤ v) (hk : k ≤ R) :
    let p := productSum u v k
    let bits := stepBits v R * R + 1
    p.1 < 2^bits ∧ p.2 < 2^bits := by
  cases k with
  | zero =>
    have h : 1 < 2 ^ (stepBits v R * R + 1) := Nat.one_lt_pow (by omega) (by decide)
    exact ⟨Nat.zero_lt_of_lt h, h⟩
  | succ k =>
    obtain ⟨hn, hd, _⟩ := nonempty_width u v R k hu hk
    exact ⟨hn, hd⟩

-- Unreduced pairs distinguish an integer product update from normalization
-- at every addition. In particular 1/3 and 2/6 take different integer paths.
#guard productSum 1 3 0 == (0, 1)
#guard productSum 1 3 1 == (2, 3)
#guard productSum 1 3 3 == (2526, 3645)
#guard productSum 2 6 3 == (80832, 116640)
#guard productSum 3 5 2 == (504, 375)
#guard productSum 99 101 3 == (465098994954, 157651507515)

#print axioms productSum_value
#print axioms productSum_denominator
#print axioms nonempty_width
#print axioms productSum_width

end CoconutDecember.PEJ11ProductSum
