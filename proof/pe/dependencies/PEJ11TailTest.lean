import Std

/-! Integer stopping test for the geometric PE log series (Appendix J.6, J.11).
With `z = u/v`, the numerator and denominator powers for the first omitted
term advance by two exponents at each step. -/
namespace CoconutDecember.PEJ11TailTest

structure Cursor where
  odd : Nat
  numPow : Nat
  denPow : Nat
  deriving DecidableEq, Repr

def advance (uSq vSq : Nat) (c : Cursor) : Cursor :=
  ⟨c.odd + 2, c.numPow * uSq, c.denPow * vSq⟩

def cursor (u v : Nat) : Nat → Cursor
  | 0 => ⟨1, u, v⟩
  | r + 1 => advance (u^2) (v^2) (cursor u v r)

theorem cursor_at (u v r : Nat) :
    cursor u v r = ⟨2*r+1, u^(2*r+1), v^(2*r+1)⟩ := by
  induction r with
  | zero => simp [cursor]
  | succ r ih =>
    rw [cursor, ih, show 2*(r+1)+1 = (2*r+1)+2 by omega]
    simp only [advance, Nat.pow_add]

/-- The dyadic denominator and both squares can be prepared once per search. -/
def accept (dyadicDen uSq vSq : Nat) (c : Cursor) : Bool :=
  decide ((2 * c.numPow * vSq) * dyadicDen ≤
    c.odd * c.denPow * (vSq - uSq))

private theorem tail_ratio (u v t : Nat) (huv : u < v) :
    2 * ((u : Rat) / (v : Rat)) ^ t / ((t : Rat) * (1 - ((u : Rat) / (v : Rat)) ^ 2)) =
      ((2 * u ^ t * v ^ 2 : Nat) : Rat) / ((t * v ^ t * (v ^ 2 - u ^ 2) : Nat) : Rat) := by
  have invPow (n : Nat) : ((v : Rat)⁻¹) ^ n = (((v : Rat) ^ n)⁻¹) := by
    induction n with
    | zero => simp [Rat.pow_zero, Lean.Grind.Field.inv_one]
    | succ n ih => rw [Rat.pow_succ, Rat.pow_succ (v : Rat), ih, Lean.Grind.Field.inv_mul]
  have fracPow (n : Nat) : ((u : Rat) / (v : Rat)) ^ n = (u : Rat) ^ n / (v : Rat) ^ n := by
    simp only [Rat.div_def, Lean.Grind.CommSemiring.mul_pow, invPow]
  have hs : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt huv) 2
  have hd : (v : Rat)^2 - (u : Rat)^2 = ((v^2 - u^2 : Nat) : Rat) := by
    have hx := congrArg (fun a : Nat => (a : Rat)) (Nat.sub_add_cancel hs)
    simp only [Rat.natCast_add, Rat.natCast_pow] at hx
    grind
  have hv : (v : Rat) ^ 2 ≠ 0 := by
    exact Rat.ne_of_gt (Rat.pow_pos (Rat.natCast_pos.mpr (by omega)))
  have hden : 1 - ((u : Rat)/(v : Rat))^2 = ((v^2-u^2 : Nat) : Rat) / (v : Rat)^2 := by
    rw [fracPow 2, ← hd]
    have hc := Rat.mul_div_cancel (a := (1 : Rat)) hv
    have hsplit : ∀ a b c : Rat, (a-b)/c = a/c-b/c := by
      intro a b c
      simp only [Rat.div_def]
      grind
    rw [hsplit]
    simpa using congrArg (fun a : Rat => a - (u : Rat)^2 / (v : Rat)^2) hc.symm
  rw [fracPow t, hden, Lean.Grind.Field.mul_div, Lean.Grind.Field.mul_div,
    Lean.Grind.Field.div_div_right, Lean.Grind.Field.div_mul, Lean.Grind.Field.div_div_left]
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
  congr 1
  rw [← Rat.mul_assoc, Rat.mul_comm ((v : Rat) ^ t) (t : Rat)]

private theorem dyadic_le_iff (a d b : Nat) (hd : 0 < d) :
    (a : Rat) / (d : Rat) ≤ 1 / ((2^b : Nat) : Rat) ↔ a * 2^b ≤ d := by
  have hx : (0 : Rat) < (d : Rat) := Rat.natCast_lt_natCast.mpr hd
  have hy : (0 : Rat) < ((2^b : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide : 0 < 2))
  have mulIff (u v c : Rat) (hc : 0 < c) : u ≤ v ↔ u*c ≤ v*c :=
    ⟨fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc),
     fun h => Rat.le_of_mul_le_mul_right h hc⟩
  rw [mulIff _ _ _ hx, Rat.div_mul_cancel (Rat.ne_of_gt hx), mulIff _ _ _ hy,
    Rat.mul_assoc, Rat.mul_comm (d : Rat), ← Rat.mul_assoc,
    Rat.div_mul_cancel (Rat.ne_of_gt hy), Rat.one_mul, ← Rat.natCast_mul, Rat.natCast_le_natCast]

/-- At iteration `r`, the integer comparison accepts exactly when the right
side of (J.11) is within the requested dyadic tolerance. -/
theorem accept_iff_tail_le (u v r bits : Nat) (huv : u < v) :
    accept (2^bits) (u^2) (v^2) (cursor u v r) = true ↔
      2 * ((u : Rat) / (v : Rat))^(2*r+1) /
        (((2*r+1 : Nat) : Rat) * (1 - ((u : Rat) / (v : Rat))^2)) ≤
          1 / ((2^bits : Nat) : Rat) := by
  let t := 2*r+1
  have ht : 0 < t := Nat.zero_lt_succ _
  have hv : 0 < v := Nat.zero_lt_of_lt huv
  have hd : 0 < t * v^t * (v^2-u^2) :=
    Nat.mul_pos (Nat.mul_pos ht (Nat.pow_pos hv))
      (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left huv (by decide : 2 ≠ 0)))
  rw [cursor_at]
  change decide ((2 * u^t * v^2) * 2^bits ≤ t * v^t * (v^2-u^2)) = true ↔ _
  rw [decide_eq_true_eq, tail_ratio u v t huv, dyadic_le_iff _ _ bits hd]

-- At z = 1/2 the tail bounds at stages zero and one are 4/3 and 1/9.
#guard !(accept 1 1 4 (cursor 1 2 0))
#guard accept 8 1 4 (cursor 1 2 1)
#guard !(accept 16 1 4 (cursor 1 2 1))
#guard accept 8 4 16 (cursor 2 4 1)
-- An equality at the comparator inputs takes the accepting branch.
#guard accept 1 1 2 ⟨1, 1, 4⟩

#print axioms cursor_at
#print axioms accept_iff_tail_le

end CoconutDecember.PEJ11TailTest
