import PEJ3BitSubtract

/-! Magnitude bounds imply lengths for canonical little-endian bit words.
The existence proof supplies mathematical witnesses. It is separate
from the costed divider, which receives already-encoded words. -/
namespace CoconutDecember.PEJ3BinaryWidths

open PEJ3BitSubtract

/-- Zero is the empty word. Every nonempty word ends in a high one. -/
def Canonical (xs : List Bool) : Prop :=
  xs = [] ∨ ∃ low, xs = low ++ [true]

theorem value_append (xs ys : List Bool) :
    value (xs ++ ys) = value xs + 2^xs.length * value ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, value, ih, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (2^xs.length) 2, Nat.mul_assoc]
    omega

/-- A word with no leading zero has length at most the magnitude bound
plus one, including the endpoint `value xs = 2^b`. -/
theorem length_le_of_value_le_pow {xs : List Bool} {b : ℕ}
    (hcanon : Canonical xs) (hval : value xs ≤ 2^b) :
    xs.length ≤ b+1 := by
  rcases hcanon with rfl | ⟨low, rfl⟩
  · simp
  · rw [value_append] at hval
    simp only [value, digit, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hval
    have hp : 2^low.length ≤ 2^b := by omega
    have hl := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
    simpa using Nat.succ_le_succ hl

/-- Given any magnitude, there exists a canonical word representing it.
The proof uses natural-number division to establish existence; it does
not supply a counted encoding algorithm. -/
theorem exists_canonical (n : ℕ) : ∃ xs : List Bool, Canonical xs ∧ value xs = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨[], Or.inl rfl, rfl⟩
    by_cases ho : n = 1
    · subst n
      exact ⟨[true], Or.inr ⟨[], rfl⟩, rfl⟩
    have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
    obtain ⟨q, hqcanon, hqval⟩ := ih (n / 2) hlt
    have hqne : q ≠ [] := by
      rintro rfl
      simp only [value] at hqval
      omega
    let b := decide (n % 2 = 1)
    have hbit : digit b = n % 2 := by
      have hmod : n % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases hb : n % 2 = 1
      · simp [b, digit, hb]
      · simp only [b, hb, decide_false, digit]
        omega
    refine ⟨b :: q, ?_, ?_⟩
    · rcases hqcanon with hnil | ⟨low, rfl⟩
      · exact (hqne hnil).elim
      · exact Or.inr ⟨b :: low, rfl⟩
    · change digit b + 2 * value q = n
      rw [hbit, hqval]
      exact Nat.mod_add_div n 2

#print axioms value_append
#print axioms length_le_of_value_le_pow
#print axioms exists_canonical

end CoconutDecember.PEJ3BinaryWidths
