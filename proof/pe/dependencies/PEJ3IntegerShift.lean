import RationalHeadRead

/-! An inclusive maximum over scores represented on one positive
integer denominator, followed by exact signed subtraction. -/
namespace CoconutDecember.PEJ3IntegerShift

variable {n : ℕ}

/-- Visit one candidate per list cell. The modeled count charges one
integer comparison per visited position. -/
def scanMax (A : Fin n → ℤ) : ℤ → List (Fin n) → ℤ × ℕ
  | best, [] => (best, 0)
  | best, j :: js =>
    let out := scanMax A (max best (A j)) js
    (out.1, out.2+1)

theorem scanMax_count (A : Fin n → ℤ) (best : ℤ) (js : List (Fin n)) :
    (scanMax A best js).2 = js.length := by
  induction js generalizing best with
  | nil => rfl
  | cons j js ih => simp only [scanMax, ih, List.length_cons]

private theorem scanMax_spec (A : Fin n → ℤ) (best : ℤ) (js : List (Fin n)) :
    let out := (scanMax A best js).1
    best ≤ out ∧ (∀ j ∈ js, A j ≤ out) ∧ (out = best ∨ ∃ j ∈ js, out = A j) := by
  induction js generalizing best with
  | nil => simp [scanMax]
  | cons j js ih =>
      let candidate := max best (A j)
      obtain ⟨hbest, hall, hattained⟩ := ih candidate
      refine ⟨(le_max_left best (A j)).trans hbest, ?_, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with hk | hk
        · subst k
          exact (le_max_right best (A j)).trans hbest
        · exact hall k hk
      · rcases hattained with h | ⟨k, hk, h⟩
        · by_cases hc : best ≤ A j
          · exact Or.inr ⟨j, List.mem_cons_self, h.trans (max_eq_right hc)⟩
          · exact Or.inl (h.trans (max_eq_left (le_of_not_ge hc)))
        · exact Or.inr ⟨k, List.mem_cons_of_mem j hk, h⟩

/-- Seed from source zero and visit every successor once, including the
newly born source at the end of the inclusive prefix. -/
def maximum (A : Fin (n+1) → ℤ) : ℤ × ℕ :=
  scanMax (fun j : Fin n => A j.succ) (A 0) (List.finRange n)

def maxScore (A : Fin (n+1) → ℤ) : ℤ := (maximum A).1

theorem maximum_count (A : Fin (n+1) → ℤ) : (maximum A).2 = n := by
  simp only [maximum, scanMax_count, List.length_finRange]

theorem le_maxScore (A : Fin (n+1) → ℤ) (i : Fin (n+1)) : A i ≤ maxScore A := by
  let spec := scanMax_spec (fun j : Fin n => A j.succ) (A 0) (List.finRange n)
  refine Fin.cases spec.1 (fun j => ?_) i
  exact spec.2.1 j (List.mem_finRange j)

theorem maxScore_attained (A : Fin (n+1) → ℤ) : ∃ i, A i = maxScore A := by
  let spec := scanMax_spec (fun j : Fin n => A j.succ) (A 0) (List.finRange n)
  rcases spec.2.2 with h | ⟨j, _, h⟩
  · exact ⟨0, h.symm⟩
  · exact ⟨j.succ, h.symm⟩

theorem maxScore_le (A : Fin (n+1) → ℤ) (B : ℤ) (h : ∀ i, A i ≤ B) :
    maxScore A ≤ B := by
  obtain ⟨i, hi⟩ := maxScore_attained A
  rw [← hi]
  exact h i

/-- Bind the maximum once. Each subsequent source shift uses a single
signed subtraction with that shared value. -/
def shift (A : Fin (n+1) → ℤ) : Fin (n+1) → ℤ :=
  let best := maxScore A
  fun i => A i - best

theorem shift_nonpos (A : Fin (n+1) → ℤ) (i : Fin (n+1)) : shift A i ≤ 0 :=
  sub_nonpos.mpr (le_maxScore A i)

theorem shift_exists_zero (A : Fin (n+1) → ℤ) : ∃ i, shift A i = 0 := by
  obtain ⟨i, hi⟩ := maxScore_attained A
  exact ⟨i, sub_eq_zero.mpr hi⟩

theorem shift_eq_zero_iff (A : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    shift A i = 0 ↔ A i = maxScore A :=
  sub_eq_zero

/-- All maximizers get zero, including any ties with the old sources. -/
theorem shift_eq_zero_iff_all_le (A : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    shift A i = 0 ↔ ∀ j, A j ≤ A i := by
  rw [shift_eq_zero_iff]
  constructor
  · intro h j
    rw [h]
    exact le_maxScore A j
  · intro h
    exact le_antisymm (le_maxScore A i) (maxScore_le A (A i) h)

/-- Subtracting the attained maximum increases the magnitude exponent
of an aligned integer score by at most one. -/
theorem shift_width (A : Fin (n+1) → ℤ) (L : ℕ) (hA : ∀ i, (A i).natAbs ≤ 2^L)
    (i : Fin (n+1)) : (shift A i).natAbs ≤ 2^(L+1) := by
  obtain ⟨j, hj⟩ := maxScore_attained A
  have hmax : (maxScore A).natAbs ≤ 2^L := by rw [← hj]; exact hA j
  refine (Int.natAbs_sub_le (A i) (maxScore A)).trans ?_
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_le_add (hA i) hmax

theorem maxScore_div_eq (A : Fin (n+1) → ℤ) (D : ℕ) (hD : 0 < D) :
    (maxScore A : ℚ)/(D:ℚ) = I10.maxScore (fun i => (A i : ℚ)/(D:ℚ)) := by
  have hd : 0 < (D : ℚ) := by exact_mod_cast hD
  let scores : Fin (n+1) → ℚ := fun i => (A i : ℚ)/(D:ℚ)
  change (maxScore A : ℚ)/(D:ℚ) = I10.maxScore scores
  obtain ⟨i, hi⟩ := maxScore_attained A
  obtain ⟨j, hj⟩ := I10.shiftScores_exists_zero scores
  have hj' : scores j = I10.maxScore scores := sub_eq_zero.mp hj
  apply le_antisymm
  · rw [← hi]
    exact sub_nonpos.mp (I10.shiftScores_nonpos scores i)
  · rw [← hj']
    exact (div_le_div_iff_of_pos_right hd).2 (by exact_mod_cast le_maxScore A j)

theorem shift_eq_shiftScores (A : Fin (n+1) → ℤ) (D : ℕ) (hD : 0 < D)
    (i : Fin (n+1)) :
    (shift A i : ℚ)/(D:ℚ) = I10.shiftScores (fun j => (A j : ℚ)/(D:ℚ)) i := by
  change ((A i - maxScore A : ℤ) : ℚ)/(D:ℚ) =
    (A i : ℚ)/(D:ℚ) - I10.maxScore (fun j => (A j : ℚ)/(D:ℚ))
  rw [← maxScore_div_eq A D hD, Int.cast_sub, sub_div]

private def scores : Fin 4 → ℤ := ![-5, -2, -9, -2]
#guard maximum scores = (-2, 3) && shift scores 0 = -3 && shift scores 1 = 0 && shift scores 3 = 0
#guard maximum (fun _ : Fin 1 => (-8 : ℤ)) = (-8, 0)

#print axioms scanMax_count
#print axioms maximum_count
#print axioms le_maxScore
#print axioms maxScore_attained
#print axioms maxScore_le
#print axioms shift_nonpos
#print axioms shift_exists_zero
#print axioms shift_eq_zero_iff
#print axioms shift_eq_zero_iff_all_le
#print axioms shift_width
#print axioms maxScore_div_eq
#print axioms shift_eq_shiftScores

end CoconutDecember.PEJ3IntegerShift
