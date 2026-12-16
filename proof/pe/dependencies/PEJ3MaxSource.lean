import PEJ3ScoreBitMax

namespace CoconutDecember.PEJ3MaxSource

open PEJ3ScoreBitInput PEJ3ScoreBitMax

/-- Order rows by decoded score, breaking ties by source index. -/
private def Before {m : Nat} (A : Fin m → SignedWord) (i j : Fin m) : Prop :=
  decodeSigned (A i) ≤ decodeSigned (A j) ∧
    (decodeSigned (A i) = decodeSigned (A j) → i ≤ j)

private theorem before_trans {m : Nat} {A : Fin m → SignedWord} {i j k : Fin m}
    (hij : Before A i j) (hjk : Before A j k) : Before A i k := by
  obtain ⟨h₁, ht₁⟩ := hij
  obtain ⟨h₂, ht₂⟩ := hjk
  exact ⟨Int.le_trans h₁ h₂, fun heq =>
    Nat.le_trans (ht₁ (by omega)) (ht₂ (by omega))⟩

/-- Start with the word at seed. The remaining rows occur in source order
and follow seed, which may have survived earlier comparisons. -/
private theorem emit_best {m n : Nat} (A : Fin m → SignedWord) (row : Fin n → Fin m)
    (seed : Fin m) (js : List (Fin n))
    (hseed : ∀ i ∈ js, seed ≤ row i)
    (horder : js.Pairwise (fun i j => row i ≤ row j)) :
    ∃ k, (emitMax (fun i => A (row i)) (A seed) js).best = A k ∧
      Before A seed k ∧ ∀ i ∈ js, Before A (row i) k := by
  induction js generalizing seed with
  | nil => exact ⟨seed, rfl, ⟨Int.le_refl _, fun _ => Nat.le_refl _⟩, by simp⟩
  | cons i js ih =>
    obtain ⟨hilater, htail⟩ := List.pairwise_cons.mp horder
    have cmp : PEJ3SignedCompare.le (A seed) (A (row i)) = true ↔
        decodeSigned (A seed) ≤ decodeSigned (A (row i)) :=
      PEJ3SignedCompare.le_iff _ _
    by_cases h : PEJ3SignedCompare.le (A seed) (A (row i)) = true
    · obtain ⟨k, hk, hik, hrest⟩ := ih (row i) hilater htail
      have hsi : Before A seed (row i) :=
        ⟨cmp.mp h, fun _ => hseed i List.mem_cons_self⟩
      refine ⟨k, ?_, before_trans hsi hik, ?_⟩
      · simpa only [emitMax, choose, if_pos h] using hk
      · exact List.forall_mem_cons.mpr ⟨hik, hrest⟩
    · obtain ⟨k, hk, hsk, hrest⟩ := ih seed
        (fun j hj => hseed j (List.mem_cons_of_mem i hj)) htail
      have hlt : decodeSigned (A (row i)) < decodeSigned (A seed) :=
        Int.lt_of_not_ge (fun hle => h (cmp.mpr hle))
      have his : Before A (row i) seed :=
        ⟨by omega, by omega⟩
      refine ⟨k, ?_, hsk, ?_⟩
      · simpa only [emitMax, choose, if_neg h] using hk
      · exact List.forall_mem_cons.mpr ⟨before_trans his hsk, hrest⟩

/-- The inclusive first pass retains the original word of the last maximizing
row, even when equal scores have different signed or padded representations. -/
theorem first_best_eq_last_max_row {n : Nat} (A : Fin (n+1) → SignedWord) :
    ∃ j, (first A).best = A j ∧
      (∀ i, decodeSigned (A i) ≤ decodeSigned (A j)) ∧
      (∀ i, decodeSigned (A i) = decodeSigned (A j) → i ≤ j) := by
  obtain ⟨j, hword, hzero, hsucc⟩ := emit_best A Fin.succ 0 (List.finRange n)
    (fun _ _ => Nat.zero_le _) ((List.pairwise_le_finRange n).imp
      (fun hij => Fin.succ_le_succ_iff.mpr hij))
  have hall (i : Fin (n+1)) : Before A i j :=
    Fin.cases hzero (fun k => hsucc k (List.mem_finRange k)) i
  exact ⟨j, hword, fun i => (hall i).1, fun i => (hall i).2⟩

-- A singleton keeps even a noncanonical representation of zero.
example : (first (n := 0) (fun _ => (true, [false, false]))).best =
    (true, [false, false]) := by decide

-- Equal zeros with different words occur on either side of a negative score.
example : (first (n := 2) (fun i =>
    if i.val = 0 then (false, []) else if i.val = 1 then (true, [true])
    else (true, [false, false]))).best = (true, [false, false]) := by decide

-- Two representations of +1 tie, followed by a strictly smaller row.
example : (first (n := 2) (fun i =>
    if i.val = 0 then (false, [true]) else if i.val = 1 then (false, [true, false])
    else (false, []))).best = (false, [true, false]) := by decide

#print axioms first_best_eq_last_max_row

end CoconutDecember.PEJ3MaxSource
