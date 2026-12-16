import PEJ3MaxSource

namespace CoconutDecember.PEJ3MaxIndex

open PEJ3ScoreBitInput PEJ3ScoreBitMax

/-- Carry the winning row beside its word. Each new word is read once and
the same Boolean comparison as in `choose` updates both registers. -/
private def scan {m : Nat} (A : Fin m → SignedWord) :
    Fin m → SignedWord → List (Fin m) → Fin m
  | row, _, [] => row
  | row, word, i :: rest =>
    let next := A i
    if PEJ3SignedCompare.le word next then scan A i next rest
    else scan A row word rest

/-- Return the source index selected by the inclusive first pass. -/
def bestIndex {n : Nat} (A : Fin (n+1) → SignedWord) : Fin (n+1) :=
  scan A 0 (A 0) ((List.finRange n).map Fin.succ)

/-- A last maximizing row is either the current winner or still ahead.
Once compared, it survives every later comparison. -/
private theorem scan_selects {m : Nat} (A : Fin m → SignedWord) (j : Fin m)
    (hmax : ∀ i, decodeSigned (A i) ≤ decodeSigned (A j))
    (hlast : ∀ i, decodeSigned (A i) = decodeSigned (A j) → i ≤ j)
    (row : Fin m) (rest : List (Fin m))
    (hord : (row :: rest).Pairwise (· ≤ ·)) (hit : j ∈ row :: rest) :
    scan A row (A row) rest = j := by
  induction rest generalizing row with
  | nil =>
    have hj : j = row := by simpa using hit
    exact hj.symm
  | cons i rest ih =>
    obtain ⟨hrow, htail⟩ := List.pairwise_cons.mp hord
    have cmp : PEJ3SignedCompare.le (A row) (A i) = true ↔
        decodeSigned (A row) ≤ decodeSigned (A i) :=
      PEJ3SignedCompare.le_iff _ _
    by_cases h : PEJ3SignedCompare.le (A row) (A i) = true
    · rw [scan, if_pos h]
      apply ih i htail
      rcases List.mem_cons.mp hit with hj | hj
      · subst row
        have heq := Int.le_antisymm (hmax i) (cmp.mp h)
        have hji : j = i := Fin.le_antisymm (hrow i List.mem_cons_self) (hlast i heq)
        exact List.mem_cons.mpr (Or.inl hji)
      · exact hj
    · rw [scan, if_neg h]
      have hskip : (row :: rest).Pairwise (· ≤ ·) :=
        List.pairwise_cons.mpr ⟨fun k hk => hrow k (List.mem_cons_of_mem i hk),
          (List.pairwise_cons.mp htail).2⟩
      apply ih row hskip
      rcases List.mem_cons.mp hit with hj | hj
      · exact List.mem_cons.mpr (Or.inl hj)
      · rcases List.mem_cons.mp hj with hji | hmem
        · subst i
          exact (h (cmp.mpr (hmax row))).elim
        · exact List.mem_cons_of_mem row hmem

theorem bestIndex_spec {n : Nat} (A : Fin (n+1) → SignedWord) :
    let j := bestIndex A
    (first A).best = A j ∧
      (∀ i, decodeSigned (A i) ≤ decodeSigned (A j)) ∧
      (∀ i, decodeSigned (A i) = decodeSigned (A j) → i ≤ j) := by
  obtain ⟨j, hword, hmax, hlast⟩ := PEJ3MaxSource.first_best_eq_last_max_row A
  have hidx : bestIndex A = j := by
    apply scan_selects A j hmax hlast
    · rw [← List.finRange_succ]
      exact List.pairwise_le_finRange _
    · rw [← List.finRange_succ]
      exact List.mem_finRange j
  simpa only [hidx] using And.intro hword (And.intro hmax hlast)

-- A singleton with a noncanonical zero has index zero.
#guard (bestIndex (n := 0) (fun _ => (true, [false, false]))).val == 0
-- Even byte-for-byte identical maxima must return the later address.
#guard (bestIndex (n := 3) (fun i =>
  if i.val = 0 || i.val = 2 then (false, [true]) else (false, []))).val == 2
-- Positive zero and padded negative zero tie; a final negative score loses.
#guard (bestIndex (n := 2) (fun i =>
  if i.val = 0 then (false, []) else if i.val = 1 then (true, [false, false])
  else (true, [true]))).val == 1
-- The last of two negative maxima has a longer, padded magnitude.
#guard (bestIndex (n := 2) (fun i =>
  if i.val = 0 then (true, [true]) else if i.val = 1 then (true, [false, true])
  else (true, [true, false]))).val == 2

#print axioms bestIndex
#print axioms bestIndex_spec

end CoconutDecember.PEJ3MaxIndex
