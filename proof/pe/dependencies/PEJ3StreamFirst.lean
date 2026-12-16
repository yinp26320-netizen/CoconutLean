import PEJ3KVInputTape
import PEJ3MaxIndex

/-! The inclusive first pass of Appendix J.3. The input to the scan is
the source head alone. Logical comparison visits and source-head moves
use the meters of the existing comparator and frame reader. -/

namespace CoconutDecember.PEJ3StreamFirst

open PEJ3ScoreBitInput PEJ3ScoreTape
open PEJ3ScoreTapeReplay (startRows)
open PEJ3ScoreBitMax (choose emitMax first)
open PEJ3MaxIndex (bestIndex bestIndex_spec)

structure Result where
  best : SignedWord
  bestIndex : Nat
  source : Cursor
  rowMoves : Nat
  compareScans : Nat
  deriving DecidableEq, Repr

private def scanRest (source : Cursor) (best : SignedWord) (winner next : Nat) :
    Option Result :=
  if source.right.head? = some Cell.endRows then
    some ⟨best, winner, source, 0, 0⟩
  else
    match _h : readWord source with
    | none => none
    | some (word, after, moves) =>
      let (newBest, newWinner) :=
        if PEJ3SignedCompare.le best word then (word, next) else (best, winner)
      (scanRest after newBest newWinner (next + 1)).map fun out =>
        { out with rowMoves := moves + out.rowMoves
                   compareScans := PEJ3SignedCompare.scans best word + out.compareScans }
termination_by source.right.length
decreasing_by exact readWord_decreases _h

/-- The first frame establishes the initial candidate, with no comparison.
An empty stream or a failed frame read before the terminator yields no winner. -/
def scan (source : Cursor) : Option Result :=
  match readWord source with
  | none => none
  | some (word, after, moves) =>
    (scanRest after word 0 1).map fun out => { out with rowMoves := moves + out.rowMoves }

private theorem scanRest_cons (past : List Cell) (word : SignedWord) (rest : List SignedWord)
    (best : SignedWord) (winner next : Nat) :
    scanRest ⟨past, encodeRows (word :: rest) ++ [.endRows]⟩ best winner next =
      let (newBest, newWinner) :=
        if PEJ3SignedCompare.le best word then (word, next) else (best, winner)
      (scanRest ⟨(encodeWord word).reverse ++ past, encodeRows rest ++ [.endRows]⟩
        newBest newWinner (next+1)).map fun out =>
        { out with rowMoves := word.2.length + 2 + out.rowMoves
                   compareScans := PEJ3SignedCompare.scans best word + out.compareScans } := by
  simp only [encodeRows_cons, List.append_assoc]
  rw [scanRest]
  have hEnd : (encodeWord word ++ (encodeRows rest ++ [Cell.endRows])).head? ≠
      some Cell.endRows := by simp [encodeWord]
  simp only [if_neg hEnd]
  have hRead := readWord_frame past (encodeRows rest ++ [.endRows]) word
  split
  · rename_i hNone
    rw [hRead] at hNone
    contradiction
  · rename_i w after moves hSome
    rw [hRead] at hSome
    simp only [Option.some.injEq, Prod.mk.injEq] at hSome
    rcases hSome with ⟨rfl, rfl, rfl⟩
    rfl

/-- In the proof, the last maximizing row is either the current winner
or still ahead. The runtime state contains the decoded frame's bit word
and source index. -/
private theorem scanRest_selects {m : Nat} (A : Fin m → SignedWord) (target : Fin m)
    (hmax : ∀ i, decodeSigned (A i) ≤ decodeSigned (A target))
    (hlast : ∀ i, decodeSigned (A i) = decodeSigned (A target) → i ≤ target)
    (todo : List (Fin m)) (anchor : Fin m) (past : List Cell) (next : Nat)
    (hordered : (anchor :: todo).Pairwise (· ≤ ·)) (hit : target ∈ anchor :: todo)
    (hindices : todo.map Fin.val = List.range' next todo.length) :
    let cells := encodeRows (todo.map A)
    scanRest ⟨past, cells ++ [.endRows]⟩ (A anchor) anchor.val next =
      some ⟨A target, target.val, ⟨cells.reverse ++ past, [.endRows]⟩,
        cells.length, (emitMax A (A anchor) todo).compareScans⟩ := by
  dsimp only
  induction todo generalizing anchor past next with
  | nil =>
    have heq : target = anchor := by simpa using hit
    subst target
    simp only [List.map_nil, show encodeRows ([] : List SignedWord) = [] from rfl,
      List.nil_append, List.reverse_nil, List.length_nil]
    rw [scanRest]
    rfl
  | cons i todo ih =>
    obtain ⟨hAnchor, hTail⟩ := List.pairwise_cons.mp hordered
    have indices : i.val = next ∧ todo.map Fin.val = List.range' (next+1) todo.length := by
      simpa only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] using hindices
    have hcmp := PEJ3SignedCompare.le_iff (A anchor) (A i)
    rw [List.map_cons, scanRest_cons]
    by_cases take : PEJ3SignedCompare.le (A anchor) (A i) = true
    · have hhit : target ∈ i :: todo := by
        rcases List.mem_cons.mp hit with heq | hmem
        · subst anchor
          have eqScore := Int.le_antisymm (hmax i) (hcmp.mp take)
          have heq := Fin.le_antisymm (hAnchor i List.mem_cons_self) (hlast i eqScore)
          exact List.mem_cons.mpr (Or.inl heq)
        · exact hmem
      have step := ih i ((encodeWord (A i)).reverse ++ past) (next+1) hTail hhit indices.2
      rw [indices.1] at step
      simp only [if_pos take, step, Option.map_some, encodeRows_cons, List.reverse_append,
        List.append_assoc, List.length_append, encodeWord_length, emitMax, choose]
    · have hskip := List.pairwise_cons.mpr ⟨
        fun j hj => hAnchor j (List.mem_cons_of_mem i hj), (List.pairwise_cons.mp hTail).2⟩
      have hhit : target ∈ anchor :: todo := by
        rcases List.mem_cons.mp hit with heq | hmem
        · exact List.mem_cons.mpr (Or.inl heq)
        · rcases List.mem_cons.mp hmem with heq | hj
          · subst i
            exact (take (hcmp.mpr (hmax anchor))).elim
          · exact List.mem_cons_of_mem anchor hj
      have step := ih anchor ((encodeWord (A i)).reverse ++ past) (next+1) hskip hhit indices.2
      simp only [if_neg take, step, Option.map_some, encodeRows_cons, List.reverse_append,
        List.append_assoc, List.length_append, encodeWord_length, emitMax, choose]

private theorem emitMax_succ {n : Nat} (A : Fin (n+1) → SignedWord)
    (best : SignedWord) (rest : List (Fin n)) :
    emitMax A best (rest.map Fin.succ) = emitMax (fun j => A j.succ) best rest := by
  induction rest generalizing best with
  | nil => rfl
  | cons i rest ih => simp only [List.map_cons, emitMax, ih]

theorem scan_framed {n : Nat} (A : Fin (n+1) → SignedWord) :
    let rows := List.ofFn A
    let cells := encodeRows rows
    scan (startRows rows) =
      some ⟨(first A).best, (bestIndex A).val, ⟨cells.reverse, [.endRows]⟩,
        cells.length, (first A).compareScans⟩ := by
  let rest := (List.finRange n).map Fin.succ
  have hrows : List.ofFn A = A 0 :: rest.map A := by
    rw [List.ofFn_succ, show rest.map A = List.ofFn (fun j : Fin n => A j.succ) by
      simp [rest, List.finRange, List.map_ofFn, Function.comp_def]]
  have hfull : (0 : Fin (n+1)) :: rest = List.finRange (n+1) := List.finRange_succ.symm
  have hindices : rest.map Fin.val = List.range' 1 rest.length := by
    simp only [rest, List.finRange, List.map_ofFn, List.length_ofFn]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem_range', Function.comp_def, Nat.add_comm]
  obtain ⟨hword, hmax, hlast⟩ := bestIndex_spec A
  have tail := scanRest_selects A (bestIndex A) hmax hlast rest 0 (encodeWord (A 0)).reverse 1
    (hfull ▸ List.pairwise_le_finRange (n+1)) (hfull ▸ List.mem_finRange _) hindices
  simp only [Fin.val_zero] at tail
  rw [hrows]
  simp only [startRows, encodeRows_cons, List.append_assoc, scan, readWord_frame,
    List.reverse_append, List.length_append, encodeWord_length]
  rw [List.append_nil, tail, hword]
  simp only [Option.map_some, first]
  rw [show emitMax A (A 0) rest = _ from emitMax_succ A (A 0) (List.finRange n)]

open I10

/-- Run the cursor scan from the tape actually initialized by the inclusive KV input. -/
theorem fromKV_scan_spec {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) :
    let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
    let cells := encodeRows (PEJ3EncodedRawScores.fromKVRawWords q scale stored birth)
    scan (PEJ3KVInputTape.fromKV q scale stored birth).2.cursor =
      some ⟨(first A).best, (bestIndex A).val, ⟨cells.reverse, [.endRows]⟩,
        cells.length, (first A).compareScans⟩ := by
  rw [PEJ3KVInputTape.fromKV_spec]
  exact scan_framed _

#guard (scan (startRows [(false, [])])).map (fun r => (r.bestIndex, r.rowMoves, r.compareScans)) =
  some (0, 2, 0)
#guard (scan (startRows [(false, []), (true, [false, false]), (true, [true])])).map
    (fun r => (r.best, r.bestIndex, r.rowMoves, r.compareScans)) =
  some ((true, [false, false]), 1, 9, 6)
#guard scan ⟨[], [.sign false, .bit true, .endRows]⟩ = none
#guard scan (startRows []) = none

private def mixedCache : Fin 3 → KV 1 1 :=
  let first := writeCache 1 (Fin.elim0 : Fin 0 → KV 1 1) ⟨![1/2], ![0]⟩
  let second := writeCache 2 first ⟨![0], ![0]⟩
  writeCache 3 second ⟨![-1/2], ![0]⟩

#guard (scan (PEJ3KVInputTape.fromKV ![1/3] (2/5) mixedCache ![1,2,3]).2.cursor).map
    (fun r => (r.best, r.bestIndex, r.source.right, r.rowMoves, r.compareScans)) =
  some ((false, [false, false, false, true]), 0, [.endRows], 14, 10)

#print axioms scan_framed
#print axioms fromKV_scan_spec

end CoconutDecember.PEJ3StreamFirst
