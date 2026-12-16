import PEJ3TapeCompare
import PEJ3MaxBroadcast
import PEJ3ScratchStage
import PEJ3SignedUnderflow

/-! A first pass over the framed J.3 score tape. The maximum is stored on
a separate tape and compared at its physical cells, then conditionally
overwritten with a copy of the current source frame. -/
namespace CoconutDecember.PEJ3PhysicalFirstPass

open PEJ3ScoreBitInput (SignedWord decodeSigned)
open PEJ3ScoreBitMax (choose emitMax first)
open PEJ3MaxIndex (bestIndex bestIndex_spec)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows readWord)
open PEJ3ScoreTapeReplay (startRows)

structure Cost where
  sourceMoves : Nat
  candidateMoves : Nat
  compareReadsPerHead : Nat
  candidateWrites : Nat
  deriving DecidableEq, Repr

def Cost.plus (head tail : Cost) : Cost :=
  ⟨head.sourceMoves + tail.sourceMoves, head.candidateMoves + tail.candidateMoves,
    head.compareReadsPerHead + tail.compareReadsPerHead, head.candidateWrites + tail.candidateWrites⟩

def Cost.totalMoves (cost : Cost) : Nat := cost.sourceMoves + cost.candidateMoves

private structure Step where
  source : Cursor
  candidate : Cursor
  word : SignedWord
  replaced : Bool
  cost : Cost

private def skipStop (source : Cursor) : Option Cursor :=
  match source.right with
  | .stop :: rest => some ⟨.stop :: source.left, rest⟩
  | _ => none

private def step (source candidate : Cursor) (best : SignedWord) : Option Step := do
  let sign ← PEJ3ScratchStage.advanceOrigin candidate
  let comparison ← PEJ3TapeCompare.run sign source
  let (old, reset) ← PEJ3MaxTape.rewind comparison.left
  let candidateMoves := 1 + comparison.leftMoves + reset
  if comparison.le then
    let (start, back) ← PEJ3SignedUnderflow.rewindToSign comparison.right
    let (next, staged, word, copied, stageMoves) ← PEJ3ScratchStage.stage start old
    return ⟨next, staged, word, true,
      ⟨comparison.rightMoves + back + copied, candidateMoves + stageMoves,
        comparison.readsPerHead, copied⟩⟩
  else
    let next ← skipStop comparison.right
    return ⟨next, old, best, false,
      ⟨comparison.rightMoves + 1, candidateMoves, comparison.readsPerHead, 0⟩⟩

structure Result where
  best : SignedWord
  bestIndex : Nat
  source : Cursor
  candidate : Cursor
  cost : Cost
  deriving DecidableEq, Repr

private def scanRest (source candidate : Cursor) (best : SignedWord) (winner next : Nat) :
    Nat → Option Result
  | 0 =>
    if source.right.head? = some Cell.endRows then
      some ⟨best, winner, source, candidate, ⟨0, 0, 0, 0⟩⟩
    else none
  | count + 1 => do
    let out ← step source candidate best
    let result ← scanRest out.source out.candidate out.word
      (if out.replaced then next else winner) (next + 1) count
    return { result with cost := out.cost.plus result.cost }

/-- The row count is supplied by the caller. The initial row, candidate
and row index are obtained by reading the first frame of the source. -/
def run (remaining : Nat) (source : Cursor) : Option Result := do
  let (word, next, sourceMoves) ← readWord source
  let start ← PEJ3MaxBroadcast.initializeMax word
  let result ← scanRest next start.cursor word 0 1 remaining
  let init : Cost := ⟨sourceMoves, start.rightMoves + start.resetMoves, 0, start.writes⟩
  return { result with cost := init.plus result.cost }

private def held (word : SignedWord) (stale : List Cell) : Cursor :=
  ⟨[], .origin :: (encodeWord word ++ stale)⟩

private def frameBody (word : SignedWord) : List Cell := .sign word.1 :: word.2.map Cell.bit

/-- One comparison starts with the candidate at origin. On replacement the
old origin remains and a new stop delimits the copied frame. -/
def stepCost (best row : SignedWord) : Cost :=
  let b := best.2.length
  let w := row.2.length
  let reads := max b w + 2
  if PEJ3SignedCompare.le best row then
    ⟨(w+1) + (w+1) + (w+2), 2*(b+2) + 4*(w+3), reads, w+2⟩
  else ⟨w+2, 2*(b+2), reads, 0⟩

private def staleAfter (best row : SignedWord) (stale : List Cell) : List Cell :=
  if PEJ3SignedCompare.le best row then (encodeWord best ++ stale).drop (row.2.length+2)
  else stale

private theorem step_framed (best row : SignedWord) (past rest stale : List Cell) :
    step ⟨past, encodeWord row ++ rest⟩ (held best stale) best =
      some ⟨⟨(encodeWord row).reverse ++ past, rest⟩,
        held (choose best row) (staleAfter best row stale), choose best row,
        PEJ3SignedCompare.le best row, stepCost best row⟩ := by
  obtain ⟨xn, xs⟩ := best
  obtain ⟨yn, ys⟩ := row
  have compare := PEJ3TapeCompare.run_framed xn yn xs ys [.origin] stale past rest
  have originFree : Cell.origin ∉ frameBody (xn, xs) := by simp [frameBody]
  have reset := PEJ3MaxTape.rewind_frame (frameBody (xn, xs)) [] (.stop :: stale) originFree
  have rewindRow :
      PEJ3SignedUnderflow.rewindToSign
        ⟨(ys.map Cell.bit).reverse ++ .sign yn :: past, .stop :: rest⟩ =
        some (⟨past, encodeWord (yn, ys) ++ rest⟩, ys.length + 1) := by
    simpa [encodeWord, List.append_assoc] using
      PEJ3SignedUnderflow.rewindToSign_framed ys yn past (.stop :: rest)
  have copy := PEJ3ScratchStage.stage_spec (yn, ys) past rest [] (encodeWord (xn, xs) ++ stale)
  have reset' :
      PEJ3MaxTape.rewind
        ⟨(xs.map Cell.bit).reverse ++ [.sign xn, .origin], .stop :: stale⟩ =
        some (held (xn, xs) stale, xs.length + 2) := by
    simpa [frameBody, held, encodeWord, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using reset
  simp only [step, held, PEJ3ScratchStage.advanceOrigin_at, Bind.bind, Option.bind,
    compare, reset']
  by_cases h : PEJ3SignedCompare.le (xn, xs) (yn, ys) = true
  · simp only [h, if_true, rewindRow, copy]
    simp [h, staleAfter, choose, stepCost, Nat.two_mul, Nat.add_assoc]
    omega
  · simp [h, staleAfter, choose, stepCost, skipStop, encodeWord, List.append_assoc,
      Nat.two_mul, Nat.add_comm, Nat.add_left_comm]

private def initialCost (word : SignedWord) : Cost :=
  ⟨word.2.length + 2, 2*(word.2.length + 3), 0, word.2.length + 3⟩

private def restCost (best : SignedWord) : List SignedWord → Cost
  | [] => ⟨0, 0, 0, 0⟩
  | row :: rows => (stepCost best row).plus (restCost (choose best row) rows)

/-- Exact charges along the reference trajectory: one initialization,
then each comparison and the copy only when that row is selected. -/
def framedCost {n : Nat} (A : Fin (n+1) → SignedWord) : Cost :=
  let tail := (List.finRange n).map (fun j => A j.succ)
  (initialCost (A 0)).plus (restCost (A 0) tail)

/-- The last maximizing index is either held already or still lies in the
ordered unprocessed suffix. Keep the stale tail unconstrained during replacement. -/
private theorem scan_selects {m : Nat} (A : Fin m → SignedWord) (target : Fin m)
    (hmax : ∀ i, decodeSigned (A i) ≤ decodeSigned (A target))
    (hlast : ∀ i, decodeSigned (A i) = decodeSigned (A target) → i ≤ target)
    (todo : List (Fin m)) (anchor : Fin m) (past stale : List Cell) (next : Nat)
    (ordered : (anchor :: todo).Pairwise (· ≤ ·)) (hit : target ∈ anchor :: todo)
    (indices : todo.map Fin.val = List.range' next todo.length) :
    let rows := todo.map A
    let cells := encodeRows rows
    ∃ finalStale,
      scanRest ⟨past, cells ++ [.endRows]⟩ (held (A anchor) stale) (A anchor)
          anchor.val next todo.length =
        some ⟨A target, target.val, ⟨cells.reverse ++ past, [.endRows]⟩,
          held (A target) finalStale, restCost (A anchor) rows⟩ := by
  dsimp only
  induction todo generalizing anchor past stale next with
  | nil =>
    have heq : target = anchor := by simpa using hit
    subst target
    exact ⟨stale, rfl⟩
  | cons i todo ih =>
    obtain ⟨anchorLe, tailOrdered⟩ := List.pairwise_cons.mp ordered
    have aligned : i.val = next ∧ todo.map Fin.val = List.range' (next+1) todo.length := by
      simpa only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] using indices
    have cmp := PEJ3SignedCompare.le_iff (A anchor) (A i)
    let after := (encodeWord (A i)).reverse ++ past
    let tail := encodeRows (todo.map A) ++ [Cell.endRows]
    have stepEq := step_framed (A anchor) (A i) past tail stale
    simp only [List.map_cons, PEJ3ScoreTape.encodeRows_cons, List.append_assoc, List.length_cons]
    by_cases take : PEJ3SignedCompare.le (A anchor) (A i) = true
    · have found : target ∈ i :: todo := by
        rcases List.mem_cons.mp hit with heq | hmem
        · subst anchor
          have eqScore := Int.le_antisymm (hmax i) (cmp.mp take)
          have heq := Fin.le_antisymm (anchorLe i List.mem_cons_self) (hlast i eqScore)
          exact List.mem_cons.mpr (Or.inl heq)
        · exact hmem
      obtain ⟨final, hrest⟩ := ih i after (staleAfter (A anchor) (A i) stale)
        (next+1) tailOrdered found aligned.2
      rw [aligned.1] at hrest
      refine ⟨final, ?_⟩
      simp only [take, choose, if_true] at stepEq
      simp [scanRest, tail, stepEq, hrest, after, restCost, choose, take, List.reverse_append,
        List.append_assoc]
    · have tailOrdered' := List.pairwise_cons.mpr ⟨
        fun j hj => anchorLe j (List.mem_cons_of_mem i hj), (List.pairwise_cons.mp tailOrdered).2⟩
      have found : target ∈ anchor :: todo := by
        rcases List.mem_cons.mp hit with heq | hmem
        · exact List.mem_cons.mpr (Or.inl heq)
        · rcases List.mem_cons.mp hmem with heq | hj
          · subst i
            exact (take (cmp.mpr (hmax anchor))).elim
          · exact List.mem_cons_of_mem anchor hj
      obtain ⟨final, hrest⟩ := ih anchor after stale (next+1) tailOrdered' found aligned.2
      refine ⟨final, ?_⟩
      have hf : PEJ3SignedCompare.le (A anchor) (A i) = false := Bool.eq_false_of_not_eq_true take
      simp only [hf, choose, staleAfter, Bool.false_eq_true, if_false] at stepEq
      simp [scanRest, tail, stepEq, hrest, after, restCost, choose, hf, List.reverse_append,
        List.append_assoc]

/-- The real tape pass returns the last maximizing raw word and index. Its
candidate starts at origin and is ready for the existing second-pass loader. -/
theorem run_framed {n : Nat} (A : Fin (n+1) → SignedWord) :
    let rows := List.ofFn A
    ∃ stale,
      run n (startRows rows) =
        some ⟨(first A).best, (bestIndex A).val,
          ⟨(encodeRows rows).reverse, [.endRows]⟩,
          ⟨[], .origin :: (encodeWord (first A).best ++ stale)⟩, framedCost A⟩ := by
  let todo := (List.finRange n).map Fin.succ
  have rows : List.ofFn A = A 0 :: todo.map A := by
    rw [List.ofFn_succ]
    simp [todo, List.finRange, List.map_ofFn, Function.comp_def]
  have order : (0 : Fin (n+1)) :: todo = List.finRange (n+1) := List.finRange_succ.symm
  have ordered : ((0 : Fin (n+1)) :: todo).Pairwise (· ≤ ·) := by
    rw [order]
    exact List.pairwise_le_finRange _
  have hit : bestIndex A ∈ (0 : Fin (n+1)) :: todo := by
    rw [order]
    exact List.mem_finRange _
  have indices : todo.map Fin.val = List.range' 1 todo.length := by
    simp only [todo, List.finRange, List.map_ofFn, List.length_ofFn]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem_range', Function.comp_def, Nat.add_comm]
  obtain ⟨wordEq, greatest, last⟩ := bestIndex_spec A
  obtain ⟨stale, hscan⟩ := scan_selects A (bestIndex A) greatest last todo 0
    (encodeWord (A 0)).reverse [] 1 ordered hit indices
  have length : todo.length = n := by simp [todo]
  rw [length] at hscan
  simp only [Fin.val_zero] at hscan
  refine ⟨stale, ?_⟩
  rw [rows]
  have hinit : PEJ3MaxTape.initial (A 0) = held (A 0) [] := by
    simp [held, PEJ3MaxTape.initial]
  simp only [run, startRows, PEJ3ScoreTape.encodeRows_cons, List.append_assoc,
    PEJ3ScoreTape.readWord_frame, PEJ3MaxBroadcast.initializeMax_spec, hinit,
    List.reverse_append, List.append_nil, Bind.bind, Option.bind, hscan, wordEq]
  simp [held, framedCost, todo, initialCost, Nat.two_mul, Function.comp_def]

private theorem restCost_reads {m : Nat} (A : Fin m → SignedWord) (best : SignedWord)
    (todo : List (Fin m)) :
    (restCost best (todo.map A)).compareReadsPerHead =
      (emitMax A best todo).compareScans + todo.length := by
  induction todo generalizing best with
  | nil => rfl
  | cons i todo ih =>
    by_cases take : PEJ3SignedCompare.le best (A i) = true <;>
      simp [restCost, emitMax, choose, stepCost, Cost.plus, take, ih,
        PEJ3SignedCompare.scans_eq, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] <;> omega

private theorem restCost_bounds (best : SignedWord) (rows : List SignedWord) (W : Nat)
    (hb : best.2.length ≤ W) (hr : ∀ row ∈ rows, row.2.length ≤ W) :
    (restCost best rows).totalMoves ≤ rows.length * (9*(W+3)) ∧
      (restCost best rows).candidateWrites ≤ rows.length * (W+2) := by
  induction rows generalizing best with
  | nil => simp [restCost, Cost.totalMoves]
  | cons row rows ih =>
    have hw := hr row List.mem_cons_self
    have next : (choose best row).2.length ≤ W := by
      unfold choose
      split <;> assumption
    obtain ⟨moves, writes⟩ := ih (choose best row) next
      (fun w hw => hr w (List.mem_cons_of_mem row hw))
    have here : (stepCost best row).totalMoves ≤ 9*(W+3) ∧
        (stepCost best row).candidateWrites ≤ W+2 := by
      by_cases take : PEJ3SignedCompare.le best row = true <;>
        simp [stepCost, take, Cost.totalMoves] <;> omega
    simp only [restCost, Cost.totalMoves, Cost.plus, List.length_cons, Nat.add_mul, Nat.one_mul]
      at moves here ⊢
    exact ⟨by omega, by omega⟩

/-- Every comparison reads one cell per head beyond the old logical count.
The total move bound includes origin entry, rewinds, copying, and reloads. -/
theorem run_cost {n : Nat} (A : Fin (n+1) → SignedWord) (W : Nat)
    (hW : ∀ i, (A i).2.length ≤ W) (out : Result)
    (h : run n (startRows (List.ofFn A)) = some out) :
    out.cost.compareReadsPerHead = (first A).compareScans + n ∧
      out.cost.totalMoves ≤ 3*(W+3) + n*(9*(W+3)) ∧
      out.cost.candidateWrites ≤ W+3 + n*(W+2) := by
  obtain ⟨_, hrun⟩ := run_framed A
  rw [hrun] at h
  cases h
  have reads := restCost_reads (fun j : Fin n => A j.succ) (A 0) (List.finRange n)
  have hb := hW 0
  have htail (w : SignedWord) (hw : w ∈ (List.finRange n).map (fun j => A j.succ)) :
      w.2.length ≤ W := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact hW i.succ
  obtain ⟨moves, writes⟩ := restCost_bounds (A 0)
    ((List.finRange n).map (fun j => A j.succ)) W hb htail
  simp only [List.length_map, List.length_finRange, Cost.totalMoves] at moves writes
  refine ⟨?_, ?_, ?_⟩
  · simpa [framedCost, initialCost, Cost.plus, first] using reads
  · simp only [framedCost, initialCost, Cost.plus, Cost.totalMoves]
    omega
  · simp only [framedCost, initialCost, Cost.plus]
    omega

theorem run_load {n : Nat} (A : Fin (n+1) → SignedWord) (out : Result)
    (h : run n (startRows (List.ofFn A)) = some out) :
    PEJ3MaxTape.load out.candidate =
      some ((first A).best, out.candidate, 2*((first A).best.2.length+3)) := by
  obtain ⟨stale, hrun⟩ := run_framed A
  rw [hrun] at h
  cases h
  exact PEJ3MaxTape.load_frame (first A).best [] stale

-- A singleton needs no comparison or candidate overwrite.
#guard (run 0 (startRows [(true, [])])).map (fun out => (out.best, out.bestIndex, out.cost)) =
  some ((true, []), 0, ⟨2, 6, 0, 3⟩)

-- A shorter tied row replaces a padded candidate. The new stop precedes
-- the remaining old cells, and loading the candidate still returns this row.
private def shortened := run 2 (startRows
  [(false, [true, true, false, false]), (false, [true, true]), (true, [true])])

#guard shortened.map (fun out => (out.best, out.bestIndex, out.cost, out.source.right)) =
  some ((false, [true, true]), 1, ⟨19, 54, 10, 11⟩, [.endRows])
#guard shortened.map (fun out => out.candidate.right) =
  some [.origin, .sign false, .bit true, .bit true, .stop, .bit false, .stop]
#guard (shortened.bind (fun out => PEJ3MaxTape.load out.candidate)).map
    (fun (word, _, moves) => (word, moves)) = some ((false, [true, true]), 10)

-- A longer winner overwrites the old stop, extending the candidate tape.
#guard (run 1 (startRows [(false, []), (false, [false, false, false, true])])).map
    (fun out => (out.best, out.bestIndex, out.cost)) =
  some ((false, [false, false, false, true]), 1, ⟨18, 38, 6, 9⟩)
#guard (run 1 (startRows [(false, []), (true, [false, false])])).map
    (fun out => (out.best, out.bestIndex)) = some ((true, [false, false]), 1)
#guard (run 1 (startRows [(false, [])])).isNone

#print axioms run
#print axioms run_framed
#print axioms run_cost
#print axioms run_load

end CoconutDecember.PEJ3PhysicalFirstPass
