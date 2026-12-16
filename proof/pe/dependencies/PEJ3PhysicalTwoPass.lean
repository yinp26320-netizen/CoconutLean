import PEJ3PhysicalFirstPass
import PEJ3KVInputTape
import PEJ3PhysicalDiff

/-! Appendix J.3 on an inclusive sequence of encoded scores. Execute both
passes on the same source tape and keep the actual winning candidate tape
from the first pass. Scores supplied by the KV encoder already have a
common denominator and are stored as sign/bit/stop frames. -/
namespace CoconutDecember.PEJ3PhysicalTwoPass

open I10
open PEJ3ScoreTape (Cell Cursor encodeRows encodeWord)
open PEJ3ScoreTapeReplay (startRows)
open PEJ3ScoreBitInput (SignedWord decodeSigned)
open PEJ3SourceLayoutCost (Initialization rewindToFront rewindToFront_spec)

structure Result where
  selection : PEJ3PhysicalFirstPass.Result
  sourceRewindMoves : Nat
  difference : PEJ3PhysicalDiff.Result
  deriving DecidableEq, Repr

/-- The first pass leaves the candidate at its origin. Rewind the consumed
source, then pass both actual cursors to the signed-difference routine. -/
def run (n : Nat) (source : Cursor) : Option Result := do
  let selection ← PEJ3PhysicalFirstPass.run n source
  let (sourceAgain, back) := rewindToFront selection.source
  let difference ← PEJ3PhysicalDiff.fromCursors (n+1) sourceAgain selection.candidate
  return ⟨selection, back, difference⟩

/-- Read the physical output for observation. The two-pass program itself
finishes with its output head just after the terminal cell. -/
def readOutput (out : Result) : Option (List Int × Cursor × Nat) :=
  PEJ3OutputWeights.readRows decodeSigned (rewindToFront out.difference.output).1

def fromKV {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) :
    Option ((Nat × Initialization) × Result) := do
  let loaded := PEJ3KVInputTape.fromKV q scale stored birth
  let result ← run n loaded.2.cursor
  return (loaded, result)

/-- Both passes terminate on the original source sentinel. The second
pass preserves the entire maximum tape including any stale suffix behind
the winning stop, and writes an independent stream of shifted frames. -/
theorem run_framed {n : Nat} (A : Fin (n+1) → SignedWord) :
    let rows := List.ofFn A
    let best := (PEJ3ScoreBitMax.first A).best
    let cells := encodeRows rows
    let shifted := PEJ3PhysicalDiff.shiftedWords rows best
    let sourceEnd : Cursor := ⟨cells.reverse, [.endRows]⟩
    ∃ stale rowScratch maxScratch,
      let candidate : Cursor := ⟨[], .origin :: (encodeWord best ++ stale)⟩
      run n (startRows rows) = some
        ⟨⟨best, (PEJ3MaxIndex.bestIndex A).val, sourceEnd, candidate,
            PEJ3PhysicalFirstPass.framedCost A⟩, cells.length,
          ⟨sourceEnd, candidate, ⟨[], rowScratch⟩, ⟨[], maxScratch⟩,
            ⟨(encodeRows shifted ++ [Cell.endRows]).reverse, []⟩,
            PEJ3PhysicalDiff.scanMoves rows best⟩⟩ := by
  obtain ⟨stale, hfirst⟩ := PEJ3PhysicalFirstPass.run_framed A
  let rows := List.ofFn A
  let best := (PEJ3ScoreBitMax.first A).best
  obtain ⟨rowScratch, maxScratch, hsecond⟩ :=
    PEJ3PhysicalDiff.scan_framed rows best [] [] stale [] [] []
  have hlen : rows.length = n+1 := List.length_ofFn
  rw [hlen] at hsecond
  dsimp only [rows, best] at hsecond
  simp only [List.append_nil] at hsecond
  use stale, rowScratch, maxScratch
  simp only [run, hfirst, bind, Option.bind, rewindToFront_spec, List.reverse_reverse,
    List.length_reverse, PEJ3PhysicalDiff.fromCursors, PEJ3ScoreWorkTape.startOutput, hsecond]
  rfl

/-- Observe the integers on the actual shifted tape in source order. -/
theorem run_output_decodes {n : Nat} (A : Fin (n+1) → SignedWord) (out : Result)
    (h : run n (startRows (List.ofFn A)) = some out) :
    (readOutput out).map Prod.fst =
      some ((PEJ3ScoreBitMax.run A).shifted.map decodeSigned) := by
  obtain ⟨_, _, _, framed⟩ := run_framed A
  rw [framed] at h
  cases h
  rw [readOutput, PEJ3OutputWeights.rewindOutput_spec, PEJ3OutputWeights.readRows_framed]
  change some ((PEJ3PhysicalDiff.shiftedWords (List.ofFn A)
    (PEJ3ScoreBitMax.first A).best).map decodeSigned) = _
  rw [PEJ3PhysicalDiff.scan_agrees]
  simp only [PEJ3ScoreBitMax.run, (PEJ3ScoreBitMax.first_values A).1]

theorem fromKV_uses_source {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) :
    let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
    ∃ out, fromKV q scale stored birth =
      some (PEJ3KVInputTape.fromKV q scale stored birth, out) ∧
      run n (startRows (List.ofFn A)) = some out := by
  dsimp only
  obtain ⟨_, _, _, framed⟩ :=
    run_framed (PEJ3EncodedRawScores.fromKVRawWord q scale stored birth)
  refine ⟨_, ?_, framed⟩
  simp only [fromKV, PEJ3KVInputTape.fromKV_spec, PEJ3EncodedRawScores.fromKVRawWords,
    framed, bind, Option.bind]
  rfl

/-- Dividing the integers read from the shifted tape by the actual common
denominator recovers the reference rational shifts of every inclusive row. -/
theorem fromKV_shifted_ratios {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat)
    (hgrid : ∀ j, PEJ3ScoreBits.OnKVGrid (birth j) (stored j)) :
    let D := (PEJ3ScoreInput.scoreGrid q scale stored birth).denominator
    ∃ out, fromKV q scale stored birth =
      some (PEJ3KVInputTape.fromKV q scale stored birth, out) ∧
      ((readOutput out).map Prod.fst).map (List.map (fun z : Int => (z : ℚ)/D)) =
        some (List.ofFn (shiftScores (fun j => scale * J3.rationalDot q (stored j).key))) := by
  obtain ⟨out, hrun, hsource⟩ := fromKV_uses_source q scale stored birth
  refine ⟨out, hrun, ?_⟩
  rw [run_output_decodes _ _ hsource, Option.map_some, List.map_map]
  exact congrArg some (PEJ3ScoreBitMax.fromKV_shifted_ratios q scale stored birth hgrid)

/-- Sum the two first-pass heads, the complete source rewind, then all five
second-pass heads. Output inspection in `readOutput` has its own cost. -/
def Result.totalMoves (out : Result) : Nat :=
  out.selection.cost.totalMoves + out.sourceRewindMoves + out.difference.moves.total

structure Traffic where
  reads : Nat
  writes : Nat
  deriving DecidableEq, Repr

/-- Charge the existing arithmetic primitives' cell-access model.
The four dispatch reads cover entering origin, inspecting the signs,
and crossing the source stop. Rewinding the maximum inspects one cell
per left move. The opposite-sign loop inspects both current cells per
column, including a parked short stop and the final pair of stops. -/
private def rowTraffic (row best : SignedWord) : Traffic :=
  let overhead := best.2.length + 2 + 4
  if row.1 = best.1 then
    let counts := PEJ3SignedUnderflow.framedResult row.2 best.2
      (PEJ3PhysicalDiff.rowWord row best) [] [] [] [] [] [] [] []
    ⟨overhead + counts.leftSource.reads + counts.rightSource.reads +
        counts.leftWork.reads + counts.rightWork.reads + counts.destination.reads,
      counts.leftWork.writes + counts.rightWork.writes + counts.destination.writes⟩
  else
    ⟨overhead + 2*(max row.2.length best.2.length+2),
      (encodeWord (PEJ3PhysicalDiff.rowWord row best)).length⟩

/-- Sum access charges for the second pass, including the final check and
write of endRows. These charges supplement the returned movement counters. -/
def secondTraffic (rows : List SignedWord) (best : SignedWord) : Traffic :=
  rows.foldr (fun row tail =>
    let current := rowTraffic row best
    ⟨current.reads + tail.reads, current.writes + tail.writes⟩) ⟨1, 1⟩

/-- Add the exact first-pass comparison reads, and conservatively charge
one read per first-pass move for other operations, plus the endRows check.
Source rewind tests the left boundary and preserves the cells. -/
def tapeTraffic (rows : List SignedWord) (out : Result) : Traffic :=
  let second := secondTraffic rows out.selection.best
  ⟨out.selection.cost.totalMoves + 2*out.selection.cost.compareReadsPerHead + 1 +
      second.reads, out.selection.cost.candidateWrites + second.writes⟩

private theorem rowTraffic_bounds (row best : SignedWord) :
    (rowTraffic row best).reads ≤ 2*(PEJ3PhysicalDiff.rowMoves row best).total + 8 ∧
      (rowTraffic row best).writes ≤ (PEJ3PhysicalDiff.rowMoves row best).total := by
  have maxWidth := Nat.max_le.mpr
    (show row.2.length ≤ row.2.length+best.2.length ∧
        best.2.length ≤ row.2.length+best.2.length from ⟨by omega, by omega⟩)
  by_cases same : row.1 = best.1
  · by_cases retry : (PEJ3PhysicalDiff.rowWord row best).1 = true <;>
      simp [rowTraffic, PEJ3SignedUnderflow.framedResult, PEJ3PhysicalDiff.rowMoves,
        PEJ3PhysicalDiff.Moves.total, same, retry] <;> omega
  · simp [rowTraffic, PEJ3PhysicalDiff.rowMoves, PEJ3PhysicalDiff.Moves.total, same]
    omega

private theorem secondTraffic_bounds (rows : List SignedWord) (best : SignedWord) :
    (secondTraffic rows best).reads ≤
        2*(PEJ3PhysicalDiff.scanMoves rows best).total + 8*rows.length + 1 ∧
      (secondTraffic rows best).writes ≤ (PEJ3PhysicalDiff.scanMoves rows best).total := by
  induction rows with
  | nil => simp [secondTraffic, PEJ3PhysicalDiff.scanMoves, PEJ3PhysicalDiff.Moves.total]
  | cons row rest ih =>
    obtain ⟨reads, writes⟩ := rowTraffic_bounds row best
    obtain ⟨tailReads, tailWrites⟩ := ih
    change (rowTraffic row best).reads + (secondTraffic rest best).reads ≤
        2*((PEJ3PhysicalDiff.rowMoves row best).then
          (PEJ3PhysicalDiff.scanMoves rest best)).total + 8*(rest.length+1) + 1 ∧
      (rowTraffic row best).writes + (secondTraffic rest best).writes ≤
        ((PEJ3PhysicalDiff.rowMoves row best).then
          (PEJ3PhysicalDiff.scanMoves rest best)).total
    rw [PEJ3PhysicalDiff.Moves.total_then]
    exact ⟨by omega, Nat.add_le_add writes tailWrites⟩

private theorem sourceLength_le (rows : List SignedWord) (W : Nat)
    (hrows : ∀ row ∈ rows, row.2.length ≤ W) :
    (encodeRows rows).length ≤ rows.length*(W+2) := by
  rw [PEJ3ScoreTape.encodeRows_length]
  calc
    _ ≤ (rows.map fun _ => W+2).sum := by
      apply List.sum_le_sum
      intro row hr
      exact Nat.add_le_add_right (hrows row hr) 2
    _ = _ := by simp

/-- Count the actual rewind and all head movements. The tape traffic is
bounded in the declared cell model, using the separate comparison meter. -/
theorem run_cost {n : Nat} (A : Fin (n+1) → SignedWord) (W : Nat)
    (hW : ∀ j, (A j).2.length ≤ W) (out : Result)
    (h : run n (startRows (List.ofFn A)) = some out) :
    let rows := List.ofFn A
    let c := out.selection.cost
    let m := out.difference.moves
    out.sourceRewindMoves = (encodeRows rows).length ∧
      m = PEJ3PhysicalDiff.scanMoves rows (PEJ3ScoreBitMax.first A).best ∧
      c.compareReadsPerHead = (PEJ3ScoreBitMax.first A).compareScans+n ∧
      out.totalMoves ≤
        3*(W+3) + 9*n*(W+3) + (n+1)*(W+2) + ((n+1)*(18*W+14)+1) ∧
      (tapeTraffic rows out).reads ≤ c.totalMoves + 2*c.compareReadsPerHead +
        2*m.total + 8*(n+1) + 2 ∧
      (tapeTraffic rows out).writes ≤ c.candidateWrites + m.total := by
  obtain ⟨_, _, _, framed⟩ := run_framed A
  rw [framed] at h
  cases h
  let rows := List.ofFn A
  let best := (PEJ3ScoreBitMax.first A).best
  have hrows (row : SignedWord) (hr : row ∈ rows) : row.2.length ≤ W := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact hW i
  have hbest : best.2.length ≤ W := by
    rw [show best = A (PEJ3MaxIndex.bestIndex A) from (PEJ3MaxIndex.bestIndex_spec A).1]
    exact hW _
  have hlen := sourceLength_le rows W hrows
  have hsecond := PEJ3PhysicalDiff.scanMoves_total_le rows best W hrows hbest
  obtain ⟨_, hfirst⟩ := PEJ3PhysicalFirstPass.run_framed A
  obtain ⟨hreads, hmoves, _⟩ := PEJ3PhysicalFirstPass.run_cost A W hW _ hfirst
  obtain ⟨reads, writes⟩ := secondTraffic_bounds rows best
  simp only [rows, List.length_ofFn] at hlen hsecond reads
  refine ⟨rfl, rfl, hreads, ?_, ?_, ?_⟩
  · simp only [Result.totalMoves]
    calc
      _ ≤ (3*(W+3) + n*(9*(W+3))) + (n+1)*(W+2) + ((n+1)*(18*W+14)+1) :=
        Nat.add_le_add (Nat.add_le_add hmoves hlen) hsecond
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm n 9]
  · simp only [tapeTraffic]
    calc
      _ ≤ _ + (2*(PEJ3PhysicalDiff.scanMoves rows best).total + 8*(n+1) + 1) :=
        Nat.add_le_add_left reads _
      _ = _ := by
        have reorder (base moves count : Nat) :
            base + 1 + (2*moves + 8*count + 1) = base + 2*moves + 8*count + 2 := by omega
        exact reorder _ _ _
  · simpa only [tapeTraffic] using
      Nat.add_le_add_left writes (PEJ3PhysicalFirstPass.framedCost A).candidateWrites

/-- The input tape writer's actual initialisation costs and the combined
passes. Building the common-denominator integers and encoding their
magnitude words precede this accounting. The encoder exposes the separate
negative-carry count in the first component of `loaded`. -/
theorem fromKV_cost {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) (W : Nat)
    (hW : ∀ j, (PEJ3EncodedRawScores.fromKVRawWord q scale stored birth j).2.length ≤ W) :
    let loaded := PEJ3KVInputTape.fromKV q scale stored birth
    let rows := PEJ3EncodedRawScores.fromKVRawWords q scale stored birth
    let L := (encodeRows rows).length
    ∃ out, fromKV q scale stored birth = some (loaded, out) ∧
      loaded.2.writes = L+1 ∧ loaded.2.rightMoves = L+1 ∧ loaded.2.leftMoves = L+1 ∧
      loaded.2.leftMoves + loaded.2.rightMoves + out.totalMoves ≤
        2*(L+1) + (3*(W+3) + 9*n*(W+3) + (n+1)*(W+2) + ((n+1)*(18*W+14)+1)) ∧
      loaded.2.leftMoves + (tapeTraffic rows out).reads ≤ L+1 +
        (out.selection.cost.totalMoves + 2*out.selection.cost.compareReadsPerHead +
          2*out.difference.moves.total + 8*(n+1) + 2) ∧
      loaded.2.writes + (tapeTraffic rows out).writes ≤
        L+1 + out.selection.cost.candidateWrites + out.difference.moves.total := by
  obtain ⟨out, hrun, hsource⟩ := fromKV_uses_source q scale stored birth
  obtain ⟨_, _, _, moves, reads, writes⟩ := run_cost _ W hW out hsource
  refine ⟨out, hrun, ?_⟩
  let loaded := PEJ3KVInputTape.fromKV q scale stored birth
  let rows := PEJ3EncodedRawScores.fromKVRawWords q scale stored birth
  let L := (encodeRows rows).length
  have counters : loaded.2.writes = L+1 ∧ loaded.2.rightMoves = L+1 ∧
      loaded.2.leftMoves = L+1 := by
    simp [loaded, L, rows, PEJ3KVInputTape.fromKV_spec, PEJ3ScoreTape.encodeRows_length]
  obtain ⟨writeCount, forward, back⟩ := counters
  refine ⟨writeCount, forward, back, ?_, ?_, ?_⟩
  · rw [forward, back]
    simpa only [Nat.two_mul] using Nat.add_le_add_left moves ((L+1)+(L+1))
  · rw [back]
    exact Nat.add_le_add_left reads (L+1)
  · rw [writeCount]
    simpa only [L, rows, PEJ3EncodedRawScores.fromKVRawWords, Nat.add_assoc] using
      Nat.add_le_add_left writes (L+1)

-- The last row ties the wider first row. Its new stop hides the old tail,
-- and the second pass leaves the full candidate tape untouched.
private def tied := run 2 (startRows
  [(false, [true, true, false, false]), (true, [false]), (false, [true, true])])

#guard tied.map (fun out => (out.selection.bestIndex, out.selection.best, out.sourceRewindMoves,
    out.difference.moves.rows, out.difference.moves.maximum)) =
  some (2, (false, [true, true]), 13, 13, 24)
#guard tied.map (fun out => (decide (out.selection.candidate = out.difference.maximum),
    out.difference.maximum.right)) =
  some (true, [.origin, .sign false, .bit true, .bit true, .stop, .bit false, .stop])
#guard (tied.bind readOutput).map Prod.fst = some [0, -3, 0]

-- The actual cache writer appends a positively scored current row with
-- a distinct birth precision. Its shifted entry is the last zero.
private def mixedCache : Fin 3 → KV 1 1 :=
  let first := writeCache 1 (Fin.elim0 : Fin 0 → KV 1 1) ⟨![-1/2], ![0]⟩
  let second := writeCache 2 first ⟨![0], ![0]⟩
  writeCache 3 second ⟨![1/2], ![0]⟩

private def mixedBirth : Fin 3 → Nat :=
  PEJ3BornWords.writeBirths 3 (PEJ3BornWords.writeBirths 2
    (PEJ3BornWords.writeBirths 1 (Fin.elim0 : Fin 0 → Nat)))

private def actualKV := fromKV ![1/3] (2/5) mixedCache mixedBirth

#guard actualKV.map (fun (input, out) =>
    (input.1, input.2.writes, out.selection.bestIndex, out.sourceRewindMoves)) =
  some (4, 15, 2, 14)
#guard (actualKV.bind fun result => readOutput result.2).map Prod.fst = some [-16, -8, 0]
#guard (run 0 (startRows [])).isNone

#print axioms run
#print axioms run_framed
#print axioms run_output_decodes
#print axioms fromKV_uses_source
#print axioms fromKV_shifted_ratios
#print axioms run_cost
#print axioms fromKV_cost

end CoconutDecember.PEJ3PhysicalTwoPass
