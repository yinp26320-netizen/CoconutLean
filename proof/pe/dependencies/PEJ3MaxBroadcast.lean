import PEJ3MaxAddress
import PEJ3TapeWrite

namespace CoconutDecember.PEJ3MaxBroadcast

open PEJ3ScoreBitInput (SignedWord)
open PEJ3ScoreBitMax (first)
open PEJ3MaxIndex (bestIndex)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreTapeReplay (startRows)
open PEJ3MaxAddress (readBest readBest_spec)

structure Initialization where
  cursor : Cursor
  writes : Nat
  rightMoves : Nat
  resetMoves : Nat
  deriving DecidableEq, Repr

/-- Write the origin and the complete signed frame onto an independent empty
tape. Each write moves right, then the maximum tape's rewind restores origin. -/
def initializeMax (word : SignedWord) : Option Initialization := do
  let (written, forwardMoves) :=
    PEJ3TapeWrite.writeCells (Cell.origin :: encodeWord word) ⟨[], []⟩
  let (cursor, resetMoves) ← PEJ3MaxTape.rewind written
  return ⟨cursor, forwardMoves, forwardMoves, resetMoves⟩

theorem initializeMax_spec (word : SignedWord) :
    let width := word.2.length + 3
    initializeMax word = some ⟨PEJ3MaxTape.initial word, width, width, width⟩ := by
  have reset := PEJ3MaxTape.rewind_frame (encodeWord word) [] []
    (PEJ3ScoreTape.origin_not_mem_encodeWord word)
  simp [initializeMax, PEJ3TapeWrite.writeCells_spec, reset, PEJ3MaxTape.initial, Nat.add_assoc]

structure Result where
  sourceAfterRead : Cursor
  maxCursor : Cursor
  word : SignedWord
  writes : Nat
  rightMoves : Nat
  resetMoves : Nat
  loadMoves : Nat
  deriving DecidableEq, Repr

/-- Feed the actual source read into the writer and then the second-pass
loader. The counters below are for the separate maximum tape. -/
def broadcast {n : Nat} (A : Fin (n+1) → SignedWord) (source : Cursor) : Option Result := do
  let selected ← readBest A source
  let prepared ← initializeMax selected.word
  let (word, restored, loadMoves) ← PEJ3MaxTape.load prepared.cursor
  return ⟨selected.afterRead, restored, word, prepared.writes, prepared.rightMoves,
    prepared.resetMoves, loadMoves⟩

/-- The shared maximum is the exact selected word. The loader returns to
origin, with the write, reset, and load costs accounted for independently. -/
theorem broadcast_spec {n : Nat} (A : Fin (n+1) → SignedWord) :
    let rows := (first A).raw
    let j := (bestIndex A).val
    let word := (first A).best
    let width := word.2.length + 3
    let after := ⟨(encodeWord word).reverse ++ (encodeRows (rows.take j)).reverse,
      encodeRows (rows.drop (j+1)) ++ [Cell.endRows]⟩
    broadcast A (startRows rows) =
      some ⟨after, PEJ3MaxTape.initial word, word, width, width, width, 2 * width⟩ := by
  simp [broadcast, readBest_spec, initializeMax_spec, PEJ3MaxTape.load_initial]

-- Even an empty negative magnitude writes origin, sign, and stop.
#guard initializeMax (true, []) =
  some ⟨⟨[], [.origin, .sign true, .stop]⟩, 3, 3, 3⟩

private def observed {n : Nat} (A : Fin (n+1) → SignedWord) :=
  (broadcast A (startRows (first A).raw)).map fun result =>
    (result.word, result.maxCursor, result.writes, result.rightMoves, result.resetMoves,
      result.loadMoves)

-- Tied positive zero and padded negative zero select and preserve the latter.
#guard observed (n := 2) (fun i => if i.val = 0 then (false, [])
    else if i.val = 1 then (true, [false, false]) else (true, [true])) =
  some ((true, [false, false]),
    ⟨[], [.origin, .sign true, .bit false, .bit false, .stop]⟩, 5, 5, 5, 10)

-- A strictly smaller last row leaves the differently padded interior maximum.
#guard observed (n := 2) (fun i => if i.val = 0 then (false, [true])
    else if i.val = 1 then (false, [true, false, false]) else (false, [])) =
  some ((false, [true, false, false]),
    ⟨[], [.origin, .sign false, .bit true, .bit false, .bit false, .stop]⟩, 6, 6, 6, 12)

-- A missing source frame propagates the read failure.
#guard (broadcast (n := 0) (fun _ => (false, [])) (startRows [])).isNone

#print axioms initializeMax
#print axioms initializeMax_spec
#print axioms broadcast
#print axioms broadcast_spec

end CoconutDecember.PEJ3MaxBroadcast
