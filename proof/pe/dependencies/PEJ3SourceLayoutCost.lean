import PEJ3ScoreTapeReplay
import PEJ3TapeWrite
import PEJ3SourceInit

/-! Initialization of the PE row-source tape for Appendices J.3 and J.6.
A cursor stores the cells to its left in reverse order. -/

namespace CoconutDecember.PEJ3SourceLayoutCost

open PEJ3ScoreTape (Cell Cursor)

private def rewindCells : List Cell → List Cell → Cursor × Nat
  | [], right => (⟨[], right⟩, 0)
  | cell :: past, right =>
    let (front, moves) := rewindCells past (cell :: right)
    (front, moves + 1)

/-- Move left one cell at a time until the left edge of the finite tape.
The contents of each cell, including a terminator or an origin, are preserved. -/
def rewindToFront (cursor : Cursor) : Cursor × Nat :=
  rewindCells cursor.left cursor.right

/-- Rewinding preserves the physical tape and counts exactly one move
for each cell initially to the left of the head. -/
theorem rewindToFront_spec (past right : List Cell) :
    rewindToFront ⟨past, right⟩ = (⟨[], past.reverse ++ right⟩, past.length) := by
  unfold rewindToFront
  induction past generalizing right with
  | nil => rfl
  | cons cell past ih =>
    simp [rewindCells, ih, List.append_assoc]

#print axioms rewindToFront_spec

#guard rewindToFront ⟨[], [.endRows]⟩ = (⟨[], [.endRows]⟩, 0)
#guard rewindToFront ⟨[.stop, .bit true, .sign false], [.endRows]⟩ =
  (⟨[], [.sign false, .bit true, .stop, .endRows]⟩, 3)

/-- Write each row in source order and then write the stream terminator.
Every call to `writeRight`, including the last one, writes once and moves right once. -/
private def writeRows : List (Bool × List Bool) → Cursor → Cursor × Nat
  | [], cursor => (PEJ3TapeWrite.writeRight .endRows cursor, 1)
  | word :: rest, cursor =>
    let (next, frameMoves) := PEJ3TapeWrite.writeCells (PEJ3ScoreTape.encodeWord word) cursor
    let (last, remainingMoves) := writeRows rest next
    (last, frameMoves + remainingMoves)

private theorem writeRows_blank (rows : List (Bool × List Bool)) (past : List Cell) :
    writeRows rows ⟨past, []⟩ =
      (⟨(PEJ3ScoreTape.encodeRows rows ++ [Cell.endRows]).reverse ++ past, []⟩,
        (PEJ3ScoreTape.encodeRows rows).length + 1) := by
  induction rows generalizing past with
  | nil => rfl
  | cons word rows ih =>
    simp [writeRows, PEJ3TapeWrite.writeCells_spec, ih, List.reverse_append,
      List.append_assoc, Nat.add_assoc]

structure Initialization where
  cursor : Cursor
  writes : Nat
  rightMoves : Nat
  leftMoves : Nat
  deriving DecidableEq, Repr

/-- Initialize an empty source tape from the supplied signed words.
The two forward counters charge the write and the accompanying right move
of the same tape instruction. The backward counter comes from the rewind. -/
def initializeSource (rows : List (Bool × List Bool)) : Initialization :=
  let (written, forwardMoves) := writeRows rows ⟨[], []⟩
  let (source, backwardMoves) := rewindToFront written
  ⟨source, forwardMoves, forwardMoves, backwardMoves⟩

/-- The final cursor is the existing J.3 entry cursor. Each frame costs
one sign, all magnitude bits and one stop. The stream terminator adds one. -/
theorem initializeSource_spec (rows : List (Bool × List Bool)) :
    let cells := (rows.map fun word => word.2.length + 2).sum + 1
    initializeSource rows = ⟨PEJ3ScoreTapeReplay.startRows rows, cells, cells, cells⟩ := by
  simp [initializeSource, writeRows_blank, rewindToFront_spec, PEJ3ScoreTapeReplay.startRows,
    PEJ3ScoreTape.encodeRows_length]

/-- Feed the physically initialized cursor directly into the existing prefix reader. -/
theorem initializeSource_readPrefix (frontRows restRows : List (Bool × List Bool)) :
    PEJ3SourceInit.readSourcePrefix frontRows.length (initializeSource (frontRows ++ restRows)).cursor =
      some (frontRows, ⟨(PEJ3ScoreTape.encodeRows frontRows).reverse,
        PEJ3ScoreTape.encodeRows restRows ++ [.endRows]⟩,
        (frontRows.map fun word => word.2.length + 2).sum) := by
  rw [initializeSource_spec]
  simpa only [PEJ3ScoreTapeReplay.startRows, List.append_nil] using
    PEJ3SourceInit.readSourcePrefix_initialized frontRows restRows []

#print axioms initializeSource_spec
#print axioms initializeSource_readPrefix

#guard initializeSource [] = ⟨⟨[], [.endRows]⟩, 1, 1, 1⟩
#guard initializeSource [(false, [])] =
  ⟨⟨[], [.sign false, .stop, .endRows]⟩, 3, 3, 3⟩
#guard initializeSource [(true, [false, false]), (false, [true])] =
  ⟨⟨[], [.sign true, .bit false, .bit false, .stop, .sign false, .bit true, .stop,
    .endRows]⟩, 8, 8, 8⟩

end CoconutDecember.PEJ3SourceLayoutCost
