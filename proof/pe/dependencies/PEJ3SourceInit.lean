import PEJ3ScoreTape

/-! Appendix J.3 uses the stored scores again after finding their maximum.
The initial row source uses the existing signed frames followed by `endRows`.
A prefix may stop between any two rows, including before the first row or
at the terminator. The counter below measures only moves of the source head. -/

namespace CoconutDecember.PEJ3SourceInit

open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows encodeRows_cons encodeRows_length
  readWord readWord_frame)

/-- Splitting the initialized tape at the sum of the preceding frame widths
leaves the first cell of the next frame, or the terminator for an empty suffix. -/
theorem sourceLayout_eq (frontRows restRows : List (Bool × List Bool)) :
    let cells := encodeRows (frontRows ++ restRows) ++ [Cell.endRows]
    let offset := (frontRows.map fun word => word.2.length + 2).sum
    (cells.take offset, cells.drop offset) =
      (encodeRows frontRows, encodeRows restRows ++ [Cell.endRows]) := by
  dsimp only
  rw [← encodeRows_length frontRows]
  simp [PEJ3ScoreTape.encodeRows, List.append_assoc]

/-- Read a specified number of frames using the original score reader.
Trying to read past `endRows` propagates the reader's failure. -/
def readSourcePrefix : Nat → Cursor → Option (List (Bool × List Bool) × Cursor × Nat)
  | 0, source => some ([], source, 0)
  | count + 1, source => do
    let (word, next, moves) ← readWord source
    let (words, finalCursor, remainingMoves) ← readSourcePrefix count next
    return (word :: words, finalCursor, moves + remainingMoves)

/-- Reading any prefix preserves the exact signed words, leaves the suffix
and terminator in place, and moves over one sign, every magnitude bit, and
one stop per consumed row. Taking `past = []` gives the initial row cursor. -/
theorem readSourcePrefix_initialized (frontRows restRows : List (Bool × List Bool))
    (past : List Cell) :
    readSourcePrefix frontRows.length ⟨past, encodeRows (frontRows ++ restRows) ++ [Cell.endRows]⟩ =
      some (frontRows, ⟨(encodeRows frontRows).reverse ++ past, encodeRows restRows ++ [Cell.endRows]⟩,
        (frontRows.map fun word => word.2.length + 2).sum) := by
  induction frontRows generalizing past with
  | nil => rfl
  | cons word words ih =>
    simp only [List.length_cons, List.cons_append, encodeRows_cons, List.append_assoc,
      readSourcePrefix, readWord_frame, List.reverse_append, List.map_cons, List.sum_cons]
    simp [ih]

#print axioms sourceLayout_eq
#print axioms readSourcePrefix_initialized

-- No rows: zero reads leave the head on the terminator; one read fails.
#guard readSourcePrefix 0 ⟨[], [.endRows]⟩ = some ([], ⟨[], [.endRows]⟩, 0)
#guard (readSourcePrefix 1 ⟨[], [.endRows]⟩).isNone

-- Padded negative zero followed by an empty negative magnitude and a positive one.
-- The expected cells and counts are literal, including the unread sign cell.
private def sample : Cursor :=
  ⟨[.origin], encodeRows [(true, [false, false]), (true, []), (false, [true])] ++ [.endRows]⟩

#guard readSourcePrefix 2 sample =
  some ([(true, [false, false]), (true, [])],
    ⟨[.stop, .sign true, .stop, .bit false, .bit false, .sign true, .origin],
     [.sign false, .bit true, .stop, .endRows]⟩, 6)
#guard readSourcePrefix 3 sample =
  some ([(true, [false, false]), (true, []), (false, [true])],
    ⟨[.stop, .bit true, .sign false, .stop, .sign true, .stop, .bit false,
       .bit false, .sign true, .origin], [.endRows]⟩, 9)
#guard (readSourcePrefix 4 sample).isNone

end CoconutDecember.PEJ3SourceInit
