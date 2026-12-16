import PEJ3ScoreTape

/-! Adjacent writes on the score cursor. The head is at the first right
cell or at an implicit blank when the right list is empty. -/
namespace CoconutDecember.PEJ3TapeWrite

open PEJ3ScoreTape (Cell Cursor)

/-- Overwrite the current cell and move one cell to the right. At an
implicit blank the write extends the finite portion of the tape. -/
def writeRight (cell : Cell) (dst : Cursor) : Cursor :=
  ⟨cell :: dst.left, dst.right.tail⟩

/-- Write the supplied cells in order, charging one adjacent
write-and-move operation at each step. -/
def writeCells : List Cell → Cursor → Cursor × ℕ
  | [], dst => (dst, 0)
  | cell :: cells, dst =>
    let (out, moves) := writeCells cells (writeRight cell dst)
    (out, moves+1)

theorem writeRight_spec (cell : Cell) (past rest : List Cell) :
    writeRight cell ⟨past, rest⟩ = ⟨cell :: past, rest.drop 1⟩ := by
  simp only [writeRight, List.drop_one]

/-- The reverse written prefix is added to the existing left cells.
Only the first written positions of the old right list are removed. -/
theorem writeCells_spec (cells past rest : List Cell) :
    writeCells cells ⟨past, rest⟩ =
      (⟨cells.reverse ++ past, rest.drop cells.length⟩, cells.length) := by
  induction cells generalizing past rest with
  | nil => rfl
  | cons cell cells ih =>
    simp only [writeCells, writeRight_spec, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons, List.drop_drop, Nat.add_comm 1]

#print axioms writeRight_spec
#print axioms writeCells_spec

end CoconutDecember.PEJ3TapeWrite
