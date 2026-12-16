import PEJ3ScoreTape

/-! The shared maximum is stored after an origin marker. A load reads
one framed word to the right, then returns each consumed cell by
adjacent left moves until the origin is encountered. -/
namespace CoconutDecember.PEJ3MaxTape

open PEJ3ScoreTape (Cell Cursor encodeWord encodeWord_length readWord readWord_frame
  origin_not_mem_encodeWord)

private def rewindFrom : List Cell → List Cell → Option (Cursor × ℕ)
  | left, .origin :: right => some (⟨left, .origin :: right⟩, 0)
  | [], _ => none
  | cell :: rest, right =>
    (rewindFrom rest (cell :: right)).map fun (cursor, moves) => (cursor, moves+1)

/-- First move left off the unconsumed suffix. Thereafter test the
current cell and stop on the origin. Each left move places the previous
cell at the head of the right list, where the marker test can read it. -/
def rewind (cursor : Cursor) : Option (Cursor × ℕ) :=
  match cursor with
  | ⟨[], _⟩ => none
  | ⟨cell :: rest, right⟩ =>
    (rewindFrom rest (cell :: right)).map fun (restored, moves) => (restored, moves+1)

private theorem rewindFrom_step (previous current : Cell) (past rest : List Cell)
    (h : current ≠ .origin) :
    rewindFrom (previous :: past) (current :: rest) =
      (rewindFrom past (previous :: current :: rest)).map
        (fun (restored, moves) => (restored, moves+1)) := by
  cases current <;> simp_all [rewindFrom]

private theorem rewindFrom_prefix (cells past rest : List Cell) (current : Cell)
    (h : Cell.origin ∉ cells) (hc : current ≠ .origin) :
    rewindFrom (cells ++ .origin :: past) (current :: rest) =
      some (⟨past, .origin :: (cells.reverse ++ current :: rest)⟩, cells.length+1) := by
  induction cells generalizing rest current with
  | nil =>
    simp only [List.nil_append, rewindFrom_step _ _ _ _ hc, rewindFrom, Option.map_some,
      List.reverse_nil, List.length_nil]
  | cons cell tail ih =>
    have hcell : cell ≠ .origin := by
      intro he
      apply h
      simp [he]
    have ht : Cell.origin ∉ tail := fun hm => h (List.mem_cons_of_mem _ hm)
    simp only [List.cons_append, rewindFrom_step _ _ _ _ hc, ih (current :: rest) cell ht hcell,
      Option.map_some, List.reverse_cons, List.append_assoc, List.nil_append,
      List.length_cons]

private theorem rewind_prefix (cells past rest : List Cell) (h : Cell.origin ∉ cells) :
    rewind ⟨cells ++ .origin :: past, rest⟩ =
      some (⟨past, .origin :: (cells.reverse ++ rest)⟩, cells.length+1) := by
  cases cells with
  | nil =>
    simp only [List.nil_append, rewind, rewindFrom, Option.map_some, List.reverse_nil,
      List.length_nil]
  | cons cell tail =>
    have hc : cell ≠ .origin := by
      intro he
      apply h
      simp [he]
    have ht : Cell.origin ∉ tail := fun hm => h (List.mem_cons_of_mem _ hm)
    simp only [List.cons_append, rewind, rewindFrom_prefix tail past rest cell ht hc,
      Option.map_some, List.reverse_cons, List.append_assoc, List.nil_append,
      List.length_cons]

theorem rewind_frame (cells past rest : List Cell) (h : Cell.origin ∉ cells) :
    rewind ⟨cells.reverse ++ .origin :: past, rest⟩ =
      some (⟨past, .origin :: (cells ++ rest)⟩, cells.length+1) := by
  have hrev : Cell.origin ∉ cells.reverse := by simpa using h
  simpa only [List.reverse_reverse, List.length_reverse] using
    rewind_prefix cells.reverse past rest hrev

def initial (word : Bool × List Bool) : Cursor :=
  ⟨[], .origin :: encodeWord word⟩

/-- On success the result includes the loaded word, restored cursor, and
the sum of the right and left moves. The marker is inspected in place. -/
def load (cursor : Cursor) : Option ((Bool × List Bool) × Cursor × ℕ) :=
  match cursor.right with
  | .origin :: rest =>
    match readWord ⟨.origin :: cursor.left, rest⟩ with
    | none => none
    | some (word, consumed, rightMoves) =>
      match rewind consumed with
      | none => none
      | some (restored, leftMoves) => some (word, restored, rightMoves + 1 + leftMoves)
  | _ => none

theorem load_frame (word : Bool × List Bool) (past rest : List Cell) :
    load ⟨past, .origin :: (encodeWord word ++ rest)⟩ =
      some (word, ⟨past, .origin :: (encodeWord word ++ rest)⟩, 2*(word.2.length+3)) := by
  simp only [load, readWord_frame, rewind_frame _ _ _ (origin_not_mem_encodeWord word),
    encodeWord_length, Nat.two_mul]

theorem load_initial (word : Bool × List Bool) :
    load (initial word) = some (word, initial word, 2*(word.2.length+3)) := by
  simpa only [initial, List.append_nil] using load_frame word [] []

#print axioms rewind_frame
#print axioms load_frame
#print axioms load_initial

end CoconutDecember.PEJ3MaxTape
