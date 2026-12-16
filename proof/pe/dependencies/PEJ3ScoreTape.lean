import Mathlib.Data.List.Basic

/-! A finite alphabet and a cursor for adjacent signed score frames.
The left stack is the consumed prefix in reverse order. A successful
read moves a sign, every magnitude bit, and a stop cell onto that stack. -/
namespace CoconutDecember.PEJ3ScoreTape

inductive Cell where
  | origin
  | sign (negative : Bool)
  | bit (b : Bool)
  | stop
  | endRows
  deriving DecidableEq, Repr

structure Cursor where
  left : List Cell
  right : List Cell
  deriving DecidableEq, Repr

def encodeWord (w : Bool × List Bool) : List Cell :=
  Cell.sign w.1 :: (w.2.map Cell.bit ++ [Cell.stop])

def encodeRows (rows : List (Bool × List Bool)) : List Cell :=
  rows.flatMap encodeWord

@[simp] theorem encodeRows_cons (w : Bool × List Bool) (rows : List (Bool × List Bool)) :
    encodeRows (w :: rows) = encodeWord w ++ encodeRows rows := rfl

@[simp] theorem encodeWord_length (w : Bool × List Bool) :
    (encodeWord w).length = w.2.length + 2 := by
  simp [encodeWord, Nat.add_assoc]

theorem encodeRows_length (rows : List (Bool × List Bool)) :
    (encodeRows rows).length = (rows.map fun w => w.2.length + 2).sum := by
  induction rows with
  | nil => rfl
  | cons w rest ih =>
    simp only [encodeRows_cons, List.length_append, encodeWord_length, ih,
      List.map_cons, List.sum_cons]

theorem origin_not_mem_encodeWord (w : Bool × List Bool) : Cell.origin ∉ encodeWord w := by
  simp [encodeWord]

theorem origin_not_mem_encodeRows (rows : List (Bool × List Bool)) :
    Cell.origin ∉ encodeRows rows := by
  induction rows with
  | nil => simp [encodeRows]
  | cons w rest ih =>
    simp only [encodeRows_cons, List.mem_append, not_or]
    exact ⟨origin_not_mem_encodeWord w, ih⟩

private def readMagnitude (past : List Cell) : List Cell → Option (List Bool × Cursor × ℕ)
  | Cell.stop :: rest => some ([], ⟨Cell.stop :: past, rest⟩, 1)
  | Cell.bit b :: rest =>
    match readMagnitude (Cell.bit b :: past) rest with
    | none => none
    | some (bits, cursor, moves) => some (b :: bits, cursor, moves + 1)
  | _ => none

/-- Consume one adjacent sign cell and the following framed magnitude.
Each recursive step moves the next cell from `right` to `left`. -/
def readWord (cursor : Cursor) : Option ((Bool × List Bool) × Cursor × ℕ) :=
  match cursor.right with
  | Cell.sign negative :: rest =>
    match readMagnitude (Cell.sign negative :: cursor.left) rest with
    | none => none
    | some (bits, after, moves) => some ((negative, bits), after, moves + 1)
  | _ => none

private theorem readMagnitude_frame (past rest : List Cell) (bits : List Bool) :
    readMagnitude past (bits.map Cell.bit ++ Cell.stop :: rest) =
      some (bits, ⟨Cell.stop :: ((bits.map Cell.bit).reverse ++ past), rest⟩, bits.length+1) := by
  induction bits generalizing past with
  | nil => rfl
  | cons b bits ih =>
    simp only [List.map_cons, List.cons_append, readMagnitude, ih, List.reverse_cons,
      List.append_assoc, List.nil_append, List.length_cons]

theorem readWord_frame (past rest : List Cell) (w : Bool × List Bool) :
    readWord ⟨past, encodeWord w ++ rest⟩ =
      some (w, ⟨(encodeWord w).reverse ++ past, rest⟩, w.2.length+2) := by
  obtain ⟨negative, bits⟩ := w
  simp only [encodeWord, List.cons_append, List.append_assoc,
    readWord, readMagnitude_frame, List.reverse_cons, List.reverse_append]
  rfl

private theorem readMagnitude_consumes {past right : List Cell} {bits : List Bool}
    {after : Cursor} {moves : ℕ} (h : readMagnitude past right = some (bits, after, moves)) :
    after.right.length + moves = right.length := by
  induction right generalizing past bits after moves with
  | nil => simp [readMagnitude] at h
  | cons cell tail ih =>
    cases cell with
    | origin => simp [readMagnitude] at h
    | sign negative => simp [readMagnitude] at h
    | bit b =>
      cases htail : readMagnitude (Cell.bit b :: past) tail with
      | none => simp [readMagnitude, htail] at h
      | some result =>
        obtain ⟨more, next, count⟩ := result
        rw [readMagnitude, htail] at h
        cases h
        have hnext := ih htail
        simp only [List.length_cons]
        omega
    | stop =>
      simp only [readMagnitude] at h
      cases h
      rfl
    | endRows => simp [readMagnitude] at h

theorem readWord_consumes {before after : Cursor} {w : Bool × List Bool} {moves : ℕ}
    (h : readWord before = some (w, after, moves)) :
    after.right.length + moves = before.right.length ∧ 0 < moves := by
  obtain ⟨past, right⟩ := before
  cases right with
  | nil => simp [readWord] at h
  | cons cell tail =>
    cases cell with
    | origin => simp [readWord] at h
    | sign negative =>
      cases htail : readMagnitude (Cell.sign negative :: past) tail with
      | none => simp [readWord, htail] at h
      | some result =>
        obtain ⟨bits, next, count⟩ := result
        simp only [readWord, htail] at h
        cases h
        have hnext := readMagnitude_consumes htail
        simp only [List.length_cons]
        omega
    | bit b => simp [readWord] at h
    | stop => simp [readWord] at h
    | endRows => simp [readWord] at h

theorem readWord_decreases {before after : Cursor} {w : Bool × List Bool} {moves : ℕ}
    (h : readWord before = some (w, after, moves)) :
    after.right.length < before.right.length := by
  obtain ⟨hlen, hpos⟩ := readWord_consumes h
  omega

#print axioms encodeRows_cons
#print axioms encodeWord_length
#print axioms encodeRows_length
#print axioms origin_not_mem_encodeWord
#print axioms origin_not_mem_encodeRows
#print axioms readWord_frame
#print axioms readWord_consumes
#print axioms readWord_decreases

end CoconutDecember.PEJ3ScoreTape
