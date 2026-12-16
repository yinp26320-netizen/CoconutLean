import PEJ3TapeWrite

/-! Copy a framed score with two adjacent heads moving in lockstep.
The source head recognizes its own boundary while the destination head
overwrites the current cell or writes into an implicit blank. -/
namespace CoconutDecember.PEJ3FrameCopy

open PEJ3ScoreTape
open PEJ3TapeWrite (writeRight writeRight_spec)

private def copyMagnitude (past : List Cell) (dst : Cursor) :
    List Cell → Option (Cursor × Cursor × ℕ)
  | Cell.stop :: rest => some (⟨Cell.stop :: past, rest⟩, writeRight Cell.stop dst, 1)
  | Cell.bit b :: rest =>
    match copyMagnitude (Cell.bit b :: past) (writeRight (Cell.bit b) dst) rest with
    | none => none
    | some (source, target, moves) => some (source, target, moves + 1)
  | _ => none

/-- Copy a sign, the following magnitude bits, and one stop. The
counter charges one joint step for each copied cell. -/
def copyFrame (src dst : Cursor) : Option (Cursor × Cursor × ℕ) :=
  match src.right with
  | Cell.sign negative :: rest =>
    let sign := Cell.sign negative
    match copyMagnitude (sign :: src.left) (writeRight sign dst) rest with
    | none => none
    | some (source, target, moves) => some (source, target, moves + 1)
  | _ => none

private theorem copyMagnitude_spec (bits : List Bool) (past rest oldPast oldRest : List Cell) :
    copyMagnitude past ⟨oldPast, oldRest⟩ (bits.map Cell.bit ++ Cell.stop :: rest) =
      some (⟨Cell.stop :: ((bits.map Cell.bit).reverse ++ past), rest⟩,
        ⟨Cell.stop :: ((bits.map Cell.bit).reverse ++ oldPast), oldRest.drop (bits.length+1)⟩,
        bits.length+1) := by
  induction bits generalizing past oldPast oldRest with
  | nil =>
    change some (Cursor.mk (Cell.stop :: past) rest, writeRight Cell.stop ⟨oldPast, oldRest⟩, (1 : ℕ)) = _
    rw [writeRight_spec]
    rfl
  | cons b bits ih =>
    simp only [List.map_cons, List.cons_append, copyMagnitude, writeRight_spec, ih,
      List.reverse_cons, List.append_assoc, List.nil_append, List.length_cons,
      List.drop_drop, Nat.add_comm 1]

theorem copyFrame_spec (w : Bool × List Bool) (past rest oldPast oldRest : List Cell) :
    copyFrame ⟨past, encodeWord w ++ rest⟩ ⟨oldPast, oldRest⟩ =
      some (⟨(encodeWord w).reverse ++ past, rest⟩,
        ⟨(encodeWord w).reverse ++ oldPast, oldRest.drop (w.2.length+2)⟩, w.2.length+2) := by
  obtain ⟨negative, bits⟩ := w
  simp only [encodeWord, List.cons_append, List.append_assoc, copyFrame, writeRight_spec,
    copyMagnitude_spec, List.reverse_cons, List.reverse_append, List.drop_drop, Nat.add_comm 1]
  rfl

private theorem copyMagnitude_consumes {past right : List Cell} {dst src' dst' : Cursor}
    {moves : ℕ} (h : copyMagnitude past dst right = some (src', dst', moves)) :
    src'.right.length + moves = right.length := by
  induction right generalizing past dst src' dst' moves with
  | nil => simp [copyMagnitude] at h
  | cons cell tail ih =>
    cases cell with
    | origin => simp [copyMagnitude] at h
    | sign negative => simp [copyMagnitude] at h
    | bit b =>
      cases htail : copyMagnitude (Cell.bit b :: past) (writeRight (Cell.bit b) dst) tail with
      | none => simp [copyMagnitude, htail] at h
      | some result =>
        obtain ⟨source, target, count⟩ := result
        rw [copyMagnitude, htail] at h
        cases h
        have ht := ih htail
        simp only [List.length_cons]
        omega
    | stop =>
      simp only [copyMagnitude] at h
      cases h
      rfl
    | endRows => simp [copyMagnitude] at h

theorem copyFrame_consumes {src dst src' dst' : Cursor} {moves : ℕ}
    (h : copyFrame src dst = some (src', dst', moves)) :
    src'.right.length + moves = src.right.length ∧ 0 < moves := by
  obtain ⟨past, right⟩ := src
  cases right with
  | nil => simp [copyFrame] at h
  | cons cell tail =>
    cases cell with
    | origin => simp [copyFrame] at h
    | sign negative =>
      cases htail : copyMagnitude (Cell.sign negative :: past) (writeRight (Cell.sign negative) dst) tail with
      | none => simp [copyFrame, htail] at h
      | some result =>
        obtain ⟨source, target, count⟩ := result
        simp only [copyFrame, htail] at h
        cases h
        have ht := copyMagnitude_consumes htail
        simp only [List.length_cons]
        omega
    | bit b => simp [copyFrame] at h
    | stop => simp [copyFrame] at h
    | endRows => simp [copyFrame] at h

theorem copyFrame_decreases {src dst src' dst' : Cursor} {moves : ℕ}
    (h : copyFrame src dst = some (src', dst', moves)) :
    src'.right.length < src.right.length := by
  obtain ⟨hlen, hpos⟩ := copyFrame_consumes h
  omega

#print axioms copyFrame_spec
#print axioms copyFrame_consumes
#print axioms copyFrame_decreases

end CoconutDecember.PEJ3FrameCopy
