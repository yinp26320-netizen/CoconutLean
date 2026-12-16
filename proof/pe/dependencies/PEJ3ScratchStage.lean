import PEJ3FrameCopy
import PEJ3MaxTape

/-! Stage a framed word on a reusable scratch tape. Its origin and the
left prefix stay fixed. A newly written stop cell delimits the frame
when the previous scratch contents extended farther to the right. -/
namespace CoconutDecember.PEJ3ScratchStage

open PEJ3ScoreTape (Cell Cursor encodeWord encodeWord_length origin_not_mem_encodeWord)
open PEJ3FrameCopy (copyFrame copyFrame_spec copyFrame_consumes)
open PEJ3MaxTape (rewind rewind_frame load load_frame)

/-- Move one cell to the right when the head is on its origin marker. -/
def advanceOrigin (cursor : Cursor) : Option Cursor :=
  match cursor.right with
  | .origin :: rest => some ⟨.origin :: cursor.left, rest⟩
  | _ => none

theorem advanceOrigin_at (past rest : List Cell) :
    advanceOrigin ⟨past, .origin :: rest⟩ = some ⟨.origin :: past, rest⟩ := rfl

/-- Copy one frame, rewind the work head, then load the frame and restore
the work head to its origin again. The two counts charge source copy
advances and work head moves respectively. -/
def stage (src work : Cursor) : Option (Cursor × Cursor × (Bool × List Bool) × ℕ × ℕ) := do
  let start ← advanceOrigin work
  let (next, written, copied) ← copyFrame src start
  let (ready, back) ← rewind written
  let (word, restored, readMoves) ← load ready
  pure (next, restored, word, copied, 1 + copied + back + readMoves)

theorem stage_spec (word : Bool × List Bool) (past rest oldPast oldRest : List Cell) :
    stage ⟨past, encodeWord word ++ rest⟩ ⟨oldPast, .origin :: oldRest⟩ =
      some (⟨(encodeWord word).reverse ++ past, rest⟩,
        ⟨oldPast, .origin :: (encodeWord word ++ oldRest.drop (word.2.length+2))⟩,
        word, word.2.length+2, 4*(word.2.length+3)) := by
  have hrewind := rewind_frame (encodeWord word) oldPast
    (oldRest.drop (word.2.length+2)) (origin_not_mem_encodeWord word)
  simp [stage, advanceOrigin_at, copyFrame_spec, hrewind, load_frame]
  omega

theorem stage_consumes {src work next restored : Cursor} {word : Bool × List Bool}
    {copied moves : ℕ} (h : stage src work = some (next, restored, word, copied, moves)) :
    next.right.length + copied = src.right.length ∧ 0 < copied := by
  cases hstart : advanceOrigin work with
  | none => simp [stage, hstart] at h
  | some start =>
    cases hcopy : copyFrame src start with
    | none => simp [stage, hstart, hcopy] at h
    | some result =>
      obtain ⟨after, written, copied'⟩ := result
      cases hback : rewind written with
      | none => simp [stage, hstart, hcopy, hback] at h
      | some result =>
        obtain ⟨ready, back⟩ := result
        cases hload : load ready with
        | none => simp [stage, hstart, hcopy, hback, hload] at h
        | some result =>
          obtain ⟨readWord, readyAgain, loadMoves⟩ := result
          simp [stage, hstart, hcopy, hback, hload] at h
          obtain ⟨rfl, _, _, rfl, _⟩ := h
          exact copyFrame_consumes hcopy

theorem stage_decreases {src work next restored : Cursor} {word : Bool × List Bool}
    {copied moves : ℕ} (h : stage src work = some (next, restored, word, copied, moves)) :
    next.right.length < src.right.length := by
  obtain ⟨hlen, hpos⟩ := stage_consumes h
  omega

#print axioms advanceOrigin_at
#print axioms stage_spec
#print axioms stage_consumes
#print axioms stage_decreases

end CoconutDecember.PEJ3ScratchStage
