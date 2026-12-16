import PEJ3MaxIndex
import PEJ3SourceInit
import PEJ3ScoreTapeReplay

namespace CoconutDecember.PEJ3MaxAddress

open PEJ3ScoreBitInput (SignedWord)
open PEJ3ScoreBitMax (first first_values)
open PEJ3MaxIndex (bestIndex bestIndex_spec)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows readWord)
open PEJ3ScoreTapeReplay (startRows)
open PEJ3SourceInit (readSourcePrefix readSourcePrefix_initialized)

structure ReadResult where
  atSign : Cursor
  afterRead : Cursor
  word : SignedWord
  seekMoves : Nat
  readMoves : Nat
  deriving DecidableEq, Repr

private def readAt (count : Nat) (source : Cursor) : Option ReadResult := do
  let (_, atSign, seekMoves) ← readSourcePrefix count source
  let (word, afterRead, readMoves) ← readWord atSign
  return ⟨atSign, afterRead, word, seekMoves, readMoves⟩

/-- Starting at the first frame, follow the source tape to the selected sign
and consume its frame. The two counters count only moves of this tape. -/
def readBest {n : Nat} (A : Fin (n+1) → SignedWord) (source : Cursor) : Option ReadResult :=
  readAt (bestIndex A).val source

private theorem readAt_frame (pre : List SignedWord) (w : SignedWord) (post : List SignedWord) :
    let left := (encodeRows pre).reverse
    let right := encodeRows post ++ [Cell.endRows]
    readAt pre.length (startRows (pre ++ w :: post)) =
      some ⟨⟨left, encodeWord w ++ right⟩, ⟨(encodeWord w).reverse ++ left, right⟩,
        w, (pre.map fun v => v.2.length + 2).sum, w.2.length + 2⟩ := by
  dsimp only
  simp [readAt, startRows, readSourcePrefix_initialized pre (w :: post) [],
    PEJ3ScoreTape.encodeRows_cons, List.append_assoc, PEJ3ScoreTape.readWord_frame]

/-- The seek stops on the sign cell of the last maximizing row. Its physical
offset excludes that row; the following read additionally consumes its sign,
magnitude, and stop. Both cursors preserve the actual tape contents. -/
theorem readBest_spec {n : Nat} (A : Fin (n+1) → SignedWord) :
    let j := (bestIndex A).val
    let rows := (first A).raw
    let pre := rows.take j
    let post := rows.drop (j + 1)
    let best := (first A).best
    let left := (encodeRows pre).reverse
    let right := encodeRows post ++ [Cell.endRows]
    readBest A (startRows rows) =
      some ⟨⟨left, encodeWord best ++ right⟩, ⟨(encodeWord best).reverse ++ left, right⟩,
        best, (pre.map fun w => w.2.length + 2).sum, best.2.length + 2⟩ := by
  let j := bestIndex A
  let rows := (first A).raw
  have hraw : rows = List.ofFn A := (first_values A).1
  have hj : j.val < rows.length := by simpa only [hraw, List.length_ofFn] using j.isLt
  have hw : rows[j.val] = (first A).best := by
    have hrow : rows[j.val] = A j := by simp only [hraw, List.getElem_ofFn]
    exact hrow.trans (bestIndex_spec A).1.symm
  have hsplit : rows.take j.val ++ (first A).best :: rows.drop (j.val + 1) = rows := by
    rw [← hw, List.getElem_cons_drop hj, List.take_append_drop]
  have h := readAt_frame (rows.take j.val) (first A).best (rows.drop (j.val + 1))
  dsimp only at h
  rw [hsplit, List.length_take_of_le (Nat.le_of_lt hj)] at h
  exact h

/-- The movement counter is also the zero-based cell address of the selected
sign in the initialized source. -/
theorem readBest_offset {n : Nat} (A : Fin (n+1) → SignedWord) {out : ReadResult}
    (h : readBest A (startRows (first A).raw) = some out) :
    out.atSign.left.length = out.seekMoves ∧
      out.atSign.right.head? = some (Cell.sign (first A).best.1) := by
  rw [readBest_spec] at h
  cases h
  simp [encodeWord, PEJ3ScoreTape.encodeRows_length]

private def observed {n : Nat} (A : Fin (n+1) → SignedWord) :=
  (readBest A (startRows (first A).raw)).map fun r =>
    (r.word, r.seekMoves, r.readMoves, r.atSign.right.head?, r.afterRead.right.head?)

-- First row wins, with a further frame still present after the read.
#guard observed (n := 1) (fun i => if i.val = 0 then (false, [true]) else (false, [])) =
  some ((false, [true]), 0, 3, some (.sign false), some (.sign false))

-- The last row is a padded negative zero tied with the preceding positive zero.
#guard observed (n := 2) (fun i => if i.val = 0 then (true, [true])
    else if i.val = 1 then (false, []) else (true, [false, false])) =
  some ((true, [false, false]), 5, 4, some (.sign true), some .endRows)

-- Seek through widths 3 and 4 to a padded maximum in the interior.
#guard observed (n := 3) (fun i => if i.val = 0 then (false, [true])
    else if i.val = 1 then (true, [false, true])
    else if i.val = 2 then (false, [true, false, false]) else (true, [])) =
  some ((false, [true, false, false]), 7, 5, some (.sign false), some (.sign true))

-- The value is read from the supplied tape. A premature terminator fails.
#guard ((readBest (n := 0) (fun _ => (false, [])) (startRows [(true, [true])])).map
    ReadResult.word) = some (true, [true])
#guard (readBest (n := 0) (fun _ => (false, [])) (startRows [])).isNone

#print axioms readBest
#print axioms readBest_spec
#print axioms readBest_offset

end CoconutDecember.PEJ3MaxAddress
