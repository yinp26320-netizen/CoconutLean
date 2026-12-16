import PEJ3MaxTape
import PEJ3ScoreBitMax

/-! Adjacent cursor movements around the second J.3 score pass.
Arithmetic consumes the loaded words through the Boolean subtractor. -/
namespace CoconutDecember.PEJ3ScoreTapeReplay

open PEJ3ScoreTape
open PEJ3ScoreBitInput (SignedWord decodeSigned)

structure Result where
  shifted : List SignedWord
  rowMoves : ℕ
  maxMoves : ℕ
  rowCursor : Cursor
  maxCursor : Cursor
  deriving Repr

/-- The length measure only justifies recursion. The row cursor stops
on its terminator. The counters record moves of the two source heads. -/
def scan (rows maximum : Cursor) : Option Result :=
  if rows.right.head? = some Cell.endRows then
    some ⟨[], 0, 0, rows, maximum⟩
  else
    match _h : readWord rows with
    | none => none
    | some (row, nextRow, rowCount) =>
      match PEJ3MaxTape.load maximum with
      | none => none
      | some (best, nextMaximum, maxCount) =>
        let shifted := PEJ3SignedSubtract.sub row.1 row.2 best.1 best.2
        (scan nextRow nextMaximum).map fun tail =>
          ⟨shifted :: tail.shifted,
            rowCount + tail.rowMoves, maxCount + tail.maxMoves,
            tail.rowCursor, tail.maxCursor⟩
termination_by rows.right.length
decreasing_by exact readWord_decreases _h

def startRows (rows : List SignedWord) : Cursor :=
  ⟨[], encodeRows rows ++ [Cell.endRows]⟩

def run (rows : List SignedWord) (best : SignedWord) : Option Result :=
  scan (startRows rows) (PEJ3MaxTape.initial best)

/-- Exact movement on a framed stream. The terminator is observed in
place, and the maximum tape returns to its initial cursor. -/
theorem scan_framed (rows : List SignedWord) (best : SignedWord) (past : List Cell) :
    scan ⟨past, encodeRows rows ++ [Cell.endRows]⟩ (PEJ3MaxTape.initial best) =
      some ⟨PEJ3ScoreBitShift.subRows rows best, (encodeRows rows).length,
        rows.length*(2*(best.2.length+3)),
        ⟨(encodeRows rows).reverse ++ past, [Cell.endRows]⟩, PEJ3MaxTape.initial best⟩ := by
  induction rows generalizing past with
  | nil =>
    rw [scan]
    simp [encodeRows, PEJ3ScoreBitShift.subRows]
  | cons row rows ih =>
    simp only [encodeRows_cons, List.append_assoc]
    rw [scan]
    have hEnd : (encodeWord row ++ (encodeRows rows ++ [Cell.endRows])).head? ≠ some Cell.endRows := by
      simp [encodeWord]
    simp only [if_neg hEnd]
    have hRead := readWord_frame past (encodeRows rows ++ [Cell.endRows]) row
    split
    · rename_i hNone
      rw [hRead] at hNone
      contradiction
    · rename_i w next moves hSome
      rw [hRead] at hSome
      simp only [Option.some.injEq, Prod.mk.injEq] at hSome
      rcases hSome with ⟨rfl, rfl, rfl⟩
      simp only [PEJ3MaxTape.load_initial]
      rw [ih ((encodeWord row).reverse ++ past)]
      simp only [Option.map_some, PEJ3ScoreBitShift.subRows, List.map_cons,
        List.length_append, encodeWord_length, List.length_cons, Nat.succ_mul,
        List.reverse_append, List.append_assoc]
      congr 2
      omega

theorem run_framed (rows : List SignedWord) (best : SignedWord) :
    run rows best =
      some ⟨PEJ3ScoreBitShift.subRows rows best, (encodeRows rows).length,
        rows.length*(2*(best.2.length+3)),
        ⟨(encodeRows rows).reverse, [Cell.endRows]⟩, PEJ3MaxTape.initial best⟩ := by
  simpa only [run, startRows, List.append_nil] using scan_framed rows best []

theorem frame_width_bound (rows : List SignedWord) (W : ℕ)
    (h : ∀ w ∈ rows, w.2.length ≤ W) :
    (encodeRows rows).length ≤ rows.length*(W+2) := by
  rw [encodeRows_length]
  calc
    _ ≤ (rows.map (fun _ => W+2)).sum := by
      apply List.sum_le_sum
      intro w hw
      exact Nat.add_le_add_right (h w hw) 2
    _ = _ := by simp

/-- Run the tape cursor pass on the saved words and maximum selected by
the actual first pass. Layout construction is outside the movement tally. -/
def fromKV {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → ℕ) : Option Result :=
  let p := PEJ3EncodedRawScores.prepareKVRaw q scale stored birth
  let first := PEJ3ScoreBitMax.first p.word
  run first.raw first.best

theorem fromKV_matches {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → ℕ) :
    let bit := PEJ3ScoreBitMax.fromKV q scale stored birth
    fromKV q scale stored birth =
      some ⟨bit.shifted, (encodeRows bit.raw).length,
        bit.raw.length*(2*(bit.best.2.length+3)),
        ⟨(encodeRows bit.raw).reverse, [Cell.endRows]⟩, PEJ3MaxTape.initial bit.best⟩ := by
  change run _ _ = _
  exact run_framed _ _

theorem fromKV_shifted_ratios {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, PEJ3ScoreBits.OnKVGrid (birth j) (stored j)) :
    let D := (PEJ3ScoreInput.scoreGrid q scale stored birth).denominator
    ∃ out, fromKV q scale stored birth = some out ∧
      out.shifted.map (fun w => (decodeSigned w : ℚ)/(D : ℚ)) =
        List.ofFn (I10.shiftScores (fun j => scale * J3.rationalDot q (stored j).key)) := by
  exact ⟨_, fromKV_matches q scale stored birth,
    PEJ3ScoreBitMax.fromKV_shifted_ratios q scale stored birth hgrid⟩

/-- If row and maximum magnitudes fit within W bits, the first cursor
advances once per framed row symbol. The second reads and rewinds its
single frame for every row. -/
theorem run_move_budget (rows : List SignedWord) (best : SignedWord) (W : ℕ)
    (hr : ∀ w ∈ rows, w.2.length ≤ W) (hb : best.2.length ≤ W) :
    ∃ out, run rows best = some out ∧
      out.rowMoves ≤ rows.length*(W+2) ∧ out.maxMoves ≤ rows.length*(2*(W+3)) := by
  refine ⟨_, run_framed rows best, frame_width_bound rows W hr, ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hb 3))

/-- Apply the encoded-score width bound to the tape movements of the
actual inclusive prefix. This accounts for both input heads only. -/
theorem fromKV_move_budget {n k d qNum qDen sNum sDen K : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, PEJ3ScoreBits.OnKVGrid (birth j) (stored j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (hg : scale.num.natAbs ≤ 2^sNum) (he : scale.den ≤ 2^sDen)
    (hkey : ∀ j l, |(stored j).key l| ≤ (2 : ℚ)^K) :
    let B := PEJ3ScoreWidth.rawExp k qNum qDen sNum K (PEJ3ScoreInput.commonGrid birth)
    ∃ out, fromKV q scale stored birth = some out ∧
      out.rowMoves ≤ (n+1)*(B+3) ∧ out.maxMoves ≤ (n+1)*(2*(B+4)) := by
  let B := PEJ3ScoreWidth.rawExp k qNum qDen sNum K (PEJ3ScoreInput.commonGrid birth)
  let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
  let p := PEJ3ScoreBitMax.first A
  have hw (j : Fin (n+1)) : (A j).2.length ≤ B+1 :=
    PEJ3EncodedRawScores.fromKVRawWord_length_le q scale stored birth hgrid hn hd hg he hkey j
  have hr : p.raw = List.ofFn A := (PEJ3ScoreBitMax.first_values A).1
  have hl : p.raw.length = n+1 := by rw [hr, List.length_ofFn]
  have hrows (w : SignedWord) (h : w ∈ p.raw) : w.2.length ≤ B+1 := by
    rw [hr] at h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact hw j
  have hbest : p.best.2.length ≤ B+1 :=
    (PEJ3ScoreBitMax.emitMax_budget (fun j : Fin n => A j.succ) (A 0) (List.finRange n)
      (B+1) (hw 0) (fun j _ => hw j.succ)).1
  obtain ⟨out, hrun, hrow, hmax⟩ := run_move_budget p.raw p.best (B+1) hrows hbest
  rw [hl] at hrow hmax
  exact ⟨out, hrun, hrow, hmax⟩

#print axioms scan_framed
#print axioms run_framed
#print axioms frame_width_bound
#print axioms fromKV_matches
#print axioms fromKV_shifted_ratios
#print axioms run_move_budget
#print axioms fromKV_move_budget

end CoconutDecember.PEJ3ScoreTapeReplay
