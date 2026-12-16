import PEJ3ScratchStage
import PEJ3ScoreTapeReplay

/-! Cursor operations for staging the second score pass and emitting its
result stream. The Boolean arithmetic runs on the words read from work
tapes. Its internal tape execution is a separate interface. -/
namespace CoconutDecember.PEJ3ScoreWorkTape

open PEJ3ScoreTape
open PEJ3ScoreBitInput (SignedWord decodeSigned)

structure Counts where
  rowMoves : ℕ
  maxMoves : ℕ
  workWrites : ℕ
  workMoves : ℕ
  outputWrites : ℕ
  deriving DecidableEq, Repr

structure Result where
  rows : Cursor
  maximum : Cursor
  rowWork : Cursor
  maxWork : Cursor
  output : Cursor
  shifted : List SignedWord
  counts : Counts
  deriving Repr

private def stageMaximum (source work : Cursor) :
    Option (Cursor × Cursor × SignedWord × ℕ × ℕ × ℕ) := do
  let next ← PEJ3ScratchStage.advanceOrigin source
  let (consumed, workAfter, word, copied, workMoves) ← PEJ3ScratchStage.stage next work
  let (restored, back) ← PEJ3MaxTape.rewind consumed
  return (restored, workAfter, word, copied, workMoves, 1 + copied + back)

private theorem stageMaximum_framed (w : SignedWord)
    (past rest oldPast oldRest : List Cell) :
    stageMaximum ⟨past, .origin :: (encodeWord w ++ rest)⟩
        ⟨oldPast, .origin :: oldRest⟩ =
      some (⟨past, .origin :: (encodeWord w ++ rest)⟩,
        ⟨oldPast, .origin :: (encodeWord w ++ oldRest.drop (w.2.length+2))⟩,
        w, w.2.length+2, 4*(w.2.length+3), 2*(w.2.length+3)) := by
  simp [stageMaximum, PEJ3ScratchStage.advanceOrigin_at, PEJ3ScratchStage.stage_spec,
    PEJ3MaxTape.rewind_frame _ _ _ (origin_not_mem_encodeWord w)]
  omega

private def writeMagnitude (output : Cursor) : List Bool → Cursor × ℕ
  | [] => (PEJ3TapeWrite.writeRight .stop output, 1)
  | b :: bits =>
    let (after, count) := writeMagnitude (PEJ3TapeWrite.writeRight (.bit b) output) bits
    (after, count + 1)

private theorem writeMagnitude_blank (bits : List Bool) (past : List Cell) :
    writeMagnitude ⟨past, []⟩ bits =
      (⟨(bits.map Cell.bit ++ [Cell.stop]).reverse ++ past, []⟩, bits.length+1) := by
  induction bits generalizing past with
  | nil => rfl
  | cons b bits ih =>
    simp only [writeMagnitude, PEJ3TapeWrite.writeRight_spec, List.drop_nil, ih, List.map_cons,
      List.cons_append, List.reverse_cons, List.append_assoc, List.nil_append, List.length_cons]

/-- Emit one sign, each bit in order, and a stop cell on the result tape. -/
def writeWord (output : Cursor) (word : SignedWord) : Cursor × ℕ :=
  let (after, count) := writeMagnitude (PEJ3TapeWrite.writeRight (.sign word.1) output) word.2
  (after, count + 1)

theorem writeWord_blank (w : SignedWord) (past : List Cell) :
    writeWord ⟨past, []⟩ w =
      (⟨(encodeWord w).reverse ++ past, []⟩, w.2.length+2) := by
  simp only [writeWord, PEJ3TapeWrite.writeRight_spec, List.drop_nil, writeMagnitude_blank,
    encodeWord, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Scan two framed inputs with two reusable work tapes. The result head
advances once per emitted symbol and the row source stops on its terminator. -/
def scan (rows maximum rowWork maxWork output : Cursor) : Option Result :=
  if rows.right.head? = some Cell.endRows then
    some ⟨rows, maximum, rowWork, maxWork, PEJ3TapeWrite.writeRight .endRows output,
      [], ⟨0, 0, 0, 0, 1⟩⟩
  else
    match _h : PEJ3ScratchStage.stage rows rowWork with
    | none => none
    | some (nextRow, rowWorkAfter, row, rowCount, rowWorkMoves) => do
      let (nextMaximum, maxWorkAfter, best, maxCopied, maxWorkMoves, maxCount) ←
        stageMaximum maximum maxWork
      let shifted := PEJ3SignedSubtract.sub row.1 row.2 best.1 best.2
      let (outputAfter, written) := writeWord output shifted
      let tail ← scan nextRow nextMaximum rowWorkAfter maxWorkAfter outputAfter
      return ⟨tail.rows, tail.maximum, tail.rowWork, tail.maxWork, tail.output,
        shifted :: tail.shifted,
        ⟨rowCount + tail.counts.rowMoves, maxCount + tail.counts.maxMoves,
          rowCount + maxCopied + tail.counts.workWrites,
          rowWorkMoves + maxWorkMoves + tail.counts.workMoves,
          written + tail.counts.outputWrites⟩⟩
termination_by rows.right.length
decreasing_by exact PEJ3ScratchStage.stage_decreases _h

def startWork : Cursor := ⟨[], [.origin]⟩

def startOutput : Cursor := ⟨[], []⟩

def run (rows : List SignedWord) (best : SignedWord) : Option Result :=
  scan (PEJ3ScoreTapeReplay.startRows rows) (PEJ3MaxTape.initial best) startWork startWork startOutput

def framedCounts (rows : List SignedWord) (best : SignedWord) : Counts :=
  let sourceLength := (encodeRows rows).length
  ⟨sourceLength, rows.length * (2*(best.2.length+3)),
    sourceLength + rows.length * (best.2.length+2),
    4*(sourceLength + rows.length * (best.2.length+4)),
    (encodeRows (PEJ3ScoreBitShift.subRows rows best)).length + 1⟩

/-- Exact second-pass result stream and counts. Arbitrary previous work
suffixes after the two origins are allowed, including old, longer frames. -/
theorem scan_framed (words : List SignedWord) (best : SignedWord)
    (past maxPast maxRest rowWorkPast rowWorkRest maxWorkPast maxWorkRest outPast : List Cell) :
    ∃ rowSuffix maxSuffix,
      scan ⟨past, encodeRows words ++ [Cell.endRows]⟩
        ⟨maxPast, .origin :: (encodeWord best ++ maxRest)⟩
        ⟨rowWorkPast, .origin :: rowWorkRest⟩ ⟨maxWorkPast, .origin :: maxWorkRest⟩
        ⟨outPast, []⟩ =
        some ⟨⟨(encodeRows words).reverse ++ past, [Cell.endRows]⟩,
          ⟨maxPast, .origin :: (encodeWord best ++ maxRest)⟩,
          ⟨rowWorkPast, .origin :: rowSuffix⟩, ⟨maxWorkPast, .origin :: maxSuffix⟩,
          ⟨(encodeRows (PEJ3ScoreBitShift.subRows words best) ++ [Cell.endRows]).reverse ++ outPast, []⟩,
          PEJ3ScoreBitShift.subRows words best, framedCounts words best⟩ := by
  induction words generalizing past rowWorkRest maxWorkRest outPast with
  | nil =>
    refine ⟨rowWorkRest, maxWorkRest, ?_⟩
    rw [scan]
    simp [encodeRows, PEJ3ScoreBitShift.subRows, framedCounts, PEJ3TapeWrite.writeRight]
  | cons row words ih =>
    simp only [encodeRows_cons, List.append_assoc]
    rw [scan]
    have hEnd : (encodeWord row ++ (encodeRows words ++ [Cell.endRows])).head? ≠
        some Cell.endRows := by simp [encodeWord]
    simp only [if_neg hEnd]
    have hStage := PEJ3ScratchStage.stage_spec row past
      (encodeRows words ++ [Cell.endRows]) rowWorkPast rowWorkRest
    split
    · rename_i hNone
      rw [hStage] at hNone
      contradiction
    · rename_i next work read copied moves hSome
      rw [hStage] at hSome
      simp only [Option.some.injEq, Prod.mk.injEq] at hSome
      rcases hSome with ⟨rfl, rfl, rfl, rfl, rfl⟩
      let shifted := PEJ3SignedSubtract.sub row.1 row.2 best.1 best.2
      simp [stageMaximum_framed, writeWord_blank]
      obtain ⟨rowSuffix, maxSuffix, htail⟩ :=
        ih ((encodeWord row).reverse ++ past)
          (encodeWord row ++ rowWorkRest.drop (row.2.length+2))
          (encodeWord best ++ maxWorkRest.drop (best.2.length+2))
          ((encodeWord shifted).reverse ++ outPast)
      refine ⟨rowSuffix, maxSuffix, ?_⟩
      rw [htail]
      simp only [PEJ3ScoreBitShift.subRows, List.map_cons, encodeRows_cons, List.length_append,
        encodeWord_length, List.length_cons, Nat.succ_mul, List.reverse_append, List.append_assoc,
        framedCounts, Option.bind_some]
      congr 3 <;> omega

theorem run_framed (words : List SignedWord) (best : SignedWord) :
    ∃ rowSuffix maxSuffix,
      run words best =
        some ⟨⟨(encodeRows words).reverse, [Cell.endRows]⟩, PEJ3MaxTape.initial best,
          ⟨[], .origin :: rowSuffix⟩, ⟨[], .origin :: maxSuffix⟩,
          ⟨(encodeRows (PEJ3ScoreBitShift.subRows words best) ++ [Cell.endRows]).reverse, []⟩,
          PEJ3ScoreBitShift.subRows words best, framedCounts words best⟩ := by
  simpa only [run, PEJ3ScoreTapeReplay.startRows, PEJ3MaxTape.initial, startWork, startOutput,
    List.append_nil] using scan_framed words best [] [] [] [] [] [] [] []

/-- Feed the work and result tapes with records from the actual inclusive
first pass. The frozen KV is read by the existing score preparation. -/
def fromKV {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → ℕ) : Option Result :=
  let p := PEJ3EncodedRawScores.prepareKVRaw q scale stored birth
  let first := PEJ3ScoreBitMax.first p.word
  run first.raw first.best

theorem fromKV_framed {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → ℕ) :
    let bit := PEJ3ScoreBitMax.fromKV q scale stored birth
    ∃ out, fromKV q scale stored birth = some out ∧
      out.shifted = bit.shifted ∧
      out.output = ⟨(encodeRows bit.shifted ++ [Cell.endRows]).reverse, []⟩ ∧
      out.rows = ⟨(encodeRows bit.raw).reverse, [Cell.endRows]⟩ ∧
      out.maximum = PEJ3MaxTape.initial bit.best ∧
      out.counts = framedCounts bit.raw bit.best := by
  obtain ⟨_, _, h⟩ := run_framed
    (PEJ3ScoreBitMax.fromKV q scale stored birth).raw
    (PEJ3ScoreBitMax.fromKV q scale stored birth).best
  exact ⟨_, h, rfl, rfl, rfl, rfl, rfl⟩

theorem fromKV_shifted_ratios {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, PEJ3ScoreBits.OnKVGrid (birth j) (stored j)) :
    let D := (PEJ3ScoreInput.scoreGrid q scale stored birth).denominator
    ∃ out, fromKV q scale stored birth = some out ∧
      out.output = ⟨(encodeRows out.shifted ++ [Cell.endRows]).reverse, []⟩ ∧
      out.shifted.map (fun w => (decodeSigned w : ℚ)/(D : ℚ)) =
        List.ofFn (I10.shiftScores (fun j => scale * J3.rationalDot q (stored j).key)) := by
  obtain ⟨out, h, hshift, hout, _, _, _⟩ := fromKV_framed q scale stored birth
  refine ⟨out, h, hshift ▸ hout, ?_⟩
  rw [hshift]
  exact PEJ3ScoreBitMax.fromKV_shifted_ratios q scale stored birth hgrid

#print axioms stageMaximum_framed
#print axioms writeWord_blank
#print axioms scan_framed
#print axioms run_framed
#print axioms fromKV_framed
#print axioms fromKV_shifted_ratios

end CoconutDecember.PEJ3ScoreWorkTape
