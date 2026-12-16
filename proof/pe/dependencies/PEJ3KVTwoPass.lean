import PEJ3StreamFirst
import PEJ3MaxBroadcast
import PEJ3ScoreWorkTape

/-! Appendix J.3 and J.6. The second pass receives the rewound source of
the first pass and a shared tape written from its winning word. The
second pass calls the existing Boolean signed subtraction on work words. -/

namespace CoconutDecember.PEJ3KVTwoPass

open I10 PEJ3ScoreBitInput PEJ3ScoreTape
open PEJ3ScoreTapeReplay (startRows)
open PEJ3SourceLayoutCost (rewindToFront rewindToFront_spec)
open PEJ3MaxBroadcast (initializeMax initializeMax_spec)

structure Result where
  first : PEJ3StreamFirst.Result
  sourceRewindMoves : Nat
  maxSetup : PEJ3MaxBroadcast.Initialization
  second : PEJ3ScoreWorkTape.Result

/-- Retain the first pass at the terminator. Rewind its cursor to supply
the second pass, with a single initialization of the shared maximum tape. -/
def run (source : Cursor) : Option Result := do
  let first ← PEJ3StreamFirst.scan source
  let (rows, rewindMoves) := rewindToFront first.source
  let setup ← initializeMax first.best
  let second ← PEJ3ScoreWorkTape.scan rows setup.cursor PEJ3ScoreWorkTape.startWork
    PEJ3ScoreWorkTape.startWork PEJ3ScoreWorkTape.startOutput
  return ⟨first, rewindMoves, setup, second⟩

theorem run_framed {n : Nat} (A : Fin (n+1) → SignedWord) :
    let words := List.ofFn A
    let first := PEJ3ScoreBitMax.first A
    let cells := encodeRows words
    let endSource : Cursor := ⟨cells.reverse, [.endRows]⟩
    let maxStart := PEJ3MaxTape.initial first.best
    let maxWidth := first.best.2.length + 3
    let shifted := PEJ3ScoreBitShift.subRows words first.best
    ∃ rowSuffix maxSuffix,
      run (startRows words) =
        some ⟨⟨first.best, (PEJ3MaxIndex.bestIndex A).val, endSource,
                 cells.length, first.compareScans⟩,
          cells.length, ⟨maxStart, maxWidth, maxWidth, maxWidth⟩,
          ⟨endSource, maxStart, ⟨[], .origin :: rowSuffix⟩, ⟨[], .origin :: maxSuffix⟩,
            ⟨(encodeRows shifted ++ [Cell.endRows]).reverse, []⟩, shifted,
            PEJ3ScoreWorkTape.framedCounts words first.best⟩⟩ := by
  dsimp only
  obtain ⟨rowSuffix, maxSuffix, hsecond⟩ :=
    PEJ3ScoreWorkTape.run_framed (List.ofFn A) (PEJ3ScoreBitMax.first A).best
  refine ⟨rowSuffix, maxSuffix, ?_⟩
  simp only [PEJ3ScoreWorkTape.run, startRows] at hsecond
  rw [run, PEJ3StreamFirst.scan_framed]
  simp only [bind, Option.bind_some, rewindToFront_spec, List.reverse_reverse,
    List.length_reverse, initializeMax_spec, hsecond]
  rfl

/-- Decompose the second pass's combined staging moves. One work head
stages each input frame at its own width, and the other stages the same
maximum frame once per source. Each staging pass costs four times the
frame width including its origin (see `PEJ3ScratchStage.stage_spec`). -/
theorem framed_work_moves (words : List SignedWord) (best : SignedWord) :
    (PEJ3ScoreWorkTape.framedCounts words best).workMoves =
      4 * ((encodeRows words).length + words.length) +
        words.length * (4 * (best.2.length + 3)) := by
  simp only [PEJ3ScoreWorkTape.framedCounts]
  ring

def fromKV {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) :
    Option ((Nat × PEJ3SourceLayoutCost.Initialization) × Result) :=
  let input := PEJ3KVInputTape.fromKV q scale stored birth
  (run input.2.cursor).map fun out => (input, out)

theorem fromKV_spec {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) :
    let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
    let bit := PEJ3ScoreBitMax.fromKV q scale stored birth
    let cells := encodeRows bit.raw
    let endSource : Cursor := ⟨cells.reverse, [.endRows]⟩
    let maxStart := PEJ3MaxTape.initial bit.best
    let maxWidth := bit.best.2.length + 3
    ∃ out,
      fromKV q scale stored birth = some (PEJ3KVInputTape.fromKV q scale stored birth, out) ∧
      out.first = ⟨bit.best, (PEJ3MaxIndex.bestIndex A).val, endSource,
        cells.length, bit.compareScans⟩ ∧
      out.sourceRewindMoves = cells.length ∧
      out.maxSetup = ⟨maxStart, maxWidth, maxWidth, maxWidth⟩ ∧
      out.second.rows = endSource ∧ out.second.maximum = maxStart ∧
      out.second.shifted = bit.shifted ∧
      out.second.output = ⟨(encodeRows bit.shifted ++ [Cell.endRows]).reverse, []⟩ ∧
      out.second.counts = PEJ3ScoreWorkTape.framedCounts bit.raw bit.best := by
  let A := PEJ3EncodedRawScores.fromKVRawWord q scale stored birth
  have hraw : (PEJ3ScoreBitMax.fromKV q scale stored birth).raw = List.ofFn A :=
    (PEJ3ScoreBitMax.first_values A).1
  have hshift : (PEJ3ScoreBitMax.fromKV q scale stored birth).shifted =
      PEJ3ScoreBitShift.subRows (List.ofFn A) (PEJ3ScoreBitMax.first A).best := by
    change PEJ3ScoreBitShift.subRows (PEJ3ScoreBitMax.fromKV q scale stored birth).raw
      (PEJ3ScoreBitMax.first A).best = _
    rw [hraw]
  have hsource : (PEJ3KVInputTape.fromKV q scale stored birth).2.cursor = startRows (List.ofFn A) := by
    rw [PEJ3KVInputTape.fromKV_spec]
    rfl
  have hrun := run_framed A
  dsimp only at hrun ⊢
  obtain ⟨_, _, hrun⟩ := hrun
  refine ⟨?out, ?execution, ?spec⟩
  case execution => rw [fromKV, hsource, hrun, Option.map_some]
  case spec =>
    rw [hraw, hshift]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fromKV_shifted_ratios {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat)
    (hgrid : ∀ j, PEJ3ScoreBits.OnKVGrid (birth j) (stored j)) :
    let D := (PEJ3ScoreInput.scoreGrid q scale stored birth).denominator
    ∃ out, fromKV q scale stored birth = some (PEJ3KVInputTape.fromKV q scale stored birth, out) ∧
      out.second.output = ⟨(encodeRows out.second.shifted ++ [Cell.endRows]).reverse, []⟩ ∧
      out.second.shifted.map (fun w => (decodeSigned w : ℚ)/D) =
        List.ofFn (shiftScores (fun j => scale * J3.rationalDot q (stored j).key)) := by
  obtain ⟨out, hrun, _, _, _, _, _, hshift, hout, _⟩ := fromKV_spec q scale stored birth
  refine ⟨out, hrun, ?_, ?_⟩
  · rw [hshift]
    exact hout
  · rw [hshift]
    exact PEJ3ScoreBitMax.fromKV_shifted_ratios q scale stored birth hgrid

section Checks

private def tiedCache : Fin 3 → KV 1 1 :=
  let first := writeCache 0 (Fin.elim0 : Fin 0 → KV 1 1) ⟨![1], ![0]⟩
  let second := writeCache 0 first ⟨![0], ![0]⟩
  writeCache 0 second ⟨![1], ![0]⟩

private def tied := fromKV ![1] 1 tiedCache (fun _ => 0)
private def tiedShifted : List SignedWord := [(false, [false]), (true, [true]), (false, [false])]

-- The last maximizing row is current. The middle raw word has empty magnitude.
#guard tied.map (fun r => (r.2.first.bestIndex, r.2.first.source.right,
    r.2.first.rowMoves, r.2.first.compareScans, r.2.sourceRewindMoves)) =
  some (2, [.endRows], 8, 4, 8)
#guard tied.map (fun r => (r.2.maxSetup.writes, r.2.maxSetup.rightMoves, r.2.maxSetup.resetMoves,
    r.2.second.maximum)) =
  some (4, 4, 4, PEJ3MaxTape.initial (false, [true]))
#guard tied.map (fun r => (r.2.second.shifted, r.2.second.output, r.2.second.counts)) =
  some (tiedShifted, ⟨(encodeRows tiedShifted ++ [Cell.endRows]).reverse, []⟩, ⟨8,24,17,92,10⟩)

-- With no past rows, the current zero row still writes one output frame.
#guard (fromKV ![1] 1 (writeCache 0 (Fin.elim0 : Fin 0 → KV 1 1) ⟨![0], ![0]⟩)
    (fun _ => 0)).map (fun r => (r.2.first.bestIndex, r.2.second.shifted, r.2.second.counts)) =
  some (0, [(false, [])], ⟨2,6,4,24,3⟩)

end Checks

#print axioms run_framed
#print axioms framed_work_moves
#print axioms fromKV_spec
#print axioms fromKV_shifted_ratios

end CoconutDecember.PEJ3KVTwoPass
