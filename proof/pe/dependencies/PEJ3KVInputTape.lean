import PEJ3RawPayload
import PEJ3SourceLayoutCost

/-! Appendix J.3/J.6. Initialize the framed source tape with all raw score
words, including the current row. Carry visits, cell writes, and the two
directions of head movement have separate counters. Score arithmetic and
emission of the constructor payload words are supplied by the upstream code. -/

namespace CoconutDecember.PEJ3KVInputTape

open I10 PEJ3ScoreBitInput PEJ3ScoreInput PEJ3EncodedRawScores
open PEJ3SourceLayoutCost PEJ3ScoreTapeReplay

variable {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat)

/-- Materialize each signed word and its carry count together in source order. -/
def rowRuns : List (SignedWord × Nat) :=
  let scores := (scoreGrid q scale stored birth).raw
  List.ofFn fun j => PEJ3RawPayload.run (scores j)

theorem rowWords_eq :
    (rowRuns q scale stored birth).map Prod.fst = fromKVRawWords q scale stored birth := by
  rw [rowRuns, List.map_ofFn]
  change List.ofFn _ = List.ofFn (fromKVRawWord q scale stored birth)
  exact congrArg List.ofFn (funext (PEJ3RawPayload.word_eq_fromKVRawWord q scale stored birth))

/-- Project both outputs of the same runs, sum the carry visits, then
write the projected words onto an empty tape and rewind its head. -/
def fromKV : Nat × Initialization :=
  let rows := (rowRuns q scale stored birth).unzip
  (rows.2.sum, initializeSource rows.1)

theorem fromKV_spec :
    let rows := fromKVRawWords q scale stored birth
    let scores := (scoreGrid q scale stored birth).raw
    let visits := (List.ofFn fun j => match scores j with
      | .ofNat _ => 0
      | .negSucc a => ((PEJ3WeightEncode.encode a).takeWhile id).length + 1).sum
    let cells := (rows.map fun w => w.2.length + 2).sum + 1
    fromKV q scale stored birth = (visits, ⟨startRows rows, cells, cells, cells⟩) := by
  dsimp only
  simp only [fromKV, List.unzip_eq_map, rowWords_eq, initializeSource_spec]
  congr 1
  rw [rowRuns, List.map_ofFn]
  exact congrArg List.sum (congrArg List.ofFn
    (funext (PEJ3RawPayload.row_visits_exact q scale stored birth)))

section Checks

-- The same mixed-precision +8, 0, -8 rows as the per-row payload test.
-- The two four-bit words consume six cells each; zero consumes two.
private def mixedCache : Fin 3 → KV 1 1 :=
  let first := writeCache 1 (Fin.elim0 : Fin 0 → KV 1 1) ⟨![1/2], ![0]⟩
  let second := writeCache 2 first ⟨![0], ![0]⟩
  writeCache 3 second ⟨![-1/2], ![0]⟩

private def mixedBirth : Fin 3 → Nat :=
  PEJ3BornWords.writeBirths 3 (PEJ3BornWords.writeBirths 2
    (PEJ3BornWords.writeBirths 1 (Fin.elim0 : Fin 0 → Nat)))

private def mixedWords : List SignedWord :=
  [(false, [false, false, false, true]), (false, []), (true, [false, false, false, true])]

#guard fromKVRawWords ![1/3] (2/5) mixedCache mixedBirth = mixedWords
#guard (rowRuns ![1/3] (2/5) mixedCache mixedBirth).map Prod.snd = [0, 0, 4]
#guard fromKV ![1/3] (2/5) mixedCache mixedBirth = (4, ⟨startRows mixedWords, 15, 15, 15⟩)

-- An inclusive prefix with no past still writes a sign, stop and endRows.
#guard fromKV ![1] 1 (writeCache 0 (Fin.elim0 : Fin 0 → KV 1 1) ⟨![0], ![0]⟩)
    (fun _ => 0) = (0, ⟨⟨[], [.sign false, .stop, .endRows]⟩, 3, 3, 3⟩)

-- Two negative rows contribute independent carry counts: 1 for -1 and 3 for -4.
#guard
  let first := writeCache 0 (Fin.elim0 : Fin 0 → KV 1 1) ⟨![-1], ![0]⟩
  let stored := writeCache 0 first ⟨![-4], ![0]⟩
  fromKV ![1] 1 stored (fun _ => 0) =
    (4, ⟨startRows [(true, [true]), (true, [false, false, true])], 9, 9, 9⟩)

end Checks

#print axioms rowWords_eq
#print axioms fromKV_spec

end CoconutDecember.PEJ3KVInputTape
