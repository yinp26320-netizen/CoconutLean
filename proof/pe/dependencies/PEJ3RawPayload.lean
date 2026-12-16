import PEJ3EncodedRawScores
import PEJ3NegEncodeBridge

/-! Appendix J.3. Convert a raw score that has already been computed to a
signed word. The counter measures the carry visits after the constructor's
natural payload has been encoded. -/

namespace CoconutDecember.PEJ3RawPayload

open I10 PEJ3EncodedRawScores PEJ3ScoreBitInput PEJ3ScoreInput
open PEJ3ScoreSignEncode PEJ3WeightEncode

/-- Nonnegative scores reuse their magnitude. A negative score executes
one carry pass and returns the word and count from that same pass. -/
def run : Int → SignedWord × Nat
  | .ofNat k => ((false, encode k), 0)
  | .negSucc k =>
    let carry := increment (encode k)
    ((true, carry.1), carry.2)

private theorem run_word (z : Int) : (run z).1 = encodeSigned z := by
  cases z with
  | ofNat k => simp [run, encodeSigned]
  | negSucc k => exact PEJ3NegEncodeBridge.negSuccWord_encode_eq_encodeSigned k

variable {n k d : Nat} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → Nat) (j : Fin (n+1))

theorem word_eq_fromKVRawWord :
    (run ((scoreGrid q scale stored birth).raw j)).1 = fromKVRawWord q scale stored birth j :=
  (run_word _).trans (fromKVRawWord_eq q scale stored birth j).symm

theorem row_visits_exact :
    let z := (scoreGrid q scale stored birth).raw j
    (run z).2 = match z with
      | .ofNat _ => 0
      | .negSucc a => ((encode a).takeWhile id).length + 1 := by
  dsimp only
  cases (scoreGrid q scale stored birth).raw j with
  | ofNat a => rfl
  | negSucc a => exact increment_visits_exact (encode a)

section Checks

-- Three actual cache writes at different birth precisions, including
-- the current row. The common denominator is 120 for q=1/3, scale=2/5.
private def sampleCache : Fin 3 → KV 1 1 :=
  let first := writeCache 1 (Fin.elim0 : Fin 0 → KV 1 1) ⟨![1/2], ![0]⟩
  let second := writeCache 2 first ⟨![0], ![0]⟩
  writeCache 3 second ⟨![-1/2], ![0]⟩

private def sampleBirth : Fin 3 → Nat :=
  PEJ3BornWords.writeBirths 3 (PEJ3BornWords.writeBirths 2
    (PEJ3BornWords.writeBirths 1 (Fin.elim0 : Fin 0 → Nat)))

private def sampleGrid := scoreGrid ![1/3] (2/5) sampleCache sampleBirth

#guard sampleGrid.denominator == 120
#guard List.ofFn sampleGrid.raw == [8, 0, -8]
#guard List.ofFn (fun j => run (sampleGrid.raw j)) ==
  [((false, [false, false, false, true]), 0), ((false, []), 0),
   ((true, [false, false, false, true]), 4)]
#guard List.ofFn (fun j => (run (sampleGrid.raw j)).1) ==
  List.ofFn (fromKVRawWord ![1/3] (2/5) sampleCache sampleBirth)
-- A negative payload with an interior zero stops before the high bit.
#guard run (-6) == ((true, [false, true, true]), 2)

end Checks

#print axioms word_eq_fromKVRawWord
#print axioms row_visits_exact

end CoconutDecember.PEJ3RawPayload
