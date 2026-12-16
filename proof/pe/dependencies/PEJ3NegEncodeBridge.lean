import PEJ3ScoreBitInput
import PEJ3ScoreSignEncode

/-! Appendix J.3. Connect the early-stopping carry on a canonical
constructor payload to the signed word used by the raw-score encoder. -/

namespace CoconutDecember.PEJ3NegEncodeBridge

open PEJ3ScoreSignEncode PEJ3WeightEncode

theorem negSuccWord_encode_eq_encodeSigned (k : Nat) :
    negSuccWord (encode k) = PEJ3ScoreBitInput.encodeSigned (Int.negSucc k) := by
  have cell (b : Bool) (bs : List Bool) :
      PEJ3BitSubtract.value (b :: bs) = b.toNat + 2 * PEJ3BitSubtract.value bs := by
    cases b <;> rfl
  obtain ⟨_, _, _, _, unique⟩ := negSucc_payload_spec PEJ3BitSubtract.value rfl cell k
    (encode k) (encode_value k) (encode_canonical k)
  simpa only [PEJ3ScoreBitInput.encodeSigned, Int.negSucc_lt_zero, decide_true,
    Int.natAbs_negSucc] using
    unique (encode (k + 1)) (encode_canonical (k + 1)) (encode_value (k + 1))

-- Empty payload, early stop with an untouched high bit, and all-ones carry.
#guard negSuccWord (encode 0) == (true, [true])
#guard negSuccWord (encode 5) == (true, [false, true, true])
#guard negSuccWord (encode 7) == (true, [false, false, false, true])
#guard PEJ3ScoreBitInput.encodeSigned (Int.negSucc 7) == (true, [false, false, false, true])

#print axioms negSuccWord_encode_eq_encodeSigned

end CoconutDecember.PEJ3NegEncodeBridge
