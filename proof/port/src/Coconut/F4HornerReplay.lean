import Coconut.F4ReciprocalBitStream

namespace Coconut.F4HornerReplay
open Coconut.F4ReciprocalBitStream

/-- Exact integer bookkeeping for a forced dyadic recurrence. The coefficient
    of the supplied amplitude A is num / den. No model coordinates are read. -/
structure Replay where
  num : Nat
  den : Nat
  updates : Nat
  deriving DecidableEq, Repr

def step (s : Replay) (b : Bool) : Replay :=
  ⟨s.num + s.den * (if b then 1 else 0), 2 * s.den, s.updates + 1⟩

/-- One update for each nonempty stack pop; no update on the exit probe. -/
def consume (s : Replay) : List Bool → Replay
  | [] => s
  | bit :: rest => consume (step s bit) rest

theorem consume_pop (s : Replay) (bits : List Bool) :
    consume s bits = match pop bits with
      | none => s
      | some (bit, rest) => consume (step s bit) rest := by
  cases bits <;> rfl

theorem consume_spec (bits : List Bool) (s : Replay) :
    consume s bits =
      ⟨s.num + s.den * valueLE bits, s.den * 2^bits.length, s.updates + bits.length⟩ := by
  induction bits generalizing s with
  | nil => simp [consume, valueLE]
  | cons bit rest ih =>
    rw [consume, ih]
    cases bit <;>
      simp [step, valueLE, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc,
        Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem consume_append (s : Replay) (first rest : List Bool) :
    consume s (first ++ rest) = consume (consume s first) rest := by
  induction first generalizing s with
  | nil => rfl
  | cons bit first ih => simpa [consume] using ih (step s bit)

theorem prefix_step (bits : List Bool) (s : Replay) (j : Nat)
    (bit : Bool) (rest : List Bool)
    (hpop : pop (bits.drop j) = some (bit, rest)) :
    consume s (bits.take (j+1)) = step (consume s (bits.take j)) bit := by
  have hhead : bits.drop j = bit :: rest := by
    cases heq : bits.drop j with
    | nil => simp [heq, pop] at hpop
    | cons a as =>
      simp [heq, pop] at hpop
      simp [hpop.1, hpop.2]
  have hsplit : bits.take (j+1) = bits.take j ++ [bit] := by
    have hj : j < bits.length := by
      by_cases h : j < bits.length
      · exact h
      · have hz : bits.drop j = [] := List.drop_eq_nil_iff.mpr (by omega)
        simp [hz] at hhead
    have hb : bits[j] = bit := by
      rw [List.drop_eq_getElem_cons hj] at hhead
      exact (List.cons.inj hhead).1
    rw [List.take_succ_eq_append_getElem hj, hb]
  rw [hsplit, consume_append]
  rfl

inductive Result
  | directA
  | consumed (r : Replay) (unread : Records)

def evaluate (input : Records) : Option Result := do
  match ← run input with
  | .directA => return .directA
  | .reciprocal out => return .consumed (consume ⟨0, 1, 0⟩ out.bits) out.unread

theorem evaluate_directA (n b t : List Bool) (tail : Records)
    (hn : valueLE n.reverse = 1) :
    evaluate (framedRecords n b t tail) = some .directA := by
  simp [evaluate, run_directA n b t tail hn]

theorem evaluate_spec (n b t : List Bool) (tail : Records) (hn : 1 < valueLE n.reverse) :
    let size := valueLE n.reverse
    let u := digitBudget size (valueLE b.reverse) (valueLE t.reverse)
    evaluate (framedRecords n b t tail) = some (.consumed ⟨2^u / size, 2^u, u⟩ tail) := by
  dsimp only
  obtain ⟨out, hRun, _, _, hLen, _, hQ, _, _, hTail⟩ := run_framed n b t tail hn
  simp [evaluate, hRun, consume_spec, hLen, hQ, hTail]

theorem evaluate_replay_trace (n b t : List Bool) (tail : Records)
    (hn : 1 < valueLE n.reverse) :
    let size := valueLE n.reverse
    let u := digitBudget size (valueLE b.reverse) (valueLE t.reverse)
    ∃ out, run (framedRecords n b t tail) = some (.reciprocal out) ∧
      (∀ j < u, consume ⟨0, 1, 0⟩ (out.bits.take (j+1)) =
        step (consume ⟨0, 1, 0⟩ (out.bits.take j)) ((2^u / size : Nat).testBit j)) ∧
      (∀ j, pop (out.bits.drop j) = none ↔ u ≤ j) ∧
      consume ⟨0, 1, 0⟩ out.bits = ⟨2^u / size, 2^u, u⟩ := by
  dsimp only
  obtain ⟨out, hr, _, _, hlen, _, hvalue, _, _, _⟩ := run_framed n b t tail hn
  refine ⟨out, hr, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : j < out.bits.length := by simpa [hlen] using hj
    have hp := popPrefix_digit out.bits j hj'
    rw [popPrefix_spec] at hp
    rw [hvalue] at hp
    exact prefix_step _ _ _ _ _ hp
  · intro j
    rw [← hlen, ← pop_exit_iff j out.bits, popPrefix_spec]
  · simp [consume_spec, hlen, hvalue]

#guard consume ⟨341, 1024, 10⟩ [] == ⟨341, 1024, 10⟩
#guard consume ⟨341, 1024, 10⟩ [false] == ⟨341, 2048, 11⟩
#guard (let tail : Records := ⟨[1], [0], [3]⟩
  match evaluate (framedRecords [true,true] [false] [false] tail) with
  | some (.consumed r rest) => r == ⟨341,1024,10⟩ && rest == tail
  | _ => false)
#guard (match evaluate (framedRecords [true] [true] [] ⟨[], [], []⟩) with
  | some .directA => true
  | _ => false)
#guard (match evaluate (framedRecords [false] [true] [] ⟨[], [], []⟩) with
  | none => true
  | _ => false)

end Coconut.F4HornerReplay
