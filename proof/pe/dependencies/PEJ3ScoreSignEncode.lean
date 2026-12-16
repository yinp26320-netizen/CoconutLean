import Std

/-! A local bit operation for the negative raw scores in Appendix J.3.
The input is the little-endian magnitude word for the constructor payload
`k` of `Int.negSucc k`. One visit updates one magnitude cell, including
the new high cell on overflow. After a zero the original tail is reused.
The caller supplies the payload word. -/

namespace CoconutDecember.PEJ3ScoreSignEncode

/-- The second component counts magnitude cells processed by this run. -/
def increment : List Bool → List Bool × Nat
  | [] => ([true], 1)
  | false :: rest => (true :: rest, 1)
  | true :: rest =>
    let (bits, visits) := increment rest
    (false :: bits, visits + 1)

theorem increment_visits_exact (bits : List Bool) :
    (increment bits).2 = (bits.takeWhile id).length + 1 := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    cases bit <;> simp [increment, List.takeWhile, ih]

theorem increment_visits_le (bits : List Bool) :
    (increment bits).2 ≤ bits.length + 1 := by
  rw [increment_visits_exact]
  exact Nat.add_le_add_right (List.takeWhile_prefix id).length_le 1

/-- Same canonical-word predicate as `PEJ3BinaryWidths.Canonical`. -/
private abbrev CanonicalWord (bits : List Bool) : Prop :=
  bits = [] ∨ ∃ low, bits = low ++ [true]

private theorem increment_high (low : List Bool) :
    ∃ out, (increment (low ++ [true])).1 = out ++ [true] := by
  induction low with
  | nil => exact ⟨[false], rfl⟩
  | cons bit rest ih =>
    cases bit with
    | false => exact ⟨true :: rest, rfl⟩
    | true =>
      obtain ⟨out, h⟩ := ih
      exact ⟨false :: out, congrArg (false :: ·) h⟩

/- Parameterizing the two decoding equations lets the caller pass the
existing `PEJ3BitSubtract.value` directly. They also specify the meaning
of padded intermediate words. -/
section Decoding

variable (value : List Bool → Nat)
    (empty : value [] = 0)
    (cell : ∀ b bs, value (b :: bs) = b.toNat + 2 * value bs)

include empty cell in
private theorem increment_value (bits : List Bool) :
    value (increment bits).1 = value bits + 1 := by
  induction bits with
  | nil => simp [increment, cell, empty]
  | cons bit rest ih =>
    cases bit with
    | false => simp [increment, cell, Nat.add_comm]
    | true => simp [increment, cell, ih] <;> omega

private theorem canonical_tail {b : Bool} {bs : List Bool}
    (h : CanonicalWord (b :: bs)) : CanonicalWord bs := by
  obtain h | ⟨low, h⟩ := h
  · contradiction
  · cases low with
    | nil => exact Or.inl (List.cons.inj h).2
    | cons a tail => exact Or.inr ⟨tail, (List.cons.inj h).2⟩

include empty cell in
private theorem high_positive (low : List Bool) : 0 < value (low ++ [true]) := by
  induction low with
  | nil => simp [cell, empty]
  | cons b bs ih =>
    rw [List.cons_append, cell]
    omega

include empty cell in
private theorem canonical_unique (xs ys : List Bool)
    (hx : CanonicalWord xs) (hy : CanonicalWord ys)
    (eqv : value xs = value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl | ⟨low, rfl⟩ := hy
    · rfl
    · have := high_positive value empty cell low
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      obtain h | ⟨low, h⟩ := hx
      · contradiction
      · have := high_positive value empty cell low
        rw [h, empty] at eqv
        omega
    | cons y ys =>
      have hxt := canonical_tail hx
      have hyt := canonical_tail hy
      rw [cell, cell] at eqv
      have tails : value xs = value ys := by
        cases x <;> cases y <;> simp at eqv <;> omega
      have bits : x = y := by
        cases x <;> cases y <;> first | rfl | (simp at eqv; omega)
      have words : xs = ys := by apply ih <;> assumption
      rw [bits, words]

/-- The sign flag and the updated magnitude for the negative constructor. -/
def negSuccWord (payload : List Bool) : Bool × List Bool :=
  (true, (increment payload).1)

include empty cell in
/-- On a canonical payload for k, the sign/magnitude word denotes
`Int.negSucc k`, has a nonempty canonical magnitude, and agrees bit for bit
with every canonical encoding of k+1. In particular, the two premises for
the reference word are supplied by `PEJ3WeightEncode.encode_canonical`
and `PEJ3WeightEncode.encode_value`. -/
theorem negSucc_payload_spec (k : Nat) (payload : List Bool)
    (hk : value payload = k)
    (hp : payload = [] ∨ ∃ low, payload = low ++ [true]) :
    let out := negSuccWord payload
    out.1 = true ∧ value out.2 = k + 1 ∧ -(Int.ofNat (value out.2)) = Int.negSucc k ∧
    (∃ low, out.2 = low ++ [true]) ∧
    ∀ ref : List Bool, (ref = [] ∨ ∃ low, ref = low ++ [true]) →
      value ref = k + 1 → out = (true, ref) := by
  have hv : value (increment payload).1 = k + 1 := by
    rw [increment_value value empty cell, hk]
  have hc : ∃ low, (increment payload).1 = low ++ [true] := by
    obtain rfl | ⟨low, rfl⟩ := hp
    · exact ⟨[], rfl⟩
    · exact increment_high low
  refine ⟨rfl, hv, ?_, hc, ?_⟩
  · change -(Int.ofNat (value (increment payload).1)) = Int.negSucc k
    rw [hv]
    rfl
  · intro ref hcanon href
    exact congrArg (Prod.mk true)
      (canonical_unique value empty cell _ _ (Or.inr hc) hcanon (hv.trans href.symm))

end Decoding

-- Zero payload (-1), an early stop with an untouched suffix, and overflow.
example : negSuccWord [] = (true, [true]) ∧ (increment []).2 = 1 := by decide
example : increment [true, false, false, true] = ([false, true, false, true], 2) := by decide
example : increment [true, true, true] = ([false, false, false, true], 4) := by decide

#print axioms increment_visits_exact
#print axioms increment_visits_le
#print axioms negSucc_payload_spec

end CoconutDecember.PEJ3ScoreSignEncode
