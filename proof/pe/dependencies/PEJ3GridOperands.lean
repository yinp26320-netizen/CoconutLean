import PEJ3BitSubtract

/-! Bit-stream preparation for J.3's final floor. A marker cell supplies
one low zero. This layer reads binary magnitudes and unary shift
markers. The cost counts their visits, including the denominator load. -/

namespace CoconutDecember.PEJ3GridOperands

open PEJ3BitSubtract

private def prependZeros : List Unit → List Bool → List Bool
  | [], bits => bits
  | _ :: markers, bits => false :: prependZeros markers bits

private def reverseInto : List Bool → List Bool → List Bool
  | [], acc => acc
  | bit :: bits, acc => reverseInto bits (bit :: acc)

private def copyBits : List Bool → List Bool
  | [] => []
  | bit :: bits => bit :: copyBits bits

/-- Output order matches restoring division. The numerator is most
significant first, while the denominator is least significant first.
Both operands acquire the requested low zero bits. -/
def prepare (num den : List Bool) (gridZeros massZeros : List Unit) : List Bool × List Bool :=
  (reverseInto num (prependZeros gridZeros []), prependZeros massZeros (copyBits den))

/-- One visit reads a stream cell and writes one output cell. The measure
is separate from the executor so its arithmetic is outside the data path. -/
private def visits {α : Type} : List α → ℕ
  | [] => 0
  | _ :: rest => visits rest + 1

/-- The numerator reversal, loading the denominator and emitting the
low zeros are all charged. -/
def prepareVisits (num den : List Bool) (gridZeros massZeros : List Unit) : ℕ :=
  visits num + visits gridZeros + (visits den + visits massZeros)

private theorem visits_eq_length {α : Type} (xs : List α) : visits xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [visits, List.length_cons, ih]

private theorem prependZeros_eq (markers : List Unit) (bits : List Bool) :
    prependZeros markers bits = List.replicate markers.length false ++ bits := by
  induction markers with
  | nil => rfl
  | cons x markers ih =>
    simp only [prependZeros, List.length_cons, List.replicate_succ, List.cons_append, ih]

private theorem reverseInto_eq (bits acc : List Bool) : reverseInto bits acc = bits.reverse ++ acc := by
  induction bits generalizing acc with
  | nil => rfl
  | cons bit bits ih =>
    simp only [reverseInto, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem copyBits_eq (bits : List Bool) : copyBits bits = bits := by
  induction bits with
  | nil => rfl
  | cons x xs ih => simp only [copyBits, ih]

private theorem prependZeros_value (markers : List Unit) (bits : List Bool) :
    value (prependZeros markers bits) = value bits * 2^markers.length := by
  induction markers with
  | nil => simp only [prependZeros, List.length_nil, Nat.pow_zero, Nat.mul_one]
  | cons x markers ih =>
    simp only [prependZeros, value, digit, Nat.zero_add, ih, List.length_cons, Nat.pow_succ]
    ac_rfl

/-- Exact shape, scaling and linear scan count for words supplied to
the final J.3 division. Leading padding for the remainder register
belongs to the restoring divider. -/
theorem prepare_spec (num den : List Bool) (gridZeros massZeros : List Unit) :
    let out := prepare num den gridZeros massZeros
    value out.1.reverse = value num * 2^gridZeros.length ∧
      value out.2 = value den * 2^massZeros.length ∧
      out.1.length = num.length + gridZeros.length ∧
      out.2.length = den.length + massZeros.length ∧
      prepareVisits num den gridZeros massZeros =
        num.length + gridZeros.length + (den.length + massZeros.length) := by
  have hn : (prepare num den gridZeros massZeros).1 = (prependZeros gridZeros num).reverse := by
    simp only [prepare, reverseInto_eq, prependZeros_eq, List.append_nil,
      List.reverse_append, List.reverse_replicate]
  have hd : (prepare num den gridZeros massZeros).2 = prependZeros massZeros den := by
    simp only [prepare, copyBits_eq]
  dsimp only
  rw [hn, hd, List.reverse_reverse]
  refine ⟨prependZeros_value gridZeros num, prependZeros_value massZeros den, ?_, ?_, ?_⟩
  · simp only [List.length_reverse, prependZeros_eq, List.length_append,
      List.length_replicate, Nat.add_comm]
  · simp only [prependZeros_eq, List.length_append, List.length_replicate, Nat.add_comm]
  · simp only [prepareVisits, visits_eq_length]

#print axioms prepare_spec

end CoconutDecember.PEJ3GridOperands
