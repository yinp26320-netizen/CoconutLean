import Coconut.MomentSignedRounding

/-! Appendix G.4.1 bounds digital macro invocations for one coefficient.
The input records have already been prepared by D.3. The accounting below
counts logical record and arithmetic operations of F.2–F.3. It leaves
tape span and the passes taken inside each invocation to D.1. -/
namespace Coconut.MomentCoefficientMacroCost

open Finset
open scoped BigOperators

structure Counts where
  initialWrites : ℕ
  factorReads : ℕ
  tableWrites : ℕ
  quotientSteps : ℕ
  denominatorVisits : ℕ
  denominatorFactors : ℕ
  rowFloors : ℕ
  finalFloors : ℕ
  deriving DecidableEq, Repr

/-- The per-operation accounting used for the bound.

The table charges one shared scale shift. A write step charges an index
subtraction, two reads, two multiplications, one subtraction and one write.
One left read per factor is omitted at degree zero.

A quotient step charges an index subtraction, a read, a multiply, an add
and a shift. Each denominator visit tests the index. Each included factor
then reads a node, subtracts and multiplies.

A row charges reads of the current node and two weight fields, the exponent
addition, numerator multiply and shift, denominator multiply, signed floor,
shift-count doubling, weighting shift and accumulation. The finish charges
shift-count doubling, constructing the divisor, signed floor and output
scaling. Cursor motion and writeback internal to an operation use its
D.1 cost. -/
def Counts.macros (c : Counts) : ℕ :=
  c.initialWrites + c.factorReads + 1 +
    (7*c.tableWrites - c.factorReads) + 5*c.quotientSteps +
    c.denominatorVisits + 3*c.denominatorFactors + 11*c.rowFloors + 4*c.finalFloors

private def fromTopCounted (table : ℕ → ℤ) (s : ℕ) (node : ℤ) (top : ℕ) : ℕ → ℤ × ℕ
  | 0 => (0, 0)
  | depth + 1 =>
    let higher := fromTopCounted table s node top depth
    ((table (top - depth) + node * higher.1) >>> s, higher.2 + 1)

private theorem fromTopCounted_spec (table : ℕ → ℤ) (s : ℕ) (node : ℤ) (top depth : ℕ) :
    fromTopCounted table s node top depth =
      (MomentSyntheticQuotient.fromTop table s node top depth, depth) := by
  induction depth with
  | zero => rfl
  | succ d ih => simp only [fromTopCounted, MomentSyntheticQuotient.fromTop, ih]

-- Count all comparisons, including the one that skips the current node.
private def denominatorScan {n : ℕ} (nodes : Fin n → ℤ) (j : Fin n) :
    List (Fin n) → ℤ × ℕ × ℕ
  | [] => (1, 0, 0)
  | i :: rest =>
    let tail := denominatorScan nodes j rest
    if i = j then (tail.1, tail.2.1, tail.2.2 + 1)
    else ((nodes j - nodes i) * tail.1, tail.2.1 + 1, tail.2.2 + 1)

private theorem denominatorScan_spec {n : ℕ} (nodes : Fin n → ℤ) (j : Fin n)
    (xs : List (Fin n)) :
    denominatorScan nodes j xs =
      (((xs.filter (· != j)).map (fun i => nodes j - nodes i)).prod,
        (xs.filter (· != j)).length, xs.length) := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    by_cases h : i = j
    · subst i
      simp [denominatorScan, ih]
    · simp [denominatorScan, ih, h]

private theorem denominatorCounted_spec {n : ℕ} (nodes : Fin n → ℤ) (j : Fin n) :
    denominatorScan nodes j (List.finRange n) =
      (MomentSyntheticQuotient.denominator nodes j, n-1, n) := by
  let xs := (List.finRange n).filter (· != j)
  have hnodup : xs.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
  have hset : xs.toFinset = Finset.univ.erase j := by
    ext i
    simp [xs]
  rw [denominatorScan_spec]
  change ((xs.map (fun i => nodes j - nodes i)).prod, xs.length, (List.finRange n).length) = _
  rw [← List.prod_toFinset _ hnodup, ← List.toFinset_card_of_nodup hnodup, hset]
  simp [MomentSyntheticQuotient.denominator, Finset.card_erase_of_mem (Finset.mem_univ j)]

private structure RowResult where
  total : ℤ
  quotientSteps : ℕ
  denominatorVisits : ℕ
  denominatorFactors : ℕ
  floors : ℕ

private def rowsCounted {n : ℕ} (s ell r : ℕ) (table : ℕ → ℤ) (nodes : Fin n → ℤ)
    (num bits : Fin n → ℕ) : List (Fin n) → RowResult
  | [] => ⟨0, 0, 0, 0, 0⟩
  | i :: rest =>
    let q := fromTopCounted table s (nodes i) n (n-r)
    let d := denominatorScan nodes i (List.finRange n)
    let term := MomentSignedRounding.roundTerm n ell q.1 d.1 (num i) (bits i)
    let tail := rowsCounted s ell r table nodes num bits rest
    ⟨(4 : ℤ)^i.val * term + tail.total, q.2 + tail.quotientSteps,
      d.2.2 + tail.denominatorVisits, d.2.1 + tail.denominatorFactors, tail.floors + 1⟩

private theorem rowsCounted_spec {n : ℕ} (s ell r : ℕ) (table : ℕ → ℤ)
    (nodes : Fin n → ℤ) (num bits : Fin n → ℕ) (xs : List (Fin n)) :
    rowsCounted s ell r table nodes num bits xs =
      ⟨(xs.map fun i => (4 : ℤ)^i.val * MomentSignedRounding.roundTerm n ell
        (MomentSyntheticQuotient.quotientCoeff table s (nodes i) n r)
        (MomentSyntheticQuotient.denominator nodes i) (num i) (bits i)).sum,
        xs.length * (n-r), xs.length * n, xs.length * (n-1), xs.length⟩ := by
  induction xs with
  | nil => simp [rowsCounted]
  | cons i rest ih =>
    simp only [rowsCounted, fromTopCounted_spec, denominatorCounted_spec, ih,
      List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (n-r), Nat.add_comm n, Nat.add_comm (n-1)]
    rfl

/-- Compute with the original F.2 product table and replay its F.3
consumer, recording only operations incurred by the executed loops. -/
def runCounted {m : ℕ} (s ell r : ℕ) (nodes : Fin (m+1) → ℤ)
    (num bits : Fin (m+1) → ℕ) : ℚ × Counts :=
  let input := Array.ofFn nodes
  let product := IntegerProductTable.execute s input
  let rows := rowsCounted s ell r (IntegerProductTable.read product.2.1) nodes num bits
    (List.finRange (m+1))
  (MomentSignedRounding.finish (m+1) ell rows.total,
    ⟨(IntegerProductTable.initialTable input.size).size + 1, input.size, product.2.2,
      rows.quotientSteps, rows.denominatorVisits, rows.denominatorFactors, rows.floors, 1⟩)

/-- The count instrumentation preserves the original signed result. -/
theorem runCounted_value {m : ℕ} (s ell r : ℕ) (nodes : Fin (m+1) → ℤ)
    (num bits : Fin (m+1) → ℕ) :
    (runCounted s ell r nodes num bits).1 = MomentSignedRounding.fromNodes s ell r nodes num bits := by
  simp only [runCounted, rowsCounted_spec, MomentSignedRounding.fromNodes,
    MomentSignedRounding.fromSynthetic, MomentSignedRounding.run, MomentSignedRounding.accumulate]
  rw [List.finRange, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Every counter is obtained from the loop it describes. The requested
coefficient index r determines the number of quotient steps per row. -/
theorem runCounted_counts {m : ℕ} (s ell r : ℕ) (nodes : Fin (m+1) → ℤ)
    (num bits : Fin (m+1) → ℕ) :
    let n := m+1
    (runCounted s ell r nodes num bits).2 =
      ⟨n+2, n, ∑ k ∈ range n, (k+2), n*(n-r), n*n, n*(n-1), n, 1⟩ := by
  simp only [runCounted, rowsCounted_spec, List.length_finRange, IntegerProductTable.initialTable,
    Array.size_setIfInBounds, Array.size_replicate, Array.size_ofFn, IntegerProductTable.writeCount_spec]

private theorem tableWrites_le (n : ℕ) : (∑ k ∈ range n, (k+2)) ≤ n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    nlinarith

/-- Total charged macro invocations for one coefficient, including its
one-time product table. This is a uniform quadratic bound in the node count. -/
theorem runCounted_macros_le {m : ℕ} (s ell r : ℕ) (nodes : Fin (m+1) → ℤ)
    (num bits : Fin (m+1) → ℕ) :
    let n := m+1
    let W := ∑ k ∈ range n, (k+2)
    let macros := (runCounted s ell r nodes num bits).2.macros
    macros = (7*W - n) + 5*(n*(n-r)) + n*n + 3*(n*(n-1)) + 13*n + 7 ∧
      macros ≤ 44*n*n := by
  dsimp only
  rw [runCounted_counts]
  simp only [Counts.macros]
  constructor
  · omega
  · let n := m+1
    have hn : 1 ≤ n := Nat.succ_pos _
    have hr : n*(n-r) ≤ n*n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hd : n*(n-1) ≤ n*n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hsq : n ≤ n*n := by simpa using Nat.mul_le_mul_left n hn
    have hW := tableWrites_le n
    have htable : 7*(∑ k ∈ range n, (k+2)) - n ≤ 7*(∑ k ∈ range n, (k+2)) :=
      Nat.sub_le _ _
    change n+2+n+1+(7*(∑ k ∈ range n, (k+2))-n) + 5*(n*(n-r)) + n*n +
      3*(n*(n-1)) + 11*n + 4*1 ≤ 44*n*n
    nlinarith only [hW, htable, hr, hd, hsq, hn]

private def singleton : ℚ × Counts :=
  runCounted 1 2 0 (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ => 1)

private def twoNodes (i : Fin 2) : ℤ := if i = 0 then 0 else 2

private def pair (r : ℕ) : ℚ × Counts :=
  runCounted 1 3 r twoNodes (fun _ => 1) (fun _ => 1)

-- A singleton still has a leading quotient step, a skip comparison and both floors.
#guard singleton.1 == 1/2
#guard decide (singleton.2 = ⟨3, 1, 2, 1, 1, 0, 1, 1⟩)
#guard singleton.2.macros == 39

-- The constant coefficient uses both quotient steps at each position.
#guard (pair 0).1 == 1/4
#guard decide ((pair 0).2 = ⟨4, 2, 5, 4, 4, 2, 2, 1⟩)
#guard (pair 0).2.macros == 96

-- At the top coefficient r=n−1, only the leading quotient step remains.
#guard (pair 1).1 == 3/4
#guard decide ((pair 1).2 = ⟨4, 2, 5, 2, 4, 2, 2, 1⟩)
#guard (pair 1).2.macros == 86

#print axioms runCounted_value
#print axioms runCounted_counts
#print axioms runCounted_macros_le

end Coconut.MomentCoefficientMacroCost
