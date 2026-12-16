import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-! # Integer product table (Lemma F.2, pp. 97–98)

The node array is read-only. The coefficient array is allocated once and zero-padded.
Each write models two integer multiplications, one subtraction and a coefficient
record update. Digital record access and tape movement are supplied by Lemma D.1.
-/

namespace Coconut.IntegerProductTable

open Polynomial
open scoped BigOperators

/-- Read an ascending coefficient table, with zero outside the allocated slots. -/
def read (table : Array ℤ) (degree : ℕ) : ℤ := table[degree]?.getD 0

def previous (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => c j

def newCoeff (A node : ℤ) (old : ℕ → ℤ) (j : ℕ) : ℤ :=
  A * previous old j - node * old j

/-- Perform the first `t` writes of a round with highest degree `high`.
Each step reads the current coefficient table and updates it at `high-t`. -/
def writePrefix (A node : ℤ) (high : ℕ) : ℕ → Array ℤ → Array ℤ × ℕ
  | 0, table => (table, 0)
  | t + 1, table =>
    let current := writePrefix A node high t table
    let j := high - t
    (current.1.setIfInBounds j (newCoeff A node (read current.1) j), current.2 + 1)

private theorem read_set {table : Array ℤ} {i : ℕ} (hi : i < table.size) (z : ℤ)
    (j : ℕ) :
    read (table.setIfInBounds i z) j = if j = i then z else read table j := by
  by_cases h : j = i
  · subst j
    simp [read, Array.getElem?_setIfInBounds_self_of_lt hi]
  · simp [read, Array.getElem?_setIfInBounds_ne (fun hij => h hij.symm), h]

theorem writePrefix_size_count (A node : ℤ) (high t : ℕ) (table : Array ℤ) :
    (writePrefix A node high t table).1.size = table.size ∧
    (writePrefix A node high t table).2 = t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih => simp [writePrefix, ih.1, ih.2]

/-- The written interval is the high-degree suffix of this round. Every other
entry still has its incoming value, including the old left neighbor of the next write. -/
theorem writeDown_invariant (A node : ℤ) (table : Array ℤ)
    {high t : ℕ} (hhigh : high < table.size) (ht : t ≤ high + 1) (j : ℕ) :
    read (writePrefix A node high t table).1 j =
      if high + 1 - t ≤ j ∧ j ≤ high then newCoeff A node (read table) j else read table j := by
  induction t generalizing j with
  | zero => simp [writePrefix]
  | succ t ih =>
    have ht' : t ≤ high + 1 := by omega
    let k := high - t
    let current := (writePrefix A node high t table).1
    have hk : k < current.size := by
      rw [(writePrefix_size_count A node high t table).1]
      dsimp [k]
      omega
    have hread : ∀ i ≤ k, read current i = read table i := by
      intro i hi
      have hnot : ¬ (high + 1 - t ≤ i ∧ i ≤ high) := by dsimp [k] at hi; omega
      exact (ih ht' i).trans (if_neg hnot)
    have hprev : previous (read current) k = previous (read table) k := by
      cases hk' : k with
      | zero => rfl
      | succ i => exact hread i (by omega)
    have hformula : newCoeff A node (read current) k = newCoeff A node (read table) k := by
      simp only [newCoeff, hprev, hread k le_rfl]
    change read (current.setIfInBounds k (newCoeff A node (read current) k)) j = _
    rw [read_set hk]
    by_cases hj : j = k
    · subst j
      have hyes : high + 1 - (t + 1) ≤ k ∧ k ≤ high := by dsimp [k]; omega
      rw [if_pos rfl, if_pos hyes, hformula]
    · rw [if_neg hj, ih ht' j]
      have heq : (high + 1 - t ≤ j ∧ j ≤ high) ↔
          (high + 1 - (t + 1) ≤ j ∧ j ≤ high) := by dsimp [k] at hj; omega
      simp only [heq]

/-- One degree-raising round with all its writes. -/
def writeDown (A node : ℤ) (high : ℕ) (table : Array ℤ) : Array ℤ × ℕ :=
  writePrefix A node high (high + 1) table

private theorem writeDown_read (A node : ℤ) (table : Array ℤ)
    {high : ℕ} (hhigh : high < table.size)
    (hzero : ∀ j, high ≤ j → read table j = 0) (j : ℕ) :
    read (writeDown A node high table).1 j = newCoeff A node (read table) j := by
  rw [writeDown, writeDown_invariant A node table hhigh le_rfl]
  by_cases hj : j ≤ high
  · simp [hj]
  · rw [if_neg (fun h => hj h.2), hzero j (by omega)]
    cases j with
    | zero => omega
    | succ i => simp [newCoeff, previous, hzero i (by omega), hzero (i+1) (by omega)]

noncomputable def factor (A node : ℤ) : ℤ[X] := C A * X - C node

private theorem coeff_mul_factor (A node : ℤ) (P : ℤ[X]) (j : ℕ) :
    (P * factor A node).coeff j = newCoeff A node P.coeff j := by
  rw [factor, mul_sub, coeff_sub, mul_comm P (C node), coeff_C_mul, ← mul_assoc,
    mul_comm (P * C A) X]
  cases j with
  | zero => simp [newCoeff, previous]
  | succ j =>
    rw [coeff_X_mul, mul_comm P (C A), coeff_C_mul]
    rfl

def initialTable (capacity : ℕ) : Array ℤ :=
  (Array.replicate (capacity + 1) 0).setIfInBounds 0 1

private theorem initial_size (n : ℕ) : (initialTable n).size = n + 1 := by
  simp [initialTable]

private theorem initial_read (n j : ℕ) : read (initialTable n) j = (1 : ℤ[X]).coeff j := by
  rw [initialTable, read_set (by simp) 1]
  by_cases hj : j = 0
  · subst j
    simp
  · rw [if_neg hj]
    by_cases h : j < n + 1 <;> simp [read, hj, coeff_one, h]

/-- Starting with degree `k`, read the remaining nodes in input order. The count
is accumulated from the writes performed by the actual inner loops. -/
def rounds (A : ℤ) : List ℤ → ℕ → Array ℤ → Array ℤ × ℕ
  | [], _, table => (table, 0)
  | node :: rest, k, table =>
    let step := writeDown A node (k + 1) table
    let tail := rounds A rest (k + 1) step.1
    (tail.1, step.2 + tail.2)

noncomputable def product (A : ℤ) (nodes : List ℤ) : ℤ[X] := (nodes.map (factor A)).prod

private theorem rounds_spec (A : ℤ) (nodes : List ℤ) (k : ℕ) (table : Array ℤ) (P : ℤ[X])
    (hcap : k + nodes.length < table.size)
    (hzero : ∀ j, k < j → read table j = 0)
    (hcoeff : ∀ j, read table j = P.coeff j) :
    (rounds A nodes k table).1.size = table.size ∧
    ∀ j, read (rounds A nodes k table).1 j = (P * product A nodes).coeff j := by
  induction nodes generalizing k table P with
  | nil => simpa [rounds, product] using hcoeff
  | cons node rest ih =>
    let step := writeDown A node (k + 1) table
    have hs : step.1.size = table.size :=
      (writePrefix_size_count A node (k + 1) (k + 1 + 1) table).1
    have hhigh : k + 1 < table.size := by simp at hcap; omega
    have hr : ∀ j, read step.1 j = newCoeff A node (read table) j :=
      writeDown_read A node table hhigh (fun j hj => hzero j (by omega))
    have hz : ∀ j, k + 1 < j → read step.1 j = 0 := by
      intro j hj
      rw [hr]
      cases j with
      | zero => omega
      | succ i => simp [newCoeff, previous, hzero i (by omega), hzero (i+1) (by omega)]
    have hc : ∀ j, read step.1 j = (P * factor A node).coeff j := by
      intro j
      rw [hr, coeff_mul_factor]
      simp only [newCoeff, hcoeff]
      cases j <;> simp [previous, hcoeff]
    obtain ⟨hsize, hfinal⟩ := ih (k + 1) step.1 (P * factor A node)
      (by rw [hs]; simp at hcap; omega) hz hc
    exact ⟨hsize.trans hs, fun j => by
      simpa [product, mul_assoc] using! hfinal j⟩

private theorem rounds_count (A : ℤ) (nodes : List ℤ) (k : ℕ) (table : Array ℤ) :
    (rounds A nodes k table).2 = ∑ j ∈ Finset.range nodes.length, (k + j + 2) := by
  induction nodes generalizing k table with
  | nil => simp [rounds]
  | cons node rest ih =>
    rw [rounds, List.length_cons, Finset.sum_range_succ', ih]
    have hcount : (writeDown A node (k + 1) table).2 = k + 2 :=
      (writePrefix_size_count A node (k + 1) (k + 2) table).2
    simp only [hcount, Nat.add_zero]
    rw [add_comm (k + 2)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    omega

/-- Read-only node table, ascending coefficient table, and coefficient writes.
The initial allocation is outside the count. -/
def execute (s : ℕ) (nodes : Array ℤ) : Array ℤ × Array ℤ × ℕ :=
  (nodes, rounds ((2 : ℤ)^s) nodes.toList 0 (initialTable nodes.size))

theorem productTable_spec (s : ℕ) (nodes : Array ℤ) :
    (execute s nodes).1 = nodes ∧ (execute s nodes).2.1.size = nodes.size + 1 ∧
    ∀ j, read (execute s nodes).2.1 j = (product ((2 : ℤ)^s) nodes.toList).coeff j := by
  have hp := rounds_spec ((2 : ℤ)^s) nodes.toList 0 (initialTable nodes.size) 1
    (by simp [initial_size]) (fun j hj => by simp [initial_read, coeff_one, hj.ne'])
    (initial_read nodes.size)
  exact ⟨rfl, hp.1.trans (initial_size _), fun j => by simpa [execute] using hp.2 j⟩

/-- Coefficient interface for the synthetic quotient, indexed by the original nodes. -/
theorem productTable_coeff_fin (s : ℕ) (nodes : Array ℤ) (j : ℕ) :
    read (execute s nodes).2.1 j =
      (∏ i : Fin nodes.size, factor ((2 : ℤ)^s) nodes[i.val]).coeff j := by
  rw [(productTable_spec s nodes).2.2 j]
  congr 1
  unfold product
  rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
  rfl

theorem writeCount_spec (s : ℕ) (nodes : Array ℤ) :
    (execute s nodes).2.2 = ∑ j ∈ Finset.range nodes.size, (j + 2) := by
  simpa [execute] using rounds_count ((2 : ℤ)^s) nodes.toList 0 (initialTable nodes.size)

/-- The two products formed by one coefficient update and their signed difference
fit the same next-round envelope. -/
theorem update_abs_bounds (k : ℕ) {A node oldL oldR : ℤ}
    (hA : 0 ≤ A) (hx0 : 0 ≤ node) (hxA : node ≤ A)
    (hL : |oldL| ≤ (2 * A)^k) (hR : |oldR| ≤ (2 * A)^k) :
    |A * oldL| ≤ (2 * A)^(k+1) ∧
    |node * oldR| ≤ (2 * A)^(k+1) ∧
    |A * oldL - node * oldR| ≤ (2 * A)^(k+1) := by
  have hpow : 0 ≤ (2 * A)^k := pow_nonneg (mul_nonneg (by decide) hA) _
  have hprod : 0 ≤ A * (2 * A)^k := mul_nonneg hA hpow
  have hleft : |A * oldL| ≤ A * (2 * A)^k := by
    rw [abs_mul, abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_left hL hA
  have hright : |node * oldR| ≤ A * (2 * A)^k := by
    rw [abs_mul, abs_of_nonneg hx0]
    exact (mul_le_mul_of_nonneg_left hR hx0).trans (mul_le_mul_of_nonneg_right hxA hpow)
  have hsplit : A * (2 * A)^k + A * (2 * A)^k = (2 * A)^(k+1) := by
    rw [pow_succ]
    ring
  have hone : A * (2 * A)^k ≤ (2 * A)^(k+1) := by
    rw [← hsplit]
    exact le_add_of_nonneg_right hprod
  refine ⟨hleft.trans hone, hright.trans hone, ?_⟩
  calc
    |A * oldL - node * oldR| ≤ |A * oldL| + |node * oldR| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (A * oldL) (-(node * oldR))
    _ ≤ A * (2 * A)^k + A * (2 * A)^k := add_le_add hleft hright
    _ = _ := hsplit

/-- A non-strict power-of-two envelope needs one extra binary magnitude bit
at the endpoint. -/
theorem natAbs_lt_two_pow_width (s k : ℕ) {value : ℤ}
    (h : |value| ≤ (2 * (2 : ℤ)^s)^k) :
    value.natAbs < 2^(k * (s+1) + 1) := by
  have heq : (2 * (2 : ℤ)^s)^k = (2 : ℤ)^(k * (s+1)) := by
    rw [Nat.mul_comm k (s+1), pow_mul, pow_succ, mul_comm ((2 : ℤ)^s) 2]
  have hint : (value.natAbs : ℤ) ≤ (2 : ℤ)^(k * (s+1)) := by
    rw [Int.natCast_natAbs]
    exact h.trans_eq heq
  have hnat : value.natAbs ≤ (2 : ℕ)^(k * (s+1)) := by exact_mod_cast hint
  exact hnat.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))

private theorem rounds_size (A : ℤ) (nodes : List ℤ) (k : ℕ) (table : Array ℤ) :
    (rounds A nodes k table).1.size = table.size := by
  induction nodes generalizing k table with
  | nil => rfl
  | cons node rest ih =>
    exact (ih (k + 1) (writeDown A node (k + 1) table).1).trans
      (writePrefix_size_count A node (k + 1) (k + 2) table).1

private theorem rounds_abs (A : ℤ) (hA : 0 ≤ A) (nodes : List ℤ)
    (hnodes : ∀ node ∈ nodes, 0 ≤ node ∧ node ≤ A)
    (k : ℕ) (table : Array ℤ) (hcap : k + nodes.length < table.size)
    (hzero : ∀ j, k < j → read table j = 0)
    (habs : ∀ j, |read table j| ≤ (2 * A)^k) :
    ∀ j, |read (rounds A nodes k table).1 j| ≤ (2 * A)^(k + nodes.length) := by
  induction nodes generalizing k table with
  | nil => simpa [rounds] using habs
  | cons node rest ih =>
    let step := writeDown A node (k + 1) table
    have hhigh : k + 1 < table.size := by simp at hcap; omega
    have hr : ∀ j, read step.1 j = newCoeff A node (read table) j :=
      writeDown_read A node table hhigh (fun j hj => hzero j (by omega))
    have hz : ∀ j, k + 1 < j → read step.1 j = 0 := by
      intro j hj
      rw [hr]
      cases j with
      | zero => omega
      | succ i => simp [newCoeff, previous, hzero i (by omega), hzero (i+1) (by omega)]
    have ha : ∀ j, |read step.1 j| ≤ (2 * A)^(k + 1) := by
      intro j
      rw [hr]
      have hL : |previous (read table) j| ≤ (2 * A)^k := by
        cases j with
        | zero => simpa [previous] using pow_nonneg (mul_nonneg (by decide : (0 : ℤ) ≤ 2) hA) k
        | succ j => exact habs j
      obtain ⟨hx0, hxA⟩ := hnodes node (by simp)
      exact (update_abs_bounds k hA hx0 hxA hL (habs j)).2.2
    have hs : step.1.size = table.size := (writePrefix_size_count A node (k + 1) (k + 2) table).1
    have hh := ih (fun x hx => hnodes x (List.mem_cons_of_mem _ hx)) (k + 1) step.1
      (by rw [hs]; simp at hcap; omega) hz ha
    simpa only [rounds, List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hh

/-- The coefficient state just before reading node `k`, using the final
array capacity even for a proper prefix of the node table. -/
def prefixTable (s : ℕ) (nodes : Array ℤ) (k : ℕ) : Array ℤ :=
  (rounds ((2 : ℤ)^s) (nodes.toList.take k) 0 (initialTable nodes.size)).1


private theorem rounds_append_table (A : ℤ) (left right : List ℤ) (k : ℕ) (table : Array ℤ) :
    (rounds A (left ++ right) k table).1 =
      (rounds A right (k + left.length) (rounds A left k table).1).1 := by
  induction left generalizing k table with
  | nil => simp [rounds]
  | cons node rest ih =>
    simpa only [List.cons_append, List.length_cons, rounds, Nat.add_assoc,
      Nat.add_comm 1 rest.length] using ih (k + 1) (writeDown A node (k + 1) table).1

/-- The full run can continue from the state after any initial segment of nodes. -/
theorem prefixTable_continues (s : ℕ) (nodes : Array ℤ) {k : ℕ} (hk : k ≤ nodes.size) :
    (execute s nodes).2.1 =
      (rounds ((2 : ℤ)^s) (nodes.toList.drop k) k (prefixTable s nodes k)).1 := by
  have hlen : (nodes.toList.take k).length = k := by simp [min_eq_left hk]
  have h := rounds_append_table ((2 : ℤ)^s) (nodes.toList.take k) (nodes.toList.drop k)
    0 (initialTable nodes.size)
  simpa only [List.take_append_drop, Nat.zero_add, hlen, execute, prefixTable] using h

private theorem prefixTable_abs (s : ℕ) (nodes : Array ℤ) {k : ℕ} (hk : k ≤ nodes.size)
    (hnodes : ∀ node ∈ nodes.toList, 0 ≤ node ∧ node ≤ (2 : ℤ)^s) (j : ℕ) :
    |read (prefixTable s nodes k) j| ≤ (2 * (2 : ℤ)^s)^k := by
  have hlen : (nodes.toList.take k).length = k := by simp [min_eq_left hk]
  have hp := rounds_abs ((2 : ℤ)^s) (pow_nonneg (by decide) _) (nodes.toList.take k)
    (fun x hx => hnodes x (List.mem_of_mem_take hx)) 0 (initialTable nodes.size)
    (by simp [hlen, initial_size]; omega)
    (fun i hi => by simp [initial_read, coeff_one, hi.ne'])
    (fun i => by by_cases hi : i = 0 <;> simp [initial_read, coeff_one, hi])
  simpa [prefixTable, hlen] using hp j

private theorem width_step (s k t : ℕ) (table : Array ℤ) (node : ℤ)
    (hcap : k + 1 < table.size) (ht : t ≤ k + 1)
    (hx0 : 0 ≤ node) (hxA : node ≤ (2 : ℤ)^s)
    (habs : ∀ j, |read table j| ≤ (2 * (2 : ℤ)^s)^k) :
    let A := (2 : ℤ)^s
    let current := (writePrefix A node (k + 1) t table).1
    let j := k + 1 - t
    let left := previous (read current) j
    let right := read current j
    ∀ value ∈ [A, node, left, right, A * left, node * right, A * left - node * right],
      value.natAbs < 2^((k+1)*(s+1)+1) := by
  let A := (2 : ℤ)^s
  let current := (writePrefix A node (k + 1) t table).1
  let j := k + 1 - t
  let left := previous (read current) j
  let right := read current j
  change ∀ value ∈ [A, node, left, right, A * left, node * right, A * left - node * right], _
  have hA : 0 ≤ A := pow_nonneg (by decide) _
  have hread (i : ℕ) (hi : i ≤ j) : read current i = read table i := by
    rw [writeDown_invariant A node table hcap (by omega)]
    exact if_neg (by dsimp [j] at hi; omega)
  have hl : |left| ≤ (2 * A)^k := by
    dsimp only [left]
    cases hj : j with
    | zero => simpa [previous] using pow_nonneg (mul_nonneg (by decide : (0 : ℤ) ≤ 2) hA) k
    | succ i =>
      simpa only [previous, hread i (by omega)] using habs i
  have hr : |right| ≤ (2 * A)^k := by simpa only [right, hread j le_rfl] using habs j
  obtain ⟨hpl, hpr, hsub⟩ := update_abs_bounds k hA hx0 hxA hl hr
  have hbase : (1 : ℤ) ≤ 2 * A := by
    have hpos : 0 < A := pow_pos (by decide) _
    omega
  have hmono : (2 * A)^k ≤ (2 * A)^(k + 1) := pow_le_pow_right₀ hbase (by omega)
  have hA' : |A| ≤ (2 * A)^(k + 1) := by
    rw [abs_of_nonneg hA]
    calc
      A ≤ 2 * A := by omega
      _ = (2 * A)^1 := (pow_one _).symm
      _ ≤ (2 * A)^(k + 1) := pow_le_pow_right₀ hbase (by omega)
  have hn : |node| ≤ (2 * A)^(k + 1) := (abs_of_nonneg hx0).le.trans
    (hxA.trans ((abs_of_nonneg hA).symm.le.trans hA'))
  intro value hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact natAbs_lt_two_pow_width s (k+1) hA'
  · exact natAbs_lt_two_pow_width s (k+1) hn
  · exact natAbs_lt_two_pow_width s (k+1) (hl.trans hmono)
  · exact natAbs_lt_two_pow_width s (k+1) (hr.trans hmono)
  · exact natAbs_lt_two_pow_width s (k+1) hpl
  · exact natAbs_lt_two_pow_width s (k+1) hpr
  · exact natAbs_lt_two_pow_width s (k+1) hsub

/-- At every write of the actual run, all signed arithmetic values fit in
`nodes.size * (s+1) + 1` magnitude bits, with one further bit for the sign. -/
theorem intermediateBits_le (s : ℕ) (nodes : Array ℤ) {k t : ℕ}
    (hk : k < nodes.size) (ht : t ≤ k + 1)
    (hnodes : ∀ node ∈ nodes.toList, 0 ≤ node ∧ node ≤ (2 : ℤ)^s) :
    let A := (2 : ℤ)^s
    let node := nodes[k]
    let current := (writePrefix A node (k + 1) t (prefixTable s nodes k)).1
    let j := k + 1 - t
    let left := previous (read current) j
    let right := read current j
    ∀ value ∈ [A, node, left, right, A * left, node * right, A * left - node * right],
      value.natAbs < 2^(nodes.size*(s+1)+1) := by
  have hnode : nodes[k] ∈ nodes.toList := by
    rw [← Array.getElem_toList hk]
    exact List.getElem_mem _
  obtain ⟨hx0, hxA⟩ := hnodes _ hnode
  have hcap : k + 1 < (prefixTable s nodes k).size := by
    rw [prefixTable, rounds_size, initial_size]
    omega
  have hlocal := width_step s k t (prefixTable s nodes k) nodes[k] hcap ht hx0 hxA
    (prefixTable_abs s nodes hk.le hnodes)
  dsimp only at hlocal ⊢
  intro value hv
  exact (hlocal value hv).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))

-- A zero node changes the constant term even when the denominator is one.
#guard execute 0 #[0] = (#[0], #[0, 1], 2)

-- Ascending in-place writes would corrupt the degree-one and degree-two entries.
#guard execute 1 #[1, 2] = (#[1, 2], #[2, -6, 4], 5)

end Coconut.IntegerProductTable
