import Coconut.Prefill
import Coconut.FiniteCircuit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic

/-! The first NoPE reading block of section 5.1. Two actual rational heads read
the nonzero BOS value; their enhanced-minus-uniform output writes the fingerprint.
The head width is the square physical half-width prescribed in the paper. -/
namespace Coconut.BosRead

open scoped BigOperators
open FiniteCircuit

structure Layout (p : ℕ) where
  room : 6 ≤ p
  root : ℕ
  square : root * root = p

def slot {p : ℕ} (L : Layout p) (i : Fin 6) : Fin p := ⟨i.val, lt_of_lt_of_le i.isLt L.room⟩
def pos {p : ℕ} (L : Layout p) (i : Fin 6) : Fin p ⊕ Fin p := .inl (slot L i)
def unit {p : ℕ} (i : Fin p) : Vec p := fun j => if j = i then 1 else 0
def pulse {p : ℕ} (L : Layout p) (a : ℝ) : Vec p := fun j => if j = slot L 0 then a else 0

def raw {p : ℕ} (L : Layout p) (x : Phys p) : ℝ := x (pos L 1) + x (pos L 2) + x (pos L 3) + x (pos L 4)
def bos {p : ℕ} (L : Layout p) (x : Phys p) : ℝ := x (pos L 1)
def rawRow {p : ℕ} (L : Layout p) : (Fin p ⊕ Fin p) → ℚ :=
  basis (pos L 1) + basis (pos L 2) + basis (pos L 3) + basis (pos L 4)

theorem rawRow_dot {p : ℕ} (L : Layout p) (x : Phys p) : dot (rawRow L) x = raw L x := by
  simp [rawRow, raw]

theorem root_pos {p : ℕ} (L : Layout p) : 0 < L.root := by
  have hs := L.square
  have hr := L.room
  by_contra h
  have hz : L.root = 0 := Nat.eq_zero_of_not_pos h
  rw [hz] at hs
  omega

theorem sqrt_width {p : ℕ} (L : Layout p) : Real.sqrt (p : ℝ) = (L.root : ℝ) := by
  have he : (p : ℝ) = (L.root : ℝ) ^ 2 := by
    have hs : (L.root : ℝ) * (L.root : ℝ) = (p : ℝ) := by exact_mod_cast L.square
    nlinarith [hs]
  rw [he, Real.sqrt_sq (Nat.cast_nonneg L.root)]

def head {p : ℕ} (L : Layout p) (enhanced : Bool) : Head p p where
  width_pos := by have := L.room; omega
  WQ i := if i = slot L 0 then (if enhanced then (L.root : ℚ) else 0) • rawRow L else 0
  WK i := if i = slot L 0 then basis (pos L 1) else 0
  WV i := if i = slot L 0 then basis (pos L 1) else 0
  bQ := 0
  bK := 0
  bV := 0

theorem query_eq {p : ℕ} (L : Layout p) (e : Bool) (x : Phys p) :
    query (head L e) x = pulse L ((L.root : ℝ) * (if e then raw L x else 0)) := by
  funext i
  simp only [query, head, Pi.add_apply, Pi.zero_apply, Rat.cast_zero, add_zero]
  change dot (if i = slot L 0 then (if e then (L.root : ℚ) else 0) • rawRow L else 0) x = _
  by_cases hi : i = slot L 0 <;> cases e <;> simp [hi, pulse, rawRow_dot]

theorem born_key {p : ℕ} (L : Layout p) (e : Bool) (x : Phys p) :
    (bornKV (head L e) x).key = pulse L (bos L x) := by
  funext i
  simp only [bornKV, head, Pi.add_apply, Pi.zero_apply, Rat.cast_zero, add_zero]
  change dot (if i = slot L 0 then basis (pos L 1) else 0) x = _
  by_cases hi : i = slot L 0 <;> simp [hi, pulse, bos]

theorem born_value {p : ℕ} (L : Layout p) (e : Bool) (x : Phys p) :
    (bornKV (head L e) x).value = pulse L (bos L x) := born_key L e x

theorem born_same {p : ℕ} (L : Layout p) (x : Phys p) : bornKV (head L true) x = bornKV (head L false) x := rfl

theorem score_pulse {p : ℕ} (L : Layout p) (a b : ℝ) :
    Coconut.score (pulse L a) (pulse L b) = a * b / Real.sqrt (p : ℝ) := by
  simp [Coconut.score, pulse, mul_ite, Finset.sum_ite_eq']

theorem score_born {p : ℕ} (L : Layout p) (e : Bool) (x y : Phys p) :
    Coconut.score (query (head L e) x) (bornKV (head L e) y).key =
      (if e then raw L x else 0) * bos L y := by
  rw [query_eq, born_key, score_pulse, sqrt_width L]
  have hn : (L.root : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast root_pos L)
  field_simp

noncomputable def marker {n : ℕ} (a : ℝ) : Fin (n + 1) → ℝ := fun j => if j.val = 0 then a else 0

theorem partition_marker (n : ℕ) (a : ℝ) : partition (marker (n := n) a) = Real.exp a + n := by
  simp [partition, marker, Fin.sum_univ_succ]

/-- i=n+1 in the paper. The exp(1) is produced by softmax, not a parameter. -/
noncomputable def fingerprint (n : ℕ) : ℝ := Real.exp 1 / (Real.exp 1 + n) - 1 / ((n : ℝ) + 1)

theorem fingerprint_zero : fingerprint 0 = 0 := by simp [fingerprint]

theorem fingerprint_pos {n : ℕ} (hn : 0 < n) : 0 < fingerprint n := by
  have he : 1 < Real.exp (1 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold fingerprint
  apply sub_pos.mpr
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

/-- This formula includes the current entry in both denominators, including
n=0 where the prefix contains only BOS and the two heads agree. -/
theorem full_head_raw {p : ℕ} (L : Layout p) (e : Bool) (x : AttentionPrefix.Stream p) (n : ℕ)
    (hr : raw L (x n) = 1) (hb : ∀ j ≤ n, bos L (x j) = if j = 0 then 1 else 0) :
    AttentionPrefix.full (head L e) x n =
      pulse L (if e then Real.exp 1 / (Real.exp 1 + n) else 1 / ((n : ℝ) + 1)) := by
  have hs : (fun j : Fin (n + 1) => Coconut.score (query (head L e) (x n))
      (AttentionPrefix.bornPrefix (head L e) x (n + 1) j).key) = marker (if e then 1 else 0) := by
    funext j
    change Coconut.score (query (head L e) (x n)) (bornKV (head L e) (x j.val)).key = _
    rw [score_born, hr, hb j.val (Nat.lt_succ_iff.mp j.isLt)]
    cases e <;> by_cases hj : j.val = 0 <;> simp [marker, hj]
  have hv (j : Fin (n + 1)) : (AttentionPrefix.bornPrefix (head L e) x (n + 1) j).value =
      pulse L (if j.val = 0 then 1 else 0) := by
    exact (born_value L e (x j.val)).trans (congrArg (pulse L) (hb j.val (Nat.lt_succ_iff.mp j.isLt)))
  funext i
  simp only [AttentionPrefix.full, hs, hv]
  rw [Fin.sum_univ_succ]
  by_cases hi : i = slot L 0 <;> cases e <;>
    simp [pulse, hi, softmax, marker, partition, Fin.sum_univ_succ, add_comm]

def target {p : ℕ} (L : Layout p) : (Fin p ⊕ Fin p) → ℚ :=
  Sum.elim (fun i => if i = slot L 5 then 1 else 0) (fun i => if i = slot L 5 then -1 else 0)

def parameters {p r : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) : AttentionBlock.Parameters p 2 p r where
  physical_pos := by have := L.room; omega
  head_count_pos := by decide
  eps := eps
  eps_pos := heps
  heads a := if a = 0 then head L false else head L true
  WO i j := (if j.1 = 0 then (-1 : ℚ) else 1) * (if j.2 = slot L 0 then target L i else 0)
  bO := 0
  W1 := firstWeights 0
  b1 := 0
  W2 := secondWeights K 1 0
  b2 := 0

theorem mix_eq {p r : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (a : Fin 2 → Vec p) :
    AttentionBlock.mix (parameters (r := r) L eps K heps) a =
      (a 1 (slot L 0) - a 0 (slot L 0)) • pair (unit (slot L 5)) := by
  funext i
  cases i <;> simp [AttentionBlock.mix, parameters, qmul, Fintype.sum_prod_type,
    Fin.sum_univ_two, target, pair, unit, mul_ite] <;>
    split_ifs <;> simp [apply_ite, ite_mul, Finset.sum_ite_eq'] <;> ring

theorem ffn_eq {p r : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (x : Phys p) :
    AttentionBlock.feedForward (parameters (r := r) L eps K heps) x = ffn K 1 (0 : Matrix (Fin r) (Fin p) ℚ) 0 x := by
  simp [AttentionBlock.feedForward, parameters, ffn]
  rfl

theorem finish_eq {p r : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (x : Phys p) (a : Fin 2 → Vec p) :
    AttentionBlock.finish (parameters (r := r) L eps K heps) x a =
      computationBlock eps K 1 (0 : Matrix (Fin r) (Fin p) ℚ) 0
        (x + (a 1 (slot L 0) - a 0 (slot L 0)) • pair (unit (slot L 5))) := by
  simp only [AttentionBlock.finish, mix_eq, ffn_eq, computationBlock, add_zero]
  rfl

theorem raw_block {p r : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (x : AttentionPrefix.Stream p) (n : ℕ) (hr : raw L (x n) = 1)
    (hb : ∀ j ≤ n, bos L (x j) = if j = 0 then 1 else 0) :
    AttentionBlock.full (parameters (r := r) L eps K heps) x n =
      computationBlock eps K 1 (0 : Matrix (Fin r) (Fin p) ℚ) 0
        (x n + fingerprint n • pair (unit (slot L 5))) := by
  unfold AttentionBlock.full
  rw [finish_eq]
  simp only [parameters, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [full_head_raw L true x n hr hb, full_head_raw L false x n hr hb]
  rfl

end Coconut.BosRead
