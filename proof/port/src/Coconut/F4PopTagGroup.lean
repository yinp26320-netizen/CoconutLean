import Coconut.Groups
import Coconut.F4EncodedPopMargin
import Mathlib.Algebra.BigOperators.Fin

/-! A single fixed rational computation group detects the binary glyph.
The two tag slots are overwritten, not incremented. The logical unit is
explicit: the physical input still has a common positive carrier. -/
namespace Coconut.F4PopTagGroup
open Coconut
open scoped BigOperators

structure Layout (p : ℕ) where
  unit : Fin p
  stack : Fin p
  zero : Fin p
  one : Fin p
  distinct : zero ≠ one
  unit_zero : unit ≠ zero
  unit_one : unit ≠ one
  unit_stack : unit ≠ stack
  stack_zero : stack ≠ zero
  stack_one : stack ≠ one

def offset (k : Fin 6) : ℚ :=
  if k.val = 0 then -2 else if k.val = 1 then -3 else if k.val = 2 then -6
  else if k.val = 3 then -7 else if k.val = 4 then -10 else -11

def gate (l : Layout p) : Groups.Group p 6 where
  A i j := if i = l.zero ∨ i = l.one then 0 else if j = i then 1 else 0
  C k j := (if j = l.stack then 40 else 0) + (if j = l.unit then offset k else 0)
  D i k := if i = l.zero then
    (if k.val = 0 ∨ k.val = 3 then 1 else if k.val = 1 ∨ k.val = 2 then -1 else 0)
    else if i = l.one then
    (if k.val = 2 ∨ k.val = 5 then 1 else if k.val = 3 ∨ k.val = 4 then -1 else 0)
    else 0

private theorem sparse_sum (i : Fin p) (a : ℚ) (v : Vec p) :
    (∑ j : Fin p, ((if j = i then a else 0 : ℚ) : ℝ) * v j) = (a : ℝ) * v i := by
  calc
    _ = ∑ j : Fin p, if j = i then (a : ℝ) * v j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · simp only [if_pos h]
      · simp only [if_neg h, Rat.cast_zero, zero_mul]
    _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem affine (l : Layout p) (v : Vec p) (k : Fin 6) :
    qmul (gate l).C v k = 40 * v l.stack + (offset k : ℝ) * v l.unit := by
  simp only [gate, qmul, Rat.cast_add, add_mul, Finset.sum_add_distrib, sparse_sum]
  norm_num

noncomputable def tagging (l : Layout p) (v : Vec p) : Vec p := fun i =>
  let T := fun k => F4EncodedPopMargin.threshold k (v l.stack)
  if i = l.zero then T 1 - T 2 else if i = l.one then T 2 - T 3 else v i

theorem eval_gate (l : Layout p) (v : Vec p) (hu : v l.unit = 1) :
    Groups.eval (gate l) v = tagging l v := by
  funext i
  simp only [Groups.eval, source, Pi.add_apply, tagging]
  have hA : qmul (gate l).A v i =
      if i = l.zero ∨ i = l.one then 0 else v i := by
    by_cases h : i = l.zero ∨ i = l.one
    · simp only [qmul, gate, if_pos h, Rat.cast_zero, zero_mul, Finset.sum_const_zero]
    · simp only [qmul, gate, if_neg h, sparse_sum, Rat.cast_one, one_mul]
  rw [hA]
  have hC : qmul (gate l).C v = fun k => 40 * v l.stack + (offset k : ℝ) := by
    funext k
    rw [affine, hu, mul_one]
  rw [hC]
  change _ + (∑ k : Fin 6, ((gate l).D i k : ℝ) *
    relu (40 * v l.stack + (offset k : ℝ))) = _
  by_cases hz : i = l.zero
  · subst i
    simp only [true_or, ↓reduceIte, zero_add]
    norm_num [gate, offset, Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, F4EncodedPopMargin.threshold, clip]
    ring_nf
  · by_cases ho : i = l.one
    · subst i
      simp only [hz, false_or, ↓reduceIte, zero_add]
      norm_num [gate, hz, offset, Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, F4EncodedPopMargin.threshold, clip]
      ring_nf
    · simp [gate, hz, ho]

theorem preserves (l : Layout p) (v : Vec p) (hu : v l.unit = 1)
    (i : Fin p) (hz : i ≠ l.zero) (ho : i ≠ l.one) :
    Groups.eval (gate l) v i = v i := by
  rw [eval_gate l v hu]
  simp [tagging, hz, ho]

/-- Throughout the qualified perturbation interval the written tags are exact. -/
theorem binary_tags (l : Layout p) (v : Vec p) (hu : v l.unit = 1)
    (bits : List Bool) {e : ℝ} (he : |e| ≤ 1/180)
    (hs : v l.stack = F4EncodedPopGate.encode bits + e) :
    (Groups.eval (gate l) v l.zero, Groups.eval (gate l) v l.one) =
      match bits with
      | [] => (0, 0)
      | false :: _ => (1, 0)
      | true :: _ => (0, 1) := by
  have ht (k : ℕ) := F4EncodedPopMargin.threshold_error k
    (bits.map F4EncodedPopGate.glyph) he
  simp only [eval_gate l v hu, tagging, l.distinct.symm, ↓reduceIte, hs]
  unfold F4EncodedPopGate.encode
  rw [ht 1, ht 2, ht 3]
  cases bits with
  | nil => norm_num [Stack.top]
  | cons b tail => cases b <;> norm_num [Stack.top, F4EncodedPopGate.glyph]

theorem standard (l : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (heads : ℕ → Head p d) (past : ℕ → Cache t d) (j : ℕ)
    (v : Vec p) (hu : v l.unit = 1) {c : ℝ} (hc : 0 < c) :
    (Groups.runStandard eps K heads past [gate l] j (c • pair v)).1 =
      Groups.runScale eps K [gate l] c v • pair (tagging l v) := by
  rw [Groups.runStandard_pair (Nat.zero_lt_of_lt l.unit.isLt) eps K heps hK heads past _ j hc]
  change _ • pair (Groups.eval (gate l) v) = _
  rw [eval_gate l v hu]

end Coconut.F4PopTagGroup
