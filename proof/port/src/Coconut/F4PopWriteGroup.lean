import Coconut.F4PopTagGroup

/-! Read the two scratch tags produced by the preceding group. The zero-tag
slot is overwritten with the active flag; the one-tag slot remains the digit.
Both groups have six extra ridge slots and therefore the same FFN width. -/
namespace Coconut.F4PopWriteGroup
open Coconut
open scoped BigOperators

structure Layout (p : ℕ) where
  tags : F4PopTagGroup.Layout p
  source : Fin p
  accum : Fin p
  source_unit : source ≠ tags.unit
  source_stack : source ≠ tags.stack
  source_zero : source ≠ tags.zero
  source_one : source ≠ tags.one
  accum_unit : accum ≠ tags.unit
  accum_stack : accum ≠ tags.stack
  accum_zero : accum ≠ tags.zero
  accum_one : accum ≠ tags.one
  source_accum : source ≠ accum

private def spike (i : Fin p) (a : ℚ) (j : Fin p) : ℚ :=
  if j = i then a else 0

private theorem spike_sum (i : Fin p) (a : ℚ) (v : Vec p) :
    (∑ j : Fin p, (spike i a j : ℝ) * v j) = (a : ℝ) * v i := by
  calc
    _ = ∑ j : Fin p, if j = i then (a : ℝ) * v j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · simp only [spike, if_pos h]
      · simp only [spike, if_neg h, Rat.cast_zero, zero_mul]
    _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

def write (l : Layout p) : Groups.Group p 6 where
  A i j :=
    if i = l.tags.stack then
      spike l.tags.stack 10 j - spike l.tags.zero 1 j - spike l.tags.one 2 j
    else if i = l.tags.zero then spike l.tags.zero 1 j + spike l.tags.one 1 j
    else spike i 1 j
  C k j :=
    if k = 0 then spike l.source 1 j + spike l.tags.one 1 j - spike l.tags.unit 1 j
    else if k = 1 then
      spike l.accum 1 j + spike l.tags.zero 1 j + spike l.tags.one 1 j - spike l.tags.unit 1 j
    else 0
  D i k := if i = l.accum then spike 0 (1/2) k - spike 1 (1/2) k else 0

noncomputable def written (l : Layout p) (v : Vec p) : Vec p := fun i =>
  if i = l.tags.stack then 10*v l.tags.stack - v l.tags.zero - 2*v l.tags.one
  else if i = l.tags.zero then v l.tags.zero + v l.tags.one
  else if i = l.accum then
    v i + (relu (v l.source + v l.tags.one - v l.tags.unit) -
      relu (v i + v l.tags.zero + v l.tags.one - v l.tags.unit))/2
  else v i

theorem eval_write (l : Layout p) (v : Vec p) :
    Groups.eval (write l) v = written l v := by
  have hc0 : qmul (write l).C v 0 = v l.source + v l.tags.one - v l.tags.unit := by
    simp only [qmul, write, ↓reduceIte, Rat.cast_add, Rat.cast_sub, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, spike_sum, Rat.cast_one, one_mul]
  have hc1 : qmul (write l).C v 1 =
      v l.accum + v l.tags.zero + v l.tags.one - v l.tags.unit := by
    simp only [qmul, write, if_neg (by decide : (1:Fin 6) ≠ 0), ↓reduceIte,
      Rat.cast_add, Rat.cast_sub, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, spike_sum, Rat.cast_one, one_mul]
  funext i
  simp only [Groups.eval, source, Pi.add_apply, written]
  have hA : qmul (write l).A v i =
      if i = l.tags.stack then 10*v l.tags.stack - v l.tags.zero - 2*v l.tags.one
      else if i = l.tags.zero then v l.tags.zero + v l.tags.one else v i := by
    by_cases hs : i = l.tags.stack
    · simp only [qmul, write, if_pos hs, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, spike_sum]
      norm_num
    · by_cases hz : i = l.tags.zero
      · simp only [qmul, write, if_neg hs, if_pos hz, Rat.cast_add, add_mul,
          Finset.sum_add_distrib, spike_sum, Rat.cast_one, one_mul]
      · simp only [qmul, write, if_neg hs, if_neg hz, spike_sum, Rat.cast_one, one_mul]
  rw [hA]
  by_cases hy : i = l.accum
  · subst i
    simp only [l.accum_stack, l.accum_zero, ↓reduceIte]
    have hD (u : Vec 6) : qmul (write l).D u l.accum =
        (1/2 : ℝ) * u 0 - (1/2 : ℝ) * u 1 := by
      simp only [qmul, write, ↓reduceIte, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib,
        spike_sum, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    rw [hD]
    change _ + (1/2 * relu (qmul (write l).C v 0) -
      1/2 * relu (qmul (write l).C v 1)) = _
    rw [hc0, hc1]
    ring
  · simp only [qmul, write, if_neg hy, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]

def program (l : Layout p) : List (Groups.Group p 6) :=
  [F4PopTagGroup.gate l.tags, write l]

noncomputable def decode (l : Layout p) (v : Vec p) : F4EncodedPopGate.Output :=
  ⟨v l.tags.stack, v l.tags.one, v l.tags.zero, v l.accum⟩

theorem program_output (l : Layout p) (v : Vec p) (hu : v l.tags.unit = 1) :
    decode l (Groups.run (program l) v) =
      F4EncodedPopMargin.run (v l.tags.stack) (v l.source) (v l.accum) := by
  simp only [program, Groups.run, eval_write, F4PopTagGroup.eval_gate l.tags v hu]
  simp only [decode, written, F4PopTagGroup.tagging, F4EncodedPopMargin.run,
    l.tags.stack_zero, l.tags.stack_one, l.tags.distinct.symm,
    l.tags.stack_zero.symm, l.tags.stack_one.symm, l.accum_stack, l.accum_zero,
    l.accum_one, l.accum_one.symm, l.source_zero, l.source_one, l.tags.unit_zero,
    l.tags.unit_one, hu, ↓reduceIte, add_assoc]

theorem preserves (l : Layout p) (v : Vec p) (hu : v l.tags.unit = 1)
    (i : Fin p) (hs : i ≠ l.tags.stack) (hz : i ≠ l.tags.zero) (ho : i ≠ l.tags.one)
    (hy : i ≠ l.accum) : Groups.run (program l) v i = v i := by
  simp [program, Groups.run, eval_write, written, hs, hz, hy,
    F4PopTagGroup.preserves l.tags v hu i hz ho]

theorem standard (l : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (heads : ℕ → Head p d) (past : ℕ → Cache t d) (j : ℕ)
    (v : Vec p) (hu : v l.tags.unit = 1) {c : ℝ} (hc : 0 < c) :
    let w := Groups.run (program l) v
    let c' := Groups.runScale eps K (program l) c v
    let out := Groups.runStandard eps K heads past (program l) j (c • pair v)
    0 < c' ∧ out.1 = c' • pair w ∧ out.2.length = 2 ∧
      decode l w = F4EncodedPopMargin.run (v l.tags.stack) (v l.source) (v l.accum) := by
  exact ⟨Groups.runScale_pos eps K heps hK _ hc v,
    Groups.runStandard_pair (Nat.zero_lt_of_lt l.tags.unit.isLt) eps K heps hK heads past _ j hc v,
    Groups.runStandard_cache_count eps K heads past _ j _,
    program_output l v hu⟩

end Coconut.F4PopWriteGroup
