import Coconut.PrepareSource

/-! Every source branch is actually compiled into two-ReLU ordinary groups.
All five branch corrections share one new work coordinate per persistent
row; the first group clears it, later groups add their gated correction. -/
namespace Coconut.PrepareOrdinary

open PrepareSlots PrepareSource SampleSlots FiniteCircuit

def delta {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (i : Index L) : Fin p → ℚ :=
  matrix L k i - basis (persistent L i)
def shift {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) : Fin p → ℚ :=
  (2 : ℚ) • basis (PrepareSlots.pc L (phase k)) - (2 : ℚ) • basis (reg (sl L) 0) -
    (2 : ℚ) • basis (ReadySlots.ready (rl L)) - (8 : ℚ) • basis (reg (sl L) 10)
noncomputable def gate {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (i : Index L) : ℝ :=
  (relu (target L k v (persistent L i) - v (persistent L i) + dot (shift L k) v) -
   relu (-(target L k v (persistent L i) - v (persistent L i)) + dot (shift L k) v)) / 2

theorem dot_shift {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) :
    dot (shift L k) v = 2 * v (PrepareSlots.pc L (phase k)) - 2 * v (reg (sl L) 0) -
      2 * v (ReadySlots.ready (rl L)) - 8 * v (reg (sl L) 10) := by simp [shift]
theorem dot_delta {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (i : Index L) :
    dot (delta L k i) v = target L k v (persistent L i) - v (persistent L i) := by rw [delta, dot_sub, matrix_eval, dot_basis]

def Disabled {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) : Prop :=
  (v (PrepareSlots.pc L (phase k)) = 0 ∧ v (ReadySlots.ready (rl L)) = 0 ∧ v (reg (sl L) 10) = 0) ∨
  (v (ReadySlots.ready (rl L)) = 1 ∧ v (reg (sl L) 10) = 0) ∨ v (reg (sl L) 10) = 1

theorem gate_off {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (i : Index L)
    (hv : WaitClock.Box v) (hh : v (reg (sl L) 0) = 1) (hd : Disabled L k v) : gate L k v i = 0 := by
  have ht := target_box L k v hv (persistent L i)
  have hx := hv (persistent L i)
  have hs : dot (shift L k) v ≤ -2 := by
    rw [dot_shift, hh]
    rcases hd with ⟨hp, hr, hI⟩ | ⟨hr, hI⟩ | hI
    · rw [hp, hr, hI]; norm_num
    · rw [hr, hI]; linarith [(hv (PrepareSlots.pc L (phase k))).2]
    · rw [hI]; linarith [(hv (PrepareSlots.pc L (phase k))).2, (hv (ReadySlots.ready (rl L))).1]
  rw [gate, relu_of_nonpos (by linarith : target L k v (persistent L i) - v (persistent L i) + dot (shift L k) v ≤ 0),
    relu_of_nonpos (by linarith : -(target L k v (persistent L i) - v (persistent L i)) + dot (shift L k) v ≤ 0)]
  norm_num

theorem gate_on {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (i : Index L)
    (hh : v (reg (sl L) 0) = 1) (hp : v (PrepareSlots.pc L (phase k)) = 1)
    (hr : v (ReadySlots.ready (rl L)) = 0) (hI : v (reg (sl L) 10) = 0) :
    gate L k v i = (target L k v (persistent L i) - v (persistent L i)) / 2 := by
  have hs : dot (shift L k) v = 0 := by rw [dot_shift, hh, hp, hr, hI]; norm_num
  rw [gate, hs, add_zero, add_zero, relu_sub_neg]

theorem gate_congr {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v w : Vec p)
    (he : ∀ j : Fin p, j.val < width L → v j = w j) (i : Index L) : gate L k v i = gate L k w i := by
  simp only [gate, dot_shift]
  rw [target_congr L k v w he, he _ i.isLt, he _ (PrepareSlots.pc_before L _),
    he (reg (sl L) 0) (reg_before _ 0),
    he (ReadySlots.ready (rl L)) (ReadySlots.control_before _ _), he (reg (sl L) 10) (reg_before _ 10)]

def group {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (i : Index L) : Groups.Group p 2 where
  A j := if j = PrepareSlots.work L i ∧ k = 0 then 0 else basis j
  C j := if j = 0 then delta L k i + shift L k else -delta L k i + shift L k
  D j := if j = PrepareSlots.work L i then (1 / 2 : ℚ) • basis 0 - (1 / 2 : ℚ) • basis 1 else 0

theorem group_eval {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (i : Index L) :
    Groups.eval (group L k i) v = Function.update v (PrepareSlots.work L i)
      ((if k = 0 then 0 else v (PrepareSlots.work L i)) + gate L k v i) := by
  funext j
  change dot ((group L k i).A j) v + dot ((group L k i).D j) (fun a => relu (dot ((group L k i).C a) v)) = _
  by_cases hj : j = PrepareSlots.work L i
  · subst j
    simp only [group, true_and, dot_sub, dot_smul, dot_basis, Fin.reduceEq, ite_true, ite_false,
      dot_add, dot_neg, dot_delta, Function.update_self]
    split_ifs <;> simp only [dot_zero, dot_basis] <;> norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    all_goals unfold gate; ring
  · simp [group, hj]

theorem gate_update {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (i j : Index L) (x : ℝ) :
    gate L k (Function.update v (PrepareSlots.work L i) x) j = gate L k v j := by
  apply gate_congr
  intro a ha
  exact Function.update_of_ne (PrepareSlots.before_work L a (by omega) i) _ _

noncomputable def total {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (i : Index L) : ℝ :=
  gate L 0 v i + gate L 1 v i + gate L 2 v i + gate L 3 v i + gate L 4 v i
def coordinate {p : ℕ} (L : PrepareSlots.Layout p) (i : Index L) : List (Groups.Group p 2) :=
  [group L 0 i, group L 1 i, group L 2 i, group L 3 i, group L 4 i]

theorem coordinate_eval {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (i : Index L) :
    Groups.run (coordinate L i) v = Function.update v (PrepareSlots.work L i) (total L v i) := by
  simp only [coordinate, Groups.run, group_eval, gate_update]
  norm_num only [Fin.reduceEq, ite_true, ite_false, zero_add]
  funext j
  by_cases he : j = PrepareSlots.work L i <;> simp [he, total]

theorem total_congr {p : ℕ} (L : PrepareSlots.Layout p) (v w : Vec p)
    (he : ∀ j : Fin p, j.val < width L → v j = w j) (i : Index L) : total L v i = total L w i := by
  simp only [total, gate_congr L _ v w he]

theorem run_before {p : ℕ} (L : PrepareSlots.Layout p) (xs : List (Index L)) (v : Vec p) (j : Fin p)
    (hj : j.val < 2 * width L + 10) : Groups.run (xs.flatMap (coordinate L)) v j = v j := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.flatMap_cons, Groups.run_append, coordinate_eval, ih]
    exact Function.update_of_ne (PrepareSlots.before_work L j hj i) _ _

theorem run_work {p : ℕ} (L : PrepareSlots.Layout p) (xs : List (Index L)) (v : Vec p) (i : Index L) :
    Groups.run (xs.flatMap (coordinate L)) v (PrepareSlots.work L i) =
      if i ∈ xs then total L v i else v (PrepareSlots.work L i) := by
  induction xs generalizing v with
  | nil => simp [Groups.run]
  | cons j xs ih =>
    simp only [List.flatMap_cons, Groups.run_append, coordinate_eval, ih]
    have ht : total L (Function.update v (PrepareSlots.work L j) (total L v j)) i = total L v i :=
      total_congr L _ _ (fun a ha => Function.update_of_ne (PrepareSlots.before_work L a (by omega) j) _ _) i
    rw [ht]
    by_cases he : i = j
    · subst j; simp
    · by_cases hm : i ∈ xs <;> simp [he, hm, Function.update_of_ne, PrepareSlots.work_inj]

def groups {p : ℕ} (L : PrepareSlots.Layout p) := (List.finRange (width L)).flatMap (coordinate L)
theorem groups_work {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (i : Index L) :
    Groups.run (groups L) v (PrepareSlots.work L i) = total L v i := by rw [groups, run_work, if_pos (List.mem_finRange i)]
theorem groups_before {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (j : Fin p) (hj : j.val < 2 * width L + 10) :
    Groups.run (groups L) v j = v j := run_before L _ v j hj
theorem fixed_groups {p : ℕ} (L : PrepareSlots.Layout p) : (groups L).length = 5 * width L := by
  simp [groups, coordinate, List.length_flatMap, List.sum_replicate, Nat.mul_comm]

theorem total_off {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (i : Index L) (hv : WaitClock.Box v)
    (hh : v (reg (sl L) 0) = 1) (hd : ∀ k, Disabled L k v) : total L v i = 0 := by
  simp [total, gate_off L _ v i hv hh (hd _)]

end Coconut.PrepareOrdinary
