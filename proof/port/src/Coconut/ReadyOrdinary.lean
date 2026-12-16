import Coconut.ReadyReset

/-! A generated serial list of two-ReLU rational groups writes only compiler
corrections. The old READY and I flags are unchanged until the shared commit. -/
namespace Coconut.ReadyOrdinary

open ReadySlots ReadyReset SampleSlots FiniteCircuit

def delta {p : ℕ} (L : ReadySlots.Layout p) (i : Index L) : Fin p → ℚ :=
  matrix L (persistent L i) - basis (persistent L i)
def positive {p : ℕ} (L : ReadySlots.Layout p) (i : Index L) : Fin p → ℚ :=
  delta L i + (2 : ℚ) • basis (ready L) - (2 : ℚ) • basis (reg L.base 0) - (6 : ℚ) • basis (reg L.base 10)
def negative {p : ℕ} (L : ReadySlots.Layout p) (i : Index L) : Fin p → ℚ :=
  -delta L i + (2 : ℚ) • basis (ready L) - (2 : ℚ) • basis (reg L.base 0) - (6 : ℚ) • basis (reg L.base 10)

noncomputable def gate {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (i : Index L) : ℝ :=
  (relu (reset L v (persistent L i) - v (persistent L i) + 2 * v (ready L) - 2 * v (reg L.base 0) - 6 * v (reg L.base 10)) -
   relu (-(reset L v (persistent L i) - v (persistent L i)) + 2 * v (ready L) - 2 * v (reg L.base 0) - 6 * v (reg L.base 10))) / 2

def group {p : ℕ} (L : ReadySlots.Layout p) (i : Index L) : Groups.Group p 2 where
  A j := if j = ReadySlots.work L i then 0 else basis j
  C j := if j = 0 then positive L i else negative L i
  D j := if j = ReadySlots.work L i then (1 / 2 : ℚ) • basis 0 - (1 / 2 : ℚ) • basis 1 else 0

theorem dot_delta {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (i : Index L) :
    dot (delta L i) v = reset L v (persistent L i) - v (persistent L i) := by
  rw [delta, dot_sub, dot_basis]
  exact congrArg (fun x => x - v (persistent L i)) (congrFun (matrix_eval L v) (persistent L i))

theorem group_eval {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (i : Index L) :
    Groups.eval (group L i) v = Function.update v (ReadySlots.work L i) (gate L v i) := by
  funext j
  change dot ((group L i).A j) v + dot ((group L i).D j) (fun k => relu (dot ((group L i).C k) v)) = _
  by_cases hj : j = ReadySlots.work L i
  · subst j
    simp only [group, dot_zero, dot_sub, dot_smul, dot_basis, Fin.reduceEq, ite_false, ite_true,
      Function.update_self, positive, negative, dot_add, dot_neg, dot_delta]
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    unfold gate
    ring
  · simp [group, hj]

theorem reset_congr {p : ℕ} (L : ReadySlots.Layout p) (v w : Vec p)
    (he : ∀ j : Fin p, j.val < width L → v j = w j) : reset L v = reset L w := by
  funext j
  simp only [reset]
  split_ifs with h hs
  · exact he _ (reg_before L.base 0)
  · exact he j (shadow_before L j hs)
  · rw [he _ (qprep_before L)]
  · exact he _ (seedprep_before L)
  · rfl

theorem gate_congr {p : ℕ} (L : ReadySlots.Layout p) (v w : Vec p)
    (he : ∀ j : Fin p, j.val < width L → v j = w j) (i : Index L) : gate L v i = gate L w i := by
  unfold gate
  have hr : (ready L).val < width L := control_before L _
  rw [reset_congr L v w he, he _ i.isLt, he (ready L) hr,
    he _ (reg_before L.base 0), he _ (reg_before L.base 10)]

theorem group_before {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (i : Index L) (j : Fin p)
    (hj : j.val < width L) : Groups.eval (group L i) v j = v j := by
  rw [group_eval, Function.update_of_ne (ReadySlots.before_work L j hj i)]

theorem run_before {p : ℕ} (L : ReadySlots.Layout p) (xs : List (Index L)) (v : Vec p) (j : Fin p)
    (hj : j.val < width L) : Groups.run (xs.map (group L)) v j = v j := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, Groups.run]
    rw [ih, group_before L v i j hj]

theorem run_work {p : ℕ} (L : ReadySlots.Layout p) (xs : List (Index L)) (v : Vec p) (i : Index L) :
    Groups.run (xs.map (group L)) v (ReadySlots.work L i) =
      if i ∈ xs then gate L v i else v (ReadySlots.work L i) := by
  induction xs generalizing v with
  | nil => simp [Groups.run]
  | cons j xs ih =>
    simp only [List.map_cons, Groups.run, ih]
    rw [gate_congr L (Groups.eval (group L j) v) v (fun k hk => group_before L v j k hk) i, group_eval]
    by_cases he : i = j
    · subst j; simp
    · by_cases hmem : i ∈ xs <;> simp [hmem, he, Function.update_of_ne, ReadySlots.work_inj]

def groups {p : ℕ} (L : ReadySlots.Layout p) : List (Groups.Group p 2) := (List.finRange (width L)).map (group L)

theorem fixed_groups {p : ℕ} (L : ReadySlots.Layout p) : (groups L).length = width L := by simp [groups]
theorem groups_before {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (j : Fin p) (hj : j.val < width L) :
    Groups.run (groups L) v j = v j := run_before L _ v j hj
theorem groups_work {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (i : Index L) :
    Groups.run (groups L) v (ReadySlots.work L i) = gate L v i := by
  rw [groups, run_work, if_pos (List.mem_finRange i)]

theorem gate_ready {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (i : Index L)
    (hh : v (reg L.base 0) = 1) (hr : v (ready L) = 1) (hI : v (reg L.base 10) = 0) :
    gate L v i = (reset L v (persistent L i) - v (persistent L i)) / 2 := by
  simp only [gate, hh, hr, hI, mul_one, mul_zero, sub_zero]
  rw [add_sub_cancel_right, add_sub_cancel_right, relu_sub_neg]

theorem gate_wait {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (i : Index L)
    (hv : WaitClock.Box v) (hh : v (reg L.base 0) = 1) (hI : v (reg L.base 10) = 1) : gate L v i = 0 := by
  have hb := reset_box L v (hv _) (hv _) (hv _) (fun j _ => hv j)
  have hx := hv (persistent L i)
  have hm := hb (persistent L i)
  have hr := hv (ready L)
  have hp : reset L v (persistent L i) - v (persistent L i) + 2 * v (ready L) - 2 * v (reg L.base 0) - 6 * v (reg L.base 10) ≤ 0 := by rw [hh, hI]; linarith [hx.1, hx.2, hm.1, hm.2, hr.2]
  have hn : -(reset L v (persistent L i) - v (persistent L i)) + 2 * v (ready L) - 2 * v (reg L.base 0) - 6 * v (reg L.base 10) ≤ 0 := by rw [hh, hI]; linarith [hx.1, hx.2, hm.1, hm.2, hr.2]
  rw [gate, relu_of_nonpos hp, relu_of_nonpos hn]
  norm_num

end Coconut.ReadyOrdinary
