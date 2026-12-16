import Coconut.UnifiedMask

/-! The checked READY rows are compiled into the disjoint second work bank.
The first ten BOOT/SAMPLE corrections survive every READY ordinary group. -/
namespace Coconut.UnifiedReady

open FiniteCircuit SampleSlots ReadySlots

def group {p : ℕ} (L : UnifiedSlots.Layout p) (i : Index L.base) : Groups.Group p 2 where
  A j := if j = UnifiedSlots.work L i then 0 else basis j
  C j := if j = 0 then ReadyOrdinary.positive L.base i else ReadyOrdinary.negative L.base i
  D j := if j = UnifiedSlots.work L i then (1 / 2 : ℚ) • basis 0 - (1 / 2 : ℚ) • basis 1 else 0

theorem group_eval {p : ℕ} (L : UnifiedSlots.Layout p) (v : Vec p) (i : Index L.base) :
    Groups.eval (group L i) v = Function.update v (UnifiedSlots.work L i) (ReadyOrdinary.gate L.base v i) := by
  funext j
  change dot ((group L i).A j) v + dot ((group L i).D j) (fun k => relu (dot ((group L i).C k) v)) = _
  by_cases hj : j = UnifiedSlots.work L i
  · subst j
    simp only [group, dot_zero, dot_sub, dot_smul, dot_basis, Fin.reduceEq, ite_false, ite_true,
      Function.update_self, ReadyOrdinary.positive, ReadyOrdinary.negative, dot_add, dot_neg, ReadyOrdinary.dot_delta]
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    unfold ReadyOrdinary.gate
    ring
  · simp [group, hj]

theorem group_before {p : ℕ} (L : UnifiedSlots.Layout p) (v : Vec p) (i : Index L.base) (j : Fin p)
    (hj : j.val < width L.base + 10) : Groups.eval (group L i) v j = v j := by
  rw [group_eval, Function.update_of_ne (UnifiedSlots.before_work L j hj i)]

theorem run_before {p : ℕ} (L : UnifiedSlots.Layout p) (xs : List (Index L.base)) (v : Vec p) (j : Fin p)
    (hj : j.val < width L.base + 10) : Groups.run (xs.map (group L)) v j = v j := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons, Groups.run, ih, group_before L v i j hj]

theorem run_work {p : ℕ} (L : UnifiedSlots.Layout p) (xs : List (Index L.base)) (v : Vec p) (i : Index L.base) :
    Groups.run (xs.map (group L)) v (UnifiedSlots.work L i) =
      if i ∈ xs then ReadyOrdinary.gate L.base v i else v (UnifiedSlots.work L i) := by
  induction xs generalizing v with
  | nil => simp [Groups.run]
  | cons j xs ih =>
    simp only [List.map_cons, Groups.run, ih]
    rw [ReadyOrdinary.gate_congr L.base (Groups.eval (group L j) v) v
      (fun k hk => group_before L v j k (by omega)) i, group_eval]
    by_cases he : i = j
    · subst j; simp
    · by_cases hmem : i ∈ xs <;> simp [hmem, he, Function.update_of_ne, UnifiedSlots.work_inj]

def groups {p : ℕ} (L : UnifiedSlots.Layout p) : List (Groups.Group p 2) := (List.finRange (width L.base)).map (group L)

theorem fixed_groups {p : ℕ} (L : UnifiedSlots.Layout p) : (groups L).length = width L.base := by simp [groups]
theorem groups_before {p : ℕ} (L : UnifiedSlots.Layout p) (v : Vec p) (j : Fin p) (hj : j.val < width L.base + 10) :
    Groups.run (groups L) v j = v j := run_before L _ v j hj
theorem groups_work {p : ℕ} (L : UnifiedSlots.Layout p) (v : Vec p) (i : Index L.base) :
    Groups.run (groups L) v (UnifiedSlots.work L i) = ReadyOrdinary.gate L.base v i := by
  rw [groups, run_work, if_pos (List.mem_finRange i)]

theorem groups_old_work {p : ℕ} (L : UnifiedSlots.Layout p) (v : Vec p) (i : Fin 10) :
    Groups.run (groups L) v (SampleSlots.work L.base.base i) = v (SampleSlots.work L.base.base i) := by
  apply groups_before
  rw [SampleSlots.work_index]
  change width L.base + i.val < width L.base + 10
  omega

theorem run_wait_clean {p : ℕ} (L : UnifiedSlots.Layout p) (xs : List (Index L.base)) (v : Vec p)
    (hv : WaitClock.Box v) (hh : v (reg L.base.base 0) = 1) (hI : v (reg L.base.base 10) = 1)
    (hw : WaitClock.Clean L.base.base v) : Groups.run (xs.map (group L)) v = v := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, Groups.run]
    rw [group_eval, ReadyOrdinary.gate_wait L.base v i hv hh hI]
    have hz : v (UnifiedSlots.work L i) = 0 := hw _ (by rw [UnifiedSlots.work_index]; change width L.base ≤ width L.base + 10 + i.val; omega)
    rw [← hz, Function.update_eq_self, ih]

theorem gate_off {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (i : Index L)
    (hv : WaitClock.Box v) (hh : v (reg L.base 0) = 1) (hr : v (ready L) = 0) (hI : v (reg L.base 10) = 0) :
    ReadyOrdinary.gate L v i = 0 := by
  have hb := ReadyReset.reset_box L v (hv _) (hv _) (hv _) (fun j _ => hv j)
  have hx := hv (persistent L i)
  have hm := hb (persistent L i)
  have hp : ReadyReset.reset L v (persistent L i) - v (persistent L i) + 2 * v (ready L) - 2 * v (reg L.base 0) - 6 * v (reg L.base 10) ≤ 0 := by rw [hh, hr, hI]; linarith [hx.1, hm.2]
  have hn : -(ReadyReset.reset L v (persistent L i) - v (persistent L i)) + 2 * v (ready L) - 2 * v (reg L.base 0) - 6 * v (reg L.base 10) ≤ 0 := by rw [hh, hr, hI]; linarith [hx.2, hm.1]
  rw [ReadyOrdinary.gate, relu_of_nonpos hp, relu_of_nonpos hn]
  norm_num

end Coconut.UnifiedReady
