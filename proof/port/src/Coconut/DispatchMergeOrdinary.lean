import Coconut.DispatchProgram
import Coconut.ReturnBudget

/-! Accumulating dispatch corrections for the existing Return bank.
The delta subtracts the actual pending Return commit, rather than identity.
When selected, the old work value cancels and becomes a Seed-relative
replacement correction. When disabled, the old Return correction survives.
Only nonzero indices are generated, so work0 can hold the selector. -/
namespace Coconut.DispatchMergeOrdinary

open ReturnSlots FiniteCircuit

def delta {p : ℕ} (L : Layout p) (q : Fin 15) (i : Index L) : Fin p → ℚ :=
  DispatchSource.matrix L 3 q (persistent L i) - (ReturnCommit.commit L).A (persistent L i)
def budget {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (i : Index L) : ℚ :=
  1 + UnifiedMask.budget (delta L q i) * R
def bias {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (i : Index L) : Fin p → ℚ :=
  budget L R q i • (basis (DispatchSelector.slot L) - basis (DispatchSelector.carrier L))
noncomputable def difference {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) (i : Index L) : ℝ :=
  DispatchSource.target L 3 q v (persistent L i) - Groups.eval (ReturnCommit.commit L) v (persistent L i)
noncomputable def desired {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) (i : Index L) : ℝ :=
  (DispatchSource.target L 3 q v (persistent L i) - Groups.eval (SeedCommit.commit L.base) v (persistent L i))/2
noncomputable def gate {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (v : Vec p) (i : Index L) : ℝ :=
  (relu (difference L q v i + (budget L R q i : ℝ)*(v (DispatchSelector.slot L)-v (DispatchSelector.carrier L))) -
    relu (-difference L q v i + (budget L R q i : ℝ)*(v (DispatchSelector.slot L)-v (DispatchSelector.carrier L)))) / 2

def coordinate {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (i : Index L) : Groups.Group p 2 where
  A j := basis j
  C j := (if j = 0 then delta L q i else -delta L q i) + bias L R q i
  D j := if j = work L i then (1/2 : ℚ) • basis 0 - (1/2 : ℚ) • basis 1 else 0

theorem dot_delta {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) (i : Index L) :
    dot (delta L q i) v = difference L q v i := by
  rw [delta,dot_sub]
  have he := congrFun (DispatchSource.matrix_eval L 3 q v) (persistent L i)
  change dot _ v = _ at he
  rw [he]
  unfold difference
  change _ - dot _ v = _ - (dot _ v + dot (0 : Fin 2 → ℚ) _)
  rw [dot_zero,add_zero]

theorem coordinate_eval {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (v : Vec p) (i : Index L) :
    Groups.eval (coordinate L R q i) v = Function.update v (work L i) (v (work L i)+gate L R q v i) := by
  funext j
  change dot ((coordinate L R q i).A j) v + dot ((coordinate L R q i).D j)
    (fun k => relu (dot ((coordinate L R q i).C k) v)) = _
  by_cases hj : j = work L i
  · subst j
    simp only [coordinate,dot_basis,dot_sub,dot_smul,Fin.reduceEq,ite_true,ite_false,
      Function.update_self,bias,dot_add,dot_neg,dot_delta]
    norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    unfold gate
    ring
  · simp [coordinate,hj]

theorem coordinate_before {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (v : Vec p) (i : Index L)
    (j : Fin p) (hj : j.val < start L) : Groups.eval (coordinate L R q i) v j = v j := by
  rw [coordinate_eval,Function.update_of_ne (before_work L j hj i)]

theorem coordinate_flag {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (v : Vec p) (i : Index L) (hi : i.val ≠ 0) :
    Groups.eval (coordinate L R q i) v (DispatchSelector.slot L) = v (DispatchSelector.slot L) := by
  rw [coordinate_eval,Function.update_of_ne (DispatchProgram.slot_ne_work L i hi)]

theorem desired_congr {p : ℕ} (L : Layout p) (q : Fin 15) (v w : Vec p)
    (he : ∀ j : Fin p, j.val < start L → v j = w j) (i : Index L) :
    desired L q v i = desired L q w i := by
  have hh := he (DispatchSource.carrier L) (persistent_before L _ (SeedSlots.reg_before L.base 0))
  have hd := he (DispatchSource.dret L) (persistent_before L _ (DispatchSource.dret_before L))
  have hp := he (persistent L i) (persistent_before L _ i.isLt)
  rw [desired,desired,old_commit_congr L v w he]
  unfold DispatchSource.target
  split_ifs <;> simp only [hh,hd,hp]

theorem work_plus_half_difference {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) (i : Index L) :
    v (work L i) + difference L q v i / 2 = desired L q v i := by
  have he := congrFun (ReturnCommit.commit_eval L v) (persistent L i)
  change Groups.eval (ReturnCommit.commit L) v (persistent L i) =
    Groups.eval (SeedCommit.commit L.base) v (persistent L i) + ReturnCommit.extra L (fun j => v (work L j)) (persistent L i) at he
  have hx : ReturnCommit.extra L (fun j => v (work L j)) (persistent L i) = 2*v (work L i) := by
    simp [ReturnCommit.extra,persistent,ReadySlots.persistent,i.isLt]
  unfold difference desired
  rw [he,hx]
  ring

theorem gate_on {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (v : Vec p) (i : Index L)
    (hh : v (DispatchSelector.carrier L) = 1) (hf : v (DispatchSelector.slot L) = 1) :
    gate L R q v i = difference L q v i / 2 := by
  simp only [gate,hh,hf,sub_self,mul_zero,add_zero,relu_sub_neg]

theorem coordinate_on {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (v : Vec p) (i : Index L)
    (hh : v (DispatchSelector.carrier L) = 1) (hf : v (DispatchSelector.slot L) = 1) :
    Groups.eval (coordinate L R q i) v = Function.update v (work L i) (desired L q v i) := by
  rw [coordinate_eval,gate_on L R q v i hh hf,work_plus_half_difference]

theorem budget_bound {p : ℕ} (L : Layout p) (R : ℚ) (hR : 1 ≤ R) (q : Fin 15) (v : Vec p)
    (hv : ScaleBounds.Bounded (R : ℝ) v) (i : Index L) : |difference L q v i| ≤ budget L R q i := by
  have hRn : (0 : ℝ) ≤ R := by exact_mod_cast le_trans (by norm_num : (0 : ℚ) ≤ 1) hR
  have he := GroupBudget.row_scaled (delta L q i) hRn v hv
  rw [dot_delta] at he
  simp only [budget,Rat.cast_add,Rat.cast_one,Rat.cast_mul]
  linarith

theorem gate_off {p : ℕ} (L : Layout p) (R : ℚ) (hR : 1 ≤ R) (q : Fin 15) (v : Vec p)
    (hv : ScaleBounds.Bounded (R : ℝ) v) (hh : v (DispatchSelector.carrier L) = 1)
    (hf : v (DispatchSelector.slot L) = 0) (i : Index L) : gate L R q v i = 0 := by
  have hb := abs_le.mp (budget_bound L R hR q v hv i)
  have h0 : difference L q v i + (budget L R q i : ℝ)*(0-1) ≤ 0 := by linarith
  have h1 : -difference L q v i + (budget L R q i : ℝ)*(0-1) ≤ 0 := by linarith
  rw [gate,hh,hf,relu_of_nonpos h0,relu_of_nonpos h1]
  norm_num

theorem coordinate_off {p : ℕ} (L : Layout p) (R : ℚ) (hR : 1 ≤ R) (q : Fin 15) (v : Vec p)
    (hv : ScaleBounds.Bounded (R : ℝ) v) (hh : v (DispatchSelector.carrier L) = 1)
    (hf : v (DispatchSelector.slot L) = 0) (i : Index L) :
    Groups.eval (coordinate L R q i) v = v := by
  rw [coordinate_eval,gate_off L R hR q v hv hh hf]
  simp

theorem run_before {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (xs : List (Index L)) (v : Vec p)
    (j : Fin p) (hj : j.val < start L) : Groups.run (xs.map (coordinate L R q)) v j = v j := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih => rw [List.map_cons,Groups.run,ih,coordinate_before L R q v i j hj]

theorem run_flag {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (xs : List (Index L))
    (hxs : ∀ i ∈ xs, i.val ≠ 0) (v : Vec p) :
    Groups.run (xs.map (coordinate L R q)) v (DispatchSelector.slot L) = v (DispatchSelector.slot L) := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,Groups.run,ih (fun j hj => hxs j (List.mem_cons_of_mem i hj)),
      coordinate_flag L R q v i (hxs i (List.mem_cons_self))]

theorem run_on_work {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (xs : List (Index L))
    (hxs : ∀ j ∈ xs, j.val ≠ 0) (v : Vec p)
    (hh : v (DispatchSelector.carrier L) = 1) (hf : v (DispatchSelector.slot L) = 1) (i : Index L) :
    Groups.run (xs.map (coordinate L R q)) v (work L i) =
      if i ∈ xs then desired L q v i else v (work L i) := by
  induction xs generalizing v with
  | nil => simp [Groups.run]
  | cons j xs ih =>
    have hh' : Groups.eval (coordinate L R q j) v (DispatchSelector.carrier L) = 1 :=
      (coordinate_before L R q v j _ (persistent_before L _ (SeedSlots.reg_before L.base 0))).trans hh
    have hf' : Groups.eval (coordinate L R q j) v (DispatchSelector.slot L) = 1 :=
      (coordinate_flag L R q v j (hxs j (List.mem_cons_self))).trans hf
    rw [List.map_cons,Groups.run,ih (fun k hk => hxs k (List.mem_cons_of_mem j hk)) _ hh' hf',
      desired_congr L q (Groups.eval (coordinate L R q j) v) v
        (fun k hk => coordinate_before L R q v j k hk),coordinate_on L R q v j hh hf]
    by_cases he : i = j
    · subst j; simp
    · by_cases hm : i ∈ xs <;> simp [he,hm,Function.update_of_ne,work_inj]

theorem run_off {p : ℕ} (L : Layout p) (R : ℚ) (hR : 1 ≤ R) (q : Fin 15) (xs : List (Index L)) (v : Vec p)
    (hv : ScaleBounds.Bounded (R : ℝ) v) (hh : v (DispatchSelector.carrier L) = 1)
    (hf : v (DispatchSelector.slot L) = 0) :
    Groups.run (xs.map (coordinate L R q)) v = v := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,Groups.run,coordinate_off L R hR q v hv hh hf i]
    exact ih

def groups {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) : List (Groups.Group p 2) :=
  (DispatchProgram.indices L).map (coordinate L R q)

theorem groups_before {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (v : Vec p)
    (j : Fin p) (hj : j.val < start L) : Groups.run (groups L R q) v j = v j :=
  run_before L R q _ v j hj

theorem groups_flag {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (v : Vec p) :
    Groups.run (groups L R q) v (DispatchSelector.slot L) = v (DispatchSelector.slot L) :=
  run_flag L R q _ (fun i hi => (DispatchProgram.mem_indices L i).mp hi) v

theorem groups_on_work {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) (v : Vec p)
    (hh : v (DispatchSelector.carrier L) = 1) (hf : v (DispatchSelector.slot L) = 1) (i : Index L) (hi : i.val ≠ 0) :
    Groups.run (groups L R q) v (work L i) = desired L q v i := by
  rw [groups,run_on_work L R q _ (fun j hj => (DispatchProgram.mem_indices L j).mp hj) v hh hf i,
    if_pos ((DispatchProgram.mem_indices L i).mpr hi)]

theorem groups_off {p : ℕ} (L : Layout p) (R : ℚ) (hR : 1 ≤ R) (q : Fin 15) (v : Vec p)
    (hv : ScaleBounds.Bounded (R : ℝ) v) (hh : v (DispatchSelector.carrier L) = 1)
    (hf : v (DispatchSelector.slot L) = 0) : Groups.run (groups L R q) v = v :=
  run_off L R hR q _ v hv hh hf

theorem fixed_length {p : ℕ} (L : Layout p) (R : ℚ) (q : Fin 15) : (groups L R q).length ≤ width L := by
  simp only [groups,List.length_map]
  simpa [DispatchProgram.indices] using
    List.length_filter_le (fun i : Index L => decide (i.val ≠ 0)) (List.finRange (width L))

end Coconut.DispatchMergeOrdinary
