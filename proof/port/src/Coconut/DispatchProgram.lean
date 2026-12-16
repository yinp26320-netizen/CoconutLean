import Coconut.DispatchSelector
import Coconut.DispatchSource

/-! A finite selector/correction program with one actual Fend. The selector
occupies work0; only nonzero-index correction coordinates are generated, so work0
is never used as a carrier correction. This fragment is not yet merged into
the existing full network, and q remains a fixed compile-time resume label. -/
namespace Coconut.DispatchProgram

open ReturnSlots FiniteCircuit

def delta {p : ℕ} (L : Layout p) (q : Fin 15) (i : Index L) : Fin p → ℚ :=
  DispatchSource.matrix L 3 q (persistent L i) - basis (persistent L i)
def budget {p : ℕ} (L : Layout p) (q : Fin 15) (i : Index L) : ℚ :=
  1 + UnifiedMask.budget (delta L q i)
def bias {p : ℕ} (L : Layout p) (q : Fin 15) (i : Index L) : Fin p → ℚ :=
  budget L q i • (basis (DispatchSelector.slot L) - basis (DispatchSelector.carrier L))
noncomputable def difference {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) (i : Index L) : ℝ :=
  DispatchSource.target L 3 q v (persistent L i) - v (persistent L i)
noncomputable def gate {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) (i : Index L) : ℝ :=
  (relu (difference L q v i + (budget L q i : ℝ)*(v (DispatchSelector.slot L)-v (DispatchSelector.carrier L))) -
    relu (-difference L q v i + (budget L q i : ℝ)*(v (DispatchSelector.slot L)-v (DispatchSelector.carrier L)))) / 2

def coordinate {p : ℕ} (L : Layout p) (q : Fin 15) (i : Index L) : Groups.Group p 2 where
  A j := if j = work L i then 0 else basis j
  C j := (if j = 0 then delta L q i else -delta L q i) + bias L q i
  D j := if j = work L i then (1/2 : ℚ) • basis 0 - (1/2 : ℚ) • basis 1 else 0

theorem dot_delta {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) (i : Index L) :
    dot (delta L q i) v = difference L q v i := by
  rw [delta,dot_sub,dot_basis]
  have he := congrFun (DispatchSource.matrix_eval L 3 q v) (persistent L i)
  change dot _ v = _ at he
  exact congrArg (fun z : ℝ => z-v (persistent L i)) he

theorem coordinate_eval {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) (i : Index L) :
    Groups.eval (coordinate L q i) v = Function.update v (work L i) (gate L q v i) := by
  funext j
  change dot ((coordinate L q i).A j) v + dot ((coordinate L q i).D j)
    (fun k => relu (dot ((coordinate L q i).C k) v)) = _
  by_cases hj : j = work L i
  · subst j
    simp only [coordinate,dot_zero,dot_sub,dot_smul,dot_basis,Fin.reduceEq,ite_true,ite_false,
      Function.update_self,bias,dot_add,dot_neg,dot_delta]
    norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    unfold gate
    ring
  · simp [coordinate,hj]

theorem coordinate_keeps {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) (i : Index L)
    (j : Fin p) (hj : j.val < width L) : Groups.eval (coordinate L q i) v j = v j := by
  rw [coordinate_eval,Function.update_of_ne (before_work L j (persistent_before L j hj) i)]

theorem slot_ne_work {p : ℕ} (L : Layout p) (i : Index L) (hi : i.val ≠ 0) : DispatchSelector.slot L ≠ work L i := by
  intro he
  have h := (work_inj L (DispatchSelector.zeroIndex L) i).mp he
  have hv := congrArg Fin.val h
  exact hi (by simpa [DispatchSelector.zeroIndex] using hv.symm)

theorem coordinate_flag {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) (i : Index L) (hi : i.val ≠ 0) :
    Groups.eval (coordinate L q i) v (DispatchSelector.slot L) = v (DispatchSelector.slot L) := by
  rw [coordinate_eval,Function.update_of_ne (slot_ne_work L i hi)]

theorem difference_congr {p : ℕ} (L : Layout p) (q : Fin 15) (v w : Vec p)
    (he : ∀ j : Fin p, j.val < width L → v j = w j) (i : Index L) :
    difference L q v i = difference L q w i := by
  have hh : v (DispatchSource.carrier L) = w (DispatchSource.carrier L) := he _ (SeedSlots.reg_before L.base 0)
  have hd : v (DispatchSource.dret L) = w (DispatchSource.dret L) := he _ (DispatchSource.dret_before L)
  have hp : v (persistent L i) = w (persistent L i) := he _ i.isLt
  unfold difference DispatchSource.target
  split_ifs <;> simp only [hh,hd,hp]

theorem gate_congr {p : ℕ} (L : Layout p) (q : Fin 15) (v w : Vec p)
    (he : ∀ j : Fin p, j.val < width L → v j = w j)
    (hf : v (DispatchSelector.slot L) = w (DispatchSelector.slot L)) (i : Index L) :
    gate L q v i = gate L q w i := by
  rw [gate,gate,difference_congr L q v w he,hf,he _ (SeedSlots.reg_before L.base 0)]

theorem run_keeps {p : ℕ} (L : Layout p) (q : Fin 15) (xs : List (Index L)) (v : Vec p)
    (j : Fin p) (hj : j.val < width L) : Groups.run (xs.map (coordinate L q)) v j = v j := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih => rw [List.map_cons,Groups.run,ih,coordinate_keeps L q v i j hj]

theorem run_flag {p : ℕ} (L : Layout p) (q : Fin 15) (xs : List (Index L))
    (hxs : ∀ i ∈ xs, i.val ≠ 0) (v : Vec p) :
    Groups.run (xs.map (coordinate L q)) v (DispatchSelector.slot L) = v (DispatchSelector.slot L) := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,Groups.run,ih (fun j hj => hxs j (List.mem_cons_of_mem i hj)),
      coordinate_flag L q v i (hxs i (List.mem_cons_self))]

theorem run_work {p : ℕ} (L : Layout p) (q : Fin 15) (xs : List (Index L))
    (hxs : ∀ j ∈ xs, j.val ≠ 0) (v : Vec p) (i : Index L) :
    Groups.run (xs.map (coordinate L q)) v (work L i) = if i ∈ xs then gate L q v i else v (work L i) := by
  induction xs generalizing v with
  | nil => simp [Groups.run]
  | cons j xs ih =>
    rw [List.map_cons,Groups.run,ih (fun k hk => hxs k (List.mem_cons_of_mem j hk)),
      gate_congr L q (Groups.eval (coordinate L q j) v) v
        (fun k hk => coordinate_keeps L q v j k hk) (coordinate_flag L q v j (hxs j (List.mem_cons_self))),
      coordinate_eval]
    by_cases he : i = j
    · subst j; simp
    · by_cases hm : i ∈ xs <;> simp [he,hm,Function.update_of_ne,work_inj]

def indices {p : ℕ} (L : Layout p) : List (Index L) :=
  (List.finRange (width L)).filter (fun i => decide (i.val ≠ 0))

theorem mem_indices {p : ℕ} (L : Layout p) (i : Index L) : i ∈ indices L ↔ i.val ≠ 0 := by
  simp [indices]

theorem budget_bound {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) (hv : WaitClock.Box v) (i : Index L) :
    |difference L q v i| ≤ budget L q i := by
  have he := UnifiedMask.row_bound (delta L q i) v hv
  rw [dot_delta] at he
  simp only [budget,Rat.cast_add,Rat.cast_one]
  linarith

theorem gate_after_on {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p)
    (hh : v (DispatchSelector.carrier L) = 1) (hs : DispatchSelector.value L v = 1) (i : Index L) :
    gate L q (Groups.eval (DispatchSelector.group L) v) i = difference L q v i / 2 := by
  have hd := difference_congr L q (Groups.eval (DispatchSelector.group L) v) v
    (fun j hj => DispatchSelector.group_keeps L v j hj) i
  have hf : Groups.eval (DispatchSelector.group L) v (DispatchSelector.slot L) = 1 := by
    rw [DispatchSelector.group_eval,Function.update_self,hs]
  have hh' : Groups.eval (DispatchSelector.group L) v (DispatchSelector.carrier L) = 1 :=
    (DispatchSelector.group_keeps L v _ (SeedSlots.reg_before L.base 0)).trans hh
  simp only [gate,hd,hf,hh',sub_self,mul_zero,add_zero,relu_sub_neg]

theorem gate_after_off {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p)
    (hv : WaitClock.Box v) (hh : v (DispatchSelector.carrier L) = 1)
    (hs : DispatchSelector.value L v = 0) (i : Index L) :
    gate L q (Groups.eval (DispatchSelector.group L) v) i = 0 := by
  have hd := difference_congr L q (Groups.eval (DispatchSelector.group L) v) v
    (fun j hj => DispatchSelector.group_keeps L v j hj) i
  have hf : Groups.eval (DispatchSelector.group L) v (DispatchSelector.slot L) = 0 := by
    rw [DispatchSelector.group_eval,Function.update_self,hs]
  have hh' : Groups.eval (DispatchSelector.group L) v (DispatchSelector.carrier L) = 1 :=
    (DispatchSelector.group_keeps L v _ (SeedSlots.reg_before L.base 0)).trans hh
  have hb := abs_le.mp (budget_bound L q v hv i)
  have h0 : difference L q v i + (budget L q i : ℝ)*(0-1) ≤ 0 := by linarith
  have h1 : -difference L q v i + (budget L q i : ℝ)*(0-1) ≤ 0 := by linarith
  rw [gate,hd,hf,hh',relu_of_nonpos h0,relu_of_nonpos h1]
  norm_num

def fendMatrix {p : ℕ} (L : Layout p) (i : Fin p) : Fin p → ℚ :=
  if hi : i.val < width L then
    if i.val = 0 then basis i else basis i + (2 : ℚ) • basis (work L ⟨i.val,hi⟩)
  else 0
def fend {p : ℕ} (L : Layout p) : Groups.Group p 2 := ⟨fendMatrix L,0,0⟩
noncomputable def finish {p : ℕ} (L : Layout p) (v : Vec p) : Vec p := fun i =>
  if hi : i.val < width L then
    if i.val = 0 then v i else v i + 2*v (work L ⟨i.val,hi⟩)
  else 0
def clear {p : ℕ} (L : Layout p) (v : Vec p) : Vec p := fun i => if i.val < width L then v i else 0

theorem fend_eval {p : ℕ} (L : Layout p) (v : Vec p) : Groups.eval (fend L) v = finish L v := by
  funext i
  change dot (fendMatrix L i) v + dot (0 : Fin 2 → ℚ) _ = _
  rw [dot_zero,add_zero]
  unfold fendMatrix finish
  split_ifs <;> simp

def program {p : ℕ} (L : Layout p) (q : Fin 15) : List (Groups.Group p 2) :=
  [DispatchSelector.group L] ++ (indices L).map (coordinate L q) ++ [fend L]

theorem program_length {p : ℕ} (L : Layout p) (q : Fin 15) : (program L q).length ≤ width L+2 := by
  have h : (indices L).length ≤ width L := by
    simpa [indices] using List.length_filter_le (fun i : Index L => decide (i.val ≠ 0)) (List.finRange (width L))
  simp only [program,List.length_append,List.length_singleton,List.length_map]
  omega

theorem program_finish {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) :
    Groups.run (program L q) v = finish L (Groups.run ((indices L).map (coordinate L q)) (Groups.eval (DispatchSelector.group L) v)) := by
  rw [program,Groups.run_append,Groups.run_append]
  simp only [Groups.run,fend_eval]

theorem program_high {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) (i : Fin p) (hi : width L ≤ i.val) :
    Groups.run (program L q) v i = 0 := by
  rw [program_finish]
  simp [finish,Nat.not_lt_of_ge hi]

theorem program_zero {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) :
    Groups.run (program L q) v (DispatchSelector.carrier L) = v (DispatchSelector.carrier L) := by
  rw [program_finish]
  simp only [finish,
    show (DispatchSelector.carrier L).val = 0 from rfl,if_pos]
  rw [run_keeps L q _ _ _ (SeedSlots.reg_before L.base 0),DispatchSelector.group_keeps L v _ (SeedSlots.reg_before L.base 0)]
  simp [show 0 < width L from (DispatchSelector.zeroIndex L).isLt]

theorem program_persistent {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) (i : Index L) (hi : i.val ≠ 0) :
    Groups.run (program L q) v (persistent L i) = v (persistent L i) + 2*gate L q (Groups.eval (DispatchSelector.group L) v) i := by
  rw [program_finish]
  have hp : (persistent L i).val < width L := i.isLt
  have hn : (persistent L i).val ≠ 0 := hi
  simp only [finish,hp,dif_pos,hn,if_false]
  have he : (⟨(persistent L i).val,hp⟩ : Index L) = i := Fin.ext rfl
  rw [he,run_keeps L q _ _ _ hp,run_work L q _ (fun j hj => (mem_indices L j).mp hj),
    if_pos ((mem_indices L i).mpr hi),DispatchSelector.group_keeps L v _ hp]

theorem compiled_on {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p)
    (hh : v (DispatchSelector.carrier L) = 1) (hs : DispatchSelector.value L v = 1) :
    Groups.run (program L q) v = DispatchSource.target L 3 q v := by
  funext i
  by_cases hi : i.val < width L
  · by_cases hz : i.val = 0
    · have he : i = DispatchSelector.carrier L := Fin.ext hz
      subst i
      rw [program_zero,DispatchSource.target_carrier]
    · have he : persistent L ⟨i.val,hi⟩ = i := Fin.ext rfl
      rw [← he,program_persistent L q v _ hz,gate_after_on L q v hh hs]
      unfold difference
      ring
  · rw [program_high L q v i (Nat.le_of_not_lt hi)]
    simp [DispatchSource.target,Nat.le_of_not_lt hi]

theorem compiled_off {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p)
    (hv : WaitClock.Box v) (hh : v (DispatchSelector.carrier L) = 1) (hs : DispatchSelector.value L v = 0) :
    Groups.run (program L q) v = clear L v := by
  funext i
  by_cases hi : i.val < width L
  · rw [show clear L v i = v i from by simp [clear,hi]]
    by_cases hz : i.val = 0
    · have he : i = DispatchSelector.carrier L := Fin.ext hz
      subst i
      exact program_zero L q v
    · have he : persistent L ⟨i.val,hi⟩ = i := Fin.ext rfl
      rw [← he,program_persistent L q v _ hz,gate_after_off L q v hv hh hs,mul_zero,add_zero]
  · rw [program_high L q v i (Nat.le_of_not_lt hi)]
    simp [clear,hi]

theorem compiled_return_code {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p)
    (hh : v (DispatchSelector.carrier L) = 1) (hp : v (DispatchSelector.dispatch L) = 1)
    (hI : v (DispatchSelector.waiting L) = 0) (hd : v (DispatchSelector.dret L) = Stack.encode PrepareSlots.returnWord) :
    Groups.run (program L q) v = DispatchSource.target L 3 q v := by
  apply compiled_on L q v hh
  have he := DispatchSelector.active_encode L v PrepareSlots.returnWord hh hp hI hd
  simpa [PrepareSlots.returnWord,Stack.top,Fin.coe_ofNat_eq_mod] using he

end Coconut.DispatchProgram
