import Coconut.ReturnSlots
import Coconut.ReturnRows

/-! Actual rational two-ReLU instructions for CAPTURE/RETURN. Corrections
subtract the old pending commit, so the unique merged commit performs the
selected matrix exactly. All gate budgets are computed from fixed matrices. -/
namespace Coconut.ReturnOrdinary

open ReturnSlots FiniteCircuit

def before {p : ℕ} (L : Layout p) (theta : ℚ) := SeedBudget.beforeCommit L.base theta
def radius {p : ℕ} (L : Layout p) (theta : ℚ) : ℚ := GroupBudget.radius (before L theta)
def flag {p : ℕ} (L : Layout p) (k : Fin 2) := PrepareSlots.pc (pl L) (ReturnSource.phase k)
def delta {p : ℕ} (L : Layout p) (k : Fin 2) (i : Index L) : Fin p → ℚ :=
  ReturnSource.matrix (pl L) k (persistent L i) - (SeedCommit.commit L.base).A (persistent L i)
def budget {p : ℕ} (L : Layout p) (theta : ℚ) (k : Fin 2) (i : Index L) : ℚ :=
  1 + UnifiedMask.budget (delta L k i) * radius L theta
def bias {p : ℕ} (L : Layout p) (theta : ℚ) (k : Fin 2) (i : Index L) : Fin p → ℚ :=
  budget L theta k i • (basis (flag L k) - basis (SeedSlots.reg L.base 0) - (3 : ℚ) • basis (SeedSlots.reg L.base 10))
noncomputable def difference {p : ℕ} (L : Layout p) (k : Fin 2) (v : Vec p) (i : Index L) : ℝ :=
  ReturnSource.target (pl L) k v (persistent L i) - Groups.eval (SeedCommit.commit L.base) v (persistent L i)
noncomputable def gate {p : ℕ} (L : Layout p) (theta : ℚ) (k : Fin 2) (v : Vec p) (i : Index L) : ℝ :=
  (relu (difference L k v i + (budget L theta k i : ℝ) *
      (v (flag L k) - v (SeedSlots.reg L.base 0) - 3 * v (SeedSlots.reg L.base 10))) -
   relu (-difference L k v i + (budget L theta k i : ℝ) *
      (v (flag L k) - v (SeedSlots.reg L.base 0) - 3 * v (SeedSlots.reg L.base 10)))) / 2

def group {p : ℕ} (L : Layout p) (theta : ℚ) (k : Fin 2) (i : Index L) : Groups.Group p 2 where
  A j := if j = work L i ∧ k = 0 then 0 else basis j
  C j := (if j = 0 then delta L k i else -delta L k i) + bias L theta k i
  D j := if j = work L i then (1/2 : ℚ) • basis 0 - (1/2 : ℚ) • basis 1 else 0

theorem dot_delta {p : ℕ} (L : Layout p) (k : Fin 2) (v : Vec p) (i : Index L) :
    dot (delta L k i) v = difference L k v i := by
  rw [delta,dot_sub]
  have he := congrFun (ReturnSource.matrix_eval (pl L) k v) (persistent L i)
  change dot _ v = _ at he
  rw [he]
  unfold difference
  change _ - dot _ v = _ - (dot _ v + dot (0 : Fin 2 → ℚ) _)
  rw [dot_zero,add_zero]

theorem group_eval {p : ℕ} (L : Layout p) (theta : ℚ) (k : Fin 2) (v : Vec p) (i : Index L) :
    Groups.eval (group L theta k i) v = Function.update v (work L i)
      ((if k = 0 then 0 else v (work L i)) + gate L theta k v i) := by
  funext j
  change dot ((group L theta k i).A j) v + dot ((group L theta k i).D j)
    (fun a => relu (dot ((group L theta k i).C a) v)) = _
  by_cases hj : j = work L i
  · subst j
    simp only [group,true_and,dot_sub,dot_smul,dot_basis,Fin.reduceEq,ite_true,ite_false,
      Function.update_self,bias,dot_add,dot_neg,dot_delta]
    split_ifs <;> simp only [dot_zero,dot_basis]
    all_goals norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]; unfold gate; ring
  · simp [group,hj]

theorem difference_congr {p : ℕ} (L : Layout p) (k : Fin 2) (v w : Vec p)
    (he : ∀ j : Fin p, j.val < start L → v j = w j) (i : Index L) : difference L k v i = difference L k w i := by
  rw [difference, difference, old_commit_congr L v w he,
    ReturnSource.target_congr (pl L) k v w (fun j hj => he j (persistent_before L j hj))]

theorem gate_congr {p : ℕ} (L : Layout p) (theta : ℚ) (k : Fin 2) (v w : Vec p)
    (he : ∀ j : Fin p, j.val < start L → v j = w j) (i : Index L) : gate L theta k v i = gate L theta k w i := by
  rw [gate,gate,difference_congr L k v w he,
    he (flag L k) (persistent_before L (flag L k) (PrepareSlots.pc_before (pl L) _)),
    he _ (persistent_before L _ (SeedSlots.reg_before L.base 0)),
    he _ (persistent_before L _ (SeedSlots.reg_before L.base 10))]

theorem group_before {p : ℕ} (L : Layout p) (theta : ℚ) (k : Fin 2) (v : Vec p) (i : Index L)
    (j : Fin p) (hj : j.val < start L) : Groups.eval (group L theta k i) v j = v j := by
  rw [group_eval,Function.update_of_ne (before_work L j hj i)]

def coordinate {p : ℕ} (L : Layout p) (theta : ℚ) (i : Index L) := [group L theta 0 i,group L theta 1 i]
noncomputable def total {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (i : Index L) :=
  gate L theta 0 v i + gate L theta 1 v i

theorem coordinate_eval {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (i : Index L) :
    Groups.run (coordinate L theta i) v = Function.update v (work L i) (total L theta v i) := by
  simp only [coordinate,Groups.run]
  rw [group_eval,gate_congr L theta 1 (Groups.eval (group L theta 0 i) v) v
    (fun j hj => group_before L theta 0 v i j hj),group_eval]
  simp [total,Function.update_idem]

theorem coordinate_before {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (i : Index L)
    (j : Fin p) (hj : j.val < start L) : Groups.run (coordinate L theta i) v j = v j := by
  rw [coordinate_eval,Function.update_of_ne (before_work L j hj i)]

theorem total_congr {p : ℕ} (L : Layout p) (theta : ℚ) (v w : Vec p)
    (he : ∀ j : Fin p, j.val < start L → v j = w j) (i : Index L) : total L theta v i = total L theta w i := by
  simp only [total,gate_congr L theta _ v w he]

theorem run_before {p : ℕ} (L : Layout p) (theta : ℚ) (xs : List (Index L)) (v : Vec p)
    (j : Fin p) (hj : j.val < start L) : Groups.run (xs.flatMap (coordinate L theta)) v j = v j := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih => rw [List.flatMap_cons,Groups.run_append,ih,coordinate_before L theta v i j hj]

theorem run_work {p : ℕ} (L : Layout p) (theta : ℚ) (xs : List (Index L)) (v : Vec p) (i : Index L) :
    Groups.run (xs.flatMap (coordinate L theta)) v (work L i) =
      if i ∈ xs then total L theta v i else v (work L i) := by
  induction xs generalizing v with
  | nil => simp [Groups.run]
  | cons j xs ih =>
    rw [List.flatMap_cons,Groups.run_append,ih,total_congr L theta _ v
      (fun k hk => coordinate_before L theta v j k hk),coordinate_eval]
    by_cases he : i = j
    · subst j; simp
    · by_cases hm : i ∈ xs <;> simp [he,hm,Function.update_of_ne,work_inj]

def groups {p : ℕ} (L : Layout p) (theta : ℚ) := (List.finRange (width L)).flatMap (coordinate L theta)
theorem groups_before {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (j : Fin p) (hj : j.val < start L) :
    Groups.run (groups L theta) v j = v j := run_before L theta _ v j hj
theorem groups_work {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (i : Index L) :
    Groups.run (groups L theta) v (work L i) = total L theta v i := by
  rw [groups,run_work,if_pos (List.mem_finRange i)]
theorem fixed_groups {p : ℕ} (L : Layout p) (theta : ℚ) : (groups L theta).length = 2 * width L := by
  simp [groups,coordinate,List.length_flatMap,List.map_const',List.sum_replicate]; omega

theorem budget_pos {p : ℕ} (L : Layout p) (theta : ℚ) (k : Fin 2) (i : Index L) : 0 < budget L theta k i := by
  have hp := mul_nonneg (UnifiedMask.budget_nonneg (delta L k i)) (le_trans (by norm_num) (GroupBudget.radius_one (before L theta)))
  unfold budget radius; linarith

theorem difference_bound {p : ℕ} (L : Layout p) (theta : ℚ) (k : Fin 2) (v : Vec p) (i : Index L)
    (hv : ScaleBounds.Bounded (radius L theta : ℝ) v) : |difference L k v i| ≤ budget L theta k i := by
  have hR : (0 : ℝ) ≤ radius L theta := by exact_mod_cast le_trans (by norm_num : (0 : ℚ) ≤ 1) (GroupBudget.radius_one (before L theta))
  rw [← dot_delta]
  have he := GroupBudget.row_scaled (delta L k i) hR v hv
  simp only [budget,Rat.cast_add,Rat.cast_one,Rat.cast_mul]
  linarith

theorem gate_on {p : ℕ} (L : Layout p) (theta : ℚ) (k : Fin 2) (v : Vec p) (i : Index L)
    (hh : v (SeedSlots.reg L.base 0) = 1) (hf : v (flag L k) = 1) (hI : v (SeedSlots.reg L.base 10) = 0) :
    gate L theta k v i = difference L k v i / 2 := by
  simp only [gate,hh,hf,hI,mul_zero,sub_self,add_zero,relu_sub_neg]

theorem gate_off {p : ℕ} (L : Layout p) (theta : ℚ) (k : Fin 2) (v : Vec p) (i : Index L)
    (hv : ScaleBounds.Bounded (radius L theta : ℝ) v) (hh : v (SeedSlots.reg L.base 0) = 1)
    (hs : (v (flag L k) = 0 ∧ v (SeedSlots.reg L.base 10) = 0) ∨
      (v (flag L k) ≤ 1 ∧ v (SeedSlots.reg L.base 10) = 1)) : gate L theta k v i = 0 := by
  have hb := abs_le.mp (difference_bound L theta k v i hv)
  have hp : (0 : ℝ) < budget L theta k i := by exact_mod_cast budget_pos L theta k i
  have hpos : difference L k v i + (budget L theta k i : ℝ) *
      (v (flag L k) - v (SeedSlots.reg L.base 0) - 3 * v (SeedSlots.reg L.base 10)) ≤ 0 := by
    rw [hh]; rcases hs with ⟨hf,hI⟩ | ⟨hf,hI⟩ <;> rw [hI] <;> nlinarith
  have hneg : -difference L k v i + (budget L theta k i : ℝ) *
      (v (flag L k) - v (SeedSlots.reg L.base 0) - 3 * v (SeedSlots.reg L.base 10)) ≤ 0 := by
    rw [hh]; rcases hs with ⟨hf,hI⟩ | ⟨hf,hI⟩ <;> rw [hI] <;> nlinarith
  rw [gate,relu_of_nonpos hpos,relu_of_nonpos hneg]; norm_num

end Coconut.ReturnOrdinary
