import Coconut.ReturnOrdinary

/-! One fixed ordinary table, followed by one merged Fend. The old Seed
table remains a prefix without its former commit. This module proves exact
source semantics; it does not identify old and extended network caches. -/
namespace Coconut.ReturnCommit

open FiniteCircuit ReturnSlots ReturnOrdinary

def extraMatrix {p : ℕ} (L : Layout p) : Matrix (Fin p) (Fin p) ℚ := fun i =>
  if hi : i.val < width L then (2 : ℚ) • basis (work L ⟨i.val,hi⟩) else 0
def extra {p : ℕ} (L : Layout p) (w : Index L → ℝ) : Vec p := fun i =>
  if hi : i.val < width L then 2*w ⟨i.val,hi⟩ else 0
def commit {p : ℕ} (L : Layout p) : Groups.Group p 2 :=
  ⟨(SeedCommit.commit L.base).A + extraMatrix L,0,0⟩
def groups {p : ℕ} (L : Layout p) (theta : ℚ) :=
  before L theta ++ ReturnOrdinary.groups L theta ++ [commit L]

theorem commit_eval {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.eval (commit L) v = Groups.eval (SeedCommit.commit L.base) v + extra L (fun i => v (work L i)) := by
  funext i
  change dot ((SeedCommit.commit L.base).A i + extraMatrix L i) v + dot (0 : Fin 2 → ℚ) _ = _
  rw [dot_zero,add_zero,dot_add]
  change _ = (dot ((SeedCommit.commit L.base).A i) v + dot (0 : Fin 2 → ℚ) _) + extra L _ i
  rw [dot_zero,add_zero]
  congr 1
  simp only [extraMatrix,extra]
  split_ifs <;> simp

theorem commit_ordinary {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    Groups.eval (commit L) (Groups.run (ReturnOrdinary.groups L theta) v) =
      Groups.eval (SeedCommit.commit L.base) v + extra L (total L theta v) := by
  rw [commit_eval,old_commit_congr L _ v (fun i hi => groups_before L theta v i hi)]
  simp only [groups_work]

theorem commit_clean {p : ℕ} (L : Layout p) (v : Vec p) :
    WaitClock.Clean (sl L) (Groups.eval (commit L) v) := by
  intro i hi
  rw [commit_eval]
  change Groups.eval (SeedCommit.commit L.base) v i + extra L _ i = 0
  rw [old_commit_clean L v i hi]
  simp [extra,show ¬ i.val < width L from Nat.not_lt_of_ge hi]

theorem groups_clean {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    WaitClock.Clean (sl L) (Groups.run (groups L theta) v) := by
  rw [groups,Groups.run_append,PrepareCommit.run_one]
  exact commit_clean L _

theorem compiled_formula {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    Groups.run (groups L theta) v = Groups.run (SeedCommit.groups L.base theta) v +
      extra L (total L theta (Groups.run (before L theta) v)) := by
  rw [groups,Groups.run_append,Groups.run_append,PrepareCommit.run_one,commit_ordinary,
    SeedBudget.decomposition,Groups.run_append,PrepareCommit.run_one]
  rfl

theorem fixed_groups {p : ℕ} (L : Layout p) (theta : ℚ) : (groups L theta).length = 8*width L+49 := by
  have h := SeedCommit.fixed_groups L.base theta
  rw [SeedBudget.decomposition] at h
  simp only [List.length_append,List.length_singleton] at h
  change (before L theta).length+1 = 6*width L+49 at h
  simp only [groups,List.length_append,List.length_singleton,ReturnOrdinary.fixed_groups]
  omega

theorem before_persistent {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (i : Fin p)
    (hi : i.val < width L) : Groups.run (before L theta) v i = WaitClock.clocked (sl L) v i := by
  have he := SeedBudget.body_keeps L.base theta
    (WaitClock.clocked (sl L) v) (SeedNorm.body L.base theta).length i hi
  rw [List.take_length] at he
  simpa only [before,SeedBudget.beforeCommit,Groups.run_append,Groups.run,BootTransition.clock12_eval,
    BootTransition.clockV_eval,WaitClock.stages] using he

theorem before_bound {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : WaitClock.Box v) :
    ScaleBounds.Bounded (radius L theta : ℝ) (Groups.run (before L theta) v) := by
  simpa only [List.take_length,radius] using GroupBudget.prefix_bound (before L theta) v hv (before L theta).length

theorem before_flag {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (k : Fin 2) :
    Groups.run (before L theta) v (flag L k) = v (flag L k) := by
  rw [before_persistent L theta v (flag L k) (PrepareSlots.pc_before (pl L) _)]
  apply ReadyCommit.clocked_high (rl L)
  change 17 ≤ 24 + (nl L).base.states + (ReturnSource.phase k).val
  omega

theorem before_low {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (j : Fin 17)
    (hj : j ≠ 12 ∧ j ≠ 13 ∧ j ≠ 14) :
    Groups.run (before L theta) v (SeedSlots.reg L.base j) = v (SeedSlots.reg L.base j) := by
  rw [before_persistent L theta v _ (SeedSlots.reg_before L.base j)]
  simp [WaitClock.clocked_reg,hj.1,hj.2.1,hj.2.2]

theorem compiled_off {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : WaitClock.Box v)
    (hh : v (SeedSlots.reg L.base 0) = 1)
    (hs : ∀ k, (v (flag L k) = 0 ∧ v (SeedSlots.reg L.base 10) = 0) ∨
      (v (flag L k) ≤ 1 ∧ v (SeedSlots.reg L.base 10) = 1)) :
    Groups.run (groups L theta) v = Groups.run (SeedCommit.groups L.base theta) v := by
  have hz (k : Fin 2) (i : Index L) : ReturnOrdinary.gate L theta k (Groups.run (before L theta) v) i = 0 := by
    apply gate_off L theta k _ i (before_bound L theta v hv)
    · rw [before_low L theta v 0 (by decide)]; exact hh
    · simpa only [before_flag,before_low L theta v 10 (by decide)] using hs k
  have ht : total L theta (Groups.run (before L theta) v) = fun _ => 0 := by funext i; simp [total,hz]
  rw [compiled_formula,ht]
  have he : extra L (fun _ => 0) = 0 := by funext i; simp [extra]
  rw [he,add_zero]

def Stopped {p : ℕ} (L : Layout p) (v : Vec p) : Prop :=
  ∀ j : Fin 17, 10 ≤ j.val ∧ j.val ≤ 14 → v (SeedSlots.reg L.base j) = 0

theorem clocked_stopped {p : ℕ} (L : Layout p) (v : Vec p) (hv : Stopped L v) : WaitClock.clocked (sl L) v = v := by
  have h1 : WaitClock.z1 (sl L) v = 0 := by simp [WaitClock.z1,hv 10 (by decide),hv 11 (by decide),relu]
  have h2 : WaitClock.z2 (sl L) v = 0 := by simp [WaitClock.z2,hv 10 (by decide),hv 11 (by decide),relu]
  have hn : WaitClock.next (sl L) v = 0 := by simp [WaitClock.next,hv 11 (by decide),h1,h2,relu]
  funext i
  simp only [WaitClock.clocked,h1,h2,hn]
  split_ifs with h12 h13 h14
  · subst i; exact (hv 12 (by decide)).symm
  · subst i; exact (hv 13 (by decide)).symm
  · subst i; exact (hv 14 (by decide)).symm
  · rfl

theorem compiled_active {p : ℕ} (L : Layout p) (theta : ℚ) (k : Fin 2) (v : Vec p)
    (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1) (hc : Stopped L v)
    (hf : ∀ j : Fin 2, v (flag L j) = if j = k then 1 else 0) :
    Groups.run (groups L theta) v = ReturnSource.target (pl L) k v := by
  let w := Groups.run (before L theta) v
  have he (i : Fin p) (hi : i.val < width L) : w i = v i := by
    dsimp only [w]; rw [before_persistent L theta v i hi,clocked_stopped L v hc]
  have hd : ReturnSource.target (pl L) k w = ReturnSource.target (pl L) k v :=
    ReturnSource.target_congr (pl L) k w v he
  have hgate (j : Fin 2) (i : Index L) : ReturnOrdinary.gate L theta j w i =
      if j = k then difference L k w i / 2 else 0 := by
    by_cases hj : j = k
    · subst j; rw [if_pos rfl]
      apply gate_on L theta k w i
      · exact (he _ (SeedSlots.reg_before L.base 0)).trans hh
      · exact (he _ (PrepareSlots.pc_before (pl L) _)).trans (by simpa using! hf k)
      · exact (he _ (SeedSlots.reg_before L.base 10)).trans (hc 10 (by decide))
    · rw [if_neg hj]
      apply gate_off L theta j w i (before_bound L theta v hv)
      · exact (he _ (SeedSlots.reg_before L.base 0)).trans hh
      · exact Or.inl ⟨(he _ (PrepareSlots.pc_before (pl L) _)).trans (by simpa [hj] using! hf j),
          (he _ (SeedSlots.reg_before L.base 10)).trans (hc 10 (by decide))⟩
  have ht (i : Index L) : total L theta w i = difference L k w i / 2 := by
    fin_cases k <;> simp [total,hgate]
  rw [groups,Groups.run_append,Groups.run_append,PrepareCommit.run_one,commit_ordinary]
  change Groups.eval (SeedCommit.commit L.base) w + extra L (total L theta w) = _
  funext i
  by_cases hi : i.val < width L
  · change Groups.eval (SeedCommit.commit L.base) w i + extra L (total L theta w) i = _
    rw [extra,dif_pos hi,ht]
    have hp : persistent L ⟨i.val,hi⟩ = i := Fin.ext rfl
    simp only [difference,hp,hd]
    ring
  · have hclean := old_commit_clean L w i (Nat.le_of_not_lt hi)
    simp [Pi.add_apply,extra,ReturnSource.target,hi,hclean]

end Coconut.ReturnCommit
