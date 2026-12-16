import Coconut.SeedCircuit

/-! The counter circuit is inserted into the existing ordinary table before
one shared commit. Counter/seed/control changes read only old data and the
new seven work slots; every compiler row is still cleared by that commit. -/
namespace Coconut.SeedCommit

open SeedSlots SeedCircuit FiniteCircuit

def extraMatrix {p : ℕ} (L : Layout p) : Matrix (Fin p) (Fin p) ℚ := fun i =>
  if i = counter L then (2 : ℚ) • (basis (work L 4) + basis (work L 5))
  else if i = seedprep L then (2 : ℚ) • basis (work L 6)
  else if i = pc L 13 then -basis (work L 3)
  else if i = pc L 14 then basis (work L 3) - basis (work L 2)
  else if i = ready L then basis (work L 2) else 0
noncomputable def extra {p : ℕ} (L : Layout p) (w : Fin 7 → ℝ) : Vec p := fun i =>
  if i = counter L then 2 * (w 4 + w 5)
  else if i = seedprep L then 2 * w 6
  else if i = pc L 13 then -w 3
  else if i = pc L 14 then w 3 - w 2
  else if i = ready L then w 2 else 0

def commit {p : ℕ} (L : Layout p) : Groups.Group p 2 :=
  ⟨(PrepareCommit.commit (pl L)).A + extraMatrix L, 0, 0⟩

theorem commit_eval {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.eval (commit L) v = Groups.eval (PrepareCommit.commit (pl L)) v + extra L (fun j => v (work L j)) := by
  funext i
  change dot ((PrepareCommit.commit (pl L)).A i + extraMatrix L i) v + dot (0 : Fin 2 → ℚ) _ = _
  rw [dot_zero, add_zero, dot_add]
  change _ = (dot ((PrepareCommit.commit (pl L)).A i) v + dot (0 : Fin 2 → ℚ) _) + extra L _ i
  rw [dot_zero, add_zero]
  congr 1
  simp only [extraMatrix, extra]
  split_ifs <;> simp
  ring

theorem old_commit_congr {p : ℕ} (L : Layout p) (v w : Vec p)
    (he : ∀ i : Fin p, i.val < start L → v i = w i) :
    Groups.eval (PrepareCommit.commit (pl L)) v = Groups.eval (PrepareCommit.commit (pl L)) w := by
  rw [PrepareCommit.commit_eval, PrepareCommit.commit_eval, UnifiedCommit.commit_eval, UnifiedCommit.commit_eval]
  have ho (j : Fin 10) : v (SampleSlots.work (sl L) j) = w (SampleSlots.work (sl L) j) := by
    apply he; rw [SampleSlots.work_index]; change width L + j.val < 3 * width L + 10; omega
  have hr (j : PrepareSlots.Index (pl L)) : v (UnifiedSlots.work (pl L).base j) = w (UnifiedSlots.work (pl L).base j) := by
    apply he; rw [UnifiedSlots.work_index]; change width L + 10 + j.val < 3 * width L + 10; have hj : j.val < width L := j.isLt; omega
  have hp (j : PrepareSlots.Index (pl L)) : v (PrepareSlots.work (pl L) j) = w (PrepareSlots.work (pl L) j) := by
    apply he; rw [PrepareSlots.work_index]; change 2 * width L + 10 + j.val < 3 * width L + 10; have hj : j.val < width L := j.isLt; omega
  simp only [ho, hr, hp]
  congr 1
  apply UnifiedCommit.finish_congr
  intro i hi
  exact he i (persistent_before L i hi)

theorem commit_groups {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.eval (commit L) (Groups.run (SeedCircuit.groups L) v) =
      Groups.eval (PrepareCommit.commit (pl L)) v + extra L (calculated L v) := by
  rw [commit_eval, old_commit_congr L _ v (fun i hi => groups_before L v i hi)]
  simp only [groups_work]

def ordinary {p : ℕ} (L : Layout p) (theta : ℚ) :=
  PrepareCommit.ordinary (pl L) theta ++ PrepareOrdinary.groups (pl L)
def groups {p : ℕ} (L : Layout p) (theta : ℚ) :=
  ordinary L theta ++ SeedCircuit.groups L ++ [commit L]

theorem old_decomposition {p : ℕ} (L : Layout p) (theta : ℚ) :
    PrepareCommit.groups (pl L) theta = ordinary L theta ++ [PrepareCommit.commit (pl L)] := rfl

theorem ordinary_before {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (i : Fin p) (hi : i.val < width L) :
    Groups.run (ordinary L theta) v i = WaitClock.clocked (sl L) v i := by
  rw [ordinary, Groups.run_append, PrepareOrdinary.groups_before _ _ i (by change i.val < 2 * width L + 10; omega),
    PrepareCommit.ordinary_before _ theta v i hi]

theorem compiled_formula {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    Groups.run (groups L theta) v = Groups.run (PrepareCommit.groups (pl L) theta) v +
      extra L (calculated L (WaitClock.clocked (sl L) v)) := by
  rw [groups, Groups.run_append, Groups.run_append, PrepareCommit.run_one, commit_groups,
    old_decomposition, Groups.run_append, PrepareCommit.run_one,
    calculated_congr L _ _ (fun i hi => ordinary_before L theta v i hi)]

theorem extra_zero {p : ℕ} (L : Layout p) : extra L (fun _ => 0) = 0 := by funext i; simp [extra]
theorem fixed_groups {p : ℕ} (L : Layout p) (theta : ℚ) : (groups L theta).length = 6 * width L + 49 := by
  have h := PrepareCommit.fixed_groups (pl L) theta
  rw [old_decomposition] at h
  simp only [List.length_append, List.length_singleton] at h
  change (ordinary L theta).length + 1 = 6 * width L + 42 at h
  simp only [groups, List.length_append, SeedCircuit.fixed_groups, List.length_singleton]
  omega

end Coconut.SeedCommit
