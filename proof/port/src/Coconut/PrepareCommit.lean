import Coconut.PrepareOrdinary
import Coconut.PrepareData

/-! The existing unified ordinary table is extended before its unique Fend.
No earlier Fend is executed; the generated new matrix sums both work banks. -/
namespace Coconut.PrepareCommit

open PrepareSlots PrepareSource PrepareOrdinary SampleSlots FiniteCircuit

theorem run_one {p r : ℕ} (g : Groups.Group p r) (v : Vec p) : Groups.run [g] v = Groups.eval g v := rfl

def extraMatrix {p : ℕ} (L : PrepareSlots.Layout p) : Matrix (Fin p) (Fin p) ℚ := fun i =>
  if hi : i.val < width L then
    if i = reg (sl L) 12 ∨ i = reg (sl L) 13 ∨ i = reg (sl L) 14 then 0
    else (2 : ℚ) • basis (PrepareSlots.work L ⟨i.val, hi⟩)
  else 0
def extra {p : ℕ} (L : PrepareSlots.Layout p) (d : Index L → ℝ) : Vec p := fun i =>
  if hi : i.val < width L then
    if i = reg (sl L) 12 ∨ i = reg (sl L) 13 ∨ i = reg (sl L) 14 then 0
    else 2 * d ⟨i.val, hi⟩
  else 0
def commit {p : ℕ} (L : PrepareSlots.Layout p) : Groups.Group p 2 :=
  ⟨UnifiedCommit.matrix L.base + extraMatrix L, 0, 0⟩

theorem commit_eval {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) :
    Groups.eval (commit L) v = Groups.eval (UnifiedCommit.commit L.base) v +
      extra L (fun i => v (PrepareSlots.work L i)) := by
  funext i
  change dot (UnifiedCommit.matrix L.base i + extraMatrix L i) v + dot (0 : Fin 2 → ℚ) _ = _
  rw [dot_zero, add_zero, dot_add]
  change _ = (dot (UnifiedCommit.matrix L.base i) v + dot (0 : Fin 2 → ℚ) _) + extra L _ i
  rw [dot_zero, add_zero]
  congr 1
  simp only [extraMatrix, extra]
  split_ifs <;> simp

theorem old_work_preserved {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (j : Fin 10) :
    Groups.run (PrepareOrdinary.groups L) v (SampleSlots.work (sl L) j) = v (SampleSlots.work (sl L) j) := by
  apply groups_before
  rw [SampleSlots.work_index]
  change width L + j.val < 2 * width L + 10
  omega
theorem ready_work_preserved {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (j : Index L) :
    Groups.run (PrepareOrdinary.groups L) v (UnifiedSlots.work L.base j) = v (UnifiedSlots.work L.base j) := by
  apply groups_before
  rw [UnifiedSlots.work_index]
  change width L + 10 + j.val < 2 * width L + 10
  omega

theorem commit_groups {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) :
    Groups.eval (commit L) (Groups.run (PrepareOrdinary.groups L) v) =
      Groups.eval (UnifiedCommit.commit L.base) v + extra L (total L v) := by
  rw [commit_eval, UnifiedCommit.commit_eval, UnifiedCommit.commit_eval]
  simp only [groups_work, old_work_preserved, ready_work_preserved]
  congr 1
  apply UnifiedCommit.finish_congr
  intro i hi
  apply groups_before
  change i.val < width L at hi
  omega

def ordinary {p : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) : List (Groups.Group p 2) :=
  [BootTransition.clock12Group (nl L), BootTransition.clockVGroup (nl L)] ++
    UnifiedMask.groups (rl L) theta ++ UnifiedReady.groups L.base
def groups {p : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) : List (Groups.Group p 2) :=
  ordinary L theta ++ PrepareOrdinary.groups L ++ [commit L]

theorem old_decomposition {p : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) :
    UnifiedCommit.groups L.base theta = ordinary L theta ++ [UnifiedCommit.commit L.base] := rfl

theorem ordinary_before {p : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) (v : Vec p) (i : Fin p)
    (hi : i.val < width L) : Groups.run (ordinary L theta) v i = WaitClock.clocked (sl L) v i := by
  rw [ordinary, Groups.run_append, Groups.run_append]
  rw [UnifiedReady.groups_before _ _ i (by change i.val < width L + 10; omega), UnifiedMask.groups,
    UnifiedMask.run_before (rl L) _ _ i hi]
  simp only [Groups.run, BootTransition.clock12_eval, BootTransition.clockV_eval, WaitClock.stages]

theorem compiled_formula {p : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) (v : Vec p) :
    Groups.run (groups L theta) v = Groups.run (UnifiedCommit.groups L.base theta) v +
      extra L (total L (WaitClock.clocked (sl L) v)) := by
  rw [groups, Groups.run_append, Groups.run_append]
  rw [run_one, commit_groups, old_decomposition, Groups.run_append, run_one]
  have ht : total L (Groups.run (ordinary L theta) v) = total L (WaitClock.clocked (sl L) v) := by
    funext i
    exact total_congr L _ _ (fun j hj => ordinary_before L theta v j hj) i
  rw [ht]

theorem extra_zero {p : ℕ} (L : PrepareSlots.Layout p) : extra L (fun _ => 0) = 0 := by
  funext i; simp [extra]
theorem compiled_off {p : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) (v : Vec p)
    (hz : ∀ i, total L (WaitClock.clocked (sl L) v) i = 0) :
    Groups.run (groups L theta) v = Groups.run (UnifiedCommit.groups L.base theta) v := by
  rw [compiled_formula, show total L (WaitClock.clocked (sl L) v) = fun _ => 0 from funext hz, extra_zero, add_zero]

theorem fixed_groups {p : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) : (groups L theta).length = 6 * width L + 42 := by
  simp [groups, ordinary, UnifiedMask.fixed_groups, UnifiedReady.fixed_groups, PrepareOrdinary.fixed_groups]
  simp only [width, rl]
  omega

end Coconut.PrepareCommit
