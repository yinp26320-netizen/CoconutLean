import Coconut.BootSampleSlots

/-! BOOT correction followed by one shared Fend, not two sequential commits.
The old SAMPLE body is unchanged. Its no-longer-live w0 stores the BOOT gate. -/
namespace Coconut.BootSampleCommit

open SampleSlots BootSampleSlots FiniteCircuit

def flag {p : ℕ} (L : Layout p) : SampleOrdinary.Instruction p :=
  SampleOrdinary.pos L 0 (basis (boot L)) 1 1

def finish {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) : Vec p := fun i =>
  if i = boot L then v i - w 0
  else if i = pc L 0 then SampleCommit.finish L v w i + w 0
  else SampleCommit.finish L v w i

def matrix {p : ℕ} (L : Layout p) : Matrix (Fin p) (Fin p) ℚ := fun i =>
  if i = boot L then basis i - basis (work L 0)
  else if i = pc L 0 then SampleCommit.matrix L i + basis (work L 0)
  else SampleCommit.matrix L i

def commit {p : ℕ} (L : Layout p) : Groups.Group p 2 := ⟨matrix L, 0, 0⟩

theorem matrix_eval {p : ℕ} (L : Layout p) (v : Vec p) :
    qmul (matrix L) v = finish L v (fun j => v (work L j)) := by
  have hbase : qmul (SampleCommit.matrix L) v = SampleCommit.finish L v (fun j => v (work L j)) := by
    funext i
    simpa [Groups.eval, source, SampleCommit.group, qmul] using congrFun (SampleCommit.group_eval L v) i
  funext i
  change dot (matrix L i) v = _
  by_cases hb : i = boot L
  · simp [matrix, finish, hb]
  · by_cases hc : i = pc L 0
    · simp only [matrix, if_neg hb, if_pos hc, dot_add, dot_basis, finish]
      exact congrArg (fun x => x + v (work L 0)) (congrFun hbase i)
    · simp only [matrix, if_neg hb, if_neg hc, finish]
      exact congrFun hbase i

theorem commit_eval {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.eval (commit L) v = finish L v (fun j => v (work L j)) := by
  funext i
  simpa [Groups.eval, source, commit, qmul] using congrFun (matrix_eval L v) i

theorem commit_pack {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) :
    Groups.eval (commit L) (pack L v w) = finish L v w := by
  have he : SampleCommit.finish L (pack L v w) w = SampleCommit.finish L v w := by
    simpa only [SampleCommit.group_eval, pack_work] using SampleCommit.group_pack L v w
  rw [commit_eval]
  simp only [pack_work]
  funext i
  by_cases hb : i = boot L
  · subst i; simp [finish]
  · simp [finish, hb, he]

def groups {p : ℕ} (L : Layout p) (theta : ℚ) : List (Groups.Group p 2) :=
  [BootTransition.clock12Group L.base, BootTransition.clockVGroup L.base] ++
    (SampleOrdinary.program L theta).map (SampleOrdinary.compile L) ++
    [SampleOrdinary.compile L (flag L), commit L]

theorem fixed_groups {p : ℕ} (L : Layout p) (theta : ℚ) : (groups L theta).length = 42 := by
  simp [groups, SampleOrdinary.fixed_groups]

noncomputable def step {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) : Vec p := fun i =>
  if i = boot L then v i - relu (v (boot L))
  else if i = pc L 0 then SampleCommit.step L theta v i + relu (v (boot L))
  else SampleCommit.step L theta v i

theorem compiled_step {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (h0 : v (reg L 0) = 1) (hv : SampleCommit.Idle L v) :
    Groups.run (groups L theta) v = step L theta v := by
  have hi := hv 10 (by decide)
  rw [groups, Groups.run_append, Groups.run_append]
  simp only [Groups.run, BootTransition.clock12_eval, BootTransition.clockV_eval,
    SampleCommit.clock12_idle L v hv, SampleCommit.clockV_idle L v hv]
  conv_lhs => rw [← pack_self L v]
  rw [SampleOrdinary.compile_run, SampleOrdinary.compile_eval,
    flag, SampleOrdinary.pos_eval L 0 (basis (boot L)) 1 1 v _ hi, commit_pack]
  obtain ⟨_, _, h5, h6, h7, h8, h9⟩ := SampleOrdinary.program_outputs L theta v (fun j => v (work L j)) h0 hi
  funext i
  simp only [dot_basis, pack_boot, Rat.cast_one, one_mul, step, finish, SampleCommit.step,
    SampleCommit.finish, Function.update_apply, Fin.reduceEq, ite_true, ite_false, h5, h6, h7, h8, h9]
  simp only [SampleCommit.corrections, Fin.reduceEq, ite_false, ite_true]

theorem step_sample {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hb : v (boot L) = 0) :
    step L theta v = SampleCommit.step L theta v := by
  funext i
  by_cases hi : i = boot L
  · subst i; simp [step, hb, sample_keeps_boot, relu]
  · simp [step, hi, hb, relu]

theorem step_work {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (i : Fin p)
    (hi : NoPELayout.workStart L.base ≤ i.val) : step L theta v i = 0 := by
  have hb : i ≠ boot L := by intro h; have := congrArg Fin.val h; have := boot_before L; omega
  have hc : i ≠ pc L 0 := by intro h; have := congrArg Fin.val h; have := pc_before L 0; omega
  simp [step, hb, hc, SampleCommit.step, SampleCommit.finish_work L _ _ i hi]

end Coconut.BootSampleCommit
