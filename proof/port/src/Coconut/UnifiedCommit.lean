import Coconut.UnifiedReady

/-! BOOT/SAMPLE and READY have disjoint correction banks and exactly one
shared rational Fend. Clock staging and both readers occur only once. -/
namespace Coconut.UnifiedCommit

open ReadySlots SampleSlots FiniteCircuit

def extraMatrix {p : ℕ} (L : UnifiedSlots.Layout p) : Matrix (Fin p) (Fin p) ℚ := fun i =>
  if hi : i.val < width L.base then
    if i = reg L.base.base 12 ∨ i = reg L.base.base 13 ∨ i = reg L.base.base 14 then 0
    else (2 : ℚ) • basis (UnifiedSlots.work L ⟨i.val, hi⟩)
  else 0
def extra {p : ℕ} (L : UnifiedSlots.Layout p) (d : Index L.base → ℝ) : Vec p := fun i =>
  if hi : i.val < width L.base then
    if i = reg L.base.base 12 ∨ i = reg L.base.base 13 ∨ i = reg L.base.base 14 then 0
    else 2 * d ⟨i.val, hi⟩
  else 0
def finish {p : ℕ} (L : UnifiedSlots.Layout p) (v : Vec p) (w : Fin 10 → ℝ) (d : Index L.base → ℝ) : Vec p :=
  BootSampleCommit.finish L.base.base v w + extra L d
def matrix {p : ℕ} (L : UnifiedSlots.Layout p) : Matrix (Fin p) (Fin p) ℚ :=
  BootSampleCommit.matrix L.base.base + extraMatrix L
def commit {p : ℕ} (L : UnifiedSlots.Layout p) : Groups.Group p 2 := ⟨matrix L, 0, 0⟩

theorem commit_eval {p : ℕ} (L : UnifiedSlots.Layout p) (v : Vec p) :
    Groups.eval (commit L) v = finish L v (fun j => v (SampleSlots.work L.base.base j))
      (fun i => v (UnifiedSlots.work L i)) := by
  funext i
  have hbase := congrFun (BootSampleCommit.matrix_eval L.base.base v) i
  change dot (BootSampleCommit.matrix L.base.base i) v = _ at hbase
  change dot (matrix L i) v + dot (0 : Fin 2 → ℚ) (fun j => relu (qmul (0 : Matrix (Fin 2) (Fin p) ℚ) v j)) = _
  rw [dot_zero, add_zero]
  change dot (BootSampleCommit.matrix L.base.base i + extraMatrix L i) v = _
  rw [dot_add, hbase]
  simp only [finish, Pi.add_apply, extraMatrix, extra]
  split_ifs <;> simp

theorem finish_off {p : ℕ} (L : UnifiedSlots.Layout p) (v : Vec p) (w : Fin 10 → ℝ) :
    finish L v w (fun _ => 0) = BootSampleCommit.finish L.base.base v w := by
  funext i
  simp [finish, extra]

theorem old_zero {p : ℕ} (L : UnifiedSlots.Layout p) (v : Vec p) :
    BootSampleCommit.finish L.base.base v (fun _ => 0) = ReadyCommit.finish L.base v (fun _ => 0) := by
  funext i
  by_cases hw : i.val < width L.base
  · have hw' : ¬ NoPELayout.workStart L.base.base.base ≤ i.val := Nat.not_le_of_lt hw
    by_cases hf : ∃ j : Fin 17, i = reg L.base.base j
    · obtain ⟨j, rfl⟩ := hf
      have hrange (k : Fin 17) : (reg L.base.base k).val < width L.base := reg_before _ k
      have hnrange (k : Fin 17) : ¬ NoPELayout.workStart L.base.base.base ≤ (reg L.base.base k).val := Nat.not_le_of_lt (reg_before _ k)
      fin_cases j <;> simp [BootSampleCommit.finish, SampleCommit.finish, ReadyCommit.finish, hrange, hnrange,
        BootSampleSlots.boot_ne_reg, SampleSlots.reg_ne_pc, SampleSlots.value_ne_reg, SampleSlots.bit_ne_reg,
        Ne.symm, SampleSlots.reg_inj]
    · have hn : ∀ j : Fin 17, i ≠ reg L.base.base j := by simpa using hf
      simp [BootSampleCommit.finish, SampleCommit.finish, ReadyCommit.finish, hw, hw', hn]
  · have hw' : NoPELayout.workStart L.base.base.base ≤ i.val := by change width L.base ≤ i.val; omega
    have hn : i ≠ BootSampleSlots.boot L.base.base := by
      intro he; have := congrArg Fin.val he; have hb : (BootSampleSlots.boot L.base.base).val < width L.base := BootSampleSlots.boot_before _; omega
    have hp : i ≠ pc L.base.base 0 := by
      intro he; have := congrArg Fin.val he; have hb : (pc L.base.base 0).val < width L.base := pc_before _ _; omega
    simp [BootSampleCommit.finish, SampleCommit.finish, ReadyCommit.finish, hw, hw', hn, hp]

theorem finish_ready {p : ℕ} (L : UnifiedSlots.Layout p) (v : Vec p) (d : Index L.base → ℝ) :
    finish L v (fun _ => 0) d = ReadyCommit.finish L.base v d := by
  rw [finish, old_zero]
  funext i
  simp only [Pi.add_apply, ReadyCommit.finish, extra]
  split_ifs <;> simp

theorem finish_congr {p : ℕ} (L : UnifiedSlots.Layout p) (v w : Vec p)
    (he : ∀ i : Fin p, i.val < width L.base → v i = w i) (u : Fin 10 → ℝ) (d : Index L.base → ℝ) :
    finish L v u d = finish L w u d := by
  funext i
  have hr (j : Fin 17) : v (reg L.base.base j) = w (reg L.base.base j) := he _ (reg_before _ _)
  by_cases hi : i.val < width L.base
  · simp [finish, BootSampleCommit.finish, SampleCommit.finish, he i hi, hr]
  · have hi' : NoPELayout.workStart L.base.base.base ≤ i.val := by change width L.base ≤ i.val; omega
    have hn : i ≠ BootSampleSlots.boot L.base.base := by
      intro h; have := congrArg Fin.val h; have hb : (BootSampleSlots.boot L.base.base).val < width L.base := BootSampleSlots.boot_before _; omega
    have hp : i ≠ pc L.base.base 0 := by
      intro h; have := congrArg Fin.val h; have hb : (pc L.base.base 0).val < width L.base := pc_before _ _; omega
    simp [finish, BootSampleCommit.finish, SampleCommit.finish, hi', hn, hp]

theorem commit_ready_groups {p : ℕ} (L : UnifiedSlots.Layout p) (v : Vec p) :
    Groups.eval (commit L) (Groups.run (UnifiedReady.groups L) v) =
      finish L v (fun j => v (SampleSlots.work L.base.base j)) (ReadyOrdinary.gate L.base v) := by
  rw [commit_eval]
  simp only [UnifiedReady.groups_old_work, UnifiedReady.groups_work]
  apply finish_congr
  intro i hi
  exact UnifiedReady.groups_before L v i (by omega)

def groups {p : ℕ} (L : UnifiedSlots.Layout p) (theta : ℚ) : List (Groups.Group p 2) :=
  [BootTransition.clock12Group L.base.base.base, BootTransition.clockVGroup L.base.base.base] ++
    UnifiedMask.groups L.base theta ++ UnifiedReady.groups L ++ [commit L]

theorem fixed_groups {p : ℕ} (L : UnifiedSlots.Layout p) (theta : ℚ) : (groups L theta).length = width L.base + 42 := by
  simp [groups, UnifiedMask.fixed_groups, UnifiedReady.fixed_groups]; omega

theorem compiled_formula {p : ℕ} (L : UnifiedSlots.Layout p) (theta : ℚ) (v : Vec p) :
    let z := WaitClock.clocked L.base.base v
    let y := Groups.run (UnifiedMask.groups L.base theta) z
    Groups.run (groups L theta) v = finish L z (fun j => y (SampleSlots.work L.base.base j)) (ReadyOrdinary.gate L.base z) := by
  dsimp only
  rw [groups, Groups.run_append, Groups.run_append, Groups.run_append]
  simp only [Groups.run, BootTransition.clock12_eval, BootTransition.clockV_eval, WaitClock.stages, commit_ready_groups]
  have he (i : Fin p) (hi : i.val < width L.base) : Groups.run (UnifiedMask.groups L.base theta) (WaitClock.clocked L.base.base v) i = WaitClock.clocked L.base.base v i :=
    UnifiedMask.run_before L.base _ _ i hi
  have hg : ReadyOrdinary.gate L.base (Groups.run (UnifiedMask.groups L.base theta) (WaitClock.clocked L.base.base v)) =
      ReadyOrdinary.gate L.base (WaitClock.clocked L.base.base v) := by funext i; exact ReadyOrdinary.gate_congr L.base _ _ he i
  rw [hg]
  exact finish_congr L _ _ he _ _

end Coconut.UnifiedCommit
