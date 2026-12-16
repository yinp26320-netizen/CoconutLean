import Coconut.WaitSuppression

/-! Exact WAIT semantics of the existing generated group list and shared
commit, including the freshly updated clock intermediates. -/
namespace Coconut.WaitCompile

open SampleSlots BootSampleSlots WaitClock WaitSuppression

theorem commit_clocked {p : ℕ} (L : Layout p) (v : Vec p) :
    BootSampleCommit.finish L (clocked L v) (0 : Fin 10 → ℝ) = step L v := by
  funext i
  by_cases hb : i = boot L
  · subst i
    simp [BootSampleCommit.finish, step, clocked,
      Nat.not_le_of_lt (boot_before L), boot_ne_reg]
  · simp only [BootSampleCommit.finish, if_neg hb, Pi.zero_apply, add_zero, ite_self]
    by_cases hf : ∃ j : Fin 17, i = reg L j
    · obtain ⟨j, rfl⟩ := hf
      have hv := fun k => (value_ne_reg L k).symm
      have hbit := fun k => (bit_ne_reg L k).symm
      fin_cases j <;>
        simp [SampleCommit.finish, step, clocked_reg, hv, hbit, Nat.not_le_of_lt (reg_before L _)]
    · have hn : ∀ j : Fin 17, i ≠ reg L j := by simpa using hf
      simp [SampleCommit.finish, step, clocked, hn]

theorem compiled_wait {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hw : Clean L v) (hi : v (reg L 10) = 1) (h0 : v (reg L 0) = 1) (hb : Box v)
    (ht : 0 ≤ v (reg L 11) ∧ v (reg L 11) ≤ 1 / 4)
    (hth : -1 ≤ (theta : ℝ) ∧ (theta : ℝ) ≤ 1) :
    Groups.run (BootSampleCommit.groups L theta) v = step L v := by
  have hc := clocked_clean L v hw
  have hbox := clocked_box L v hb hi ht
  have hI : clocked L v (reg L 10) = 1 := by simpa [clocked_reg] using hi
  have hH : clocked L v (reg L 0) = 1 := by simpa [clocked_reg] using h0
  rw [BootSampleCommit.groups, Groups.run_append, Groups.run_append]
  simp only [Groups.run, BootTransition.clock12_eval, BootTransition.clockV_eval, stages]
  rw [run_quiet L _ _ hc (quiet_program L theta _ hc hI hH hbox hth),
    compile_quiet L _ _ hc (quiet_boot L _ hI hbox), BootSampleCommit.commit_eval]
  have hz : (fun j => clocked L v (work L j)) = (0 : Fin 10 → ℝ) := by
    funext j
    exact clean_work L _ hc j
  rw [hz, commit_clocked]

/-- Every ordinary prefix has zero compilation coordinates even on the
terminating pass, because it reads old I=1 until the sole final commit. -/
theorem ordinary_prefix {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hw : Clean L v) (hi : v (reg L 10) = 1) (h0 : v (reg L 0) = 1) (hb : Box v)
    (ht : 0 ≤ v (reg L 11) ∧ v (reg L 11) ≤ 1 / 4)
    (hth : -1 ≤ (theta : ℝ) ∧ (theta : ℝ) ≤ 1) (k : ℕ) :
    Groups.run (((SampleOrdinary.program L theta ++ [BootSampleCommit.flag L]).take k).map (SampleOrdinary.compile L))
      (clocked L v) = clocked L v :=
  prefix_zero L theta _ (clocked_clean L v hw) (by simpa [clocked_reg] using hi)
    (by simpa [clocked_reg] using h0) (clocked_box L v hb hi ht) hth k

end Coconut.WaitCompile
