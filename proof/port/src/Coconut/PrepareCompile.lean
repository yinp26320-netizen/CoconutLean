import Coconut.PrepareCommit

/-! Compatibility is proved for the generated group table. The added source
prefix is selected by old PCs; existing BOOT/LENGTH/SAMPLE, READY and WAIT
keep their semantics wherever the new entry PCs are inactive. -/
namespace Coconut.PrepareCompile

open PrepareSlots PrepareSource PrepareData PrepareOrdinary PrepareCommit SampleSlots WaitClock

theorem pc_boot {p : ℕ} (L : PrepareSlots.Layout p) : PrepareSlots.pc L 0 = BootSampleSlots.boot (sl L) := by apply Fin.ext; rfl
theorem pc_length {p : ℕ} (L : PrepareSlots.Layout p) : PrepareSlots.pc L 1 = SampleSlots.pc (sl L) 0 := by apply Fin.ext; rfl
theorem pc_sample {p : ℕ} (L : PrepareSlots.Layout p) : PrepareSlots.pc L 8 = SampleSlots.pc (sl L) 1 := by apply Fin.ext; rfl
theorem pc_long {p : ℕ} (L : PrepareSlots.Layout p) : PrepareSlots.pc L 9 = SampleSlots.pc (sl L) 2 := by apply Fin.ext; rfl
theorem pc_ready {p : ℕ} (L : PrepareSlots.Layout p) : PrepareSlots.pc L 7 = ReadySlots.ready (rl L) := by apply Fin.ext; rfl
theorem phase_not_old (k : Fin 5) : phase k ≠ 0 ∧ phase k ≠ 1 ∧ phase k ≠ 8 := by fin_cases k <;> decide

theorem state_ready_zero {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (hv : State L (phase k) v) :
    v (ReadySlots.ready (rl L)) = 0 := by
  rw [← pc_ready, control_pc L v _ hv.control]
  exact if_neg (Ne.symm (phase_ne_ready k))

theorem old_stationary {p : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) (k : Fin 5) (v : Vec p)
    (hv : State L (phase k) v) : Groups.run (UnifiedCommit.groups L.base theta) v = v := by
  have hb : v (BootSampleSlots.boot (sl L)) = 0 := by
    rw [← pc_boot, control_pc L v _ hv.control]; exact if_neg (Ne.symm (phase_not_old k).1)
  have hl : v (SampleSlots.pc (sl L) 0) = 0 := by
    rw [← pc_length, control_pc L v _ hv.control]; exact if_neg (Ne.symm (phase_not_old k).2.1)
  have hs : v (SampleSlots.pc (sl L) 1) = 0 := by
    rw [← pc_sample, control_pc L v _ hv.control]; exact if_neg (Ne.symm (phase_not_old k).2.2)
  rw [UnifiedCompile.compiled_old L.base theta v hv.idle hv.box hv.carrier (state_ready_zero L k v hv),
    BootSampleCommit.step_sample _ theta v hb]
  exact BootSampleFlow.sample_stationary (sl L) theta v hv.idle hl hs (hv.box _) hv.bit hv.clean

theorem total_active {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (hv : State L (phase k) v) (i : Index L) :
    total L v i = (target L k v (persistent L i) - v (persistent L i)) / 2 := by
  have hr := state_ready_zero L k v hv
  have hI := hv.idle 10 (by decide)
  have hg (j : Fin 5) : PrepareOrdinary.gate L j v i = if j = k then (target L k v (persistent L i) - v (persistent L i)) / 2 else 0 := by
    by_cases he : j = k
    · subst j; rw [if_pos rfl]; exact gate_on L k v i hv.carrier (by simpa using control_pc L v _ hv.control (phase k)) hr hI
    · rw [if_neg he]
      apply gate_off L j v i hv.box hv.carrier
      refine Or.inl ⟨?_, hr, hI⟩
      rw [control_pc L v _ hv.control]
      exact if_neg (fun h => he (phase_inj h))
  fin_cases k <;> simp [total, hg]

theorem compiled_phase {p : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) (k : Fin 5) (v : Vec p)
    (hv : State L (phase k) v) : Groups.run (PrepareCommit.groups L theta) v = target L k v := by
  rw [compiled_formula, UnifiedCompile.clocked_idle (sl L) v hv.idle, old_stationary L theta k v hv]
  funext i
  change v i + extra L (total L v) i = target L k v i
  by_cases hi : i.val < width L
  · simp only [extra, dif_pos hi]
    split_ifs with hz
    · rcases hz with rfl | rfl | rfl <;> simp [target_reg]
    · rw [total_active L k v hv]
      have he : persistent L ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [he]; ring
  · have hw : NoPELayout.workStart (sl L).base ≤ i.val := Nat.le_of_not_lt hi
    simp [extra, target, hi, hv.clean i hw]

def Quiet {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) : Prop := ∀ k, v (PrepareSlots.pc L (phase k)) = 0
theorem compiled_old {p : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) (v : Vec p) (hv : SampleCommit.Idle (sl L) v)
    (hb : Box v) (hh : v (reg (sl L) 0) = 1) (hr : v (ReadySlots.ready (rl L)) = 0) (hq : Quiet L v) :
    Groups.run (PrepareCommit.groups L theta) v = BootSampleCommit.step (sl L) theta v := by
  rw [compiled_off L theta v (fun i => by
    rw [UnifiedCompile.clocked_idle _ v hv]
    exact total_off L v i hb hh (fun k => Or.inl ⟨hq k, hr, hv 10 (by decide)⟩))]
  exact UnifiedCompile.compiled_old L.base theta v hv hb hh hr

theorem clocked_ready {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) :
    clocked (sl L) v (ReadySlots.ready (rl L)) = v (ReadySlots.ready (rl L)) := by
  apply ReadyCommit.clocked_high
  exact le_trans (by decide) (ReadySlots.control_range (rl L) _).1

theorem compiled_ready {p : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) (v : Vec p) (hb : Box v)
    (hh : v (reg (sl L) 0) = 1) (hr : v (ReadySlots.ready (rl L)) = 1)
    (hI : v (reg (sl L) 10) = 0) (ht : v (reg (sl L) 11) = 0) :
    Groups.run (PrepareCommit.groups L theta) v = ReadyReset.reset (rl L) v := by
  have hbc := UnifiedCompile.clocked_ready_box (rl L) v hb hI ht
  have hhc : clocked (sl L) v (reg (sl L) 0) = 1 := by simpa [clocked_reg] using hh
  have hIc : clocked (sl L) v (reg (sl L) 10) = 0 := by simpa [clocked_reg] using hI
  have hrc : clocked (sl L) v (ReadySlots.ready (rl L)) = 1 := by rw [clocked_ready]; exact hr
  rw [compiled_off L theta v (fun i => total_off L _ i hbc hhc (fun _ => Or.inr (Or.inl ⟨hrc, hIc⟩)))]
  exact UnifiedCompile.compiled_ready L.base theta v hb hh hr hI ht

theorem compiled_wait {p m : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) (v : Vec p) (hv : WaitState.Waiting (sl L) m v) :
    Groups.run (PrepareCommit.groups L theta) v = WaitClock.step (sl L) v := by
  have ht := WaitState.waiting_clock_bounds (sl L) m v hv
  have hb := clocked_box (sl L) v hv.box hv.waiting ht
  have hh : clocked (sl L) v (reg (sl L) 0) = 1 := by simpa [clocked_reg] using hv.carrier
  have hI : clocked (sl L) v (reg (sl L) 10) = 1 := by simpa [clocked_reg] using hv.waiting
  rw [compiled_off L theta v (fun i => total_off L _ i hb hh (fun _ => Or.inr (Or.inr hI)))]
  exact UnifiedCompile.compiled_wait L.base theta v hv

theorem quiet_group {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (i : Index L)
    (hb : Box v) (hh : v (reg (sl L) 0) = 1) (hI : v (reg (sl L) 10) = 1) (hw : Clean (sl L) v) :
    Groups.eval (group L k i) v = v := by
  have hz : v (PrepareSlots.work L i) = 0 := hw _ (by rw [PrepareSlots.work_index]; change width L ≤ 2 * width L + 10 + i.val; omega)
  rw [group_eval, gate_off L k v i hb hh (Or.inr (Or.inr hI)), hz]
  simp only [ite_self, zero_add]
  rw [← hz, Function.update_eq_self]

theorem prep_wait_prefix {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (n : ℕ)
    (hb : Box v) (hh : v (reg (sl L) 0) = 1) (hI : v (reg (sl L) 10) = 1) (hw : Clean (sl L) v) :
    Groups.run ((PrepareOrdinary.groups L).take n) v = v := by
  have halt (g : Groups.Group p 2) (hg : g ∈ PrepareOrdinary.groups L) : Groups.eval g v = v := by
    obtain ⟨i, _, hg⟩ := List.mem_flatMap.mp hg
    simp only [coordinate, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact quiet_group L _ v i hb hh hI hw
  have run (xs : List (Groups.Group p 2)) (hm : ∀ g ∈ xs, g ∈ PrepareOrdinary.groups L) : Groups.run xs v = v := by
    induction xs with
    | nil => rfl
    | cons g xs ih => rw [Groups.run, halt g (hm g (by simp))]; exact ih (fun a ha => hm a (by simp [ha]))
  exact run _ (fun _ hg => List.mem_of_mem_take hg)

theorem ordinary_wait_prefix {p m : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) (v : Vec p)
    (hv : WaitState.Waiting (sl L) m v) (n : ℕ) :
    Groups.run ((UnifiedMask.groups (rl L) theta ++ UnifiedReady.groups L.base ++ PrepareOrdinary.groups L).take n)
      (clocked (sl L) v) = clocked (sl L) v := by
  rw [List.take_append, Groups.run_append, UnifiedCompile.ordinary_wait_prefix L.base theta v hv]
  apply prep_wait_prefix
  · exact clocked_box (sl L) v hv.box hv.waiting (WaitState.waiting_clock_bounds (sl L) m v hv)
  · simpa [clocked_reg] using hv.carrier
  · simpa [clocked_reg] using hv.waiting
  · exact clocked_clean (sl L) v hv.clean

end Coconut.PrepareCompile
