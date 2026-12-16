import Coconut.PrepareNetwork

/-! Source-level reachability of the selected long-input SAMPLE successor.
The two source steps are the already compiled comparison and branch; the
query prefix is only attached to this explicitly chosen successor. -/
namespace Coconut.PrepareSample

open PrepareSlots PrepareData SampleSlots SampleFlow WaitClock

def oldPC (q : Fin 4) : Fin 15 := ![1, 8, 9, 10] q

theorem old_pc {p : ℕ} (L : PrepareSlots.Layout p) (q : Fin 4) :
    PrepareSlots.pc L (oldPC q) = SampleSlots.pc (sl L) q := by
  fin_cases q <;> apply Fin.ext <;> rfl

theorem full_control {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (q : Fin 4)
    (hc : SampleProtected.FullControl (sl L) v q) : PrepareData.Control L v (oldPC q) := by
  intro i hi
  rw [old_pc]
  apply hc i _ hi.2
  have hh := Initialization.boot_large (nl L).base
  exact le_trans hh hi.1

theorem step_clean {p : ℕ} (L : SampleSlots.Layout p) (theta : ℚ) (v : Vec p) :
    Clean L (SampleCommit.step L theta v) := fun i hi => SampleCommit.finish_work L v _ i hi

theorem step_box {p : ℕ} (L : SampleSlots.Layout p) (theta : ℚ) (v : Vec p) (hv : Box v)
    (hi : SampleCommit.Idle L v) (q : Fin 4) (hc : SampleFlow.Control L (SampleCommit.step L theta v) q)
    (hx : -1 ≤ SampleCommit.step L theta v (value L) ∧ SampleCommit.step L theta v (value L) ≤ 1)
    (hb : 0 ≤ SampleCommit.step L theta v (bit L) ∧ SampleCommit.step L theta v (bit L) ≤ 1) :
    Box (SampleCommit.step L theta v) := by
  intro i
  by_cases hw : NoPELayout.workStart L.base ≤ i.val
  · rw [step_clean L theta v i hw]; norm_num
  · by_cases hf : ∃ j : Fin 17, i = reg L j
    · obtain ⟨j, rfl⟩ := hf
      rw [step_reg L theta v hi j]; exact hv _
    · by_cases hp : ∃ j : Fin 4, i = SampleSlots.pc L j
      · obtain ⟨j, rfl⟩ := hp
        rw [hc j]; split_ifs <;> norm_num
      · by_cases hx' : i = value L
        · subst i; exact hx
        · by_cases hb' : i = bit L
          · subst i; constructor <;> linarith [hb.1, hb.2]
          · have hlo : 17 ≤ i.val := by
              by_contra h
              have hj : i.val < 17 := by omega
              exact hf ⟨⟨i.val, hj⟩, Fin.ext rfl⟩
            rw [SampleProtected.step_other L theta v i hlo (by omega) (by simpa using hp) hx' hb']
            exact hv _

theorem step_state {p : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) (v : Vec p)
    (hv : Box v) (hi : SampleCommit.Idle (sl L) v) (hr : Initialization.Ready (nl L).base v)
    (hh : v (reg (sl L) 0) = 1) (q : Fin 4) (hc : SampleProtected.FullControl (sl L) (SampleCommit.step (sl L) theta v) q)
    (hx : -1 ≤ SampleCommit.step (sl L) theta v (value (sl L)) ∧ SampleCommit.step (sl L) theta v (value (sl L)) ≤ 1)
    (hb : 0 ≤ SampleCommit.step (sl L) theta v (bit (sl L)) ∧ SampleCommit.step (sl L) theta v (bit (sl L)) ≤ 1) :
    State L (oldPC q) (SampleCommit.step (sl L) theta v) := by
  refine ⟨step_box (sl L) theta v hv hi q (SampleProtected.control_of_full _ _ _ hc) hx hb,
    step_ready _ theta v hi hr, ?_, step_idle _ theta v hi, step_clean _ theta v, full_control L _ q hc, hb⟩
  rw [step_reg _ theta v hi]; exact hh

noncomputable def initial {p : ℕ} (L : PrepareSlots.Layout p) (c : ℚ) (n : ℕ) : Vec p :=
  BootTransition.profile (nl L) c (BosRead.fingerprint n) true
noncomputable def first {p : ℕ} (L : PrepareSlots.Layout p) (c : ℚ) (n : ℕ) : Vec p :=
  SampleCommit.step (sl L) (23 / 100) (initial L c n)
noncomputable def second {p : ℕ} (L : PrepareSlots.Layout p) (c : ℚ) (n : ℕ) : Vec p :=
  SampleCommit.step (sl L) (23 / 100) (first L c n)

theorem first_control {p : ℕ} (L : PrepareSlots.Layout p) (c : ℚ) (n : ℕ) :
    SampleProtected.FullControl (sl L) (first L c n) 1 := by
  obtain ⟨_, _, _, hc, hb, _⟩ := SampleHandoff.entry_conditions (sl L) c n
  exact SampleProtected.full_step _ _ _ 0 1 hc (entry_control _ _ _ (SampleProtected.control_of_full _ _ _ hc) hb)

theorem first_state {p : ℕ} (L : PrepareSlots.Layout p) (c : ℚ) (n : ℕ)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) : State L 8 (first L c n) := by
  obtain ⟨hi, hr, hh, hpc, _, _⟩ := SampleHandoff.entry_conditions (sl L) c n
  have he := entry_value (sl L) (23 / 100) (initial L c n) (SampleProtected.control_of_full _ _ _ hpc)
  have ha := amplify_range (initial L c n (reg (sl L) 7) - (23 / 100 : ℚ))
  dsimp only [initial] at he ha
  apply step_state L _ _ (UnifiedInput.profile_box (sl L) c _ true hc (UnifiedInput.fingerprint_box n)) hi hr hh 1 (first_control L c n)
  · rw [he.1]; exact ha
  · rw [he.2]; constructor <;> linarith

theorem first_long {p n : ℕ} (L : PrepareSlots.Layout p) (c : ℚ) (hn : 3 ≤ n) :
    first L c n (value (sl L)) = -1 ∧ first L c n (bit (sl L)) = 0 := by
  obtain ⟨_, _, _, hc, _, hu⟩ := SampleHandoff.entry_conditions (sl L) c n
  have h := entry_first (sl L) (initial L c n) (SampleProtected.control_of_full _ _ _ hc) (by omega : 1 ≤ n) hu
  simpa only [show ¬ n ≤ 2 by omega, ↓reduceIte, decide_false, boolReal, Bool.false_eq_true] using! h

theorem second_control {p n : ℕ} (L : PrepareSlots.Layout p) (c : ℚ) (hn : 3 ≤ n) :
    SampleProtected.FullControl (sl L) (second L c n) 2 := by
  have h := first_control L c n
  exact SampleProtected.full_step _ _ _ 1 2 h (sample_control _ _ _ false (SampleProtected.control_of_full _ _ _ h) (first_long L c hn).2)

theorem second_state {p n : ℕ} (L : PrepareSlots.Layout p) (c : ℚ)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 3 ≤ n) : State L 9 (second L c n) := by
  have hv := first_state L c n hc
  have hp : first L c n (SampleSlots.pc (sl L) 0) = 0 := by
    simpa using SampleProtected.control_of_full _ _ _ (first_control L c n) 0
  have he := nonentry_values (sl L) (23 / 100) (first L c n) hp (hv.box _) hv.bit
  apply step_state L _ _ hv.box hv.idle hv.initialized hv.carrier 2 (second_control L c hn)
  · rw [he.1]; exact hv.box _
  · rw [he.2]; exact hv.bit

end Coconut.PrepareSample
