import Coconut.ReadyOrdinary

/-! A single shared Fend commits READY corrections and the current clock
stages, then clears all compiler coordinates. READY is not a second reset block. -/
namespace Coconut.ReadyCommit

open ReadySlots ReadyReset ReadyOrdinary SampleSlots FiniteCircuit

def finish {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (w : Index L → ℝ) : Vec p := fun i =>
  if hi : i.val < width L then
    if i = reg L.base 12 ∨ i = reg L.base 13 ∨ i = reg L.base 14 then 0
    else (if i = reg L.base 10 then v i - v (reg L.base 12) + v (reg L.base 13)
      else if i = reg L.base 9 then v i + v (reg L.base 12) - v (reg L.base 13)
      else if i = reg L.base 11 then v (reg L.base 14) else v i) + 2 * w ⟨i.val, hi⟩
  else 0

def matrix {p : ℕ} (L : ReadySlots.Layout p) : Matrix (Fin p) (Fin p) ℚ := fun i =>
  if hi : i.val < width L then
    if i = reg L.base 12 ∨ i = reg L.base 13 ∨ i = reg L.base 14 then 0
    else (if i = reg L.base 10 then basis i - basis (reg L.base 12) + basis (reg L.base 13)
      else if i = reg L.base 9 then basis i + basis (reg L.base 12) - basis (reg L.base 13)
      else if i = reg L.base 11 then basis (reg L.base 14) else basis i) + (2 : ℚ) • basis (ReadySlots.work L ⟨i.val, hi⟩)
  else 0

def commit {p : ℕ} (L : ReadySlots.Layout p) : Groups.Group p 2 := ⟨matrix L, 0, 0⟩

theorem commit_eval {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) :
    Groups.eval (commit L) v = finish L v (fun i => v (ReadySlots.work L i)) := by
  funext i
  change dot (matrix L i) v + dot (0 : Fin 2 → ℚ) (fun j => relu (qmul (0 : Matrix (Fin 2) (Fin p) ℚ) v j)) = _
  rw [dot_zero, add_zero]
  simp only [matrix, finish]
  split_ifs <;> simp

theorem commit_ordinary {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) :
    Groups.eval (commit L) (Groups.run (ReadyOrdinary.groups L) v) = finish L v (ReadyOrdinary.gate L v) := by
  rw [commit_eval]
  funext i
  by_cases hi : i.val < width L
  · simp only [finish, hi, dite_true, groups_work, groups_before L v i hi,
      groups_before L v (reg L.base 12) (reg_before L.base 12),
      groups_before L v (reg L.base 13) (reg_before L.base 13),
      groups_before L v (reg L.base 14) (reg_before L.base 14)]
  · simp [finish, hi]

def groups {p : ℕ} (L : ReadySlots.Layout p) : List (Groups.Group p 2) :=
  [BootTransition.clock12Group L.base.base, BootTransition.clockVGroup L.base.base] ++
    ReadyOrdinary.groups L ++ [commit L]

theorem fixed_groups {p : ℕ} (L : ReadySlots.Layout p) : (groups L).length = width L + 3 := by
  simp [groups, ReadyOrdinary.fixed_groups]

theorem compiled_formula {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) :
    Groups.run (groups L) v = finish L (WaitClock.clocked L.base v) (ReadyOrdinary.gate L (WaitClock.clocked L.base v)) := by
  rw [groups, Groups.run_append, Groups.run_append]
  simp only [Groups.run, BootTransition.clock12_eval, BootTransition.clockV_eval, WaitClock.stages, commit_ordinary]

theorem clocked_high {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (i : Fin p) (hi : 17 ≤ i.val) :
    WaitClock.clocked L.base v i = v i := by
  have hn (j : Fin 17) : i ≠ reg L.base j := BootTransition.high_ne_reg _ _ hi j
  simp [WaitClock.clocked, hn]

theorem reset_clocked {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) :
    reset L (WaitClock.clocked L.base v) = reset L v := by
  have hb := bounds L
  have hq : 17 ≤ (qprep L).val := by change 17 ≤ NoPELayout.analogStart L.base.base + 26; omega
  have ht : 17 ≤ (seedprep L).val := by change 17 ≤ NoPELayout.analogStart L.base.base + 27; omega
  funext i
  simp only [reset]
  split_ifs with h hs
  · simp [WaitClock.clocked_reg]
  · exact clocked_high L v i (by unfold Shadow at hs; omega)
  · rw [clocked_high L v _ hq]
  · exact clocked_high L v _ ht
  · rfl

theorem compiled_ready {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p)
    (hh : v (reg L.base 0) = 1) (hr : v (ready L) = 1)
    (hI : v (reg L.base 10) = 0) (ht : v (reg L.base 11) = 0) :
    Groups.run (groups L) v = reset L v := by
  have h1 : WaitClock.z1 L.base v = 0 := by simp [WaitClock.z1, hI, ht, relu]
  have h2 : WaitClock.z2 L.base v = 0 := by simp [WaitClock.z2, hI, ht, relu]
  have hn : WaitClock.next L.base v = 0 := by simp [WaitClock.next, h1, h2, ht, relu]
  have hhr : WaitClock.clocked L.base v (reg L.base 0) = 1 := by simpa [WaitClock.clocked_reg] using hh
  have hIr : WaitClock.clocked L.base v (reg L.base 10) = 0 := by simpa [WaitClock.clocked_reg] using hI
  have hready : WaitClock.clocked L.base v (ready L) = 1 := by
    rw [clocked_high L v _ (by have := (control_range L ⟨7, by have := L.base.controls_ge; omega⟩).1; exact le_trans (by decide) this)]
    exact hr
  rw [compiled_formula]
  funext i
  by_cases hi : i.val < width L
  · simp only [finish, hi, dite_true, gate_ready L _ _ hhr hready hIr, reset_clocked, persistent]
    by_cases hz : i = reg L.base 12 ∨ i = reg L.base 13 ∨ i = reg L.base 14
    · rcases hz with h | h | h <;> subst i <;> simp [reset_reg]
    · simp only [if_neg hz]
      have h12 : WaitClock.clocked L.base v (reg L.base 12) = 0 := by simp [WaitClock.clocked_reg, h1]
      have h13 : WaitClock.clocked L.base v (reg L.base 13) = 0 := by simp [WaitClock.clocked_reg, h2]
      have h14 : WaitClock.clocked L.base v (reg L.base 14) = 0 := by simp [WaitClock.clocked_reg, hn]
      rw [h12, h13, h14]
      by_cases h10 : i = reg L.base 10
      · simp [h10]; ring
      · by_cases h9 : i = reg L.base 9
        · simp [h9]; ring
        · by_cases h11 : i = reg L.base 11
          · subst i
            simp [WaitClock.clocked_reg, ht]
            ring
          · simp only [h10, h9, h11, if_false]
            ring
  · have hz := reset_clean L v i (by change width L ≤ i.val; omega)
    simp [finish, hi, hz]

theorem compiled_wait {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p)
    (hb : WaitClock.Box v) (hh : v (reg L.base 0) = 1) (hI : v (reg L.base 10) = 1)
    (ht : 0 ≤ v (reg L.base 11) ∧ v (reg L.base 11) ≤ 1 / 4) :
    Groups.run (groups L) v = WaitClock.step L.base v := by
  have hc := WaitClock.clocked_box L.base v hb hI ht
  have hh' : WaitClock.clocked L.base v (reg L.base 0) = 1 := by simpa [WaitClock.clocked_reg] using hh
  have hI' : WaitClock.clocked L.base v (reg L.base 10) = 1 := by simpa [WaitClock.clocked_reg] using hI
  rw [compiled_formula]
  funext i
  by_cases hi : i.val < width L
  · have hi' : ¬ NoPELayout.workStart L.base.base ≤ i.val := Nat.not_le_of_lt hi
    simp only [finish, hi, dite_true, gate_wait L _ _ hc hh' hI', mul_zero, add_zero,
      WaitClock.step, hi', if_false]
    by_cases h12 : i = reg L.base 12 <;> by_cases h13 : i = reg L.base 13 <;> by_cases h14 : i = reg L.base 14 <;>
      by_cases h10 : i = reg L.base 10 <;> by_cases h9 : i = reg L.base 9 <;> by_cases h11 : i = reg L.base 11 <;>
        simp_all [WaitClock.clocked, SampleSlots.reg_inj]
  · have hi' : NoPELayout.workStart L.base.base ≤ i.val := by change width L ≤ i.val; omega
    simp [finish, WaitClock.step, hi, hi']

end Coconut.ReadyCommit
