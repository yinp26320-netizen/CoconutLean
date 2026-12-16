import Coconut.SeedCompile

/-! Actual rational row budgets suppress the added counter branch in READY
and WAIT. No cache entry is removed by this suppression. -/
namespace Coconut.SeedSuppression

open SeedSlots SeedCircuit SeedCommit

theorem calculated_zero {p : ℕ} (L : Layout p) (v : Vec p) (hv : WaitClock.Box v)
    (hh : v (reg L 0) = 1) (hm : (v (ready L) = 1 ∧ v (reg L 10) = 0) ∨ v (reg L 10) = 1) :
    calculated L v = 0 := by
  have hr := hv (ready L)
  have hs := hv (counter L)
  have h13 := hv (pc L 13)
  have h14 := hv (pc L 14)
  have h20 : 20 ≤ 20 * v (ready L) + 40 * v (reg L 10) := by rcases hm with ⟨hR,hI⟩ | hI <;> linarith
  have h4 : 4 ≤ 4 * v (ready L) + 8 * v (reg L 10) := by rcases hm with ⟨hR,hI⟩ | hI <;> linarith
  have h32 : 32 ≤ 32 * v (ready L) + 64 * v (reg L 10) := by rcases hm with ⟨hR,hI⟩ | hI <;> linarith
  have hb1 : relu (18 * v (counter L) - (4 / 5) * 1 - (20 * v (ready L) + 40 * v (reg L 10))) = 0 := relu_of_nonpos (by linarith)
  have hb2 : relu (18 * v (counter L) - (9 / 5) * 1 - (20 * v (ready L) + 40 * v (reg L 10))) = 0 := relu_of_nonpos (by linarith)
  have hg : relu (0 + v (pc L 14) - 1 - (4 * v (ready L) + 8 * v (reg L 10))) = 0 := relu_of_nonpos (by linarith)
  have ht : relu (v (pc L 14) - 0 - (4 * v (ready L) + 8 * v (reg L 10))) = 0 := relu_of_nonpos (by linarith)
  have hi : relu (v (pc L 13) - (4 * v (ready L) + 8 * v (reg L 10))) = 0 := relu_of_nonpos (by linarith)
  have hz (x : ℝ) (hx : |x| ≤ 10) :
      (relu (x + 10 * 0 - 10 * 1 - (32 * v (ready L) + 64 * v (reg L 10))) -
       relu (-x + 10 * 0 - 10 * 1 - (32 * v (ready L) + 64 * v (reg L 10)))) / 2 = 0 := by
    have h := abs_le.mp hx
    rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]; norm_num
  have hd := SeedModes.delta_bounds L v hv
  simp only [calculated, hh, hb1, hb2, sub_self, hg, ht, hi]
  rw [hz _ (by simpa [SeedCounter.rational_cast] using hd.1), hz _ (by simpa using hd.2.1),
    hz _ (by convert hd.2.2 using 1; congr 1; ring)]
  ext j; fin_cases j <;> rfl

theorem compiled_ready {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hb : WaitClock.Box v)
    (hh : v (reg L 0) = 1) (hr : v (ready L) = 1) (hI : v (reg L 10) = 0) (ht : v (reg L 11) = 0) :
    Groups.run (groups L theta) v = ReadyReset.reset (rl L) v := by
  have hbc := UnifiedCompile.clocked_ready_box (rl L) v hb hI ht
  have hhc : WaitClock.clocked (sl L) v (reg L 0) = 1 := by simpa [WaitClock.clocked_reg] using hh
  have hIc : WaitClock.clocked (sl L) v (reg L 10) = 0 := by simpa [WaitClock.clocked_reg] using hI
  have hrc : WaitClock.clocked (sl L) v (ready L) = 1 := (PrepareCompile.clocked_ready (pl L) v).trans hr
  rw [compiled_formula, calculated_zero L _ hbc hhc (Or.inl ⟨hrc,hIc⟩), show extra L 0 = 0 from extra_zero L, add_zero]
  exact PrepareCompile.compiled_ready (pl L) theta v hb hh hr hI ht

theorem compiled_wait {p m : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : WaitState.Waiting (sl L) m v) :
    Groups.run (groups L theta) v = WaitClock.step (sl L) v := by
  have ht := WaitState.waiting_clock_bounds (sl L) m v hv
  have hb := WaitClock.clocked_box (sl L) v hv.box hv.waiting ht
  have hh : WaitClock.clocked (sl L) v (reg L 0) = 1 := by simpa [WaitClock.clocked_reg] using hv.carrier
  have hI : WaitClock.clocked (sl L) v (reg L 10) = 1 := by simpa [WaitClock.clocked_reg] using hv.waiting
  rw [compiled_formula, calculated_zero L _ hb hh (Or.inr hI), show extra L 0 = 0 from extra_zero L, add_zero]
  exact PrepareCompile.compiled_wait (pl L) theta v hv

end Coconut.SeedSuppression
