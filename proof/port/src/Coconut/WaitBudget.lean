import Coconut.CaptureBudget

/-! The READY/WAIT scale bound propagates along the already checked same-network
recurrence. CAPTURE's first reader inherits a uniform nonzero common scale. -/
namespace Coconut.WaitBudget

open SeedSlots SeedBudget ScaleBounds

set_option maxHeartbeats 800000

theorem step_box {p m : ℕ} (L : Layout p) (v : Vec p) (hv : WaitState.Waiting (sl L) m v) :
    WaitClock.Box (WaitClock.step (sl L) v) := by
  cases m with
  | zero => exact (WaitState.terminate (sl L) v hv).box
  | succ m => exact (WaitState.advance (sl L) m v hv).box

theorem run_budget {p m : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitState.Waiting (sl L) m v) {a : ℝ}
    (ha : Invariant p (bound L theta : ℝ) a) (ha2 : a⁻¹^2 ≤ 2) (k : ℕ) (hk : k ≤ m+1) :
    Invariant p (bound L theta : ℝ) (SeedScale.runScale L eps (gain L theta eps) theta a v k) ∧
    (SeedScale.runScale L eps (gain L theta eps) theta a v k)⁻¹^2 ≤ 2 := by
  induction k with
  | zero => exact ⟨ha,ha2⟩
  | succ k ih =>
    obtain ⟨hi,_⟩ := ih (by omega)
    have hw : WaitState.Waiting (sl L) (m-k) (WaitFeedback.run (sl L) v k) :=
      WaitFeedback.run_wait (sl L) (m-k) k v (by rwa [Nat.sub_add_cancel (by omega : k ≤ m)])
    have hg := SeedSuppression.compiled_wait L theta _ hw
    have hb : WaitClock.Box (Groups.run (SeedCommit.groups L theta) (WaitFeedback.run (sl L) v k)) := by
      rw [hg]; exact step_box L _ hw
    exact ⟨SeedPassBudget.pass_invariant L theta eps heps _ hw.box hw.ready hw.carrier hi,
      SeedPassBudget.pass_commit L theta eps heps _ hw.box hw.ready hw.carrier hb hi⟩

theorem read_interval {p m : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : ReadyNetwork.Prepared (rl L) m v) {a : ℝ}
    (ha : Invariant p (bound L theta : ℝ) a) (ha2 : a⁻¹^2 ≤ 2) :
    1/2 ≤ CaptureScale.readScale L eps (gain L theta eps) theta a v m ∧
    CaptureScale.readScale L eps (gain L theta eps) theta a v m ≤ (p : ℝ) := by
  have hw := ReadyNetwork.prepared_waiting (rl L) m v hv
  have hi := (run_budget L theta eps heps _ hw ha ha2 (m+1) (le_refl _)).1
  have ht := WaitFeedback.run_terminal (sl L) m _ hw
  have hr := SeedPassBudget.reader_invariant L theta eps heps _ ht.box ht.carrier hi
  let g : Groups.Group p 0 := ⟨1,0,0⟩
  have he : Groups.eval g (WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (m+1)) =
      WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (m+1) := BosProtocol.source_identity _
  have hb : Bounded (bound L theta : ℝ) (WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (m+1)) := by
    simpa using! prefix_bound L theta _ ht.box 0
  have hz := ScaleBudget.inverse_bound (by have := (nl L).base.room; omega) (bound_one L theta) heps g _ hb hi.1 hi.2.2
  have hE := energy_bound (by have := (nl L).base.room; omega) (R := 1) (by norm_num) _ (fun i => abs_le.mpr (ht.box i))
  simp only [g,nextScale,BosProtocol.source_identity] at hz
  rw [he] at hz
  change (CaptureScale.readScale L eps (gain L theta eps) theta a v m)⁻¹^2 ≤ _ at hz
  have hr2 : (CaptureScale.readScale L eps (gain L theta eps) theta a v m)⁻¹^2 ≤ 2 := by
    norm_num only [one_pow] at hE
    linarith
  have hh := invariant_interval (by have := (nl L).base.room; omega) (R := 1) (by norm_num)
    (show Invariant p 1 (CaptureScale.readScale L eps (gain L theta eps) theta a v m) from
      ⟨hr.1,hr.2.1,by norm_num only [one_pow,mul_one]; linarith⟩)
  simpa using hh.2

theorem raw_control_lower {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    1/2 ≤ CaptureScale.readInput L eps (gain L (23/100) eps) c (23/100) heps
      (CaptureHistory.terminal L eps (gain L (23/100) eps) c heps seed bits) (EosRead.pos (nl L).base.reader 9) := by
  obtain ⟨a,ha,ha2,_,he⟩ := CaptureBudget.raw_commit L eps c heps hc hn seed bits
  obtain ⟨a0,ha0,_,he0,hv,hbox⟩ := SeedPreparation.prepared_bound L eps c heps hc hn seed bits
  obtain ⟨_,_,_,hh⟩ := SeedWait.simulation L eps (gain L (23/100) eps) c (23/100) heps (gain_pos L (23/100) eps heps) _
    (SeedNetwork.continue_heads L eps (gain L (23/100) eps) c (23/100) heps seed (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)) (SeedCounter.rounds p 0+9))
    _ _ hv hbox ha0.1 he0 0 (by omega)
  have hout := CaptureScale.readInput_pair L eps (gain L (23/100) eps) c (23/100) heps (gain_pos L (23/100) eps heps)
    _ hh _ hv ha.1 he
  change CaptureScale.readInput L eps (gain L (23/100) eps) c (23/100) heps
    (CaptureHistory.terminal L eps (gain L (23/100) eps) c heps seed bits) = _ at hout
  rw [hout]
  have ht := WaitFeedback.run_terminal (sl L) _ _ (ReadyNetwork.prepared_waiting (rl L) _ _ hv)
  change 1/2 ≤ _ * WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L c n)) (SeedCounter.rounds p 0+1) (reg L 9)
  rw [ht.capture,mul_one]
  exact (read_interval L (23/100) eps heps _ hv ha ha2).1

end Coconut.WaitBudget
