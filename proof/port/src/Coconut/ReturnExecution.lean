import Coconut.ReturnOutput

/-! The same complete network executes the capture tail and, after full-hidden
feedback, the return tail. The second pass's readers are proved inactive from
the captured C=0; no external decoder, scale reset or cache replacement occurs. -/
namespace Coconut.ReturnExecution

open ReturnSlots ReturnBudget ReturnMarkers ReturnTrajectory

set_option maxHeartbeats 1000000

theorem capture_pass {p t : ℕ} (L : Layout p) (eps c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (ReturnNetwork.network L eps (gain L theta eps) c theta heps) t)
    (z : Vec p) (hz : WaitClock.Box z) (hh : z (reg L 0) = 1) (hs : ReturnCommit.Stopped L z)
    (hf : ∀ j : Fin 2, z (ReturnOrdinary.flag L j) = if j = 0 then 1 else 0)
    {a : ℝ} (ha : ScaleBounds.Invariant p (bound L theta : ℝ) a)
    (he : result L eps (gain L theta eps) c theta heps s = a • pair z) :
    ∃ b : ℝ, ScaleBounds.Invariant p (bound L theta : ℝ) b ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun (ReturnNetwork.network L eps (gain L theta eps) c theta heps) s 1).hidden =
        b • pair (ReturnSource.target (pl L) 0 z) := by
  have hi := ReturnBudget.prefix_invariant L theta eps heps 0 z hz hh hs hf ha (ReturnCommit.groups L theta).length
  rw [List.take_length] at hi
  have hb := ReturnBudget.commit_bound L theta eps heps 0 z hz hh hs hf ha
  have hint := ReturnWaitBudget.interval L theta hi hb
  refine ⟨_,hi,hint.1,hint.2,?_⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass (ReturnNetwork.network L eps (gain L theta eps) c theta heps) s.caches s.hidden).1 = _
  rw [pass_tail,he,Groups.runBlocks_pair (by have := (nl L).base.room; omega) eps _ heps (gain_pos L theta eps heps) _ ha.1,
    ReturnCommit.compiled_active L theta 0 z hz hh hs hf]

theorem return_pass {p t : ℕ} (L : Layout p) (eps c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (ReturnNetwork.network L eps (gain L theta eps) c theta heps) t)
    (hhist : ReturnNetwork.EqualHeads L eps (gain L theta eps) c theta heps s.caches)
    (z : Vec p) (hz : WaitClock.Box z) (hh : z (reg L 0) = 1)
    {a : ℝ} (ha : ScaleBounds.Invariant p (bound L theta : ℝ) a)
    (he : s.hidden = a • pair (ReturnSource.target (pl L) 0 z)) :
    ∃ b : ℝ, ScaleBounds.Invariant p (bound L theta : ℝ) b ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun (ReturnNetwork.network L eps (gain L theta eps) c theta heps) s 1).hidden =
        b • pair (ReturnSource.target (pl L) 1 (ReturnSource.target (pl L) 0 z)) := by
  let u := ReturnSource.target (pl L) 0 z
  have hu := ReturnSource.target_box (pl L) 0 z hz
  have hr := ReturnRows.target_ready (pl L) 0 z
  have hhu : u (reg L 0) = 1 := (ReturnRows.target_carrier (pl L) 0 z).trans hh
  have hC : u (reg L 9) = 0 := by change ReturnSource.target (pl L) 0 z (ReturnSource.reg (pl L) 9) = 0; simp [ReturnSource.capture_reg]
  have hg : Groups.run (ReturnCommit.groups L theta) u = ReturnSource.target (pl L) 1 u :=
    ReturnCommit.compiled_active L theta 1 u hu hhu (ReturnFlow.target_stopped L 0 z) (ReturnFlow.capture_flags L z hh)
  have hb : WaitClock.Box (Groups.run (ReturnCommit.groups L theta) u) := by
    rw [hg]; exact ReturnSource.target_box (pl L) 1 u hu
  have hi := ReturnPhysical.pass_invariant L theta eps heps u hu hr hhu ha
  have hb2 := ReturnPhysical.pass_commit L theta eps heps u hu hr hhu hb ha
  have hint := ReturnWaitBudget.interval L theta hi hb2
  refine ⟨_,hi,hint.1,hint.2,?_⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass (ReturnNetwork.network L eps (gain L theta eps) c theta heps) s.caches s.hidden).1 = _
  rw [he,ReturnPhysical.pass_pair L eps _ c theta heps (gain_pos L theta eps heps) _ hhist u hr hC ha.1,hg]

theorem continue_heads_of {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (ReturnNetwork.network L eps K c theta heps) t)
    (hh : ReturnNetwork.EqualHeads L eps K c theta heps s.caches) (k : ℕ) :
    ReturnNetwork.EqualHeads L eps K c theta heps
      (Prefill.continueRun (ReturnNetwork.network L eps K c theta heps) s k).caches := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    rw [SampleFeedback.continue_cache]
    exact ReturnNetwork.pass_heads L eps K c theta heps _ _ ih

theorem raw_two_passes {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let bs := ReturnNetwork.network L eps (gain L (23/100) eps) c (23/100) heps
    let s := ReturnReadEntry.terminal L eps (gain L (23/100) eps) c heps seed bits
    ∃ z : Vec p, ∃ r a b : ℝ, WaitClock.Box z ∧ z (reg L 0) = 1 ∧
      1/2 ≤ a ∧ a ≤ (p : ℝ) ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      0 < r ∧ result L eps (gain L (23/100) eps) c (23/100) heps s = r • pair z ∧
      (Prefill.continueRun bs s 1).hidden = a • pair (ReturnSource.target (pl L) 0 z) ∧
      (Prefill.continueRun bs (Prefill.continueRun bs s 1) 1).hidden =
        b • pair (ReturnSource.target (pl L) 1 (ReturnSource.target (pl L) 0 z)) ∧
      (∀ i : Fin p, i ≠ reg L 15 → i ≠ reg L 16 → z i = ReturnReadEntry.logical L c n i) := by
  dsimp only
  obtain ⟨r,z,hr,_,_,hz,_,hh,hs,hf,he,houtside⟩ := ReturnOutput.raw_output L eps c heps hc hn seed bits
  obtain ⟨a,ha,hal,hah,hea⟩ := capture_pass L eps c (23/100) heps _ z hz hh hs hf hr he
  have hhist := ReturnNetwork.continue_heads L eps (gain L (23/100) eps) c (23/100) heps seed
    (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)) (ReturnReadEntry.steps p)
  have hhnext := continue_heads_of L eps (gain L (23/100) eps) c (23/100) heps
    (ReturnReadEntry.terminal L eps (gain L (23/100) eps) c heps seed bits) hhist 1
  obtain ⟨b,_,hbl,hbh,heb⟩ := return_pass L eps c (23/100) heps _ hhnext z hz hh ha hea
  exact ⟨z,r,a,b,hz,hh,hal,hah,hbl,hbh,hr.1,he,hea,heb,houtside⟩

end Coconut.ReturnExecution
