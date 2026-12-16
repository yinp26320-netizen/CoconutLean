import Coconut.DispatchMergeCapture

/-! Mret executes after the actual merged-network capture. Its zero C and
absent DISPATCH control come from Mcap's real matrix; equal head histories
come from this same runtime. No old network state or cache is substituted. -/
namespace Coconut.DispatchMergeReturnExecution

open ReturnSlots DispatchMergeBudget DispatchMergeNetwork DispatchMergeMarkers

theorem captured_controls {p : ℕ} (L : Layout p) (z : Vec p) :
    ReturnSource.target (pl L) 0 z (reg L 9) = 0 ∧
      ReturnSource.target (pl L) 0 z (PrepareSlots.pc (pl L) 4) = 0 := by
  constructor
  · change ReturnSource.target (pl L) 0 z (ReturnSource.reg (pl L) 9) = 0
    simp [ReturnSource.capture_reg]
  · rw [ReturnSource.target_pc]
    norm_num [ReturnSource.successor,Fin.ext_iff,Fin.coe_ofNat_eq_mod]

theorem return_pass {p t : ℕ} (L : Layout p) (eps c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps (gain L theta eps q) c theta q heps) t)
    (hhist : EqualHeads L eps (gain L theta eps q) c theta q heps s.caches)
    (z : Vec p) (hz : WaitClock.Box z) (hh : z (reg L 0) = 1)
    {a : ℝ} (ha : ScaleBounds.Invariant p (bound L theta q : ℝ) a)
    (he : s.hidden = a • pair (ReturnSource.target (pl L) 0 z)) :
    ∃ b : ℝ, ScaleBounds.Invariant p (bound L theta q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun (network L eps (gain L theta eps q) c theta q heps) s 1).hidden =
        b • pair (ReturnSource.target (pl L) 1 (ReturnSource.target (pl L) 0 z)) := by
  let u := ReturnSource.target (pl L) 0 z
  have hu := ReturnSource.target_box (pl L) 0 z hz
  have hr := ReturnRows.target_ready (pl L) 0 z
  have hhu : u (reg L 0) = 1 := (ReturnRows.target_carrier (pl L) 0 z).trans hh
  have hg : Groups.run (DispatchMergeCommit.groups L theta q) u = ReturnSource.target (pl L) 1 u :=
    DispatchMergeFlow.compiled_active L theta q 1 u hu hr hhu (ReturnFlow.target_stopped L 0 z)
      (captured_controls L z).2 (ReturnFlow.capture_flags L z hh)
  have hb : WaitClock.Box (Groups.run (DispatchMergeCommit.groups L theta q) u) := by
    rw [hg]
    exact ReturnSource.target_box (pl L) 1 u hu
  have hi := DispatchMergePhysical.pass_invariant L theta eps q heps u hu hhu ha
  have hi2 := DispatchMergeTransfer.pass_commit L theta eps q heps u hu hhu hb ha
  have hint := DispatchMergePhysical.pass_interval L theta eps q heps u hu hhu hb ha
  refine ⟨_,hi,hi2,hint.1,hint.2,?_⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass (network L eps (gain L theta eps q) c theta q heps) s.caches s.hidden).1 = _
  rw [he,DispatchMergePhysical.pass_pair L eps _ c theta q heps (gain_pos L theta eps q heps)
    _ hhist u hr (captured_controls L z).1 ha.1,hg]

theorem continue_heads_of {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c theta q heps) t)
    (hh : EqualHeads L eps K c theta q heps s.caches) (k : ℕ) :
    EqualHeads L eps K c theta q heps
      (Prefill.continueRun (network L eps K c theta q heps) s k).caches := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    rw [SampleFeedback.continue_cache]
    exact pass_heads L eps K c theta q heps _ _ ih

/-- The real raw capture supplies the next state and all scale/control
domains; the RETURN pass reuses its own newly appended caches. -/
theorem raw_two_passes {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let bs := network L eps (gain L (23/100) eps q) c (23/100) q heps
    let s := DispatchMergeReadEntry.terminal L eps (gain L (23/100) eps q) c q heps seed bits
    ∃ z : Vec p, ∃ r a b : ℝ, WaitClock.Box z ∧ z (reg L 0) = 1 ∧
      1/2 ≤ a ∧ a ≤ (p : ℝ) ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      0 < r ∧ result L eps (gain L (23/100) eps q) c (23/100) q heps s = r • pair z ∧
      (Prefill.continueRun bs s 1).hidden = a • pair (ReturnSource.target (pl L) 0 z) ∧
      (Prefill.continueRun bs (Prefill.continueRun bs s 1) 1).hidden =
        b • pair (ReturnSource.target (pl L) 1 (ReturnSource.target (pl L) 0 z)) ∧
      (∀ i : Fin p, i ≠ reg L 15 → i ≠ reg L 16 → z i = DispatchMergeReadEntry.logical L c n i) ∧
      ScaleBounds.Invariant p (bound L (23/100) q : ℝ) b ∧ b⁻¹^2 ≤ 2 := by
  dsimp only
  obtain ⟨z,r,a,hr,ha,_,hal,hah,hz,_,hh,he,hea,_,_,_,_,ho⟩ :=
    DispatchMergeCapture.raw_capture L eps c q heps hc hn seed bits
  have hhist := continue_heads L eps (gain L (23/100) eps q) c (23/100) q heps seed
    (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)) (DispatchMergeReadEntry.steps p)
  have hhnext := continue_heads_of L eps (gain L (23/100) eps q) c (23/100) q heps
    (DispatchMergeReadEntry.terminal L eps (gain L (23/100) eps q) c q heps seed bits) hhist 1
  obtain ⟨b,hbi,hb2,hbl,hbh,heb⟩ := return_pass L eps c (23/100) q heps _ hhnext z hz hh ha hea
  exact ⟨z,r,a,b,hz,hh,hal,hah,hbl,hbh,hr.1,he,hea,heb,ho,hbi,hb2⟩

end Coconut.DispatchMergeReturnExecution
