import Coconut.DispatchMergeOutput
import Coconut.DispatchMergeFlow

/-! The reached active-reader result is committed by the actual merged
CAPTURE branch. The DISPATCH flag is proved absent on this raw path, and
the existing fixed table, gain and full cache type are retained. This
module executes Mcap only; it does not execute RETURN or DISPATCH. -/
namespace Coconut.DispatchMergeCapture

open ReturnSlots DispatchMergeBudget DispatchMergeNetwork DispatchMergeMarkers ScaleBounds

theorem logical_pc4_zero {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) :
    DispatchMergeReadEntry.logical L c n (PrepareSlots.pc (pl L) 4) = 0 := by
  change WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L.base c n))
    (SeedCounter.rounds p 0+1)
    (ReadySlots.control (rl L) ⟨4,lt_of_lt_of_le (by decide : 4 < 15) (pl L).controls⟩) = 0
  rw [ReadyFeedback.canonical_controls]
  norm_num

/-- The actual second-reader result is the tail input. Its invariant is
propagated through the real ordinary groups and the unique merged Fend. -/
theorem capture_pass {p t : ℕ} (L : Layout p) (eps c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps (gain L theta eps q) c theta q heps) t)
    (z : Vec p) (hz : WaitClock.Box z) (hr : Initialization.Ready (nl L).base z)
    (hh : z (reg L 0) = 1) (hs : ReturnCommit.Stopped L z)
    (hd : z (PrepareSlots.pc (pl L) 4) = 0)
    (hf : ∀ j : Fin 2, z (ReturnOrdinary.flag L j) = if j = 0 then 1 else 0)
    {a : ℝ} (ha : Invariant p (bound L theta q : ℝ) a)
    (he : result L eps (gain L theta eps q) c theta q heps s = a • pair z) :
    ∃ b : ℝ, Invariant p (bound L theta q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧
      1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun (network L eps (gain L theta eps q) c theta q heps) s 1).hidden =
        b • pair (ReturnSource.target (pl L) 0 z) := by
  have hg := DispatchMergeFlow.compiled_active L theta q 0 z hz hr hh hs hd hf
  have hw : WaitClock.Box (Groups.run (DispatchMergeCommit.groups L theta q) z) := by
    rw [hg]
    exact ReturnSource.target_box (pl L) 0 z hz
  have hi := prefix_invariant L theta eps q heps z hz hh ha (DispatchMergeCommit.groups L theta q).length
  rw [List.take_length] at hi
  have hb := commit_bound L theta eps q heps z hz hh hw ha
  have hint := commit_interval L theta eps q heps z hz hh hw ha
  refine ⟨_,hi,hb,hint.1,hint.2,?_⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass (network L eps (gain L theta eps q) c theta q heps) s.caches s.hidden).1 = _
  rw [pass_tail,he,Groups.runBlocks_pair (by have := (nl L).base.room; omega) eps _ heps
    (gain_pos L theta eps q heps) _ ha.1,hg]

/-- Raw inputs supply all CAPTURE premises, including the absent DISPATCH
flag. The output is the real next hidden vector, before the RETURN pass. -/
theorem raw_capture {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let bs := network L eps (gain L (23/100) eps q) c (23/100) q heps
    let s := DispatchMergeReadEntry.terminal L eps (gain L (23/100) eps q) c q heps seed bits
    ∃ z : Vec p, ∃ a b : ℝ, Invariant p (bound L (23/100) q : ℝ) a ∧
      Invariant p (bound L (23/100) q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      WaitClock.Box z ∧ Initialization.Ready (nl L).base z ∧ z (reg L 0) = 1 ∧
      result L eps (gain L (23/100) eps q) c (23/100) q heps s = a • pair z ∧
      (Prefill.continueRun bs s 1).hidden = b • pair (ReturnSource.target (pl L) 0 z) ∧
      WaitClock.Box (ReturnSource.target (pl L) 0 z) ∧
      Initialization.Ready (nl L).base (ReturnSource.target (pl L) 0 z) ∧
      ReturnCommit.Stopped L (ReturnSource.target (pl L) 0 z) ∧
      (∀ j : Fin 2, ReturnSource.target (pl L) 0 z (ReturnOrdinary.flag L j) = if j = 1 then 1 else 0) ∧
      (∀ i : Fin p, i ≠ reg L 15 → i ≠ reg L 16 → z i = DispatchMergeReadEntry.logical L c n i) := by
  dsimp only
  obtain ⟨a,z,ha,_,_,hz,hr,hh,hs,hf,he,houtside⟩ := DispatchMergeOutput.raw_output L eps c q heps hc hn seed bits
  have hn15 : PrepareSlots.pc (pl L) 4 ≠ reg L 15 := by
    intro h
    have hv := congrArg Fin.val h
    change 24 + (nl L).base.states + 4 = 15 at hv
    omega
  have hn16 : PrepareSlots.pc (pl L) 4 ≠ reg L 16 := by
    intro h
    have hv := congrArg Fin.val h
    change 24 + (nl L).base.states + 4 = 16 at hv
    omega
  have hd : z (PrepareSlots.pc (pl L) 4) = 0 :=
    (houtside _ hn15 hn16).trans (logical_pc4_zero L c n)
  obtain ⟨b,hb,hb2,hlo,hup,hout⟩ := capture_pass L eps c (23/100) q heps _ z hz hr hh hs hd hf ha he
  exact ⟨z,a,b,ha,hb,hb2,hlo,hup,hz,hr,hh,he,hout,ReturnSource.target_box (pl L) 0 z hz,
    ReturnRows.target_ready (pl L) 0 z,ReturnFlow.target_stopped L 0 z,ReturnFlow.capture_flags L z hh,houtside⟩

end Coconut.DispatchMergeCapture
