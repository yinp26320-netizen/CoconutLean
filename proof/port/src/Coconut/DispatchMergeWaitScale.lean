import Coconut.DispatchMergeReadyPhase
import Coconut.DispatchMergeSeedScale
import Coconut.ReturnWaitBudget

/-! The actual READY/WAIT segment of the merged network preserves its new
fixed-gain scale bound. Each pass uses this network's own full caches, and
each successor Box is supplied by the pure reset and updated-clock semantics.
The raw endpoint is CaptureReady, before the next nonzero observation pass,
capture or return. -/
namespace Coconut.DispatchMergeWaitScale

open ReturnSlots DispatchMergeNetwork DispatchMergeBudget ScaleBounds

theorem simulation {p t m : ℕ} (L : Layout p) (eps c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps (gain L theta eps q) c theta q heps) t)
    (hh : EqualHeads L eps (gain L theta eps q) c theta q heps s.caches)
    (v : Vec p) (hv : ReadyNetwork.Prepared (rl L) m v) (hb : WaitClock.Box v)
    (hf : PrepareData.Control (pl L) v 7) {a : ℝ}
    (ha : Invariant p (bound L theta q : ℝ) a) (he : s.hidden = a • pair v) (k : ℕ) (hk : k ≤ m+1) :
    ∃ b : ℝ, Invariant p (bound L theta q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧
      (Prefill.continueRun (network L eps (gain L theta eps q) c theta q heps) s (k+1)).hidden =
        b • pair (WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) k) ∧
      EqualHeads L eps (gain L theta eps q) c theta q heps
        (Prefill.continueRun (network L eps (gain L theta eps q) c theta q heps) s (k+1)).caches := by
  induction k with
  | zero =>
    obtain ⟨b,_,hout⟩ := DispatchMergeReadyPhase.pass_ready L eps _ c theta q heps
      (gain_pos L theta eps q heps) s.caches hh m v hv hb hf ha.1
    have hw := ReadyNetwork.prepared_waiting (rl L) m v hv
    obtain ⟨hi,hi2,_,_⟩ := DispatchMergeTransfer.actual_transfer L eps c theta q heps s.caches hh v _ hb hv.initialized
      hv.carrier hv.capture_zero hw.box hw.carrier ha hout
    refine ⟨b,hi,hi2,?_,?_⟩
    · rw [SampleFeedback.continue_hidden]
      change (CausalNetwork.pass _ s.caches s.hidden).1 = _
      rw [he]
      exact hout
    · rw [SampleFeedback.continue_cache]
      exact pass_heads L eps _ c theta q heps _ _ hh
  | succ k ih =>
    obtain ⟨b,hi,_,hout,hhist⟩ := ih (by omega)
    have hw : WaitState.Waiting (sl L) (m-k) (WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) k) :=
      WaitFeedback.run_wait (sl L) (m-k) k _ (by
        rw [Nat.sub_add_cancel (by omega : k ≤ m)]
        exact ReadyNetwork.prepared_waiting (rl L) m v hv)
    have hn := ReturnWaitBudget.boundary L v hv hk
    obtain ⟨d,_,hpass⟩ := DispatchMergeReadyPhase.pass_wait L eps _ c theta q heps
      (gain_pos L theta eps q heps) _ hhist _ hw hi.1
    obtain ⟨hd,hd2,_,_⟩ := DispatchMergeTransfer.actual_transfer L eps c theta q heps _ hhist _ _ hw.box hw.ready
      hw.carrier hw.capture hn.box hn.carrier hi hpass
    refine ⟨d,hd,hd2,?_,?_⟩
    · rw [SampleFeedback.continue_hidden,hout]
      exact hpass
    · rw [SampleFeedback.continue_cache]
      exact pass_heads L eps _ c theta q heps _ _ hhist

theorem interval {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) {a : ℝ}
    (ha : Invariant p (bound L theta q : ℝ) a) (hb : a⁻¹^2 ≤ 2) : 1/2 ≤ a ∧ a ≤ (p : ℝ) := by
  have hi : Invariant p 1 a := ⟨ha.1,ha.2.1,by norm_num only [one_pow,mul_one]; linarith⟩
  simpa using (invariant_interval (by have := (nl L).base.room; omega) (by norm_num : (1 : ℝ) ≤ 1) hi).2

/-- The same merged raw trajectory supplies preparation, Box, one-hot READY
control and its scale. The endpoint precedes the next nonzero reader pass. -/
theorem raw_terminal {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let bs := network L eps (gain L (23/100) eps q) c (23/100) q heps
    let s := Prefill.continueRun bs (Prefill.prefill bs seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (SeedCounter.rounds p 0+9)
    let v := SeedEntry.endpoint L.base c n
    let w := WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (SeedCounter.rounds p 0+1)
    ∃ b : ℝ, Invariant p (bound L (23/100) q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun bs s (SeedCounter.rounds p 0+2)).hidden = b • pair w ∧
      WaitState.CaptureReady (sl L) w ∧ ReturnCommit.Stopped L w ∧
      (∀ j : Fin 2, w (ReturnOrdinary.flag L j) = if j = 0 then 1 else 0) := by
  dsimp only
  obtain ⟨a,ha,_,_,_,he,hv,hstate⟩ := DispatchMergeSeedScale.raw_prepared L eps c q heps hc hn seed bits
  obtain ⟨b,hb,hb2,hout,_⟩ := simulation L eps c (23/100) q heps _
    (continue_heads L eps (gain L (23/100) eps q) c (23/100) q heps seed _ (SeedCounter.rounds p 0+9))
    _ hv hstate.box hstate.control ha he (SeedCounter.rounds p 0+1) (le_refl _)
  have hw := WaitFeedback.run_terminal (sl L) (SeedCounter.rounds p 0) _
    (ReadyNetwork.prepared_waiting (rl L) _ _ hv)
  refine ⟨b,hb,hb2,(interval L (23/100) q hb hb2).1,(interval L (23/100) q hb hb2).2,hout,hw,?_,?_⟩
  · intro j hj
    fin_cases j <;> norm_num at hj <;> norm_num <;>
      first | exact hw.waiting | exact hw.clock | exact hw.z1_zero | exact hw.z2_zero | exact hw.v_zero
  · intro j
    change WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L.base c n)) _
      (ReadySlots.control (rl L) ⟨(ReturnSource.phase j).val,
        lt_of_lt_of_le (ReturnSource.phase j).isLt (pl L).controls⟩) = _
    rw [ReadyFeedback.canonical_controls,hv.carrier]
    fin_cases j <;> norm_num [ReturnSource.phase,Fin.coe_ofNat_eq_mod]

end Coconut.DispatchMergeWaitScale
