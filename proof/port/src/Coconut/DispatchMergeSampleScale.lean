import Coconut.DispatchMergeRawBudget
import Coconut.DispatchMergeTransfer

/-! The actual first feedback of the same merged network inherits the new
fixed-gain scale bound from raw prefill. Ready, the zero query/clock fields,
and canonical control follow from the compiled SAMPLE successor, not from
extra input hypotheses. Later request/capture reachability is separate. -/
namespace Coconut.DispatchMergeSampleScale
open ReturnSlots DispatchMergeBudget ScaleBounds

theorem sample_entry {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p)
    (tokens : Fin (n+1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ b : ℝ, Invariant p (bound L (23/100) q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps)
        (Prefill.prefill (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) 1).hidden =
        b • pair (PrepareSample.first (pl L) c n) ∧
      PrepareData.State (pl L) 8 (PrepareSample.first (pl L) c n) := by
  obtain ⟨a,ha,_,he⟩ := DispatchMergeRawBudget.prefill L eps c (23/100) q heps hc seed tokens ht
  obtain ⟨b,_,hout⟩ := DispatchMergeInput.raw_sample_entry L eps (gain L (23/100) eps q) c q heps
    (gain_pos L (23/100) eps q heps) hc seed tokens ht
  have hactual := hout
  rw [SampleFeedback.continue_hidden] at hout
  change (CausalNetwork.pass _ _ (Prefill.prefill _ seed
    (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))).hidden).1 = _ at hout
  rw [he] at hout
  have hv := UnifiedInput.profile_box (sl L) c (BosRead.fingerprint n) true hc (UnifiedInput.fingerprint_box n)
  have hr := DispatchMergeCompatible.profile_initialized L c (BosRead.fingerprint n) true
  have hh := BootTransition.profile_front (nl L) c (BosRead.fingerprint n) true 0
  have hi := BootSampleFlow.profile_idle (sl L) c (BosRead.fingerprint n) true
  have hw := PrepareSample.first_state (pl L) c n hc
  obtain ⟨hb,hb2,hlo,hup⟩ := DispatchMergeTransfer.actual_transfer L eps c (23/100) q heps _
    (DispatchMergeNetwork.continue_heads L eps (gain L (23/100) eps q) c (23/100) q heps seed _ 0)
    _ _ hv hr hh (hi 9 (by decide)) hw.box hw.carrier ha hout
  exact ⟨b,hb,hb2,hlo,hup,hactual,hw⟩

theorem first_domain {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) :
    let v := PrepareSample.first (pl L) c n
    Initialization.Ready (nl L).base v ∧ v (SampleSlots.reg (sl L) 9) = 0 ∧
      ReturnCommit.Stopped L v ∧ v (PrepareSlots.pc (pl L) 4) = 0 ∧ WaitClock.Clean (sl L) v := by
  dsimp only
  have h := PrepareSample.first_state (pl L) c n hc
  refine ⟨h.initialized,h.idle 9 (by decide),?_,?_,h.clean⟩
  · intro j hj
    exact h.idle j ⟨by omega,hj.2⟩
  · rw [PrepareData.control_pc (pl L) _ 8 h.control]
    exact if_neg (by decide)

end Coconut.DispatchMergeSampleScale
