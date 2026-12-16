import Coconut.DispatchMergePrefixScale
import Coconut.DispatchMergeSeedPhase

/-! Raw feedback7 enters SETUP, then the fixed POP/HALVE program runs on
its stored legal counter. Every pass uses the same merged network/gain,
complete hidden feedback and its own frozen caches. The raw caller is the
existing literal zero-target, precision-zero program, not arbitrary parsing. -/
namespace Coconut.DispatchMergeSeedScale
open ReturnSlots DispatchMergeBudget ScaleBounds

theorem raw_setup {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ b : ℝ, Invariant p (bound L (23/100) q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps)
        (Prefill.prefill (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) 8).hidden =
        b • pair (SeedEntry.initialized L.base c n) ∧
      PrepareData.State (pl L) 14 (SeedEntry.initialized L.base c n) := by
  obtain ⟨a,ha,_,_,_,he,hv,_,_,_,_⟩ := DispatchMergePrefixScale.raw_request L eps c q heps hc hn seed bits
  obtain ⟨b,_,hout⟩ := DispatchMergeSeedPhase.pass_setup L eps (gain L (23/100) eps q) c (23/100) q heps
    (gain_pos L (23/100) eps q heps) _
    (DispatchMergeNetwork.continue_heads L eps (gain L (23/100) eps q) c (23/100) q heps seed _ 7) _ hv ha.1
  have hw := SeedEntry.initialized_state L.base c hc hn
  obtain ⟨hb,hb2,hlo,hup⟩ := DispatchMergeTransfer.actual_transfer L eps c (23/100) q heps _
    (DispatchMergeNetwork.continue_heads L eps (gain L (23/100) eps q) c (23/100) q heps seed _ 7)
    _ _ hv.box hv.initialized hv.carrier (hv.idle 9 (by decide)) hw.box hw.carrier ha hout
  refine ⟨b,hb,hb2,hlo,hup,?_,hw⟩
  rw [show (8 : ℕ)=7+1 from rfl,SampleFeedback.continue_hidden,he]
  exact hout

theorem raw_loop {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool)
    (k : ℕ) (hk : k ≤ SeedCounter.rounds p 0) :
    ∃ b : ℝ, Invariant p (bound L (23/100) q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps)
        (Prefill.prefill (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (8+k)).hidden =
        b • pair (SeedLoop.run L.base (SeedEntry.initialized L.base c n) k) ∧
      PrepareData.State (pl L) 14 (SeedLoop.run L.base (SeedEntry.initialized L.base c n) k) := by
  induction k with
  | zero => exact raw_setup L eps c q heps hc hn seed bits
  | succ k ih =>
    obtain ⟨a,ha,_,_,_,he,hv⟩ := ih (by omega)
    obtain ⟨_,hcounter,_⟩ := SeedLoop.invariant L.base _ (SeedEntry.initialized_state L.base c hc hn)
      (SeedEntry.initialized_counter L.base c n) (SeedEntry.initialized_seed L.base c hc hn)
      (by omega : k ≤ SeedCounter.rounds p 0)
    rw [show SeedCounter.rounds p 0-k=(SeedCounter.rounds p 0-(k+1))+1 by omega] at hcounter
    obtain ⟨b,_,hout⟩ := DispatchMergeSeedPhase.pass_advance L eps (gain L (23/100) eps q) c (23/100) q heps
      (gain_pos L (23/100) eps q heps) _
      (DispatchMergeNetwork.continue_heads L eps (gain L (23/100) eps q) c (23/100) q heps seed _ (8+k))
      _ hv hcounter ha.1
    have hw := (SeedLoop.invariant L.base _ (SeedEntry.initialized_state L.base c hc hn)
      (SeedEntry.initialized_counter L.base c n) (SeedEntry.initialized_seed L.base c hc hn) hk).1
    obtain ⟨hb,hb2,hlo,hup⟩ := DispatchMergeTransfer.actual_transfer L eps c (23/100) q heps _
      (DispatchMergeNetwork.continue_heads L eps (gain L (23/100) eps q) c (23/100) q heps seed _ (8+k))
      _ _ hv.box hv.initialized hv.carrier (hv.idle 9 (by decide)) hw.box hw.carrier ha hout
    refine ⟨b,hb,hb2,hlo,hup,?_,hw⟩
    rw [show 8+(k+1)=(8+k)+1 by omega,SampleFeedback.continue_hidden,he,SeedLoop.run]
    exact hout

theorem raw_prepared {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ b : ℝ, Invariant p (bound L (23/100) q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps)
        (Prefill.prefill (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (SeedCounter.rounds p 0+9)).hidden =
        b • pair (SeedEntry.endpoint L.base c n) ∧
      ReadyNetwork.Prepared (rl L) (SeedCounter.rounds p 0) (SeedEntry.endpoint L.base c n) ∧
      PrepareData.State (pl L) 7 (SeedEntry.endpoint L.base c n) := by
  obtain ⟨a,ha,_,_,_,he,hv⟩ := raw_loop L eps c q heps hc hn seed bits _ (le_refl _)
  obtain ⟨_,hcounter,_⟩ := SeedLoop.invariant L.base _ (SeedEntry.initialized_state L.base c hc hn)
    (SeedEntry.initialized_counter L.base c n) (SeedEntry.initialized_seed L.base c hc hn) (le_refl _)
  have hz : SeedLoop.run L.base (SeedEntry.initialized L.base c n) (SeedCounter.rounds p 0)
      (SeedSlots.counter L.base) = 0 := by simpa [SeedCounter.code_zero] using hcounter
  obtain ⟨b,_,hout⟩ := DispatchMergeSeedPhase.pass_finish L eps (gain L (23/100) eps q) c (23/100) q heps
    (gain_pos L (23/100) eps q heps) _
    (DispatchMergeNetwork.continue_heads L eps (gain L (23/100) eps q) c (23/100) q heps seed _ (8+SeedCounter.rounds p 0))
    _ hv hz ha.1
  have hw := SeedSource.finish_state L.base _ hv
  obtain ⟨hb,hb2,hlo,hup⟩ := DispatchMergeTransfer.actual_transfer L eps c (23/100) q heps _
    (DispatchMergeNetwork.continue_heads L eps (gain L (23/100) eps q) c (23/100) q heps seed _ (8+SeedCounter.rounds p 0))
    _ _ hv.box hv.initialized hv.carrier (hv.idle 9 (by decide)) hw.box hw.carrier ha hout
  have hp := SeedLoop.prepared L.base _ (SeedEntry.initialized_state L.base c hc hn)
    (SeedEntry.initialized_counter L.base c n) (SeedEntry.initialized_seed L.base c hc hn)
    (by rw [SeedEntry.initialized_query]; constructor <;> norm_num)
  refine ⟨b,hb,hb2,hlo,hup,?_,by simpa only [Nat.zero_add] using! hp.1,hw⟩
  rw [show SeedCounter.rounds p 0+9=(8+SeedCounter.rounds p 0)+1 by omega,SampleFeedback.continue_hidden,he]
  exact hout

end Coconut.DispatchMergeSeedScale
