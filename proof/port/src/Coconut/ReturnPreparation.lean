import Coconut.ReturnRawBudget
import Coconut.ReturnEntry

/-! The actual new raw-to-Prepared trajectory supplies each Box premise
and the new fixed-gain scale bound. Witnesses are not runtime state fields. -/
namespace Coconut.ReturnPreparation

open ReturnSlots ReturnBudget ScaleBounds

/-- Uses the checked raw path for the zero-query, precision-zero caller only. -/
theorem profile_at {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool)
    (k : ℕ) (hk : k ≤ SeedCounter.rounds p 0 + 9) :
    ∃ (a : ℝ) (v : Vec p), 0 < a ∧ SeedPreparation.Good L.base v ∧
      (Prefill.continueRun (ReturnNetwork.network L eps K c (23/100) heps)
        (Prefill.prefill (ReturnNetwork.network L eps K c (23/100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) k).hidden = a • pair v := by
  by_cases h0 : k = 0
  · subst k
    obtain ⟨a,ha,he⟩ := ReturnInput.prefill_profile L eps K c (23/100) heps hK hc seed _ (BootSampleInput.prompt_bos bits)
    exact ⟨a,_,ha,SeedPreparation.initial_good L.base c (n+1) hc,he⟩
  by_cases h1 : k = 1
  · subst k
    obtain ⟨a,ha,he⟩ := ReturnInput.raw_sample_entry L eps K c heps hK hc seed _ (BootSampleInput.prompt_bos bits)
    exact ⟨a,_,ha,SeedPreparation.state_good L.base _ 8 (PrepareSample.first_state (pl L) c (n+1) hc),he⟩
  by_cases h7 : k ≤ 7
  · obtain ⟨a,ha,he⟩ := ReturnEntry.word_prefix L eps K c heps hK hc hn seed bits (k-2) (by omega)
    have hs := PreparePrefix.run_state (pl L) _ (PrepareSample.second_state (pl L) c hc (by omega : 3 ≤ n+1)) (k-2) (by omega : k-2 ≤ 5)
    refine ⟨a,_,ha,SeedPreparation.state_good L.base _ _ hs,?_⟩
    have hidx : 2+(k-2)=k := by omega
    rw [hidx] at he
    exact he
  by_cases hm : k ≤ 8+SeedCounter.rounds p 0
  · obtain ⟨a,ha,he⟩ := ReturnEntry.raw_loop L eps K c heps hK hc hn seed bits (k-8) (by omega)
    have hs := (SeedLoop.invariant L.base _ (SeedEntry.initialized_state L.base c hc hn) (SeedEntry.initialized_counter L.base c n)
      (SeedEntry.initialized_seed L.base c hc hn) (show k-8 ≤ SeedCounter.rounds p 0 by omega)).1
    refine ⟨a,_,ha,SeedPreparation.state_good L.base _ 14 hs,?_⟩
    have hidx : 8+(k-8)=k := by omega
    rw [hidx] at he
    exact he
  · have heq : k = SeedCounter.rounds p 0+9 := by omega
    subst k
    obtain ⟨a,ha,he,hv,hb⟩ := ReturnEntry.raw_prepared L eps K c heps hK hc hn seed bits
    exact ⟨a,_,ha,⟨hb,hv.initialized,hv.carrier,hv.capture_zero⟩,he⟩

theorem bounded_at {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool)
    (k : ℕ) (hk : k ≤ SeedCounter.rounds p 0+9) :
    ∃ (a : ℝ) (v : Vec p), SeedPreparation.Good L.base v ∧ Invariant p (bound L (23/100) : ℝ) a ∧ a⁻¹^2 ≤ 2 ∧
      (Prefill.continueRun (ReturnNetwork.network L eps (gain L (23/100) eps) c (23/100) heps)
        (Prefill.prefill (ReturnNetwork.network L eps (gain L (23/100) eps) c (23/100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) k).hidden = a • pair v := by
  induction k with
  | zero =>
    obtain ⟨a,ha,hb,he⟩ := ReturnRawBudget.prefill L eps c (23/100) heps hc seed _ (BootSampleInput.prompt_bos bits)
    exact ⟨a,_,SeedPreparation.initial_good L.base c (n+1) hc,ha,hb,he⟩
  | succ k ih =>
    obtain ⟨a,v,hv,ha,_,he⟩ := ih (by omega)
    obtain ⟨b,w,_,hw,hout⟩ := profile_at L eps (gain L (23/100) eps) c heps (gain_pos L (23/100) eps heps) hc hn seed bits (k+1) hk
    rw [SampleFeedback.continue_hidden,he] at hout
    obtain ⟨hb,hb2,_⟩ := ReturnPhysical.actual_transfer L eps c (23/100) heps _
      (ReturnNetwork.continue_heads L eps (gain L (23/100) eps) c (23/100) heps seed _ k)
      v w hv.box hv.ready hv.carrier hv.capture hw.box hw.carrier ha hout
    refine ⟨b,w,hw,hb,hb2,?_⟩
    rw [SampleFeedback.continue_hidden,he]
    exact hout

theorem prepared_bound {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ a, Invariant p (bound L (23/100) : ℝ) a ∧ a⁻¹^2 ≤ 2 ∧
      (Prefill.continueRun (ReturnNetwork.network L eps (gain L (23/100) eps) c (23/100) heps)
        (Prefill.prefill (ReturnNetwork.network L eps (gain L (23/100) eps) c (23/100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (SeedCounter.rounds p 0+9)).hidden =
      a • pair (SeedEntry.endpoint L.base c n) ∧
      ReadyNetwork.Prepared (rl L) (SeedCounter.rounds p 0) (SeedEntry.endpoint L.base c n) ∧ WaitClock.Box (SeedEntry.endpoint L.base c n) := by
  obtain ⟨a,v,hv,ha,ha2,he⟩ := bounded_at L eps c heps hc hn seed bits _ (le_refl _)
  obtain ⟨b,_,he',hw,hb⟩ := ReturnEntry.raw_prepared L eps (gain L (23/100) eps) c heps (gain_pos L (23/100) eps heps) hc hn seed bits
  have hab := SeedPassBudget.same_scale (SeedSlots.reg L.base 0) v _ hv.carrier hw.carrier a b (he.symm.trans he')
  exact ⟨b,by rwa [hab] at ha,by rwa [hab] at ha2,he',hw,hb⟩

end Coconut.ReturnPreparation
