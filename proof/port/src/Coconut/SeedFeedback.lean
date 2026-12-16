import Coconut.SeedLoop

/-! Full hidden feedback runs the same fixed network for every counter
value. Logical counter lengths and scales below are proof witnesses only. -/
namespace Coconut.SeedFeedback

open SeedSlots SeedNetwork

theorem simulation {p t m j : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (network L eps K c theta heps) t) (v : Vec p)
    (hv : PrepareData.State (pl L) 14 v) (hc : v (counter L) = SeedCounter.code m)
    (hz : v (seedprep L) = WaitClock.seed j) (hh : EqualHeads L eps K c theta heps s.caches)
    {a : ℝ} (ha : 0 < a) (he : s.hidden = a • pair v) (k : ℕ) (hk : k ≤ m) :
    ∃ b : ℝ, 0 < b ∧ (Prefill.continueRun (network L eps K c theta heps) s k).hidden = b • pair (SeedLoop.run L v k) ∧
      EqualHeads L eps K c theta heps (Prefill.continueRun (network L eps K c theta heps) s k).caches := by
  induction k with
  | zero => exact ⟨a, ha, he, hh⟩
  | succ k ih =>
    obtain ⟨b,hb,hout,hheads⟩ := ih (by omega)
    obtain ⟨hs,hcounter,_⟩ := SeedLoop.invariant L v hv hc hz (by omega : k ≤ m)
    rw [show m - k = (m - (k + 1)) + 1 by omega] at hcounter
    obtain ⟨d,hd,hpass⟩ := pass_advance L eps K c theta heps hK _ hheads _ hs hcounter hb
    refine ⟨d,hd,?_,?_⟩
    · rw [SampleFeedback.continue_hidden,hout]; exact hpass
    · rw [SampleFeedback.continue_cache]; exact pass_heads L eps K c theta heps _ _ hheads

/-- The final additional pass tests the empty stack and selects READY.
Prepared follows from the actual program; it is not an entry assumption. -/
theorem reaches_prepared {p t m j : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (network L eps K c theta heps) t) (v : Vec p)
    (hv : PrepareData.State (pl L) 14 v) (hc : v (counter L) = SeedCounter.code m)
    (hz : v (seedprep L) = WaitClock.seed j)
    (hq : 0 ≤ v (ReadySlots.qprep (rl L)) ∧ v (ReadySlots.qprep (rl L)) ≤ 1 / 4)
    (hh : EqualHeads L eps K c theta heps s.caches)
    {a : ℝ} (ha : 0 < a) (he : s.hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps) s (m + 1)).hidden = b • pair (SeedSource.finish L (SeedLoop.run L v m)) ∧
      ReadyNetwork.Prepared (rl L) (j + m) (SeedSource.finish L (SeedLoop.run L v m)) ∧
      WaitClock.Box (SeedSource.finish L (SeedLoop.run L v m)) ∧
      EqualHeads L eps K c theta heps (Prefill.continueRun (network L eps K c theta heps) s (m + 1)).caches := by
  obtain ⟨b,hb,hout,hheads⟩ := simulation L eps K c theta heps hK s v hv hc hz hh ha he m (le_refl _)
  obtain ⟨hs,hcounter,_⟩ := SeedLoop.invariant L v hv hc hz (le_refl m)
  have hc0 : SeedLoop.run L v m (counter L) = 0 := by simpa [SeedCounter.code_zero] using hcounter
  obtain ⟨d,hd,hpass⟩ := pass_finish L eps K c theta heps hK _ hheads _ hs hc0 hb
  obtain ⟨hp,hbox⟩ := SeedLoop.prepared L v hv hc hz hq
  refine ⟨d,hd,?_,hp,hbox,?_⟩
  · rw [SampleFeedback.continue_hidden,hout]; exact hpass
  · rw [SampleFeedback.continue_cache]; exact pass_heads L eps K c theta heps _ _ hheads

end Coconut.SeedFeedback
