import Coconut.SeedInput
import Coconut.SeedFeedback

/-! The new finite loop is reached from this same network's raw input path.
The concrete caller selects zero target and precision zero; parsing arbitrary
request codes is a later obligation. -/
namespace Coconut.SeedEntry

open SeedSlots SeedNetwork

theorem raw_prefix {p n : ℕ} (L : SeedSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 3 ≤ n)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (k : ℕ) (hk : k ≤ 5) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c (23 / 100) heps)
        (Prefill.prefill (network L eps K c (23 / 100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) (2 + k)).hidden =
        b • pair (PreparePrefix.run (pl L) (PrepareSample.second (pl L) c n) k) := by
  induction k with
  | zero => exact SeedInput.raw_successor L eps K c heps hK hc seed tokens ht
  | succ k ih =>
    have hk' : k < 5 := by omega
    obtain ⟨b, hb, he⟩ := ih (by omega)
    have hs := PreparePrefix.run_state (pl L) _ (PrepareSample.second_state (pl L) c hc hn) k (by omega)
    simp only [PreparePrefix.nextPC, dif_pos hk'] at hs
    obtain ⟨d, hd, hout⟩ := pass_phase L eps K c (23 / 100) heps hK _
      (continue_heads L eps K c (23 / 100) heps seed _ (2 + k)) ⟨k, hk'⟩ _ hs hb
    refine ⟨d, hd, ?_⟩
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, SampleFeedback.continue_hidden, he, PreparePrefix.run, dif_pos hk']
    exact hout

/-- Every binary word of length at least two executes this fixed zero-query
prefix. There is no query or seed value supplied as a run-time hypothesis. -/
theorem word_prefix {p n : ℕ} (L : SeedSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) (hk : k ≤ 5) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c (23 / 100) heps)
        (Prefill.prefill (network L eps K c (23 / 100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (2 + k)).hidden =
        b • pair (PreparePrefix.run (pl L) (PrepareSample.second (pl L) c (n + 1)) k) :=
  raw_prefix L eps K c heps hK hc (by omega) seed _ (BootSampleInput.prompt_bos bits) k hk

noncomputable def entry {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) : Vec p :=
  PreparePrefix.run (pl L) (PrepareSample.second (pl L) c (n + 1)) 5
noncomputable def initialized {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) : Vec p := SeedSource.setup L (entry L c n)
noncomputable def endpoint {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) : Vec p :=
  SeedSource.finish L (SeedLoop.run L (initialized L c n) (SeedCounter.rounds p 0))

theorem entry_state {p n : ℕ} (L : Layout p) (c : ℚ) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) :
    PrepareData.State (pl L) 13 (entry L c n) :=
  PreparePrefix.run_state (pl L) _ (PrepareSample.second_state (pl L) c hc (by omega)) 5 (le_refl _)

theorem initialized_state {p n : ℕ} (L : Layout p) (c : ℚ) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) :
    PrepareData.State (pl L) 14 (initialized L c n) := SeedSource.setup_state L _ (entry_state L c hc hn)
theorem initialized_counter {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) :
    initialized L c n (counter L) = SeedCounter.code (SeedCounter.rounds p 0) := SeedSource.assign_counter L 14 _ _ _
theorem initialized_seed {p n : ℕ} (L : Layout p) (c : ℚ) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) :
    initialized L c n (seedprep L) = WaitClock.seed 0 := by
  rw [initialized, SeedSource.setup, SeedSource.assign_seed, WaitClock.seed_zero]
  exact PreparePrefix.endpoint_seed (pl L) _ (PrepareSample.second_state (pl L) c hc (by omega : 3 ≤ n + 1)).carrier
theorem initialized_query {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) :
    initialized L c n (ReadySlots.qprep (rl L)) = 0 := by
  rw [initialized, SeedSource.setup, SeedLoop.assign_query]
  exact PreparePrefix.endpoint_query (pl L) _

theorem raw_setup {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c (23 / 100) heps)
        (Prefill.prefill (network L eps K c (23 / 100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) 8).hidden =
        b • pair (initialized L c n) := by
  obtain ⟨a,ha,he⟩ := word_prefix L eps K c heps hK hc hn seed bits 5 (le_refl _)
  obtain ⟨b,hb,hout⟩ := pass_setup L eps K c (23 / 100) heps hK _
    (continue_heads L eps K c (23 / 100) heps seed _ 7) _ (entry_state L c hc hn) ha
  refine ⟨b,hb,?_⟩
  rw [show (8 : ℕ) = 7 + 1 from rfl, SampleFeedback.continue_hidden,he]
  exact hout

theorem raw_loop {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool)
    (k : ℕ) (hk : k ≤ SeedCounter.rounds p 0) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c (23 / 100) heps)
        (Prefill.prefill (network L eps K c (23 / 100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (8 + k)).hidden =
        b • pair (SeedLoop.run L (initialized L c n) k) := by
  induction k with
  | zero => exact raw_setup L eps K c heps hK hc hn seed bits
  | succ k ih =>
    obtain ⟨a,ha,he⟩ := ih (by omega)
    obtain ⟨hv,hcounter,_⟩ := SeedLoop.invariant L _ (initialized_state L c hc hn)
      (initialized_counter L c n) (initialized_seed L c hc hn) (by omega : k ≤ SeedCounter.rounds p 0)
    rw [show SeedCounter.rounds p 0 - k = (SeedCounter.rounds p 0 - (k + 1)) + 1 by omega] at hcounter
    obtain ⟨b,hb,hout⟩ := pass_advance L eps K c (23 / 100) heps hK _
      (continue_heads L eps K c (23 / 100) heps seed _ (8 + k)) _ hv hcounter ha
    refine ⟨b,hb,?_⟩
    rw [show 8 + (k + 1) = (8 + k) + 1 by omega, SampleFeedback.continue_hidden,he]
    exact hout

/-- Raw binary inputs reach Prepared for the literal zero-query, t=0 caller.
No initialized state, query, seed, clean work bank or READY flag is supplied. -/
theorem raw_prepared {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c (23 / 100) heps)
        (Prefill.prefill (network L eps K c (23 / 100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (SeedCounter.rounds p 0 + 9)).hidden =
        b • pair (endpoint L c n) ∧ ReadyNetwork.Prepared (rl L) (SeedCounter.rounds p 0) (endpoint L c n) ∧
          WaitClock.Box (endpoint L c n) := by
  obtain ⟨a,ha,he⟩ := raw_loop L eps K c heps hK hc hn seed bits _ (le_refl _)
  obtain ⟨hv,hcounter,_⟩ := SeedLoop.invariant L _ (initialized_state L c hc hn)
    (initialized_counter L c n) (initialized_seed L c hc hn) (le_refl (SeedCounter.rounds p 0))
  have hz : SeedLoop.run L (initialized L c n) (SeedCounter.rounds p 0) (counter L) = 0 := by
    simpa [SeedCounter.code_zero] using hcounter
  obtain ⟨b,hb,hout⟩ := pass_finish L eps K c (23 / 100) heps hK _
    (continue_heads L eps K c (23 / 100) heps seed _ (8 + SeedCounter.rounds p 0)) _ hv hz ha
  have hp := SeedLoop.prepared L _ (initialized_state L c hc hn) (initialized_counter L c n)
    (initialized_seed L c hc hn) (by rw [initialized_query]; constructor <;> norm_num)
  refine ⟨b,hb,?_,by simpa only [Nat.zero_add] using! hp.1,hp.2⟩
  rw [show SeedCounter.rounds p 0 + 9 = (8 + SeedCounter.rounds p 0) + 1 by omega,
    SampleFeedback.continue_hidden,he]
  exact hout

theorem endpoint_shadow {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) (j : Fin 6) :
    endpoint L c n (PrepareSlots.shadow (pl L) j) =
      PrepareSource.target (pl L) 0 (PrepareSample.second (pl L) c (n + 1)) (PrepareSlots.caller (pl L) j) := by
  rw [endpoint, SeedSource.finish, SeedLoop.assign_shadow, SeedLoop.run_shadow,
    initialized, SeedSource.setup, SeedLoop.assign_shadow]
  exact PreparePrefix.endpoint_shadow (pl L) _ j

theorem saved_request {p n : ℕ} (L : Layout p) (c : ℚ) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) :
    endpoint L c n (PrepareSlots.shadow (pl L) 2) = Stack.encode PrepareSlots.requestWord := by
  rw [endpoint_shadow]
  have h := PreparePrefix.endpoint_saved (pl L) _ (PrepareSample.second_state (pl L) c hc (by omega : 3 ≤ n + 1)).carrier
  simp only [PreparePrefix.endpoint_shadow] at h
  exact h.2.2.1

end Coconut.SeedEntry
