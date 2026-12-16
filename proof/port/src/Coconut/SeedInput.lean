import Coconut.SeedNetwork

/-! Raw prefill and SAMPLE/caller entry are proved for the enlarged network
itself. These statements do not identify caches of different networks. -/
namespace Coconut.SeedInput

open SeedSlots SeedNetwork SampleSlots WaitClock

theorem profile_inactive {p : ℕ} (L : SeedSlots.Layout p) (c : ℚ) (f : ℝ) (b : Bool) (j : Fin 15)
    (h0 : j ≠ 0) (h1 : j ≠ 1) : BootTransition.profile (nl L) c f b (SeedSlots.pc L j) = 0 := by
  rw [PrepareData.control_pc (pl L) _ _ (PrepareInput.profile_control (pl L) c f b)]
  cases b <;> simp_all

theorem run_boot {p : ℕ} (L : SeedSlots.Layout p) (c theta : ℚ) (f : ℝ)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hf : -1 ≤ f ∧ f ≤ 1) :
    Groups.run (SeedCommit.groups L theta) (BootTransition.profile (nl L) c f false) =
      BootTransition.profile (nl L) c f true := by
  rw [SeedCompile.compatible L theta _ (BootSampleFlow.profile_idle (sl L) c f false)
    (UnifiedInput.profile_box (sl L) c f false hc hf) (BootTransition.profile_front (nl L) c f false 0)
    (UnifiedInput.profile_ready (rl L) c f false) (profile_inactive L c f false 13 (by decide) (by decide))
    (profile_inactive L c f false 14 (by decide) (by decide))]
  exact PrepareInput.run_boot (pl L) c theta f hc hf

theorem prefill_profile {p n : ℕ} (L : SeedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ a : ℝ, 0 < a ∧
      (Prefill.prefill (network L eps K c theta heps) seed
        (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))).hidden =
          a • pair (BootTransition.profile (nl L) c (BosRead.fingerprint n) true) := by
  have he := BootSampleNetwork.prefill_tail (sl L) eps K c heps hK (SeedCommit.groups L theta) seed tokens ht
  dsimp only at he
  rw [run_boot L c theta _ hc (UnifiedInput.fingerprint_box n)] at he
  refine ⟨_, ?_, he⟩
  exact Groups.runScale_pos eps K heps hK _ (nextScale_pos heps hK _ _ _ (BosBounds.kappa_pos heps hK n) _) _

theorem raw_sample_entry {p n : ℕ} (L : SeedSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c (23 / 100) heps)
        (Prefill.prefill (network L eps K c (23 / 100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) 1).hidden =
        b • pair (PrepareSample.first (pl L) c n) := by
  obtain ⟨a, ha, he⟩ := prefill_profile L eps K c (23 / 100) heps hK hc seed tokens ht
  obtain ⟨hi, hr, h0, _, _, _⟩ := SampleHandoff.entry_conditions (sl L) c n
  obtain ⟨b, hb, hout⟩ := pass_old L eps K c (23 / 100) heps hK _ (continue_heads L eps K c (23 / 100) heps seed _ 0) _ hr hi
    (UnifiedInput.profile_box (sl L) c _ true hc (UnifiedInput.fingerprint_box n)) h0
    (UnifiedInput.profile_ready (rl L) c _ true) (PrepareInput.profile_quiet (pl L) c _ true)
    (profile_inactive L c _ true 13 (by decide) (by decide)) (profile_inactive L c _ true 14 (by decide) (by decide)) ha
  rw [BootSampleCommit.step_sample _ _ _ (BootTransition.profile_boot (nl L) c _ true)] at hout
  refine ⟨b, hb, ?_⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass _ _ (Prefill.prefill _ _ _).hidden).1 = _
  rw [he]
  exact hout

theorem raw_successor {p n : ℕ} (L : SeedSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c (23 / 100) heps)
        (Prefill.prefill (network L eps K c (23 / 100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) 2).hidden =
        b • pair (PrepareSample.second (pl L) c n) := by
  obtain ⟨a, ha, he⟩ := raw_sample_entry L eps K c heps hK hc seed tokens ht
  have hv := PrepareSample.first_state (pl L) c n hc
  have hR : PrepareSample.first (pl L) c n (ReadySlots.ready (rl L)) = 0 := by
    rw [← PrepareCompile.pc_ready (pl L), PrepareData.control_pc (pl L) _ _ hv.control]; exact if_neg (by decide)
  have hQ := PrepareInput.quiet_control (pl L) _ 8 hv.control (fun k => (PrepareCompile.phase_not_old k).2.2)
  have hB : PrepareSample.first (pl L) c n (BootSampleSlots.boot (sl L)) = 0 := by
    rw [← PrepareCompile.pc_boot (pl L), PrepareData.control_pc (pl L) _ _ hv.control]; exact if_neg (by decide)
  obtain ⟨b, hb, hout⟩ := pass_old L eps K c (23 / 100) heps hK _ (continue_heads L eps K c (23 / 100) heps seed _ 1) _
    hv.initialized hv.idle hv.box hv.carrier hR hQ
    (by simpa using SeedCompile.state_pc L _ 8 hv 13) (by simpa using SeedCompile.state_pc L _ 8 hv 14) ha
  rw [BootSampleCommit.step_sample _ _ _ hB] at hout
  refine ⟨b, hb, ?_⟩
  rw [SampleFeedback.continue_hidden, he]
  exact hout

theorem prefill_birth_at {p n : ℕ} (L : SeedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (a : Fin 2) (j : Fin (n + 1)) :
    (Prefill.prefill (network L eps K c theta heps) seed
      (fun b => BosProtocol.embed (nl L).base.reader.base (tokens b))).caches.2.1 a j =
      bornKV (EosRead.head (nl L).base.reader (a ≠ 0))
        (BosBounds.kappa p eps K j.val • pair (BosBounds.profile (nl L).base.reader.base (tokens j) j.val)) := by
  rw [Prefill.prefill_caches]
  change bornKV ((ReaderPadding.initial (r := 2) (nl L).base eps K c heps).heads a)
    (AttentionBlock.full (BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps)
      (AttentionPrefix.extend (fun b => BosProtocol.embed (nl L).base.reader.base (tokens b))) j.val) = _
  rw [ReaderPadding.bos_full_extra (s := 0), ReadoutFeedback.first_full_raw_at (nl L).base eps K heps hK tokens ht j]
  by_cases ha : a = 0 <;> simp [ReaderPadding.initial, EosRead.parameters, ha]

theorem raw_birth_frozen {p n : ℕ} (L : SeedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (k : ℕ) (a : Fin 2) (j : Fin (n + 1)) :
    (Prefill.continueRun (network L eps K c theta heps) (Prefill.prefill (network L eps K c theta heps) seed (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) k).caches.2.1 a (j.castAdd k) =
      bornKV (EosRead.head (nl L).base.reader (a ≠ 0))
        (BosBounds.kappa p eps K j.val • pair (BosBounds.profile (nl L).base.reader.base (tokens j) j.val)) := by
  have hh := Prefill.prompt_frozen (network L eps K c theta heps) seed
    (fun b => BosProtocol.embed (nl L).base.reader.base (tokens b)) k ⟨1, by rw [fixed_depth]; omega⟩ a j
  change (Prefill.continueRun (network L eps K c theta heps) (Prefill.prefill (network L eps K c theta heps) seed (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) k).caches.2.1 a (j.castAdd k) =
    (Prefill.prefill (network L eps K c theta heps) seed
      (fun b => BosProtocol.embed (nl L).base.reader.base (tokens b))).caches.2.1 a j at hh
  rw [hh, prefill_birth_at L eps K c theta heps hK seed tokens ht a j]

end Coconut.SeedInput
