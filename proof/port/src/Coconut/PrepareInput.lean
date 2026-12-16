import Coconut.PrepareSample

/-! Raw prefill is established for this enlarged network itself. The first
two generated positions reach the selected successor for words of length
at least two; no source state or cache is externally installed. -/
namespace Coconut.PrepareInput

open PrepareSlots PrepareData PrepareCompile PrepareNetwork SampleSlots WaitClock

theorem profile_control {p : ℕ} (L : PrepareSlots.Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    PrepareData.Control L (BootTransition.profile (nl L) c f b) (if b then 1 else 0) := by
  intro i hi
  have hlo : 17 ≤ i.val := le_trans (by have := Initialization.boot_large (nl L).base; omega) hi.1
  have hf := BootTransition.high_ne_reg (nl L) i hlo
  have hd : i ≠ Initialization.constant (nl L).base := by
    intro he; have hv := congrArg Fin.val he
    change i.val = NoPELayout.digitalStart (nl L) at hv
    exact (Nat.ne_of_lt hi.2) hv
  have hb : PrepareSlots.pc L 0 = BootTransition.pcBoot (nl L) := pc_boot L
  have hl : PrepareSlots.pc L 1 = BootTransition.pcLength (nl L) := pc_length L
  cases b <;> simp [BootTransition.profile, BosRead.unit, hf, hd, hb, hl]

theorem quiet_control {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (q : Fin 15)
    (hc : PrepareData.Control L v q) (hq : ∀ k, phase k ≠ q) : Quiet L v := by
  intro k
  rw [control_pc L v q hc]
  exact if_neg (hq k)

theorem profile_quiet {p : ℕ} (L : PrepareSlots.Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    Quiet L (BootTransition.profile (nl L) c f b) := by
  apply quiet_control L _ _ (profile_control L c f b)
  intro k
  cases b
  · exact (phase_not_old k).1
  · exact (phase_not_old k).2.1

theorem run_boot {p : ℕ} (L : PrepareSlots.Layout p) (c theta : ℚ) (f : ℝ)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hf : -1 ≤ f ∧ f ≤ 1) :
    Groups.run (PrepareCommit.groups L theta) (BootTransition.profile (nl L) c f false) =
      BootTransition.profile (nl L) c f true := by
  rw [PrepareCompile.compiled_old L theta _ (BootSampleFlow.profile_idle (sl L) c f false)
    (UnifiedInput.profile_box (sl L) c f false hc hf) (BootTransition.profile_front (nl L) c f false 0)
    (UnifiedInput.profile_ready (rl L) c f false) (profile_quiet L c f false), BootSampleFlow.step_boot]

theorem prefill_profile {p n : ℕ} (L : PrepareSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ a : ℝ, 0 < a ∧
      (Prefill.prefill (network L eps K c theta heps) seed
        (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))).hidden =
          a • pair (BootTransition.profile (nl L) c (BosRead.fingerprint n) true) := by
  have he := BootSampleNetwork.prefill_tail (sl L) eps K c heps hK (PrepareCommit.groups L theta) seed tokens ht
  dsimp only at he
  rw [run_boot L c theta _ hc (UnifiedInput.fingerprint_box n)] at he
  refine ⟨_, ?_, he⟩
  exact Groups.runScale_pos eps K heps hK _ (nextScale_pos heps hK _ _ _ (BosBounds.kappa_pos heps hK n) _) _

theorem raw_sample_entry {p n : ℕ} (L : PrepareSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c (23 / 100) heps)
        (Prefill.prefill (network L eps K c (23 / 100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) 1).hidden =
        b • pair (PrepareSample.first L c n) := by
  obtain ⟨a, ha, he⟩ := prefill_profile L eps K c (23 / 100) heps hK hc seed tokens ht
  obtain ⟨hi, hr, h0, _, _, _⟩ := SampleHandoff.entry_conditions (sl L) c n
  obtain ⟨b, hb, hout⟩ := pass_old L eps K c (23 / 100) heps hK _ (continue_heads L eps K c (23 / 100) heps seed _ 0) _ hr hi
    (UnifiedInput.profile_box (sl L) c _ true hc (UnifiedInput.fingerprint_box n)) h0
    (UnifiedInput.profile_ready (rl L) c _ true) (profile_quiet L c _ true) ha
  rw [BootSampleCommit.step_sample _ _ _ (BootTransition.profile_boot (nl L) c _ true)] at hout
  refine ⟨b, hb, ?_⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass _ _ (Prefill.prefill _ _ _).hidden).1 = _
  rw [he]
  exact hout

theorem raw_successor {p n : ℕ} (L : PrepareSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c (23 / 100) heps)
        (Prefill.prefill (network L eps K c (23 / 100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) 2).hidden =
        b • pair (PrepareSample.second L c n) := by
  obtain ⟨a, ha, he⟩ := raw_sample_entry L eps K c heps hK hc seed tokens ht
  have hv := PrepareSample.first_state L c n hc
  have hR : PrepareSample.first L c n (ReadySlots.ready (rl L)) = 0 := by
    rw [← pc_ready, control_pc L _ _ hv.control]; exact if_neg (by decide)
  have hQ := quiet_control L _ 8 hv.control (fun k => (phase_not_old k).2.2)
  have hB : PrepareSample.first L c n (BootSampleSlots.boot (sl L)) = 0 := by
    rw [← pc_boot, control_pc L _ _ hv.control]; exact if_neg (by decide)
  obtain ⟨b, hb, hout⟩ := pass_old L eps K c (23 / 100) heps hK _ (continue_heads L eps K c (23 / 100) heps seed _ 1) _
    hv.initialized hv.idle hv.box hv.carrier hR hQ ha
  rw [BootSampleCommit.step_sample _ _ _ hB] at hout
  refine ⟨b, hb, ?_⟩
  rw [SampleFeedback.continue_hidden, he]
  exact hout

theorem prefill_birth_at {p n : ℕ} (L : PrepareSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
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

theorem raw_birth_frozen {p n : ℕ} (L : PrepareSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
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

end Coconut.PrepareInput
