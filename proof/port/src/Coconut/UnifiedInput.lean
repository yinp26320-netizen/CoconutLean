import Coconut.UnifiedNetwork

/-! Raw BOS/input/EOS prefill and the first SAMPLE entry are established in
the unified network itself, not imported as a cache from an earlier network. -/
namespace Coconut.UnifiedInput

open ReadySlots SampleSlots UnifiedNetwork WaitClock

theorem ready_ne_pc {p : ℕ} (L : ReadySlots.Layout p) (j : Fin 4) : ready L ≠ pc L.base j := by
  intro he
  have hv := congrArg Fin.val he
  have hj := j.isLt
  simp only [ReadySlots.ready, ReadySlots.control, SampleSlots.pc, SampleSlots.pcOffset, Fin.val_mk] at hv
  split_ifs at hv <;> omega

theorem ready_ne_boot {p : ℕ} (L : ReadySlots.Layout p) : ready L ≠ BootSampleSlots.boot L.base := by
  simp [ReadySlots.ready, ReadySlots.control, BootSampleSlots.boot, BootTransition.pcBoot, Fin.ext_iff]

theorem profile_ready {p : ℕ} (L : ReadySlots.Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    BootTransition.profile L.base.base c f b (ready L) = 0 := by
  have hn (j : Fin 17) : ready L ≠ reg L.base j := Ne.symm (reg_ne_control L j _)
  have eqreg (j : Fin 17) : BootTransition.reg L.base.base j = reg L.base j := rfl
  have hd : ready L ≠ Initialization.constant L.base.base.base := by
    intro h; have hv := congrArg Fin.val h
    have hl : (ready L).val < NoPELayout.digitalStart L.base.base := (control_range L _).2
    change (ready L).val = NoPELayout.digitalStart L.base.base at hv
    omega
  have hb : ready L ≠ BootTransition.pcBoot L.base.base := ready_ne_boot L
  have hl : ready L ≠ BootTransition.pcLength L.base.base := by rw [← SampleSlots.pc_length]; exact ready_ne_pc L 0
  cases b <;> simp [BootTransition.profile, BosRead.unit, eqreg, hn, hd, hb, hl]

theorem profile_box {p : ℕ} (L : SampleSlots.Layout p) (c : ℚ) (f : ℝ) (b : Bool)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hf : -1 ≤ f ∧ f ≤ 1) : Box (BootTransition.profile L.base c f b) := by
  intro i
  have eqreg (j : Fin 17) : BootTransition.reg L.base j = reg L j := rfl
  by_cases hj : ∃ j : Fin 17, i = reg L j
  · obtain ⟨j, rfl⟩ := hj
    have he := BootTransition.profile_front L.base c f b j
    rw [eqreg] at he
    simp only [he]
    split_ifs <;> first | exact hf | norm_num
  · have hn : ∀ j : Fin 17, i ≠ reg L j := by simpa using hj
    have flaglow : (if b then BootTransition.pcLength L.base else BootTransition.pcBoot L.base).val < NoPELayout.digitalStart L.base := by
      cases b
      · exact BootSampleSlots.boot_low L
      · exact SampleSlots.pc_low L 0
    have flagne : (if b then BootTransition.pcLength L.base else BootTransition.pcBoot L.base) ≠ Initialization.constant L.base.base := by
      intro he; have hv := congrArg Fin.val he
      change _ = NoPELayout.digitalStart L.base at hv
      omega
    simp only [BootTransition.profile, Pi.add_apply, Pi.smul_apply, smul_eq_mul, BosRead.unit, eqreg,
      if_neg (hn 0), if_neg (hn 6), if_neg (hn 7), mul_zero, add_zero, zero_add]
    by_cases hflag : i = (if b then BootTransition.pcLength L.base else BootTransition.pcBoot L.base)
    · subst i; simp [flagne]
    · by_cases hd : i = Initialization.constant L.base.base
      · simpa only [if_neg hflag, if_pos hd, zero_add, mul_one] using hc
      · simp [hflag, hd]

theorem fingerprint_box (n : ℕ) : -1 ≤ BosRead.fingerprint n ∧ BosRead.fingerprint n ≤ 1 := by
  have hl := BosBounds.fingerprint_nonneg n
  have hu := BosBounds.fingerprint_lt_quarter n
  constructor <;> linarith

theorem run_boot {p : ℕ} (L : UnifiedSlots.Layout p) (c theta : ℚ) (f : ℝ)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hf : -1 ≤ f ∧ f ≤ 1) :
    Groups.run (UnifiedCommit.groups L theta) (BootTransition.profile L.base.base.base c f false) =
      BootTransition.profile L.base.base.base c f true := by
  rw [UnifiedCompile.compiled_old L theta _ (BootSampleFlow.profile_idle L.base.base c f false)
    (profile_box L.base.base c f false hc hf) (BootTransition.profile_front L.base.base.base c f false 0)
    (profile_ready L.base c f false), BootSampleFlow.step_boot]

theorem prefill_profile {p n : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ a : ℝ, 0 < a ∧
      (Prefill.prefill (network L eps K c theta heps) seed
        (fun j => BosProtocol.embed L.base.base.base.base.reader.base (tokens j))).hidden =
          a • pair (BootTransition.profile L.base.base.base c (BosRead.fingerprint n) true) := by
  have he := BootSampleNetwork.prefill_tail L.base.base eps K c heps hK (UnifiedCommit.groups L theta) seed tokens ht
  dsimp only at he
  rw [run_boot L c theta _ hc (fingerprint_box n)] at he
  refine ⟨_, ?_, he⟩
  exact Groups.runScale_pos eps K heps hK _ (nextScale_pos heps hK _ _ _ (BosBounds.kappa_pos heps hK n) _) _

/-- The first feedback uses the final input token's complete output. All
initialization, Idle and head-history conditions are derived in this network. -/
theorem raw_sample_entry {p n : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps)
        (Prefill.prefill (network L eps K c theta heps) seed
          (fun j => BosProtocol.embed L.base.base.base.base.reader.base (tokens j))) 1).hidden =
        b • pair (SampleCommit.step L.base.base theta (BootTransition.profile L.base.base.base c (BosRead.fingerprint n) true)) ∧
      SampleProtected.FullControl L.base.base
        (SampleCommit.step L.base.base theta (BootTransition.profile L.base.base.base c (BosRead.fingerprint n) true)) 1 := by
  obtain ⟨a, ha, he⟩ := prefill_profile L eps K c theta heps hK hc seed tokens ht
  obtain ⟨hi, hr, h0, hpc, hbit, _⟩ := SampleHandoff.entry_conditions L.base.base c n
  obtain ⟨b, hb, hout⟩ := pass_old L eps K c theta heps hK _ (continue_heads L eps K c theta heps seed _ 0) _ hr hi
    (profile_box L.base.base c _ true hc (fingerprint_box n)) h0 (profile_ready L.base c _ true) ha
  rw [BootSampleCommit.step_sample _ theta _ (BootTransition.profile_boot L.base.base.base c _ true)] at hout
  refine ⟨b, hb, ?_, SampleProtected.full_step L.base.base theta _ 0 1 hpc
    (SampleFlow.entry_control _ theta _ (SampleProtected.control_of_full _ _ _ hpc) hbit)⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass _ _ (Prefill.prefill _ _ _).hidden).1 = _
  rw [he]
  exact hout

theorem word_sample_entry {p n : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps)
        (Prefill.prefill (network L eps K c theta heps) seed
          (fun j => BosProtocol.embed L.base.base.base.base.reader.base (BootSampleInput.prompt bits j))) 1).hidden =
        b • pair (SampleCommit.step L.base.base theta (BootTransition.profile L.base.base.base c (BosRead.fingerprint (n + 1)) true)) := by
  obtain ⟨b, hb, he, _⟩ := raw_sample_entry L eps K c theta heps hK hc seed (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)
  exact ⟨b, hb, he⟩

end Coconut.UnifiedInput
