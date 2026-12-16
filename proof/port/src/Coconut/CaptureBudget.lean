import Coconut.SeedPreparation

/-! Quantitative decay of the actual CAPTURE scale residual. The gain is
computed from the unchanged finite network; the raw corollary assumes no
preparation-scale or residual budget. It does not execute Mcap or Mret. -/
namespace Coconut.CaptureBudget

open SeedSlots SeedBudget ScaleBounds

set_option maxHeartbeats 800000

theorem beta_budget {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps) :
    0 < (ScaleProfile.beta eps (gain L theta eps) : ℝ) ∧
    (ScaleProfile.beta eps (gain L theta eps) : ℝ) ≤ 1/16 := by
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hk : (0 : ℝ) < gain L theta eps := by exact_mod_cast gain_pos L theta eps heps
  have hb : (1 : ℝ) ≤ bound L theta := by exact_mod_cast bound_one L theta
  have h := (ScaleBudget.coefficients (bound_one L theta) heps).2.2
  have hz : 0 ≤ (eps : ℝ)^2/(gain L theta eps : ℝ)^2 := by positivity
  have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (bound L theta : ℝ)^2 by nlinarith) hz
  change (eps : ℝ)^2/(gain L theta eps : ℝ)^2*(bound L theta : ℝ)^2 ≤ 1/16 at h
  simp only [ScaleProfile.beta,Rat.cast_div,Rat.cast_pow]
  exact ⟨by positivity,by linarith⟩

theorem residual_decay {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps) (m : ℕ) (a : ℝ)
    (ha : a⁻¹^2 ≤ 2) :
    0 ≤ CaptureEntry.residual L eps (gain L theta eps) m a ∧
    CaptureEntry.residual L eps (gain L theta eps) m a ≤ 2*(ScaleProfile.beta eps (gain L theta eps) : ℝ)^m ∧
    CaptureEntry.residual L eps (gain L theta eps) m a ≤ 2*(1/16 : ℝ)^m := by
  obtain ⟨hb0,hb1⟩ := beta_budget L theta eps heps
  have hp := pow_le_pow_of_le_one hb0.le (show (ScaleProfile.beta eps (gain L theta eps) : ℝ) ≤ 1 by linarith)
    (show m ≤ (m+1)*(6*width L+51)+1 by nlinarith)
  have hb := pow_le_pow_left₀ hb0.le hb1 m
  have hr : CaptureEntry.residual L eps (gain L theta eps) m a ≤ 2*(ScaleProfile.beta eps (gain L theta eps) : ℝ)^m := by
    unfold CaptureEntry.residual
    calc
      _ ≤ (ScaleProfile.beta eps (gain L theta eps) : ℝ)^((m+1)*(6*width L+51)+1)*2 :=
        mul_le_mul_of_nonneg_left ha (pow_nonneg hb0.le _)
      _ ≤ _ := by nlinarith
  exact ⟨CaptureEntry.residual_positive L eps (gain L theta eps) heps (gain_pos L theta eps heps) m a,hr,
    hr.trans (mul_le_mul_of_nonneg_left hb (by norm_num))⟩

theorem raw_commit {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let K := gain L (23/100) eps
    let bs := SeedNetwork.network L eps K c (23/100) heps
    let prepared := Prefill.continueRun bs (Prefill.prefill bs seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (SeedCounter.rounds p 0+9)
    let committed := Prefill.continueRun bs prepared 1
    ∃ a : ℝ, Invariant p (bound L (23/100) : ℝ) a ∧ a⁻¹^2 ≤ 2 ∧ 1/2 ≤ a ∧
      committed.hidden = a • pair (ReadyReset.reset (rl L) (SeedEntry.endpoint L c n)) := by
  dsimp only
  obtain ⟨a,ha,_,he,hv,hb⟩ := SeedPreparation.prepared_bound L eps c heps hc hn seed bits
  have hg := SeedSuppression.compiled_ready L (23/100) _ hb hv.carrier hv.branch hv.waiting hv.clock
  have hw := (ReadyNetwork.prepared_waiting (rl L) _ _ hv).box
  have hp := SeedScale.pass_pair L eps (gain L (23/100) eps) c (23/100) heps (gain_pos L (23/100) eps heps) _
    (SeedNetwork.continue_heads L eps (gain L (23/100) eps) c (23/100) heps seed (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)) (SeedCounter.rounds p 0+9))
    _ hv.initialized hv.capture_zero ha.1
  refine ⟨SeedScale.passScale L eps (gain L (23/100) eps) (23/100) a (SeedEntry.endpoint L c n),
    SeedPassBudget.pass_invariant L (23/100) eps heps _ hb hv.initialized hv.carrier ha,
    SeedPassBudget.pass_commit L (23/100) eps heps _ hb hv.initialized hv.carrier (by rwa [hg]) ha,
    (SeedPassBudget.pass_interval L (23/100) eps heps _ hb hv.initialized hv.carrier (by rwa [hg]) ha).1,?_⟩
  rw [SeedPassBudget.one_hidden,he]
  simpa only [hg] using hp

/-- The residual uses the carrier coordinate of the actual READY output.
Neither a scale witness nor a residual bound is a premise. -/
theorem raw_residual {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let K := gain L (23/100) eps
    let bs := SeedNetwork.network L eps K c (23/100) heps
    let prepared := Prefill.continueRun bs (Prefill.prefill bs seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (SeedCounter.rounds p 0+9)
    let committed := Prefill.continueRun bs prepared 1
    let a := committed.hidden (Sum.inl (reg L 0))
    0 ≤ CaptureEntry.residual L eps K (SeedCounter.rounds p 0) a ∧
    CaptureEntry.residual L eps K (SeedCounter.rounds p 0) a ≤ 2*(ScaleProfile.beta eps K : ℝ)^(SeedCounter.rounds p 0) ∧
    CaptureEntry.residual L eps K (SeedCounter.rounds p 0) a ≤ 2*(1/16 : ℝ)^(SeedCounter.rounds p 0) := by
  dsimp only
  obtain ⟨a,_,ha,_,he⟩ := raw_commit L eps c heps hc hn seed bits
  obtain ⟨_,_,_,_,hv,_⟩ := SeedPreparation.prepared_bound L eps c heps hc hn seed bits
  have hh : ReadyReset.reset (rl L) (SeedEntry.endpoint L c n) (reg L 0) = 1 := by
    simpa [ReadyReset.reset_reg] using hv.carrier
  rw [he]
  simpa only [Pi.smul_apply,smul_eq_mul,pair_inl,hh,mul_one] using residual_decay L (23/100) eps heps (SeedCounter.rounds p 0) a ha

end Coconut.CaptureBudget
