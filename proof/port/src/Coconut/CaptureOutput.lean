import Coconut.ObservationRange
import Coconut.CaptureCoefficients

/-! Full second-reader output bounds. Normalized logical vectors below are
proof witnesses only. Execution still uses the same actual attention, FFN,
two complete POST-LNs, and full-hidden/cache state. -/
namespace Coconut.CaptureOutput

open SeedSlots SeedBudget CaptureScale

set_option maxHeartbeats 800000

theorem observed_outside {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t)
    (i : Fin p) (h15 : i ≠ reg L 15) (h16 : i ≠ reg L 16) :
    CaptureObservation.observed L eps K c theta heps s i = 0 := by
  apply InitProtocol.observations_outside (nl L).base
  · intro hi; apply h15; apply Fin.ext; simpa [reg,SampleSlots.reg,Initialization.slot,EosRead.slot] using hi
  · intro hi; apply h16; apply Fin.ext; simpa [reg,SampleSlots.reg,Initialization.slot,EosRead.slot] using hi

theorem normalized_ready {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t)
    (w : Vec p) (hw : Initialization.Ready (nl L).base w) (r : ℝ) :
    Initialization.Ready (nl L).base (w + r⁻¹ • CaptureObservation.observed L eps K c theta heps s) := by
  have ho := Initialization.ready_smul (nl L).base r⁻¹ _ (InitProtocol.observations_ready (nl L).base (CaptureObservation.outputs L eps K c theta heps s))
  change Initialization.Ready (nl L).base (r⁻¹ • CaptureObservation.observed L eps K c theta heps s) at ho
  refine ⟨fun i hi => ?_,?_⟩
  · change w i + _ = 0
    rw [hw.1 i hi,ho.1 i hi,add_zero]
  · change w _ + _ = w _ + _
    rw [hw.2,ho.2]

theorem normalized_box {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t)
    (w : Vec p) (hw : WaitClock.Box w) (h15 : w (reg L 15) = 0) (h16 : w (reg L 16) = 0)
    {r : ℝ} (hr : 1/2 ≤ r)
    (ho : (0 ≤ CaptureObservation.observed L eps K c theta heps s (reg L 15) ∧
      CaptureObservation.observed L eps K c theta heps s (reg L 15) ≤ 1/4) ∧
      (0 ≤ CaptureObservation.observed L eps K c theta heps s (reg L 16) ∧
      CaptureObservation.observed L eps K c theta heps s (reg L 16) ≤ 1/2)) :
    WaitClock.Box (w + r⁻¹ • CaptureObservation.observed L eps K c theta heps s) := by
  have hr0 : 0 < r := by linarith
  have bound (o : ℝ) (h : 0 ≤ o ∧ o ≤ 1/2) : -1 ≤ r⁻¹*o ∧ r⁻¹*o ≤ 1 := by
    have hp : 0 ≤ r⁻¹*o := mul_nonneg (inv_nonneg.mpr hr0.le) h.1
    refine ⟨by linarith,?_⟩
    rw [inv_mul_eq_div,div_le_iff₀ hr0]; linarith
  intro i
  by_cases hi : i = reg L 15
  · subst i; simpa [h15] using bound _ ⟨ho.1.1,by linarith [ho.1.2]⟩
  · by_cases hj : i = reg L 16
    · subst i; simpa [h16] using bound _ ho.2
    · simpa [observed_outside L eps K c theta heps s i hi hj] using hw i

theorem result_exact {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t)
    (w : Vec p) (hw : Initialization.Ready (nl L).base w) {r : ℝ} (hr : 0 < r)
    (he : readInput L eps K c theta heps s = r • pair w) :
    let z := w + r⁻¹ • CaptureObservation.observed L eps K c theta heps s
    CaptureObservation.result L eps K c theta heps s = BosProtocol.gainScale eps K r z • pair z := by
  dsimp only
  let z := w + r⁻¹ • CaptureObservation.observed L eps K c theta heps s
  have hz := normalized_ready L eps K c theta heps s w hw r
  have hsource : source (Initialization.matrix (nl L).base c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 z = z := by
    rw [Initialization.source_eq,Initialization.update_of_ready (nl L).base c z hz]
  have hadd : r • pair w + pair (CaptureObservation.observed L eps K c theta heps s) = r • pair z := by
    funext i
    cases i <;> simp [z,pair,mul_add,ne_of_gt hr,add_comm]
  rw [CaptureObservation.result,ReaderPadding.initial_step_zero]
  change AttentionBlock.finish (Initialization.parameters (nl L).base eps K c heps)
    (readInput L eps K c theta heps s) (CaptureObservation.outputs L eps K c theta heps s) = _
  rw [Initialization.parameters,EosRead.finish_eq,he]
  change computationBlock eps K _ _ _ (r • pair w + pair (CaptureObservation.observed L eps K c theta heps s)) = _
  rw [hadd,computationBlock_pair (by have := (nl L).base.room; omega) heps hK _ _ _ hr,hsource]
  simp only [nextScale,hsource,BosProtocol.gainScale]
  rfl

theorem output_scale {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (z : Vec p) (hz : WaitClock.Box z) (hh : z (reg L 0) = 1) {r : ℝ} (hr : 1/2 ≤ r) :
    1/2 ≤ BosProtocol.gainScale eps (gain L theta eps) r z ∧
      BosProtocol.gainScale eps (gain L theta eps) r z ≤ (p : ℝ) := by
  have hr0 : 0 < r := by linarith
  have hir := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/2) hr
  norm_num only [one_div,inv_div,inv_one,mul_one] at hir
  have hir2 : r⁻¹^2 ≤ 4 := by nlinarith [sq_nonneg r⁻¹,inv_nonneg.mpr hr0.le]
  have hB : (1 : ℝ) ≤ bound L theta := by exact_mod_cast bound_one L theta
  let g : Groups.Group p 0 := ⟨1,0,0⟩
  have hbound : ScaleBounds.Bounded (bound L theta : ℝ) z := by simpa using! prefix_bound L theta z hz 0
  have hi := ScaleBudget.inverse_bound (by have := (nl L).base.room; omega) (bound_one L theta) heps g z hbound hr0
    (show r⁻¹^2 ≤ 4*(bound L theta : ℝ)^2 by nlinarith)
  have hE := ScaleBounds.energy_bound (by have := (nl L).base.room; omega) (R := 1) (by norm_num) z (fun i => abs_le.mpr (hz i))
  simp only [g,nextScale,Groups.eval,BosProtocol.source_identity] at hi
  change (BosProtocol.gainScale eps (gain L theta eps) r z)⁻¹^2 ≤ energy z + 5/16 at hi
  have ha := BosProtocol.gainScale_pos heps (gain_pos L theta eps heps) hr0 z
  have hlo : (p : ℝ)⁻¹ ≤ (BosProtocol.gainScale eps (gain L theta eps) r z)⁻¹^2 := by
    rw [ScaleProfile.gain_inverse eps (gain L theta eps) heps (gain_pos L theta eps heps) hr0]
    have hc := ScaleBounds.carrier_energy (reg L 0) z hh
    have hb := (CaptureCoefficients.fixed_coefficients L theta eps heps).1
    have hβ := (CaptureCoefficients.fixed_coefficients L theta eps heps).2.2.1
    have hbr : (0 : ℝ) ≤ ScaleProfile.b eps (gain L theta eps) := by exact_mod_cast hb
    have hβr : (0 : ℝ) ≤ ScaleProfile.beta eps (gain L theta eps) := by exact_mod_cast hβ
    change (p : ℝ)⁻¹ ≤ (ScaleProfile.beta eps (gain L theta eps) : ℝ)*r⁻¹^2 +
      (WaitNorm.squareSum z + (ScaleProfile.b eps (gain L theta eps) : ℝ)*WaitNorm.squareSum z)/p
    have hs : 0 ≤ WaitNorm.squareSum z := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    change (p : ℝ)⁻¹ ≤ WaitNorm.squareSum z / p at hc
    rw [add_div]
    have hβn := mul_nonneg hβr (sq_nonneg r⁻¹)
    have hbn := div_nonneg (mul_nonneg hbr hs) (Nat.cast_nonneg p)
    linarith
  have h := ScaleBounds.invariant_interval (by have := (nl L).base.room; omega) (R := 1) (by norm_num)
    (show ScaleBounds.Invariant p 1 (BosProtocol.gainScale eps (gain L theta eps) r z) from
      ⟨ha,hlo,by norm_num only [one_pow,mul_one] at hE ⊢; linarith⟩)
  simpa using h.2

theorem raw_output {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ a : ℝ, ∃ z : Vec p, 1/2 ≤ a ∧ a ≤ (p : ℝ) ∧ WaitClock.Box z ∧
      Initialization.Ready (nl L).base z ∧ z (reg L 0) = 1 ∧
      CaptureObservation.result L eps (gain L (23/100) eps) c (23/100) heps
        (CaptureHistory.terminal L eps (gain L (23/100) eps) c heps seed bits) = a • pair z := by
  obtain ⟨r,hr,_,he,hw⟩ := CaptureQuery.raw_profile L eps c heps hc hn seed bits
  let s := CaptureHistory.terminal L eps (gain L (23/100) eps) c heps seed bits
  let w := WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L c n)) (SeedCounter.rounds p 0+1)
  let z := w + r⁻¹ • CaptureObservation.observed L eps (gain L (23/100) eps) c (23/100) heps s
  have hzero := CaptureObservation.old_observations_zero L (SeedEntry.endpoint L c n) (SeedCounter.rounds p 0+1)
  have hb := normalized_box L eps (gain L (23/100) eps) c (23/100) heps s w hw.box hzero.1 hzero.2 hr
    (ObservationRange.observed_range L eps c heps hc hn seed bits)
  have hh : z (reg L 0) = 1 := by simp [z,CaptureAnchor.observations_carrier_zero,hw.carrier,w]
  have ha := output_scale L (23/100) eps heps z hb hh hr
  exact ⟨_,z,ha.1,ha.2,hb,normalized_ready L eps (gain L (23/100) eps) c (23/100) heps s w hw.ready r,hh,
    result_exact L eps (gain L (23/100) eps) c (23/100) heps (gain_pos L (23/100) eps heps) s w hw.ready (by linarith) he⟩

theorem physical_anchor_lower {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    1/(8*(p : ℝ)^3*(CaptureAnchor.prefixLength p n : ℝ)^2) ≤
      CaptureObservation.result L eps (gain L (23/100) eps) c (23/100) heps
        (CaptureHistory.terminal L eps (gain L (23/100) eps) c heps seed bits) (Sum.inl (reg L 16)) := by
  obtain ⟨a,z,ha,_,_,_,hh,he⟩ := raw_output L eps c heps hc hn seed bits
  have hb := (CaptureAnchor.postLN_relative L eps c heps hc hn seed bits).2
  have hm := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1/(4*(p : ℝ)^3*(CaptureAnchor.prefixLength p n : ℝ)^2))
  have h0 : CaptureObservation.result L eps (gain L (23/100) eps) c (23/100) heps
      (CaptureHistory.terminal L eps (gain L (23/100) eps) c heps seed bits) (Sum.inl (reg L 0)) = a := by
    rw [he]; change a*z (reg L 0) = a; rw [hh,mul_one]
  rw [h0] at hb
  calc
    _ = (1/(4*(p : ℝ)^3*(CaptureAnchor.prefixLength p n : ℝ)^2))*(1/2) := by ring
    _ ≤ _ := hm.trans hb

end Coconut.CaptureOutput
