import Coconut.ReturnRange
import Coconut.ReturnAnchor

/-! Full second-reader output bounds. Normalized logical vectors below are
proof witnesses only. Execution still uses the same actual attention, FFN,
two complete POST-LNs, and full-hidden/cache state. -/
namespace Coconut.ReturnOutput

open ReturnSlots ReturnBudget ReturnTrajectory ReturnMarkers

set_option maxHeartbeats 800000

theorem observed_outside {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (ReturnNetwork.network L eps K c theta heps) t)
    (i : Fin p) (h15 : i ≠ reg L 15) (h16 : i ≠ reg L 16) :
    ReturnObservation.observed L eps K c theta heps s i = 0 := by
  apply InitProtocol.observations_outside (nl L).base
  · intro hi; apply h15; apply Fin.ext; simpa [reg,SeedSlots.reg,SampleSlots.reg,Initialization.slot,EosRead.slot] using hi
  · intro hi; apply h16; apply Fin.ext; simpa [reg,SeedSlots.reg,SampleSlots.reg,Initialization.slot,EosRead.slot] using hi

theorem normalized_ready {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (ReturnNetwork.network L eps K c theta heps) t)
    (w : Vec p) (hw : Initialization.Ready (nl L).base w) (r : ℝ) :
    Initialization.Ready (nl L).base (w + r⁻¹ • ReturnObservation.observed L eps K c theta heps s) := by
  have ho := Initialization.ready_smul (nl L).base r⁻¹ _ (InitProtocol.observations_ready (nl L).base (ReturnTrajectory.outputs L eps K c theta heps s))
  change Initialization.Ready (nl L).base (r⁻¹ • ReturnObservation.observed L eps K c theta heps s) at ho
  refine ⟨fun i hi => ?_,?_⟩
  · change w i + _ = 0
    rw [hw.1 i hi,ho.1 i hi,add_zero]
  · change w _ + _ = w _ + _
    rw [hw.2,ho.2]

theorem normalized_box {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (ReturnNetwork.network L eps K c theta heps) t)
    (w : Vec p) (hw : WaitClock.Box w) (h15 : w (reg L 15) = 0) (h16 : w (reg L 16) = 0)
    {r : ℝ} (hr : 1/2 ≤ r)
    (ho : (0 ≤ ReturnObservation.observed L eps K c theta heps s (reg L 15) ∧
      ReturnObservation.observed L eps K c theta heps s (reg L 15) ≤ 1/4) ∧
      (0 ≤ ReturnObservation.observed L eps K c theta heps s (reg L 16) ∧
      ReturnObservation.observed L eps K c theta heps s (reg L 16) ≤ 1/2)) :
    WaitClock.Box (w + r⁻¹ • ReturnObservation.observed L eps K c theta heps s) := by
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
    (s : FeedbackPrefix.State (ReturnNetwork.network L eps K c theta heps) t)
    (w : Vec p) (hw : Initialization.Ready (nl L).base w) {r : ℝ} (hr : 0 < r)
    (he : readInput L eps K c theta heps s = r • pair w) :
    let z := w + r⁻¹ • ReturnObservation.observed L eps K c theta heps s
    ReturnTrajectory.result L eps K c theta heps s = BosProtocol.gainScale eps K r z • pair z := by
  dsimp only
  let z := w + r⁻¹ • ReturnObservation.observed L eps K c theta heps s
  have hz := normalized_ready L eps K c theta heps s w hw r
  have hsource : source (Initialization.matrix (nl L).base c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 z = z := by
    rw [Initialization.source_eq,Initialization.update_of_ready (nl L).base c z hz]
  have hadd : r • pair w + pair (ReturnObservation.observed L eps K c theta heps s) = r • pair z := by
    funext i
    cases i <;> simp [z,pair,mul_add,ne_of_gt hr,add_comm]
  rw [ReturnTrajectory.result,ReaderPadding.initial_step_zero]
  change AttentionBlock.finish (Initialization.parameters (nl L).base eps K c heps)
    (readInput L eps K c theta heps s) (ReturnTrajectory.outputs L eps K c theta heps s) = _
  rw [Initialization.parameters,EosRead.finish_eq,he]
  change computationBlock eps K _ _ _ (r • pair w + pair (ReturnObservation.observed L eps K c theta heps s)) = _
  rw [hadd,computationBlock_pair (by have := (nl L).base.room; omega) heps hK _ _ _ hr,hsource]
  simp only [nextScale,hsource,BosProtocol.gainScale]
  rfl

theorem normalized_outside {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (ReturnNetwork.network L eps K c theta heps) t)
    (w : Vec p) (r : ℝ) (i : Fin p) (h15 : i ≠ reg L 15) (h16 : i ≠ reg L 16) :
    (w + r⁻¹ • ReturnObservation.observed L eps K c theta heps s) i = w i := by
  simp [observed_outside L eps K c theta heps s i h15 h16]

theorem normalized_stopped {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (ReturnNetwork.network L eps K c theta heps) t)
    (w : Vec p) (hw : ReturnCommit.Stopped L w) (r : ℝ) :
    ReturnCommit.Stopped L (w + r⁻¹ • ReturnObservation.observed L eps K c theta heps s) := by
  intro j hj
  rw [normalized_outside L eps K c theta heps s w r _]
  · exact hw j hj
  · intro h; have h' := congrArg Fin.val h; change j.val = 15 at h'; omega
  · intro h; have h' := congrArg Fin.val h; change j.val = 16 at h'; omega

theorem normalized_flags {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (ReturnNetwork.network L eps K c theta heps) t)
    (w : Vec p) (r : ℝ) (j : Fin 2) :
    (w + r⁻¹ • ReturnObservation.observed L eps K c theta heps s) (ReturnOrdinary.flag L j) =
      w (ReturnOrdinary.flag L j) := by
  apply normalized_outside
  · intro h; have h' := congrArg Fin.val h
    change 24 + (nl L).base.states + (ReturnSource.phase j).val = 15 at h'
    omega
  · intro h; have h' := congrArg Fin.val h
    change 24 + (nl L).base.states + (ReturnSource.phase j).val = 16 at h'
    omega

theorem raw_output {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ a : ℝ, ∃ z : Vec p, ScaleBounds.Invariant p (bound L (23/100) : ℝ) a ∧
      1/2 ≤ a ∧ a ≤ (p : ℝ) ∧ WaitClock.Box z ∧ Initialization.Ready (nl L).base z ∧
      z (reg L 0) = 1 ∧ ReturnCommit.Stopped L z ∧
      (∀ j : Fin 2, z (ReturnOrdinary.flag L j) = if j = 0 then 1 else 0) ∧
      result L eps (gain L (23/100) eps) c (23/100) heps
        (ReturnReadEntry.terminal L eps (gain L (23/100) eps) c heps seed bits) = a • pair z ∧
      (∀ i : Fin p, i ≠ reg L 15 → i ≠ reg L 16 → z i = ReturnReadEntry.logical L c n i) := by
  obtain ⟨r,hri,hr,hhi,he,hw,hs,hf⟩ := ReturnReadEntry.raw_read L eps c heps hc hn seed bits
  let s := ReturnReadEntry.terminal L eps (gain L (23/100) eps) c heps seed bits
  let w := ReturnReadEntry.logical L c n
  let z := w + r⁻¹ • ReturnObservation.observed L eps (gain L (23/100) eps) c (23/100) heps s
  have hzero := ReturnObservation.old_observations_zero L (SeedEntry.endpoint L.base c n) (SeedCounter.rounds p 0+1)
  have hb : WaitClock.Box z := normalized_box L eps (gain L (23/100) eps) c (23/100) heps s w hw.box hzero.1 hzero.2 hr
    (ReturnRange.observed_range L eps c heps hc hn seed bits)
  have hh : z (reg L 0) = 1 := by simp [z,ReturnAnchor.observations_carrier_zero,hw.carrier,w]
  have ha := ReturnPhysical.reader_invariant L (23/100) eps heps z hb hh hri
  have ha2 := ReturnReadEntry.reader_commit L (23/100) eps heps z hb hri
  have hint := ReturnWaitBudget.interval L (23/100) ha ha2
  refine ⟨_,z,ha,hint.1,hint.2,hb,normalized_ready L eps _ c (23/100) heps s w hw.ready r,hh,
    normalized_stopped L eps _ c (23/100) heps s w hs r,?_,?_,?_⟩
  · intro j
    exact (normalized_flags L eps _ c (23/100) heps s w r j).trans (hf j)
  · exact result_exact L eps _ c (23/100) heps (gain_pos L (23/100) eps heps) s w hw.ready (by linarith) he
  · exact normalized_outside L eps _ c (23/100) heps s w r

theorem physical_anchor_lower {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    1/(8*(p : ℝ)^3*(ReturnAnchor.prefixLength p n : ℝ)^2) ≤
      result L eps (gain L (23/100) eps) c (23/100) heps
        (ReturnReadEntry.terminal L eps (gain L (23/100) eps) c heps seed bits) (Sum.inl (reg L 16)) := by
  obtain ⟨a,z,_,ha,_,_,_,hh,_,_,he,_⟩ := raw_output L eps c heps hc hn seed bits
  have hb := (ReturnAnchor.postLN_relative L eps c heps hc hn seed bits).2
  have hm := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1/(4*(p : ℝ)^3*(ReturnAnchor.prefixLength p n : ℝ)^2))
  have h0 : result L eps (gain L (23/100) eps) c (23/100) heps
      (ReturnReadEntry.terminal L eps (gain L (23/100) eps) c heps seed bits) (Sum.inl (reg L 0)) = a := by
    rw [he]; change a*z (reg L 0) = a; rw [hh,mul_one]
  rw [h0] at hb
  calc
    _ = (1/(4*(p : ℝ)^3*(ReturnAnchor.prefixLength p n : ℝ)^2))*(1/2) := by ring
    _ ≤ _ := hm.trans hb

end Coconut.ReturnOutput
