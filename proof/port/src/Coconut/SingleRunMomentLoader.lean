import Mathlib.Data.Nat.Bits
import Coconut.CaptureQuery
import Coconut.GeneratedLoaderMomentRecords
import Coconut.OffGridReferenceCapture
import Coconut.RepeatCallerHandoff
import Coconut.F4RealRatioLoop
import Coconut.CaptureAnchorPrecision

/-! # Reached capture and RETURN states of the NoPE moment loader

The Seed trajectory supplies an exact first capture for two or more symbols.
Its singleton short branch has zero CAPTURE control at every pass. On the
merged trajectory the F.4 register program consumes the first RETURN data.
The next two physical passes execute DISPATCH and ISSUE with the original
zero request. Writing the arithmetic result back and issuing a positive
request on that trajectory remain open.
-/

namespace Coconut.SingleRunMomentLoader

open ReferenceRawMoments
open BigOperators

private abbrev reader {p : ℕ} (L : SeedSlots.Layout p) := (SeedSlots.nl L).base.reader

/-- The ratio in the physical output of the actual capture block at pass `k`. -/
noncomputable def capturedValue {p n : ℕ} (L : SeedSlots.Layout p) (eps K c θ : ℚ)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) : ℝ :=
  let source := SeedHistory.state L eps K c θ heps seed (BootSampleInput.prompt bits) k
  let y := CaptureObservation.result L eps K c θ heps source
  y (EosRead.pos (reader L) 15) / ((n : ℝ) * y (EosRead.pos (reader L) 16))

private theorem referenceMoment_range {p n : ℕ} (L : BosRead.Layout p) (hn : 0 < n)
    {eps K : ℚ} (heps : 0 < eps) (hK : 0 < K)
    (bits : Fin n → Bool) {q : ℝ} (hq : q ≤ 0) :
    OffGridReferenceCapture.referenceMoment p eps K bits q ∈ Set.Icc 0 (1/2) := by
  have hp : 0 < p := by have := L.room; omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [OffGridReferenceCapture.referenceMoment_eq_sum hp heps hK]
  have hw := ReferenceMomentWeights.weight_interval (p := p) (n := n) heps hK
  have hterm (i : Fin n) :
      ReferenceMomentWeights.momentWeights p eps K n i * MomentReconstruction.bitValue bits i *
        Real.exp (q * BosBounds.positionKey p eps K (i.val+1)) ∈ Set.Icc 0 (1/2) := by
    have hw0 : 0 ≤ ReferenceMomentWeights.momentWeights p eps K n i := (by norm_num : (0 : ℝ) ≤ 1/3).trans (hw i).1
    have hkey : 0 ≤ BosBounds.positionKey p eps K (i.val+1) := by
      unfold BosBounds.positionKey
      exact div_nonneg (mul_nonneg (BosBounds.kappa_pos heps hK _).le
        (BosBounds.fingerprint_nonneg _)) (by positivity)
    have hex : Real.exp (q * BosBounds.positionKey p eps K (i.val+1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hq hkey)
    cases hi : bits i with
    | false => simp [MomentReconstruction.bitValue, hi]
    | true =>
        simp only [MomentReconstruction.bitValue, hi, ite_true, mul_one]
        exact ⟨mul_nonneg hw0 (Real.exp_pos _).le,
          (mul_le_of_le_one_right hw0 hex).trans (hw i).2⟩
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hterm i).1) hn'.le,
    (div_le_iff₀ hn').2 ?_⟩
  calc
    _ ≤ ∑ _ : Fin n, (1/2 : ℝ) := Finset.sum_le_sum fun i _ => (hterm i).2
    _ = _ := by simp [mul_comm]

/-- The actual capture output at a zero-query state supplies both the
reference ratio and the bounded value consumed by the logical loader. -/
theorem zeroCapture_spec {p n : ℕ} (L : SeedSlots.Layout p) (hn : 0 < n)
    (eps K c θ : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ)
    (hcontrol : 0 < captureInput L eps K c θ heps seed bits k (EosRead.pos (reader L) 9))
    (hzero : captureInput L eps K c θ heps seed bits k (EosRead.pos (reader L) 8) = 0)
    (hclearA : captureInput L eps K c θ heps seed bits k (EosRead.pos (reader L) 15) = 0)
    (hclearB : captureInput L eps K c θ heps seed bits k (EosRead.pos (reader L) 16) = 0) :
    let source := SeedHistory.state L eps K c θ heps seed (BootSampleInput.prompt bits) k
    let y := CaptureObservation.result L eps K c θ heps source
    0 < (captureReadouts L eps K c θ heps seed bits k).2 ∧
    0 < y (EosRead.pos (reader L) 16) ∧
    capturedValue L eps K c θ heps seed bits k =
      readoutMoment L eps K c θ heps seed bits k ∧
    capturedValue L eps K c θ heps seed bits k = SourcedReferenceLoader.idealReadout p eps K bits 0 ∧
    capturedValue L eps K c θ heps seed bits k ∈ Set.Icc 0 (1/2) := by
  have hquery : captureInput L eps K c θ heps seed bits k (EosRead.pos (reader L) 8) =
      idealQuery n 0 := by simpa [idealQuery] using hzero
  obtain ⟨hB, _, hm⟩ := observations_eq_moment L eps K c θ heps seed bits hn hK k 0 hcontrol hquery
  obtain ⟨houtB, hval⟩ := result_eq_moment L eps K c θ heps seed bits hn hK k 0
    hcontrol hquery hclearA hclearB
  have heq : capturedValue L eps K c θ heps seed bits k =
      readoutMoment L eps K c θ heps seed bits k := hval.trans hm.symm
  have hideal := SourcedReferenceLoader.idealReadout_eq_capture hn L eps K c θ heps hK seed bits
    k 0 hcontrol hquery
  refine ⟨hB, houtB, heq, heq.trans hideal, ?_⟩
  rw [heq, (OffGridReferenceCapture.readoutMoment_eq_referenceMoment L eps K c θ heps hK
    seed bits k hcontrol).2]
  exact referenceMoment_range (reader L).base hn heps hK bits (le_of_eq hzero)

/-- The fixed raw Seed prefix reaches the first zero capture and its
physical block output returns the zeroth ideal moment as a ratio. -/
theorem firstCapture_spec {p n : ℕ} (L : SeedSlots.Layout p)
    (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let k := CaptureHistory.steps p
    let u := captureInput L eps K c (23/100) heps seed bits k
    let source := SeedHistory.state L eps K c (23/100) heps seed (BootSampleInput.prompt bits) k
    let y := CaptureObservation.result L eps K c (23/100) heps source
    0 < u (EosRead.pos (reader L) 9) ∧ u (EosRead.pos (reader L) 8) = 0 ∧
    0 < (captureReadouts L eps K c (23/100) heps seed bits k).2 ∧ 0 < y (EosRead.pos (reader L) 16) ∧
    capturedValue L eps K c (23/100) heps seed bits k =
      readoutMoment L eps K c (23/100) heps seed bits k ∧
    capturedValue L eps K c (23/100) heps seed bits k = SourcedReferenceLoader.idealReadout p eps K bits 0 ∧
    capturedValue L eps K c (23/100) heps seed bits k ∈ Set.Icc 0 (1/2) := by
  dsimp only
  have hcontrol : 0 < captureInput L eps K c (23/100) heps seed bits (CaptureHistory.steps p)
      (EosRead.pos (reader L) 9) := by
    rw [captureInput, ← SeedHistory.current]
    exact CaptureHistory.control_positive L eps K c heps hK hc hn seed bits
  have hzero := CaptureQuery.stream_query_zero L eps K c heps hK hc hn seed bits
  obtain ⟨a,r,ha,hr,hinit,hentry,hrest⟩ := CaptureEntry.raw_entry L eps K c heps hK hc hn seed bits
  change CaptureScale.readInput L eps K c (23/100) heps
    (CaptureHistory.terminal L eps K c heps seed bits) = _ at hentry
  have he := (CaptureHistory.read_as_state L eps K c heps seed bits).symm.trans hentry
  let v := WaitFeedback.run (SeedSlots.sl L) (ReadyReset.reset (SeedSlots.rl L)
    (SeedEntry.endpoint L c n)) (SeedCounter.rounds p 0+1)
  have hclear := CaptureObservation.old_observations_zero L (SeedEntry.endpoint L c n)
    (SeedCounter.rounds p 0+1)
  have hA : captureInput L eps K c (23/100) heps seed bits (CaptureHistory.steps p)
      (EosRead.pos (reader L) 15) = 0 := by
    rw [captureInput, ← SeedHistory.current, he]
    change r * v (SeedSlots.reg L 15) = 0
    exact mul_eq_zero_of_right r hclear.1
  have hB : captureInput L eps K c (23/100) heps seed bits (CaptureHistory.steps p)
      (EosRead.pos (reader L) 16) = 0 := by
    rw [captureInput, ← SeedHistory.current, he]
    change r * v (SeedSlots.reg L 16) = 0
    exact mul_eq_zero_of_right r hclear.2
  exact ⟨hcontrol, hzero, zeroCapture_spec L (by omega) eps K c (23/100) heps hK seed bits _
    hcontrol hzero hA hB⟩

/-- Unlike the long-prefix capture, the raw singleton reaches the short
branch after its first two feedback passes, for either input bit. -/
theorem singletonRaw_shortBranch {p : ℕ} (L : SeedSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (bits : Fin 1 → Bool) :
    let s := SeedHistory.state L eps K c (23/100) heps seed (BootSampleInput.prompt bits) 2
    ∃ b : ℝ, 0 < b ∧ s.hidden (.inl (SeedSlots.pc L 10)) = b ∧
      s.hidden (.inl (SeedSlots.pc L 9)) = 0 ∧
      s.hidden (.inl (SampleSlots.bit (SeedSlots.sl L))) = b := by
  obtain ⟨b,hb,hs⟩ := SeedInput.raw_successor L eps K c heps hK hc seed
    (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)
  obtain ⟨_,_,_,hFull,hBit,hu⟩ := SampleHandoff.entry_conditions (SeedSlots.sl L) c 2
  obtain ⟨_,_,hControl,hFinalBit⟩ := SampleFeedback.first_two_source (SeedSlots.sl L) _
    (by decide : 1 ≤ 2) (SampleProtected.control_of_full _ _ _ hFull) hBit hu
  let z := PrepareSample.second (SeedSlots.pl L) c 2
  have h10 : z (SeedSlots.pc L 10) = 1 := hControl 3
  have h9 : z (SeedSlots.pc L 9) = 0 := hControl 2
  have hbit : z (SampleSlots.bit (SeedSlots.sl L)) = 1 := hFinalBit
  dsimp only
  rw [show (SeedHistory.state L eps K c (23/100) heps seed (BootSampleInput.prompt bits) 2).hidden =
    b • pair z from hs]
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · change b * z _ = b
    rw [h10,mul_one]
  · change b * z _ = 0
    rw [h9,mul_zero]
  · change b * z _ = b
    rw [hbit,mul_one]

section SingletonShortBranch

set_option maxHeartbeats 1000000

private theorem singletonShortState {p : ℕ} (L : SeedSlots.Layout p) (c : ℚ)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) :
    PrepareData.State (SeedSlots.pl L) 10 (PrepareSample.second (SeedSlots.pl L) c 2) := by
  let Lp := SeedSlots.pl L
  let Ls := SeedSlots.sl L
  let v := PrepareSample.first Lp c 2
  have hv : PrepareData.State Lp 8 v := PrepareSample.first_state _ _ _ hc
  obtain ⟨_,_,_,hFull,hBit,hu⟩ := SampleHandoff.entry_conditions Ls c 2
  have hs := (SampleFeedback.first_two_full_control Ls _ (by decide : 1 ≤ 2) hFull hBit hu).2
  have hpc : v (SampleSlots.pc Ls 0) = 0 :=
    SampleProtected.control_of_full _ _ _ (PrepareSample.first_control Lp c 2) 0
  have he := SampleFlow.nonentry_values Ls (23/100) v hpc (hv.box _) hv.bit
  exact PrepareSample.step_state Lp (23/100) v hv.box hv.idle hv.initialized hv.carrier 3 hs
    (he.1.symm ▸ hv.box _) (he.2.symm ▸ hv.bit)

private theorem shortControlStationary {p t : ℕ} (L : SeedSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c (23/100) heps) t)
    (hist : SeedNetwork.EqualHeads L eps K c (23/100) heps s.caches)
    (v : Vec p) (hv : PrepareData.State (SeedSlots.pl L) 10 v) {a : ℝ} (ha : 0 < a)
    (hs : s.hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧ (Prefill.continueRun _ s 1).hidden = b • pair v := by
  let P := SeedSlots.pl L
  let S := SeedSlots.sl L
  have hc (i : Fin 15) (h : i ≠ 10) : v (SeedSlots.pc L i) = 0 :=
    (PrepareData.control_pc P v 10 hv.control i).trans (if_neg h)
  have hready : v (ReadySlots.ready (SeedSlots.rl L)) = 0 := by
    rw [← PrepareCompile.pc_ready P]; exact hc 7 (by decide)
  have hboot : v (BootSampleSlots.boot S) = 0 := by
    rw [← PrepareCompile.pc_boot P]; exact hc 0 (by decide)
  have hQuiet := PrepareInput.quiet_control P v 10 hv.control (by decide)
  obtain ⟨b, hb, hpass⟩ := SeedNetwork.pass_old L eps K c (23/100) heps hK _ hist v hv.initialized
    hv.idle hv.box hv.carrier hready hQuiet (hc 13 (by decide)) (hc 14 (by decide)) ha
  have h0 : v (SampleSlots.pc S 0) = 0 := by rw [← PrepareCompile.pc_length P]; exact hc _ (by decide)
  have h1 : v (SampleSlots.pc S 1) = 0 := by rw [← PrepareCompile.pc_sample P]; exact hc _ (by decide)
  rw [BootSampleCommit.step_sample _ _ _ hboot,
    BootSampleFlow.sample_stationary _ _ _ hv.idle h0 h1 (hv.box _) hv.bit hv.clean] at hpass
  refine ⟨b, hb, ?_⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass _ s.caches s.hidden).1 = _
  rw [hs]
  exact hpass

/-- On a one-bit prompt the second SAMPLE pass selects the short branch at PC10.
Every subsequent feedback pass preserves its logical vector at a positive scale. -/
theorem singletonRaw_staysAtShortBranch {p : ℕ} (L : SeedSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (bits : Fin 1 → Bool) (k : ℕ) :
    ∃ b : ℝ, 0 < b ∧
      (SeedHistory.state L eps K c (23/100) heps seed (BootSampleInput.prompt bits) (2+k)).hidden =
        b • pair (PrepareSample.second (SeedSlots.pl L) c 2) := by
  induction k with
  | zero =>
    exact SeedInput.raw_successor L eps K c heps hK hc seed (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)
  | succ k ih =>
    obtain ⟨a,ha,hs⟩ := ih
    exact shortControlStationary L eps K c heps hK _
      (SeedNetwork.continue_heads L eps K c (23/100) heps seed _ (2+k)) _ (singletonShortState L c hc) ha hs

private theorem singletonCaptureControlOfIdle {p : ℕ} (L : SeedSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (bits : Fin 1 → Bool) (k : ℕ)
    (v : Vec p) (hv : Initialization.Ready (SeedSlots.nl L).base v)
    (hz : v (SeedSlots.reg L 9) = 0) {a : ℝ} (ha : 0 < a)
    (hs : (SeedHistory.state L eps K c (23/100) heps seed (BootSampleInput.prompt bits) k).hidden =
      a • pair v) :
    ReferenceRawMoments.captureInput L eps K c (23/100) heps seed bits k
      (EosRead.pos (SeedSlots.nl L).base.reader 9) = 0 := by
  have hist := SeedNetwork.continue_heads L eps K c (23/100) heps seed
    (fun j => BosProtocol.embed (SeedSlots.nl L).base.reader.base (BootSampleInput.prompt bits j)) k
  have hr : BosRead.raw (SeedSlots.nl L).base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]; exact ReadoutFeedback.ready_raw _ _ (Initialization.ready_smul _ _ _ hv)
  let st := SeedHistory.state L eps K c (23/100) heps seed (BootSampleInput.prompt bits) k
  have hEq : st.caches.1 1 = st.caches.1 0 := hist.1
  unfold ReferenceRawMoments.captureInput
  rw [← SeedHistory.current, CaptureScale.readInput, hs, BosProtocol.inactive_paired (r := 2) _ _ _ heps hK st.caches.1 ha v hEq hr]
  change _ * v (SeedSlots.reg L 9) = 0
  rw [hz,mul_zero]
/-- The actual input of the second reader has zero CAPTURE control at every
feedback pass of this fixed Seed network on either one-bit input. -/
theorem singletonRaw_captureControl_zero {p : ℕ} (L : SeedSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (bits : Fin 1 → Bool) (k : ℕ) :
    ReferenceRawMoments.captureInput L eps K c (23/100) heps seed bits k
      (EosRead.pos (SeedSlots.nl L).base.reader 9) = 0 := by
  cases k with
  | zero =>
    obtain ⟨a, ha, hs⟩ := SeedInput.prefill_profile L eps K c (23/100) heps hK hc seed
      (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)
    obtain ⟨hi,hr,_,_,_,_⟩ := SampleHandoff.entry_conditions (SeedSlots.sl L) c 2
    exact singletonCaptureControlOfIdle L eps K c heps hK seed bits 0 _ hr (hi 9 (by decide)) ha hs
  | succ k =>
    cases k with
    | zero =>
      obtain ⟨a,ha,hs⟩ := SeedInput.raw_sample_entry L eps K c heps hK hc seed
        (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)
      have hv := PrepareSample.first_state (SeedSlots.pl L) c 2 hc
      exact singletonCaptureControlOfIdle L eps K c heps hK seed bits 1 _ hv.initialized (hv.idle 9 (by decide)) ha hs
    | succ k =>
      obtain ⟨a,ha,hs⟩ := singletonRaw_staysAtShortBranch L eps K c heps hK hc seed bits k
      have hv := singletonShortState L c hc
      rw [show k+1+1 = 2+k by omega]
      exact singletonCaptureControlOfIdle L eps K c heps hK seed bits (2+k) _ hv.initialized (hv.idle 9 (by decide)) ha hs

/-- No selection of a pass and returned value can supply this loader contract
on the fixed singleton trajectory, since its CAPTURE control is always zero. -/
theorem singletonRaw_noReturnBounds {p : ℕ} (L : SeedSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (bits : Fin 1 → Bool) (pass : Fin 1 → ℕ) (returned : Fin 1 → ℝ) :
    ¬ SourcedReferenceLoader.ReturnBounds L eps K c (23/100) heps seed bits pass returned := by
  intro h
  have hp := h.captureControl 0
  rw [singletonRaw_captureControl_zero L eps K c heps hK hc seed bits (pass 0)] at hp
  exact lt_irrefl _ hp

end SingletonShortBranch

private theorem mergedNumerator_eq {p n : ℕ} (L : ReturnSlots.Layout p) (eps c : ℚ)
    (q : Fin 15) (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let K := DispatchMergeBudget.gain L (23/100) eps q
    let x := DispatchMergeHistory.inputs L eps K c (23/100) q heps seed (BootSampleInput.prompt bits)
    let k := DispatchMergeReadEntry.steps p
    let R := (ReturnSlots.nl L).base.reader
    SoftmaxBoost.numerator (EosProtocol.baseScores R x (n+2+k)) (EosProtocol.valueA R x (n+2+k)) =
      SeedPartition.rawNumerator (p := p) eps K 0 (BootSampleInput.prompt bits) := by
  let K := DispatchMergeBudget.gain L (23/100) eps q
  let x := DispatchMergeHistory.inputs L eps K c (23/100) q heps seed (BootSampleInput.prompt bits)
  let k := DispatchMergeReadEntry.steps p
  let R := (ReturnSlots.nl L).base.reader
  have hK := DispatchMergeBudget.gain_pos L (23/100) eps q heps
  have hgen (j : Fin (k+1)) : EosProtocol.valueA R x (n+2+k) (j.natAdd (n+2)) = 0 := by
    unfold EosProtocol.valueA
    have hv : x (j.natAdd (n+2)).val (EosRead.pos R 3) = 0 :=
      DispatchMergeHistory.generated_coordinate L eps K c (23/100) q heps hK seed
        (BootSampleInput.prompt bits) _ (by change n+1+1 ≤ n+2+j.val; omega) 3 (by decide)
    rw [hv, zero_div]
  change SoftmaxBoost.numerator (EosProtocol.baseScores R x (n+2+k))
    (EosProtocol.valueA R x (n+2+k)) = _
  rw [DispatchMergeQuery.scores_zero L eps c q heps hc hn seed bits]
  unfold SoftmaxBoost.numerator
  simp only [Real.exp_zero, one_mul]
  erw [Fin.sum_univ_add (a := n+2) (b := k+1) (EosProtocol.valueA R x (n+2+k))]
  simp only [hgen, Finset.sum_const_zero, add_zero, SeedPartition.rawNumerator, zero_mul,
    Real.exp_zero, one_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold EosProtocol.valueA
  simp only [Fin.val_castAdd]
  have hv : x j.val (EosRead.pos R 3) =
      if BootSampleInput.prompt bits j = .bit1 then BosBounds.kappa p eps K j.val else 0 :=
    DispatchMergeMarkers.raw_bit L eps K c (23/100) q heps hK seed _
      (BootSampleInput.prompt_bos bits) j
  rw [hv]
  split_ifs <;> first | rfl | simp

/-- The physical merged capture yields the reference moment at query zero. -/
theorem mergedCaptureRatio_eq {p n : ℕ} (L : ReturnSlots.Layout p) (eps c : ℚ)
    (q : Fin 15) (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let K := DispatchMergeBudget.gain L (23/100) eps q
    let s := DispatchMergeReadEntry.terminal L eps K c q heps seed bits
    let y := DispatchMergeNetwork.result L eps K c (23/100) q heps s
    y (.inl (DispatchMergeMarkers.reg L 15)) / ((n : ℝ) * y (.inl (DispatchMergeMarkers.reg L 16))) =
      OffGridReferenceCapture.referenceMoment p eps K bits 0 := by
  let K := DispatchMergeBudget.gain L (23/100) eps q
  let R := (ReturnSlots.nl L).base.reader
  let k := DispatchMergeReadEntry.steps p
  let s := DispatchMergeReadEntry.terminal L eps K c q heps seed bits
  let x := DispatchMergeHistory.inputs L eps K c (23/100) q heps seed (BootSampleInput.prompt bits)
  let e := DispatchMergeMarkers.eosIndex (Fin.last (n+1)) k
  have hK := DispatchMergeBudget.gain_pos L (23/100) eps q heps
  obtain ⟨r, _, _, hinput, hready⟩ := DispatchMergeQuery.raw_profile L eps c q heps hc hn seed bits
  obtain ⟨d, hd, hout, _⟩ := DispatchMergeObservation.result_pair L eps K c (23/100) q heps hK
    s _ hready.ready r hinput
  let o := DispatchMergeObservation.observed L eps K c (23/100) q heps s
  have hof := DispatchMergeQuery.observed_formula L eps K c q heps hK seed bits
  have hofA : o (DispatchMergeMarkers.reg L 15) = EosProtocol.observationA R x (n+2+k) e := by
    change (DispatchMergeObservation.observed L eps K c (23/100) q heps s)
      (DispatchMergeMarkers.reg L 15) = _
    rw [hof]
    simp [EosProtocol.observationVector, BosRead.unit, DispatchMergeMarkers.reg, SeedSlots.reg,
      SampleSlots.reg, Initialization.slot, EosRead.slot, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    rfl
  have hofB : o (DispatchMergeMarkers.reg L 16) = EosProtocol.observationB R x (n+2+k) e := by
    change (DispatchMergeObservation.observed L eps K c (23/100) q heps s)
      (DispatchMergeMarkers.reg L 16) = _
    rw [hof]
    simp [EosProtocol.observationVector, BosRead.unit, DispatchMergeMarkers.reg, SeedSlots.reg,
      SampleSlots.reg, Initialization.slot, EosRead.slot, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    rfl
  have hC : 0 < x (n+2+k) (EosRead.pos R 9) := by
    change 0 < DispatchMergeHistory.inputs L eps K c (23/100) q heps seed
      (BootSampleInput.prompt bits) (n+2+k) (EosRead.pos R 9)
    rw [← DispatchMergeHistory.current]
    exact lt_of_lt_of_le (by norm_num)
      (DispatchMergeQuery.control_lower L eps c q heps hc hn seed bits)
  have he : 0 < x e.val (EosRead.pos R 4) := by
    change 0 < DispatchMergeHistory.inputs L eps K c (23/100) q heps seed
      (BootSampleInput.prompt bits) e.val (EosRead.pos R 4)
    rw [DispatchMergeQuery.eos_value L eps K c (23/100) q heps hK seed bits k]
    exact BosBounds.kappa_pos heps hK _
  dsimp only
  rw [hout]
  change d * (r * _ + o (DispatchMergeMarkers.reg L 15)) /
    ((n : ℝ) * (d * (r * _ + o (DispatchMergeMarkers.reg L 16)))) = _
  unfold DispatchMergeReadEntry.logical
  simp only [(DispatchMergeObservation.old_observations_zero L (SeedEntry.endpoint L.base c n)
    (SeedCounter.rounds p 0+1)).1,
    (DispatchMergeObservation.old_observations_zero L (SeedEntry.endpoint L.base c n)
      (SeedCounter.rounds p 0+1)).2, mul_zero, zero_add, hofA, hofB]
  rw [mul_left_comm (n : ℝ) d,
    mul_div_mul_left _ _ hd.ne', mul_comm (n : ℝ) (EosProtocol.observationB R x (n+2+k) e), ← div_div, EosProtocol.observations_ratio R x (n+2+k) e hC he,
    mergedNumerator_eq L eps c q heps hc hn seed bits,
    DispatchMergeReadout.anchor L eps K c (23/100) q heps hK seed _
      (BootSampleInput.prompt_bos bits) k]
  unfold OffGridReferenceCapture.referenceMoment
  rw [div_div, mul_comm (BosBounds.kappa p eps K 0 / (p : ℝ))]

/-- Most-significant digit first, as read by the three framed F.4 inputs. -/
def naturalFrameDigits (n : ℕ) : List Bool := n.bits.reverse

private theorem naturalFrameDigits_value (n : ℕ) :
    F4ReciprocalBitStream.valueLE (naturalFrameDigits n).reverse = n := by
  simp only [naturalFrameDigits, List.reverse_reverse]
  induction n using Nat.binaryRec' with
  | zero => simp [F4ReciprocalBitStream.valueLE]
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h, F4ReciprocalBitStream.valueLE, ih]
    cases b <;> simp [Nat.bit]
    omega

set_option maxHeartbeats 800000 in
/-- Feed the two saved observations from the actual first raw RETURN directly
into the real-register F.4 loop, with the exact natural number frames. -/
theorem firstReturn_realLoop_spec {p n : ℕ} (L : ReturnSlots.Layout p)
    (slots : F4SquareProductGates.RoundLayout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) (t : ℕ) :
    let q := RepeatCallerExecution.resume
    let K := DispatchMergeBudget.gain L (23/100) eps q
    let ret := DispatchMergeReturnResult.after L eps K c q heps seed bits 2
    let y := DispatchMergeNetwork.result L eps K c (23/100) q heps
      (DispatchMergeReadEntry.terminal L eps K c q heps seed bits)
    let anchor := CaptureAnchorPrecision.anchorBits p (DispatchMergeAnchor.prefixLength p n)
    ∃ (a : ℝ) (v result : Vec p), 0 < a ∧ ret.hidden = a • pair v ∧
      v (DivisionConsumer.h L) = 1 ∧
      v (DivisionConsumer.obsA L) =
        y (.inl (DispatchMergeMarkers.reg L 15)) / y (.inl (DivisionConsumer.h L)) ∧
      v (DivisionConsumer.obsB L) =
        y (.inl (DispatchMergeMarkers.reg L 16)) / y (.inl (DivisionConsumer.h L)) ∧
      F4RealRatioLoop.run L slots (naturalFrameDigits n) (naturalFrameDigits anchor)
        (naturalFrameDigits t) ⟨[], [], []⟩ v = some result ∧
      result (slots 1) = v (DivisionConsumer.obsA L) ∧
      result (slots 2) = v (DivisionConsumer.obsB L) ∧
      result (slots 4) ∈ Set.Icc (0 : ℝ) 1 ∧
      |result (slots 4) - OffGridReferenceCapture.referenceMoment p eps K bits 0| <
        DecodePrecisionSchedule.precision t := by
  let q := RepeatCallerExecution.resume
  let K := DispatchMergeBudget.gain L (23/100) eps q
  let s := DispatchMergeReadEntry.terminal L eps K c q heps seed bits
  let y := DispatchMergeNetwork.result L eps K c (23/100) q heps s
  let I := DispatchMergeAnchor.prefixLength p n
  let b := CaptureAnchorPrecision.anchorBits p I
  have hp : 0 < p := by have := (ReturnSlots.nl L).base.room; omega
  have hI : 0 < I := by dsimp [I, DispatchMergeAnchor.prefixLength]; omega
  obtain ⟨a, v, ha, _, _, _, hv, hvBox, _, hcarrier, _⟩ :=
    DispatchMergeDispatchEntry.raw_domain L eps c q heps hc hn seed bits
  have hpos : 0 < a := ha.1
  have hh : v (DivisionConsumer.h L) = 1 := hcarrier
  have saved := RepeatCallerHandoff.raw_return_provenance L eps c q heps hc hn seed bits
  dsimp only at saved
  rw [RepeatCallerHandoff.coordinate_ratio _ _ _ hpos hcarrier _ hv,
    RepeatCallerHandoff.coordinate_ratio _ _ _ hpos hcarrier _ hv] at saved
  have hA : v (DivisionConsumer.obsA L) =
      y (.inl (DispatchMergeMarkers.reg L 15)) / y (.inl (DispatchMergeMarkers.reg L 0)) := saved.1
  have hB : v (DivisionConsumer.obsB L) =
      y (.inl (DispatchMergeMarkers.reg L 16)) / y (.inl (DispatchMergeMarkers.reg L 0)) := saved.2
  have hnonneg : 0 ≤ y (.inl (DispatchMergeMarkers.reg L 15)) / y (.inl (DispatchMergeMarkers.reg L 0)) :=
    RepeatCallerHandoff.raw_read_nonneg L eps c q heps hc hn seed bits
  have har : v (DivisionConsumer.obsA L) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hnonneg.trans_eq hA.symm, (hvBox _).2⟩
  have hyAnchor : 1/(48*(p : ℝ)^3*(I : ℝ)^2) ≤
      y (.inl (DispatchMergeMarkers.reg L 16)) / y (.inl (DispatchMergeMarkers.reg L 0)) :=
    DispatchMergeAnchor.paper_lower L eps c q heps hc hn seed bits
  have hanchor := hyAnchor.trans_eq hB.symm
  have hbase : F4ClippedRatio.dyadic b ≤ v (DivisionConsumer.obsB L) := by
    have h := CaptureAnchorPrecision.dyadic_le_capture hp hI (le_refl I) hanchor
    simpa only [F4ClippedRatio.dyadic, zpow_neg, zpow_natCast, one_div] using h
  have hbr : v (DivisionConsumer.obsB L) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (by dsimp [F4ClippedRatio.dyadic]; positivity) hbase, (hvBox _).2⟩
  have hcar : y (.inl (DispatchMergeMarkers.reg L 0)) ≠ 0 :=
    (DispatchMergeAnchor.postLN_relative L eps c q heps hc hn seed bits).1.ne'
  have hmoment : v (DivisionConsumer.obsA L) / ((n : ℝ) * v (DivisionConsumer.obsB L)) =
      OffGridReferenceCapture.referenceMoment p eps K bits 0 := by
    rw [hA, hB]
    rw [← mul_div_assoc, div_div_div_cancel_right₀ hcar]
    exact mergedCaptureRatio_eq L eps c q heps hc hn seed bits
  have htar : v (DivisionConsumer.obsA L) / ((n : ℝ) * v (DivisionConsumer.obsB L)) ∈
      Set.Icc (0 : ℝ) (1/2) := by
    rw [hmoment]
    exact referenceMoment_range (ReturnSlots.nl L).base.reader.base (by omega) heps
      (DispatchMergeBudget.gain_pos L (23/100) eps q heps) bits le_rfl
  have hs := F4RealRatioLoop.run_spec L slots (naturalFrameDigits n) (naturalFrameDigits b)
    (naturalFrameDigits t) ⟨[], [], []⟩ v
  simp only [naturalFrameDigits_value] at hs
  obtain ⟨out, hout, _, houtA, houtB, _, hbox, _, herr⟩ :=
    hs (by omega) hh har hbr hbase htar
  rw [hmoment] at herr
  refine ⟨a, v, out, hpos, hv, hh, hA, hB, hout, houtA, houtB, hbox, ?_⟩
  simpa only [F4ClippedRatio.dyadic, DecodePrecisionSchedule.precision,
    zpow_neg, zpow_natCast, one_div] using herr

/-- The raw RETURN resumes the fixed repeat-zero caller; the following ISSUE
uses its actual post-DISPATCH hidden and cache. -/
theorem firstReturn_repeatPath {p n : ℕ} (L : ReturnSlots.Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let q := RepeatCallerExecution.resume
    let K := DispatchMergeBudget.gain L (23/100) eps q
    let net := DispatchMergeNetwork.network L eps K c (23/100) q heps
    let ret := DispatchMergeReturnResult.after L eps K c q heps seed bits 2
    let s₁ := Prefill.continueRun net ret 1
    let s₂ := Prefill.continueRun net s₁ 1
    ∃ (a b d : ℝ) (v w z : Vec p), 0 < a ∧ 0 < b ∧ 0 < d ∧
      ret.hidden = a • pair v ∧ s₁.hidden = b • pair w ∧ s₂.hidden = d • pair z ∧
      v (PrepareSlots.pc (ReturnSlots.pl L) 4) = 1 ∧
      PrepareData.State (ReturnSlots.pl L) 9 w ∧ PrepareData.State (ReturnSlots.pl L) 5 z ∧
      z = RepeatCaller.nextInstruction (ReturnSlots.pl L) .repeatZero w ∧
      z (NoPELayout.dreq (ReturnSlots.nl L)) = v (NoPELayout.dreq (ReturnSlots.nl L)) := by
  intro q K net ret s₁ s₂
  obtain ⟨a,v,ha,_,_,_,e₀,_,_,_,_,_,_,_,_,hp,_,hreq₀,_⟩ :=
    DispatchMergeDispatchEntry.raw_domain L eps c q heps hc hn seed bits
  obtain ⟨b,d,w,z,hb,_,hd,_,_,_,e₁,e₂,hw,_,he,hz,hreq₂,_,_,_⟩ :=
    RepeatCallerExecution.raw_reissue L eps c heps hc hn seed bits
  exact ⟨a,b,d,v,w,z,ha.1,hb.1,hd.1,e₀,e₁,e₂,hp,hw,hz,he,hreq₂.trans hreq₀.symm⟩

/-- After the first raw RETURN and two actual feedback passes the fixed
continuation has written the original zero request. The next interpolation
target, for any input with a second round, is strictly negative. -/
theorem secondRequest_gap {p n : ℕ} (L : ReturnSlots.Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let q := RepeatCallerExecution.resume
    let K := DispatchMergeBudget.gain L (23/100) eps q
    let net := DispatchMergeNetwork.network L eps K c (23/100) q heps
    let ret := DispatchMergeReturnResult.after L eps K c q heps seed bits 2
    let s₁ := Prefill.continueRun net ret 1
    let s₂ := Prefill.continueRun net s₁ 1
    let req := NoPELayout.dreq (ReturnSlots.nl L)
    let carrier := SampleSlots.reg (PrepareSlots.sl (ReturnSlots.pl L)) 0
    (s₂.hidden (Sum.inl req) / s₂.hidden (Sum.inl carrier) = Stack.encode PrepareSlots.requestWord) ∧
    idealQuery n 1 < 0 := by
  dsimp only
  obtain ⟨b,d,w,z,hb,hb2,hd,hd2,hdlo,hdhi,he₁,he₂,hw,hpop,hz,hstate,hreq,hret,hA,hB⟩ :=
    RepeatCallerExecution.raw_reissue L eps c heps hc hn seed bits
  refine ⟨?_, ?_⟩
  · exact (RepeatCallerHandoff.coordinate_ratio _ _ _ hd.1 hstate.carrier _ he₂).trans hreq
  · unfold idealQuery
    have hg : (0 : ℝ) < ExponentialMomentNodes.queryGrid n := by
      exact_mod_cast (ExponentialMomentNodes.queryGrid_bounds n).1
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) hg)

/-- At the reached ISSUE state the tape contains the zero request, while the
second physical target for two input symbols is exactly `-1/16`. -/
theorem twoInput_secondRequest_gap {p : ℕ} (L : ReturnSlots.Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (bits : Fin 2 → Bool) :
    let q := RepeatCallerExecution.resume
    let K := DispatchMergeBudget.gain L (23/100) eps q
    let net := DispatchMergeNetwork.network L eps K c (23/100) q heps
    let ret := DispatchMergeReturnResult.after L eps K c q heps seed bits 2
    let s := Prefill.continueRun net (Prefill.continueRun net ret 1) 1
    s.hidden (.inl (NoPELayout.dreq (ReturnSlots.nl L))) /
        s.hidden (.inl (SampleSlots.reg (PrepareSlots.sl (ReturnSlots.pl L)) 0)) =
          Stack.encode ([0,2,0,2] : List (Fin 4)) ∧ idealQuery 2 1 = -(1/16 : ℝ) := by
  refine ⟨(secondRequest_gap L eps c heps hc (by decide : 2 ≤ 2) seed bits).1, ?_⟩
  have hg : ExponentialMomentNodes.queryGrid 2 = 2 := ExponentialMomentNodes.queryGrid_pow_two 1
  norm_num [idealQuery, hg]

end Coconut.SingleRunMomentLoader
