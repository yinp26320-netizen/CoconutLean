import Coconut.PositiveQueryCalibration

/-! # Positive PREP data through the fixed READY entry

The raw PC6 instruction initializes the query magnitude to zero. The
positive interface supplies two values at PC11: the result of the
positive-magnitude calculation and the initial dyadic seed. The two
existing HALVE instructions, SETUP and the seed loop execute on the
unchanged fixed network from that supplied feedback state.
-/

namespace Coconut.PositivePrepReadyEntry

open SeedSlots
open DecodePrecisionSchedule (precision)

def feedbackSteps (p : ℕ) : ℕ := 3 + (SeedCounter.rounds p 0 + 1)

private noncomputable def seedInput {p : ℕ} (L : Layout p) (v : Vec p) : Vec p :=
  SeedSource.setup L (PrepareSource.target (pl L) 4 (PrepareSource.target (pl L) 3 v))

/-- The logical output computed by the existing PREP suffix. -/
noncomputable def readyVector {p : ℕ} (L : Layout p) (v : Vec p) : Vec p :=
  SeedSource.finish L (SeedLoop.run L (seedInput L v) (SeedCounter.rounds p 0))

theorem readyVector_query {p : ℕ} (L : Layout p) (v : Vec p) :
    readyVector L v (ReadySlots.qprep (rl L)) = v (ReadySlots.qprep (rl L)) := by
  simp only [readyVector, seedInput, SeedSource.finish, SeedLoop.assign_query, SeedLoop.run_query,
    SeedSource.setup, PrepareData.target_query, Fin.reduceEq, ite_false]

theorem readyVector_shadow {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin 6) :
    readyVector L v (PrepareSlots.shadow (pl L) i) = v (PrepareSlots.shadow (pl L) i) := by
  simp only [readyVector, seedInput, SeedSource.finish, SeedLoop.assign_shadow, SeedLoop.run_shadow,
    SeedSource.setup, PrepareData.target_shadow, Fin.reduceEq, ite_false]

private theorem seedInput_seed {p : ℕ} (L : Layout p) (v : Vec p) (t : ℕ)
    (hs : v (seedprep L) = precision t) :
    seedInput L v (seedprep L) = WaitClock.seed t := by
  simp only [seedInput, SeedSource.setup, SeedSource.assign_seed]
  change PrepareSource.target (pl L) 4 (PrepareSource.target (pl L) 3 v)
    (ReadySlots.seedprep (rl L)) = _
  simp only [PrepareData.target_seed, Fin.reduceEq, false_or, true_or, ite_false, ite_true]
  change v (seedprep L) / 2 / 2 = WaitClock.seed t
  rw [hs]
  simp only [precision, zpow_neg, zpow_natCast, WaitClock.seed, pow_add, one_div_pow]
  norm_num
  ring

private theorem scale_at_next {p j k : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps (SeedBudget.gain L θ eps) c θ heps) j)
    {v w : Vec p} (gv : SeedPreparation.Good L v) (gw : SeedPreparation.Good L w)
    {a b : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (heads : SeedNetwork.EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps
      (Prefill.continueRun _ s k).caches)
    (hin : (Prefill.continueRun _ s k).hidden = a • pair v)
    (hout : (Prefill.continueRun _ s (k+1)).hidden = b • pair w) :
    ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) b ∧ b⁻¹^2 ≤ 2 := by
  rw [SampleFeedback.continue_hidden, hin] at hout
  obtain ⟨hb,hb2,_⟩ := SeedPassBudget.actual_transfer L eps c θ heps _ heads v w
    gv.box gv.ready gv.carrier gv.capture gw.box gw.carrier ha hout
  exact ⟨hb,hb2⟩

private theorem step_from_pass {p j k : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps (SeedBudget.gain L θ eps) c θ heps) j)
    {v w : Vec p} (gv : SeedPreparation.Good L v) (gw : SeedPreparation.Good L w)
    {a b : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (heads : SeedNetwork.EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps
      (Prefill.continueRun _ s k).caches)
    (hin : (Prefill.continueRun _ s k).hidden = a • pair v)
    (step : (CausalNetwork.pass _ (Prefill.continueRun _ s k).caches (a • pair v)).1 = b • pair w) :
    ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) b ∧
      (Prefill.continueRun _ s (k+1)).hidden = b • pair w ∧
      SeedNetwork.EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps
        (Prefill.continueRun _ s (k+1)).caches := by
  have hout : (Prefill.continueRun _ s (k+1)).hidden = b • pair w := by
    rw [SampleFeedback.continue_hidden, hin]
    exact step
  refine ⟨(scale_at_next L eps c θ heps s gv gw ha heads hin hout).1, hout, ?_⟩
  rw [SampleFeedback.continue_cache]
  exact SeedNetwork.pass_heads L eps (SeedBudget.gain L θ eps) c θ heps _ _ heads

private theorem reach_seed_input {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps (SeedBudget.gain L θ eps) c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) 11 v)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hs : s.hidden = a • pair v)
    (heads : SeedNetwork.EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps s.caches) :
    PrepareData.State (pl L) 14 (seedInput L v) ∧
    ∃ b, ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) b ∧
      (Prefill.continueRun _ s 3).hidden = b • pair (seedInput L v) ∧
      SeedNetwork.EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps (Prefill.continueRun _ s 3).caches := by
  let K := SeedBudget.gain L θ eps
  let bs := SeedNetwork.network L eps K c θ heps
  let v₁ := PrepareSource.target (pl L) 3 v
  let v₂ := PrepareSource.target (pl L) 4 v₁
  have hK := SeedBudget.gain_pos L θ eps heps
  have hv₁ : PrepareData.State (pl L) 12 v₁ := PrepareData.target_state (pl L) 3 v hv
  have hv₂ : PrepareData.State (pl L) 13 v₂ := PrepareData.target_state (pl L) 4 v₁ hv₁
  have hv₃ : PrepareData.State (pl L) 14 (seedInput L v) := SeedSource.setup_state L v₂ hv₂
  have g₀ := SeedPreparation.state_good L v 11 hv
  have g₁ := SeedPreparation.state_good L v₁ 12 hv₁
  have g₂ := SeedPreparation.state_good L v₂ 13 hv₂
  have g₃ := SeedPreparation.state_good L (seedInput L v) 14 hv₃
  obtain ⟨a₁,_,hpass₁⟩ := SeedNetwork.pass_phase L eps K c θ heps hK s.caches heads 3 v hv ha.1
  obtain ⟨ha₁, hs₁, hh₁⟩ := step_from_pass (k := 0) L eps c θ heps s g₀ g₁ ha heads hs hpass₁
  obtain ⟨a₂,_,hpass₂⟩ := SeedNetwork.pass_phase L eps K c θ heps hK
    (Prefill.continueRun bs s 1).caches hh₁ 4 v₁ hv₁ ha₁.1
  obtain ⟨ha₂, hs₂, hh₂⟩ := step_from_pass (k := 1) L eps c θ heps s g₁ g₂ ha₁ hh₁ hs₁ hpass₂
  obtain ⟨a₃,_,hpass₃⟩ := SeedNetwork.pass_setup L eps K c θ heps hK
    (Prefill.continueRun bs s 2).caches hh₂ v₂ hv₂ ha₂.1
  exact ⟨hv₃,a₃,step_from_pass (k := 2) L eps c θ heps s g₂ g₃ ha₂ hh₂ hs₂ hpass₃⟩

private theorem bounded_seed_loop {p j m t : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps (SeedBudget.gain L θ eps) c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) 14 v) (hc : v (counter L) = SeedCounter.code m)
    (hz : v (seedprep L) = WaitClock.seed t)
    (hq : 0 ≤ v (ReadySlots.qprep (rl L)) ∧ v (ReadySlots.qprep (rl L)) ≤ 1/4)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hs : s.hidden = a • pair v)
    (heads : SeedNetwork.EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps s.caches) :
    let w := SeedSource.finish L (SeedLoop.run L v m)
    ReadyNetwork.Prepared (rl L) (t+m) w ∧ WaitClock.Box w ∧
    SeedNetwork.EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps (Prefill.continueRun _ s (m+1)).caches ∧
    ∃ b, ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧
      (Prefill.continueRun _ s (m+1)).hidden = b • pair w := by
  dsimp only
  let K := SeedBudget.gain L θ eps
  let bs := SeedNetwork.network L eps K c θ heps
  have hK := SeedBudget.gain_pos L θ eps heps
  have profiles (k : ℕ) (hk : k ≤ m) :
      ∃ b, ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) b ∧
        (Prefill.continueRun bs s k).hidden = b • pair (SeedLoop.run L v k) ∧
        SeedNetwork.EqualHeads L eps K c θ heps (Prefill.continueRun bs s k).caches := by
    induction k with
    | zero => exact ⟨a,ha,hs,heads⟩
    | succ k ih =>
      obtain ⟨b,hb,hin,hh⟩ := ih (by omega)
      obtain ⟨d,_,hout,houtHeads⟩ := SeedFeedback.simulation L eps K c θ heps hK s v
        hv hc hz heads ha.1 hs (k+1) hk
      have g₀ := SeedPreparation.state_good L _ 14 (SeedLoop.invariant L v hv hc hz (show k ≤ m by omega)).1
      have g₁ := SeedPreparation.state_good L _ 14 (SeedLoop.invariant L v hv hc hz hk).1
      exact ⟨d,(scale_at_next L eps c θ heps s g₀ g₁ hb hh hin hout).1,hout,houtHeads⟩
  obtain ⟨b,hb,hin,hh⟩ := profiles m le_rfl
  obtain ⟨d,_,hout,hready,hbox,houtHeads⟩ :=
    SeedFeedback.reaches_prepared L eps K c θ heps hK s v hv hc hz hq heads ha.1 hs
  have g₀ := SeedPreparation.state_good L _ 14 (SeedLoop.invariant L v hv hc hz (le_refl m)).1
  have g₁ : SeedPreparation.Good L _ := ⟨hbox,hready.initialized,hready.carrier,hready.capture_zero⟩
  have ⟨hd,hd2⟩ := scale_at_next L eps c θ heps s g₀ g₁ hb hh hin hout
  exact ⟨hready,hbox,houtHeads,d,hd,hd2,hout⟩

/-- READY facts proved on the actual continuation from the supplied PC11
state. The logical vector is computed by the source transitions. -/
structure ReadyEvidence {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps) (t : ℕ)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps (SeedBudget.gain L θ eps) c θ heps) j)
    (v : Vec p) : Prop where
  prepared : ReadyNetwork.Prepared (rl L) (SeedCounter.rounds p t) (readyVector L v)
  box : WaitClock.Box (readyVector L v)
  heads : SeedNetwork.EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps
    (Prefill.continueRun _ s (feedbackSteps p)).caches
  paired : ∃ b, ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧
    (Prefill.continueRun _ s (feedbackSteps p)).hidden = b • pair (readyVector L v)
  positive : 0 < readyVector L v (ReadySlots.qprep (rl L))
  oldCache : ∀ layer head i,
    CausalNetwork.cacheAt _ (Prefill.continueRun _ s (feedbackSteps p)).caches layer head
      (i.castAdd (feedbackSteps p)) = CausalNetwork.cacheAt _ s.caches layer head i

/-- The executable suffix starts at HALVE₁ with the two supplied data
values. Twelve and thirteen are actual control locations on that path. -/
theorem positive_prep_to_ready {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps) (t : ℕ)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps (SeedBudget.gain L θ eps) c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) 11 v)
    (hq : v (ReadySlots.qprep (rl L)) ∈ Set.Ioc (0 : ℝ) (1/4))
    (hz : v (seedprep L) = precision t)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hs : s.hidden = a • pair v)
    (heads : SeedNetwork.EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps s.caches) :
    ReadyEvidence L eps c θ heps t s v := by
  let K := SeedBudget.gain L θ eps
  let bs := SeedNetwork.network L eps K c θ heps
  let m := SeedCounter.rounds p 0
  let s₀ := Prefill.continueRun bs s 3
  obtain ⟨hv₀,b,hb,hs₀,hh₀⟩ := reach_seed_input L eps c θ heps s v hv ha hs heads
  have hq₀ : seedInput L v (ReadySlots.qprep (rl L)) = v (ReadySlots.qprep (rl L)) := by
    simp only [seedInput, SeedSource.setup, SeedLoop.assign_query, PrepareData.target_query,
      Fin.reduceEq, ite_false]
  have hq₁ : 0 ≤ seedInput L v (ReadySlots.qprep (rl L)) ∧
      seedInput L v (ReadySlots.qprep (rl L)) ≤ 1/4 := by rw [hq₀]; exact ⟨hq.1.le,hq.2⟩
  have hc : seedInput L v (counter L) = SeedCounter.code m := SeedSource.assign_counter L 14 _ _ _
  obtain ⟨hready,hbox,hh,d,hd,hd2,hout⟩ :=
    bounded_seed_loop L eps c θ heps s₀ (seedInput L v) hv₀ hc (seedInput_seed L v t hz) hq₁ hb hs₀ hh₀
  have hsteps : t + m = SeedCounter.rounds p t := by unfold m SeedCounter.rounds; omega
  have he := FeedbackComposition.continue_add bs s 3 (m+1)
  have hout' := FeedbackComposition.observe_eq bs (fun _ x => x.hidden) (by omega) _ _ he
  have hheads' := FeedbackComposition.observe_eq bs
    (fun _ x => SeedNetwork.EqualHeads L eps K c θ heps x.caches) (by omega) _ _ he
  change (Prefill.continueRun bs s₀ (m+1)).hidden =
    (Prefill.continueRun bs s (feedbackSteps p)).hidden at hout'
  change SeedNetwork.EqualHeads L eps K c θ heps (Prefill.continueRun bs s₀ (m+1)).caches =
    SeedNetwork.EqualHeads L eps K c θ heps (Prefill.continueRun bs s (feedbackSteps p)).caches at hheads'
  refine ⟨hsteps ▸ hready,hbox,hheads' ▸ hh,⟨d,hd,hd2,hout'.symm.trans hout⟩,?_,?_⟩
  · rw [readyVector_query]
    exact hq.1
  · exact SampleFeedback.old_frozen bs s (feedbackSteps p)

private theorem saved_eq {p : ℕ} (L : Layout p) {v w : Vec p}
    (shadow : ∀ j : Fin 6, w (PrepareSlots.shadow (pl L) j) = v (PrepareSlots.shadow (pl L) j)) :
    WaitNorm.saved (rl L) w = WaitNorm.saved (rl L) v := by
  unfold WaitNorm.saved
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ReadySlots.Shadow (rl L) i
  · change NoPELayout.shadowStart (nl L) ≤ i.val ∧ i.val < NoPELayout.analogStart (nl L) at hi
    have hcount : (nl L).shadowCount = 6 := (pl L).shadows
    rw [NoPELayout.analogStart, hcount] at hi
    let j : Fin 6 := ⟨i.val - NoPELayout.shadowStart (nl L), by omega⟩
    have hj : PrepareSlots.shadow (pl L) j = i := by
      apply Fin.ext
      change NoPELayout.shadowStart (nl L) + (i.val - NoPELayout.shadowStart (nl L)) = i.val
      omega
    have hw : w i = v i := hj ▸ shadow j
    rw [hw]
  · simp [hi]

/-- The same E.5 certificate and the same physical backup bank supply
the record consumed by the positive calibrated-read theorem. The bound
on H here is a check of the entry bank, prior to the READY run. -/
theorem prep_to_ready {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (t : ℕ) (ℓ : ℚ) (A B : ℕ)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps (SeedBudget.gain L θ eps) c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) 11 v)
    (record : PositiveQueryCalibration.PrepRecord L eps θ t ℓ A B v)
    (hH : CaptureCoefficients.H L eps (SeedBudget.gain L θ eps) θ (SeedCounter.rounds p t) v ≤ 2)
    (hz : v (seedprep L) = precision t)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hs : s.hidden = a • pair v)
    (heads : SeedNetwork.EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps s.caches) :
    ReadyEvidence L eps c θ heps t s v ∧
      PositiveQueryCalibration.PrepRecord L eps θ t ℓ A B (readyVector L v) := by
  let K := SeedBudget.gain L θ eps
  let m := SeedCounter.rounds p t
  let H := CaptureCoefficients.H L eps K θ m v
  have hp : 4 ≤ p := by have := (nl L).base.room; omega
  have hAlpha := CaptureCoefficients.alpha L θ eps heps m
  have hAlpha0 : (0 : ℝ) ≤ (CaptureEntry.coeff L eps K θ m).1 :=
    (by positivity : (0 : ℝ) ≤ 1/(p : ℝ)).trans hAlpha.1
  have hH' : H ∈ Set.Icc (1 / (p : ℝ)) 2 := ⟨CaptureCoefficients.H_lower L θ eps heps m v,hH⟩
  obtain ⟨hq,_,_⟩ := PositiveQueryCalibration.prepareMagnitude_spec hp t record.target
    ⟨hAlpha0,hAlpha.2⟩ hH' A record.denominator record.lower record.under record.error
  have hslot := record.stored ▸ hq
  have hHsame : CaptureCoefficients.H L eps K θ m (readyVector L v) = H := by
    unfold H CaptureCoefficients.H
    rw [saved_eq L (readyVector_shadow L v)]
  refine ⟨positive_prep_to_ready L eps c θ heps t s v hv hslot hz ha hs heads,
    ⟨record.target,record.denominator,record.lower,?_,?_,(readyVector_query L v).trans record.stored⟩⟩
  · change _ ≤ PositiveQueryCalibration.radicand _ (CaptureCoefficients.H L eps K θ m (readyVector L v)) _
    rw [hHsame]
    exact record.under
  · change PositiveQueryCalibration.radicand _ (CaptureCoefficients.H L eps K θ m (readyVector L v)) _ - _ ≤ _
    rw [hHsame]
    exact record.error


private theorem prep_slots_ne {p : ℕ} (L : Layout p) :
    ReadySlots.qprep (rl L) ≠ seedprep L := by
  intro h
  have hv := congrArg Fin.val h
  change NoPELayout.analogStart (nl L) + 26 = NoPELayout.analogStart (nl L) + 27 at hv
  omega

/-- A positive PC6 implementation needs these two source-coordinate copies.
The other target rows are the existing PC6 matrix, including its PC11
successor. This matrix specifies the missing write interface. -/
def positivePrepRow {p : ℕ} (L : Layout p) (hd seed : Fin p)
    (i : PrepareSlots.Index (pl L)) : Fin p → ℚ :=
  if PrepareSlots.persistent (pl L) i = ReadySlots.qprep (rl L) then FiniteCircuit.basis hd
  else if PrepareSlots.persistent (pl L) i = seedprep L then FiniteCircuit.basis seed
  else PrepareSource.matrix (pl L) 2 i

theorem positivePrepRow_eval {p : ℕ} (L : Layout p) (hd seed : Fin p) (v : Vec p) :
    FiniteCircuit.dot (positivePrepRow L hd seed
      (PrepareSource.index (pl L) (ReadySlots.qprep (rl L)) (ReadySlots.qprep_before _))) v = v hd ∧
    FiniteCircuit.dot (positivePrepRow L hd seed (PrepareSource.index (pl L) (seedprep L) (seed_before L))) v =
      v seed := by
  have hne := (prep_slots_ne L).symm
  simp [positivePrepRow, hne, FiniteCircuit.dot_basis]

theorem raw_pc6_writes_zero {p : ℕ} (L : Layout p) (v : Vec p) (h : v (reg L 0) = 1) :
    PrepareSource.target (pl L) 2 v (ReadySlots.qprep (rl L)) = 0 ∧
      PrepareSource.target (pl L) 2 v (seedprep L) = 1 := by
  constructor
  · simp [PrepareData.target_query]
  · change PrepareSource.target (pl L) 2 v (ReadySlots.seedprep (rl L)) = 1
    simp [PrepareData.target_seed, h]

/-- An externally supplied logical PC11 input replaces the two data slots
of a legal PC11 profile. The fixed network starts from the resulting
input only when the caller supplies a corresponding paired state. -/
noncomputable def suppliedPC11 {p : ℕ} (L : Layout p) (v : Vec p) (q seed : ℝ) : Vec p :=
  fun i => if i = ReadySlots.qprep (rl L) then q else if i = seedprep L then seed else v i

theorem suppliedPC11_values {p : ℕ} (L : Layout p) (v : Vec p) (q seed : ℝ) :
    suppliedPC11 L v q seed (ReadySlots.qprep (rl L)) = q ∧
      suppliedPC11 L v q seed (seedprep L) = seed := by
  simp [suppliedPC11, (prep_slots_ne L).symm]

theorem suppliedPC11_state {p : ℕ} (L : Layout p) {v : Vec p}
    (hv : PrepareData.State (pl L) 11 v) {q seed : ℝ}
    (hq : q ∈ Set.Icc (-1 : ℝ) 1) (hs : seed ∈ Set.Icc (-1 : ℝ) 1) :
    PrepareData.State (pl L) 11 (suppliedPC11 L v q seed) := by
  let Q := ReadySlots.qprep (rl L)
  let Z := seedprep L
  let w := suppliedPC11 L v q seed
  have hkeep {i : Fin p} (hQ : i ≠ Q) (hZ : i ≠ Z) : w i = v i := by
    simp [w, suppliedPC11, Q, Z, hQ, hZ]
  have hQlo : 24 ≤ Q.val := by
    change 24 ≤ NoPELayout.analogStart (nl L) + 26
    omega
  have hZlo : 24 ≤ Z.val := by
    change 24 ≤ NoPELayout.analogStart (nl L) + 27
    omega
  have hlow {i : Fin p} (hi : i.val < 24) : w i = v i := by
    apply hkeep
    · intro h; rw [h] at hi; omega
    · intro h; rw [h] at hi; omega
  have hreg (i : Fin 17) : w (reg L i) = v (reg L i) :=
    hlow (by change i.val < 24; omega)
  refine ⟨?_, ?_, (hreg 0).trans hv.carrier, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hQ : i = Q
    · rw [hQ, (suppliedPC11_values L v q seed).1]
      exact hq
    by_cases hZ : i = Z
    · rw [hZ, (suppliedPC11_values L v q seed).2]
      exact hs
    change -1 ≤ w i ∧ w i ≤ 1
    rw [hkeep hQ hZ]
    exact hv.box i
  · refine ⟨fun i hi => (hlow (by omega)).trans (hv.initialized.1 i hi), ?_⟩
    exact (hreg 6).trans (hv.initialized.2.trans (hreg 0).symm)
  · intro i hi
    exact (hreg i).trans (hv.idle i hi)
  · intro i hi
    have hqb : Q.val < width L := ReadySlots.qprep_before _
    have hzb : Z.val < width L := seed_before _
    change width L ≤ i.val at hi
    have hQ : i ≠ Q := by intro h; rw [h] at hi; omega
    have hZ : i ≠ Z := by intro h; rw [h] at hi; omega
    exact (hkeep hQ hZ).trans (hv.clean i hi)
  · intro i hi
    have hnQ : ¬ PrepareSource.InControl (pl L) Q := PrepareData.analog_not_control _ _
    have hnZ : ¬ PrepareSource.InControl (pl L) Z := PrepareData.analog_not_control _ _
    have hQ : i ≠ Q := fun h => hnQ (h ▸ hi)
    have hZ : i ≠ Z := fun h => hnZ (h ▸ hi)
    exact (hkeep hQ hZ).trans (hv.control i hi)
  · have hQ : SampleSlots.bit (sl L) ≠ Q := by
      intro h
      have hv := congrArg Fin.val h
      change NoPELayout.analogStart (nl L) + 24 = NoPELayout.analogStart (nl L) + 26 at hv
      omega
    have hZ : SampleSlots.bit (sl L) ≠ Z := by
      intro h
      have hv := congrArg Fin.val h
      change NoPELayout.analogStart (nl L) + 24 = NoPELayout.analogStart (nl L) + 27 at hv
      omega
    change 0 ≤ w (SampleSlots.bit (sl L)) ∧ w (SampleSlots.bit (sl L)) ≤ 1
    rw [hkeep hQ hZ]
    exact hv.bit

end Coconut.PositivePrepReadyEntry
