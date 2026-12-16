import Coconut.ReferenceRawMoments
import Coconut.ComputedMomentAccumulator
import Coconut.ReferenceMomentLoader

/-! # Sourced reference loader for the 139-page manuscript

D.3 supplies per-position node and weight records. A caller supplies the
returned F.4 value for each capture in the Seed reference history, its
error relative to that capture's same-row ratio, and the calibrated
readout error from §C.2/E. At feedback index k, the inclusive capture
position is n+3+k. To obtain the F.4 error certificate there, the caller
must establish ordinary mode, return the same A and B to the saved caller,
and provide A,B in [0,1], B at least 2^(-b_anchor), and A/(nB) in [0,1/2].
The cutoff and anchor interfaces provide the precision premise when the
capture position has been bounded. The loader consumes those round
certificates at its existing logical entry and runs F.5–F.9.
-/

namespace Coconut.SourcedReferenceLoader

open scoped BigOperators
open DecodePrecisionSchedule
open ComputedMomentAccumulator (Records RecordBounds computedCoeff nodeGap coefficientTolerance)
open ReferenceMomentLoader (RoundData DataBounds referenceLoader)

/-- The exact ideal query may be evaluated on the frozen raw sources
regardless of which query coordinates occur in the actual run. -/
noncomputable def idealReadout {n : ℕ} (p : ℕ) (eps K : ℚ) (bits : Fin n → Bool) (r : ℕ) : ℝ :=
  SeedPartition.rawNumerator (p := p) eps K (ReferenceRawMoments.idealQuery n r)
    (BootSampleInput.prompt bits) / ((n : ℝ) * (BosBounds.kappa p eps K 0 / (p : ℝ)))

theorem idealReadout_eq_moment {p n : ℕ} (hp : 0 < p) {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K) (bits : Fin n → Bool) (r : ℕ) :
    idealReadout p eps K bits r =
      MomentReconstruction.moment (ExponentialMomentNodes.momentNodes p eps K n)
        (ReferenceMomentWeights.momentWeights p eps K n) (MomentReconstruction.bitValue bits) r := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hanchor : 0 < BosBounds.kappa p eps K 0 / (p : ℝ) :=
    div_pos (BosBounds.kappa_pos heps hK 0) hp'
  unfold idealReadout
  rw [ReferenceRawMoments.rawNumerator_eq eps K hp heps hK r bits, mul_comm (n : ℝ),
    ← div_div, mul_div_cancel_left₀ _ hanchor.ne']
  rfl

/-- An actual exact-grid capture agrees with the analytic ideal readout. -/
theorem idealReadout_eq_capture {p n : ℕ} (hn : 0 < n) (L : SeedSlots.Layout p)
    (eps K c θ : ℚ) (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (bits : Fin n → Bool)
    (k r : ℕ)
    (hcontrol : 0 < ReferenceRawMoments.captureInput L eps K c θ heps seed bits k
      (EosRead.pos (SeedSlots.nl L).base.reader 9))
    (hquery : ReferenceRawMoments.captureInput L eps K c θ heps seed bits k
      (EosRead.pos (SeedSlots.nl L).base.reader 8) = ReferenceRawMoments.idealQuery n r) :
    ReferenceRawMoments.readoutMoment L eps K c θ heps seed bits k =
      idealReadout p eps K bits r := by
  have hp : 0 < p := by have := (SeedSlots.nl L).base.reader.room; omega
  rw [idealReadout_eq_moment hp heps hK]
  exact (ReferenceRawMoments.observations_eq_moment L eps K c θ heps seed bits hn hK k r
    hcontrol hquery).2.2

/-- Numerical certificates for the stored D.3 records. When there is just
one input node, F.3 uses the weight record and needs no node estimates. -/
structure EvaluationBounds {n : ℕ} (p : ℕ) (records : Records (n+1))
    (x ω : Fin (n+1) → ℝ) (ζ τ : ℝ) : Prop where
  approxNodeRange : 0 < n → ∀ i,
    (MomentSyntheticQuotient.approximateNode records.nodeBits records.nodes i : ℝ) ∈ Set.Icc 0 1
  nodeError : 0 < n → ∀ i,
    |(MomentSyntheticQuotient.approximateNode records.nodeBits records.nodes i : ℝ) - x i| ≤ ζ
  nodeBudget : 0 < n → ζ ≤ min (nodeGap p (n+1)/4)
    ((coefficientTolerance (n+1) : ℝ) /
      (640 * ((n+1 : ℕ) : ℝ)^2 * (4/nodeGap p (n+1))^(n+2)))
  weightLower : ∀ i, (1/4 : ℝ) ≤
    (MomentSignedRounding.dyadic (records.weightNumerators i) (records.weightBits i) : ℝ)
  weightError : ∀ i,
    |(MomentSignedRounding.dyadic (records.weightNumerators i) (records.weightBits i) : ℝ) - ω i| ≤ τ
  weightBudget : τ ≤ (coefficientTolerance (n+1) : ℝ) /
    (192 * ((n+1 : ℕ) : ℝ) * ((2/nodeGap p (n+1))^n + 1))

/-- C.1 and the reference birth weights supply the true-node and true-weight
parts of the coefficient-program contract. -/
theorem recordBounds {p n : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) {records : Records (n+1)} {ζ τ : ℝ}
    (evaluated : EvaluationBounds p records (ExponentialMomentNodes.momentNodes p eps K (n+1))
      (ReferenceMomentWeights.momentWeights p eps K (n+1)) ζ τ) :
    RecordBounds p records (ExponentialMomentNodes.momentNodes p eps K (n+1))
      (ReferenceMomentWeights.momentWeights p eps K (n+1)) ζ τ := by
  obtain ⟨hRange, hSep, _⟩ := ExponentialMomentNodes.momentNodes_spec (n := n+1) L heps hK
  exact ⟨hRange, hSep, evaluated.approxNodeRange, evaluated.nodeError, evaluated.nodeBudget,
    fun i => (ReferenceMomentWeights.weight_interval heps hK.1 i).1,
    evaluated.weightLower, evaluated.weightError, evaluated.weightBudget⟩

/-- For round r, both error bounds refer to the same pass in the same
reference input stream. The F.4 certificate bounds the returned value
against the actual capture ratio. Calibration compares that ratio with
the ideal grid query, independently of how the F.4 return was implemented. -/
structure ReturnBounds {p n : ℕ} (L : SeedSlots.Layout p) (eps K c θ : ℚ)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool)
    (pass : Fin n → ℕ) (returned : Fin n → ℝ) : Prop where
  captureControl : ∀ r, 0 < ReferenceRawMoments.captureInput L eps K c θ heps seed bits (pass r)
    (EosRead.pos (SeedSlots.nl L).base.reader 9)
  readingRange : ∀ r, 0 ≤ returned r ∧ returned r ≤ 1
  ratioError : ∀ r, |returned r - ReferenceRawMoments.readoutMoment L eps K c θ heps seed bits (pass r)| ≤
    precision (queryBits p n)
  calibrationError : ∀ r,
    |ReferenceRawMoments.readoutMoment L eps K c θ heps seed bits (pass r) -
      idealReadout p eps K bits r.val| ≤ precision (queryBits p n) / 16

/-- The denominator of the actual returned-value comparison is positive
at that round's capture, including for an off-grid physical query. -/
theorem captureAnchor_pos {p n : ℕ} (L : SeedSlots.Layout p) (eps K c θ : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (bits : Fin n → Bool)
    {pass : Fin n → ℕ} {returned : Fin n → ℝ}
    (returns : ReturnBounds L eps K c θ heps seed bits pass returned) (r : Fin n) :
    0 < (ReferenceRawMoments.captureReadouts L eps K c θ heps seed bits (pass r)).2 := by
  let tokens := BootSampleInput.prompt bits
  have helast (j : Fin (n+2)) : tokens j = .eos ↔ j = Fin.last (n+1) := by
    rw [BootSampleInput.prompt_eos bits j, Fin.ext_iff]
    rfl
  have hC := returns.captureControl r
  have hc : 0 < CaptureScale.readInput L eps K c θ heps
      (SeedHistory.state L eps K c θ heps seed tokens (pass r))
      (EosRead.pos (SeedSlots.nl L).base.reader 9) := by
    rw [SeedHistory.current L eps K c θ heps seed tokens (pass r)]
    exact hC
  have hb := SeedReadout.anchor_positive L eps K c θ heps hK seed tokens
    (BootSampleInput.prompt_bos bits) (Fin.last (n+1)) helast (pass r) hc
  unfold ReferenceRawMoments.captureReadouts
  dsimp only
  rw [SeedReadout.word_formula L eps K c θ heps hK seed bits (pass r)]
  simpa [EosProtocol.observationVector, BosRead.unit, EosRead.slot, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod, tokens] using hb

/-- In an exact-grid reference capture the calibration error vanishes.
The F.4 return certificate is still used for that same pass. -/
theorem returns_of_exact_queries {p n : ℕ} (hn : 0 < n) (L : SeedSlots.Layout p) (eps K c θ : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (bits : Fin n → Bool)
    (pass : Fin n → ℕ) (returned : Fin n → ℝ)
    (hcontrol : ∀ r, 0 < ReferenceRawMoments.captureInput L eps K c θ heps seed bits (pass r)
      (EosRead.pos (SeedSlots.nl L).base.reader 9))
    (hquery : ∀ r, ReferenceRawMoments.captureInput L eps K c θ heps seed bits (pass r)
      (EosRead.pos (SeedSlots.nl L).base.reader 8) = ReferenceRawMoments.idealQuery n r.val)
    (hRange : ∀ r, 0 ≤ returned r ∧ returned r ≤ 1)
    (hError : ∀ r, |returned r - ReferenceRawMoments.readoutMoment L eps K c θ heps seed bits (pass r)| ≤
      precision (queryBits p n)) :
    ReturnBounds L eps K c θ heps seed bits pass returned := by
  refine ⟨hcontrol, hRange, hError, fun r => ?_⟩
  rw [idealReadout_eq_capture hn L eps K c θ heps hK seed bits (pass r) r
    (hcontrol r) (hquery r), sub_self, abs_zero]
  exact div_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by norm_num)

/-- Each F.5 row invokes the actual F.3 coefficient program. -/
noncomputable def roundData {n : ℕ} (records : Records (n+1))
    (returned : Fin (n+1) → ℝ) (r : Fin (n+1)) : RoundData :=
  ⟨(computedCoeff records r.val : ℝ), returned r⟩

theorem roundDataBounds {p n : ℕ} (L : SeedSlots.Layout p) (eps K c θ : ℚ)
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (seed : Phys p)
    (bits : Fin (n+1) → Bool) {records : Records (n+1)} {ζ τ : ℝ}
    (evaluated : EvaluationBounds p records (ExponentialMomentNodes.momentNodes p eps K (n+1))
      (ReferenceMomentWeights.momentWeights p eps K (n+1)) ζ τ)
    {pass : Fin (n+1) → ℕ} {returned : Fin (n+1) → ℝ}
    (returns : ReturnBounds L eps K c θ heps seed bits pass returned) :
    DataBounds p bits (ExponentialMomentNodes.momentNodes p eps K (n+1))
      (ReferenceMomentWeights.momentWeights p eps K (n+1)) (roundData records returned) := by
  let base := (SeedSlots.nl L).base.reader.base
  have hp : 0 < p := by have := base.room; omega
  have cert := recordBounds base heps hK evaluated
  refine ⟨hp, cert.trueNodeRange, cert.separation, cert.trueWeightLower,
    returns.readingRange, ?_, fun r =>
      (ComputedMomentAccumulator.computedCoeff_spec hp cert r.val r.isLt).1.le⟩
  intro r
  let actual := ReferenceRawMoments.readoutMoment L eps K c θ heps seed bits (pass r)
  let ideal := idealReadout p eps K bits r.val
  have heq := idealReadout_eq_moment hp heps hK.1 bits r.val
  change |returned r - _| ≤ _
  rw [← heq]
  exact (abs_sub_le (returned r) actual ideal).trans
    (add_le_add (returns.ratioError r) (returns.calibrationError r))

/-- Decode the real prompt bits, install the initial target state and run
the first logical target pass, using only the sourced coefficient and
returned-reading certificates. -/
theorem sourcedLoader_spec {p q m n w t : ℕ} (hm : 2 ≤ m) (L : SeedSlots.Layout p)
    (eps K c θ : ℚ) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (seed : Phys p)
    (M : Machine.Program q m) (A : Finset (Fin q)) (q0 : Fin q) (bits : Fin (n+1) → Bool)
    {records : Records (n+1)} {ζ τ : ℝ}
    (evaluated : EvaluationBounds p records (ExponentialMomentNodes.momentNodes p eps K (n+1))
      (ReferenceMomentWeights.momentWeights p eps K (n+1)) ζ τ)
    {pass : Fin (n+1) → ℕ} {returned : Fin (n+1) → ℝ}
    (returns : ReturnBounds L eps K c θ heps seed bits pass returned)
    (work : Fin w → ℝ) (heads : Fin t → ℕ) (initFlag : ℝ) :
    let out := referenceLoader p M A q0 (roundData records returned) work heads initFlag
    let start : Machine.Config q m :=
      ⟨q0, [], (List.ofFn bits).map (RobustCodeStackDecode.symbol hm)⟩
    let next := Machine.step M start
    out.readBits = (List.ofFn bits).reverse ∧
    out.installed = ⟨Machine.encodeConfig start, .idle, DecodedMachineHandoff.accepted A q0,
      fun _ => 0, fun _ => 0, initFlag, 1⟩ ∧
    out.firstPass = (true, ⟨Machine.encodeConfig next, .idle, DecodedMachineHandoff.accepted A next.state,
      fun _ => 0, fun _ => 0, initFlag, 1⟩) :=
  ReferenceMomentLoader.referenceLoader_spec hm p M A q0 bits _ _ (roundData records returned)
    (fun _ => roundDataBounds L eps K c θ heps hK seed bits evaluated returns) work heads initFlag

/-- The empty exit requires no capture, query, or coefficient row. -/
theorem emptyLoader_spec {q m w t : ℕ} (hm : 2 ≤ m) (p : ℕ) (M : Machine.Program q m)
    (A : Finset (Fin q)) (q0 : Fin q) (work : Fin w → ℝ) (heads : Fin t → ℕ) (initFlag : ℝ) :
    let out := referenceLoader p M A q0 (Fin.elim0 : Fin 0 → RoundData) work heads initFlag
    let start : Machine.Config q m := ⟨q0, [], []⟩
    let next := Machine.step M start
    out.readBits = [] ∧
    out.installed = ⟨Machine.encodeConfig start, .idle, DecodedMachineHandoff.accepted A q0,
      fun _ => 0, fun _ => 0, initFlag, 1⟩ ∧
    out.firstPass = (true, ⟨Machine.encodeConfig next, .idle, DecodedMachineHandoff.accepted A next.state,
      fun _ => 0, fun _ => 0, initFlag, 1⟩) := by
  simpa using ReferenceMomentLoader.referenceLoader_spec (n := 0) hm p M A q0 Fin.elim0 Fin.elim0 Fin.elim0
    Fin.elim0 (fun h => (Nat.lt_irrefl 0 h).elim) work heads initFlag

end Coconut.SourcedReferenceLoader
