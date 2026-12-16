import PEB4CompactEOSDriver

/-! B.4 and K.2: a rationally computed floor for the compact PE precision schedule. -/
namespace CoconutDecember.PEB4ComputablePrecision

open scoped BigOperators
open I4 J5 PEFixedMachine PEB4CompactRuleWiring PEB4CompactEOSDriver
open PERunInductionStep PERunTailStability PERunPrecision PERunUniformSchedule
open PERunEOSBase PERunFromEOS PERunStack PERunTrajectory PERunWeighted PEObservation

variable {q m k n : ℕ} {Q Γ : Type*}

private def dimBound (q m : ℕ) : ℚ := ((width q m + width q m : ℕ) : ℚ) + 1

private theorem sqrt_dim_le (q m : ℕ) :
    Real.sqrt (width q m + width q m : ℕ) ≤ (dimBound q m : ℝ) := by
  rw [dimBound, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  let d : ℝ := ((width q m + width q m : ℕ) : ℝ)
  change Real.sqrt d ≤ d+1
  have hd : 0 ≤ d := by unfold d; positivity
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg d]⟩

private def headBound (program : Program q m) : ℚ :=
  let a := (model program).plan
  let W := PEGeometricNumeric.weights a.hp a.r
  matrixBound W.WV + 2 * matrixBound W.WK

private theorem headBound_nonneg (program : Program q m) : 0 ≤ headBound program := by
  unfold headBound
  exact add_nonneg (matrixBound_nonneg _) (mul_nonneg (by norm_num) (matrixBound_nonneg _))

private def inputBound (program : Program q m) : ℚ :=
  let mdl := model program
  |exactCleanupGain mdl.eps (mdl.stages.map Prod.fst)| *
    (1 + 2 * dimBound q m * headBound program)

private def roundBound (program : Program q m) : ℚ :=
  let mdl := model program
  |exactCleanupGain mdl.eps (mdl.stages.map Prod.fst)| *
    (dimBound q m * 2 * (2 + 2 * (mdl.plan.r : ℚ))) +
    |roundCleanupGain mdl.eps (mdl.stages.map Prod.fst)|

private theorem inputBound_nonneg (program : Program q m) : 0 ≤ inputBound program := by
  have := headBound_nonneg program
  unfold inputBound dimBound
  positivity

private theorem roundBound_nonneg (program : Program q m) : 0 ≤ roundBound program := by
  unfold roundBound dimBound
  positivity

private theorem inputGain_le (program : Program q m) :
    (model program).inputGain ≤ (inputBound program : ℝ) := by
  have hh : 0 ≤ (headBound program : ℝ) := by exact_mod_cast headBound_nonneg program
  have hg : PERunHeadStability.headGain (model program).plan.hp (model program).plan.r 1 =
      (headBound program : ℝ) := by
    simp [PERunHeadStability.headGain, headBound]
  unfold RowModel.inputGain inputBound
  simp only [Rat.cast_mul, Rat.cast_abs, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
  rw [hg]
  have h := sqrt_dim_le q m
  exact mul_le_mul (le_abs_self _) (by gcongr) (by positivity) (abs_nonneg _)

private theorem roundGain_le (program : Program q m) :
    (model program).roundGain ≤ (roundBound program : ℝ) := by
  unfold RowModel.roundGain roundBound
  simp only [Rat.cast_mul, Rat.cast_abs, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast]
  have h := sqrt_dim_le q m
  exact add_le_add (mul_le_mul (le_abs_self _) (by gcongr) (by positivity) (abs_nonneg _))
    (le_abs_self _)

def deltaBound (program : Program q m) : ℚ := inputBound program * dimBound q m + roundBound program

def etaBound (program : Program q m) : ℚ :=
  1 + dimBound q m * |(model program).gain| * deltaBound program

private theorem deltaBound_nonneg (program : Program q m) : 0 ≤ deltaBound program := by
  have := inputBound_nonneg program
  have := roundBound_nonneg program
  unfold deltaBound dimBound
  positivity

private theorem etaBound_nonneg (program : Program q m) : 0 ≤ etaBound program := by
  have := deltaBound_nonneg program
  unfold etaBound dimBound
  positivity

theorem cleanupEnvelope_le (program : Program q m) :
    cleanupEnvelope (model program).inputGain (model program).roundGain (width q m) ≤
      (deltaBound program : ℝ) := by
  have hi : 0 ≤ (inputBound program : ℝ) := by exact_mod_cast inputBound_nonneg program
  have hr : 0 ≤ (roundBound program : ℝ) := by exact_mod_cast roundBound_nonneg program
  have hs := sqrt_dim_le q m
  push_cast at hs
  unfold cleanupEnvelope deltaBound
  push_cast
  exact add_le_add
    (mul_le_mul (max_le hi (inputGain_le program)) hs
      (Real.sqrt_nonneg _) hi)
    (max_le hr (roundGain_le program))

theorem outputEnvelope_le (program : Program q m) :
    outputEnvelope (model program).inputGain (model program).roundGain (width q m)
      (model program).gain (model program).eps ≤ (etaBound program : ℝ) := by
  have hε : (model program).eps = 1 := rfl
  have h := cleanupEnvelope_le program
  have hs := sqrt_dim_le q m
  have hc := cleanupEnvelope_nonneg (model program).inputGain (model program).roundGain (width q m)
  have hd : 0 ≤ (dimBound q m : ℝ) * |((model program).gain : ℝ)| := by
    unfold dimBound
    positivity
  unfold outputEnvelope etaBound
  rw [hε, Rat.cast_one, Real.sqrt_one, div_one]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_one, Rat.cast_abs]
  gcongr

def radiusQ (m : ℕ) : ℚ := PETargetDetect.buffer m / (2 * PETargetDetect.stackBase m)

theorem cast_radiusQ (m : ℕ) : (radiusQ m : ℝ) = PERunStep.stackRadius m := by
  unfold radiusQ PERunStep.stackRadius PETargetDetect.buffer PETargetDetect.stackCap
    PETargetDetect.stackBase
  push_cast
  rfl

theorem radiusQ_pos (m : ℕ) : 0 < radiusQ m := by
  have h : (0 : ℝ) < (radiusQ m : ℝ) := (cast_radiusQ m).symm ▸ PERunStep.stackRadius_pos m
  exact_mod_cast h

private def plateau (program : Program q m) : ℚ :=
  1 / (64 * (((layout program).controls.card : ℕ) : ℚ) + 64)

private theorem plateau_pos (program : Program q m) : 0 < plateau program := by
  unfold plateau
  positivity

private def runTolerance (m : ℕ) : ℚ := radiusQ m / 4

/-- Dyadic guards for the cleanup plateau, post-write error, and discounted RUN charges. -/
def runCoefficient (program : Program q m) : ℕ :=
  let B : ℚ := PETargetDetect.stackBase m
  max (guardBits (2 * deltaBound program / plateau program))
    (max (guardBits (8 * etaBound program))
      (guardBits (max (2*B^2) (32 * etaBound program * B^4 / runTolerance m))))

private theorem mul_dyadic_le {N tol : ℝ} {a : ℕ} (htol : 0 < tol)
    (h : N / tol ≤ (2 : ℝ)^a) : N * (1 / (2 : ℝ)^a) ≤ tol := by
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  simpa only [mul_comm tol] using (div_le_iff₀ htol).mp h

theorem run_precise (program : Program q m) (a : ℕ) (ha : runCoefficient program ≤ a) :
    (modelAt program a).Precise := by
  have hv := model_valid program
  have hδ : guardBits (2 * deltaBound program / plateau program) ≤ a :=
    (le_max_left _ _).trans ha
  have hη : guardBits (8 * etaBound program) ≤ a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have hδpow : 2 * (deltaBound program : ℝ) / (plateau program : ℝ) ≤ (2 : ℝ)^a := by
    exact_mod_cast (guardBits_le_iff _ _).mp hδ
  have hηpow : 8 * (etaBound program : ℝ) ≤ (2 : ℝ)^a := by
    exact_mod_cast (guardBits_le_iff _ _).mp hη
  have hδpos : 0 < (plateau program : ℝ) := by exact_mod_cast plateau_pos program
  have hδnonneg : 0 ≤ (deltaBound program : ℝ) := by exact_mod_cast deltaBound_nonneg program
  have hηnonneg : 0 ≤ (etaBound program : ℝ) := by exact_mod_cast etaBound_nonneg program
  intro n i γ hγ hγsq
  have he : (modelAt program a).eps = 1 := rfl
  rw [he, Rat.cast_one] at hγsq
  have hinv : γ⁻¹ ≤ 2 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < γ⁻¹ + 2 by linarith)]
  have hscale : (1/2 : ℝ) ≤ γ := by
    have h := mul_le_mul_of_nonneg_right hinv hγ.le
    rw [inv_mul_cancel₀ hγ.ne'] at h
    linarith
  let S := rowErrorUnit a n (i-1) + rowErrorUnit a n i
  have hS0 : 0 ≤ S := add_nonneg (rowErrorUnit_nonneg ..) (rowErrorUnit_nonneg ..)
  have hS : S ≤ 2 * (1 / (2 : ℝ)^a) := by
    have h := add_le_add (rowErrorUnit_le a a n (i-1) le_rfl) (rowErrorUnit_le a a n i le_rfl)
    dsimp only [S]
    linarith only [h]
  have hmargin : (plateau program : ℝ) ≤ γ / (32 * (((layout program).controls.card : ℝ)+1)) := by
    calc
      _ = (1/2 : ℝ) / (32 * (((layout program).controls.card : ℝ)+1)) := by
        unfold plateau
        push_cast
        rw [div_div]
        congr 1
        ring
      _ ≤ _ := div_le_div_of_nonneg_right hscale (by positivity)
  have hbudget := mul_dyadic_le hδpos hδpow
  have hwrite : (2 * (etaBound program : ℝ)) * (1 / (2 : ℝ)^a) ≤ 1/4 := by
    apply mul_dyadic_le (by norm_num)
    linarith only [hηpow]
  change cleanupDelta (model program).inputGain (model program).roundGain (width q m) a n i ≤ _ ∧
    cleanupEta (width q m) a n i ((model program).plan.C i)
      ((model program).plan.M i (model program).last) (model program).gain (model program).eps
      (cleanupDelta (model program).inputGain (model program).roundGain (width q m) a n i) ≤ 1/4
  constructor
  · calc
      _ ≤ cleanupEnvelope (model program).inputGain (model program).roundGain (width q m) * S :=
        cleanup_delta_le ..
      _ ≤ (deltaBound program : ℝ) * S :=
        mul_le_mul_of_nonneg_right (cleanupEnvelope_le program) hS0
      _ ≤ (2 * (deltaBound program : ℝ)) * (1 / (2 : ℝ)^a) := by
        rw [mul_comm 2 (deltaBound program : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left hS hδnonneg
      _ ≤ _ := hbudget.trans hmargin
  · calc
      _ ≤ outputEnvelope (model program).inputGain (model program).roundGain (width q m)
            (model program).gain (model program).eps * S :=
        cleanup_eta_le _ _ _ _ _ _ _ _ _ _ (hv.budget i) (hv.layerBudget i _)
      _ ≤ (etaBound program : ℝ) * S :=
        mul_le_mul_of_nonneg_right (outputEnvelope_le program) hS0
      _ ≤ (2 * (etaBound program : ℝ)) * (1 / (2 : ℝ)^a) := by
        rw [mul_comm 2 (etaBound program : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left hS hηnonneg
      _ ≤ _ := hwrite

theorem run_charge_sum (program : Program q m) (a n I t : ℕ)
    (ha : runCoefficient program ≤ a) (hI : n+2 ≤ I) :
    (∑ j ∈ Finset.range t, weightedCharge (modelAt program a) n I j) ≤
      PERunStep.stackRadius m / 4 := by
  let B : ℝ := PETargetDetect.stackBase m
  let E : ℝ := etaBound program
  let u : ℝ := 1 / (2 : ℝ)^a
  let tol : ℝ := runTolerance m
  have htol : 0 < tol := by
    unfold tol runTolerance
    exact_mod_cast div_pos (radiusQ_pos m) (by norm_num : (0 : ℚ) < 4)
  have hB : 1 ≤ B := by
    unfold B PETargetDetect.stackBase
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hE : 0 ≤ E := by
    unfold E
    exact_mod_cast etaBound_nonneg program
  have hguard : guardBits (max (2*(PETargetDetect.stackBase m : ℚ)^2)
      (32*etaBound program*(PETargetDetect.stackBase m : ℚ)^4/runTolerance m)) ≤ a :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  have hBpow : 2*B^2 ≤ (2 : ℝ)^a := by
    have h := (le_max_left _ _).trans ((guardBits_le_iff _ _).mp hguard)
    unfold B
    simpa only [PETargetDetect.stackBase, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast, Rat.cast_pow] using (Rat.cast_le (K := ℝ)).mpr h
  have hEp : 32*E*B^4/tol ≤ (2 : ℝ)^a := by
    have h := (le_max_right _ _).trans ((guardBits_le_iff _ _).mp hguard)
    simp only [E, B, tol]
    simpa only [PETargetDetect.stackBase, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
      Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_pow] using (Rat.cast_le (K := ℝ)).mpr h
  have hdecay : B^2 * u ≤ 1/2 := by
    dsimp only [u]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith only [hBpow]
  have hu0 : 0 ≤ u := by unfold u; positivity
  have hu1 : u ≤ 1 := by
    unfold u
    exact (div_le_self zero_le_one (one_le_pow₀ (by norm_num))).trans_eq rfl
  have hu4 : u^4 ≤ u := by
    simpa only [pow_one] using pow_le_pow_of_le_one hu0 hu1 (show 1 ≤ (4 : ℕ) by decide)
  have hsum := weighted_dyadic_sum_le B hB a n I t hI hdecay
  have hv := (model program).withPrecision_valid (model_valid program) a
  have htolEq : tol = PERunStep.stackRadius m / 4 := by
    unfold tol runTolerance
    simp only [Rat.cast_div, Rat.cast_ofNat, cast_radiusQ]
  rw [← htolEq]
  calc
    _ ≤ ∑ j ∈ Finset.range t, 8*E *
        (B^(n+2*j+4) * (rowErrorUnit a n (I+j) + rowErrorUnit a n (I+j+1))) := by
      apply Finset.sum_le_sum
      intro j _
      apply (weightedCharge_le (modelAt program a) hv n I j).trans
      have henv := outputEnvelope_le program
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left henv (by norm_num))
        (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _)
          (add_nonneg (rowErrorUnit_nonneg ..) (rowErrorUnit_nonneg ..)))
    _ = 8*E * (∑ j ∈ Finset.range t,
        B^(n+2*j+4) * (rowErrorUnit a n (I+j) + rowErrorUnit a n (I+j+1))) :=
      (Finset.mul_sum ..).symm
    _ ≤ 8*E * (4*B^4*u^4) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (32*E*B^4)*u^4 := by ring
    _ ≤ (32*E*B^4)*u := mul_le_mul_of_nonneg_left hu4 (by positivity)
    _ ≤ tol := mul_dyadic_le htol hEp

def eosTolerance (program : Program q m) : ℚ :=
  min (PEEOSMargins.handoffTarget (model program).eps (layout program).controls.card) (radiusQ m/32)

theorem eosTolerance_pos (program : Program q m) : 0 < eosTolerance program := by
  have hv := model_valid program
  exact lt_min (PEEOSMargins.handoffTarget_bounds _ _ _ hv.epsilon le_rfl).1
    (div_pos (radiusQ_pos m) (by norm_num))

def eosCoefficient (program : Program q m) : ℕ :=
  PEB4EOSCleanEntry.requiredPrecision (model program) (initialControl program).val (eosTolerance program)

/-- Compute a sufficient coefficient from the finite model alone. -/
def coefficient (program : Program q m) : ℕ := max (eosCoefficient program) (runCoefficient program)

theorem certified_at_coefficient (program : Program q m) (hm : 2 ≤ m) (a : ℕ)
    (ha : coefficient program ≤ a) (input : Fin n → Bool) :
    Certified (modelAt program a) (table program) (initialControl program) hm input := by
  let mdl := modelAt program a
  let q₀ := initialControl program
  let R := PERunStep.stackRadius m
  let B : ℝ := PETargetDetect.stackBase m
  let tol := eosTolerance program
  have htol := eosTolerance_pos program
  have htolCap : tol ≤ PEEOSMargins.handoffTarget mdl.eps (layout program).controls.card :=
    min_le_left _ _
  have htolRadius : (tol : ℝ) ≤ R/32 := by
    have h : tol ≤ radiusQ m/32 := min_le_right _ _
    simpa only [Rat.cast_div, Rat.cast_ofNat, cast_radiusQ, R] using (Rat.cast_le (K := ℝ)).mpr h
  have hB : 1 ≤ B := by
    unfold B PETargetDetect.stackBase
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hSeedBound : 8*(tol:ℝ)/B^4 ≤ R/4 := by
    calc
      _ ≤ 8*(tol:ℝ) := div_le_self (by positivity) (one_le_pow₀ hB)
      _ ≤ R/4 := by linarith only [htolRadius]
  have hv := model_valid program
  have hv' := (model program).withPrecision_valid hv a
  have hRun : runCoefficient program ≤ a := (le_max_right _ _).trans ha
  have hp := run_precise program a hRun
  obtain ⟨hInit, hRunSlots⟩ := eos_required_slots hv.phase q₀.property
  have hfloor : PEB4EOSCleanEntry.requiredPrecision mdl q₀.val tol ≤ mdl.plan.a :=
    (le_max_left _ _).trans ha
  obtain ⟨hs, hh, _, hseed⟩ := eos_run_base mdl hv' q₀.val q₀.property
    (modelAt_compatible program a) hm input tol htol htolCap hInit hRunSlots hfloor
  let right := inputStack hm input
  let x := eosValue mdl q₀.val input
  let past := eosCache mdl input
  have hlen : right.length ≤ n+2 := by simp [right, inputStack]
  have hbudget (t : ℕ) :
      R/4 + ∑ j ∈ Finset.range t, weightedCharge mdl n (n+2) j ≤ R/2 := by
    have h := run_charge_sum program a n (n+2) t hRun le_rfl
    linarith only [h]
  have htrace := trajectory_runs mdl hv' hp (table program) q₀ [] right n (n+2) x past hs hh
    (by simp) hlen (R/4) (weightedCharge mdl n (n+2)) (hseed.trans hSeedBound)
    (fun _ => le_rfl) (fun t => (hbudget t).trans (by linarith [PERunStep.stackRadius_pos m]))
  have hz (t : ℕ) : PERunCachedWrite.SourceZero (fromEOS mdl q₀.val input t).1 := (htrace t).1.zeros
  have hh' (t : ℕ) : PERunCachedWrite.Valid mdl.plan.hp (fromEOS mdl q₀.val input t).2 :=
    (htrace t).2.1
  refine ⟨fun t => ⟨(htrace t).1, hh' t, (htrace t).2.2.trans (hbudget t)⟩,
    fun t => trajectory_birth mdl n (n+2) t x past (hz t) (hh' t),
    trajectory_keeps_handoff_cached mdl n (n+2) x past hz hh', ?_⟩
  intro H low high hlo hgap hhi
  exact trajectory_deadline mdl (table program) q₀ [] right n H x past (feedbackRows mdl q₀.val input)
    low high hlo hgap hhi (fun t _ => feedbackRows_at mdl q₀.val input t) (fun t _ => (htrace t).1)

theorem machine_first_accept [DecidableEq Γ] (machine : Machine Q Γ)
    (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k) (input : Fin n → Bool)
    (H t : ℕ) (high : ℚ) (hpos : 0 < high) (hhi : high ≤ 1/4) :
    let program := machine.compileWith eQ eΓ
    let a := coefficient program
    run program a input high (H+1) = .accepted (stateAt program a input t) ↔
      t ≤ H ∧ (machine.run (machine.start input) t).state ∈ machine.accepting ∧
        ∀ j < t, (machine.run (machine.start input) j).state ∉ machine.accepting := by
  let program := machine.compileWith eQ eΓ
  let a := coefficient program
  have hm : 2 ≤ k+2 := by omega
  have cert := certified_at_coefficient program hm a le_rfl input
  have h := PEB4UnboundedDriver.driver_first_accept (modelAt program a)
    (table program) (initialControl program) (modelAt_compatible program a)
    hm input cert H high hpos hhi t
  have href (j : ℕ) := reference_accepting_iff machine eQ eΓ input j
  exact h.trans ⟨fun ⟨ht, hhit, hmiss⟩ =>
    ⟨ht, (href t).mp hhit, fun j hj hacc => hmiss j hj ((href j).mpr hacc)⟩,
    fun ⟨ht, hhit, hmiss⟩ =>
    ⟨ht, (href t).mpr hhit, fun j hj hacc => hmiss j hj ((href j).mp hacc)⟩⟩

theorem machine_no_accept [DecidableEq Γ] (machine : Machine Q Γ)
    (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k) (input : Fin n → Bool)
    (low high : ℚ) (hlo : 0 ≤ low) (hgap : low < high) (hhi : high ≤ 1/4)
    (hnever : ∀ t, (machine.run (machine.start input) t).state ∉ machine.accepting)
    (checks : ℕ) :
    let program := machine.compileWith eQ eΓ
    let a := coefficient program
    run program a input high checks = .running (stateAt program a input checks) ∧
      readout (layout program) (stateAt program a input checks).row.1 ≤ low := by
  let program := machine.compileWith eQ eΓ
  let a := coefficient program
  let mdl := modelAt program a
  let q₀ := (initialControl program).val
  let compat := modelAt_compatible program a
  have hm : 2 ≤ k+2 := by omega
  have cert := certified_at_coefficient program hm a le_rfl input
  have low_at (t : ℕ) : readout (layout program) (stateAt program a input t).row.1 ≤ low := by
    have h := (cert.accept t low high hlo hgap hhi).2
      (fun j _ hj => hnever j ((reference_accepting_iff machine eQ eΓ input j).mp hj)) t le_rfl
    simpa only [feedbackRows_at, stateAt, PEB4UnboundedDriver.stateAt,
      PEB4IteratedFeedback.execFromEOS_eq] using h
  refine ⟨?_, low_at checks⟩
  cases checks with
  | zero => rfl
  | succ H =>
    have hnone : PEB4IteratedFeedback.execFirstAccepted mdl q₀ input compat H high = none :=
      (PEB4IteratedFeedback.execFirstAccepted_none mdl q₀ input compat H high).2
        (fun t _ => (low_at t).trans_lt hgap)
    change PEB4UnboundedDriver.runFor mdl compat high (H+1)
      (PEB4UnboundedDriver.start mdl q₀ input compat) = _
    rw [PEB4UnboundedDriver.runPrefix_eq, hnone]
    rfl

theorem machine_recognizes [DecidableEq Γ] (machine : Machine Q Γ)
    (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k) (input : Fin n → Bool)
    (high : ℚ) (hpos : 0 < high) (hhi : high ≤ 1/4) :
    let program := machine.compileWith eQ eΓ
    (∃ checks state, run program (coefficient program) input high checks = .accepted state) ↔
      ∃ t, (machine.run (machine.start input) t).state ∈ machine.accepting := by
  classical
  constructor
  · rintro ⟨checks, state, h⟩
    by_contra! hnever
    rw [(machine_no_accept machine eQ eΓ input 0 high le_rfl hpos hhi hnever checks).1] at h
    cases h
  · intro h
    let t := Nat.find h
    exact ⟨t+1, _, (machine_first_accept machine eQ eΓ input t t high hpos hhi).2
      ⟨le_rfl, Nat.find_spec h, fun j hj => Nat.find_min h hj⟩⟩

end CoconutDecember.PEB4ComputablePrecision
