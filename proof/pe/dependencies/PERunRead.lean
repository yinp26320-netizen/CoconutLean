import PETargetTail
import PECleanRead
import PERunHeadStability
import PERunStep

/-! B.4's exact first block on a paired cleaned generated input. The
observation values may come from an arbitrary admitted frozen history. -/
namespace CoconutDecember.PERunRead
open A7 PEEOSReferenceLoad PEBirthRange PETargetTail I4 I10
open scoped BigOperators
variable {p : ℕ}

noncomputable def observation (hp : 5 ≤ p) (uN uB : ℝ) : V p :=
  observations (obsNSlot hp) (obsBSlot hp) uN uB

theorem observation_moment [NeZero p] (hp : 5 ≤ p) (uN uB : ℝ)
    (hN : uN ∈ Set.Icc (0:ℝ) 1) (hB : uB ∈ Set.Icc (0:ℝ) 1) :
    halfMoment (observation hp uN uB) ≤ 1 := by
  apply halfMoment_le_one
  intro j
  have hn : obsNSlot hp ≠ obsBSlot hp := by
    intro h
    have eq := congrArg Fin.val h
    norm_num [obsNSlot, obsBSlot] at eq
  by_cases hj : j = obsNSlot hp
  · subst j
    rw [observation, obs_at_N _ _ hn, abs_of_nonneg hN.1]
    exact hN.2
  · by_cases hk : j = obsBSlot hp
    · subst j
      rw [observation, obs_at_B _ _ hn, abs_of_nonneg hB.1]
      exact hB.2
    · rw [observation, obs_off _ _ _ hj hk, abs_zero]
      exact zero_le_one

noncomputable def residual (hp : 5 ≤ p) (s : V p) (κ shift uN uB : ℝ) : V (p+p) :=
  fun i => pair (κ • s + observation hp uN uB) i + shift

private theorem observation_off (hp : 5 ≤ p) (uN uB : ℝ) (j : Fin p)
    (hj : ¬ j.val < 5) : observation hp uN uB j = 0 := by
  have hN : j ≠ obsNSlot hp := by
    intro h
    subst j
    exact hj (by norm_num [obsNSlot])
  have hB : j ≠ obsBSlot hp := by
    intro h
    subst j
    exact hj (by norm_num [obsBSlot])
  exact obs_off _ _ _ hN hB uN uB

theorem observation_disjoint (hp : 5 ≤ p) (s : V p) (uN uB : ℝ)
    (hclear : ∀ j : Fin p, j.val < 5 → s j = 0) :
    ∀ j, s j * observation hp uN uB j = 0 := by
  intro j
  by_cases hj : j.val < 5
  · rw [hclear _ hj, zero_mul]
  · rw [observation_off hp _ _ _ hj, mul_zero]

/-- Concrete B.21 first read block. The exact two norms, old EOS-only
gate, read-slot projection and common shift produce (B.27). The logical
program row, including both stack ratios, is preserved. -/
theorem generated_read_exact [NeZero p] (hp : 5 ≤ p) (s : V p) (eps K m κ shift uN uB : ℝ)
    (t0 rs : V p) (hclear : ∀ j : Fin p, j.val < 5 → s j = 0)
    (he : 0 < eps) (hK : 0 < K) (hκ : 0 < κ) :
    ∃ κ' : ℝ, 0 < κ' ∧
      PldrLlm.lnEps eps (fun _ => 1) (fun _ => 0)
        (loadResidual hp K m t0 rs
          (PldrLlm.lnEps eps (fun _ => 1) (fun _ => 0) (residual hp s κ shift uN uB))) =
        κ' • pair s ∧
      κ'⁻¹ ^ 2 = halfMoment s + eps / K^2 *
        (halfMoment s + (halfMoment (observation hp uN uB) + eps)*κ⁻¹^2) := by
  let obs := observation hp uN uB
  let v : V p := fun j => s j + κ⁻¹ * obs j
  let a := scale eps 1 κ (halfMoment v)
  let out := scale eps 1 (scale eps K κ (halfMoment v)) (halfMoment s)
  have hm (x : V p) : 0 ≤ halfMoment x := by unfold halfMoment; positivity
  have hpos (g z μ : ℝ) (hg : 0 < g) (hz : 0 < z) (hμ : 0 ≤ μ) :
      0 < scale eps g z μ := by
    unfold scale
    positivity
  have ha := hpos 1 κ (halfMoment v) zero_lt_one hκ (hm v)
  have ho : 0 < out := hpos 1 _ _ zero_lt_one (hpos K κ _ hK hκ (hm v)) (hm s)
  have hv : κ • v = κ • s + obs := by
    funext j
    change κ * (s j + κ⁻¹ * obs j) = κ * s j + obs j
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
  have hpair (x : V p) (z : ℝ) : pair (z • x) = z • pair x := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [pair, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_neg]
  have hln : PldrLlm.lnEps eps (fun _ => 1) (fun _ => 0) (residual hp s κ shift uN uB) =
      a • pair v := by
    have hres : residual hp s κ shift uN uB = fun i => κ * pair v i + shift := by
      change (fun i => pair (κ • s + obs) i + shift) = _
      rw [← hv, hpair]
      rfl
    rw [hres]
    exact paired_layerNorm_shift v eps 1 κ shift
  have heos : v (eosSlot hp) = 0 := by
    have hn : eosSlot hp ≠ obsNSlot hp := by
      intro h
      have eq := congrArg Fin.val h
      norm_num [eosSlot, obsNSlot] at eq
    have hb : eosSlot hp ≠ obsBSlot hp := by
      intro h
      have eq := congrArg Fin.val h
      norm_num [eosSlot, obsBSlot] at eq
    have hc : s (eosSlot hp) = 0 := hclear _ (by norm_num [eosSlot])
    simp [v, obs, observation, hc, obs_off _ _ _ hn hb]
  have hmap : logical (loadA p) (loadC hp) (loadD m t0 rs) v = s := by
    rw [B19_matrix, heos]
    funext j
    rw [generated_B19]
    by_cases hj : j.val < 5
    · simp [transient, hj, hclear _ hj]
    · simp [transient, hj, v, obs, observation_off hp _ _ _ hj]
  have hgain : K*a = scale eps K κ (halfMoment v) := by unfold a scale; ring
  refine ⟨out, ho, ?_, PECleanRead.readScale_B27 s obs eps K κ he hK hκ
    (observation_disjoint hp s uN uB hclear)⟩
  rw [hln, ← hpair, B22_physical, logical_nonneg_smul _ _ _ _ a ha.le, hmap, hpair, smul_smul, hgain]
  exact paired_layerNorm s eps 1 (scale eps K κ (halfMoment v))

/-- A.7's numerical slack under a single fixed gain. Use observation
moment zero for pure computation, and at most one for the clean read. -/
theorem inverse_square_margin (eps K μout μin μobs c : ℝ)
    (he : 0 < eps) (hK : 0 < K) (hOut : μout ≤ 2) (hIn : μin ≤ 2)
    (hObs : μobs ≤ 1) (hc : 0 ≤ c) (hcin : c ≤ 16)
    (hgain : eps * (2+16*(1+eps)) ≤ K^2) :
    μout + eps / K^2 * (μin + (μobs+eps)*c) ≤ 3 := by
  have hterm : μin + (μobs+eps)*c ≤ 2+16*(1+eps) := by
    have hmul := mul_le_mul (add_le_add_right hObs eps) hcin hc (show 0 ≤ eps+1 by positivity)
    linarith
  have hprod :
      eps / K^2 * (μin + (μobs+eps)*c) ≤ 1 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < K^2)).2
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left hterm he.le).trans hgain
  linarith

/-- The exact active head on a cleaned comparison row reads bounded
values on the actual history and appends an exactly zero value today. -/
theorem frozen_observations {N : ℕ} (hp : 5 ≤ p) (r : ℕ) (hr : 0 < r) (hsq : p = r^2)
    (past : Fin N → KV p p) (s : V p) (κ shift : ℝ)
    (hclear : ∀ j : Fin p, j.val < 5 → s j = 0)
    (hpast : ∀ j, PEGeometricNumeric.Good (by omega : 3 ≤ p) (past j).value) :
    let h := PERunHeadStability.activeHead (by omega : 3 ≤ p) r past (WithLp.toLp 2 (κ • pair s)) shift
    h (PEGeometricNumeric.digitLane (by omega : 3 ≤ p)) ∈ Set.Icc (0:ℝ) 1 ∧
      h (PEGeometricNumeric.bosLane (by omega : 3 ≤ p)) ∈ Set.Icc (0:ℝ) 1 := by
  let h₃ : 3 ≤ p := by omega
  let x : EuclideanSpace ℝ (Fin (p+p)) := WithLp.toLp 2 (κ • pair s)
  let z := PERunHeadStability.shifted x shift
  let vals := PERunHeadStability.appendedValues h₃ r past z
  let scores := fun j => PERunHeadStability.appendedKeys h₃ r past z j (PEGeometricNumeric.digitLane h₃)
  let dn := PEGeometricNumeric.digitLane h₃
  let db := PEGeometricNumeric.bosLane h₃
  have hz : vals (Fin.last N) = 0 := by
    ext j
    change (WithLp.ofLp (vals (Fin.last N))) j = 0
    have hv := PERunHeadStability.current_value_apply h₃ r x shift j
    dsimp only at hv
    have hd : halfDiff (WithLp.ofLp x) (PEGeometricNumeric.digitSlot h₃) = 0 := by
      change halfDiff (κ • pair s) (PEGeometricNumeric.digitSlot h₃) = 0
      rw [halfDiff_scaled_pair]
      have hz := hclear (PEGeometricNumeric.digitSlot h₃) (by norm_num [PEGeometricNumeric.digitSlot])
      simp only [Pi.smul_apply, smul_eq_mul, hz, mul_zero]
    have hb : halfDiff (WithLp.ofLp x) (PEGeometricNumeric.bosSlot h₃) = 0 := by
      change halfDiff (κ • pair s) (PEGeometricNumeric.bosSlot h₃) = 0
      rw [halfDiff_scaled_pair]
      have hz := hclear (PEGeometricNumeric.bosSlot h₃) (by norm_num [PEGeometricNumeric.bosSlot])
      simp only [Pi.smul_apply, smul_eq_mul, hz, mul_zero]
    simp only [vals, PERunHeadStability.appendedValues, Fin.snoc_last]
    change (WithLp.ofLp (affineProjection (PEGeometricNumeric.weights h₃ r).WV
      (PEGeometricNumeric.weights h₃ r).bV (WithLp.ofLp z))) j = (0:ℝ)
    simp only [hd, hb, ite_self] at hv
    exact hv
  have hi (j : Fin (N+1)) : vals j dn ∈ Set.Icc (0:ℝ) 1 ∧ vals j db ∈ Set.Icc (0:ℝ) 1 := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [hz]
      norm_num
    · have hk := (PERunHeadStability.appended_old h₃ r past z k).2
      change vals k.castSucc = _ at hk
      rw [hk]
      change ((past k).value dn : ℝ) ∈ Set.Icc (0:ℝ) 1 ∧
        ((past k).value db : ℝ) ∈ Set.Icc (0:ℝ) 1
      have hg := hpast k
      change (0 ≤ ((past k).value dn : ℝ)) ∧ (0 ≤ ((past k).value db : ℝ)) ∧
        ((past k).value dn : ℝ) + ((past k).value db : ℝ) ≤ 1 at hg
      exact ⟨⟨hg.1, by linarith [hg.2.1,hg.2.2]⟩, ⟨hg.2.1, by linarith [hg.1,hg.2.2]⟩⟩
  have hout (i : Fin p) (hb : ∀ j, vals j i ∈ Set.Icc (0:ℝ) 1) :
      PERunHeadStability.activeHead h₃ r past x shift i ∈ Set.Icc (0:ℝ) 1 := by
    rw [PERunHeadStability.activeHead_eq h₃ r hr hsq]
    change (WithLp.ofLp (mixture (PldrLlm.softmax scores) vals)) i ∈ Set.Icc (0:ℝ) 1
    simp only [mixture, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact PECleanRead.readChannel_mem scores (fun j => vals j i) hb
  exact ⟨hout dn (fun j => (hi j).1), hout db (fun j => (hi j).2)⟩

/-- B.27 for the concrete B.21 weights and the actual B.7 residual
using the same frozen history. All scale effects of the read are kept. -/
theorem generated_read_frozen {N : ℕ} [NeZero p] (hp : 5 ≤ p) (r : ℕ)
    (past : Fin N → KV p p) (s : V p) (κ shift : ℝ) (eps K m : ℚ)
    (t0 rs : Fin p → ℚ) (hclear : ∀ j : Fin p, j.val < 5 → s j = 0)
    (he : 0 < eps) (hK : 0 < K) (hκ : 0 < κ) :
    let x : EuclideanSpace ℝ (Fin (p+p)) := WithLp.toLp 2 (κ • pair s)
    let h := PERunHeadStability.activeHead (by omega : 3 ≤ p) r past x shift
    let uN := h (PEGeometricNumeric.digitLane (by omega : 3 ≤ p))
    let uB := h (PEGeometricNumeric.bosLane (by omega : 3 ≤ p))
    let W := PEFirstLayerWeights.weights hp r K m t0 rs
    ∃ κ' : ℝ, 0 < κ' ∧
      exactLayerTail W (LayerBiases.zero _) eps (PERunHeadStability.firstResidual hp r past x shift) =
        WithLp.toLp 2 (κ' • pair s) ∧
      κ'⁻¹^2 = halfMoment s + (eps : ℝ) / (K : ℝ)^2 *
        (halfMoment s + (halfMoment (observation hp uN uB) + eps)*κ⁻¹^2) := by
  dsimp only
  let x : EuclideanSpace ℝ (Fin (p+p)) := WithLp.toLp 2 (κ • pair s)
  let h := PERunHeadStability.activeHead (by omega : 3 ≤ p) r past x shift
  let uN := h (PEGeometricNumeric.digitLane (by omega : 3 ≤ p))
  let uB := h (PEGeometricNumeric.bosLane (by omega : 3 ≤ p))
  have hr : PERunHeadStability.firstResidual hp r past x shift =
      WithLp.toLp 2 (residual hp s κ shift uN uB) := by
    ext i
    change ((κ • pair s) i + shift) + pair (observation hp uN uB) i =
      pair (κ • s + observation hp uN uB) i + shift
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [pair, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul, Pi.add_apply] <;> ring
  obtain ⟨κ', hpos, hn, hrec⟩ := generated_read_exact hp s eps K m κ shift uN uB
    (fun j => (t0 j : ℝ)) (fun j => (rs j : ℝ)) hclear (by exact_mod_cast he) (by exact_mod_cast hK) hκ
  refine ⟨κ', hpos, ?_, hrec⟩
  change exactLayerTail _ _ _ (PERunHeadStability.firstResidual hp r past x shift) = _
  rw [hr]
  unfold exactLayerTail
  rw [PEFirstLayerWeights.exactFfnResidual_eq]
  exact congrArg (WithLp.toLp 2) hn

private theorem pure_step_with_margin [NeZero p] {r : ℕ} (g : PETargetGroup.Circuit p r)
    (eps K : ℚ) (x : V p) (κ : ℝ) (he : 0 < eps) (hK : 0 < K) (hκ : 0 < κ)
    (hκ16 : κ⁻¹^2 ≤ 16) (hx : halfMoment x ≤ 2) (hy : halfMoment (g.logical x) ≤ 2)
    (hg : (eps:ℝ)*(2+16*(1+(eps:ℝ))) ≤ (K:ℝ)^2) :
    ∃ κ' : ℝ, 0 < κ' ∧ κ'⁻¹^2 ≤ 3 ∧
      exactLayerTail (g.layer K) (LayerBiases.zero _) eps (WithLp.toLp 2 (κ • pair x)) =
        WithLp.toLp 2 (κ' • pair (g.logical x)) := by
  obtain ⟨κ', hp, hh, hrec⟩ := PETargetGroup.exactTail_on_pair g eps K κ x he hK hκ
  have hbound := inverse_square_margin eps K (halfMoment (g.logical x)) (halfMoment x)
    0 (κ⁻¹^2) (by exact_mod_cast he) (by exact_mod_cast hK) hy hx (by norm_num) (sq_nonneg _) hκ16 hg
  rw [zero_add] at hbound
  exact ⟨κ', hp, hrec.trans_le hbound, hh⟩

/-- The exact B.4 target row on the actual stored history. The input
is the paired comparison with the actual decoded stack ratios. The
buffered stack radius supplies the A.7 moment bounds. -/
theorem generated_target_near {N m s : ℕ} [NeZero p] (hp : 5 ≤ p) (r : ℕ)
    (hr : 0 < r) (hsq : p = r^2) (past : Fin N → KV p p)
    {l : PECleanup.Layout p} (w : PETargetEOS.Wiring l m s) (tbl : PERunStep.TransitionTable w)
    {init q : Fin p} (ok : PEEOSPhase.PhaseLayout l init) (hq : q ∈ l.controls)
    (left right : PERunStack.Stack m) (x y κ shift : ℝ) (eps K : ℚ) (t0 rs : Fin p → ℚ)
    (hclear : ∀ j, PECleanup.kept l j ∨ j = l.accept ∨ j ∈ l.controls ∨ j = l.run → 5 ≤ j.val)
    (hOld : ∀ j, PEGeometricNumeric.Good (by omega : 3 ≤ p) (past j).value)
    (hL : |x-PERunStack.encode left| ≤ PERunStep.stackRadius m)
    (hR : |y-PERunStack.encode right| ≤ PERunStep.stackRadius m)
    (he : 0 < eps) (hK : 0 < K) (hκ : 0 < κ) (hκ16 : κ⁻¹^2 ≤ 16)
    (hg : (eps:ℝ)*(2+16*(1+(eps:ℝ))) ≤ (K:ℝ)^2) :
    let v₀ := PERunCommit.runState l q x y
    let a := tbl.branch ⟨q,hq⟩ (PERunStack.top left) (PERunStack.top right)
    let t := w.rules a
    let B : ℝ := PETargetDetect.stackBase m
    let vNext := PERunCommit.runState l t.nextControl
      (PETargetCommit.candidate B w.blank t 1 x y false) (PETargetCommit.candidate B w.blank t 1 x y true)
    let W := PEFirstLayerWeights.weights hp r K (PETargetDetect.stackBase m) t0 rs
    let headInput := PERunHeadStability.firstResidual hp r past (WithLp.toLp 2 (κ • pair v₀)) shift
    ∃ κ' : ℝ, 0 < κ' ∧ κ'⁻¹^2 ≤ 3 ∧
      layers w.detect w.select (w.commit init) K eps (exactLayerTail W (LayerBiases.zero _) eps headInput) =
        WithLp.toLp 2 (κ' • pair vNext) := by
  dsimp only
  let v₀ := PERunCommit.runState l q x y
  let v₁ := w.detect.logical v₀
  let v₂ := w.select.logical v₁
  let v₃ := (w.commit init).logical v₂
  let headInput : EuclideanSpace ℝ (Fin (p+p)) :=
    PERunHeadStability.firstResidual hp r past (WithLp.toLp 2 (κ • pair v₀)) shift
  let W := PEFirstLayerWeights.weights hp r K (PETargetDetect.stackBase m) t0 rs
  have hData := PERunStep.logical_run_near w tbl ok hq (PERunStack.encode left) (PERunStack.encode right)
    x y (PERunStack.top left) (PERunStack.top right) (PERunStack.encode_legal left) (PERunStack.encode_legal right)
    (PERunStack.encode_bounds left) (PERunStack.encode_bounds right) hL hR
  have hOneTwo : (1:ℝ) ≤ 2 := by norm_num
  have h₀ : halfMoment v₀ ≤ 2 := (halfMoment_le_one _ hData.2.1).trans hOneTwo
  have h₁ : halfMoment v₁ ≤ 2 := (halfMoment_le_one _ hData.2.2.1).trans hOneTwo
  have h₂ : halfMoment v₂ ≤ 2 := (halfMoment_le_one _ hData.2.2.2).trans hOneTwo
  have h₃ : halfMoment v₃ ≤ 2 := by
    change halfMoment (PERunStep.targetLogical w init v₀) ≤ 2
    rw [hData.1]
    apply (halfMoment_le_one _ ?_).trans hOneTwo
    exact PERunStep.run_state_bounds ok (tbl.next_mem _ ) _ _
      (PERunStep.selected_candidate_abs_le_one w tbl ⟨q,hq⟩ left right x y false hL hR)
      (PERunStep.selected_candidate_abs_le_one w tbl ⟨q,hq⟩ left right x y true hL hR)
  have hraw := PERunStep.run_clear q x y hq hclear
  obtain ⟨κ₀, hκ₀, href, hrec⟩ := generated_read_frozen hp r past v₀ κ shift eps K
    (PETargetDetect.stackBase m) t0 rs hraw he hK hκ
  have hObs := frozen_observations hp r hr hsq past v₀ κ shift hraw hOld
  have hm := observation_moment hp _ _ hObs.1 hObs.2
  have hκ₀3 : κ₀⁻¹^2 ≤ 3 := hrec.trans_le (inverse_square_margin eps K _ _ _ _
    (by exact_mod_cast he) (by exact_mod_cast hK) h₀ h₀ hm (sq_nonneg _) hκ16 hg)
  obtain ⟨κ₁, hpos₁, hκ₁3, hw₁⟩ := pure_step_with_margin w.detect eps K v₀ κ₀ he hK hκ₀
    (hκ₀3.trans (by norm_num)) h₀ h₁ hg
  obtain ⟨κ₂, hpos₂, hκ₂3, hw₂⟩ := pure_step_with_margin w.select eps K v₁ κ₁ he hK hpos₁
    (hκ₁3.trans (by norm_num)) h₁ h₂ hg
  obtain ⟨κ₃, hpos₃, hκ₃3, hw₃⟩ := pure_step_with_margin (w.commit init) eps K v₂ κ₂ he hK hpos₂
    (hκ₂3.trans (by norm_num)) h₂ h₃ hg
  refine ⟨κ₃, hpos₃, hκ₃3, ?_⟩
  change layers w.detect w.select (w.commit init) K eps (exactLayerTail W (LayerBiases.zero _) eps headInput) = _
  have hp₀ : exactLayerTail W (LayerBiases.zero _) eps headInput = WithLp.toLp 2 (κ₀ • pair v₀) := href
  unfold layers
  rw [hp₀, hw₁, hw₂, hw₃]
  exact congrArg (fun a => WithLp.toLp 2 (κ₃ • pair a)) hData.1

#print axioms observation_moment
#print axioms observation_disjoint
#print axioms generated_read_exact
#print axioms inverse_square_margin
#print axioms frozen_observations
#print axioms generated_read_frozen
#print axioms generated_target_near

end CoconutDecember.PERunRead
