import PEJ6OnlineTrajectoryError
import PEFixedBudgets

/-! An executable integer window gain for the two-trajectory estimate of J.6.
The first layer can have a growing radius. Subsequent layers use fixed radii. -/

namespace CoconutDecember.PEJ6QuadraticWindowGain

open I4 I10 J5 PldrLlm PEJ5KVOnline PEJ5KVRow PEJ5KVSavedError PEJ6OnlineTrajectoryError
open scoped BigOperators

/-- The first layer sees the positional input. Later radii are independent of the horizon. -/
def windowRadius {L : Nat} (R₀ : Fin L → ℚ) (J : Nat) (j : Fin L) : ℚ :=
  if j.val = 0 then R₀ j * ((J+1 : Nat) : ℚ) else R₀ j

theorem windowRadius_mono {L : Nat} (R₀ : Fin L → ℚ) (hR : ∀ j, 0 ≤ R₀ j)
    {b J : Nat} (hbJ : b ≤ J) (j : Fin L) : windowRadius R₀ b j ≤ windowRadius R₀ J j := by
  by_cases hj : j.val = 0
  · simp only [windowRadius, if_pos hj]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hbJ) (hR j)
  · simp [windowRadius, hj]

private theorem savedBounds_mono {d : Nat} (W : HeadWeights d) {r R : ℚ} (hr : r ≤ R) :
    ((W.bounds r).K : ℝ) ≤ ((W.bounds R).K : ℝ) ∧
      ((W.bounds r).V : ℝ) ≤ ((W.bounds R).V : ℝ) := by
  constructor <;> apply Rat.cast_le.mpr
  · exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hr (matrixBound_nonneg W.WK)) _) _
  · exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hr (matrixBound_nonneg W.WV)) _) _

/-- A stored real key and value keep their own birth magnitudes, within the larger window bounds. -/
theorem real_savedBounds_window {d L : Nat} {net : Fin L → LayerWeights d} (R₀ : Fin L → ℚ)
    (hR : ∀ j, 0 ≤ R₀ j) {b J : Nat} (hbJ : b ≤ J) (j : Fin L) (h : Fin (net j).headCount)
    (record : RealKV ((net j).heads h).qkDim ((net j).heads h).valueDim)
    (hk : ‖record.key‖ ≤ ((((net j).heads h).bounds (windowRadius R₀ b j)).K : ℝ))
    (hv : ‖record.value‖ ≤ ((((net j).heads h).bounds (windowRadius R₀ b j)).V : ℝ)) :
    ‖record.key‖ ≤ ((((net j).heads h).bounds (windowRadius R₀ J j)).K : ℝ) ∧
      ‖record.value‖ ≤ ((((net j).heads h).bounds (windowRadius R₀ J j)).V : ℝ) := by
  have hw := savedBounds_mono ((net j).heads h) (windowRadius_mono R₀ hR hbJ j)
  exact ⟨hk.trans hw.1, hv.trans hw.2⟩

/-- In the numerical run the same first-layer record is read from its birth grid at every
later position. Its recorded key/value norm bounds may be widened to the window horizon. -/
theorem firstLayer_savedBounds_window {d L b t J : Nat} {net : Fin L → LayerWeights d}
    (p : Program net) (R₀ : Fin L → ℚ) (hR : ∀ j, 0 ≤ R₀ j) (hbt : b < t) (htJ : t ≤ J)
    {born : State net (b+1)} {later : State net t}
    (hborn : numericRun p (b+1) = some born) (hlater : numericRun p t = some later)
    (j : Fin L) (_hfirst : j.val = 0) (h : Fin (net j).headCount)
    (hk : ‖realVector (born.cache j h (Fin.last b)).key‖ ≤
      ((((net j).heads h).bounds (windowRadius R₀ b j)).K : ℝ))
    (hv : ‖realVector (born.cache j h (Fin.last b)).value‖ ≤
      ((((net j).heads h).bounds (windowRadius R₀ b j)).V : ℝ)) :
    ‖realVector (later.cache j h ⟨b, hbt⟩).key‖ ≤
        ((((net j).heads h).bounds (windowRadius R₀ J j)).K : ℝ) ∧
      ‖realVector (later.cache j h ⟨b, hbt⟩).value‖ ≤
        ((((net j).heads h).bounds (windowRadius R₀ J j)).V : ℝ) ∧
      later.birth j h ⟨b, hbt⟩ = born.birth j h (Fin.last b) := by
  obtain ⟨keep, bits⟩ := runOnline_cache_persists net p.radii p.bias p.eps p.pe p.a p.k0
    p.len p.dmax (fun i => numericInput (p.mode i) (p.offset i)) hbt hborn hlater j h (Fin.last b)
  change later.cache j h ⟨b, hbt⟩ = born.cache j h (Fin.last b) at keep
  rw [keep]
  have hw := savedBounds_mono ((net j).heads h) (windowRadius_mono R₀ hR (hbt.le.trans htJ) j)
  exact ⟨hk.trans hw.1, hv.trans hw.2, bits⟩

private theorem idealStep_cache_old {d L n : Nat} {net : Fin L → LayerWeights d}
    (p : Program net) {prev : RealState net n} {next : RealState net (n+1)}
    (hstep : idealStep p prev = some next) (j : Fin L) (h : Fin (net j).headCount) (i : Fin n) :
    next.cache j h i.castSucc = prev.cache j h i := by
  unfold idealStep at hstep
  cases hin : idealInput (p.mode n) (p.exactOffset n) prev.hidden with
  | none => simp [hin] at hstep
  | some x =>
    simp only [hin, bind, Option.bind_some, pure, Option.some.injEq] at hstep
    subst next
    change (realPrefix net p.bias p.eps prev.cache x L le_rfl).cache j h i.castSucc = _
    rw [realPrefix_cache]
    simp

theorem idealRun_cache_persists {d L s t : Nat} {net : Fin L → LayerWeights d}
    (p : Program net) (hst : s ≤ t) {early : RealState net s} {later : RealState net t}
    (he : idealRun p s = some early) (hl : idealRun p t = some later)
    (j : Fin L) (h : Fin (net j).headCount) (i : Fin s) :
    later.cache j h (i.castLE hst) = early.cache j h i := by
  induction t, hst using Nat.le_induction with
  | base =>
    have heq := Option.some.inj (he.symm.trans hl)
    subst later
    rfl
  | succ t hst ih =>
    cases hp : idealRun p t with
    | none => simp [idealRun, hp] at hl
    | some prev =>
      have hs : idealStep p prev = some later := by simpa [idealRun, hp] using hl
      exact (idealStep_cache_old p hs j h (i.castLE hst)).trans (ih hp)

theorem firstLayer_ideal_savedBounds_window {d L b t J : Nat} {net : Fin L → LayerWeights d}
    (p : Program net) (R₀ : Fin L → ℚ) (hR : ∀ j, 0 ≤ R₀ j) (hbt : b < t) (htJ : t ≤ J)
    {born : RealState net (b+1)} {later : RealState net t}
    (hborn : idealRun p (b+1) = some born) (hlater : idealRun p t = some later)
    (j : Fin L) (_hfirst : j.val = 0) (h : Fin (net j).headCount)
    (hk : ‖(born.cache j h (Fin.last b)).key‖ ≤ ((((net j).heads h).bounds (windowRadius R₀ b j)).K : ℝ))
    (hv : ‖(born.cache j h (Fin.last b)).value‖ ≤ ((((net j).heads h).bounds (windowRadius R₀ b j)).V : ℝ)) :
    ‖(later.cache j h ⟨b, hbt⟩).key‖ ≤ ((((net j).heads h).bounds (windowRadius R₀ J j)).K : ℝ) ∧
      ‖(later.cache j h ⟨b, hbt⟩).value‖ ≤ ((((net j).heads h).bounds (windowRadius R₀ J j)).V : ℝ) := by
  have keep := idealRun_cache_persists p hbt hborn hlater j h (Fin.last b)
  change later.cache j h ⟨b, hbt⟩ = born.cache j h (Fin.last b) at keep
  rw [keep]
  exact real_savedBounds_window R₀ hR (hbt.le.trans htJ) j h _ hk hv

private theorem affine_radius_mul {k d : Nat} (W : Matrix (Fin k) (Fin d) ℚ)
    (bias : Fin k → ℚ) (R R₀ margin T : ℚ) (hm : 0 ≤ margin)
    (hT : 1 ≤ T) (hle : R ≤ R₀ * T) :
    affineRadius W bias R margin ≤ affineRadius W bias R₀ margin * T := by
  unfold affineRadius
  calc
    _ ≤ matrixBound W * (R₀ * T) + biasBound bias * T + margin * T :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hle (matrixBound_nonneg W))
        (le_mul_of_one_le_right (biasBound_nonneg bias) hT)) (le_mul_of_one_le_right hm hT)
    _ = _ := by ring

private theorem headD_radius_scale {d : Nat} (W : HeadWeights d) (R R₀ T : ℚ)
    (hR : 0 ≤ R) (hR₀ : 0 ≤ R₀) (hT : 1 ≤ T) (hle : R ≤ R₀ * T) :
    (W.bounds R).D ≤ (W.bounds R₀).D * T^2 := by
  let S (r : ℚ) := (W.bounds r).K * matrixBound W.WQ + (W.bounds r).Q * matrixBound W.WK
  have hq := affine_radius_mul W.WQ W.bQ R R₀ 0 T le_rfl hT hle
  have hk := affine_radius_mul W.WK W.bK R R₀ 1 T zero_le_one hT hle
  have hv : (W.bounds R).V ≤ (W.bounds R₀).V * T :=
    affine_radius_mul W.WV W.bV R R₀ 1 T zero_le_one hT hle
  have hs : S R ≤ S R₀ * T := by
    calc
      _ ≤ ((W.bounds R₀).K * T) * matrixBound W.WQ + ((W.bounds R₀).Q * T) * matrixBound W.WK :=
        add_le_add (mul_le_mul_of_nonneg_right hk (matrixBound_nonneg _))
          (mul_le_mul_of_nonneg_right hq (matrixBound_nonneg _))
      _ = _ := by dsimp only [S]; ring
  have hB := W.bounds_nonneg R hR
  have hs0 : 0 ≤ S R := add_nonneg (mul_nonneg hB.2.2.2.2.1 (matrixBound_nonneg _))
    (mul_nonneg hB.2.2.2.1 (matrixBound_nonneg _))
  have hv0 := (W.bounds_nonneg R₀ hR₀).2.2.2.2.2
  have hprod := mul_le_mul hv hs hs0 (mul_nonneg hv0 (zero_le_one.trans hT))
  change matrixBound W.WV + 2 * (W.bounds R).V * S R ≤
    (matrixBound W.WV + 2 * (W.bounds R₀).V * S R₀) * T^2
  calc
    _ ≤ matrixBound W.WV * T^2 + 2 * (((W.bounds R₀).V*T) * (S R₀*T)) := by
      rw [mul_assoc]
      exact add_le_add (le_mul_of_one_le_right (matrixBound_nonneg _) (one_le_pow₀ hT))
        (mul_le_mul_of_nonneg_left hprod (by norm_num))
    _ = _ := by ring

theorem factorA_radius_scale {d : Nat} (W : LayerWeights d) (eps R R₀ T : ℚ)
    (heps : 0 ≤ eps) (hR : 0 ≤ R) (hR₀ : 0 ≤ R₀) (hT : 1 ≤ T) (hle : R ≤ R₀*T) :
    W.factorA eps R ≤ W.factorA eps R₀ * T^2 := by
  let f := twoNormGain eps (matrixBound W.W1) (matrixBound W.W2)
  let o := matrixBound W.WO
  let sumD (r : ℚ) := ∑ h, ((W.heads h).bounds r).D
  have hf : 0 ≤ f := twoNormGain_nonneg _ _ _ heps (matrixBound_nonneg _) (matrixBound_nonneg _)
  have hs : sumD R ≤ sumD R₀ * T^2 := by
    dsimp only [sumD]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun h _ => headD_radius_scale (W.heads h) R R₀ T hR hR₀ hT hle
  change f * (1 + o * sumD R) ≤ (f * (1 + o * sumD R₀)) * T^2
  calc
    _ ≤ f * (T^2 + o * (sumD R₀ * T^2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (one_le_pow₀ hT) (mul_le_mul_of_nonneg_left hs (matrixBound_nonneg _))) hf
    _ = _ := by ring

theorem layerCacheGain_le_factorM {d : Nat} (W : LayerWeights d) (eps R : ℚ)
    (heps : 0 ≤ eps) (hR : 0 ≤ R) (hwidth : ∀ h, 0 < (W.heads h).qkDim) :
    layerCacheGain W eps R ≤ (W.factorM eps R : ℝ) := by
  let f := twoNormGain eps (matrixBound W.W1) (matrixBound W.W2)
  let o := matrixBound W.WO
  let H (h : Fin W.headCount) := (W.heads h).bounds R
  have hf : 0 ≤ f := twoNormGain_nonneg _ _ _ heps (matrixBound_nonneg _) (matrixBound_nonneg _)
  have ho : 0 ≤ o := matrixBound_nonneg _
  have hfo : 0 ≤ f*o := mul_nonneg hf ho
  have hs : (∑ h, (H h).analyticG (W.heads h).scale) ≤ (∑ h, (H h).G : ℚ) := by
    push_cast
    exact Finset.sum_le_sum fun h _ => ((H h).G_bounds ((W.heads h).bounds_nonneg R hR) _
      ((W.heads h).scale_bounds (hwidth h))).2
  calc
    layerCacheGain W eps R ≤ (f * o * ∑ h, (H h).G : ℚ) := by
      change (f : ℝ) * (o : ℝ) * _ ≤ _
      simp only [Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left hs (by exact_mod_cast hfo)
    _ ≤ (W.factorM eps R : ℝ) := by
      apply Rat.cast_le.mpr
      change f * o * (∑ h, (H h).G) ≤ 3 + f * o * ((∑ h, (H h).G) + W.headCount) +
        max 1 (1 / eps) * residualGain (matrixBound W.W1) (matrixBound W.W2)
      have hc : 0 ≤ f * o * (W.headCount : ℚ) := mul_nonneg hfo (Nat.cast_nonneg _)
      have hr : 0 ≤ residualGain (matrixBound W.W1) (matrixBound W.W2) :=
        add_nonneg zero_le_one (mul_nonneg (matrixBound_nonneg _) (matrixBound_nonneg _))
      have htail := mul_nonneg (zero_le_one.trans (le_max_left (1 : ℚ) (1 / eps))) hr
      rw [mul_add]
      linarith only [hc, htail]

section Gain

variable {d L : Nat} (net : Fin L → LayerWeights d) (eps : ℚ)
  (baseline : Fin L → ℚ)

/-- The rational gain recurrence at the model's fixed baseline radii. -/
def baselineGain : (t : Nat) → t ≤ L → ℚ
  | 0, _ => 1
  | t+1, ht =>
    let j := (Fin.last t).castLE ht
    (net j).factorA eps (baseline j) * baselineGain t (Nat.le_of_succ_le ht) +
      (net j).factorM eps (baseline j)

private theorem baselineGain_nonneg (heps : 0 ≤ eps) (hbase : ∀ j, 0 ≤ baseline j)
    (t : Nat) (ht : t ≤ L) : 0 ≤ baselineGain net eps baseline t ht := by
  induction t with
  | zero => exact zero_le_one
  | succ t ih =>
    let j := (Fin.last t).castLE ht
    exact add_nonneg
      (mul_nonneg ((net j).factorA_nonneg eps (baseline j) heps (hbase j))
        (ih (Nat.le_of_succ_le ht)))
      ((by norm_num : (0 : ℚ) ≤ 3).trans
        ((net j).factorM_ge_three eps (baseline j) heps (hbase j)))

private theorem realFactorA_nonneg (W : LayerWeights d) (R : ℚ) (heps : 0 ≤ eps) :
    0 ≤ W.realFactorA eps R := by
  have hf : 0 ≤ (twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) : ℝ) := by
    exact_mod_cast twoNormGain_nonneg eps _ _ heps
      (matrixBound_nonneg W.W1) (matrixBound_nonneg W.W2)
  have ho : 0 ≤ (matrixBound W.WO : ℝ) := by exact_mod_cast matrixBound_nonneg W.WO
  unfold LayerWeights.realFactorA analyticA
  positivity

/-- Only the initial layer introduces a quadratic factor. It starts
with the exact prefix gain 1, before any growing factor has been applied. -/
theorem prefixGain_window_le (R : Fin L → ℚ) (J : Nat)
    (heps : 0 ≤ eps) (hbase : ∀ j, 0 ≤ baseline j) (hR : ∀ j, 0 ≤ R j)
    (hwithin : ∀ j, R j ≤ windowRadius baseline J j)
    (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (t : Nat) (ht : t ≤ L) :
    prefixGain net eps R t ht ≤
      (baselineGain net eps baseline t ht : ℝ) * ((J+1 : Nat) : ℝ)^2 := by
  let S : ℚ := (J+1 : Nat)
  have hS : 1 ≤ S := by
    change (1 : ℚ) ≤ ((J+1 : Nat) : ℚ)
    exact_mod_cast (show (1 : Nat) ≤ J+1 by omega)
  have hSreal : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS2 : (1 : ℝ) ≤ (S : ℝ)^2 := one_le_pow₀ hSreal
  have hS0 : 0 ≤ (S : ℝ)^2 := sq_nonneg _
  change _ ≤ _ * (S : ℝ)^2
  have hA (j : Fin L) := (net j).analyticA_le_factorA eps (R j) heps (hR j) (hwidth j)
  have hB (j : Fin L) := layerCacheGain_le_factorM (net j) eps (R j) heps (hR j) (hwidth j)
  induction t with
  | zero => simpa only [prefixGain, baselineGain, Rat.cast_one, one_mul] using hS2
  | succ t ih =>
    let j := (Fin.last t).castLE ht
    let base := baselineGain net eps baseline t (Nat.le_of_succ_le ht)
    change (net j).realFactorA eps (R j) *
        prefixGain net eps R t (Nat.le_of_succ_le ht) + layerCacheGain (net j) eps (R j) ≤
      (((net j).factorA eps (baseline j) * base + (net j).factorM eps (baseline j) : ℚ) : ℝ) *
        (S : ℝ)^2
    cases t with
    | zero =>
      have hj : j.val = 0 := rfl
      have hR' : R j ≤ baseline j * S := by simpa only [windowRadius, hj, if_pos] using hwithin j
      have ha : (net j).realFactorA eps (R j) ≤ ((net j).factorA eps (baseline j) : ℝ) * (S : ℝ)^2 :=
        (hA j).trans (by exact_mod_cast
          factorA_radius_scale (net j) eps (R j) (baseline j) S heps (hR j) (hbase j) hS hR')
      have hb : layerCacheGain (net j) eps (R j) ≤
          ((net j).factorM eps (baseline j) : ℝ) * (S : ℝ)^2 :=
        (hB j).trans (by exact_mod_cast
          PEFixedBudgets.factorM_scale (net j) eps (R j) (baseline j) S heps hR' (hR j) (hbase j) hS)
      simpa only [prefixGain, base, baselineGain, mul_one, Rat.cast_add, add_mul] using add_le_add ha hb
    | succ t =>
      have hj : j.val ≠ 0 := Nat.succ_ne_zero t
      have hR' : R j ≤ baseline j := by
        simpa only [windowRadius, if_neg hj] using hwithin j
      have hR1 : R j ≤ baseline j * 1 := by simpa only [mul_one] using hR'
      have ha : (net j).realFactorA eps (R j) ≤ ((net j).factorA eps (baseline j) : ℝ) := by
        refine (hA j).trans ?_
        exact_mod_cast (show (net j).factorA eps (R j) ≤ (net j).factorA eps (baseline j) by
          simpa only [one_pow, mul_one] using
            factorA_radius_scale (net j) eps (R j) (baseline j) 1 heps (hR j) (hbase j) le_rfl hR1)
      have hb : layerCacheGain (net j) eps (R j) ≤ ((net j).factorM eps (baseline j) : ℝ) := by
        refine (hB j).trans ?_
        exact_mod_cast (show (net j).factorM eps (R j) ≤ (net j).factorM eps (baseline j) by
          simpa only [one_pow, mul_one] using
            PEFixedBudgets.factorM_scale (net j) eps (R j) (baseline j) 1 heps hR1 (hR j) (hbase j) le_rfl)
      have hA0 := realFactorA_nonneg eps (net j) (R j) heps
      have hB0 : 0 ≤ ((net j).factorM eps (baseline j) : ℝ) := by
        exact_mod_cast ((by norm_num : (0 : ℚ) ≤ 3).trans
          ((net j).factorM_ge_three eps (baseline j) heps (hbase j)))
      have hbase0 : 0 ≤ (base : ℝ) := by
        exact_mod_cast baselineGain_nonneg net eps baseline heps hbase _ _
      have hprev := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht)) hA0
      have ha' := (hprev.trans (mul_le_mul_of_nonneg_right ha (mul_nonneg hbase0 hS0)))
      have hb' : layerCacheGain (net j) eps (R j) ≤
          ((net j).factorM eps (baseline j) : ℝ) * (S : ℝ)^2 :=
        hb.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hS2 hB0)
      simpa only [Rat.cast_add, Rat.cast_mul, add_mul, mul_assoc] using add_le_add ha' hb'

private def projectionTerm (j : Fin L) (h : Fin (net j).headCount) : ℚ :=
  (matrixBound ((net j).heads h).WK + matrixBound ((net j).heads h).WV) *
    baselineGain net eps baseline j.val j.isLt.le

private theorem projectionTerm_nonneg (heps : 0 ≤ eps) (hbase : ∀ j, 0 ≤ baseline j)
    (j : Fin L) (h : Fin (net j).headCount) :
    0 ≤ projectionTerm net eps baseline j h :=
  mul_nonneg (add_nonneg (matrixBound_nonneg _) (matrixBound_nonneg _))
    (baselineGain_nonneg net eps baseline heps hbase _ _)

/-- The fixed rational coefficient in (J.10). Include 1 for the
identity copy of each old record and sum the nonnegative write coefficients. -/
def windowCoefficient : ℚ :=
  1 + baselineGain net eps baseline L le_rfl + ∑ j, ∑ h, projectionTerm net eps baseline j h

/-- J.10 evaluated by rational arithmetic and a natural ceiling. -/
def windowGain (J : Nat) : Nat :=
  max 2 ⌈windowCoefficient net eps baseline * ((J+1 : Nat) : ℚ)^2⌉₊

theorem windowGain_eq_J10 (J : Nat) :
    windowGain net eps baseline J =
      max 2 ⌈(windowCoefficient net eps baseline : ℝ) * ((J+1 : Nat) : ℝ)^2⌉₊ := by
  let q := windowCoefficient net eps baseline * ((J+1 : Nat) : ℚ)^2
  have hq : (q : ℝ) = (windowCoefficient net eps baseline : ℝ) * ((J+1 : Nat) : ℝ)^2 := by
    simp only [q, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
  change max 2 ⌈q⌉₊ = _
  rw [← hq, ← Int.ceil_toNat q, ← Int.ceil_toNat (q : ℝ), Rat.ceil_cast]

theorem windowGain_ge_two (J : Nat) : 2 ≤ windowGain net eps baseline J :=
  le_max_left _ _

theorem windowGain_le_quadratic (J : Nat) :
    windowGain net eps baseline J ≤ (max 2 ⌈windowCoefficient net eps baseline⌉₊) * (J+1)^2 := by
  let C := max 2 ⌈windowCoefficient net eps baseline⌉₊
  have h2 : 2 ≤ C := le_max_left _ _
  have hC : windowCoefficient net eps baseline ≤ (C : ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 ⌈windowCoefficient net eps baseline⌉₊))
  have hJ : 1 ≤ (J+1)^2 := Nat.pow_pos (Nat.succ_pos J)
  unfold windowGain
  refine max_le (by simpa only [mul_one] using Nat.mul_le_mul h2 hJ) (Nat.ceil_le.2 ?_)
  change windowCoefficient net eps baseline * ((J+1 : Nat) : ℚ)^2 ≤ ((C * (J+1)^2 : Nat) : ℚ)
  rw [Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right hC (sq_nonneg _)

private theorem windowGain_ge_coefficient (J : Nat) :
    (windowCoefficient net eps baseline : ℝ) * ((J+1 : Nat) : ℝ)^2 ≤
      (windowGain net eps baseline J : ℝ) := by
  have hceil : ⌈windowCoefficient net eps baseline * ((J+1 : Nat) : ℚ)^2⌉₊ ≤
      windowGain net eps baseline J := le_max_right _ _
  have hrat : windowCoefficient net eps baseline * ((J+1 : Nat) : ℚ)^2 ≤
      (windowGain net eps baseline J : ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  exact_mod_cast hrat

/-- All outputs used in the actual trajectory interface fit one integer
stability gain, even when there are no layers or no heads in a layer. -/
theorem gainFits_window (R : Fin L → ℚ) (J : Nat)
    (heps : 0 ≤ eps) (hbase : ∀ j, 0 ≤ baseline j) (hR : ∀ j, 0 ≤ R j)
    (hwithin : ∀ j, R j ≤ windowRadius baseline J j)
    (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim) :
    GainFits net eps R (windowGain net eps baseline J : ℝ) := by
  have hsum (j : Fin L) : 0 ≤ ∑ h, projectionTerm net eps baseline j h :=
    Finset.sum_nonneg fun h _ => projectionTerm_nonneg net eps baseline heps hbase j h
  have htotal : 0 ≤ ∑ j, ∑ h, projectionTerm net eps baseline j h :=
    Finset.sum_nonneg fun j _ => hsum j
  have hbaseL := baselineGain_nonneg net eps baseline heps hbase L le_rfl
  have hprefix := prefixGain_window_le net eps baseline R J heps hbase hR hwithin hwidth
  have hceil := windowGain_ge_coefficient net eps baseline J
  have hS : 0 ≤ ((J+1 : Nat) : ℝ)^2 := sq_nonneg _
  have hproj (j : Fin L) (h : Fin (net j).headCount) (c : ℚ) (hc : 0 ≤ c)
      (hle : c ≤ matrixBound ((net j).heads h).WK + matrixBound ((net j).heads h).WV) :
      (c : ℝ) * prefixGain net eps R j.val j.isLt.le ≤ (windowGain net eps baseline J : ℝ) := by
    have hq : c * baselineGain net eps baseline j.val j.isLt.le ≤ windowCoefficient net eps baseline := by
      calc
        _ ≤ projectionTerm net eps baseline j h :=
          mul_le_mul_of_nonneg_right hle (baselineGain_nonneg net eps baseline heps hbase _ _)
        _ ≤ ∑ k, projectionTerm net eps baseline j k :=
          Finset.single_le_sum (fun k _ => projectionTerm_nonneg net eps baseline heps hbase j k)
            (Finset.mem_univ h)
        _ ≤ ∑ l, ∑ k, projectionTerm net eps baseline l k :=
          Finset.single_le_sum (fun l _ => hsum l) (Finset.mem_univ j)
        _ ≤ _ := by unfold windowCoefficient; linarith
    have hr : (c : ℝ) * (baselineGain net eps baseline j.val j.isLt.le : ℝ) ≤
        (windowCoefficient net eps baseline : ℝ) := by exact_mod_cast hq
    have hp := mul_le_mul_of_nonneg_left (hprefix j.val j.isLt.le) (by exact_mod_cast hc : 0 ≤ (c : ℝ))
    rw [← mul_assoc] at hp
    exact hp.trans ((mul_le_mul_of_nonneg_right hr hS).trans hceil)
  refine ⟨?_, fun j h => hproj j h _ (matrixBound_nonneg _) (le_add_of_nonneg_right (matrixBound_nonneg _)),
    fun j h => hproj j h _ (matrixBound_nonneg _) (le_add_of_nonneg_left (matrixBound_nonneg _))⟩
  have hq : baselineGain net eps baseline L le_rfl ≤ windowCoefficient net eps baseline := by
    unfold windowCoefficient
    linarith
  exact (hprefix L le_rfl).trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hS).trans hceil)

end Gain

/-- Establish the J.6 trajectory's radius invariant from three hidden-input bounds on prepared
rows and key/value bounds only at their original writes. Old heads use their actual saved rows. -/
theorem windowRadii_of_birthBounds {d L : Nat} {net : Fin L → LayerWeights d}
    (p : Program net) (R₀ : Fin L → ℚ) (J : Nat) (hR : ∀ j, 0 ≤ R₀ j)
    (hradii : ∀ i < J, ∀ j, p.radii i j = windowRadius R₀ J j)
    (hhidden : ∀ i < J, ∀ (num : State net i) (ideal : RealState net i)
      (x : Fin d → ℚ) (y : RealVector d),
      numericRun p i = some num → idealRun p i = some ideal →
      (numericInput (p.mode i) (p.offset i)).prepare num.hidden = some x →
      idealInput (p.mode i) (p.exactOffset i) ideal.hidden = some y →
      ∀ j : Fin L,
        ‖realVector (referencePrefix net (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax
          num.cache x j.val j.isLt.le).hidden‖ ≤ (windowRadius R₀ J j : ℝ) ∧
        ‖exactPrefix net p.bias p.eps num.cache (realVector x) j.val j.isLt.le‖ ≤
          (windowRadius R₀ J j : ℝ) ∧
        ‖(realPrefix net p.bias p.eps ideal.cache y j.val j.isLt.le).hidden‖ ≤
          (windowRadius R₀ J j : ℝ))
    (hborn : ∀ b < J, ∃ (born : State net (b+1)) (bornIdeal : RealState net (b+1)),
      numericRun p (b+1) = some born ∧ idealRun p (b+1) = some bornIdeal ∧
      ∀ (j : Fin L) (h : Fin (net j).headCount),
        let W := (net j).heads h
        let atBirth := W.bounds (windowRadius R₀ b j)
        let nr := born.cache j h (Fin.last b)
        let ir := bornIdeal.cache j h (Fin.last b)
        ‖realVector nr.key‖ ≤ (atBirth.K : ℝ) ∧ ‖realVector nr.value‖ ≤ (atBirth.V : ℝ) ∧
        ‖ir.key‖ ≤ (atBirth.K : ℝ) ∧ ‖ir.value‖ ≤ (atBirth.V : ℝ)) :
    WindowRadii p J := by
  intro i hi num ideal x y hnum hideal hx hy
  have ready := hhidden i hi num ideal x y hnum hideal hx hy
  have cache (j : Fin L) (h : Fin (net j).headCount) (slot : Fin i) :
      ‖realVector (num.cache j h slot).key‖ ≤ ((((net j).heads h).bounds (p.radii i j)).K : ℝ) ∧
      ‖realVector (num.cache j h slot).value‖ ≤ ((((net j).heads h).bounds (p.radii i j)).V : ℝ) ∧
      ‖(ideal.cache j h slot).value‖ ≤ ((((net j).heads h).bounds (p.radii i j)).V : ℝ) := by
    obtain ⟨born, bornIdeal, hbn, hbi, atBirth⟩ := hborn slot.val (slot.isLt.trans hi)
    obtain ⟨hkey, hval, hidealKey, hidealVal⟩ := atBirth j h
    have hnumKeep := (runOnline_cache_persists net p.radii p.bias p.eps p.pe p.a p.k0
      p.len p.dmax (fun k => numericInput (p.mode k) (p.offset k)) slot.isLt
      hbn hnum j h (Fin.last slot.val)).1
    have hidealKeep := idealRun_cache_persists p slot.isLt hbi hideal j h (Fin.last slot.val)
    change num.cache j h slot = born.cache j h (Fin.last slot.val) at hnumKeep
    change ideal.cache j h slot = bornIdeal.cache j h (Fin.last slot.val) at hidealKeep
    let castNum : RealKV ((net j).heads h).qkDim ((net j).heads h).valueDim :=
      ⟨realVector (born.cache j h (Fin.last slot.val)).key,
        realVector (born.cache j h (Fin.last slot.val)).value⟩
    have hbJ := (slot.isLt.trans hi).le
    have hn := real_savedBounds_window R₀ hR hbJ j h castNum hkey hval
    have he := real_savedBounds_window R₀ hR hbJ j h _ hidealKey hidealVal
    rw [hnumKeep, hidealKeep, hradii i hi j]
    exact ⟨hn.1, hn.2, he.2⟩
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_,
    fun j h k => (cache j h k).1, fun j h k => (cache j h k).2.1,
    fun j h k => (cache j h k).2.2⟩
  · exact (hradii i hi j) ▸ (ready j).1
  · exact (hradii i hi j) ▸ (ready j).2.1
  · exact (hradii i hi j) ▸ (ready j).2.2

/-- Supply the trajectory consumer with the computed integer gain. The
caller supplies actual raw/feedback and cache norm bounds, the remaining
row budgets, and the certificate for position approximation. -/
theorem runOnline_trajectory_error_windowGain {d L : Nat} [NeZero d]
    {net : Fin L → LayerWeights d} (p : Program net) (baseline : Fin L → ℚ) (J : Nat) {η : ℝ}
    (first : ∃ x, p.mode 0 = .raw x) (hη : 0 ≤ η)
    (heps : 0 < p.eps) (hmax : d ≤ p.dmax)
    (hbase : ∀ j, 0 ≤ baseline j)
    (hR : ∀ i < J, ∀ j, 0 ≤ p.radii i j)
    (hwithin : ∀ i < J, ∀ j, p.radii i j ≤ windowRadius baseline J j)
    (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ p.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ p.dmax)
    (hradii : WindowRadii p J)
    (hshift : ∀ i < J, (windowGain net p.eps baseline J : ℝ) * positionError p i ≤
      if p.pe then (rowUnit (rowPrecision p.a p.k0 p.len (i+1)) : ℝ) / 2 else 0)
    (hbudget : ∀ i < J, (rowUnit (rowPrecision p.a p.k0 p.len (i+1)) : ℝ) ≤ η)
    (i : Nat) (hi : i ≤ J) :
    ∃ (num : State net i) (ideal : RealState net i),
      numericRun p i = some num ∧ idealRun p i = some ideal ∧
        RecordClose ((J : ℝ) * (windowGain net p.eps baseline J : ℝ)^J * η) num ideal := by
  have hK : (1 : ℝ) ≤ (windowGain net p.eps baseline J : ℝ) := by
    exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) (windowGain_ge_two net p.eps baseline J))
  exact runOnline_trajectory_error p first hK hη heps hmax hwidth hkmax hvmax
    (fun k hk => gainFits_window net p.eps baseline (p.radii k) J heps.le hbase (hR k hk)
      (hwithin k hk) hwidth) hradii hshift hbudget i hi

section Checks

private def emptyLayer : LayerWeights 1 where
  headCount := 0
  heads h := Fin.elim0 h
  ffnDim := 0
  WO := 0
  W1 := 0
  W2 := 0

private def unitLayer : LayerWeights 1 where
  headCount := 1
  heads _ := ⟨1, 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, 0, 0, 0⟩
  ffnDim := 0
  WO := fun _ _ => 1
  W1 := 0
  W2 := 0

#guard windowGain (fun j : Fin 0 => Fin.elim0 j : Fin 0 → LayerWeights 1) 1 (fun _ => 0) 3 == 32
#guard windowGain (fun _ : Fin 1 => emptyLayer) 1 (fun _ => 1) 1 == 24
#guard windowGain (fun _ : Fin 1 => unitLayer) 1 (fun _ => 1) 1 == 108
#guard windowGain (fun _ : Fin 2 => unitLayer) 1 (fun _ => 1) 2 == 3573

-- The second layer keeps a fixed radius even though the first layer grows.
#guard List.ofFn (windowRadius (fun _ : Fin 2 => 1) 2) == [3, 1]

example : GainFits (fun _ : Fin 2 => unitLayer) 1 (windowRadius (fun _ => 1) 2)
    (windowGain (fun _ : Fin 2 => unitLayer) 1 (fun _ => 1) 2 : ℝ) := by
  apply gainFits_window (fun _ : Fin 2 => unitLayer) 1 (fun _ => 1) _ 2
  · decide
  · exact fun _ => zero_le_one
  · intro j
    by_cases hj : j.val = 0 <;> norm_num [windowRadius, hj]
  · exact fun _ => le_rfl
  · intro j h
    change 0 < 1
    decide

end Checks

#print axioms windowRadius_mono
#print axioms real_savedBounds_window
#print axioms firstLayer_savedBounds_window
#print axioms idealRun_cache_persists
#print axioms firstLayer_ideal_savedBounds_window
#print axioms factorA_radius_scale
#print axioms layerCacheGain_le_factorM
#print axioms prefixGain_window_le
#print axioms windowGain_eq_J10
#print axioms windowGain_ge_two
#print axioms windowGain_le_quadratic
#print axioms gainFits_window
#print axioms windowRadii_of_birthBounds
#print axioms runOnline_trajectory_error_windowGain

end CoconutDecember.PEJ6QuadraticWindowGain

