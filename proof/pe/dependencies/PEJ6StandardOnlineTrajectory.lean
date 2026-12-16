import PEJ6CertifiedPositionWindow

/-! The standard J.6 evaluator chooses precision and radii at the row
where a record is born. An observation horizon only bounds analysis. -/

namespace CoconutDecember.PEJ6StandardOnlineTrajectory

open I4 I10 J5 PldrLlm PEJ5KVOnline PEJ5KVRow PEJ5KVSavedError
open PEJ6OnlineTrajectoryError PEJ6QuadraticWindowGain PEJ6CertifiedPositionWindow PEJ11CertifiedReturn

/-- The finite table supplies raw embeddings. A missing token at a
position is a feedback event, using the previous full stored hidden. -/
structure StandardModel {d L : Nat} (net : Fin L → LayerWeights d) (vocab : Nat) where
  embedding : Fin vocab → Fin d → ℚ
  rows : Nat → Option (Fin vocab)
  bias : (j : Fin L) → LayerBiases (net j)
  eps : ℚ
  a : Nat
  k0 : Nat
  len : Nat
  dmax : Nat

section Execution

variable {d L vocab : Nat} {net : Fin L → LayerWeights d}
  (model : StandardModel net vocab) (B : ℚ) (hB : 1 < B)

def standardMode (i : Nat) : Mode d :=
  match model.rows i with
  | some tok => .raw (model.embedding tok)
  | none => .feedback

/-- The finite embedding and normalized feedback bound are augmented at
the first layer by a rational bound for one position increment. -/
def standardBaseline (j : Fin L) : ℚ :=
  if j.val = 0 then noPERadius model.embedding j + (d : ℚ) * B else normalizedRadius d

include hB in
private theorem standardBaseline_nonneg (j : Fin L) : 0 ≤ standardBaseline model B j := by
  unfold standardBaseline
  split
  · exact add_nonneg ((by positivity : (0 : ℚ) ≤ (d : ℚ) + 1).trans
      (normalizedRadius_le_noPERadius model.embedding j))
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB.le))
  · unfold normalizedRadius
    positivity

/-- The one-based paper position is the local horizon of this call. -/
def standardRadius (i : Nat) : Fin L → ℚ :=
  windowRadius (standardBaseline model B) (i+1)

include hB in
private theorem standardRadius_nonneg (i : Nat) (j : Fin L) :
    0 ≤ standardRadius model B i j := by
  unfold standardRadius windowRadius
  split
  · exact mul_nonneg (standardBaseline_nonneg model B hB j) (Nat.cast_nonneg _)
  · exact standardBaseline_nonneg model B hB j

include hB in
private theorem standardRadius_mono (j : Fin L) :
    Monotone fun i => standardRadius model B i j := by
  intro i k hik
  exact windowRadius_mono (standardBaseline model B) (standardBaseline_nonneg model B hB)
    (Nat.succ_le_succ hik) j

private def offsetModel : WindowModel net where
  bias := model.bias
  eps := model.eps
  baseline := standardBaseline model B
  a := model.a
  k0 := model.k0
  len := model.len
  dmax := model.dmax
  mode := standardMode model

def standardOffset (i : Nat) : ℚ :=
  certifiedWindow_offset (offsetModel model B) B hB (i+1) i

noncomputable def standardProgram : Program net where
  radii := standardRadius model B
  bias := model.bias
  eps := model.eps
  pe := true
  a := model.a
  k0 := model.k0
  len := model.len
  dmax := model.dmax
  mode := standardMode model
  offset := standardOffset model B hB
  exactOffset := exactWindow_offset B

/-- The executable projection has no real parameters or observation horizon. -/
def runStandardOnline (t : Nat) : Option (State net t) :=
  runOnline net (standardRadius model B) model.bias model.eps true
    model.a model.k0 model.len model.dmax
    (fun i => numericInput (standardMode model i) (standardOffset model B hB i)) t

theorem numericRun_standardProgram (t : Nat) :
    numericRun (standardProgram model B hB) t = runStandardOnline model B hB t :=
  rfl

def observeStandard (J t : Nat) (_ : t ≤ J) : Option (State net t) :=
  runStandardOnline model B hB t

/-- Two observation windows see the same complete state at their common
prefix, including the hidden vector, K/V, and birth precisions. -/
theorem standard_commonPrefix (J K t : Nat) (hJ : t ≤ J) (hK : t ≤ K) :
    observeStandard model B hB J t hJ = observeStandard model B hB K t hK :=
  rfl

theorem standard_cache_persists {s t : Nat} (hst : s ≤ t)
    {early : State net s} {later : State net t}
    (hearly : runStandardOnline model B hB s = some early)
    (hlater : runStandardOnline model B hB t = some later)
    (j : Fin L) (h : Fin (net j).headCount) (i : Fin s) :
    later.cache j h (i.castLE hst) = early.cache j h i ∧
      later.birth j h (i.castLE hst) = early.birth j h i :=
  runOnline_cache_persists net (standardRadius model B) model.bias model.eps true
    model.a model.k0 model.len model.dmax
    (fun k => numericInput (standardMode model k) (standardOffset model B hB k))
    hst hearly hlater j h i

theorem standard_position_halfBudget (i : Nat) :
    (windowGain net model.eps (standardBaseline model B) (i+1) : ℝ) *
      positionError (standardProgram model B hB) i ≤
      (rowUnit (rowPrecision model.a model.k0 model.len (i+1)) : ℝ)/2 := by
  change (windowGain net model.eps (standardBaseline model B) (i+1) : ℝ) *
      positionError (certifiedWindowProgram (offsetModel model B) B hB (i+1)) i ≤ _
  exact certifiedWindow_position_halfBudget (offsetModel model B) B hB (i+1) i (Nat.lt_succ_self _)

theorem standard_logBits_le (i : Nat) :
    certifiedWindow_logBits (offsetModel model B) (i+1) i ≤
      rowPrecision model.a model.k0 model.len (i+1) +
        (Nat.clog 2 (2 * positionCoefficient net model.eps (standardBaseline model B)) +
          3 * Nat.clog 2 (i+2)) :=
  certifiedWindow_logBits_le (offsetModel model B) (i+1) i

end Execution

private theorem real_shift_norm_le {d : Nat} (z : RealVector d) (s R : ℝ) (hz : ‖z‖ ≤ R) :
    ‖z + WithLp.toLp 2 (fun _ : Fin d => s)‖ ≤ R + Real.sqrt d * |s| :=
  (norm_add_le _ _).trans (add_le_add hz (commonOffset_norm d s).le)

private theorem rat_shift_norm_le {d : Nat} (z : Fin d → ℚ) (c : ℚ) (R : ℝ)
    (hz : ‖realVector z‖ ≤ R) :
    ‖realVector (fun i => z i + c)‖ ≤ R + Real.sqrt d * |(c : ℝ)| := by
  have eq : realVector (fun i => z i + c) =
      realVector z + WithLp.toLp 2 (fun _ : Fin d => (c : ℝ)) := by
    ext i
    exact Rat.cast_add _ _
  rw [eq]
  exact real_shift_norm_le _ _ _ hz

theorem numeric_prepare_norm_le {d : Nat} (mode : Mode d) (c : ℚ) (R : ℝ)
    (last : Option (Fin d → ℚ)) {x : Fin d → ℚ}
    (hraw : ∀ z, mode = .raw z → ‖realVector z‖ ≤ R)
    (hlast : ∀ z, last = some z → ‖realVector z‖ ≤ R)
    (hprep : (numericInput mode c).prepare last = some x) :
    ‖realVector x‖ ≤ R + Real.sqrt d * |(c : ℝ)| := by
  cases mode with
  | raw z =>
    have eq : (fun i => z i + c) = x := Option.some.inj hprep
    exact eq ▸ rat_shift_norm_le z c R (hraw z rfl)
  | feedback =>
    cases last with
    | none => cases hprep
    | some z =>
      have eq : (fun i => z i + c) = x := Option.some.inj hprep
      exact eq ▸ rat_shift_norm_le z c R (hlast z rfl)

theorem ideal_prepare_norm_le {d : Nat} (mode : Mode d) (s R : ℝ)
    (last : Option (RealVector d)) {x : RealVector d}
    (hraw : ∀ z, mode = .raw z → ‖realVector z‖ ≤ R)
    (hlast : ∀ z, last = some z → ‖z‖ ≤ R)
    (hprep : idealInput mode s last = some x) :
    ‖x‖ ≤ R + Real.sqrt d * |s| := by
  cases mode with
  | raw z =>
    have eq : realVector z + WithLp.toLp 2 (fun _ : Fin d => s) = x := Option.some.inj hprep
    exact eq ▸ real_shift_norm_le _ _ _ (hraw z rfl)
  | feedback =>
    cases last with
    | none => cases hprep
    | some z =>
      have eq : z + WithLp.toLp 2 (fun _ : Fin d => s) = x := Option.some.inj hprep
      exact eq ▸ real_shift_norm_le _ _ _ (hlast z rfl)

theorem abs_log_le_base (B : ℚ) (hB : 1 < B) : |Real.log (B : ℝ)| ≤ (B : ℝ) := by
  have hB' : (1 : ℝ) < B := by exact_mod_cast hB
  rw [abs_of_nonneg (Real.log_nonneg hB'.le)]
  linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hB')]

theorem certifiedLog_abs_le_base (B : ℚ) (hB : 1 < B) (bits : Nat) {l : ℚ}
    (hret : certifiedReturn B bits = some l) : |(l : ℝ)| ≤ (B : ℝ) := by
  have hB' : (1 : ℝ) < B := by exact_mod_cast hB
  have hunit : rowUnit bits ≤ 1 := by
    unfold rowUnit
    exact div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  have hu : (rowUnit bits : ℝ) ≤ 1 := by exact_mod_cast hunit
  have he := abs_le.mp ((certifiedReturn_error B hB bits hret).trans hu)
  exact abs_le.mpr ⟨by linarith [he.1, Real.log_nonneg hB'.le],
    by linarith [he.2, Real.log_le_sub_one_of_pos (zero_lt_one.trans hB')]⟩

theorem sqrt_dim_le (d : Nat) : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
  cases d with
  | zero => simp
  | succ n => exact Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast Nat.succ_pos n))

private theorem exactNormalize_norm_le_radius {d : Nat} [NeZero d] (eps : ℚ) (heps : 0 < eps)
    (z : RealVector d) : ‖exactNormalize eps z‖ ≤ (normalizedRadius d : ℝ) := by
  have heps' : (0 : ℝ) < eps := by exact_mod_cast heps
  refine (normalized_norm_le_sqrt (WithLp.ofLp z) _ heps').trans ((sqrt_dim_le d).trans ?_)
  simp [normalizedRadius]

theorem exactPrefix_positive_radius {d L n : Nat} [NeZero d]
    (net : Fin L → LayerWeights d) (bias : (j : Fin L) → LayerBiases (net j))
    (eps : ℚ) (heps : 0 < eps) (past : RowCache net n) (x : RealVector d)
    (t : Nat) (ht : t+1 ≤ L) :
    ‖exactPrefix net bias eps past x (t+1) ht‖ ≤ (normalizedRadius d : ℝ) :=
  exactNormalize_norm_le_radius eps heps _

theorem realPrefix_positive_radius {d L n : Nat} [NeZero d]
    (net : Fin L → LayerWeights d) (bias : (j : Fin L) → LayerBiases (net j))
    (eps : ℚ) (heps : 0 < eps) (past : RealRowCache net n) (x : RealVector d)
    (t : Nat) (ht : t+1 ≤ L) :
    ‖(realPrefix net bias eps past x (t+1) ht).hidden‖ ≤ (normalizedRadius d : ℝ) :=
  exactNormalize_norm_le_radius eps heps _

section NumericalRanges

variable {d L : Nat} {net : Fin L → LayerWeights d} (p : Program net)

/-- The hidden output is normalized, and a saved record keeps its own row's bounds. -/
def NumericRanges {n : Nat} (out : State net n) : Prop :=
  (∀ x, out.hidden = some x → ‖realVector x‖ ≤ (normalizedRadius d : ℝ)) ∧
  ∀ j h (slot : Fin n),
    ‖realVector (out.cache j h slot).key‖ ≤ ((((net j).heads h).bounds (p.radii slot.val j)).K : ℝ) ∧
    ‖realVector (out.cache j h slot).value‖ ≤ ((((net j).heads h).bounds (p.radii slot.val j)).V : ℝ)

/-- Every nonempty rational layer prefix ends in the second normalized write. -/
theorem referencePrefix_positive_radius [NeZero d] {n : Nat} (past : RowCache net n)
    (x : Fin d → ℚ) {t : Nat} (ht : t ≤ L) (htpos : 0 < t)
    (ha : 0 < p.a) (heps : 0 < p.eps) (hR : ∀ j, 0 ≤ p.radii n j) (hmax : d ≤ p.dmax) :
    ‖realVector (referencePrefix net (p.radii n) p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      past x t ht).hidden‖ ≤ (normalizedRadius d : ℝ) := by
  cases t with
  | zero => omega
  | succ t =>
    exact rationalLayer_hidden_radius net (p.radii n) _ _ p.eps p.pe p.a p.k0 p.len p.dmax
      _ _ ha heps hR hmax

theorem kvBounds_mono {d : Nat} (W : HeadWeights d) {r R : ℚ} (hr : r ≤ R) :
    ((W.bounds r).K : ℝ) ≤ ((W.bounds R).K : ℝ) ∧
    ((W.bounds r).V : ℝ) ≤ ((W.bounds R).V : ℝ) := by
  constructor <;> apply Rat.cast_le.mpr
  · exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hr (matrixBound_nonneg W.WK)) _) _
  · exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hr (matrixBound_nonneg W.WV)) _) _

/-- An actual run preserves its original birth bounds at each numerical cache slot. -/
theorem numericRun_ranges [NeZero d] (hL : 0 < L) (ha : 0 < p.a) (heps : 0 < p.eps)
    (hmax : d ≤ p.dmax) (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ p.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ p.dmax) (hR : ∀ n j, 0 ≤ p.radii n j)
    (hmono : ∀ j, Monotone (fun n => p.radii n j))
    (hinput : ∀ n (prev : State net n) x, NumericRanges p prev →
      (numericInput (p.mode n) (p.offset n)).prepare prev.hidden = some x → ∀ j : Fin L,
      ‖realVector (referencePrefix net (p.radii n) p.bias p.eps p.pe p.a p.k0 p.len p.dmax
        prev.cache x j.val j.isLt.le).hidden‖ ≤ (p.radii n j : ℝ))
    {n : Nat} {out : State net n} (hrun : numericRun p n = some out) : NumericRanges p out := by
  induction n with
  | zero =>
    have hz : empty net = out := Option.some.inj hrun
    subst out
    constructor
    · intro x h
      cases h
    · exact fun _ _ i => Fin.elim0 i
  | succ n ih =>
    let inputs := fun i => numericInput (p.mode i) (p.offset i)
    obtain ⟨prev, x, hprev, hx⟩ := runOnline_birth_input_exists net p.radii p.bias p.eps p.pe
      p.a p.k0 p.len p.dmax inputs (b := n) (Nat.lt_succ_self n) hrun
    have hbefore := ih hprev
    have hxnorm := hinput n prev x hbefore hx
    have hg := runOnline_onGrid net p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax inputs n hprev
    change (runOnline net p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax inputs n).bind
      (fun prev => step (p.radii n) p.bias p.eps p.pe p.a p.k0 p.len p.dmax prev (inputs n)) = some out at hrun
    rw [hprev, Option.bind_some] at hrun
    have hold := (step_cache_spec (p.radii n) p.bias p.eps p.pe p.a p.k0 p.len p.dmax hg hrun).1
    rw [step_eq_reference _ _ _ _ _ _ _ _ _ _ hg] at hrun
    simp only [referenceStep, hx, bind, Option.bind_some, pure, Option.some.injEq] at hrun
    subst out
    constructor
    · intro hidden hhidden
      obtain rfl := Option.some.inj hhidden
      exact referencePrefix_positive_radius p prev.cache x le_rfl hL ha heps (hR n) hmax
    · intro j h slot
      refine Fin.lastCases ?_ (fun k => ?_) slot
      · change ‖realVector (((referencePrefix net (p.radii n) p.bias p.eps p.pe p.a p.k0 p.len
          p.dmax prev.cache x L le_rfl).cache j h (Fin.last n)).key)‖ ≤ _ ∧
          ‖realVector (((referencePrefix net (p.radii n) p.bias p.eps p.pe p.a p.k0 p.len
            p.dmax prev.cache x L le_rfl).cache j h (Fin.last n)).value)‖ ≤ _
        rw [referencePrefix_cache]
        have wide (k : Fin n) := kvBounds_mono ((net j).heads h) (hmono j k.isLt.le)
        exact rationalLayer_cache_preserves_radii net (p.radii n) j (p.bias j) p.eps p.pe p.a
          p.k0 p.len p.dmax (prev.cache j) _ h ha heps (hR n) (hxnorm j) (hkmax j h) (hvmax j h)
          (fun k => (hbefore.2 j h k).1.trans (wide k).1)
          (fun k => (hbefore.2 j h k).2.trans (wide k).2) (Fin.last n)
      · rw [(hold j h k).1]
        exact hbefore.2 j h k

end NumericalRanges

/-- Each ideal cache entry is bounded at its own birth radius. The
stored hidden supplies the base vector of the next feedback position. -/
def IdealRanges {d L n : Nat} {net : Fin L → LayerWeights d}
    (p : Program net) (out : RealState net n) : Prop :=
  (∀ x, out.hidden = some x → ‖x‖ ≤ (normalizedRadius d : ℝ)) ∧
    ∀ j h (slot : Fin n),
      ‖(out.cache j h slot).key‖ ≤ ((((net j).heads h).bounds (p.radii slot.val j)).K : ℝ) ∧
      ‖(out.cache j h slot).value‖ ≤ ((((net j).heads h).bounds (p.radii slot.val j)).V : ℝ)

private theorem affineProjection_norm_margin {d k : Nat}
    (A : Matrix (Fin k) (Fin d) ℚ) (b : Fin k → ℚ) (R : ℚ) (x : RealVector d)
    (hx : ‖x‖ ≤ (R : ℝ)) :
    ‖affineProjection A b (WithLp.ofLp x)‖ ≤ (affineRadius A b R 1 : ℝ) := by
  refine (affine_norm_le A b R _ hx).trans ?_
  exact_mod_cast (show affineRadius A b R 0 ≤ affineRadius A b R 1 by
    unfold affineRadius
    linarith)

/-- The ideal trajectory independently writes its own affine projections.
The final normalization controls its stored hidden and old records keep
their bounds from their own position. -/
theorem idealRun_ranges {d L : Nat} [NeZero d] {net : Fin L → LayerWeights d}
    (p : Program net) (hL : 0 < L) (heps : 0 < p.eps)
    (hinput : ∀ n (prev : RealState net n) y, IdealRanges p prev →
      idealInput (p.mode n) (p.exactOffset n) prev.hidden = some y →
      ∀ j : Fin L, ‖(realPrefix net p.bias p.eps prev.cache y j.val j.isLt.le).hidden‖ ≤ (p.radii n j : ℝ))
    (n : Nat) {out : RealState net n} (hrun : idealRun p n = some out) :
    IdealRanges p out := by
  induction n with
  | zero =>
    have he : (⟨fun _ _ i => Fin.elim0 i, none⟩ : RealState net 0) = out := Option.some.inj hrun
    subst out
    refine ⟨?_, fun _ _ i => Fin.elim0 i⟩
    intro x hx
    cases hx
  | succ n ih =>
    simp only [idealRun] at hrun
    cases hp : idealRun p n with
    | none => simp [hp, bind] at hrun
    | some prev =>
      have hprev := ih hp
      have hstep : idealStep p prev = some out := by
        simpa only [hp, bind, Option.bind_some] using hrun
      unfold idealStep at hstep
      cases hprep : idealInput (p.mode n) (p.exactOffset n) prev.hidden with
      | none => simp [hprep, bind] at hstep
      | some y =>
        simp only [hprep, bind, Option.bind_some, pure, Option.some.injEq] at hstep
        let row := realPrefix net p.bias p.eps prev.cache y L le_rfl
        have hh : out.hidden = some row.hidden := by rw [← hstep]; rfl
        have hc (j : Fin L) (h : Fin (net j).headCount) :
            out.cache j h = Fin.snoc (prev.cache j h)
              (realProjectKV ((net j).heads h)
                (realPrefix net p.bias p.eps prev.cache y j.val j.isLt.le).hidden) := by
          rw [← hstep]
          exact congrFun (realPrefix_cache net p.bias p.eps prev.cache y L le_rfl j) h
        refine ⟨?_, fun j h slot => ?_⟩
        · intro x hx
          rw [hh] at hx
          rw [← Option.some.inj hx]
          have hnorm (t : Nat) (ht : t ≤ L) (ht0 : 0 < t) :
              ‖(realPrefix net p.bias p.eps prev.cache y t ht).hidden‖ ≤ (normalizedRadius d : ℝ) := by
            cases t with
            | zero => omega
            | succ k => exact realPrefix_positive_radius net p.bias p.eps heps prev.cache y k ht
          exact hnorm L le_rfl hL
        · rw [hc j h]
          refine Fin.lastCases ?_ (fun k => ?_) slot
          · simp only [Fin.snoc_last, Fin.val_last, realProjectKV]
            have hx := hinput n prev y hprev hprep j
            exact ⟨affineProjection_norm_margin _ _ _ _ hx,
              affineProjection_norm_margin _ _ _ _ hx⟩
          · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hprev.2 j h k

section ModelRanges

variable {d L vocab : Nat} {net : Fin L → LayerWeights d}
  (model : StandardModel net vocab) (B : ℚ) (hB : 1 < B)

private theorem standard_raw_norm_le (i : Nat) (j : Fin L) (hj : j.val = 0)
    (x : Fin d → ℚ) (hx : standardMode model i = .raw x) :
    ‖realVector x‖ ≤ (noPERadius model.embedding j : ℝ) := by
  cases h : model.rows i with
  | none => simp [standardMode, h] at hx
  | some tok =>
    have he : model.embedding tok = x := by simpa only [standardMode, h, Mode.raw.injEq] using hx
    subst x
    exact rawNorm_le_noPERadius model.embedding j hj tok

private theorem normalizedRadius_le_base (j : Fin L) :
    (normalizedRadius d : ℝ) ≤ (noPERadius model.embedding j : ℝ) := by
  exact Rat.cast_le.mpr (normalizedRadius_le_noPERadius model.embedding j)

include hB in
private theorem exactOffset_abs_le (i : Nat) :
    |exactWindow_offset B i| ≤ (i : ℝ) * (B : ℝ) := by
  unfold exactWindow_offset
  rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
  exact mul_le_mul_of_nonneg_left (abs_log_le_base B hB) (Nat.cast_nonneg i)

private theorem standardOffset_abs_le (i : Nat) :
    |(standardOffset model B hB i : ℝ)| ≤ (i : ℝ) * (B : ℝ) := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  unfold standardOffset certifiedWindow_offset
  simp only [Rat.cast_neg, Rat.cast_mul, Rat.cast_natCast, abs_neg, abs_mul,
    abs_of_nonneg hi]
  exact mul_le_mul_of_nonneg_left
    (certifiedLog_abs_le_base B hB _ (certifiedWindow_log_returns (offsetModel model B) B hB (i+1) i))
    (Nat.cast_nonneg i)

include hB in
private theorem standard_firstRadius_majorizes (i : Nat) (j : Fin L) (hj : j.val = 0) :
    (noPERadius model.embedding j : ℝ) + Real.sqrt d * ((i : ℝ) * (B : ℝ)) ≤
      (standardRadius model B i j : ℝ) := by
  let A : ℝ := noPERadius model.embedding j
  let D : ℝ := (d : ℝ) * (B : ℝ)
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast zero_le_one.trans hB.le
  have hnormalized : 0 ≤ (normalizedRadius d : ℝ) := by unfold normalizedRadius; positivity
  have hA : 0 ≤ A := hnormalized.trans (normalizedRadius_le_base model j)
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) hB0
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ (i : ℝ)+2 := by linarith
  have h2 : (i : ℝ) ≤ (i : ℝ)+2 := by linarith
  calc
    _ ≤ A + (d : ℝ) * ((i : ℝ) * (B : ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (sqrt_dim_le d) (mul_nonneg hi hB0))
    _ = A * 1 + D * i := by dsimp [D]; ring
    _ ≤ A * ((i : ℝ)+2) + D * ((i : ℝ)+2) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hA) (mul_le_mul_of_nonneg_left h2 hD)
    _ = (standardRadius model B i j : ℝ) := by
      simp only [standardRadius, windowRadius, standardBaseline, hj, if_pos, Rat.cast_mul,
        Rat.cast_add, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, A, D]
      ring

private theorem standard_numeric_prepared (i : Nat) (j : Fin L) (hj : j.val = 0)
    (last : Option (Fin d → ℚ)) {x : Fin d → ℚ}
    (hlast : ∀ y, last = some y → ‖realVector y‖ ≤ (normalizedRadius d : ℝ))
    (hx : (numericInput (standardMode model i) (standardOffset model B hB i)).prepare last = some x) :
    ‖realVector x‖ ≤ (standardRadius model B i j : ℝ) := by
  have hx' := numeric_prepare_norm_le (standardMode model i) (standardOffset model B hB i)
    (noPERadius model.embedding j) last (standard_raw_norm_le model i j hj)
    (fun y hy => (hlast y hy).trans (normalizedRadius_le_base model j)) hx
  exact hx'.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (standardOffset_abs_le model B hB i) (Real.sqrt_nonneg _))).trans
      (standard_firstRadius_majorizes model B hB i j hj))

include hB in
private theorem standard_ideal_prepared (i : Nat) (j : Fin L) (hj : j.val = 0)
    (last : Option (RealVector d)) {x : RealVector d}
    (hlast : ∀ y, last = some y → ‖y‖ ≤ (normalizedRadius d : ℝ))
    (hx : idealInput (standardMode model i) (exactWindow_offset B i) last = some x) :
    ‖x‖ ≤ (standardRadius model B i j : ℝ) := by
  have hx' := ideal_prepare_norm_le (standardMode model i) (exactWindow_offset B i)
    (noPERadius model.embedding j) last (standard_raw_norm_le model i j hj)
    (fun y hy => (hlast y hy).trans (normalizedRadius_le_base model j)) hx
  exact hx'.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (exactOffset_abs_le B hB i) (Real.sqrt_nonneg _))).trans
      (standard_firstRadius_majorizes model B hB i j hj))

private theorem standardRadius_after_first (i : Nat) (j : Fin L) (hj : j.val ≠ 0) :
    standardRadius model B i j = normalizedRadius d := by
  simp only [standardRadius, windowRadius, standardBaseline, if_neg hj]

private theorem standard_numeric_layer_inputs [NeZero d] (ha : 0 < model.a)
    (heps : 0 < model.eps) (hmax : d ≤ model.dmax) (n : Nat) (prev : State net n)
    (x : Fin d → ℚ) (hprev : NumericRanges (standardProgram model B hB) prev)
    (hprep : (numericInput (standardMode model n) (standardOffset model B hB n)).prepare prev.hidden = some x)
    (j : Fin L) :
    ‖realVector (referencePrefix net (standardRadius model B n) model.bias model.eps true
      model.a model.k0 model.len model.dmax prev.cache x j.val j.isLt.le).hidden‖ ≤
        (standardRadius model B n j : ℝ) := by
  by_cases hj : j.val = 0
  · obtain ⟨k, hk⟩ := j
    change k = 0 at hj
    subst k
    exact standard_numeric_prepared model B hB n ⟨0, hk⟩ rfl prev.hidden hprev.1 hprep
  · rw [standardRadius_after_first model B n j hj]
    exact referencePrefix_positive_radius (standardProgram model B hB) prev.cache x j.isLt.le
      (Nat.pos_of_ne_zero hj) ha heps (standardRadius_nonneg model B hB n) hmax

private theorem standard_localExact_layer_inputs [NeZero d] (heps : 0 < model.eps)
    (n : Nat) (prev : State net n) (x : Fin d → ℚ)
    (hprev : NumericRanges (standardProgram model B hB) prev)
    (hprep : (numericInput (standardMode model n) (standardOffset model B hB n)).prepare prev.hidden = some x)
    (j : Fin L) :
    ‖exactPrefix net model.bias model.eps prev.cache (realVector x) j.val j.isLt.le‖ ≤
      (standardRadius model B n j : ℝ) := by
  by_cases hj : j.val = 0
  · simp only [hj, exactPrefix]
    exact standard_numeric_prepared model B hB n j hj prev.hidden hprev.1 hprep
  · rw [standardRadius_after_first model B n j hj]
    have hnorm (t : Nat) (ht : t ≤ L) (ht0 : 0 < t) :
        ‖exactPrefix net model.bias model.eps prev.cache (realVector x) t ht‖ ≤ (normalizedRadius d : ℝ) := by
      cases t with
      | zero => omega
      | succ k => exact exactPrefix_positive_radius net model.bias model.eps heps prev.cache (realVector x) k ht
    exact hnorm j.val j.isLt.le (Nat.pos_of_ne_zero hj)

private theorem standard_ideal_layer_inputs [NeZero d] (heps : 0 < model.eps)
    (n : Nat) (prev : RealState net n) (x : RealVector d)
    (hprev : IdealRanges (standardProgram model B hB) prev)
    (hprep : idealInput (standardMode model n) (exactWindow_offset B n) prev.hidden = some x)
    (j : Fin L) :
    ‖(realPrefix net model.bias model.eps prev.cache x j.val j.isLt.le).hidden‖ ≤
      (standardRadius model B n j : ℝ) := by
  by_cases hj : j.val = 0
  · obtain ⟨k, hk⟩ := j
    change k = 0 at hj
    subst k
    exact standard_ideal_prepared model B hB n ⟨0, hk⟩ rfl prev.hidden hprev.1 hprep
  · rw [standardRadius_after_first model B n j hj]
    have hnorm (t : Nat) (ht : t ≤ L) (ht0 : 0 < t) :
        ‖(realPrefix net model.bias model.eps prev.cache x t ht).hidden‖ ≤ (normalizedRadius d : ℝ) := by
      cases t with
      | zero => omega
      | succ k => exact realPrefix_positive_radius net model.bias model.eps heps prev.cache x k ht
    exact hnorm j.val j.isLt.le (Nat.pos_of_ne_zero hj)

/-- The actual numerical output is normalized and every record satisfies the
K/V bounds of its birth row, with the margin for its actual rounded write. -/
theorem standard_numeric_birth_ranges [NeZero d]
    (hL : 0 < L) (ha : 0 < model.a) (heps : 0 < model.eps) (hmax : d ≤ model.dmax)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ model.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ model.dmax)
    {n : Nat} {out : State net n} (hrun : runStandardOnline model B hB n = some out) :
    NumericRanges (standardProgram model B hB) out :=
  numericRun_ranges (standardProgram model B hB) hL ha heps hmax hkmax hvmax
    (standardRadius_nonneg model B hB) (standardRadius_mono model B hB)
    (standard_numeric_layer_inputs model B hB ha heps hmax) hrun

/-- In the independent ideal trajectory the same birth radii bound its own
unrounded projections and the final exact normalization bounds its hidden. -/
theorem standard_ideal_birth_ranges [NeZero d]
    (hL : 0 < L) (heps : 0 < model.eps) {n : Nat} {out : RealState net n}
    (hrun : idealRun (standardProgram model B hB) n = some out) :
    IdealRanges (standardProgram model B hB) out :=
  idealRun_ranges (standardProgram model B hB) hL heps
    (standard_ideal_layer_inputs model B hB heps) n hrun

/-- The actual numerical writes and the independent ideal writes both
satisfy the input and frozen-cache radii of the next row. -/
theorem standard_ranges [NeZero d] (hL : 0 < L) (ha : 0 < model.a) (heps : 0 < model.eps)
    (hmax : d ≤ model.dmax) (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ model.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ model.dmax)
    (J : Nat) : WindowRadii (standardProgram model B hB) J := by
  intro n _ num ideal x y hn hi hx hy
  have hnum := standard_numeric_birth_ranges model B hB hL ha heps hmax hkmax hvmax hn
  have hideal := standard_ideal_birth_ranges model B hB hL heps hi
  refine ⟨standard_numeric_layer_inputs model B hB ha heps hmax n num x hnum hx,
    standard_localExact_layer_inputs model B hB heps n num x hnum hx,
    standard_ideal_layer_inputs model B hB heps n ideal y hideal hy, ?_, ?_, ?_⟩
  · intro j h k
    exact (hnum.2 j h k).1.trans (kvBounds_mono ((net j).heads h)
      (standardRadius_mono model B hB j k.isLt.le)).1
  · intro j h k
    exact (hnum.2 j h k).2.trans (kvBounds_mono ((net j).heads h)
      (standardRadius_mono model B hB j k.isLt.le)).2
  · intro j h k
    exact (hideal.2 j h k).2.trans (kvBounds_mono ((net j).heads h)
      (standardRadius_mono model B hB j k.isLt.le)).2

end ModelRanges

theorem windowGain_mono {d L : Nat} (net : Fin L → LayerWeights d)
    (eps : ℚ) (baseline : Fin L → ℚ) : Monotone (windowGain net eps baseline) := by
  intro i J hij
  unfold windowGain
  by_cases hC : 0 ≤ windowCoefficient net eps baseline
  · apply max_le_max_left
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_left _ hC
    have hij' : ((i+1 : Nat) : ℚ) ≤ ((J+1 : Nat) : ℚ) := by exact_mod_cast Nat.succ_le_succ hij
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hij' _
  · have hz (n : Nat) :
        ⌈windowCoefficient net eps baseline * ((n+1 : Nat) : ℚ)^2⌉₊ = 0 :=
      Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (sq_nonneg _))
    rw [hz i, hz J]

theorem rowUnit_rowPrecision_le_initial (a k0 len i : Nat) :
    (rowUnit (rowPrecision a k0 len (i+1)) : ℝ) ≤ (rowUnit (rowPrecision a k0 len 1) : ℝ) := by
  have hq : rowPrecision a k0 len 1 ≤ rowPrecision a k0 len (i+1) :=
    Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega : len+1+2 ≤ len+(i+1)+2) k0)
  apply Rat.cast_le.mpr
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hq)

private theorem close_weaken {d L n : Nat} {net : Fin L → LayerWeights d}
    {num : State net n} {ideal : RealState net n} {E F : ℝ}
    (h : RecordClose E num ideal) (hle : E ≤ F) : RecordClose F num ideal := by
  refine ⟨?_, fun j k i => ⟨(h.2 j k i).1.trans hle, (h.2 j k i).2.trans hle⟩⟩
  have hh := h.1
  cases hn : num.hidden <;> cases hi : ideal.hidden <;> simp only [HiddenClose, hn, hi] at hh ⊢
  all_goals first | exact hh | exact hh.trans hle

section Trajectory

variable {d L vocab : Nat} {net : Fin L → LayerWeights d}
  (model : StandardModel net vocab) (B : ℚ) (hB : 1 < B)

private theorem standard_numeric_exists (first : ∃ tok, model.rows 0 = some tok) (i : Nat) :
    ∃ out, runStandardOnline model B hB i = some out := by
  cases i with
  | zero => exact ⟨empty net, rfl⟩
  | succ i =>
    obtain ⟨tok, htok⟩ := first
    have hraw : numericInput (standardMode model 0) (standardOffset model B hB 0) =
        .raw (fun j => model.embedding tok j + standardOffset model B hB 0) := by
      simp only [standardMode, htok, numericInput]
    obtain ⟨out, _, hrun, _⟩ := runOnline_has_hidden net (standardRadius model B)
      model.bias model.eps true model.a model.k0 model.len model.dmax
      (fun n => numericInput (standardMode model n) (standardOffset model B hB n)) hraw i
    exact ⟨out, hrun⟩

/-- Spend the positional half-budget using the gain of this row. The
window gain replaces only the multiplier of the previous-record error. -/
theorem standard_trajectory_step_error [NeZero d]
    {J i : Nat} (hi : i < J) {E : ℝ} (hE : 0 ≤ E)
    (hL : 0 < L) (ha : 0 < model.a) (heps : 0 < model.eps)
    (hmax : d ≤ model.dmax) (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ model.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ model.dmax)
    {num : State net i} {next : State net (i+1)} {ideal : RealState net i}
    (hnum : runStandardOnline model B hB i = some num)
    (hnext : runStandardOnline model B hB (i+1) = some next)
    (hideal : idealRun (standardProgram model B hB) i = some ideal)
    (hclose : RecordClose E num ideal) :
    ∃ idealNext, idealStep (standardProgram model B hB) ideal = some idealNext ∧
      RecordClose ((windowGain net model.eps (standardBaseline model B) J : ℝ) * E +
        (rowUnit (rowPrecision model.a model.k0 model.len (i+1)) : ℝ)) next idealNext := by
  let p := standardProgram model B hB
  let Ki := windowGain net model.eps (standardBaseline model B) (i+1)
  let KJ := windowGain net model.eps (standardBaseline model B) J
  have hKi : (1 : ℝ) ≤ (Ki : ℝ) := by
    exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2)
      (windowGain_ge_two net model.eps (standardBaseline model B) (i+1)))
  have hle : (Ki : ℝ) ≤ (KJ : ℝ) := by
    exact_mod_cast (windowGain_mono net model.eps (standardBaseline model B) (Nat.succ_le_of_lt hi))
  have hfit : GainFits net p.eps (p.radii i) (Ki : ℝ) :=
    gainFits_window net model.eps (standardBaseline model B) (standardRadius model B i) (i+1)
      heps.le (standardBaseline_nonneg model B hB) (standardRadius_nonneg model B hB i)
      (fun _ => le_rfl) hwidth
  obtain ⟨idealNext, hstep, herr⟩ := runOnline_trajectory_step_error p hE hKi
    hnum hnext hclose heps hmax hwidth hkmax hvmax hfit
    (fun x y hx hy => standard_ranges model B hB hL ha heps hmax hkmax hvmax J
      i hi num ideal x y hnum hideal hx hy)
  have hcharge : localCharge p (Ki : ℝ) i ≤ (rowUnit (rowPrecision model.a model.k0 model.len (i+1)) : ℝ) :=
    localCharge_le_rowUnit p (Ki : ℝ) i (standard_position_halfBudget model B hB i)
  exact ⟨idealNext, hstep, close_weaken herr (add_le_add (mul_le_mul_of_nonneg_right hle hE) hcharge)⟩

private noncomputable def envelope (K η : ℝ) : Nat → ℝ
  | 0 => 0
  | i+1 => K * envelope K η i + η

private theorem envelope_nonneg (K η : ℝ) (hK : 0 ≤ K) (hη : 0 ≤ η) (i : Nat) :
    0 ≤ envelope K η i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact add_nonneg (mul_nonneg hK ih) hη

/-- The actual standard program and its independent real counterpart
satisfy a uniform record bound for every prefix of an observation window. -/
theorem runStandardOnline_trajectory_error [NeZero d] (J : Nat)
    (first : ∃ tok, model.rows 0 = some tok)
    (hL : 0 < L) (ha : 0 < model.a) (heps : 0 < model.eps)
    (hmax : d ≤ model.dmax) (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ model.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ model.dmax)
    (i : Nat) (hi : i ≤ J) :
    ∃ (num : State net i) (ideal : RealState net i),
      runStandardOnline model B hB i = some num ∧ idealRun (standardProgram model B hB) i = some ideal ∧
        RecordClose ((J : ℝ) * (windowGain net model.eps (standardBaseline model B) J : ℝ)^J *
          (rowUnit (rowPrecision model.a model.k0 model.len 1) : ℝ)) num ideal := by
  let K : ℝ := windowGain net model.eps (standardBaseline model B) J
  let η : ℝ := rowUnit (rowPrecision model.a model.k0 model.len 1)
  have hη : 0 ≤ η := by unfold η rowUnit; positivity
  have hK : 1 ≤ K := by
    change (1 : ℝ) ≤ (windowGain net model.eps (standardBaseline model B) J : ℝ)
    exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2)
      (windowGain_ge_two net model.eps (standardBaseline model B) J))
  have hprefix (t : Nat) (ht : t ≤ J) :
      ∃ (num : State net t) (ideal : RealState net t),
        runStandardOnline model B hB t = some num ∧
          idealRun (standardProgram model B hB) t = some ideal ∧
          RecordClose (envelope K η t) num ideal := by
    induction t with
    | zero =>
      let initial : RealState net 0 := ⟨fun _ _ k => Fin.elim0 k, none⟩
      exact ⟨empty net, initial, rfl, rfl, trivial, fun _ _ k => Fin.elim0 k⟩
    | succ t ih =>
      obtain ⟨num, ideal, hn, hr, hc⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨next, hnext⟩ := standard_numeric_exists model B hB first (t+1)
      obtain ⟨idealNext, hstep, herr⟩ := standard_trajectory_step_error model B hB ht
        (envelope_nonneg K η (zero_le_one.trans hK) hη t) hL ha heps hmax hwidth hkmax hvmax
        hn hnext hr hc
      have hidealNext : idealRun (standardProgram model B hB) (t+1) = some idealNext := by
        simp only [idealRun, hr, bind, Option.bind_some, hstep]
      have hηt := rowUnit_rowPrecision_le_initial model.a model.k0 model.len t
      exact ⟨next, idealNext, hnext, hidealNext, close_weaken herr (add_le_add le_rfl hηt)⟩
  obtain ⟨num, ideal, hn, hr, hc⟩ := hprefix i hi
  have hbound := finite_window_bound (envelope K η) (fun _ => η) J K η hK hη rfl
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) i hi
  exact ⟨num, ideal, hn, hr, close_weaken hc hbound⟩

end Trajectory

section Checks

private def testBase : ℚ := 3/2
private theorem testBase_gt : 1 < testBase := by norm_num [testBase]

private def noLayers (j : Fin 0) : LayerWeights 2 := Fin.elim0 j

private def feedbackModel : StandardModel noLayers 1 where
  embedding _ := ![1, 3]
  rows
    | 0 => some 0
    | _ + 1 => none
  bias j := Fin.elim0 j
  eps := 16
  a := 1
  k0 := 1
  len := 1
  dmax := 2

-- Isolate the input protocol: both coordinates travel through two feedback
-- steps, with each step's own offset added once.
#guard
  let first := standardOffset feedbackModel testBase testBase_gt 1
  let second := standardOffset feedbackModel testBase testBase_gt 2
  (runStandardOnline feedbackModel testBase testBase_gt 3).map
      (fun out => out.hidden.map List.ofFn) ==
    some (some [(1 + first) + second, (3 + first) + second])

private def testNet (_ : Fin 1) : LayerWeights 1 where
  headCount := 1
  heads _ := ⟨1, 1, 0, fun _ _ => 1, fun _ _ => -1, 0, 0, 0⟩
  ffnDim := 0
  WO := 0
  W1 := 0
  W2 := 0

private def testModel : StandardModel testNet 1 where
  embedding _ _ := 1/3
  rows
    | 0 => some 0
    | _ + 1 => none
  bias j := LayerBiases.zero (testNet j)
  eps := 16
  a := 1
  k0 := 1
  len := 1
  dmax := 1

private def testHead : Fin (testNet 0).headCount := ⟨0, by change 0 < 1; decide⟩
private def testCoord : Fin 1 := 0

private def recordSnapshot {n : Nat} (out : State testNet n) :=
  List.ofFn fun i : Fin n =>
    (out.birth 0 testHead i, (out.cache 0 testHead i).key testCoord,
      (out.cache 0 testHead i).value testCoord)

-- A genuine nonempty layer writes both K/V and its grid. Observe the
-- common prefix through two horizon bounds, then extend it by feedback.
#guard
  match observeStandard testModel testBase testBase_gt 2 2 le_rfl,
      observeStandard testModel testBase testBase_gt 4 2 (by decide),
      runStandardOnline testModel testBase testBase_gt 3 with
  | some first, some same, some later =>
    recordSnapshot first == recordSnapshot same &&
      first.hidden.map List.ofFn == same.hidden.map List.ofFn &&
      recordSnapshot first == (recordSnapshot later).take 2 &&
      later.birth 0 testHead 0 != later.birth 0 testHead (Fin.last 2)
  | _, _, _ => false

#guard standardOffset testModel testBase testBase_gt 0 == 0

end Checks

#print axioms numericRun_standardProgram
#print axioms standard_commonPrefix
#print axioms standard_cache_persists
#print axioms standard_position_halfBudget
#print axioms standard_logBits_le
#print axioms numeric_prepare_norm_le
#print axioms ideal_prepare_norm_le
#print axioms abs_log_le_base
#print axioms certifiedLog_abs_le_base
#print axioms sqrt_dim_le
#print axioms exactPrefix_positive_radius
#print axioms realPrefix_positive_radius
#print axioms referencePrefix_positive_radius
#print axioms kvBounds_mono
#print axioms numericRun_ranges
#print axioms idealRun_ranges
#print axioms standard_numeric_birth_ranges
#print axioms standard_ideal_birth_ranges
#print axioms standard_ranges
#print axioms windowGain_mono
#print axioms rowUnit_rowPrecision_le_initial
#print axioms standard_trajectory_step_error
#print axioms runStandardOnline_trajectory_error

end CoconutDecember.PEJ6StandardOnlineTrajectory

