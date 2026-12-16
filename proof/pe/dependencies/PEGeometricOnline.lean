import PEGeometricEOSRun
import PELogSeries

/-! Use the rational J.11 log approximation at each position's online
precision. Compose its error with the actual frozen cache and J.3 head. -/
namespace CoconutDecember.PEGeometricOnline
open J5 PEGeometricPrefix PEGeometricNumeric PEGeometricEOSRun I4 I10

variable {p L n : ℕ}

/-- Position j is zero-based; its budget is computed at row j+1. -/
def onlineOffset (B Cpe : ℚ) (a n j : ℕ) : ℚ :=
  let bits := peLogBits (rowPrecision a 2 n (j+1)) (j+1) Cpe;
  -((j : ℚ) * PELogSeries.logApprox B bits)

def withOnlineOffset (plan : Plan p L) (B Cpe : ℚ) (n : ℕ) : Plan p L :=
  { plan with offset := onlineOffset B Cpe plan.a n }

/-- J.11's certified tail and the row-dependent J.12 precision imply
a scalar input-position error no bigger than one row unit. -/
theorem onlineOffset_error (B Cpe : ℚ) (a n j : ℕ) (hB : 1 < B) (hCpe : 1 ≤ Cpe) :
    |(onlineOffset B Cpe a n j : ℝ) - PEGeometricReference.offset (B : ℝ) j| ≤
      (rowUnit (rowPrecision a 2 n (j+1)) : ℝ) := by
  let q := rowPrecision a 2 n (j+1)
  let b := peLogBits q (j+1) Cpe
  have ht := (peLogBits_le_iff q (j+1) Cpe b (zero_lt_one.trans_le hCpe)).1 le_rfl
  let d : ℚ := 2*Cpe*(((j+1 : ℕ) : ℚ)+1)^3
  have hd : 0 < d := by dsimp [d]; positivity
  have hj : (j : ℚ) ≤ d := by
    let x : ℚ := ((j+1 : ℕ) : ℚ) + 1
    have hx : 1 ≤ x := by dsimp [x]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) j]
    have hjx : (j : ℚ) ≤ x := by dsimp [x]; push_cast; linarith
    have hxd : x^3 ≤ d := by
      change x^3 ≤ 2*Cpe*x^3
      have hc : (1:ℚ) ≤ 2*Cpe := by linarith
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (show 0 ≤ x^3 by positivity)
    have hxpow : x ≤ x^3 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hx (by decide : (1:ℕ) ≤ 3))
    exact hjx.trans (hxpow.trans hxd)
  have hboundQ : (j : ℚ) * rowUnit b ≤ rowUnit q := by
    change rowUnit b ≤ rowUnit q / d at ht
    have hu : 0 ≤ rowUnit q := by unfold rowUnit; positivity
    calc
      _ ≤ (j:ℚ) * (rowUnit q / d) := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
      _ ≤ d * (rowUnit q / d) := mul_le_mul_of_nonneg_right hj (div_nonneg hu hd.le)
      _ = _ := by rw [mul_comm, div_mul_cancel₀ _ hd.ne']
  have h : |(onlineOffset B Cpe a n j : ℝ) - PEGeometricReference.offset (B : ℝ) j| ≤
      (j : ℝ) * (rowUnit b : ℝ) := by
    simpa only [onlineOffset, b, q, PEGeometricReference.offset, neg_mul] using
      PELogSeries.offset_error B hB b j
  exact h.trans (by exact_mod_cast hboundQ)

/-- The compiled online EOS call evaluates J.11 at every prompt birth
and uses the actual rational attention and the two internal normalizations. -/
def eosOnline (hp : 5 ≤ p) (plan : Plan p L) (w : Fin n → Bool)
    (B Cpe : ℚ) (l : PECleanup.Layout p) (q0 init : Fin p) (eps K : ℚ) :=
  eosFirstBlock hp (withOnlineOffset plan B Cpe n) w l q0 init eps K

/-- One uniform dyadic unit bounds the grid unit at each earlier birth,
including BOS and EOS on an empty input. -/
theorem birthGrid_le_prefill_unit (plan : Plan p L) (n j : ℕ) :
    (1:ℝ) / (2:ℝ)^(birthGrid plan n j) ≤ 1 / (2:ℝ)^(plan.a*(n+2)^2) := by
  have hq : rowPrecision plan.a 2 n (j+1) ≤ birthGrid plan n j := by
    unfold birthGrid PEOnlineCleanup.rowGrid peStorageBits
    omega
  have hd : (1:ℝ) / (2:ℝ)^(birthGrid plan n j) ≤
      (rowUnit (rowPrecision plan.a 2 n (j+1)) : ℝ) := by
    simp only [rowUnit, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hq)
  exact hd.trans (PEPrefillBound.row_error_unit_le plan.a n j)

/-- Numeric observations wired to the reference on the whole prompt.
No log, per-key, per-value, exponential or head-scale approximation
certificate is supplied by the caller. The remaining norm and layer
budget hypotheses are the shared evaluator's range conditions. -/
theorem onlinePrompt_observation_error (plan : Plan p L) (w : Fin n → Bool)
    (B Cpe : ℚ) (hB : 1 < B) (hCpe : 1 ≤ Cpe)
    (hr : 0 < plan.r) (hpSq : p = plan.r^2) (hm : 2 ≤ plan.m)
    (hC : 0 < plan.C (n+2)) (hM : 0 < plan.M (n+2) plan.first)
    (hR : 0 ≤ plan.radius (n+2)) :
    let online := withOnlineOffset plan B Cpe n
    let δ : ℝ := 1 / (2:ℝ)^(plan.a*(n+2)^2)
    let τ := (peBudget (rowPrecision plan.a 2 n (n+2)) (plan.C (n+2)) (plan.M (n+2) plan.first) : ℝ)
    let obs := PEGeometricReference.observations (plan.m : ℝ) (B : ℝ) w
    let out := (promptRun online w).2
    |(out (digitLane plan.hp) : ℝ) - obs.1| ≤ τ + 5*δ ∧
    |(out (bosLane plan.hp) : ℝ) - obs.2| ≤ τ + 5*δ := by
  dsimp only
  let online := withOnlineOffset plan B Cpe n
  let δ : ℝ := 1 / (2:ℝ)^(plan.a*(n+2)^2)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hkey (j : Fin (n+2)) :
      |(online.offset j.val : ℝ) - PEGeometricReference.offset (B : ℝ) j.val| +
        1 / (2:ℝ)^(birthGrid online n j.val) ≤ 2*δ := by
    have hpos := (onlineOffset_error B Cpe plan.a n j.val hB hCpe).trans
      (PEPrefillBound.row_error_unit_le plan.a n j.val)
    have hgrid := birthGrid_le_prefill_unit online n j.val
    change |(online.offset j.val : ℝ) - PEGeometricReference.offset (B : ℝ) j.val| ≤ δ at hpos
    change 1 / (2:ℝ)^(birthGrid online n j.val) ≤ δ at hgrid
    linarith only [hpos, hgrid]
  let W := weights plan.hp plan.r
  have hV : (1 : ℝ) ≤ ((W.bounds (plan.radius (n+2))).V : ℝ) := by
    change (1:ℝ) ≤ (affineRadius W.WV W.bV (plan.radius (n+2)) 1 : ℚ)
    exact_mod_cast (show (1:ℚ) ≤ affineRadius W.WV W.bV (plan.radius (n+2)) 1 by
      unfold affineRadius
      linarith only [mul_nonneg (matrixBound_nonneg W.WV) hR, biasBound_nonneg W.bV])
  have hNorm (j : Fin (n+2)) : ‖realVector (promptCache online w j).value‖ ≤
      ((weights plan.hp plan.r).bounds (plan.radius (n+2))).V := by
    rw [promptCache_birth]
    exact (birthKV_value_norm_le_one online n j.val _ hm).trans hV
  have h := promptRun_observation_error online w (B : ℝ) (2*δ) δ hr hpSq hm hC hM
    (by positivity) hkey (fun j => birthGrid_le_prefill_unit online n j.val) hNorm
  let τ : ℝ := (peBudget (rowPrecision plan.a 2 n (n+2)) (plan.C (n+2))
    (plan.M (n+2) plan.first) : ℝ)
  have hBudget : τ + δ + 2*(2*δ) = τ + 5*δ := by ring
  exact ⟨h.1.trans_eq hBudget, h.2.trans_eq hBudget⟩

/-- Explicit input to the numerical first normalization at EOS. -/
def eosBeforeFirstNorm (hp : 5 ≤ p) (plan : Plan p L) (w : Fin n → Bool) (B Cpe : ℚ) :
    Fin (p+p) → ℚ :=
  let read := (promptRun (withOnlineOffset plan B Cpe n) w).2
  PEGeometricLoadQ.attentionResidualQ hp
    (shifted (rawEmbedding plan.hp plan.m .eos) (onlineOffset B Cpe plan.a n (n+1)))
    (read (digitLane plan.hp)) (read (bosLane plan.hp))

private theorem paired_observations_error (hp : 5 ≤ p) (a b c d e : ℝ)
    (ha : |a-c| ≤ e) (hb : |b-d| ≤ e) (i : Fin (p+p)) :
    |pair (PEBirthRange.observations (PEEOSReferenceLoad.obsNSlot hp) (PEEOSReferenceLoad.obsBSlot hp) a b) i -
     pair (PEBirthRange.observations (PEEOSReferenceLoad.obsNSlot hp) (PEEOSReferenceLoad.obsBSlot hp) c d) i| ≤ 2*e := by
  have he : 0 ≤ e := (abs_nonneg _).trans ha
  have hh (j : Fin p) :
      |PEBirthRange.observations (PEEOSReferenceLoad.obsNSlot hp) (PEEOSReferenceLoad.obsBSlot hp) a b j -
       PEBirthRange.observations (PEEOSReferenceLoad.obsNSlot hp) (PEEOSReferenceLoad.obsBSlot hp) c d j| ≤ 2*e := by
    unfold PEBirthRange.observations
    split_ifs with hN hB hB
    · rw [show a + b - (c + d) = (a-c) + (b-d) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    · simp only [add_zero]
      exact ha.trans (by linarith)
    · simp only [zero_add]
      exact hb.trans (by linarith)
    · simp
      linarith
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [pair, Fin.append_left] using hh j
  · simp only [pair, Fin.append_right, neg_sub_neg]
    rw [abs_sub_comm]
    exact hh j

/-- The first residual (B.7) has a pointwise PE error bound from the online
head and positional shift, before either LayerNorm is applied. -/
theorem eosBeforeFirstNorm_error (hp : 5 ≤ p) (plan : Plan p L) (w : Fin n → Bool)
    (B Cpe : ℚ) (hB : 1 < B) (hCpe : 1 ≤ Cpe)
    (hr : 0 < plan.r) (hpSq : p = plan.r^2) (hm : 2 ≤ plan.m)
    (hC : 0 < plan.C (n+2)) (hM : 0 < plan.M (n+2) plan.first) (hR : 0 ≤ plan.radius (n+2))
    (i : Fin (p+p)) :
    let δ : ℝ := 1 / (2:ℝ)^(plan.a*(n+2)^2)
    let τ := (peBudget (rowPrecision plan.a 2 n (n+2)) (plan.C (n+2))
      (plan.M (n+2) plan.first) : ℝ)
    let obs := PEGeometricReference.observations (plan.m : ℝ) (B : ℝ) w
    |(eosBeforeFirstNorm hp plan w B Cpe i : ℝ) -
      (pair (PEEOSReferenceLoad.eosHalf hp obs.1 obs.2) i +
        PEGeometricReference.offset (B : ℝ) (n+1))| ≤ δ + 2*(τ + 5*δ) := by
  dsimp only
  let δ : ℝ := 1 / (2:ℝ)^(plan.a*(n+2)^2)
  let τ := (peBudget (rowPrecision plan.a 2 n (n+2)) (plan.C (n+2))
    (plan.M (n+2) plan.first) : ℝ)
  let obs := PEGeometricReference.observations (plan.m : ℝ) (B : ℝ) w
  let read := (promptRun (withOnlineOffset plan B Cpe n) w).2
  let c := onlineOffset B Cpe plan.a n (n+1)
  let cRef := PEGeometricReference.offset (B : ℝ) (n+1)
  have hObs := onlinePrompt_observation_error plan w B Cpe hB hCpe hr hpSq hm hC hM hR
  have hpos : |(c : ℝ) - cRef| ≤ δ :=
    (onlineOffset_error B Cpe plan.a n (n+1) hB hCpe).trans
      (PEPrefillBound.row_error_unit_le plan.a n (n+1))
  have hObsRow := paired_observations_error hp (read (digitLane plan.hp) : ℝ)
    (read (bosLane plan.hp) : ℝ) obs.1 obs.2 (τ+5*δ) hObs.1 hObs.2 i
  let v := PEGeometricReference.rawHalf plan.hp (plan.m : ℝ) .eos
  have hv : v = PECleanup.unit (PEEOSReferenceLoad.eosSlot hp) := by
    ext j
    rfl
  let o (x y : ℝ) := PEBirthRange.observations (PEEOSReferenceLoad.obsNSlot hp)
    (PEEOSReferenceLoad.obsBSlot hp) x y
  have hpair : pair (PEEOSReferenceLoad.eosHalf hp obs.1 obs.2) i =
      pair v i + pair (o obs.1 obs.2) i := by
    rw [hv]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [pair, PEEOSReferenceLoad.eosHalf, o, Fin.append_left, Fin.append_right, neg_add]
  have hcast := congrFun (PEGeometricLoadQ.attentionResidualQ_cast hp
    (shifted (rawEmbedding plan.hp plan.m .eos) c)
    (read (digitLane plan.hp)) (read (bosLane plan.hp))) i
  change (eosBeforeFirstNorm hp plan w B Cpe i : ℝ) = _ at hcast
  rw [hcast, hpair]
  simp only [shifted, Rat.cast_add, rawEmbedding_cast]
  change |(pair v i + (c : ℝ) + pair (o (read (digitLane plan.hp)) (read (bosLane plan.hp))) i) -
    (pair v i + pair (o obs.1 obs.2) i + cRef)| ≤ δ + 2*(τ+5*δ)
  rw [show (pair v i + (c : ℝ) + pair (o (read (digitLane plan.hp)) (read (bosLane plan.hp))) i) -
    (pair v i + pair (o obs.1 obs.2) i + cRef) = ((c : ℝ) - cRef) +
    (pair (o (read (digitLane plan.hp)) (read (bosLane plan.hp))) i -
      pair (o obs.1 obs.2) i) from by ring]
  exact (abs_add_le _ _).trans (add_le_add hpos hObsRow)

/-- Feed the actual EOS write and the raw prompt's frozen cache to the
same online first head at row n+3. The input z is the pre-cleanup vector
of the final EOS FFN, supplied by the remaining blocks. -/
def feedbackOnline (plan : Plan p L) (w : Fin n → Bool) (B Cpe : ℚ)
    (l : PECleanup.Layout p) (eps K : ℚ) (z : Fin (p+p) → ℚ) (last : Fin L) :=
  firstAfterEOS plan.hp plan.r (plan.radius (n+3)) l K eps z
    (onlineOffset B Cpe plan.a n (n+2)) plan.a n plan.dmax plan.C plan.M last plan.first
    (promptCache (withOnlineOffset plan B Cpe n) w)

theorem feedbackOnline_clean (plan : Plan p L) (w : Fin n → Bool) (B Cpe : ℚ)
    (l : PECleanup.Layout p) (eps K : ℚ) (z : Fin (p+p) → ℚ) (last : Fin L)
    (hm : 2 ≤ plan.m)
    (hClean : ∀ k : Fin p, k.val < 5 →
      PEEOSHandoff.eosWrite l K eps z plan.a n plan.dmax plan.C plan.M last (Fin.castAdd p k) = 0 ∧
      PEEOSHandoff.eosWrite l K eps z plan.a n plan.dmax plan.C plan.M last (Fin.natAdd p k) = 0) :
    let res := feedbackOnline plan w B Cpe l eps K z last
    (∀ k : Fin (n+2), res.1 k.castSucc = promptCache (withOnlineOffset plan B Cpe n) w k) ∧
    (∀ i, (res.1 (Fin.last (n+2))).value i = 0) ∧ Good plan.hp res.2 :=
  firstAfterEOS_generated plan.hp plan.r (plan.radius (n+3)) l K eps z _ _ _ _ _ _
    last plan.first _ hClean (promptCache_good (withOnlineOffset plan B Cpe n) w hm)

private def testPlan : Plan 16 1 where
  hp := by decide
  r := 4
  m := 3
  a := 0
  dmax := 32
  C := fun _ => 1
  M := fun _ _ => 1
  first := 0
  radius := fun _ => 0
  offset := fun _ => 0

private def emptyResidual : Fin 32 → ℚ :=
  eosBeforeFirstNorm (by decide) testPlan (Fin.elim0 : Fin 0 → Bool) 2 1

-- Exercise the integrated online offset, inclusive rational head, and B.7
-- on the two raw rows of an empty prompt.
#guard emptyResidual 4 > emptyResidual 20

#print axioms onlineOffset_error
#print axioms birthGrid_le_prefill_unit
#print axioms onlinePrompt_observation_error
#print axioms feedbackOnline_clean
#print axioms eosBeforeFirstNorm_error

end CoconutDecember.PEGeometricOnline
