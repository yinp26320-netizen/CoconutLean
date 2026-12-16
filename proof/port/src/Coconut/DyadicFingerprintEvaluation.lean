import Coconut.LengthGap
import Coconut.DyadicMomentWeightEvaluation

/-!
D.3 evaluates the position fingerprint from a certified interval for `Real.exp 1`.
D.2's construction of that input interval and the digital tape implementation are
separate from this evaluator. The position index is zero based, so zero is BOS.
-/

namespace Coconut.DyadicFingerprintEvaluation

structure DyadicInterval where
  lowerNumerator : ℤ
  upperNumerator : ℤ
  bits : ℕ

def DyadicInterval.lower (interval : DyadicInterval) : ℚ :=
  (interval.lowerNumerator : ℚ) / (2 : ℚ)^interval.bits

def DyadicInterval.upper (interval : DyadicInterval) : ℚ :=
  (interval.upperNumerator : ℚ) / (2 : ℚ)^interval.bits

/-- D.3's integer formula for the exact endpoint at a rational `A/B`.
The paper's position is `m + 1`. -/
private def endpoint (m : ℕ) (x : ℚ) : ℚ :=
  let a := x.num
  let b : ℤ := x.den
  let k : ℤ := m
  (↑(k * (a - b)) : ℚ) / (↑((k + 1) * (k*b + a)) : ℚ)

private noncomputable def realEndpoint (m : ℕ) (x : ℝ) : ℝ :=
  x / (x + m) - 1 / ((m : ℝ) + 1)

private theorem endpoint_real (m : ℕ) {x : ℚ} (hx : 2 ≤ x) :
    (endpoint m x : ℝ) = realEndpoint m x := by
  have hxr : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hb : (0 : ℝ) < (x.den : ℝ) := by exact_mod_cast x.pos
  have hq : (x.num : ℚ) / (x.den : ℚ) = x := Rat.num_div_den x
  have hr : (x.num : ℝ) / (x.den : ℝ) = (x : ℝ) := by exact_mod_cast hq
  have ha : (x.num : ℝ) = (x : ℝ) * (x.den : ℝ) := (div_eq_iff hb.ne').mp hr
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hxm : (0 : ℝ) < (x : ℝ) + m := by linarith
  have hmp : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  unfold endpoint realEndpoint
  push_cast
  rw [ha]
  field_simp [hb.ne', hxm.ne', hmp.ne']
  ring

private theorem realEndpoint_gap (m : ℕ) {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    0 ≤ realEndpoint m y - realEndpoint m x ∧
      realEndpoint m y - realEndpoint m x ≤ y - x := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hxp : 0 < x + (m : ℝ) := by linarith
  have hyp : 0 < y + (m : ℝ) := by linarith
  have hd : realEndpoint m y - realEndpoint m x =
      (m : ℝ) * (y-x) / ((y+m) * (x+m)) := by
    dsimp only [realEndpoint]
    rw [sub_sub_sub_cancel_right]
    field_simp [hxp.ne', hyp.ne']
    ring
  rw [hd]
  refine ⟨div_nonneg (mul_nonneg hm (sub_nonneg.mpr hxy)) (mul_pos hyp hxp).le, ?_⟩
  apply (div_le_iff₀ (mul_pos hyp hxp)).2
  have hb : (m : ℝ) ≤ (y+m) * (x+m) :=
    calc
      (m : ℝ) ≤ y+m := by linarith
      _ = (y+m) * 1 := (mul_one _).symm
      _ ≤ (y+m) * (x+m) := mul_le_mul_of_nonneg_left (by linarith) hyp.le
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hxy)

private theorem grid_bounds (x g : ℚ) (hg : 0 < g) :
    (⌊x*g⌋ : ℚ)/g ≤ x ∧ x < (⌊x*g⌋ : ℚ)/g + 1/g ∧
      x ≤ (⌈x*g⌉ : ℚ)/g ∧ (⌈x*g⌉ : ℚ)/g < x + 1/g := by
  refine ⟨(div_le_iff₀ hg).2 (Int.floor_le _), ?_, (le_div_iff₀ hg).2 (Int.le_ceil _), ?_⟩
  · rw [← add_div, lt_div_iff₀ hg]
    exact Int.lt_floor_add_one _
  · apply (div_lt_iff₀ hg).2
    rw [add_mul, div_mul_cancel₀ _ hg.ne']
    exact Int.ceil_lt_add_one _

/-- Round on the requested grid, then express the intersection exactly on
a grid with two extra bits so that the endpoint `1/4` is always representable. -/
def evaluate (m : ℕ) (e : DyadicInterval) (r : ℕ) : DyadicInterval :=
  let scale := (2 : ℚ)^r
  let lo := ⌊endpoint m (max e.lower 2) * scale⌋
  let hi := ⌈endpoint m (min e.upper 3) * scale⌉
  ⟨max 0 (4*lo), min ((2 : ℤ)^r) (4*hi), r+2⟩

/-- The paper's position one is BOS. Both computed endpoints are exactly zero. -/
theorem evaluate_bos (e : DyadicInterval) (r : ℕ) :
    (evaluate 0 e r).lower = 0 ∧ (evaluate 0 e r).upper = 0 := by
  simp [evaluate, endpoint, DyadicInterval.lower, DyadicInterval.upper]

/-- The evaluated D.3 fingerprint interval contains the true fingerprint and
has width at most three units of the working grid. -/
theorem evaluate_spec (m : ℕ) (e : DyadicInterval) (r : ℕ)
    (heL : (e.lower : ℝ) ≤ Real.exp 1) (heU : Real.exp 1 ≤ (e.upper : ℝ))
    (heWidth : e.upper - e.lower ≤ 1 / (2 : ℚ)^r) :
    let out := evaluate m e r
    out.bits = r+2 ∧
      (0 ≤ out.lower ∧ out.upper ≤ 1/4) ∧
      ((out.lower : ℝ) ≤ BosRead.fingerprint m ∧ BosRead.fingerprint m ≤ (out.upper : ℝ)) ∧
      out.upper - out.lower ≤ 3 / (2 : ℚ)^r := by
  let a := max e.lower 2
  let b := min e.upper 3
  let grid := (2 : ℚ)^r
  let fl := endpoint m a
  let fu := endpoint m b
  let L := (⌊fl*grid⌋ : ℚ) / grid
  let U := (⌈fu*grid⌉ : ℚ) / grid
  let out := evaluate m e r
  have hg : 0 < grid := by dsimp [grid]; positivity
  have ha : (2 : ℚ) ≤ a := le_max_right _ _
  obtain ⟨he2, he3⟩ := LengthGap.exp_interval
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
  have h3 : Real.exp 1 ≤ (3 : ℝ) := by linarith
  have haE : (a : ℝ) ≤ Real.exp 1 := by
    dsimp only [a]
    rw [Rat.cast_max]
    push_cast
    exact max_le heL h2
  have hEb : Real.exp 1 ≤ (b : ℝ) := by
    dsimp only [b]
    rw [Rat.cast_min]
    push_cast
    exact le_min heU h3
  have h2a : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb : (2 : ℚ) ≤ b := by exact_mod_cast h2.trans hEb
  have hwidth : b - a ≤ 1 / grid :=
    (sub_le_sub (min_le_left _ _) (le_max_left _ _)).trans heWidth
  have hfl : (fl : ℝ) = realEndpoint m a := endpoint_real m ha
  have hfu : (fu : ℝ) = realEndpoint m b := endpoint_real m hb
  have hf : BosRead.fingerprint m = realEndpoint m (Real.exp 1) := rfl
  have hmonoL : (fl : ℝ) ≤ BosRead.fingerprint m := by
    rw [hfl, hf]
    exact sub_nonneg.mp (realEndpoint_gap m h2a haE).1
  have hmonoU : BosRead.fingerprint m ≤ (fu : ℝ) := by
    rw [hfu, hf]
    exact sub_nonneg.mp (realEndpoint_gap m h2 hEb).1
  have hgap : fu - fl ≤ b - a := by
    have h := (realEndpoint_gap m h2a (haE.trans hEb)).2
    rw [← hfl, ← hfu] at h
    exact_mod_cast h
  obtain ⟨hL, hLgap, _, _⟩ := grid_bounds fl grid hg
  obtain ⟨_, _, hU, hUgap⟩ := grid_bounds fu grid hg
  have houtL : out.lower = max 0 L := by
    change ((↑(max 0 (4*⌊fl*grid⌋)) : ℚ) / (2 : ℚ)^(r+2)) = _
    rw [Int.cast_max]
    push_cast
    rw [← max_div_div_right (show 0 ≤ (2 : ℚ)^(r+2) by positivity), zero_div]
    congr 1
    dsimp [L, grid]
    rw [pow_add]
    norm_num
    field_simp
  have houtU : out.upper = min (1/4) U := by
    change ((↑(min ((2 : ℤ)^r) (4*⌈fu*grid⌉)) : ℚ) / (2 : ℚ)^(r+2)) = _
    rw [Int.cast_min]
    push_cast
    rw [← min_div_div_right (show 0 ≤ (2 : ℚ)^(r+2) by positivity)]
    congr 1
    · rw [pow_add]
      norm_num
      field_simp
    · dsimp [U, grid]
      rw [pow_add]
      norm_num
      field_simp
  have hLr : (L : ℝ) ≤ (fl : ℝ) := by exact_mod_cast hL
  have hUr : (fu : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
  have hLo : (max 0 L : ℚ) ≥ 0 := le_max_left _ _
  have hHi : (min (1/4) U : ℚ) ≤ 1/4 := min_le_left _ _
  have houtputWidth : U - L ≤ 3 / grid := by
    change fl < L + 1/grid at hLgap
    change U < fu + 1/grid at hUgap
    calc
      U - L ≤ 1/grid + (fu - fl) + 1/grid := by linarith only [hLgap, hUgap]
      _ ≤ 1/grid + 1/grid + 1/grid :=
        add_le_add (add_le_add le_rfl (hgap.trans hwidth)) le_rfl
      _ = 3/grid := by ring
  change out.bits = r+2 ∧ _
  rw [houtL, houtU]
  refine ⟨rfl, ⟨hLo, hHi⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [Rat.cast_max, Rat.cast_zero]
    exact max_le (BosBounds.fingerprint_nonneg _) (hLr.trans hmonoL)
  · rw [Rat.cast_min]
    push_cast
    exact le_min (BosBounds.fingerprint_lt_quarter _).le (hmonoU.trans hUr)
  · exact (sub_le_sub (min_le_right _ _) (le_max_right _ _)).trans houtputWidth

/-- Convert the same certified `e` record into the input rows required by
the existing weight evaluator. -/
def fingerprints {n : ℕ} (p : ℕ) (e : DyadicInterval) (j : Fin n) : ℚ × ℚ :=
  let out := evaluate (j.val+1) e (ParameterEvaluationPrecision.weightBits p n+3)
  (out.lower, out.upper)

theorem weightInput_spec {n : ℕ} (p : ℕ) (e : DyadicInterval)
    (heL : (e.lower : ℝ) ≤ Real.exp 1) (heU : Real.exp 1 ≤ (e.upper : ℝ))
    (heWidth : e.upper - e.lower ≤ 1 / (2 : ℚ)^(ParameterEvaluationPrecision.weightBits p n+3))
    (j : Fin n) :
    let pos := fingerprints p e j
    (pos.1 : ℝ) ≤ BosRead.fingerprint (j.val+1) ∧
      BosRead.fingerprint (j.val+1) ≤ (pos.2 : ℝ) ∧
      min pos.2 (1/4) - max pos.1 0 ≤ 1/(2 : ℚ)^(ParameterEvaluationPrecision.weightBits p n+1) := by
  let bits := ParameterEvaluationPrecision.weightBits p n
  obtain ⟨_, _, hfp, hwidth⟩ := evaluate_spec (j.val+1) e (bits+3) heL heU heWidth
  have hbudget : 3/(2 : ℚ)^(bits+3) ≤ 1/(2 : ℚ)^(bits+1) := by
    have hg : (0 : ℚ) < (2 : ℚ)^bits := by positivity
    rw [pow_add, pow_add]
    norm_num only [show (2 : ℚ)^3 = 8 by norm_num, pow_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hg]
  exact ⟨hfp.1, hfp.2, (sub_le_sub (min_le_left _ _) (le_max_left _ _)).trans
    (hwidth.trans hbudget)⟩

/-- Execute the already verified weight program on these computed inputs. -/
def scheduledWeight {n : ℕ} (p : ℕ) (eps K : ℚ) (e : DyadicInterval)
    (j : Fin n) : DyadicMomentWeightEvaluation.WeightInterval :=
  DyadicMomentWeightEvaluation.scheduled p eps K (fingerprints p e) j

theorem scheduledWeight_spec {p n : ℕ} (hp : 0 < p) {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K) (e : DyadicInterval)
    (heL : (e.lower : ℝ) ≤ Real.exp 1) (heU : Real.exp 1 ≤ (e.upper : ℝ))
    (heWidth : e.upper - e.lower ≤ 1 / (2 : ℚ)^(ParameterEvaluationPrecision.weightBits p n+3))
    (j : Fin n) :
    let out := scheduledWeight p eps K e j
    let w := ReferenceMomentWeights.momentWeights p eps K n j
    let τ := DecodePrecisionSchedule.precision (ParameterEvaluationPrecision.weightBits p n)
    out.bits = ParameterEvaluationPrecision.weightBits p n+2 ∧
      (out.lower : ℝ) ∈ Set.Icc (1/4 : ℝ) (1/2) ∧
      0 ≤ w - (out.lower : ℝ) ∧ w - (out.lower : ℝ) ≤ τ ∧
      τ ≤ DecodePrecisionSchedule.precision (DecodePrecisionSchedule.coefficientBits n) /
        (192 * (n : ℝ) * ((2 / (1/(640*(p : ℝ)*((n : ℝ)+2)^5)))^(n-1)+1)) := by
  obtain ⟨hlo, hhi, hwidth⟩ := weightInput_spec p e heL heU heWidth j
  exact DyadicMomentWeightEvaluation.scheduled_spec hp heps hK (fingerprints p e) j hlo hhi hwidth

#print axioms evaluate_bos
#print axioms evaluate_spec
#print axioms weightInput_spec
#print axioms scheduledWeight_spec

#guard (evaluate 0 ⟨2, 3, 0⟩ 1).lower == 0
#guard (evaluate 0 ⟨2, 3, 0⟩ 1).upper == 0
#guard (evaluate 1 ⟨3, 3, 0⟩ 3).lower == 1/4
#guard (evaluate 1 ⟨3, 3, 0⟩ 3).upper == 1/4
#guard (evaluate 1 ⟨2, 2, 0⟩ 3).lower == 1/8
#guard (evaluate 1 ⟨2, 2, 0⟩ 3).upper == 1/4
#guard (evaluate 1 ⟨2, 3, 0⟩ 1).bits == 3
#guard (evaluate 1 ⟨0, 4, 0⟩ 1).upper == 1/4
#guard (scheduledWeight 1 1 1 ⟨43, 44, 4⟩ (0 : Fin 1)).bits ==
  ParameterEvaluationPrecision.weightBits 1 1+2

example :
    let out := evaluate 1 ⟨43, 44, 4⟩ 4
    (out.lower : ℝ) ≤ BosRead.fingerprint 1 ∧ BosRead.fingerprint 1 ≤ (out.upper : ℝ) := by
  have hlo : ((DyadicInterval.mk 43 44 4).lower : ℝ) ≤ Real.exp 1 := by
    norm_num [DyadicInterval.lower]
    linarith [LengthGap.exp_interval.1]
  have hhi : Real.exp 1 ≤ ((DyadicInterval.mk 43 44 4).upper : ℝ) := by
    norm_num [DyadicInterval.upper]
    linarith [LengthGap.exp_interval.2]
  exact (evaluate_spec 1 _ 4 hlo hhi (by norm_num [DyadicInterval.lower, DyadicInterval.upper])).2.2.1

end Coconut.DyadicFingerprintEvaluation
