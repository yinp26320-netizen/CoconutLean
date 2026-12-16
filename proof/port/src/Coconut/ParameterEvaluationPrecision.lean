import Coconut.DecodePrecisionSchedule

/-! Appendix G.3 converts the node and weight tolerances of (F.4) to
dyadic requests for the certified evaluator in Lemma D.3. -/
namespace Coconut.ParameterEvaluationPrecision

open DecodePrecisionSchedule

/-- The denominator of the exact-node separation bound δ. -/
def spacingDenominator (p n : ℕ) : ℕ :=
  640 * p * (n + 2)^5

def gapThreshold (p n : ℕ) : ℕ :=
  4 * spacingDenominator p n

def nodeErrorThreshold (p n : ℕ) : ℕ :=
  640 * n^2 * (gapThreshold p n)^(n+1) * 2^(coefficientBits n)

/-- The smaller of two positive reciprocal tolerances has the larger
denominator. For one input all basis polynomials are constant. -/
def nodeThreshold (p n : ℕ) : ℕ :=
  if n = 1 then gapThreshold p n else max (gapThreshold p n) (nodeErrorThreshold p n)

def weightThreshold (p n : ℕ) : ℕ :=
  192 * n * (vandermondeBound p n + 1) * 2^(coefficientBits n)

def nodeBits (p n : ℕ) : ℕ :=
  Nat.clog 2 (nodeThreshold p n)

def weightBits (p n : ℕ) : ℕ :=
  Nat.clog 2 (weightThreshold p n)

private theorem gapThreshold_pos {p n : ℕ} (hp : 0 < p) : 0 < gapThreshold p n := by
  unfold gapThreshold spacingDenominator
  positivity

private theorem nodeErrorThreshold_pos {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    0 < nodeErrorThreshold p n := by
  have hg : 0 < gapThreshold p n := gapThreshold_pos hp
  unfold nodeErrorThreshold
  positivity

private theorem weightThreshold_pos {p n : ℕ} (hn : 0 < n) :
    0 < weightThreshold p n := by
  unfold weightThreshold
  positivity

private theorem dyadic_le_iff {D b : ℕ} (hD : 0 < D) :
    precision b ≤ 1 / (D : ℝ) ↔ D ≤ 2^b := by
  rw [precision, zpow_neg, zpow_natCast, ← one_div, one_div_le_one_div
    (pow_pos (by norm_num) _) (by exact_mod_cast hD)]
  exact_mod_cast (Iff.rfl : D ≤ 2^b ↔ D ≤ 2^b)

/-- The real separation parameter matches the value used by the node specification. -/
theorem spacing_eq_reciprocal (p n : ℕ) :
    (1 : ℝ) / (640*(p : ℝ)*((n : ℝ)+2)^5) = 1 / (spacingDenominator p n : ℝ) := by
  simp [spacingDenominator]

private theorem precision_eq_reciprocal (b : ℕ) :
    precision b = 1 / ((2^b : ℕ) : ℝ) := by
  simp only [precision, zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, one_div]

private theorem gapTolerance_eq (p n : ℕ) :
    (1 / (spacingDenominator p n : ℝ)) / 4 = 1 / (gapThreshold p n : ℝ) := by
  rw [div_div]
  simp only [gapThreshold, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_comm]

private theorem nodeErrorTolerance_eq (p n : ℕ) :
    precision (coefficientBits n) /
        (640 * (n : ℝ)^2 * (4 / (1 / (spacingDenominator p n : ℝ)))^(n+1)) =
      1 / (nodeErrorThreshold p n : ℝ) := by
  have hbase : (4 : ℝ) / (1 / (spacingDenominator p n : ℝ)) = gapThreshold p n := by
    simp [gapThreshold]
  rw [hbase, precision_eq_reciprocal, div_div]
  simp only [nodeErrorThreshold, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private theorem weightTolerance_eq (p n : ℕ) :
    precision (coefficientBits n) /
        (192 * (n : ℝ) * ((2 / (1 / (spacingDenominator p n : ℝ)))^(n-1)+1)) =
      1 / (weightThreshold p n : ℝ) := by
  have hbase : (2 : ℝ) / (1 / (spacingDenominator p n : ℝ)) =
      1280 * (p : ℝ) * ((n : ℝ) + 2)^5 := by
    rw [div_div_eq_mul_div, div_one]
    simp only [spacingDenominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [hbase, precision_eq_reciprocal, div_div]
  simp only [weightThreshold, vandermondeBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Exactly the exponents at least `nodeBits` meet the node tolerance.
For a singleton, the evaluator is still asked to meet the quarter gap. -/
theorem nodeBits_spec {p n : ℕ} (hp : 0 < p) (hn : 0 < n) (b : ℕ) :
    let δ := (1 : ℝ) / (640*(p : ℝ)*((n : ℝ)+2)^5)
    let θ := precision (coefficientBits n)
    (precision b ≤ (if n = 1 then δ/4 else
      min (δ/4) (θ / (640 * (n : ℝ)^2 * (4/δ)^(n+1))))) ↔ nodeBits p n ≤ b := by
  dsimp only
  rw [spacing_eq_reciprocal p n, gapTolerance_eq, nodeErrorTolerance_eq]
  unfold nodeBits nodeThreshold
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  by_cases h : n = 1
  · rw [if_pos h, if_pos h, dyadic_le_iff (gapThreshold_pos hp)]
  · rw [if_neg h, if_neg h, le_min_iff, max_le_iff,
      dyadic_le_iff (gapThreshold_pos hp), dyadic_le_iff (nodeErrorThreshold_pos hp hn)]

/-- Exactly the exponents at least `weightBits` meet the weight tolerance. -/
theorem weightBits_spec {p n : ℕ} (hn : 0 < n) (b : ℕ) :
    let δ := (1 : ℝ) / (640*(p : ℝ)*((n : ℝ)+2)^5)
    let θ := precision (coefficientBits n)
    (precision b ≤ θ / (192 * (n : ℝ) * ((2/δ)^(n-1)+1))) ↔ weightBits p n ≤ b := by
  dsimp only
  rw [spacing_eq_reciprocal p n, weightTolerance_eq, dyadic_le_iff (weightThreshold_pos hn),
    weightBits, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

/-- The exponents computed above meet the requests supplied to D.3. -/
theorem requests_fit {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    let δ := (1 : ℝ) / (640*(p : ℝ)*((n : ℝ)+2)^5)
    let θ := precision (coefficientBits n)
    let ζ := precision (nodeBits p n)
    let τ := precision (weightBits p n)
    0 < ζ ∧ 0 < τ ∧ ζ ≤ δ/4 ∧
      (2 ≤ n → ζ ≤ min (δ/4) (θ / (640 * (n : ℝ)^2 * (4/δ)^(n+1)))) ∧
      τ ≤ θ / (192 * (n : ℝ) * ((2/δ)^(n-1)+1)) := by
  dsimp only
  have hz := (nodeBits_spec hp hn (nodeBits p n)).mpr le_rfl
  refine ⟨zpow_pos (by norm_num : (0 : ℝ) < 2) _, zpow_pos (by norm_num : (0 : ℝ) < 2) _,
    ?_, ?_, (weightBits_spec hn (weightBits p n)).mpr le_rfl⟩
  · split at hz
    · exact hz
    · exact hz.trans (min_le_left _ _)
  · intro hn2
    simpa only [if_neg (show n ≠ 1 by omega)] using hz


/-- Bounds a single spacing denominator, scaled by at most four. -/
private def baseWidth (p n : ℕ) : ℕ := 12 + Nat.clog 2 p + 5 * Nat.clog 2 (n+2)

/-- At fixed p this is O(n log(n+2)). -/
def requestWidth (p n : ℕ) : ℕ := (n+6)*baseWidth p n + 2*n

private theorem widthPow_mono {u v : ℕ} (h : u ≤ v) : 2^u ≤ 2^v :=
  Nat.pow_le_pow_right (by decide) h

private theorem widthPow_mul {a b u v : ℕ} (ha : a ≤ 2^u) (hb : b ≤ 2^v) :
    a*b ≤ 2^(u+v) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

private theorem widthPow_pow {a u : ℕ} (ha : a ≤ 2^u) (k : ℕ) : a^k ≤ 2^(u*k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha k

/-- The bounds apply to all inputs, including the one-node evaluation branch. -/
private theorem thresholds_le_pow (p n : ℕ) :
    gapThreshold p n ≤ 2^requestWidth p n ∧
    nodeErrorThreshold p n ≤ 2^requestWidth p n ∧
    nodeThreshold p n ≤ 2^requestWidth p n ∧
    weightThreshold p n ≤ 2^requestWidth p n := by
  let e := baseWidth p n
  have hn : n+2 ≤ 2^Nat.clog 2 (n+2) := Nat.le_pow_clog (by decide) _
  have h12 : 12 ≤ e := by dsimp [e, baseWidth]; omega
  have hnE : n ≤ 2^e := by
    apply Nat.le_trans (Nat.le_trans (by omega : n ≤ n+2) hn) (widthPow_mono ?_)
    dsimp [e, baseWidth]; omega
  have h640 : 640 ≤ 2^e := Nat.le_trans (by decide : 640 ≤ 2^12) (widthPow_mono h12)
  have hin : 2560*p*(n+2)^5 ≤ 2^e := by
    have h := widthPow_mul (widthPow_mul (by decide : 2560 ≤ 2^12)
      (Nat.le_pow_clog (by decide : 1 < 2) p)) (widthPow_pow hn 5)
    simpa [e, baseWidth, Nat.mul_comm 5] using h
  have hgap : gapThreshold p n ≤ 2^e := by
    simpa [gapThreshold, spacingDenominator, ← Nat.mul_assoc] using hin
  have hbase : 1280*p*(n+2)^5 ≤ 2^e := Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p (by decide))) hin
  have hB : DecodePrecisionSchedule.vandermondeBound p n ≤ 2^(e*(n+1)) :=
    (widthPow_pow hbase (n-1)).trans (widthPow_mono (Nat.mul_le_mul_left _ (by omega)))
  have hC : DecodePrecisionSchedule.coefficientThreshold n ≤ 2^(2*e+2*n) := by
    have h256 : 256 ≤ 2^e := Nat.le_trans (by decide : 256 ≤ 640) h640
    have h := widthPow_mul (widthPow_mul h256 hnE) (widthPow_pow (by decide : 4 ≤ 2^2) n)
    convert h using 1
    · unfold DecodePrecisionSchedule.coefficientThreshold DecodePrecisionSchedule.toleranceDenominator
      ring
    · rw [two_mul]
  have ht : 2^DecodePrecisionSchedule.coefficientBits n ≤ 2^(2*e+2*n) :=
    widthPow_mono ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hC)
  have heW : e ≤ requestWidth p n := by
    change e ≤ (n+6)*e+2*n
    rw [Nat.add_mul]
    omega
  have hnerr : nodeErrorThreshold p n ≤ 2^requestWidth p n := by
    apply (widthPow_mul (widthPow_mul (widthPow_mul h640 (widthPow_pow hnE 2))
      (widthPow_pow hgap (n+1))) ht).trans (widthPow_mono ?_)
    change (e+e*2+e*(n+1)+(2*e+2*n)) ≤ (n+6)*e+2*n
    rw [Nat.mul_comm e (n+1), Nat.add_mul, Nat.add_mul]
    omega
  have hw : weightThreshold p n ≤ 2^requestWidth p n := by
    have h192 : 192 ≤ 2^e := Nat.le_trans (by decide : 192 ≤ 640) h640
    have hBp : DecodePrecisionSchedule.vandermondeBound p n+1 ≤ 2^(e*(n+1)+1) := by
      rw [pow_succ]
      have : 0 < 2^(e*(n+1)) := by positivity
      omega
    apply (widthPow_mul (widthPow_mul (widthPow_mul h192 hnE) hBp) ht).trans (widthPow_mono ?_)
    change e+e+(e*(n+1)+1)+(2*e+2*n) ≤ (n+6)*e+2*n
    rw [Nat.mul_comm e (n+1), Nat.add_mul, Nat.add_mul]
    omega
  have hgW := hgap.trans (widthPow_mono heW)
  refine ⟨hgW, hnerr, ?_, hw⟩
  unfold nodeThreshold
  split
  · exact hgW
  · exact max_le hgW hnerr


/-- The largest operands of the precision computation fit in one more
bit than the common ceiling-log bound on its thresholds. -/
private theorem operands_lt_pow {p n B : ℕ} (hn : 0 < n)
    (hgap : gapThreshold p n ≤ 2^B)
    (hnodeError : nodeErrorThreshold p n ≤ 2^B)
    (hnode : nodeThreshold p n ≤ 2^B)
    (hweight : weightThreshold p n ≤ 2^B) :
    ∀ t ∈ [spacingDenominator p n, gapThreshold p n, vandermondeBound p n + 1,
      coefficientThreshold n, 2^(coefficientBits n), nodeErrorThreshold p n,
      nodeThreshold p n, weightThreshold p n], t < 2^(B+1) := by
  have hden : spacingDenominator p n ≤ gapThreshold p n :=
    Nat.le_mul_of_pos_left _ (by decide)
  have hscale : 2^(coefficientBits n) ≤ weightThreshold p n := by
    unfold weightThreshold
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hV : vandermondeBound p n + 1 ≤ weightThreshold p n := by
    unfold weightThreshold
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 192*n)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have hC : coefficientThreshold n ≤ weightThreshold p n :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans hscale
  have grow : 2^B < 2^(B+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self B)
  intro t ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with h|h|h|h|h|h|h|h <;> subst t
  · exact (hden.trans hgap).trans_lt grow
  · exact hgap.trans_lt grow
  · exact (hV.trans hweight).trans_lt grow
  · exact (hC.trans hweight).trans_lt grow
  · exact (hscale.trans hweight).trans_lt grow
  · exact hnodeError.trans_lt grow
  · exact hnode.trans_lt grow
  · exact hweight.trans_lt grow


/-- At fixed p the explicit bound grows as n log(n+2). Both requests
use at most W fractional bits, and the listed integers fit in W+1 bits. -/
theorem requestWidths_le (p n : ℕ) (hn : 0 < n) :
    let W := requestWidth p n
    nodeBits p n ≤ W ∧ weightBits p n ≤ W ∧
      ∀ t ∈ [spacingDenominator p n, gapThreshold p n, vandermondeBound p n + 1,
        coefficientThreshold n, 2^(coefficientBits n), nodeErrorThreshold p n,
        nodeThreshold p n, weightThreshold p n], t < 2^(W+1) := by
  obtain ⟨hgap, hnodeError, hnode, hweight⟩ := thresholds_le_pow p n
  exact ⟨(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hnode,
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hweight,
    operands_lt_pow hn hgap hnodeError hnode hweight⟩

#guard nodeBits 1 1 == 20
#guard weightBits 1 1 == 19
#guard nodeBits 1 2 == 89
#guard weightBits 1 2 == 42
#guard nodeBits 3 2 == 94
#guard weightBits 3 2 == 44

-- A non-power threshold is crossed exactly at the requested exponent.
#guard 2^(nodeBits 1 1 - 1) < nodeThreshold 1 1
#guard nodeThreshold 1 1 < 2^nodeBits 1 1
#guard 2^(weightBits 1 2 - 1) < weightThreshold 1 2
#guard weightThreshold 1 2 < 2^weightBits 1 2

#print axioms spacing_eq_reciprocal
#print axioms nodeBits_spec
#print axioms weightBits_spec
#print axioms requests_fit
#print axioms requestWidths_le

end Coconut.ParameterEvaluationPrecision
