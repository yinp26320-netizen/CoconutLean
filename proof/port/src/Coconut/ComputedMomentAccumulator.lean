import Coconut.MomentCoefficientProgram
import Coconut.MomentAccPrefix

/-! Lemmas F.3 and F.5 of the 139-page draft. Every accumulator round
computes its own coefficient using the same node and weight records.
The captures that supply its moment readings are an upstream interface. -/

namespace Coconut.ComputedMomentAccumulator

open scoped BigOperators

/-- The integer node table shares one dyadic denominator. Each weight
has its own dyadic numerator and denominator exponent. -/
structure Records (n : ℕ) where
  nodeBits : ℕ
  nodes : Fin n → ℤ
  weightNumerators : Fin n → ℕ
  weightBits : Fin n → ℕ

/-- The separation used in the G.3 coefficient and accumulator budgets. -/
noncomputable def nodeGap (p n : ℕ) : ℝ := 1 / (640 * (p : ℝ) * ((n : ℝ) + 2)^5)

def coefficientTolerance (n : ℕ) : ℚ :=
  1 / (2 : ℚ)^(DecodePrecisionSchedule.coefficientBits n)

private theorem coefficientTolerance_cast (n : ℕ) :
    (coefficientTolerance n : ℝ) =
      DecodePrecisionSchedule.precision (DecodePrecisionSchedule.coefficientBits n) := by
  simp only [coefficientTolerance, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat,
    DecodePrecisionSchedule.precision, zpow_neg, zpow_natCast, one_div]

/-- The supplied records satisfy the node and weight precision of (F.4).
The node approximation hypotheses are needed only when there are at
least two positions. No hypothesis concerns computed coefficients. -/
structure RecordBounds {n : ℕ} (p : ℕ) (records : Records (n+1))
    (x ω : Fin (n+1) → ℝ) (ζ τ : ℝ) : Prop where
  trueNodeRange : ∀ i, x i ∈ Set.Icc (1/2 : ℝ) 1
  separation : ∀ i j, i ≠ j → nodeGap p (n+1) ≤ |x i - x j|
  approxNodeRange : 0 < n → ∀ i,
    (MomentSyntheticQuotient.approximateNode records.nodeBits records.nodes i : ℝ) ∈ Set.Icc 0 1
  nodeError : 0 < n → ∀ i,
    |(MomentSyntheticQuotient.approximateNode records.nodeBits records.nodes i : ℝ) - x i| ≤ ζ
  nodeBudget : 0 < n →
    ζ ≤ min (nodeGap p (n+1)/4)
      ((coefficientTolerance (n+1) : ℝ) /
        (640 * ((n+1 : ℕ) : ℝ)^2 * (4/nodeGap p (n+1))^(n+2)))
  trueWeightLower : ∀ i, 1/3 ≤ ω i
  weightLower : ∀ i, (1/4 : ℝ) ≤
    (MomentSignedRounding.dyadic (records.weightNumerators i) (records.weightBits i) : ℝ)
  weightError : ∀ i,
    |(MomentSignedRounding.dyadic (records.weightNumerators i) (records.weightBits i) : ℝ) -
      ω i| ≤ τ
  weightBudget :
    τ ≤ (coefficientTolerance (n+1) : ℝ) /
      (192 * ((n+1 : ℕ) : ℝ) * ((2/nodeGap p (n+1))^n+1))

/-- Coefficient actually computed before round r. -/
def computedCoeff {n : ℕ} (records : Records (n+1)) (r : ℕ) : ℚ :=
  MomentCoefficientProgram.run records.nodeBits r records.nodes
    records.weightNumerators records.weightBits (coefficientTolerance (n+1))

/-- Run the existing F.5 recurrence with actual F.3 values. -/
noncomputable def acc {n : ℕ} (p : ℕ) (records : Records (n+1))
    (readings : ℕ → ℝ) (r : ℕ) : ℝ :=
  MomentAccPrefix.acc (fun j => (computedCoeff records j : ℝ)) readings
    ((2 : ℝ)^(DecodePrecisionSchedule.accumulatorBits p (n+1))) r

private theorem nodeGap_pos {p n : ℕ} (hp : 0 < p) : 0 < nodeGap p n := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  unfold nodeGap
  positivity

private theorem trueMass_le {n p : ℕ} (hp : 0 < p) {records : Records (n+1)}
    {x ω : Fin (n+1) → ℝ} {ζ τ : ℝ} (bounds : RecordBounds p records x ω ζ τ) :
    (∑ j ∈ Finset.range (n+1), |MomentReconstruction.codeCoeff x ω j|) ≤
      (DecodePrecisionSchedule.coefficientBound p (n+1) : ℝ) :=
  MomentCoefficientBound.codeCoeff_mass_le_schedule hp x ω bounds.trueNodeRange
    bounds.separation bounds.trueWeightLower

/-- The actual F.3 return value has the requested error and fits the
coefficient working range used for F.5. -/
theorem computedCoeff_spec {n p : ℕ} (hp : 0 < p) {records : Records (n+1)}
    {x ω : Fin (n+1) → ℝ} {ζ τ : ℝ} (bounds : RecordBounds p records x ω ζ τ)
    (r : ℕ) (hr : r < n+1) :
    |(computedCoeff records r : ℝ) - MomentReconstruction.codeCoeff x ω r| <
        DecodePrecisionSchedule.precision (DecodePrecisionSchedule.coefficientBits (n+1)) ∧
    |(computedCoeff records r : ℝ)| ≤ (DecodePrecisionSchedule.coefficientBound p (n+1) : ℝ) + 1 := by
  have hθ : 0 < coefficientTolerance (n+1) := by unfold coefficientTolerance; positivity
  have herr := MomentCoefficientProgram.run_spec records.nodeBits r hr records.nodes
    records.weightNumerators records.weightBits x ω (coefficientTolerance (n+1)) hθ
    (nodeGap p (n+1)) ζ τ (fun _ => nodeGap_pos hp) (fun _ => bounds.trueNodeRange)
    (fun _ => bounds.separation) bounds.approxNodeRange bounds.nodeError bounds.nodeBudget
    bounds.trueWeightLower bounds.weightLower bounds.weightError bounds.weightBudget
  change |(computedCoeff records r : ℝ) - MomentReconstruction.codeCoeff x ω r| <
    (coefficientTolerance (n+1) : ℝ) at herr
  rw [coefficientTolerance_cast] at herr
  refine ⟨herr, ?_⟩
  have hsingle : |MomentReconstruction.codeCoeff x ω r| ≤
      ∑ j ∈ Finset.range (n+1), |MomentReconstruction.codeCoeff x ω j| :=
    Finset.single_le_sum (f := fun j => |MomentReconstruction.codeCoeff x ω j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hr)
  have htrue := hsingle.trans (trueMass_le hp bounds)
  have hsmall : DecodePrecisionSchedule.precision
      (DecodePrecisionSchedule.coefficientBits (n+1)) ≤ 1 := by
    rw [DecodePrecisionSchedule.precision, zpow_neg, zpow_natCast, ← one_div,
      div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  have htri := abs_sub_le (computedCoeff records r : ℝ) (MomentReconstruction.codeCoeff x ω r) 0
  simp only [sub_zero] at htri
  linarith


/-- Each executed prefix has the exact scaled sum of computed products
and lies within the quarter-sized accumulator working range. -/
theorem accPrefix_spec {n p : ℕ} (hp : 0 < p) {records : Records (n+1)}
    {x ω : Fin (n+1) → ℝ} {ζ τ : ℝ} (bounds : RecordBounds p records x ω ζ τ)
    (readings : ℕ → ℝ) (r : ℕ) (hr : r ≤ n+1)
    (hreadings : ∀ j < r, 0 ≤ readings j ∧ readings j ≤ 1) :
    ((2 : ℝ)^(DecodePrecisionSchedule.accumulatorBits p (n+1))) * acc p records readings r =
      (∑ j ∈ Finset.range r, (computedCoeff records j : ℝ) * readings j) ∧
    |acc p records readings r| ≤ 1/4 := by
  have hn : 0 < n+1 := Nat.succ_pos n
  obtain ⟨_, _, _, _, _, _, hscale⟩ := DecodePrecisionSchedule.f5_budget p (n+1) hn
  exact MomentAccPrefix.accPrefix_spec (n+1) r hn hr
    (fun j => (computedCoeff records j : ℝ)) readings _ _ (by positivity) hscale
    (fun j hj => (computedCoeff_spec hp bounds j (lt_of_lt_of_le hj hr)).2) hreadings

/-- At the final round the ideal moment sum is the input code. Readings
are supplied with their F.5 error relative to those ideal moments. -/
theorem accFinal_spec {n p : ℕ} (hp : 0 < p) {records : Records (n+1)}
    {x ω : Fin (n+1) → ℝ} {ζ τ : ℝ} (bounds : RecordBounds p records x ω ζ τ)
    (bits : Fin (n+1) → Bool) (readings : ℕ → ℝ)
    (hreadings : ∀ j < n+1, 0 ≤ readings j ∧ readings j ≤ 1)
    (herror : ∀ j < n+1,
      |readings j - MomentReconstruction.moment x ω (MomentReconstruction.bitValue bits) j| ≤
        DecodePrecisionSchedule.precision (DecodePrecisionSchedule.queryBits p (n+1)) +
        DecodePrecisionSchedule.precision (DecodePrecisionSchedule.queryBits p (n+1))/16) :
    let E := (2 : ℝ)^(DecodePrecisionSchedule.accumulatorBits p (n+1))
    let δ := BaseFourCodeInit.codeTolerance (n+1)
    |E * acc p records readings (n+1) - BaseFourCodeInit.bitCode bits| ≤ 49*δ/128 ∧
      |E * acc p records readings (n+1) - BaseFourCodeInit.bitCode bits| < δ := by
  have hn : 0 < n+1 := Nat.succ_pos n
  have hx : Function.Injective x := by
    intro i j hij
    by_contra hne
    have hbad := bounds.separation i j hne
    rw [hij, sub_self, abs_zero] at hbad
    exact (not_le_of_gt (nodeGap_pos hp)) hbad
  have hweights (i : Fin (n+1)) : ω i ≠ 0 := by
    have hi := bounds.trueWeightLower i
    linarith
  have hcode := MomentReconstruction.bitCode_eq_sum_moments hn x ω hx hweights bits
  obtain ⟨hδ, hν, hξ, hprec, hθ, hcoef, hscale⟩ :=
    DecodePrecisionSchedule.f5_budget p (n+1) hn
  obtain ⟨herr, hbudget, hstrict⟩ := MomentAccPrefix.accFinal_error (n+1) hn
    (MomentReconstruction.codeCoeff x ω) (fun j => (computedCoeff records j : ℝ))
    (MomentReconstruction.moment x ω (MomentReconstruction.bitValue bits)) readings
    _ _ _ _ _ _ (trueMass_le hp bounds) hscale
    (fun j hj => (computedCoeff_spec hp bounds j hj).2) hreadings herror
    (fun j hj => (computedCoeff_spec hp bounds j hj).1.le) hδ hν hξ hprec hθ hcoef
  dsimp only
  rw [hcode]
  exact ⟨herr.trans hbudget, (herr.trans hbudget).trans_lt hstrict⟩

#print axioms computedCoeff_spec
#print axioms accPrefix_spec
#print axioms accFinal_spec

-- One node and one reading, with exact weight 1/2.
private def singleRecords : Records 1 :=
  ⟨1, fun _ => 1, fun _ => 1, fun _ => 1⟩

#guard computedCoeff singleRecords 0 == 1/2

-- Execute the same polymorphic recurrence at exact rational inputs.
#guard MomentAccPrefix.acc (computedCoeff singleRecords) (fun _ => 1)
    ((2 : ℚ)^(DecodePrecisionSchedule.accumulatorBits 1 1)) 1 == 1/32

-- The first-degree coefficient for nodes 1 and 5/8, with both weights 3/8,
-- is negative. A zero first reading isolates the signed update in round two.
private def twoRecords : Records 2 :=
  ⟨3, fun i => if i.val = 0 then 8 else 5, fun _ => 3, fun _ => 3⟩

#guard computedCoeff twoRecords 1 == -174763/65536

#guard MomentAccPrefix.acc (computedCoeff twoRecords) (fun j => if j = 0 then 0 else 1)
    ((2 : ℚ)^(DecodePrecisionSchedule.accumulatorBits 1 2)) 2 ==
      (-174763/65536) / (2 : ℚ)^(DecodePrecisionSchedule.accumulatorBits 1 2)

example (p : ℕ) (readings : ℕ → ℝ) : acc p twoRecords readings 0 = 0 := rfl

end Coconut.ComputedMomentAccumulator
