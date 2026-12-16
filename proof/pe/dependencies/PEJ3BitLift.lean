import PEJ3BitDivision

/-! Exact promotion of a source value from its own birth grid to a common
dyadic grid. Unary difference markers are part of the input stream. -/
namespace CoconutDecember.PEJ3BitLift

open PEJ3BitSubtract PEJ3BitDivision

/-- Reuse the little-endian loading and low-zero pass of the verified J.3
divider. The other operand is empty. -/
def lift (markers : List Unit) (bits : List Bool) : List Bool :=
  (PEJ3GridOperands.prepare [] bits [] markers).2

def liftScans (markers : List Unit) (bits : List Bool) : ℕ :=
  PEJ3GridOperands.prepareVisits [] bits [] markers

theorem lift_spec (markers : List Unit) (bits : List Bool) :
    value (lift markers bits) = value bits * 2^markers.length ∧
    (lift markers bits).length = bits.length + markers.length ∧
    liftScans markers bits = bits.length + markers.length := by
  obtain ⟨_, hv, _, hl, hc⟩ := PEJ3GridOperands.prepare_spec [] bits [] markers
  exact ⟨hv, hl, by simpa only [liftScans, List.length_nil, zero_add] using hc⟩

theorem signed_lift (negative : Bool) (markers : List Unit) (bits : List Bool) :
    signedWord negative (lift markers bits) = signedWord negative bits * (2 : ℤ)^markers.length := by
  unfold signedWord
  rw [(lift_spec markers bits).1]
  push_cast
  cases negative <;> simp

/-- The weight is a nonnegative numerator at the common Taylor
denominator. The signed value magnitude is still at its birth grid. -/
structure FactorRow where
  weight : List Bool
  negative : Bool
  valueMagnitude : List Bool
  liftZeros : List Unit

def FactorRow.weightValue (row : FactorRow) : ℕ := value row.weight

def FactorRow.originalValueCode (row : FactorRow) : ℤ :=
  signedWord row.negative row.valueMagnitude

def FactorRow.valueCode (row : FactorRow) : ℤ :=
  signedWord row.negative (lift row.liftZeros row.valueMagnitude)

def FactorRow.valueAt (row : FactorRow) (common : ℕ) : ℚ :=
  (row.valueCode : ℚ) / (2 : ℚ)^common

theorem FactorRow.valueCode_of_grid (row : FactorRow) {birth common : ℕ}
    (hmarkers : row.liftZeros.length = common-birth) :
    row.valueCode = PEJ3ReadBits.liftValue birth common row.originalValueCode := by
  unfold FactorRow.valueCode FactorRow.originalValueCode PEJ3ReadBits.liftValue
  rw [signed_lift, hmarkers]

theorem FactorRow.valueAt_eq_birth (row : FactorRow) {birth common : ℕ}
    (hbirth : birth ≤ common) (hmarkers : row.liftZeros.length = common-birth) :
    row.valueAt common = (row.originalValueCode : ℚ) / (2 : ℚ)^birth := by
  rw [FactorRow.valueAt, row.valueCode_of_grid hmarkers]
  exact (PEJ3ReadBits.liftValue_repr birth common row.originalValueCode hbirth).symm

theorem FactorRow.valueCode_eq_zero_iff (row : FactorRow) :
    row.valueCode = 0 ↔ value row.valueMagnitude = 0 := by
  unfold FactorRow.valueCode
  rw [signed_lift, mul_eq_zero]
  simp only [pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0), or_false, signedWord]
  cases row.negative <;> simp

/-- The actual clipped Taylor weights admit canonical bit words at
the common denominator, including when their reduced denominators
differ. This is a representation theorem. Generating these input words
is outside the downstream scan count. -/
theorem exists_exp_weight_words {n : ℕ} (b : ℕ) (scores : Fin (n+1) → ℚ)
    (D M : ℕ) (hD : 0 < D) (hM : 6*b+2 ≤ M) (a : Fin (n+1) → ℤ)
    (hshift : ∀ j, I10.shiftScores scores j = (a j : ℚ)/(D : ℚ)) :
    let W := PEJ3TaylorBits.commonDen D M
    ∃ words : Fin (n+1) → List Bool,
      (∀ j, PEJ3BinaryWidths.Canonical (words j) ∧ value (words j) ≤ W ∧
        I10.expWeights (J2.rationalExp b) scores j = (value (words j) : ℚ)/(W : ℚ)) ∧
      (∀ j, I10.shiftScores scores j = 0 → value (words j) = W) := by
  let W := PEJ3TaylorBits.commonDen D M
  have hW : 0 < W := PEJ3TaylorBits.commonDen_pos hD _
  obtain ⟨code, hcode⟩ := PEJ3ReadBits.expWeights_grid b scores D M hD hM a hshift
  have ⟨hn, hle, _⟩ := PEJ3ReadBits.clippedWeights_bounds b scores W hW code hcode
  choose words hcan hword using fun j => PEJ3BinaryWidths.exists_canonical (code j).natAbs
  have hAbs (j) : ((value (words j) : ℕ) : ℤ) = code j := by
    rw [hword j]
    exact Int.natAbs_of_nonneg (hn j)
  have hAbsQ (j) : (value (words j) : ℚ) = (code j : ℚ) := by
    exact_mod_cast hAbs j
  refine ⟨words, ?_, ?_⟩
  · intro j
    refine ⟨hcan j, ?_, ?_⟩
    · have hj : (value (words j) : ℤ) ≤ (W : ℤ) := (hAbs j).le.trans (hle j)
      exact_mod_cast hj
    · rw [hAbsQ j]
      exact hcode j
  · intro j hz
    have hunit : I10.expWeights (J2.rationalExp b) scores j = 1 := by
      simp [I10.expWeights, hz]
    have hWQ : (W : ℚ) ≠ 0 := by exact_mod_cast hW.ne'
    have hj := (div_eq_iff hWQ).mp ((hcode j).symm.trans hunit)
    have hj' : (value (words j) : ℚ) = (W : ℚ) := by
      rw [hAbsQ j, hj, one_mul]
    exact_mod_cast hj'

/-- The actual birth-grid values admit factor words whose promoted
magnitudes have the shared width bound. This theorem chooses input
representations and does not attach a conversion cost to that choice. -/
theorem exists_birth_factor_rows {m d : ℕ}
    (weight : Fin m → List Bool) (values : Fin m → Fin d → ℚ)
    (birth : Fin m → ℕ) (S rho : ℕ)
    (hbits : ∀ j k, ∃ v : ℤ, values j k = (v : ℚ)/(2 : ℚ)^(birth j))
    (hbirth : ∀ j, birth j ≤ S)
    (hval : ∀ j k, |values j k| ≤ (2 : ℚ)^rho) :
    ∃ factors : Fin d → Fin m → FactorRow, ∀ k j,
      (factors k j).weight = weight j ∧
      values j k = (factors k j).valueAt S ∧
      (lift (factors k j).liftZeros (factors k j).valueMagnitude).length ≤ S+rho+1 := by
  choose code hcode using hbits
  choose neg mag hcanon hword using fun j k => exists_signedWord (code j k)
  have hmag (j k) : value (mag j k) = (code j k).natAbs := by
    rw [← hword j k, signedWord]
    cases neg j k <;> simp
  let factor (k : Fin d) (j : Fin m) : FactorRow :=
    ⟨weight j, neg j k, mag j k, List.replicate (S-birth j) ()⟩
  refine ⟨factor, ?_⟩
  intro k j
  refine ⟨rfl, ?_, ?_⟩
  · have hmarkers : (factor k j).liftZeros.length = S-birth j := by simp [factor]
    rw [(factor k j).valueAt_eq_birth (hbirth j) hmarkers, hcode j k]
    change (code j k : ℚ)/(2 : ℚ)^birth j =
      (signedWord (neg j k) (mag j k) : ℚ)/(2 : ℚ)^birth j
    rw [hword j k]
  · have hAbs : |(code j k : ℚ)/(2 : ℚ)^(birth j)| ≤ (2 : ℚ)^rho := by
      rw [← hcode j k]
      exact hval j k
    have hInt := PEJ3ReadBits.lifted_int_abs_le hAbs
    have hNat : value (mag j k) ≤ 2^(birth j+rho) := by
      have hCast : (value (mag j k) : ℤ) ≤ ((2^(birth j+rho) : ℕ) : ℤ) := by
        rw [hmag j k, Int.natCast_natAbs]
        exact hInt
      exact_mod_cast hCast
    have hLen := PEJ3BinaryWidths.length_le_of_value_le_pow (hcanon j k) hNat
    rw [(lift_spec _ _).2.1]
    change (mag j k).length + (List.replicate (S-birth j) ()).length ≤ _
    rw [List.length_replicate]
    have hSe := hbirth j
    omega

#print axioms lift_spec
#print axioms signed_lift
#print axioms FactorRow.valueCode_of_grid
#print axioms FactorRow.valueAt_eq_birth
#print axioms FactorRow.valueCode_eq_zero_iff
#print axioms exists_exp_weight_words
#print axioms exists_birth_factor_rows

end CoconutDecember.PEJ3BitLift
