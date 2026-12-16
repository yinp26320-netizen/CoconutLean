import CertifiedHead
import PEFixedDyadicCost
import PEJ3TaylorBits
import PEJ3Size

/-! J.3 exact weight and coordinate accumulators. Unreduced integer
representations track every summation subset of the existing evaluator. -/
namespace CoconutDecember.PEJ3ReadBits

open I10 J2 J3
open scoped BigOperators

def mass {m : ℕ} (a : Fin m → ℤ) (sources : Finset (Fin m)) : ℤ :=
  ∑ j ∈ sources, a j

def weightedSum {m : ℕ} (a v : Fin m → ℤ) (sources : Finset (Fin m)) : ℤ :=
  ∑ j ∈ sources, a j * v j

def liftValue (s S : ℕ) (v : ℤ) : ℤ := v * 2^(S-s)

theorem liftValue_repr (s S : ℕ) (v : ℤ) (hs : s ≤ S) :
    (v:ℚ) / (2:ℚ)^s = (liftValue s S v : ℚ) / (2:ℚ)^S := by
  have hp : (2:ℚ)^S = (2:ℚ)^s * (2:ℚ)^(S-s) := by
    rw [← pow_add, Nat.add_sub_of_le hs]
  simp only [liftValue, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [hp]
  field_simp

theorem liftValue_bound (s S : ℕ) (v : ℤ) (V : ℕ)
    (hv : v.natAbs ≤ V * 2^s) (hs : s ≤ S) :
    (liftValue s S v).natAbs ≤ V * 2^S := by
  simp only [liftValue, Int.natAbs_mul, Int.natAbs_pow]
  change v.natAbs * 2^(S-s) ≤ _
  calc
    _ ≤ V * 2^s * 2^(S-s) := Nat.mul_le_mul_right _ hv
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hs]

theorem mass_repr {m : ℕ} (W : ℕ) (a : Fin m → ℤ) (w : Fin m → ℚ)
    (hw : ∀ j, w j = (a j : ℚ) / (W : ℚ)) (sources : Finset (Fin m)) :
    (∑ j ∈ sources, w j) = (mass a sources : ℚ) / (W : ℚ) := by
  simp only [hw, mass, Int.cast_sum, Finset.sum_div]

theorem weighted_repr {m : ℕ} (W S : ℕ) (a v : Fin m → ℤ) (w u : Fin m → ℚ)
    (hw : ∀ j, w j = (a j : ℚ) / (W : ℚ))
    (hu : ∀ j, u j = (v j : ℚ) / (2:ℚ)^S) (sources : Finset (Fin m)) :
    (∑ j ∈ sources, w j * u j) = (weightedSum a v sources : ℚ) / ((W : ℚ) * (2:ℚ)^S) := by
  simp only [hw, hu, weightedSum, Int.cast_sum, Int.cast_mul, div_mul_div_comm, Finset.sum_div]

theorem mass_nonneg {m : ℕ} (a : Fin m → ℤ) (h : ∀ j, 0 ≤ a j)
    (sources : Finset (Fin m)) : 0 ≤ mass a sources :=
  Finset.sum_nonneg (fun j _ => h j)

theorem mass_le {m : ℕ} (W : ℕ) (a : Fin m → ℤ) (h : ∀ j, a j ≤ (W : ℤ))
    (sources : Finset (Fin m)) : mass a sources ≤ (sources.card : ℤ) * (W : ℤ) := by
  calc
    mass a sources ≤ ∑ j ∈ sources, (W : ℤ) := Finset.sum_le_sum (fun j _ => h j)
    _ = _ := by simp

theorem weighted_abs_le {m : ℕ} (a v : Fin m → ℤ) (V : ℕ)
    (ha : ∀ j, 0 ≤ a j) (hv : ∀ j, |v j| ≤ (V : ℤ)) (sources : Finset (Fin m)) :
    |weightedSum a v sources| ≤ mass a sources * (V : ℤ) := by
  unfold weightedSum mass
  calc
    _ ≤ ∑ j ∈ sources, |a j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ sources, a j * (V : ℤ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (ha j)]
      exact mul_le_mul_of_nonneg_left (hv j) (ha j)
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem zero_value_insert {m : ℕ} (a v : Fin m → ℤ) (sources : Finset (Fin m))
    (j : Fin m) (hj : j ∉ sources) (hv : v j = 0) :
    mass a (insert j sources) = a j + mass a sources ∧
      weightedSum a v (insert j sources) = weightedSum a v sources := by
  simp [mass, weightedSum, Finset.sum_insert hj, hv]

theorem clippedWeights_bounds {n : ℕ} (b : ℕ) (scores : Fin (n+1) → ℚ)
    (W : ℕ) (hW : 0 < W) (a : Fin (n+1) → ℤ)
    (ha : ∀ j, expWeights (rationalExp b) scores j = (a j : ℚ)/(W : ℚ)) :
    (∀ j, 0 ≤ a j) ∧ (∀ j, a j ≤ (W : ℤ)) ∧
      ∃ j, a j = (W : ℤ) := by
  have hWQ : (0 : ℚ) < W := by exact_mod_cast hW
  have hnon (j : Fin (n+1)) := expWeights_nonneg (rationalExp b) scores j
  have hle (j : Fin (n+1)) : expWeights (rationalExp b) scores j ≤ 1 := by
    unfold expWeights
    dsimp only
    split
    · exact le_rfl
    · exact max_le zero_le_one (rationalExp_le_one _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have h := hnon j
    rw [ha j, le_div_iff₀ hWQ, zero_mul] at h
    exact_mod_cast h
  · intro j
    have h := hle j
    rw [ha j, div_le_iff₀ hWQ, one_mul] at h
    exact_mod_cast h
  · obtain ⟨j, hj⟩ := shiftScores_exists_zero scores
    refine ⟨j, ?_⟩
    have h : expWeights (rationalExp b) scores j = 1 := by simp [expWeights, hj]
    rw [ha j, div_eq_iff hWQ.ne', one_mul] at h
    exact_mod_cast h

theorem mass_ge_common {m : ℕ} (W : ℕ) (a : Fin m → ℤ) (h : ∀ j, 0 ≤ a j)
    (hmax : ∃ j, a j = (W : ℤ)) : (W : ℤ) ≤ mass a Finset.univ := by
  obtain ⟨j,hj⟩ := hmax
  simpa only [hj, mass] using
    (Finset.single_le_sum (fun k _ => h k) (Finset.mem_univ j) :
      a j ≤ ∑ k, a k)

theorem ratioRead_repr {m d : ℕ} (W S : ℕ) (hW : 0 < W)
    (a : Fin m → ℤ) (v : Fin m → Fin d → ℤ)
    (w : Fin m → ℚ) (u : Fin m → Fin d → ℚ)
    (hw : ∀ j, w j = (a j : ℚ)/(W : ℚ))
    (hu : ∀ j k, u j k = (v j k : ℚ)/(2:ℚ)^S) (k : Fin d)
    (hmass : 0 < mass a Finset.univ) :
    ratioRead w u k =
      (weightedSum a (fun j => v j k) Finset.univ : ℚ) /
        ((mass a Finset.univ : ℚ) * (2:ℚ)^S) := by
  unfold ratioRead
  rw [weighted_repr W S a (fun j => v j k) w (fun j => u j k) hw (fun j => hu j k),
    mass_repr W a w hw]
  have hWQ : (W : ℚ) ≠ 0 := by exact_mod_cast hW.ne'
  have hZ : (mass a Finset.univ : ℚ) ≠ 0 := by exact_mod_cast hmass.ne'
  field_simp

theorem ratioRead_abs_le {m d : ℕ} (W S V : ℕ) (hW : 0 < W)
    (a : Fin m → ℤ) (v : Fin m → Fin d → ℤ)
    (w : Fin m → ℚ) (u : Fin m → Fin d → ℚ)
    (hw : ∀ j, w j = (a j : ℚ)/(W : ℚ))
    (hu : ∀ j k, u j k = (v j k : ℚ)/(2:ℚ)^S) (k : Fin d)
    (ha : ∀ j, 0 ≤ a j) (hv : ∀ j, |v j k| ≤ (V : ℤ))
    (hmass : 0 < mass a Finset.univ) :
    |ratioRead w u k| ≤ (V : ℚ)/(2:ℚ)^S := by
  rw [ratioRead_repr W S hW a v w u hw hu k hmass, abs_div]
  have hmassQ : (0 : ℚ) < mass a Finset.univ := by exact_mod_cast hmass
  have hD : (0 : ℚ) < (2:ℚ)^S := by positivity
  have hprod : (0 : ℚ) < (mass a Finset.univ : ℚ) * (2:ℚ)^S := mul_pos hmassQ hD
  rw [abs_of_pos hprod, div_le_iff₀ hprod]
  have hb := weighted_abs_le a (fun j => v j k) V ha hv Finset.univ
  have hbQ : |(weightedSum a (fun j => v j k) Finset.univ : ℚ)| ≤
      (mass a Finset.univ : ℚ) * (V:ℚ) := by exact_mod_cast hb
  refine hbQ.trans_eq ?_
  field_simp

/-- The current executable head rounds once, after the common denominator
of the weights has cancelled. Here the value grid may be a lift of all
the distinct birth grids. -/
theorem rationalHead_floor_repr {n d : ℕ} (τ V : ℚ)
    (scores : Fin (n+1) → ℚ) (u : Fin (n+1) → Fin d → ℚ)
    (W S : ℕ) (hW : 0 < W) (a : Fin (n+1) → ℤ) (v : Fin (n+1) → Fin d → ℤ)
    (hw : ∀ j, expWeights (rationalExp (exponentialBits (n+1) τ V)) scores j =
      (a j : ℚ)/(W : ℚ))
    (hu : ∀ j k, u j k = (v j k : ℚ)/(2:ℚ)^S) (k : Fin d) :
    let Z := mass a Finset.univ
    let N := weightedSum a (fun j => v j k) Finset.univ
    let g := J5.vectorBits d τ
    (W : ℤ) ≤ Z ∧ 0 < Z ∧ rationalHead rationalExp τ V scores u k =
      (⌊(2:ℚ)^g * (N : ℚ) / ((Z : ℚ) * (2:ℚ)^S)⌋ : ℚ)/(2:ℚ)^g := by
  obtain ⟨han, _, hmax⟩ := clippedWeights_bounds _ scores W hW a hw
  have hZ := mass_ge_common W a han hmax
  have hZpos : 0 < mass a Finset.univ := (show (0:ℤ) < W by exact_mod_cast hW).trans_le hZ
  refine ⟨hZ, hZpos, ?_⟩
  unfold rationalHead
  rw [ratioRead_repr W S hW a v _ u hw hu k hZpos]
  simp only [J1.roundDown, mul_div_assoc]

/-- Coefficient bounds on every partial sum, including the entire
inclusive source set. -/
theorem accumulators_natAbs_le {m : ℕ} (W V : ℕ) (a v : Fin m → ℤ)
    (han : ∀ j, 0 ≤ a j) (haW : ∀ j, a j ≤ (W : ℤ))
    (hv : ∀ j, |v j| ≤ (V : ℤ)) (sources : Finset (Fin m)) :
    (mass a sources).natAbs ≤ sources.card * W ∧
      (weightedSum a v sources).natAbs ≤ sources.card * W * V := by
  constructor
  · have h : ((mass a sources).natAbs : ℤ) ≤ (sources.card : ℤ) * (W : ℤ) := by
      rw [Int.natAbs_of_nonneg (mass_nonneg a han sources)]
      exact mass_le W a haW sources
    exact_mod_cast h
  · have h : ((weightedSum a v sources).natAbs : ℤ) ≤
        (sources.card : ℤ) * (W : ℤ) * (V : ℤ) := by
      rw [Int.natCast_natAbs]
      exact (weighted_abs_le a v V han hv sources).trans
        (mul_le_mul_of_nonneg_right (mass_le W a haW sources) (by positivity))
    exact_mod_cast h

theorem lifted_int_abs_le {v : ℤ} {S ρ : ℕ}
    (h : |(v:ℚ)/(2:ℚ)^S| ≤ (2:ℚ)^ρ) :
    |v| ≤ ((2^(S+ρ) : ℕ) : ℤ) := by
  have hpos : 0 < (2:ℚ)^S := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, ← pow_add, Nat.add_comm] at h
  exact_mod_cast h

/-- The actual output of the J.3 head is one dyadic code at the
prescribed output grid. Its signed integer coefficient uses at most
the value-magnitude budget plus the grid and a guard bit. -/
theorem rationalHead_rounded_code {n d : ℕ} (τ V : ℚ)
    (scores : Fin (n+1) → ℚ) (u : Fin (n+1) → Fin d → ℚ)
    (W S ρ : ℕ) (hW : 0 < W) (a : Fin (n+1) → ℤ) (v : Fin (n+1) → Fin d → ℤ)
    (hw : ∀ j, expWeights (rationalExp (exponentialBits (n+1) τ V)) scores j =
       (a j : ℚ)/(W : ℚ))
    (hu : ∀ j k, u j k = (v j k : ℚ)/(2:ℚ)^S)
    (k : Fin d) (hv : ∀ j, |u j k| ≤ (2:ℚ)^ρ) :
    let g := J5.vectorBits d τ
    ∃ z : ℤ, rationalHead rationalExp τ V scores u k = (z:ℚ)/(2:ℚ)^g ∧
      z.natAbs < 2^(g+ρ+1) := by
  obtain ⟨han, _, hmax⟩ := clippedWeights_bounds _ scores W hW a hw
  have hZ : 0 < mass a Finset.univ :=
    (show (0:ℤ) < W by exact_mod_cast hW).trans_le (mass_ge_common W a han hmax)
  let w := expWeights (rationalExp (exponentialBits (n+1) τ V)) scores
  have hv' (j : Fin (n+1)) : |v j k| ≤ ((2^(S+ρ) : ℕ) : ℤ) := by
    have h := hv j
    rw [hu j k] at h
    exact lifted_int_abs_le h
  have hratio := ratioRead_abs_le W S (2^(S+ρ)) hW a v w u hw hu k han hv' hZ
  have hratio' : |ratioRead w u k| ≤ (2:ℚ)^ρ := by
    refine hratio.trans_eq ?_
    push_cast
    rw [pow_add]
    field_simp
  exact PEFixedDyadicCost.roundDown_dyadic_code (J5.vectorBits d τ) ρ
      (ratioRead w u k) hratio'

theorem zero_value_actual_prefix {m : ℕ} (w u : Fin m → ℚ)
    (sources : Finset (Fin m)) (j : Fin m) (hj : j ∉ sources)
    (hv : u j = 0) :
    (∑ i ∈ insert j sources, w i) = w j + (∑ i ∈ sources, w i) ∧
      (∑ i ∈ insert j sources, w i * u i) = (∑ i ∈ sources, w i * u i) := by
  simp [Finset.sum_insert hj, hv]

/-- Code before the final floor. The representation after cancelling the
common weight denominator (W) still has a positive integer denominator.
The scaled numerator describes exactly the rational passed to the floor. -/
theorem ratioRead_scaled_repr {m d : ℕ} (W S g : ℕ) (hW : 0 < W)
    (a : Fin m → ℤ) (v : Fin m → Fin d → ℤ)
    (w : Fin m → ℚ) (u : Fin m → Fin d → ℚ)
    (hw : ∀ j, w j = (a j : ℚ)/(W : ℚ))
    (hu : ∀ j k, u j k = (v j k : ℚ)/(2:ℚ)^S) (k : Fin d)
    (hmass : 0 < mass a Finset.univ) :
    (2:ℚ)^g * ratioRead w u k =
      (((2:ℤ)^g * weightedSum a (fun j => v j k) Finset.univ : ℤ) : ℚ) /
        (((mass a Finset.univ).natAbs * 2^S : ℕ) : ℚ) := by
  rw [ratioRead_repr W S hW a v w u hw hu k hmass, ← mul_div_assoc]
  have hcast : ((mass a Finset.univ).natAbs : ℚ) = (mass a Finset.univ : ℚ) := by
    change (((mass a Finset.univ).natAbs : ℤ) : ℚ) = _
    rw [Int.natAbs_of_nonneg hmass.le]
  simp [hcast]

/-- Lift the actual clipped exponential weights of this score row to
one common integer denominator. The zero and cutoff branches retain
their exact current values. -/
theorem expWeights_grid {n : ℕ} (b : ℕ) (scores : Fin (n+1) → ℚ) (D M : ℕ)
    (hD : 0 < D) (hM : 6*b+2 ≤ M) (a : Fin (n+1) → ℤ)
    (hshift : ∀ j, shiftScores scores j = (a j : ℚ)/(D:ℚ)) :
    ∃ w : Fin (n+1) → ℤ, ∀ j,
      expWeights (rationalExp b) scores j =
        (w j : ℚ)/(PEJ3TaylorBits.commonDen D M : ℚ) := by
  classical
  choose w hw _ _ using fun j => PEJ3TaylorBits.rationalExp_grid b (a j) hD hM
  refine ⟨w, fun j => ?_⟩
  have h : expWeights (rationalExp b) scores j = rationalExp b (shiftScores scores j) := by
    unfold expWeights
    dsimp only
    split
    · rename_i hj
      simp [hj]
    · exact max_eq_right (rationalExp_nonneg _ _)
  rw [h, hshift j]
  exact hw j

private theorem accumulator_bits {m : ℕ} (W S B L ρ : ℕ) (a v : Fin m → ℤ)
    (han : ∀ j, 0 ≤ a j) (haW : ∀ j, a j ≤ (W : ℤ))
    (hv : ∀ j, |v j| ≤ ((2^(S+ρ) : ℕ) : ℤ))
    (hW : W ≤ 2^B) (hm : m ≤ 2^L) (sources : Finset (Fin m)) :
    (mass a sources).natAbs ≤ 2^(L+B) ∧
      (weightedSum a v sources).natAbs ≤ 2^(L+B+S+ρ) := by
  have hc : sources.card ≤ 2^L := (Finset.card_le_univ sources).trans (by simpa using hm)
  have hcard : sources.card * W ≤ 2^L * 2^B := Nat.mul_le_mul hc hW
  obtain ⟨hmass, hsum⟩ := accumulators_natAbs_le W (2^(S+ρ)) a v han haW hv sources
  refine ⟨hmass.trans (by simpa only [pow_add] using hcard), ?_⟩
  exact hsum.trans (by simpa only [pow_add, Nat.mul_assoc] using
    Nat.mul_le_mul_right (2^(S+ρ)) hcard)

/-- The reduced rationals at every partial sum in the actual two J.3 sums
fit the corresponding exponent. Also applies to each product (a singleton). -/
theorem prefix_fits {m : ℕ} (W S B L ρ : ℕ) (hW : 0 < W)
    (a v : Fin m → ℤ) (w u : Fin m → ℚ)
    (hw : ∀ j, w j = (a j : ℚ)/(W : ℚ))
    (hu : ∀ j, u j = (v j : ℚ)/(2:ℚ)^S)
    (han : ∀ j, 0 ≤ a j) (haW : ∀ j, a j ≤ (W : ℤ))
    (hv : ∀ j, |v j| ≤ ((2^(S+ρ) : ℕ) : ℤ))
    (hWb : W ≤ 2^B) (hm : m ≤ 2^L) (sources : Finset (Fin m)) :
    PEJ3Size.Fits (L+B) (∑ j ∈ sources, w j) ∧
      PEJ3Size.Fits (L+B+S+ρ) (∑ j ∈ sources, w j * u j) := by
  obtain ⟨hmass, hsum⟩ := accumulator_bits W S B L ρ a v han haW hv hWb hm sources
  have hGrow {q r : ℕ} (h : q ≤ r) : (2:ℕ)^q ≤ 2^r :=
    pow_le_pow_right₀ (by decide) h
  refine ⟨PEJ3Size.fits_of_fraction (mass_repr W a w hw sources) hW hmass
    (hWb.trans (hGrow (by omega))), ?_⟩
  apply PEJ3Size.fits_of_fraction (d := W * 2^S) (a := weightedSum a v sources)
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      weighted_repr W S a v w u hw hu sources
  · exact Nat.mul_pos hW (by positivity)
  · exact hsum
  · exact (Nat.mul_le_mul_right (2^S) hWb).trans
      ((show 2^B*2^S = (2:ℕ)^(B+S) by rw [pow_add]).le.trans (hGrow (by omega)))

/-- The reduced quotient, and the scaled rational passed to the floor,
have bit bounds using the exact common-denominator cancellation. -/
theorem ratio_scaled_fits {m d : ℕ} (W S B L ρ g : ℕ) (hW : 0 < W)
    (a : Fin m → ℤ) (v : Fin m → Fin d → ℤ)
    (w : Fin m → ℚ) (u : Fin m → Fin d → ℚ)
    (hw : ∀ j, w j = (a j : ℚ)/(W : ℚ))
    (hu : ∀ j k, u j k = (v j k : ℚ)/(2:ℚ)^S) (k : Fin d)
    (han : ∀ j, 0 ≤ a j) (haW : ∀ j, a j ≤ (W : ℤ))
    (hv : ∀ j, |v j k| ≤ ((2^(S+ρ) : ℕ) : ℤ))
    (hmass : 0 < mass a Finset.univ) (hWb : W ≤ 2^B) (hm : m ≤ 2^L) :
    PEJ3Size.Fits (L+B+S+ρ+g) ((2:ℚ)^g * ratioRead w u k) := by
  obtain ⟨hZ, hN⟩ := accumulator_bits W S B L ρ a (fun j => v j k)
    han haW hv hWb hm Finset.univ
  apply PEJ3Size.fits_of_fraction (ratioRead_scaled_repr W S g hW a v w u hw hu k hmass)
  · have hZpos : 0 < (mass a Finset.univ).natAbs := by
      have hZ' : (0:ℤ) < ((mass a Finset.univ).natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg hmass.le]
        exact hmass
      exact_mod_cast hZ'
    exact Nat.mul_pos hZpos (by positivity)
  · rw [Int.natAbs_mul, Int.natAbs_pow]
    change (2:ℕ)^g * (weightedSum a (fun j => v j k) Finset.univ).natAbs ≤ _
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_right (2^g) hN
  · calc
      _ ≤ (2:ℕ)^(L+B)*2^S := Nat.mul_le_mul_right (2^S) hZ
      _ = 2^(L+B+S) := by simp only [pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)

/-- The final output word at the current J.3 write grid has the much
smaller signed magnitude bound from the convex average. -/
theorem rationalHead_fits {n d : ℕ} (τ V : ℚ)
    (scores : Fin (n+1) → ℚ) (u : Fin (n+1) → Fin d → ℚ)
    (W S ρ : ℕ) (hW : 0 < W) (a : Fin (n+1) → ℤ) (v : Fin (n+1) → Fin d → ℤ)
    (hw : ∀ j, expWeights (rationalExp (exponentialBits (n+1) τ V)) scores j =
       (a j : ℚ)/(W : ℚ))
    (hu : ∀ j k, u j k = (v j k : ℚ)/(2:ℚ)^S)
    (k : Fin d) (hv : ∀ j, |u j k| ≤ (2:ℚ)^ρ) :
    PEJ3Size.Fits (J5.vectorBits d τ+ρ+1) (rationalHead rationalExp τ V scores u k) := by
  obtain ⟨z, hz, hnum⟩ := rationalHead_rounded_code τ V scores u W S ρ hW a v hw hu k hv
  apply PEJ3Size.fits_of_fraction (d := 2 ^ (J5.vectorBits d τ)) (a := z)
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz
  · positivity
  · exact hnum.le
  · exact pow_le_pow_right₀ (by decide) (by omega)

#print axioms liftValue_repr
#print axioms liftValue_bound
#print axioms mass_repr
#print axioms weighted_repr
#print axioms mass_le
#print axioms weighted_abs_le
#print axioms zero_value_insert
#print axioms clippedWeights_bounds
#print axioms mass_ge_common
#print axioms ratioRead_repr
#print axioms ratioRead_abs_le
#print axioms rationalHead_floor_repr
#print axioms accumulators_natAbs_le
#print axioms lifted_int_abs_le
#print axioms rationalHead_rounded_code
#print axioms zero_value_actual_prefix
#print axioms ratioRead_scaled_repr
#print axioms expWeights_grid
#print axioms prefix_fits
#print axioms ratio_scaled_fits
#print axioms rationalHead_fits

end CoconutDecember.PEJ3ReadBits
