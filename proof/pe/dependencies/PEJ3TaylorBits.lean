import RationalExp
import PEJ3Size
import Mathlib.Data.Nat.Log

/-! Integer representations of the rational operands and sums that the
existing J.2 code uses inside the geometric PE head. A single denominator
works for all prefixes up to a chosen degree and for the clipped output. -/
namespace CoconutDecember.PEJ3TaylorBits

open scoped BigOperators
open J2

def commonDen (D M : ℕ) : ℕ := D^M * M.factorial

theorem commonDen_pos {D : ℕ} (hD : 0 < D) (M : ℕ) : 0 < commonDen D M :=
  Nat.mul_pos (pow_pos hD _) (Nat.factorial_pos _)

def termNumerator (a : ℤ) (D M j : ℕ) : ℤ :=
  a^j * ((D : ℤ)^(M-j)) * ((M.factorial/j.factorial : ℕ) : ℤ)

def subsetNumerator (a : ℤ) (D M : ℕ) (terms : Finset ℕ) : ℤ :=
  ∑ j ∈ terms, termNumerator a D M j

def prefixNumerator (a : ℤ) (D M k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k, termNumerator a D M j

/-- The rational summand in `J2.taylor` at index `j`. -/
theorem taylor_term_eq (a : ℤ) {D M j : ℕ} (hD : 0 < D) (hj : j ≤ M) :
    ((a : ℚ) / (D : ℚ))^j / (j.factorial : ℚ) =
      (termNumerator a D M j : ℚ) / (commonDen D M : ℚ) := by
  have hd : 0 < (D : ℚ) := by exact_mod_cast hD
  have hf : 0 < (j.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos j
  have hc : 0 < (commonDen D M : ℚ) := by exact_mod_cast commonDen_pos hD M
  have hdvd : (M.factorial / j.factorial : ℕ) * j.factorial = M.factorial :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj)
  have hratio : ((M.factorial / j.factorial : ℕ) : ℚ) * (j.factorial : ℚ) =
      (M.factorial : ℚ) := by exact_mod_cast hdvd
  rw [div_pow, div_div, div_eq_div_iff (mul_pos (pow_pos hd _) hf).ne' hc.ne']
  unfold commonDen termNumerator
  simp only [Nat.cast_mul, Nat.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hfac : (D : ℚ)^M * (M.factorial : ℚ) =
      ((D : ℚ)^(M-j) * ((M.factorial/j.factorial : ℕ) : ℚ)) *
        ((D : ℚ)^j * (j.factorial : ℚ)) := by
    calc
      _ = ((D : ℚ)^(M-j) * (D : ℚ)^j) *
          (((M.factorial/j.factorial : ℕ) : ℚ) * (j.factorial : ℚ)) := by
        rw [← pow_add, Nat.sub_add_cancel hj, hratio]
      _ = _ := by ring
  rw [hfac]
  ring

theorem termNumerator_bound (a : ℤ) {D M j : ℕ} (hj : j ≤ M) :
    (termNumerator a D M j).natAbs ≤ (max a.natAbs D)^M * M.factorial := by
  unfold termNumerator
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left a.natAbs D) _)
      (Nat.pow_le_pow_left (le_max_right a.natAbs D) _))
    (Nat.div_le_self _ _)).trans_eq ?_
  rw [← pow_add, Nat.add_sub_of_le hj]

/-- The common grid also holds for a partial sum in any enumeration
order, independent of the fold's association. -/
theorem taylor_subset_eq (a : ℤ) {D M : ℕ} (terms : Finset ℕ) (hD : 0 < D)
    (hM : ∀ j ∈ terms, j ≤ M) :
    (∑ j ∈ terms, ((a : ℚ)/(D : ℚ))^j/(j.factorial : ℚ)) =
      (subsetNumerator a D M terms : ℚ)/(commonDen D M : ℚ) := by
  unfold subsetNumerator
  push_cast
  calc
    _ = ∑ j ∈ terms, (termNumerator a D M j : ℚ) / (commonDen D M : ℚ) :=
      Finset.sum_congr rfl fun j hj => taylor_term_eq a hD (hM j hj)
    _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul]

theorem subsetNumerator_bound (a : ℤ) {D M : ℕ} (terms : Finset ℕ)
    (hM : ∀ j ∈ terms, j ≤ M) :
    (subsetNumerator a D M terms).natAbs ≤ terms.card * ((max a.natAbs D)^M * M.factorial) := by
  unfold subsetNumerator
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ terms, (max a.natAbs D)^M * M.factorial :=
      Finset.sum_le_sum fun j hj => termNumerator_bound a (hM j hj)
    _ = _ := by simp

private theorem degree_le {M k j : ℕ} (hk : k ≤ M+1) (hj : j ∈ Finset.range k) :
    j ≤ M := by have := Finset.mem_range.mp hj; omega

/-- Every prefix of the currently executed Taylor sum, including the
final unclipped polynomial, uses this exact integer representation. -/
theorem taylor_prefix_eq (a : ℤ) {D M k : ℕ} (hD : 0 < D) (hk : k ≤ M+1) :
    taylor k ((a : ℚ) / (D : ℚ)) =
      (prefixNumerator a D M k : ℚ) / (commonDen D M : ℚ) :=
  taylor_subset_eq a (Finset.range k) hD (fun _ => degree_le hk)

theorem prefixNumerator_bound (a : ℤ) {D M k : ℕ} (hk : k ≤ M+1) :
    (prefixNumerator a D M k).natAbs ≤ k * ((max a.natAbs D)^M * M.factorial) := by
  simpa only [prefixNumerator, subsetNumerator, Finset.card_range] using
    subsetNumerator_bound (D := D) a (Finset.range k) (fun _ => degree_le hk)

/-- Cutoff and clipping are performed exactly where `J2.rationalExp`
defines them. Each resulting weight lies on the same integer grid,
including the exact unit weight at a zero shifted score. -/
theorem rationalExp_grid (b : ℕ) (a : ℤ) {D M : ℕ} (hD : 0 < D)
    (hM : 6*b+2 ≤ M) :
    ∃ z : ℤ, rationalExp b ((a : ℚ)/(D : ℚ)) = (z : ℚ)/(commonDen D M : ℚ) ∧
      0 ≤ z ∧ z.natAbs ≤ commonDen D M := by
  let x : ℚ := (a : ℚ)/(D : ℚ)
  let den := commonDen D M
  have hc : 0 < (den : ℚ) := by exact_mod_cast commonDen_pos hD M
  have hzero : (0 : ℚ) = (↑(0 : ℤ) : ℚ)/(den : ℚ) := by simp
  have hone : (1 : ℚ) = (↑(den : ℤ) : ℚ)/(den : ℚ) := by simp [hc.ne']
  have hgrid : ∃ z : ℤ, rationalExp b x = (z : ℚ)/(den : ℚ) := by
    unfold rationalExp
    split
    · exact ⟨den, hone⟩
    split
    · exact ⟨0, hzero⟩
    by_cases hp : taylor (termCount b) x ≤ 1
    · rw [min_eq_right hp]
      by_cases h0 : 0 ≤ taylor (termCount b) x
      · rw [max_eq_right h0]
        refine ⟨prefixNumerator a D M (termCount b), ?_⟩
        exact taylor_prefix_eq a hD (M := M) (k := termCount b) (by
          unfold termCount
          omega)
      · rw [max_eq_left (le_of_lt (lt_of_not_ge h0))]
        exact ⟨0, hzero⟩
    · rw [min_eq_left (le_of_lt (lt_of_not_ge hp)), max_eq_right zero_le_one]
      exact ⟨den, hone⟩
  obtain ⟨z,hz⟩ := hgrid
  have hnonneg : 0 ≤ (z : ℚ) := by
    have h := rationalExp_nonneg b x
    rw [hz] at h
    simpa only [zero_mul] using (le_div_iff₀ hc).mp h
  have hzle : (z : ℚ) ≤ den := by
    have h := rationalExp_le_one b x
    rw [hz] at h
    simpa only [one_mul] using (div_le_iff₀ hc).mp h
  have hz0 : 0 ≤ z := by exact_mod_cast hnonneg
  refine ⟨z, hz, hz0, ?_⟩
  have hi : z ≤ (den : ℤ) := by exact_mod_cast hzle
  exact_mod_cast (show (z.natAbs : ℤ) ≤ (den : ℤ) from by
    rwa [Int.natAbs_of_nonneg hz0])

/-- The argument's common numerator/denominator exponent is `L`; the
factorial contributes one ceiling logarithm per multiplication factor. -/
def denominatorBits (L M : ℕ) : ℕ := (L + Nat.clog 2 (M+1)) * M

def prefixBits (L M : ℕ) : ℕ := denominatorBits L M + Nat.clog 2 (M+1)

private theorem factorial_bound (M : ℕ) :
    M.factorial ≤ 2^(Nat.clog 2 (M+1)*M) := by
  have hM : M ≤ 2^Nat.clog 2 (M+1) :=
    (Nat.le_succ M).trans (Nat.le_pow_clog (by norm_num) _)
  rw [pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hM _)

/-- Uniform denominator width, using the actual maximum Taylor degree. -/
theorem commonDen_width {D L : ℕ} (hD : D ≤ 2^L) (M : ℕ) :
    commonDen D M ≤ 2^denominatorBits L M := by
  unfold commonDen denominatorBits
  rw [Nat.add_mul, pow_add, pow_mul 2 L M]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hD M) (factorial_bound M)

/-- Each original Taylor term, already represented over the common
denominator, requires the same numerator exponent as the denominator. -/
theorem termNumerator_width (a : ℤ) {D L M j : ℕ}
    (ha : a.natAbs ≤ 2^L) (hD : D ≤ 2^L) (hj : j ≤ M) :
    (termNumerator a D M j).natAbs ≤ 2^denominatorBits L M :=
  (termNumerator_bound a hj).trans (commonDen_width (max_le ha hD) M)

/-- Partial summation needs at most one additional ceiling logarithm,
including a prefix whose signed terms later cancel. -/
theorem prefixNumerator_width (a : ℤ) {D L M k : ℕ}
    (ha : a.natAbs ≤ 2^L) (hD : D ≤ 2^L) (hk : k ≤ M+1) :
    (prefixNumerator a D M k).natAbs ≤ 2^prefixBits L M := by
  unfold prefixBits
  rw [Nat.add_comm, pow_add]
  exact (prefixNumerator_bound a hk).trans <|
    Nat.mul_le_mul (hk.trans (Nat.le_pow_clog (by norm_num) _))
      (commonDen_width (max_le ha hD) M)

/-- Before the factorial division, the exact power has scaled numerator
and denominator bounded by the degree times the input width. -/
theorem inputPower_width (a : ℤ) {D L : ℕ}
    (ha : a.natAbs ≤ 2^L) (hD : D ≤ 2^L) (j : ℕ) :
    ((a:ℚ)/(D:ℚ))^j = (a^j : ℤ)/(D^j : ℕ) ∧
      (a^j).natAbs ≤ 2^(L*j) ∧ D^j ≤ 2^(L*j) := by
  rw [div_pow, Int.cast_pow, Nat.cast_pow, Int.natAbs_pow, pow_mul]
  exact ⟨rfl, Nat.pow_le_pow_left ha j, Nat.pow_le_pow_left hD j⟩

/-- The raw factorial division itself has denominator `D^j * j!`. -/
theorem originalTerm_width (a : ℤ) {D L : ℕ} (ha : a.natAbs ≤ 2^L)
    (hD : D ≤ 2^L) (j : ℕ) :
    ((a:ℚ)/(D:ℚ))^j / (j.factorial : ℚ) = (a^j : ℤ)/(commonDen D j : ℚ) ∧
      (a^j).natAbs ≤ 2^(L*j) ∧ commonDen D j ≤ 2^denominatorBits L j := by
  obtain ⟨heq, hnum, _⟩ := inputPower_width a ha hD j
  refine ⟨?_, hnum, commonDen_width hD j⟩
  rw [heq, div_div]
  simp only [commonDen, Nat.cast_mul, Nat.cast_pow]

/-- Each reduced rational power has the operand width given by its degree. -/
theorem inputPower_fits (a : ℤ) {D L : ℕ} (hD : 0 < D)
    (ha : a.natAbs ≤ 2^L) (hb : D ≤ 2^L) (j : ℕ) :
    PEJ3Size.Fits (L*j) (((a : ℚ)/(D : ℚ))^j) := by
  obtain ⟨heq, hn, hd⟩ := inputPower_width a ha hb j
  exact PEJ3Size.fits_of_fraction heq (pow_pos hD _) hn hd

/-- The reduced result of the original factorial division obeys the bound
derived from its unreduced numerator and denominator. -/
theorem originalTerm_fits (a : ℤ) {D L : ℕ} (hD : 0 < D)
    (ha : a.natAbs ≤ 2^L) (hb : D ≤ 2^L) (j : ℕ) :
    PEJ3Size.Fits (denominatorBits L j)
      (((a : ℚ)/(D : ℚ))^j / (j.factorial : ℚ)) := by
  obtain ⟨heq, hn, hd⟩ := originalTerm_width a ha hb j
  have hle : L*j ≤ denominatorBits L j := by
    unfold denominatorBits
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  exact PEJ3Size.fits_of_fraction heq (commonDen_pos hD j)
    (hn.trans (Nat.pow_le_pow_right (by norm_num) hle)) hd

private theorem den_le_prefixBits (L M : ℕ) : denominatorBits L M ≤ prefixBits L M :=
  Nat.le_add_right _ _

/-- Prefix bounds apply to the canonical numerator and denominator stored
by the current rational Taylor evaluator. -/
theorem taylor_prefix_fits (a : ℤ) {D L M k : ℕ} (hD : 0 < D)
    (ha : a.natAbs ≤ 2^L) (hb : D ≤ 2^L) (hk : k ≤ M+1) :
    PEJ3Size.Fits (prefixBits L M) (taylor k ((a : ℚ)/(D : ℚ))) :=
  PEJ3Size.fits_of_fraction (taylor_prefix_eq a hD hk) (commonDen_pos hD M)
    (prefixNumerator_width a ha hb hk)
    ((commonDen_width hb M).trans (Nat.pow_le_pow_right (by norm_num) (den_le_prefixBits L M)))

/-- A partial Taylor sum in a different enumeration or association has
the same canonical size. -/
theorem taylor_subset_fits (a : ℤ) {D L M : ℕ} (terms : Finset ℕ) (hD : 0 < D)
    (ha : a.natAbs ≤ 2^L) (hb : D ≤ 2^L) (hM : ∀ j ∈ terms, j ≤ M) :
    PEJ3Size.Fits (prefixBits L M)
      (∑ j ∈ terms, ((a : ℚ)/(D : ℚ))^j/(j.factorial : ℚ)) := by
  have hsub : terms ⊆ Finset.range (M+1) :=
    fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (hM j hj))
  have hcard : terms.card ≤ M+1 := by simpa using Finset.card_le_card hsub
  have hn : (subsetNumerator a D M terms).natAbs ≤ 2^prefixBits L M := by
    unfold prefixBits
    rw [Nat.add_comm, pow_add]
    exact (subsetNumerator_bound a terms hM).trans <|
      Nat.mul_le_mul (hcard.trans (Nat.le_pow_clog (by norm_num) _))
        (commonDen_width (max_le ha hb) M)
  exact PEJ3Size.fits_of_fraction (taylor_subset_eq a terms hD hM) (commonDen_pos hD M)
    hn ((commonDen_width hb M).trans (Nat.pow_le_pow_right (by norm_num) (den_le_prefixBits L M)))

/-- Clipping bounds the reduced exponential output by the common
denominator width, without the additional summation bits needed inside. -/
theorem rationalExp_fits (b : ℕ) (a : ℤ) {D L M : ℕ} (hD : 0 < D)
    (hb : D ≤ 2^L) (hM : 6*b+2 ≤ M) :
    PEJ3Size.Fits (denominatorBits L M) (rationalExp b ((a : ℚ)/(D : ℚ))) := by
  obtain ⟨z, hfrac, _, hnum⟩ := rationalExp_grid b a hD hM
  have hbound := commonDen_width hb M
  exact PEJ3Size.fits_of_fraction hfrac (commonDen_pos hD M) (hnum.trans hbound) hbound

#print axioms commonDen_pos
#print axioms taylor_term_eq
#print axioms termNumerator_bound
#print axioms taylor_subset_eq
#print axioms subsetNumerator_bound
#print axioms taylor_prefix_eq
#print axioms prefixNumerator_bound
#print axioms rationalExp_grid
#print axioms commonDen_width
#print axioms termNumerator_width
#print axioms prefixNumerator_width
#print axioms inputPower_width
#print axioms originalTerm_width
#print axioms inputPower_fits
#print axioms originalTerm_fits
#print axioms taylor_prefix_fits
#print axioms taylor_subset_fits
#print axioms rationalExp_fits

end CoconutDecember.PEJ3TaylorBits
