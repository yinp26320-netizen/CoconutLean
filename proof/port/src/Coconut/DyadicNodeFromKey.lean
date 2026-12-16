import Coconut.DyadicExpInterval
import Coconut.DyadicFingerprintEvaluation
import Coconut.ExponentialMomentNodes

/-! The node computation of Appendix D.2.2 starting at an enclosed position key. -/
namespace Coconut.DyadicNodeFromKey

open Coconut.DyadicFingerprintEvaluation (DyadicInterval)

/-- Round the two reversed quotient endpoints on the r-bit grid. Five added
representation bits allow the exact intersection at -1/32 even for r < 5. -/
def argumentInterval (lo hi : ℚ) (q r : ℕ) : DyadicInterval :=
  let scale := (2 : ℚ)^r
  let loInt := ⌊(-hi / (8 * (q : ℚ))) * scale⌋
  let hiInt := ⌈(-lo / (8 * (q : ℚ))) * scale⌉
  ⟨max (-(2 : ℤ)^r) (32 * loInt), min 0 (32 * hiInt), r+5⟩

/-- The clipped argument interval preserves the transformed key and has explicit width. -/
theorem argumentInterval_spec (lo hi : ℚ) {q : ℕ} (r : ℕ) (hq : 1 ≤ q)
    {k : ℝ} (hlo : (lo : ℝ) ≤ k) (hhi : k ≤ (hi : ℝ)) (hk0 : 0 ≤ k)
    (hk1 : k ≤ 1/8) :
    let a := argumentInterval lo hi q r;
    -(1/32 : ℝ) ≤ (a.lower : ℝ) ∧ (a.lower : ℝ) ≤ -k/(8*(q : ℝ)) ∧
      -k/(8*(q : ℝ)) ≤ (a.upper : ℝ) ∧ (a.upper : ℝ) ≤ 0 ∧
      (a.upper : ℝ)-(a.lower : ℝ) < ((hi : ℝ)-(lo : ℝ))/(8*(q : ℝ))+2/(2 : ℝ)^r := by
  let g := (2 : ℚ)^r
  let l := -hi / (8*(q : ℚ))
  let u := -lo / (8*(q : ℚ))
  let L := (⌊l*g⌋ : ℚ)/g
  let U := (⌈u*g⌉ : ℚ)/g
  let a := argumentInterval lo hi q r
  have hg : 0 < g := by dsimp [g]; positivity
  have hd : 0 < (2 : ℚ)^(r+5) := by positivity
  have sqL : a.lower = max (-(1/32)) L := by
    change ((max (-(2 : ℤ)^r) (32*⌊l*g⌋) : ℤ) : ℚ) / (2 : ℚ)^(r+5) = _
    rw [Int.cast_max, ← max_div_div_right hd.le]
    congr 1
    · push_cast
      rw [pow_add]
      norm_num
      field_simp
    · push_cast
      dsimp only [L, g]
      rw [pow_add]
      norm_num
      field_simp
  have sqU : a.upper = min 0 U := by
    change ((min 0 (32*⌈u*g⌉) : ℤ) : ℚ) / (2 : ℚ)^(r+5) = _
    rw [Int.cast_min, ← min_div_div_right hd.le, Int.cast_zero, zero_div]
    congr 1
    push_cast
    dsimp only [U, g]
    rw [pow_add]
    norm_num
    field_simp
  have hL : L ≤ l := (div_le_iff₀ hg).2 (Int.floor_le _)
  have hU : u ≤ U := (le_div_iff₀ hg).2 (Int.le_ceil _)
  have hL' : l < L + 1/g := by
    dsimp only [L]
    rw [← add_div, lt_div_iff₀ hg]
    exact Int.lt_floor_add_one _
  have hU' : U < u + 1/g := by
    apply (div_lt_iff₀ hg).2
    rw [add_mul, div_mul_cancel₀ _ hg.ne']
    exact Int.ceil_lt_add_one _
  have hW : U - L < u - l + 2/g := by
    have htwo : (2 : ℚ)/g = 1/g + 1/g := by ring
    rw [htwo]
    linarith only [hL', hU']
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < 8*(q : ℝ) := by linarith
  have hlk : (l : ℝ) ≤ -k / (8*(q : ℝ)) := by
    dsimp [l]
    push_cast
    exact div_le_div_of_nonneg_right (neg_le_neg hhi) hqpos.le
  have hku : -k / (8*(q : ℝ)) ≤ (u : ℝ) := by
    dsimp [u]
    push_cast
    exact div_le_div_of_nonneg_right (neg_le_neg hlo) hqpos.le
  have hkr : -(1/32 : ℝ) ≤ -k / (8*(q : ℝ)) := (le_div_iff₀ hqpos).2 (by linarith)
  have hkn : -k / (8*(q : ℝ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk0) hqpos.le
  have hLr : (L : ℝ) ≤ (l : ℝ) := by exact_mod_cast hL
  have hUr : (u : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
  change _ ≤ (a.lower : ℝ) ∧ _
  rw [sqL, sqU, Rat.cast_max, Rat.cast_min]
  push_cast
  refine ⟨le_max_left _ _, max_le hkr (hLr.trans hlk),
    le_min hkn (hku.trans hUr), min_le_left _ _, ?_⟩
  apply lt_of_le_of_lt (sub_le_sub (min_le_right _ _) (le_max_right _ _))
  have hr : (U : ℝ)-(L : ℝ) < (u : ℝ)-(l : ℝ) + 2/(g : ℝ) := by exact_mod_cast hW
  dsimp [l,u,g] at hr
  push_cast at hr
  simpa only [sub_div, neg_div, neg_sub_neg] using hr

/-- Compute the node interval. Its lower numerator and bits are the returned
node approximation, with the upper numerator certifying the error. -/
def evaluate (lo hi : ℚ) (q r : ℕ) : DyadicInterval :=
  let a := argumentInterval lo hi q r
  let bounds := DyadicExpInterval.encloseInterval a.lowerNumerator a.bits a.upperNumerator a.bits r
  ⟨max (2^(r+7) : ℤ) bounds.1, min (2^(r+8) : ℤ) bounds.2, r+8⟩

private theorem evaluate_values (lo hi : ℚ) (q r : ℕ) :
    let a := argumentInterval lo hi q r
    let bounds := DyadicExpInterval.encloseInterval a.lowerNumerator a.bits a.upperNumerator a.bits r
    (↑(evaluate lo hi q r).lower : ℝ) =
        max (1/2) ((bounds.1 : ℝ) / (DyadicExpEnclosure.scale r : ℝ)) ∧
      (↑(evaluate lo hi q r).upper : ℝ) =
        min 1 ((bounds.2 : ℝ) / (DyadicExpEnclosure.scale r : ℝ)) := by
  have hgrid : 0 < (2 : ℝ)^(r+8) := by positivity
  have hhalf : (2 : ℝ)^(r+7) / (2 : ℝ)^(r+8) = 1/2 := by
    rw [show (2 : ℝ)^(r+8) = (2 : ℝ)^(r+7) * 2 from pow_succ 2 (r+7)]
    field_simp
  dsimp only
  simp only [evaluate, DyadicInterval.lower, DyadicInterval.upper, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_pow, Rat.cast_ofNat, Rat.cast_max, Rat.cast_min, DyadicExpEnclosure.scale,
    Int.cast_max, Int.cast_min,
    Int.cast_pow, Int.cast_ofNat]
  rw [← max_div_div_right hgrid.le, ← min_div_div_right hgrid.le, hhalf, div_self hgrid.ne']
  exact ⟨rfl, rfl⟩

/-- The computed interval encloses the true exponential, with explicit loss
from the original key interval and the working grid. -/
theorem evaluate_spec (lo hi : ℚ) {q : ℕ} (r : ℕ) (hq : 1 ≤ q) {k : ℝ}
    (hlo : (lo : ℝ) ≤ k) (hhi : k ≤ (hi : ℝ)) (hk0 : 0 ≤ k) (hk1 : k ≤ 1/8) :
    let out := evaluate lo hi q r
    (1/2 : ℝ) ≤ (out.lower : ℝ) ∧
      (out.lower : ℝ) ≤ Real.exp (-k / (8 * (q : ℝ))) ∧
      Real.exp (-k / (8 * (q : ℝ))) ≤ (out.upper : ℝ) ∧ (out.upper : ℝ) ≤ 1 ∧
      (out.upper : ℝ) - (out.lower : ℝ) <
        3 * (((hi : ℝ) - (lo : ℝ)) / (8 * (q : ℝ))) + 8 / (2 : ℝ)^r := by
  let a := argumentInterval lo hi q r
  let z := -k / (8 * (q : ℝ))
  obtain ⟨haRange, haLo, haHi, haUpper, haWidth⟩ := argumentInterval_spec lo hi r hq hlo hhi hk0 hk1
  have hL : (a.lower : ℝ) = DyadicExpInterval.dyadicValue a.lowerNumerator a.bits := by
    simp [DyadicInterval.lower, DyadicExpInterval.dyadicValue]
  have hU : (a.upper : ℝ) = DyadicExpInterval.dyadicValue a.upperNumerator a.bits := by
    simp [DyadicInterval.upper, DyadicExpInterval.dyadicValue]
  have haMin : -1 ≤ (a.lower : ℝ) := (by norm_num : (-1 : ℝ) ≤ -(1/32 : ℝ)).trans haRange
  have haMax : (a.upper : ℝ) ≤ 1 := haUpper.trans (by norm_num)
  have hPoint := DyadicExpInterval.encloseInterval_spec
    a.lowerNumerator a.bits a.upperNumerator a.bits r z
  have hWidth := DyadicExpInterval.encloseInterval_width
    a.lowerNumerator a.bits a.upperNumerator a.bits r
  rw [← hL, ← hU] at hPoint hWidth
  have hPoint := hPoint haMin haLo haHi haMax
  have hWidth := hWidth haMin (haLo.trans haHi) haMax
  have hNode := ExponentialMomentNodes.expNode_interval (q := (q : ℝ))
    (by exact_mod_cast hq) hk0 hk1
  obtain ⟨hLower, hUpper⟩ := evaluate_values lo hi q r
  dsimp only
  rw [hLower, hUpper]
  refine ⟨le_max_left _ _, max_le hNode.1 hPoint.1, le_min hNode.2 hPoint.2, min_le_left _ _, ?_⟩
  calc
    _ ≤ _ := sub_le_sub (min_le_right _ _) (le_max_right _ _)
    _ < 3 * ((a.upper : ℝ) - (a.lower : ℝ)) + 2 / (2 : ℝ)^r := hWidth
    _ < 3 * ((((hi : ℝ) - (lo : ℝ)) / (8 * (q : ℝ))) + 2 / (2 : ℝ)^r)
        + 2 / (2 : ℝ)^r :=
      add_lt_add_left (mul_lt_mul_of_pos_left haWidth (by norm_num : (0 : ℝ) < 3)) _
    _ = _ := by ring

/-- For an input position, a key enclosure of width at most ζ and grid spacing
at most ζ/16 suffice for a one-sided node approximation of error at most ζ. -/
theorem momentNode_spec {p n : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (j : Fin n)
    (lo hi : ℚ) (r : ℕ) (ζ : ℝ)
    (hlo : (lo : ℝ) ≤ BosBounds.positionKey p eps K (j.val+1))
    (hhi : BosBounds.positionKey p eps K (j.val+1) ≤ (hi : ℝ))
    (hwidth : (hi : ℝ) - (lo : ℝ) ≤ ζ) (hprecision : 1 / (2 : ℝ)^r ≤ ζ/16) :
    let out := evaluate lo hi (ExponentialMomentNodes.queryGrid n) r
    let x := ExponentialMomentNodes.momentNodes p eps K n j
    (1/2 : ℝ) ≤ (out.lower : ℝ) ∧ 0 ≤ x - (out.lower : ℝ) ∧
      x - (out.lower : ℝ) ≤ ζ := by
  let q := ExponentialMomentNodes.queryGrid n
  have hq : 1 ≤ q := (ExponentialMomentNodes.queryGrid_bounds n).1
  have hqReal : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : 0 < 8 * (q : ℝ) := by linarith
  have hζ := (sub_nonneg.mpr (hlo.trans hhi)).trans hwidth
  obtain ⟨hk0, hk1, hk2⟩ := BosBounds.positionKey_interval L heps hK (j.val+1)
  obtain ⟨hhalf, hLower, hUpper, _, hWidth⟩ := evaluate_spec lo hi r hq hlo hhi hk0 (hk1.trans hk2)
  have hkeyTerm : 3 * (((hi : ℝ) - (lo : ℝ)) / (8 * (q : ℝ))) ≤ ζ/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).2
    nlinarith [mul_le_mul_of_nonneg_left hwidth (by norm_num : (0 : ℝ) ≤ 3),
      mul_nonneg (sub_nonneg.mpr hqReal) hζ]
  have hroundTerm : 8 / (2 : ℝ)^r ≤ ζ/2 := calc
    _ = 8 * (1 / (2 : ℝ)^r) := by ring
    _ ≤ 8 * (ζ/16) := mul_le_mul_of_nonneg_left hprecision (by norm_num)
    _ = _ := by ring
  have hfinal := hWidth.trans_le (show _ ≤ ζ from by linarith only [hkeyTerm, hroundTerm])
  exact ⟨hhalf, sub_nonneg.mpr hLower, (sub_le_sub_right hUpper _).trans hfinal.le⟩

#guard (evaluate 0 0 1 0).lowerNumerator == 240
#guard (evaluate 0 0 1 0).upperNumerator == 256
#guard (argumentInterval (1/8) (1/8) 1 0).lowerNumerator == -1
#guard (argumentInterval (1/8) (1/8) 1 0).bits == 5
#guard (evaluate (1/8) (1/8) 1 8).lowerNumerator == 64503
#guard (evaluate (3/32) (5/32) 1 8).upperNumerator == 64788
#guard (evaluate (1/13) (1/9) 2 10).lowerNumerator == 260087
#guard (evaluate (1/13) (1/9) 2 10).bits == 18
#guard (argumentInterval (-1/7) (3/8) 1 6).lowerNumerator == -64
#guard (argumentInterval (-1/7) (3/8) 1 6).upperNumerator == 0
#guard (evaluate (-1/7) (3/8) 1 6).upperNumerator == 16384

end Coconut.DyadicNodeFromKey
