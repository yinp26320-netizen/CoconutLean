import Coconut.Groups

/-! Uniform scale estimates derived from both exact POST-LN normalizations.
All physical residual bounds refer to the complete paired vector. -/
namespace Coconut.ScaleBounds

open scoped BigOperators

def gain (eps : ℚ) : ℚ := 2 * (eps + 1)

@[simp] theorem gain_cast (eps : ℚ) : (gain eps : ℝ) = 2 * ((eps : ℝ) + 1) := by simp [gain]

theorem gain_pos {eps : ℚ} (heps : 0 < eps) : 0 < gain eps := by unfold gain; positivity

theorem gain_coefficients {eps : ℚ} (heps : 0 < eps) :
    0 ≤ (eps : ℝ) / (gain eps : ℝ) ^ 2 ∧
    (eps : ℝ) / (gain eps : ℝ) ^ 2 ≤ 1 ∧
    (eps : ℝ) ^ 2 / (gain eps : ℝ) ^ 2 ≤ 1 / 2 := by
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hk : (0 : ℝ) < gain eps := by exact_mod_cast gain_pos heps
  refine ⟨div_nonneg (le_of_lt he) (sq_nonneg _), ?_, ?_⟩
  · rw [div_le_iff₀ (sq_pos_of_pos hk), gain_cast]
    nlinarith [sq_nonneg (eps : ℝ)]
  · rw [div_le_iff₀ (sq_pos_of_pos hk), gain_cast]
    nlinarith [sq_nonneg (eps : ℝ)]

def Bounded {p : ℕ} (R : ℝ) (v : Vec p) : Prop := ∀ i, |v i| ≤ R

theorem square_sum_bound {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 ≤ R)
    (v : ι → ℝ) (hv : ∀ i, |v i| ≤ R) : ∑ i, v i ^ 2 ≤ (Fintype.card ι : ℝ) * R ^ 2 := by
  calc
    _ ≤ ∑ _i : ι, R ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (v i)) hR).2 (hv i)
    _ = _ := by simp

theorem energy_bound {p : ℕ} (hp : 0 < p) {R : ℝ} (hR : 0 ≤ R)
    (v : Vec p) (hv : Bounded R v) : energy v ≤ R ^ 2 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [energy, div_le_iff₀ hp']
  simpa [mul_comm] using square_sum_bound hR v hv

theorem carrier_energy {p : ℕ} (h : Fin p) (v : Vec p) (hv : v h = 1) :
    (p : ℝ)⁻¹ ≤ energy v := by
  have hs : v h ^ 2 ≤ ∑ i, v i ^ 2 := Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ h)
  rw [hv, one_pow] at hs
  simpa [energy, one_div] using div_le_div_of_nonneg_right hs (Nat.cast_nonneg p)

def Invariant (p : ℕ) (R c : ℝ) : Prop :=
  0 < c ∧ (p : ℝ)⁻¹ ≤ c⁻¹ ^ 2 ∧ c⁻¹ ^ 2 ≤ 4 * R ^ 2

theorem initial_invariant {p : ℕ} (hp : 0 < p) {R : ℝ} (hR : 1 ≤ R) : Invariant p R 1 := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨by norm_num, ?_, ?_⟩
  · simpa [one_div] using div_le_self (show (0 : ℝ) ≤ 1 by norm_num) hp'
  · norm_num
    nlinarith

theorem upper_of_inverse_square {p : ℕ} (hp : 0 < p) {c : ℝ} (hc : 0 < c)
    (hl : (p : ℝ)⁻¹ ≤ c⁻¹ ^ 2) : c ≤ (p : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : c ^ 2 ≤ (p : ℝ) := (inv_le_inv₀ hp' (sq_pos_of_pos hc)).1 (by simpa [inv_pow] using hl)
  nlinarith

theorem invariant_interval {p : ℕ} (hp : 0 < p) {R c : ℝ} (hR : 1 ≤ R)
    (hc : Invariant p R c) : 0 < 1 / (2 * R) ∧ 1 / (2 * R) ≤ c ∧ c ≤ (p : ℝ) := by
  have hr : 0 < 2 * R := by linarith
  have hi : c⁻¹ ≤ 2 * R := by
    apply (sq_le_sq₀ (le_of_lt (inv_pos.mpr hc.1)) (le_of_lt hr)).1
    nlinarith [hc.2.2]
  have hm := mul_le_mul_of_nonneg_right hi (le_of_lt hc.1)
  simp only [inv_mul_cancel₀ (ne_of_gt hc.1)] at hm
  refine ⟨div_pos zero_lt_one hr, (div_le_iff₀ hr).2 ?_, upper_of_inverse_square hp hc.1 hc.2.1⟩
  simpa [mul_comm] using hm

theorem next_invariant {p r : ℕ} (hp : 0 < p) {eps : ℚ} (heps : 0 < eps)
    {R : ℝ} (hR : 1 ≤ R) (g : Groups.Group p r) (h : Fin p) (v : Vec p)
    (hv : Bounded R v) (hw : Bounded R (Groups.eval g v)) (hh : Groups.eval g v h = 1)
    {c : ℝ} (hc : Invariant p R c) :
    Invariant p R (nextScale eps (gain eps) g.A g.C g.D c v) := by
  have hcoef := gain_coefficients heps
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hev := energy_bound hp (by linarith) v hv
  have hew := energy_bound hp (by linarith) (Groups.eval g v) hw
  have ha := mul_le_mul hcoef.2.1 hev (energy_nonneg v) (show (0 : ℝ) ≤ 1 by norm_num)
  have hb := mul_le_mul hcoef.2.2 hc.2.2 (sq_nonneg c⁻¹) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hextra : 0 ≤ (eps : ℝ) / (gain eps : ℝ) ^ 2 * (energy v + (eps : ℝ) * c⁻¹ ^ 2) :=
    mul_nonneg hcoef.1 (add_nonneg (energy_nonneg v) (mul_nonneg (le_of_lt he) (sq_nonneg _)))
  refine ⟨nextScale_pos heps (gain_pos heps) _ _ _ hc.1 v, ?_, ?_⟩
  · rw [nextScale_inverse_square heps (gain_pos heps) g.A g.C g.D hc.1 v]
    exact le_trans (carrier_energy h _ hh) (le_add_of_nonneg_right hextra)
  · rw [nextScale_inverse_square heps (gain_pos heps) g.A g.C g.D hc.1 v]
    change energy (Groups.eval g v) + (eps : ℝ) / (gain eps : ℝ) ^ 2 *
      (energy v + (eps : ℝ) * c⁻¹ ^ 2) ≤ _
    calc
      _ = energy (Groups.eval g v) + ((eps : ℝ) / (gain eps : ℝ) ^ 2) * energy v +
          ((eps : ℝ) ^ 2 / (gain eps : ℝ) ^ 2) * c⁻¹ ^ 2 := by ring
      _ ≤ 4 * R ^ 2 := by nlinarith

theorem run_invariant {p r : ℕ} (hp : 0 < p) {eps : ℚ} (heps : 0 < eps)
    {R : ℝ} (hR : 1 ≤ R) (gs : List (Groups.Group p r)) (h : Fin p) (v : Vec p)
    (hprefix : ∀ n, Bounded R (Groups.run (gs.take n) v) ∧ Groups.run (gs.take n) v h = 1)
    {c : ℝ} (hc : Invariant p R c) : Invariant p R (Groups.runScale eps (gain eps) gs c v) := by
  induction gs generalizing v c with
  | nil => exact hc
  | cons g gs ih =>
    apply ih (Groups.eval g v)
    · intro n
      simpa [Groups.run] using hprefix (n + 1)
    · exact next_invariant hp heps hR g h v
        (by simpa [Groups.run] using (hprefix 0).1)
        (by simpa [Groups.run] using (hprefix 1).1)
        (by simpa [Groups.run] using (hprefix 1).2) hc

theorem first_scale_upper {p : ℕ} (hp : 0 < p) {eps : ℚ} (heps : 0 < eps)
    (h : Fin p) (v : Vec p) (hv : v h = 1) {c : ℝ} (hc : 0 < c) : scale eps c v ≤ (p : ℝ) := by
  apply upper_of_inverse_square hp (scale_pos heps hc v)
  rw [scale_inverse_square heps hc]
  have he : (0 : ℝ) ≤ eps := by exact_mod_cast (le_of_lt heps)
  exact le_trans (carrier_energy h v hv) (le_add_of_nonneg_right (mul_nonneg he (sq_nonneg _)))

/-- The actual residual entering the second full LN, not the FFN hidden layer. -/
theorem second_residual {p r : ℕ} (hp : 0 < p) {eps : ℚ} (heps : 0 < eps) (K : ℚ)
    (g : Groups.Group p r) {c : ℝ} (hc : 0 < c) (v : Vec p) :
    let y := layerNorm eps (c • pair v)
    y + ffn K g.A g.C g.D y = (scale eps c v * (K : ℝ)) • pair (Groups.eval g v) := by
  dsimp only
  rw [layerNorm_pair hp, ← pair_smul, residual_ffn_pair,
    source_smul g.A g.C g.D (le_of_lt (scale_pos heps hc v)), smul_smul, pair_smul]
  simp [Groups.eval, mul_comm]

theorem pair_coordinate_bound {p : ℕ} {R c : ℝ} (_hR : 0 ≤ R) (hc : 0 ≤ c)
    (v : Vec p) (hv : Bounded R v) (i : Fin p ⊕ Fin p) : |(c • pair v) i| ≤ c * R := by
  cases i <;> simp only [Pi.smul_apply, smul_eq_mul, pair_inl, pair_inr, abs_mul, abs_neg,
    abs_of_nonneg hc] <;> exact mul_le_mul_of_nonneg_left (hv _) hc

theorem full_residual_bounds {p r : ℕ} (hp : 0 < p) {eps : ℚ} (heps : 0 < eps)
    {R : ℝ} (hR : 1 ≤ R) (g : Groups.Group p r) (h : Fin p) (v : Vec p)
    (hv : Bounded R v) (hw : Bounded R (Groups.eval g v)) (hh : v h = 1)
    {c : ℝ} (hc : Invariant p R c) :
    (∑ i, ((c • pair v) i) ^ 2) ≤ (2 * p : ℝ) * ((p : ℝ) * R) ^ 2 ∧
    (let y := layerNorm eps (c • pair v)
      ∑ i, (y + ffn (gain eps) g.A g.C g.D y) i ^ 2) ≤
        (2 * p : ℝ) * ((p : ℝ) * (gain eps : ℝ) * R) ^ 2 := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hr0 : 0 ≤ R := by linarith
  have hk : (0 : ℝ) < gain eps := by exact_mod_cast gain_pos heps
  have hcup := upper_of_inverse_square hp hc.1 hc.2.1
  have hlu := first_scale_upper hp heps h v hh hc.1
  constructor
  · have hb : ∀ i, |(c • pair v) i| ≤ (p : ℝ) * R := fun i =>
      le_trans (pair_coordinate_bound hr0 (le_of_lt hc.1) v hv i) (mul_le_mul_of_nonneg_right hcup hr0)
    simpa [Fintype.card_sum, Fintype.card_fin, two_mul] using
      square_sum_bound (mul_nonneg hp0 hr0) (c • pair v) hb
  · dsimp only
    rw [second_residual hp heps (gain eps) g hc.1 v]
    have hl : 0 ≤ scale eps c v * (gain eps : ℝ) :=
      le_of_lt (mul_pos (scale_pos heps hc.1 v) hk)
    have hb : ∀ i, |((scale eps c v * (gain eps : ℝ)) • pair (Groups.eval g v)) i| ≤
        (p : ℝ) * (gain eps : ℝ) * R := fun i =>
      le_trans (pair_coordinate_bound hr0 hl _ hw i)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlu (le_of_lt hk)) hr0)
    simpa [Fintype.card_sum, Fintype.card_fin, two_mul] using
      square_sum_bound (mul_nonneg (mul_nonneg hp0 (le_of_lt hk)) hr0) _ hb

theorem lower_from_inverse_bound {c U : ℝ} (hc : 0 < c) (hU : 0 ≤ U)
    (hz : c⁻¹ ^ 2 ≤ U) : 1 / (1 + U) ≤ c := by
  have hi : c⁻¹ ≤ 1 + U := by
    apply (sq_le_sq₀ (le_of_lt (inv_pos.mpr hc)) (by linarith : 0 ≤ 1 + U)).1
    nlinarith [sq_nonneg U]
  have hm := mul_le_mul_of_nonneg_right hi (le_of_lt hc)
  simp only [inv_mul_cancel₀ (ne_of_gt hc)] at hm
  apply (div_le_iff₀ (by linarith : 0 < 1 + U)).2
  simpa [mul_comm] using hm

/-- The first LN also has a uniform positive common scale; no external repair
occurs between it and the FFN or second LN. -/
theorem first_scale_interval {p : ℕ} (hp : 0 < p) {eps : ℚ} (heps : 0 < eps)
    {R : ℝ} (hR : 1 ≤ R) (h : Fin p) (v : Vec p) (hv : Bounded R v) (hh : v h = 1)
    {c : ℝ} (hc : Invariant p R c) :
    0 < 1 / (1 + (1 + 4 * (eps : ℝ)) * R ^ 2) ∧
    1 / (1 + (1 + 4 * (eps : ℝ)) * R ^ 2) ≤ scale eps c v ∧
    scale eps c v ≤ (p : ℝ) := by
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hu : 0 ≤ (1 + 4 * (eps : ℝ)) * R ^ 2 := by positivity
  have hz : (scale eps c v)⁻¹ ^ 2 ≤ (1 + 4 * (eps : ℝ)) * R ^ 2 := by
    rw [scale_inverse_square heps hc.1]
    have hm := mul_le_mul_of_nonneg_left hc.2.2 (le_of_lt he)
    have hev := energy_bound hp (by linarith) v hv
    nlinarith
  exact ⟨div_pos zero_lt_one (by linarith),
    lower_from_inverse_bound (scale_pos heps hc.1 v) hu hz,
    first_scale_upper hp heps h v hh hc.1⟩

end Coconut.ScaleBounds
