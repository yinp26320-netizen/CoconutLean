import Coconut.BosProtocol
import Mathlib.Algebra.Order.Floor.Ring

/-! Quantitative bounds for the actual first NoPE reading block. Position n is
zero-based; all scales come from the two full normalizations already defined. -/
namespace Coconut.BosBounds

open scoped BigOperators
open BosRead BosProtocol

theorem fingerprint_nonneg (n : ℕ) : 0 ≤ fingerprint n := by
  cases n with
  | zero => rw [fingerprint_zero]
  | succ n => exact (fingerprint_pos (Nat.succ_pos n)).le

theorem fingerprint_fraction (n : ℕ) :
    fingerprint n = (Real.exp 1 - 1) * n / ((Real.exp 1 + n) * ((n : ℝ) + 1)) := by
  have he := Real.exp_pos (1 : ℝ)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold fingerprint
  field_simp
  ring

theorem fingerprint_lt_quarter (n : ℕ) : fingerprint n < 1 / 4 := by
  have he : Real.exp (1 : ℝ) < 11 / 4 := by
    have h := Real.exp_bound' (x := 1) (n := 5) (by norm_num) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have he0 := Real.exp_pos (1 : ℝ)
  cases n with
  | zero => norm_num [fingerprint_zero]
  | succ n =>
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    rw [fingerprint_fraction, div_lt_iff₀ (by positivity)]
    have hm := mul_pos (show (0 : ℝ) < 11 / 4 - Real.exp 1 by linarith)
      (show (0 : ℝ) < 3 * (n + 1 : ℕ) - 1 by linarith)
    nlinarith [sq_nonneg ((n + 1 : ℕ) - (13 / 8 : ℝ))]

noncomputable def profile {p : ℕ} (L : Layout p) (t : Token) (n : ℕ) : Vec p :=
  half L t + fingerprint n • unit (slot L 5)

theorem energy_three {p : ℕ} (a b c : Fin p) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : ℝ) :
    energy (unit a + unit b + f • unit c) = (2 + f ^ 2) / (p : ℝ) := by
  have term (i : Fin p) : (unit a i + unit b i + f * unit c i) ^ 2 =
      (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = c then f ^ 2 else 0) := by
    by_cases ha : i = a <;> by_cases hb : i = b <;> by_cases hc : i = c <;>
      simp_all [unit]
  simp only [energy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, term, Finset.sum_add_distrib]
  norm_num

theorem profile_energy {p : ℕ} (L : Layout p) (t : Token) (n : ℕ) :
    energy (profile L t n) = (2 + fingerprint n ^ 2) / (p : ℝ) := by
  unfold profile half
  apply energy_three
  all_goals cases t <;> norm_num [slot, tag, Fin.coe_ofNat_eq_mod]

theorem gain_inverse_square {p : ℕ} {eps K : ℚ} (heps : 0 < eps) (hK : 0 < K) (v : Vec p) :
    (gainScale eps K 1 v)⁻¹ ^ 2 = energy v + (eps : ℝ) / (K : ℝ) ^ 2 * (energy v + eps) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  unfold gainScale
  rw [scale_inverse_square heps (mul_pos (scale_pos heps (by norm_num) v) hk), mul_inv, mul_pow,
    scale_inverse_square heps (by norm_num)]
  norm_num
  ring

noncomputable def denominator (p : ℕ) (eps K : ℚ) (n : ℕ) : ℝ :=
  (((K : ℝ) ^ 2 + eps) / p) * (2 + fingerprint n ^ 2) + (eps : ℝ) ^ 2

noncomputable def kappa (p : ℕ) (eps K : ℚ) (n : ℕ) : ℝ :=
  (K : ℝ) / Real.sqrt (denominator p eps K n)

theorem denominator_pos {p : ℕ} {eps K : ℚ} (heps : 0 < eps) (n : ℕ) :
    0 < denominator p eps K n := by
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  unfold denominator
  positivity

theorem kappa_pos {p : ℕ} {eps K : ℚ} (heps : 0 < eps) (hK : 0 < K) (n : ℕ) :
    0 < kappa p eps K n := by
  exact div_pos (by exact_mod_cast hK) (Real.sqrt_pos.mpr (denominator_pos heps n))

theorem kappa_inverse_square {p : ℕ} {eps K : ℚ} (heps : 0 < eps) (hK : 0 < K) (n : ℕ) :
    (kappa p eps K n)⁻¹ ^ 2 = (2 + fingerprint n ^ 2) / p +
      (eps : ℝ) / (K : ℝ) ^ 2 * ((2 + fingerprint n ^ 2) / p + eps) := by
  have hk : (K : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hK)
  simp only [kappa, inv_div, div_pow, Real.sq_sqrt (denominator_pos heps n).le]
  unfold denominator
  field_simp
  ring

theorem gain_eq_kappa {p : ℕ} (L : Layout p) {eps K : ℚ} (heps : 0 < eps) (hK : 0 < K)
    (t : Token) (n : ℕ) : gainScale eps K 1 (profile L t n) = kappa p eps K n := by
  have h := gainScale_pos heps hK (by norm_num : (0 : ℝ) < 1) (profile L t n)
  have h' := kappa_pos (p := p) heps hK n
  apply inv_injective
  apply (sq_eq_sq₀ (inv_nonneg.mpr h.le) (inv_nonneg.mpr h'.le)).mp
  rw [gain_inverse_square heps hK, profile_energy, kappa_inverse_square heps hK]

/-- The paper's four inequalities after expanding 2*max. They concern the
fixed gain only, before any prompt length or runtime position is supplied. -/
def GainBudget (eps K : ℚ) : Prop :=
  0 < K ∧ 4 * eps * (9 + eps) ≤ K ^ 2 ∧ 8 * eps ≤ K ^ 2 ∧ 8 * eps ^ 2 ≤ K ^ 2 ∧ 2 ≤ K ^ 2

def chosenGain (eps : ℚ) : ℕ := ⌈4 * (eps + 1)⌉₊

theorem chosenGain_budget {eps : ℚ} (heps : 0 < eps) : GainBudget eps (chosenGain eps) := by
  have hg : 4 * (eps + 1) ≤ (chosenGain eps : ℚ) := Nat.le_ceil _
  have hp : (0 : ℚ) < chosenGain eps := by linarith
  have hs : (4 * (eps + 1)) ^ 2 ≤ (chosenGain eps : ℚ) ^ 2 :=
    (sq_le_sq₀ (by positivity) hp.le).mpr hg
  refine ⟨hp, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (3 * eps - 1)]

theorem profile_energy_interval {p : ℕ} (L : Layout p) (t : Token) (n : ℕ) :
    2 / (p : ℝ) ≤ energy (profile L t n) ∧ energy (profile L t n) ≤ 3 / 4 := by
  have hp : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by have := L.room; omega)
  have hn := fingerprint_nonneg n
  have hf := fingerprint_lt_quarter n
  rw [profile_energy]
  constructor
  · exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · rw [div_le_iff₀ (by linarith : (0 : ℝ) < p)]
    nlinarith [sq_nonneg (fingerprint n - 1 / 4)]

theorem kappa_inverse_lt_one {p : ℕ} (L : Layout p) {eps K : ℚ} (heps : 0 < eps)
    (hK : GainBudget eps K) (n : ℕ) : (kappa p eps K n)⁻¹ ^ 2 < 1 := by
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hk : (0 : ℝ) < K := by exact_mod_cast hK.1
  have hε : 8 * (eps : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast hK.2.2.1
  have hε2 : 8 * (eps : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by exact_mod_cast hK.2.2.2.1
  have ha : (eps : ℝ) / (K : ℝ) ^ 2 ≤ 1 / 8 := (div_le_iff₀ (sq_pos_of_pos hk)).mpr (by linarith)
  have hb : (eps : ℝ) ^ 2 / (K : ℝ) ^ 2 ≤ 1 / 8 := (div_le_iff₀ (sq_pos_of_pos hk)).mpr (by linarith)
  have hE := (profile_energy_interval L .bos n).2
  have hx := mul_le_mul ha hE (energy_nonneg (profile L .bos n)) (by norm_num : (0 : ℝ) ≤ 1 / 8)
  rw [← gain_eq_kappa L heps hK.1 .bos n, gain_inverse_square heps hK.1]
  calc
    _ = energy (profile L .bos n) + ((eps : ℝ) / (K : ℝ) ^ 2) * energy (profile L .bos n) +
        (eps : ℝ) ^ 2 / (K : ℝ) ^ 2 := by ring
    _ < 1 := by linarith

theorem kappa_interval {p : ℕ} (L : Layout p) {eps K : ℚ} (heps : 0 < eps)
    (hK : GainBudget eps K) (n : ℕ) : 1 < kappa p eps K n ∧ kappa p eps K n ≤ Real.sqrt ((p : ℝ) / 2) := by
  have hc := kappa_pos (p := p) heps hK.1 n
  have hi := kappa_inverse_lt_one L heps hK n
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := L.room; omega)
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hk : (0 : ℝ) < K := by exact_mod_cast hK.1
  have hl : 2 / (p : ℝ) ≤ (kappa p eps K n)⁻¹ ^ 2 := by
    rw [kappa_inverse_square heps hK.1]
    have hE := (profile_energy_interval L .bos n).1
    rw [profile_energy] at hE
    exact hE.trans (le_add_of_nonneg_right (by positivity))
  constructor
  · have hm : (kappa p eps K n)⁻¹ < 1 := by nlinarith [sq_nonneg ((kappa p eps K n)⁻¹ - 1)]
    exact (inv_lt_one₀ hc).mp hm
  · apply (Real.le_sqrt hc.le (by positivity)).mpr
    have hs := (inv_le_inv₀ (sq_pos_of_pos (inv_pos.mpr hc)) (by positivity : (0 : ℝ) < 2 / p)).mpr hl
    simpa [inv_pow, inv_div] using hs

noncomputable def positionKey (p : ℕ) (eps K : ℚ) (n : ℕ) : ℝ :=
  kappa p eps K n * fingerprint n / p

theorem positionKey_interval {p : ℕ} (L : Layout p) {eps K : ℚ} (heps : 0 < eps)
    (hK : GainBudget eps K) (n : ℕ) :
    0 ≤ positionKey p eps K n ∧ positionKey p eps K n ≤ 1 / (4 * Real.sqrt (p : ℝ)) ∧
      1 / (4 * Real.sqrt (p : ℝ)) ≤ 1 / 8 := by
  have hp : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by have := L.room; omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hs := Real.sqrt_pos.mpr hp0
  have hc := kappa_pos (p := p) heps hK.1 n
  have hc' := (kappa_interval L heps hK n).2
  have hcap : kappa p eps K n ≤ Real.sqrt (p : ℝ) := hc'.trans (Real.sqrt_le_sqrt (by linarith))
  have hm := mul_le_mul hcap (fingerprint_lt_quarter n).le (fingerprint_nonneg n) (Real.sqrt_nonneg _)
  refine ⟨div_nonneg (mul_nonneg hc.le (fingerprint_nonneg n)) hp0.le, ?_, ?_⟩
  · unfold positionKey
    calc
      _ ≤ (Real.sqrt (p : ℝ) * (1 / 4)) / p := div_le_div_of_nonneg_right hm hp0.le
      _ = 1 / (4 * Real.sqrt (p : ℝ)) := by
        have hh := Real.sq_sqrt hp0.le
        field_simp
        nlinarith
  · have hroot : 2 ≤ Real.sqrt (p : ℝ) := by
      exact (Real.le_sqrt (by norm_num) hp0.le).mpr (by nlinarith)
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)).mpr
    linarith

theorem prefill_exact_scale {p r n : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    (Prefill.prefill [parameters (r := r) L eps K heps] seed (fun j => embed L (tokens j))).hidden =
      kappa p eps K n • pair (profile L (tokens (Fin.last n)) n) := by
  rw [prefill_formula L eps K heps seed tokens ht]
  have hv : embed L (tokens (Fin.last n)) + fingerprint n • pair (unit (slot L 5)) =
      (1 : ℝ) • pair (profile L (tokens (Fin.last n)) n) := by
    funext i
    cases i <;> simp [profile, embed, pair, mul_neg, add_comm]
  rw [hv, computation_identity_pair (by have := L.room; omega) heps hK (by norm_num), gain_eq_kappa L heps hK]

end Coconut.BosBounds
