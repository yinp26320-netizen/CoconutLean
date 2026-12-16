import Coconut.ExponentialMomentNodes

/-! # Reference moment weights

Lemma C.3 (139-page draft, p. 60) normalizes the raw input-bit value by
the BOS value. F.1 uses the resulting lower bound for the ideal coefficients.
-/

namespace Coconut.ReferenceMomentWeights

open scoped BigOperators

/-- The reference normalization uses position zero for BOS. -/
noncomputable def rawWeight (p : ℕ) (eps K : ℚ) (i : ℕ) : ℝ :=
  BosBounds.kappa p eps K i / (2 * BosBounds.kappa p eps K 0)

/-- The input positions are 1 through n in the zero-based prefill table. -/
noncomputable def momentWeights (p : ℕ) (eps K : ℚ) (n : ℕ) (j : Fin n) : ℝ :=
  rawWeight p eps K (j.val + 1)

private theorem denominator_bounds {p : ℕ} {eps K : ℚ} (heps : 0 < eps) (i : ℕ) :
    BosBounds.denominator p eps K 0 ≤ BosBounds.denominator p eps K i ∧
    32 * BosBounds.denominator p eps K i ≤ 33 * BosBounds.denominator p eps K 0 := by
  let A := ((K : ℝ)^2 + (eps : ℝ)) / (p : ℝ)
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hf := BosBounds.fingerprint_nonneg i
  have hsq : (BosRead.fingerprint i)^2 ≤ (1/4 : ℝ)^2 :=
    pow_le_pow_left₀ hf (BosBounds.fingerprint_lt_quarter i).le 2
  have hprod := mul_le_mul_of_nonneg_left hsq hA
  unfold BosBounds.denominator
  rw [BosRead.fingerprint_zero]
  change A * (2 + 0^2) + (eps : ℝ)^2 ≤ A * (2 + (BosRead.fingerprint i)^2) + (eps : ℝ)^2 ∧
    32 * (A * (2 + (BosRead.fingerprint i)^2) + (eps : ℝ)^2) ≤
      33 * (A * (2 + 0^2) + (eps : ℝ)^2)
  constructor
  · nlinarith only [mul_nonneg hA (sq_nonneg (BosRead.fingerprint i))]
  · nlinarith only [hprod, sq_nonneg (eps : ℝ)]

/-- The exact reference bound through the varying first-block scales. -/
theorem rawWeight_sqrt_interval {p : ℕ} {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K) (i : ℕ) :
    Real.sqrt (32/33 : ℝ) / 2 ≤ rawWeight p eps K i ∧
    rawWeight p eps K i ≤ 1/2 := by
  let D₀ := BosBounds.denominator p eps K 0
  let Dᵢ := BosBounds.denominator p eps K i
  have h0 : 0 < D₀ := BosBounds.denominator_pos heps 0
  have hi : 0 < Dᵢ := BosBounds.denominator_pos heps i
  have hg : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨hlo, hhi⟩ := denominator_bounds (p := p) (K := K) heps i
  have hratio_lower : (32/33 : ℝ) ≤ D₀/Dᵢ := by
    apply (le_div_iff₀ hi).mpr
    linarith only [hhi]
  have hratio_upper : D₀/Dᵢ ≤ 1 := (div_le_one hi).mpr hlo
  have hratio_eq : rawWeight p eps K i = Real.sqrt (D₀/Dᵢ)/2 := by
    unfold rawWeight BosBounds.kappa
    change ((K : ℝ) / Real.sqrt Dᵢ)/(2*((K : ℝ)/Real.sqrt D₀)) = _
    rw [Real.sqrt_div h0.le]
    field_simp [(Real.sqrt_pos.2 h0).ne', (Real.sqrt_pos.2 hi).ne', hg.ne']
  rw [hratio_eq]
  refine ⟨div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hratio_lower) (by norm_num), ?_⟩
  simpa only [Real.sqrt_one] using
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hratio_upper) (by norm_num : (0 : ℝ) ≤ 2)

theorem weight_interval {p n : ℕ} {eps K : ℚ} (heps : 0 < eps) (hK : 0 < K)
    (j : Fin n) : momentWeights p eps K n j ∈ Set.Icc (1/3 : ℝ) (1/2) := by
  have hbase : (2/3 : ℝ) ≤ Real.sqrt (32/33 : ℝ) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  obtain ⟨hlo, hhi⟩ := rawWeight_sqrt_interval (p := p) heps hK (j.val + 1)
  exact ⟨by unfold momentWeights; linarith only [hbase, hlo], hhi⟩

/-- Prefix ending at a selected raw input position. Each value is read at its
actual second-block birth, following first-block reference prefill. -/
theorem prefill_value_ratio {p r n : ℕ} (L : EosRead.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (j : Fin n) (bit : Bool)
    (tokens : Fin ((j.val + 1) + 1) → BosProtocol.Token)
    (hBOS : ∀ i, tokens i = .bos ↔ i.val = 0)
    (hbit : tokens (Fin.last (j.val + 1)) = (if bit then .bit1 else .bit0))
    (enhanced : Bool) :
    let inputRow := (Prefill.prefill [BosRead.parameters (r := r) L.base eps K heps] seed
      (fun i => BosProtocol.embed L.base (tokens i))).hidden
    let bosRow := (Prefill.prefill [BosRead.parameters (r := r) L.base eps K heps] seed
      (fun _ : Fin 1 => BosProtocol.embed L.base .bos)).hidden
    0 < (bornKV (EosRead.head L enhanced) bosRow).value (EosRead.slot L 1) ∧
    ((bornKV (EosRead.head L enhanced) inputRow).value (EosRead.slot L 0) /
        (bornKV (EosRead.head L enhanced) bosRow).value (EosRead.slot L 1) =
      if bit then momentWeights p eps K n j else 0) := by
  have hbos : ∀ i : Fin (0 + 1), (fun _ : Fin (0 + 1) => BosProtocol.Token.bos) i = .bos ↔
    i.val = 0 := fun i => by simp
  have hden := (EosSources.prefill_birth (r := r) L eps K heps hK seed
    (fun _ : Fin (0 + 1) => BosProtocol.Token.bos) hbos enhanced).2
  have hnum := (EosSources.prefill_birth (r := r) L eps K heps hK seed tokens hBOS enhanced).2
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := L.room; omega)
  have hκ : 0 < BosBounds.kappa p eps K 0 := BosBounds.kappa_pos heps hK 0
  dsimp only
  rw [hnum, hden, EosRead.channel_zero, EosRead.channel_one, hbit]
  refine ⟨by simpa using div_pos hκ hp, ?_⟩
  cases bit with
  | false => simp
  | true =>
    simp [momentWeights, rawWeight]
    field_simp [hp.ne', hκ.ne']

/-- The resulting F.1 coefficient bound uses exactly the real nodes and weights
of the reference prompt. -/
theorem codeCoeff_mass_le {p n : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) :
    (∑ r ∈ Finset.range n,
      |MomentReconstruction.codeCoeff (ExponentialMomentNodes.momentNodes p eps K n)
        (momentWeights p eps K n) r|) ≤ (DecodePrecisionSchedule.coefficientBound p n : ℝ) :=
  ExponentialMomentNodes.codeCoeff_mass_le L heps hK _ (fun i => (weight_interval heps hK.1 i).1)

end Coconut.ReferenceMomentWeights
