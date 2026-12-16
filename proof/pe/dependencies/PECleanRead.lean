import PairedScale
import PldrLlmMathFoundations.Softmax

/-! Appendix B.4, p.52 (Dec 1, 136 pp.): local clean-PE comparison.
The input values and all logits are those of a single arbitrary frozen
history plus the current birth. This is not the J evaluator. -/
namespace CoconutDecember.PECleanRead
open scoped BigOperators
open PldrLlm

/-- Index n is the current position; every prior index is visible as well. -/
noncomputable def readChannel {n : ℕ} (scores values : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j, softmax scores j * values j

theorem readChannel_mem {n : ℕ} (scores values : Fin (n + 1) → ℝ)
    (hv : ∀ j, values j ∈ Set.Icc (0 : ℝ) 1) :
    readChannel scores values ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (softmax_pos scores j).le (hv j).1
  · exact softmax_avg_le scores values fun j => (hv j).2

theorem twoChannels_energy {n : ℕ}
    (scores valN valB : Fin (n + 1) → ℝ)
    (hN : ∀ j, valN j ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ j, valB j ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ readChannel scores valN ^ 2 + readChannel scores valB ^ 2 ∧
    readChannel scores valN ^ 2 + readChannel scores valB ^ 2 ≤ 2 := by
  obtain ⟨ha, hb⟩ := readChannel_mem scores valN hN
  obtain ⟨hc, hd⟩ := readChannel_mem scores valB hB
  have hNA := mul_nonneg ha (sub_nonneg.mpr hb)
  have hBA := mul_nonneg hc (sub_nonneg.mpr hd)
  exact ⟨by positivity, by nlinarith⟩

/-- The value projection's half-difference cancels the shared offset
independently of the positional rule's magnitude. -/
theorem halfDiff_commonShift (a b shift : ℝ) :
    ((a + shift) - (b + shift)) / 2 = (a - b) / 2 := by ring

/-- Used before the first LN in (B.27), on the clean row. -/
theorem moment_add_disjoint {p : ℕ} (s obs : Fin p → ℝ) (k : ℝ)
    (hdisj : ∀ j, s j * obs j = 0) :
    halfMoment (fun j => k * s j + obs j) =
      k ^ 2 * halfMoment s + halfMoment obs := by
  unfold halfMoment
  have h (j : Fin p) : (k * s j + obs j)^2 = k^2 * (s j)^2 + (obs j)^2 := by
    calc (k * s j + obs j)^2 =
         k^2 * (s j)^2 + (obs j)^2 + 2*k*(s j * obs j) := by ring
      _ = _ := by rw [hdisj]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]


/-- Scale formula (B.27). Write the dirty first-LN residual as κP(v)
with v = s + obs/κ. Here obs has disjoint support from s. The clean
read-block FFN's contract is to delete obs and preserve s. -/
theorem readScale_B27 {p : ℕ} [NeZero p] (s obs : Fin p → ℝ)
    (eps K k : ℝ) (he : 0 < eps) (hK : 0 < K) (hk : 0 < k)
    (hdisj : ∀ j, s j * obs j = 0) :
    let v := fun j => s j + k⁻¹ * obs j
    let k₁ := scale eps K k (halfMoment v)
    let k₂ := scale eps 1 k₁ (halfMoment s)
    k₂⁻¹ ^ 2 = halfMoment s + (eps / K^2) *
        (halfMoment s + (halfMoment obs + eps) * (k⁻¹)^2) := by
  let v := fun j => s j + k⁻¹ * obs j
  have hd : ∀ j, s j * (k⁻¹ * obs j) = 0 := by
    intro j
    rw [mul_left_comm, hdisj, mul_zero]
  have hm : halfMoment v = halfMoment s + k⁻¹ ^ 2 * halfMoment obs := by
    change halfMoment (fun j => s j + k⁻¹ * obs j) = _
    have h := moment_add_disjoint s (fun j => k⁻¹ * obs j) 1 hd
    simp only [one_mul, one_pow] at h
    rw [h]
    unfold halfMoment
    simp only [mul_pow, ← Finset.mul_sum, mul_div_assoc]
  change (scale eps 1 (scale eps K k (halfMoment v))
    (halfMoment s))⁻¹ ^ 2 = _
  rw [doublePostLN_A5 v s eps K k he hK hk, hm]
  ring


/-- B.18, the EOS-only gate in the half-vector map (B.19). -/
def eosGate (x e : ℝ) : ℝ := max 0 x - max 0 (x - e)

theorem eosGate_disabled (x : ℝ) : eosGate x 0 = 0 := by
  simp [eosGate]

theorem eosGate_pass (x e : ℝ) (hx : 0 ≤ x) (hle : x ≤ e) :
    eosGate x e = x := by
  simp [eosGate, max_eq_right hx, max_eq_left (sub_nonpos.mpr hle)]

/-- B.15 and B.18: a common positive scale does not change the ratio
encoding the EOS right stack. The quotient is a proof observation. -/
theorem eosStack_ratio (uN uB m l : ℝ)
    (hN : uN ∈ Set.Icc (0 : ℝ) 1) (hB : 0 < uB) (hB1 : uB ≤ 1)
    (hl : 0 < l) :
    0 < eosGate (l*uB) l ∧
      (m * eosGate (l*uN) l) / eosGate (l*uB) l = (m*uN) / uB := by
  have hNu : l * uN ≤ l := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hN.2 hl.le)
  have hBu : l * uB ≤ l := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hB1 hl.le)
  rw [eosGate_pass _ _ (mul_nonneg hl.le hN.1) hNu,
      eosGate_pass _ _ (mul_nonneg hl.le hB.le) hBu]
  refine ⟨mul_pos hl hB, ?_⟩
  calc (m*(l*uN)) / (l*uB) = (l*(m*uN)) / (l*uB) := by ring
    _ = (m*uN) / uB := mul_div_mul_left _ _ (ne_of_gt hl)

#print axioms eosGate_disabled
#print axioms eosGate_pass
#print axioms eosStack_ratio

#print axioms readScale_B27

#print axioms readChannel_mem
#print axioms twoChannels_energy
#print axioms halfDiff_commonShift
#print axioms moment_add_disjoint
end CoconutDecember.PECleanRead

