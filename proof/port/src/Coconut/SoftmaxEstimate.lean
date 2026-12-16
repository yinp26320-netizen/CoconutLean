import Coconut.SoftmaxBoost

/-! Quantitative finite softmax estimates. The uniform denominator counts
all sources, including the current source and zero-valued cached births. -/
namespace Coconut.SoftmaxEstimate

open scoped BigOperators
open SoftmaxBoost

theorem readout_interval {t : ℕ} (s v : Fin (t+1) → ℝ) {M : ℝ}
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ M) : 0 ≤ readout s v ∧ readout s v ≤ M := by
  have hw (j : Fin (t+1)) : 0 ≤ softmax s j := (softmax_pos s j).le
  constructor
  · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (hv j).1)
  · calc
      _ ≤ ∑ j, softmax s j * M := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hv j).2 (hw j))
      _ = M := by rw [← Finset.sum_mul,softmax_sum,one_mul]

theorem difference_interval {t : ℕ} (s v : Fin (t+1) → ℝ) (e : Fin (t+1))
    {d M : ℝ} (hd : 0 < d) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ M) (he : v e = 0) :
    0 ≤ gamma s e d * numerator s v ∧ gamma s e d * numerator s v ≤ M := by
  have hn : 0 ≤ numerator s v := Finset.sum_nonneg (fun j _ => mul_nonneg (Real.exp_pos _).le (hv j).1)
  refine ⟨mul_nonneg (gamma_pos s e hd).le hn,?_⟩
  rw [← readout_difference s v e d he]
  have h0 := readout_interval s v hv
  have h1 := readout_interval (boosted s e d) v hv
  linarith

theorem uniform_partition (t : ℕ) : partition (fun _ : Fin (t+1) => (0 : ℝ)) = (t : ℝ)+1 := by
  simp [partition]

theorem uniform_gain_lower {t : ℕ} (e : Fin (t+1)) {d delta : ℝ}
    (hdelta : 0 ≤ delta ∧ delta ≤ 1) (hd : delta ≤ d) :
    delta / (2*((t : ℝ)+1)^2) ≤ gamma (fun _ => 0) e d := by
  let I : ℝ := (t : ℝ)+1
  have hI : 1 ≤ I := by dsimp [I]; linarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t]
  have hI0 : 0 < I := by linarith
  have hD : delta ≤ Real.exp d - 1 := by linarith [Real.add_one_le_exp d]
  have hp : 0 < I + delta := by linarith [hdelta.1]
  have hm := one_div_le_one_div_of_le hp (show I+delta ≤ I+(Real.exp d-1) by linarith)
  have he : 1/I - 1/(I+delta) = delta/(I*(I+delta)) := by field_simp; ring
  have hb : delta/(2*I^2) ≤ delta/(I*(I+delta)) := by
    apply div_le_div_of_nonneg_left hdelta.1 (mul_pos hI0 hp)
    nlinarith [hdelta.2]
  change delta/(2*I^2) ≤ _
  calc
    _ ≤ delta/(I*(I+delta)) := hb
    _ = 1/I - 1/(I+delta) := he.symm
    _ ≤ 1/I - 1/(I+(Real.exp d-1)) := by linarith
    _ = _ := by simp [gamma,increment,uniform_partition,I]

theorem uniform_anchor_lower {t : ℕ} (e : Fin (t+1)) {p d V : ℝ}
    (hp : 1 ≤ p) (hd : 1/(2*p) ≤ d) (hV : 1/p ≤ V) :
    1/(4*p^2*((t : ℝ)+1)^2) ≤ gamma (fun _ => 0) e d * V := by
  have hp0 : 0 < p := by linarith
  have hi : 0 < (t : ℝ)+1 := by positivity
  have hdelta : 0 ≤ 1/(2*p) ∧ 1/(2*p) ≤ 1 := by
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]; linarith
  have hg := uniform_gain_lower e hdelta hd
  have hg0 : 0 ≤ gamma (fun _ => 0) e d := (by positivity : 0 ≤ (1/(2*p))/(2*((t : ℝ)+1)^2)).trans hg
  calc
    _ = ((1/(2*p))/(2*((t : ℝ)+1)^2))*(1/p) := by field_simp; ring
    _ ≤ gamma (fun _ => 0) e d * V := mul_le_mul hg hV (by positivity) hg0

end Coconut.SoftmaxEstimate
