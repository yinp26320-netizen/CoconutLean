import Coconut.BosRead

/-! Exact finite inclusive softmax with one boosted zero-value source. Every
source, including the current one and zero-key generated entries, remains. -/
namespace Coconut.SoftmaxBoost

open scoped BigOperators

noncomputable def boosted {t : ℕ} (s : Fin (t + 1) → ℝ) (e : Fin (t + 1)) (d : ℝ) : Fin (t + 1) → ℝ :=
  fun j => s j + if j = e then d else 0

noncomputable def increment {t : ℕ} (s : Fin (t + 1) → ℝ) (e : Fin (t + 1)) (d : ℝ) : ℝ :=
  Real.exp (s e) * (Real.exp d - 1)

noncomputable def numerator {t : ℕ} (s v : Fin (t + 1) → ℝ) : ℝ := ∑ j, Real.exp (s j) * v j

noncomputable def readout {t : ℕ} (s v : Fin (t + 1) → ℝ) : ℝ := ∑ j, softmax s j * v j

noncomputable def gamma {t : ℕ} (s : Fin (t + 1) → ℝ) (e : Fin (t + 1)) (d : ℝ) : ℝ :=
  1 / partition s - 1 / (partition s + increment s e d)

theorem partition_boosted {t : ℕ} (s : Fin (t + 1) → ℝ) (e : Fin (t + 1)) (d : ℝ) :
    partition (boosted s e d) = partition s + increment s e d := by
  have h (j : Fin (t + 1)) : Real.exp (boosted s e d j) =
      Real.exp (s j) + if j = e then increment s e d else 0 := by
    by_cases hj : j = e
    · subst j
      simp [boosted, increment, Real.exp_add]
      ring
    · simp [boosted, hj]
  simp only [partition, h, Finset.sum_add_distrib]
  simp

theorem numerator_boosted {t : ℕ} (s v : Fin (t + 1) → ℝ) (e : Fin (t + 1)) (d : ℝ) (he : v e = 0) :
    numerator (boosted s e d) v = numerator s v := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = e
  · subst j
    simp [he]
  · simp [boosted, hj]

theorem readout_fraction {t : ℕ} (s v : Fin (t + 1) → ℝ) : readout s v = numerator s v / partition s := by
  simp only [readout, numerator, softmax, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem readout_boosted {t : ℕ} (s v : Fin (t + 1) → ℝ) (e : Fin (t + 1)) (d : ℝ) (he : v e = 0) :
    readout (boosted s e d) v = numerator s v / (partition s + increment s e d) := by
  rw [readout_fraction, numerator_boosted s v e d he, partition_boosted]

theorem readout_difference {t : ℕ} (s v : Fin (t + 1) → ℝ) (e : Fin (t + 1)) (d : ℝ) (he : v e = 0) :
    readout s v - readout (boosted s e d) v = gamma s e d * numerator s v := by
  rw [readout_fraction, readout_boosted s v e d he]
  unfold gamma
  ring

theorem increment_pos {t : ℕ} (s : Fin (t + 1) → ℝ) (e : Fin (t + 1)) {d : ℝ} (hd : 0 < d) :
    0 < increment s e d := mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hd))

theorem gamma_fraction {t : ℕ} (s : Fin (t + 1) → ℝ) (e : Fin (t + 1)) (d : ℝ) :
    gamma s e d = increment s e d / (partition s * (partition s + increment s e d)) := by
  have h0 := ne_of_gt (partition_pos s)
  have h1 : partition s + increment s e d ≠ 0 := by
    rw [← partition_boosted]
    exact ne_of_gt (partition_pos _)
  unfold gamma
  field_simp
  ring

theorem gamma_pos {t : ℕ} (s : Fin (t + 1) → ℝ) (e : Fin (t + 1)) {d : ℝ} (hd : 0 < d) :
    0 < gamma s e d := by
  rw [gamma_fraction]
  exact div_pos (increment_pos s e hd) (mul_pos (partition_pos s) (by rw [← partition_boosted]; exact partition_pos _))

theorem gamma_zero {t : ℕ} (s : Fin (t + 1) → ℝ) (e : Fin (t + 1)) : gamma s e 0 = 0 := by
  simp [gamma, increment]

theorem ratio_cancel {t : ℕ} (s u v : Fin (t + 1) → ℝ) (e : Fin (t + 1)) {d : ℝ} (hd : 0 < d)
    (hu : u e = 0) (hv : v e = 0) (_hn : numerator s v ≠ 0) :
    (readout s u - readout (boosted s e d) u) / (readout s v - readout (boosted s e d) v) =
      numerator s u / numerator s v := by
  rw [readout_difference s u e d hu, readout_difference s v e d hv]
  exact mul_div_mul_left _ _ (ne_of_gt (gamma_pos s e hd))

/-- Append one source with score zero. Its value may vanish, but its denominator
contribution is still exp(0)=1. This includes an appended current source. -/
theorem append_zero_partition {t : ℕ} (s : Fin (t + 1) → ℝ) :
    partition (Fin.lastCases 0 s) = partition s + 1 := by
  simp [partition, Fin.sum_univ_castSucc]

theorem append_zero_numerator {t : ℕ} (s v : Fin (t + 1) → ℝ) :
    numerator (Fin.lastCases 0 s) (Fin.lastCases 0 v) = numerator s v := by
  simp [numerator, Fin.sum_univ_castSucc]

end Coconut.SoftmaxBoost
