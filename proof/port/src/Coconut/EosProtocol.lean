import Coconut.EosRead
import Coconut.SoftmaxBoost

/-! Section 5.2 exact reading formula with explicit physical source conditions.
This connects actual projections and inclusive cached execution; no initialization
or raw-clearing transition is assumed to have been implemented. -/
namespace Coconut.EosProtocol

open scoped BigOperators
open EosRead

noncomputable def baseScores {p : ℕ} (L : Layout p) (x : AttentionPrefix.Stream p) (n : ℕ) : Fin (n + 1) → ℝ :=
  fun j => x n (pos L 8) * (x j.val (pos L 5) / p)

noncomputable def valueA {p : ℕ} (L : Layout p) (x : AttentionPrefix.Stream p) (n : ℕ) : Fin (n + 1) → ℝ :=
  fun j => x j.val (pos L 3) / (2 * p)

noncomputable def valueB {p : ℕ} (L : Layout p) (x : AttentionPrefix.Stream p) (n : ℕ) : Fin (n + 1) → ℝ :=
  fun j => x j.val (pos L 1) / p

noncomputable def boost {p : ℕ} (L : Layout p) (x : AttentionPrefix.Stream p) (n : ℕ) (e : Fin (n + 1)) : ℝ :=
  x n (pos L 9) * (x e.val (pos L 4) / p)

/-- Only EOS has a nonzero EOS-marker coordinate. This is a statement about
actual layer-input vectors, not reconstructed or rescaled logical registers. -/
def UniqueEOS {p : ℕ} (L : Layout p) (x : AttentionPrefix.Stream p) (n : ℕ) (e : Fin (n + 1)) : Prop :=
  ∀ j : Fin (n + 1), x j.val (pos L 4) = if j = e then x e.val (pos L 4) else 0

theorem full_head {p : ℕ} (L : Layout p) (h : Bool) (x : AttentionPrefix.Stream p) (n : ℕ) :
    AttentionPrefix.full (head L h) x n = channels L
      (SoftmaxBoost.readout (fun j : Fin (n + 1) => baseScores L x n j +
        if h then x n (pos L 9) * (x j.val (pos L 4) / p) else 0) (valueA L x n))
      (SoftmaxBoost.readout (fun j : Fin (n + 1) => baseScores L x n j +
        if h then x n (pos L 9) * (x j.val (pos L 4) / p) else 0) (valueB L x n)) := by
  funext i
  simp only [AttentionPrefix.full, AttentionPrefix.bornPrefix, born_value, score_born]
  by_cases h0 : i = slot L 0 <;> by_cases h1 : i = slot L 1 <;>
    simp [channels, h0, h1, (axes_ne L).symm, SoftmaxBoost.readout, baseScores, valueA, valueB]

theorem enhanced_scores {p : ℕ} (L : Layout p) (x : AttentionPrefix.Stream p) (n : ℕ) (e : Fin (n + 1))
    (hu : UniqueEOS L x n e) :
    (fun j : Fin (n + 1) => baseScores L x n j + x n (pos L 9) * (x j.val (pos L 4) / p)) =
      SoftmaxBoost.boosted (baseScores L x n) e (boost L x n e) := by
  funext j
  rw [hu j]
  by_cases hj : j = e <;> simp [SoftmaxBoost.boosted, boost, hj]

theorem head_formulas {p : ℕ} (L : Layout p) (x : AttentionPrefix.Stream p) (n : ℕ) (e : Fin (n + 1))
    (hu : UniqueEOS L x n e) (heA : x e.val (pos L 3) = 0) (heB : x e.val (pos L 1) = 0) :
    AttentionPrefix.full (head L false) x n = channels L
      (SoftmaxBoost.numerator (baseScores L x n) (valueA L x n) / partition (baseScores L x n))
      (SoftmaxBoost.numerator (baseScores L x n) (valueB L x n) / partition (baseScores L x n)) ∧
    AttentionPrefix.full (head L true) x n = channels L
      (SoftmaxBoost.numerator (baseScores L x n) (valueA L x n) /
        (partition (baseScores L x n) + SoftmaxBoost.increment (baseScores L x n) e (boost L x n e)))
      (SoftmaxBoost.numerator (baseScores L x n) (valueB L x n) /
        (partition (baseScores L x n) + SoftmaxBoost.increment (baseScores L x n) e (boost L x n e))) := by
  have ha : valueA L x n e = 0 := by simp [valueA, heA]
  have hb : valueB L x n e = 0 := by simp [valueB, heB]
  constructor
  · simp only [full_head, Bool.false_eq_true, ite_false, add_zero, SoftmaxBoost.readout_fraction]
  · simp only [full_head, ite_true, enhanced_scores L x n e hu,
      SoftmaxBoost.readout_boosted _ _ e _ ha, SoftmaxBoost.readout_boosted _ _ e _ hb]

noncomputable def observationA {p : ℕ} (L : Layout p) (x : AttentionPrefix.Stream p) (n : ℕ) (e : Fin (n + 1)) : ℝ :=
  SoftmaxBoost.gamma (baseScores L x n) e (boost L x n e) * SoftmaxBoost.numerator (baseScores L x n) (valueA L x n)

noncomputable def observationB {p : ℕ} (L : Layout p) (x : AttentionPrefix.Stream p) (n : ℕ) (e : Fin (n + 1)) : ℝ :=
  SoftmaxBoost.gamma (baseScores L x n) e (boost L x n e) * SoftmaxBoost.numerator (baseScores L x n) (valueB L x n)

noncomputable def observationVector {p : ℕ} (L : Layout p) (x : AttentionPrefix.Stream p) (n : ℕ) (e : Fin (n + 1)) : Vec p :=
  observationA L x n e • BosRead.unit (slot L 15) + observationB L x n e • BosRead.unit (slot L 16)

theorem observations_formula {p r : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ)
    (x : AttentionPrefix.Stream p) (n : ℕ) (e : Fin (n + 1))
    (hu : UniqueEOS L x n e) (heA : x e.val (pos L 3) = 0) (heB : x e.val (pos L 1) = 0) :
    observations L (fun a => AttentionPrefix.full ((parameters L eps K heps A C D).heads a) x n) =
      observationVector L x n e := by
  obtain ⟨h0, h1⟩ := head_formulas L x n e hu heA heB
  simp only [observations, parameters, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    h0, h1, channel_zero, channel_one, observationVector, observationA, observationB, SoftmaxBoost.gamma]
  congr 1 <;> congr 1 <;> ring

theorem full_block_formula {p r : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ)
    (x : AttentionPrefix.Stream p) (n : ℕ) (e : Fin (n + 1))
    (hu : UniqueEOS L x n e) (heA : x e.val (pos L 3) = 0) (heB : x e.val (pos L 1) = 0) :
    AttentionBlock.full (parameters L eps K heps A C D) x n =
      computationBlock eps K A C D (x n + pair (observationVector L x n e)) := by
  unfold AttentionBlock.full
  rw [finish_eq, observations_formula L eps K heps A C D x n e hu heA heB]

/-- The cache contains precisely the frozen births at positions <n. The
standard step appends position n before performing this inclusive read. -/
theorem cached_block_formula {p r : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ)
    (x : AttentionPrefix.Stream p) (n : ℕ) (e : Fin (n + 1))
    (hu : UniqueEOS L x n e) (heA : x e.val (pos L 3) = 0) (heB : x e.val (pos L 1) = 0) :
    AttentionBlock.step (parameters L eps K heps A C D)
      (AttentionBlock.history (parameters L eps K heps A C D) x n) (x n) =
      (computationBlock eps K A C D (x n + pair (observationVector L x n e)),
        AttentionBlock.history (parameters L eps K heps A C D) x (n + 1)) := by
  rw [AttentionBlock.step_history, full_block_formula L eps K heps A C D x n e hu heA heB]

theorem cached_paired {p r : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ)
    (x : AttentionPrefix.Stream p) (n : ℕ) (e : Fin (n + 1)) (v : Vec p) (hx : x n = pair v)
    (hu : UniqueEOS L x n e) (heA : x e.val (pos L 3) = 0) (heB : x e.val (pos L 1) = 0) :
    let w := v + observationVector L x n e
    (AttentionBlock.step (parameters L eps K heps A C D)
      (AttentionBlock.history (parameters L eps K heps A C D) x n) (x n)).1 =
        nextScale eps K A C D 1 w • pair (source A C D w) := by
  rw [cached_block_formula L eps K heps A C D x n e hu heA heB, hx]
  have hp : pair v + pair (observationVector L x n e) = (1 : ℝ) • pair (v + observationVector L x n e) := by
    funext i
    cases i <;> simp [pair, add_comm]
  rw [hp, computationBlock_pair (by have := L.room; omega) heps hK A C D (by norm_num)]

theorem positive_boost {p : ℕ} (L : Layout p) (x : AttentionPrefix.Stream p) (n : ℕ) (e : Fin (n + 1))
    (hc : 0 < x n (pos L 9)) (he : 0 < x e.val (pos L 4)) : 0 < boost L x n e := by
  exact mul_pos hc (div_pos he (by exact_mod_cast (show 0 < p by have := L.room; omega)))

/-- Unique BOS value and zero BOS key give the exact anchor numerator, even
when arbitrarily many generated entries remain in the prefix. -/
theorem anchor_numerator {p : ℕ} (L : Layout p) (x : AttentionPrefix.Stream p) (n : ℕ) (b : Fin (n + 1))
    (hb : ∀ j : Fin (n + 1), x j.val (pos L 1) = if j = b then x b.val (pos L 1) else 0)
    (hk : x b.val (pos L 5) = 0) :
    SoftmaxBoost.numerator (baseScores L x n) (valueB L x n) = x b.val (pos L 1) / p := by
  have h (j : Fin (n + 1)) : Real.exp (baseScores L x n j) * valueB L x n j =
      if j = b then x b.val (pos L 1) / p else 0 := by
    by_cases hj : j = b
    · subst j
      simp [baseScores, valueB, hk]
    · simp [valueB, hb j, hj]
  simp only [SoftmaxBoost.numerator, h]
  simp

theorem anchor_positive {p : ℕ} (L : Layout p) (x : AttentionPrefix.Stream p) (n : ℕ) (e b : Fin (n + 1))
    (hc : 0 < x n (pos L 9)) (he : 0 < x e.val (pos L 4))
    (hb : ∀ j : Fin (n + 1), x j.val (pos L 1) = if j = b then x b.val (pos L 1) else 0)
    (hk : x b.val (pos L 5) = 0) (hv : 0 < x b.val (pos L 1)) :
    0 < observationB L x n e := by
  unfold observationB
  rw [anchor_numerator L x n b hb hk]
  exact mul_pos (SoftmaxBoost.gamma_pos _ _ (positive_boost L x n e hc he))
    (div_pos hv (by exact_mod_cast (show 0 < p by have := L.room; omega)))

/-- A mathematical cancellation identity. It does not add a division layer,
decoder or feedback operation to the model. -/
theorem observations_ratio {p : ℕ} (L : Layout p) (x : AttentionPrefix.Stream p) (n : ℕ) (e : Fin (n + 1))
    (hc : 0 < x n (pos L 9)) (he : 0 < x e.val (pos L 4)) :
    observationA L x n e / observationB L x n e =
      SoftmaxBoost.numerator (baseScores L x n) (valueA L x n) /
        SoftmaxBoost.numerator (baseScores L x n) (valueB L x n) := by
  exact mul_div_mul_left _ _ (ne_of_gt (SoftmaxBoost.gamma_pos _ _ (positive_boost L x n e hc he)))

end Coconut.EosProtocol
