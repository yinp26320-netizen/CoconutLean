import Coconut.Prefill
import Coconut.DyadicSqrtEnclosure
import Mathlib.Data.Rat.Floor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp

/-! Theorem 7, NoPE time to first acceptance (145-page manuscript, §6.3).

The proof uses the coordinate maximum norm and a finite-difference estimate
for softmax. It propagates the weighted causal bound of (6.1) directly on
the two stored executions, absorbing each local error at its birth row.
This avoids a separate reference-run comparison. All constants are fixed
before the choice of suffix. See `first_lower` for the local error contract and
`evaluated_first_lower` for the sequential execution with J.1 storage.

For actual rational operands see `Reached.first_lower` and
`Reached.Allocation.block`. These use the J.2–J.5 computation graph
and do not require an evaluator on arbitrary real operands. -/
namespace Coconut.T7FirstLower

/-- The empty word is negative. -/
def FIRST (w : List Bool) : Prop := w.head? = some true

/-- `some H` includes the observation at H(n). The lower bound allows any
length-dependent deadline, hence in particular every polynomial deadline. -/
def Observed (deadline : Option (ℕ → ℕ)) (n s : ℕ) : Prop :=
  match deadline with
  | none => True
  | some H => s ≤ H n

/-- A fixed coordinate of the stored final hidden vector, indexed from EOS. -/
abbrev Readout := List Bool → ℕ → ℝ

def FirstHit (read : Readout) (deadline : Option (ℕ → ℕ)) (high : ℝ)
    (w : List Bool) (s : ℕ) : Prop :=
  Observed deadline w.length s ∧ high ≤ read w s ∧
    ∀ t < s, read w t < high

structure RecognizesFIRST (read : Readout) (deadline : Option (ℕ → ℕ))
    (low high : ℝ) : Prop where
  gap : low < high
  positive : ∀ w, FIRST w → ∃ s, Observed deadline w.length s ∧ high ≤ read w s
  negative : ∀ w, ¬ FIRST w → ∀ s, Observed deadline w.length s → read w s ≤ low

theorem RecognizesFIRST.firstHit {read : Readout} {deadline : Option (ℕ → ℕ)}
    {low high : ℝ} (D : RecognizesFIRST read deadline low high) (w : List Bool) (hw : FIRST w) :
    ∃ s, FirstHit read deadline high w s := by
  classical
  have hit := D.positive w hw
  obtain ⟨hs, hv⟩ := Nat.find_spec hit
  refine ⟨Nat.find hit, hs, hv, ?_⟩
  intro t ht
  apply lt_of_not_ge
  intro h
  apply Nat.find_min hit ht
  refine ⟨?_, h⟩
  cases deadline with
  | none => trivial
  | some H => exact le_trans ht.le hs

theorem gap_at_hit {read : Readout} {deadline : Option (ℕ → ℕ)}
    {low high : ℝ} (D : RecognizesFIRST read deadline low high)
    (u : List Bool) (s : ℕ) (hit : FirstHit read deadline high (true :: u) s) :
    high - low ≤ |read (true :: u) s - read (false :: u) s| :=
  le_trans (sub_le_sub hit.2.1 (D.negative (false :: u) (by simp [FIRST]) s hit.1))
    (le_abs_self _)

/-- Invert the separation estimate with a constant independent of the suffix. -/
theorem log_barrier {A C gap : ℝ} (hA : 1 ≤ A) (hC : 0 < C) (hg : 0 < gap) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n s : ℕ, n₀ ≤ n →
      gap ≤ C * A^s / Real.sqrt ((n : ℝ)+2) →
        c * Real.log ((n : ℝ)+2) ≤ (s : ℝ) := by
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hd : 0 < 4 * (Real.log A + 1) := by linarith [Real.log_nonneg hA]
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (Real.exp (4 * (Real.log C - Real.log gap)))
  refine ⟨1 / (4 * (Real.log A + 1)), by positivity, n₀, ?_⟩
  intro n s hn hsep
  have hnn : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < (n : ℝ) + 2 := by positivity
  have hs := Real.sqrt_pos.2 hx
  have hcut := Real.log_le_log (Real.exp_pos (4 * (Real.log C - Real.log gap)))
    (show Real.exp (4 * (Real.log C - Real.log gap)) ≤ (n : ℝ) + 2 by linarith)
  rw [Real.log_exp] at hcut
  have hlog := Real.log_le_log (mul_pos hg hs) ((le_div_iff₀ hs).mp hsep)
  rw [Real.log_mul hg.ne' hs.ne', Real.log_sqrt hx.le,
    Real.log_mul hC.ne' (pow_pos ha s).ne', Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hd]
  nlinarith [show 0 ≤ (s : ℝ) by positivity]

/-- The weighted average over a causal prefix costs a factor of at most two. -/
theorem weight_sum (n : ℕ) :
    (∑ j : Fin (n+1), 1 / Real.sqrt ((j.val : ℝ)+1)) ≤ 2 * Real.sqrt ((n : ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.cast_succ]
    change (∑ j : Fin (n+1), 1 / Real.sqrt ((j.val : ℝ)+1)) +
      1 / Real.sqrt (((n : ℝ)+1)+1) ≤ 2 * Real.sqrt (((n : ℝ)+1)+1)
    have hx : (0 : ℝ) ≤ n + 1 := by positivity
    have hy : (0 : ℝ) < (n + 1) + 1 := by positivity
    have hstep : 1 / Real.sqrt (((n : ℝ)+1)+1) ≤
        2 * (Real.sqrt (((n : ℝ)+1)+1) - Real.sqrt ((n : ℝ)+1)) := by
      apply (div_le_iff₀ (Real.sqrt_pos.2 hy)).2
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy.le,
        sq_nonneg (Real.sqrt (((n : ℝ)+1)+1) - Real.sqrt ((n : ℝ)+1))]
    linarith

private theorem exp_sub_upper {x y M D : ℝ} (hx : x ≤ M) (hd : x - y ≤ D)
    (hD : 0 ≤ D) : Real.exp x - Real.exp y ≤ Real.exp M * D := by
  have ht := Real.add_one_le_exp (y - x)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos x)] at ht
  calc
    _ ≤ Real.exp x * (x - y) := by linarith
    _ ≤ Real.exp x * D := mul_le_mul_of_nonneg_left hd (Real.exp_pos x).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) hD

private theorem partition_mean {n : ℕ} (s v : Fin (n + 1) → ℝ) :
    partition s * (∑ j, softmax s j * v j) = ∑ j, Real.exp (s j) * v j := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, softmax, mul_div_cancel₀ _ (partition_pos s).ne']

/-- Each score or value perturbation enters with weight O(1/(n+1)).
Centering at the second output accounts for the change in denominator. -/
theorem attention_average {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (s t v w D : Fin (n + 1) → ℝ),
      (∀ j, |s j| ≤ M) → (∀ j, |t j| ≤ M) → (∀ j, |w j| ≤ M) →
      (∀ j, |s j - t j| ≤ D j) → (∀ j, |v j - w j| ≤ D j) →
      |(∑ j, softmax s j * v j) - (∑ j, softmax t j * w j)| ≤
        C * ((∑ j, D j) / ((n : ℝ) + 1)) := by
  let B := Real.exp M * (1 + 2 * M)
  have hm : 0 ≤ M := le_trans zero_le_one hM
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨max 1 (B / Real.exp (-M)), le_max_left _ _, ?_⟩
  intro n s t v w D hs ht hw hst hvw
  let y := ∑ j, softmax t j * w j
  have hy : |y| ≤ M := by
    calc
      _ ≤ ∑ j, |softmax t j * w j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, softmax t j * M := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_pos (softmax_pos _ _)]
        exact mul_le_mul_of_nonneg_left (hw j) (softmax_pos t j).le
      _ = M := by rw [← Finset.sum_mul, softmax_sum, one_mul]
  have hD (j) : 0 ≤ D j := (abs_nonneg _).trans (hst j)
  have point (j) :
      |Real.exp (s j) * (v j - w j) +
        (Real.exp (s j) - Real.exp (t j)) * (w j - y)| ≤ B * D j := by
    have sx := (abs_le.mp (hs j)).2
    have tx := (abs_le.mp (ht j)).2
    have he : |Real.exp (s j) - Real.exp (t j)| ≤ Real.exp M * D j :=
      abs_sub_le_iff.mpr ⟨exp_sub_upper sx (abs_sub_le_iff.mp (hst j)).1 (hD j),
        exp_sub_upper tx (abs_sub_le_iff.mp (hst j)).2 (hD j)⟩
    have hw' : |w j - y| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hw j])
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp M * D j + (Real.exp M * D j) * (2 * M) :=
        add_le_add (mul_le_mul (Real.exp_le_exp.mpr sx) (hvw j)
          (abs_nonneg _) (Real.exp_pos _).le)
          (mul_le_mul he hw' (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (hD j)))
      _ = _ := by unfold B; ring
  have hcenter :
      partition s * ((∑ j, softmax s j * v j) - y) =
        ∑ j, (Real.exp (s j) * (v j - w j) +
          (Real.exp (s j) - Real.exp (t j)) * (w j - y)) := by
    have hty : partition t * y = ∑ j, Real.exp (t j) * w j := partition_mean t w
    rw [mul_sub, partition_mean]
    calc
      _ = ((∑ j, Real.exp (s j) * v j) - partition s * y) -
          ((∑ j, Real.exp (t j) * w j) - partition t * y) := by rw [hty, sub_self, sub_zero]
      _ = _ := by
        unfold partition
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
  have hnum : partition s * |(∑ j, softmax s j * v j) - y| ≤ B * ∑ j, D j := by
    rw [← abs_of_pos (partition_pos s), ← abs_mul, hcenter, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => point j)
  have hden : ((n : ℝ) + 1) * Real.exp (-M) ≤ partition s := by
    calc
      _ = ∑ _j : Fin (n+1), Real.exp (-M) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr (abs_le.mp (hs j)).1
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hD j)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  calc
    _ ≤ (B * ∑ j, D j) / (((n : ℝ) + 1) * Real.exp (-M)) := by
      apply (le_div_iff₀ (mul_pos hn (Real.exp_pos _))).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hden (abs_nonneg _)).trans hnum
    _ = (B / Real.exp (-M)) * ((∑ j, D j) / ((n : ℝ) + 1)) := by
      rw [div_mul_div_comm, mul_comm (Real.exp (-M))]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hsum hn.le)

/-- A head reads the stored keys and values up to and including the current row. -/
noncomputable def cacheRead {n d : ℕ} (q : Vec d) (kv : Fin (n + 1) → KV d) : Vec d :=
  fun k => ∑ j, softmax (fun a => score q (kv a).key) j * (kv j).value k

private theorem score_abs_bound {d : ℕ} {M : ℝ} {q x : Vec d}
    (hq : ∀ k, |q k| ≤ M) (hx : ∀ k, |x k| ≤ M) :
    |score q x| ≤ (d : ℝ) * (M * M) / Real.sqrt d := by
  rw [score, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ k, |q k * x k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, M * M := Finset.sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (hq k) (hx k) (abs_nonneg _) ((abs_nonneg _).trans (hq k))
    _ = _ := by simp

private theorem score_diff_bound {d : ℕ} {M E : ℝ} {q q' x y : Vec d}
    (hq : ∀ k, |q k| ≤ M) (hy : ∀ k, |y k| ≤ M)
    (hqq : ∀ k, |q k - q' k| ≤ E) (hxy : ∀ k, |x k - y k| ≤ E) :
    |score q x - score q' y| ≤ ((d : ℝ) * (2 * M) / Real.sqrt d) * E := by
  rw [score, score, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    ← Finset.sum_sub_distrib, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ k, |q k * x k - q' k * y k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, 2 * M * E := by
      apply Finset.sum_le_sum
      intro k _
      have hm := (abs_nonneg _).trans (hq k)
      have he := (abs_nonneg _).trans (hqq k)
      rw [show q k * x k - q' k * y k = q k * (x k - y k) + (q k - q' k) * y k by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc
        _ ≤ M * E + E * M := add_le_add
          (mul_le_mul (hq k) (hxy k) (abs_nonneg _) hm)
          (mul_le_mul (hqq k) (hy k) (abs_nonneg _) he)
        _ = _ := by ring
    _ = _ := by simp [mul_assoc]

/-- A prefix-length-independent bound on one head, with the mean of
the individual source errors (including the matching query perturbation). -/
theorem cacheRead_estimate {d : ℕ} {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (q q' : Vec d) (x y : Fin (n + 1) → KV d)
      (D : Fin (n + 1) → ℝ),
      (∀ k, |q k| ≤ M) → (∀ k, |q' k| ≤ M) →
      (∀ j k, |(x j).key k| ≤ M) → (∀ j k, |(y j).key k| ≤ M) →
      (∀ j k, |(y j).value k| ≤ M) → (∀ j k, |q k - q' k| ≤ D j) →
      (∀ j k, |(x j).key k - (y j).key k| ≤ D j) →
      (∀ j k, |(x j).value k - (y j).value k| ≤ D j) →
      ∀ k, |cacheRead q x k - cacheRead q' y k| ≤ C * ((∑ j, D j) / ((n : ℝ) + 1)) := by
  let A := max M ((d : ℝ) * (M * M) / Real.sqrt d)
  let B := max 1 ((d : ℝ) * (2 * M) / Real.sqrt d)
  have hA : M ≤ A := le_max_left _ _
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨C, hC, h⟩ := attention_average (hM.trans hA)
  refine ⟨C * B, one_le_mul_of_one_le_of_one_le hC hB, ?_⟩
  intro n q q' x y D hq hq' hx hy hv hqq hxy hvw k
  have hD (j) := (abs_nonneg _).trans (hqq j k)
  have hread := h n (fun j => score q (x j).key) (fun j => score q' (y j).key)
    (fun j => (x j).value k) (fun j => (y j).value k) (fun j => B * D j)
    (fun j => (score_abs_bound hq (hx j)).trans (le_max_right _ _))
    (fun j => (score_abs_bound hq' (hy j)).trans (le_max_right _ _))
    (fun j => (hv j k).trans hA)
    (fun j => (score_diff_bound hq (hy j) (hqq j) (hxy j)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hD j)))
    (fun j => (hvw j k).trans (le_mul_of_one_le_left (hD j) hB))
  rw [← Finset.mul_sum, ← mul_div_assoc, ← mul_assoc] at hread
  rw [← mul_div_assoc]
  exact hread

open scoped BigOperators

/-- A fixed linear map costs at most its total absolute row mass in the coordinate norm. -/
theorem qmul_estimate {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℚ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x y : κ → ℝ) (E : ℝ), 0 ≤ E →
      (∀ j, |x j - y j| ≤ E) → ∀ i, |qmul M x i - qmul M y i| ≤ C * E := by
  let R := fun i => ∑ j, |(M i j : ℝ)|
  have hR (i : ι) : 0 ≤ R i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨max 1 (∑ i, R i), le_max_left _ _, ?_⟩
  intro x y E hE hxy i
  have hi : R i ≤ ∑ j, R j := Finset.single_le_sum (fun j _ => hR j) (Finset.mem_univ i)
  unfold qmul
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (hi.trans (le_max_right _ _)) hE))
  unfold R
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hxy j) (abs_nonneg _)

private theorem mean_difference {ι : Type*} [Fintype ι] [Nonempty ι] (x y : ι → ℝ)
    (E : ℝ) (h : ∀ i, |x i - y i| ≤ E) : |mean x - mean y| ≤ E := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  unfold mean
  rw [← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, E := Finset.sum_le_sum fun i _ => h i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private theorem variance_pos_eps {ι : Type*} [Fintype ι] (x : ι → ℝ)
    {ε : ℚ} (hε : 0 < ε) : 0 < variance x + (ε : ℝ) := by
  have hv : 0 ≤ variance x := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg _)
  exact add_pos_of_nonneg_of_pos hv (by exact_mod_cast hε)

private theorem centered_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {ε : ℚ} (hε : 0 < ε) (x : ι → ℝ) (i : ι) :
    |x i - mean x| ≤ Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (variance x + (ε : ℝ)) := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    sq_abs, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt (variance_pos_eps x hε).le, mul_add]
  unfold variance mean
  rw [mul_div_cancel₀ _ hd.ne']
  exact le_add_of_le_of_nonneg
    (Finset.single_le_sum (f := fun j => (x j - mean x) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    (mul_nonneg hd.le hε'.le)

private theorem norm_coord_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {ε : ℚ} (hε : 0 < ε) (x : ι → ℝ) (i : ι) :
    |layerNorm ε x i| ≤ Real.sqrt (Fintype.card ι : ℝ) := by
  have hp := Real.sqrt_pos_of_pos (variance_pos_eps x hε)
  unfold layerNorm
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact centered_bound hε x i

private theorem centered_difference {ι : Type*} [Fintype ι] [Nonempty ι] (x y : ι → ℝ)
    (E : ℝ) (h : ∀ i, |x i - y i| ≤ E) (i : ι) :
    |(x i - mean x) - (y i - mean y)| ≤ 2 * E := by
  rw [sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add (h i) (mean_difference x y E h))

private theorem scale_difference {ι : Type*} [Fintype ι] [Nonempty ι]
    {ε : ℚ} (hε : 0 < ε) (x y : ι → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ i, |x i - y i| ≤ E) :
    |Real.sqrt (variance x + (ε : ℝ)) - Real.sqrt (variance y + (ε : ℝ))| ≤
      2 * E * Real.sqrt (Fintype.card ι : ℝ) := by
  let sx := Real.sqrt (variance x + (ε : ℝ))
  let sy := Real.sqrt (variance y + (ε : ℝ))
  let R := Real.sqrt (Fintype.card ι : ℝ)
  have hs : 0 < sx + sy := add_pos (Real.sqrt_pos_of_pos (variance_pos_eps x hε))
    (Real.sqrt_pos_of_pos (variance_pos_eps y hε))
  have diff (a b : ℝ) : a^2 - b^2 = (a-b) * (a+b) := by ring
  have hv : |variance x - variance y| ≤ 2 * E * (R * (sx + sy)) := by
    apply mean_difference
    intro i
    rw [diff, abs_mul, mul_add R]
    exact mul_le_mul (centered_difference x y E h i)
      ((abs_add_le _ _).trans (add_le_add (centered_bound hε x i) (centered_bound hε y i)))
      (abs_nonneg _) (by positivity)
  apply le_of_mul_le_mul_right _ hs
  change |sx - sy| * (sx + sy) ≤ 2 * E * R * (sx + sy)
  rw [← abs_of_pos hs, ← abs_mul, ← diff, mul_assoc (2 * E) R,
    abs_of_pos hs]
  unfold sx sy
  rw [Real.sq_sqrt (variance_pos_eps x hε).le, Real.sq_sqrt (variance_pos_eps y hε).le,
    add_sub_add_right_eq_sub]
  exact hv

/-- Uniform componentwise stability of full-coordinate LayerNorm. -/
theorem layerNorm_estimate {ι : Type*} [Fintype ι] [Nonempty ι]
    {ε : ℚ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ (x : ι → ℝ) i, |layerNorm ε x i| ≤ C) ∧
      ∀ (x y : ι → ℝ) (E : ℝ), 0 ≤ E → (∀ i, |x i - y i| ≤ E) →
        ∀ i, |layerNorm ε x i - layerNorm ε y i| ≤ C * E := by
  let R := Real.sqrt (Fintype.card ι : ℝ)
  let δ := Real.sqrt (ε : ℝ)
  let K := (2 + 2 * R^2) / δ
  have hδ : 0 < δ := Real.sqrt_pos_of_pos (by exact_mod_cast hε)
  refine ⟨max (max 1 R) K, (le_max_left _ _).trans (le_max_left _ _),
    fun x i => (norm_coord_bound hε x i).trans ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  intro x y E hE h i
  let sx := Real.sqrt (variance x + (ε : ℝ))
  let sy := Real.sqrt (variance y + (ε : ℝ))
  have hsx : 0 < sx := Real.sqrt_pos_of_pos (variance_pos_eps x hε)
  have hsy : 0 < sy := Real.sqrt_pos_of_pos (variance_pos_eps y hε)
  have hx : δ ≤ sx := Real.sqrt_le_sqrt (le_add_of_nonneg_left
    (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)))
  have hid : layerNorm ε x i - layerNorm ε y i =
      ((x i - mean x) - (y i - mean y) - layerNorm ε y i * (sx - sy)) / sx := by
    change (x i - mean x) / sx - (y i - mean y) / sy =
      ((x i - mean x) - (y i - mean y) - (y i - mean y) / sy * (sx - sy)) / sx
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos hsx]
  have hnum : |(x i - mean x) - (y i - mean y) - layerNorm ε y i * (sx - sy)| ≤
      2 * E + R * (2 * E * R) := by
    refine (abs_sub _ _).trans (add_le_add (centered_difference x y E h i) ?_)
    rw [abs_mul]
    exact mul_le_mul (norm_coord_bound hε y i) (scale_difference hε x y E hE h)
      (abs_nonneg _) (Real.sqrt_nonneg _)
  calc
    _ ≤ (2 * E + R * (2 * E * R)) / δ :=
      (div_le_div_of_nonneg_left (abs_nonneg _) hδ hx).trans
        (div_le_div_of_nonneg_right hnum hδ.le)
    _ = K * E := by unfold K; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE

/-- A head has its own positive key and value width. -/
structure AffineHead (ι : Type) (d : ℕ) where
  width_pos : 0 < d
  WQ : Matrix (Fin d) ι ℚ
  WK : Matrix (Fin d) ι ℚ
  WV : Matrix (Fin d) ι ℚ
  bQ : Fin d → ℚ
  bK : Fin d → ℚ
  bV : Fin d → ℚ

/-- The only common width required across layers is the residual stream. -/
structure Layer (ι : Type) where
  H : ℕ
  width : Fin H → ℕ
  heads : ∀ j, AffineHead ι (width j)
  eps : ℚ
  eps_pos : 0 < eps
  r : ℕ
  WO : Matrix ι (Σ j : Fin H, Fin (width j)) ℚ
  bO : ι → ℚ
  W1 : Matrix (Fin r) ι ℚ
  b1 : Fin r → ℚ
  W2 : Matrix ι (Fin r) ℚ
  b2 : ι → ℚ

noncomputable def Layer.feedForward {ι : Type} [Fintype ι] (B : Layer ι) (x : ι → ℝ) : ι → ℝ :=
  qmul B.W2 (fun j => relu (qmul B.W1 x j + (B.b1 j : ℝ))) + fun i => (B.b2 i : ℝ)

noncomputable def Layer.mix {ι : Type} (B : Layer ι)
    (a : ∀ j : Fin B.H, Vec (B.width j)) : ι → ℝ :=
  qmul B.WO (fun j => a j.1 j.2) + fun i => (B.bO i : ℝ)

theorem feedForward_estimate {ι : Type} [Fintype ι] (B : Layer ι) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x y : ι → ℝ) (E : ℝ), 0 ≤ E →
      (∀ i, |x i - y i| ≤ E) → ∀ i, |Layer.feedForward B x i - Layer.feedForward B y i| ≤ C * E := by
  obtain ⟨A, hA, first⟩ := qmul_estimate B.W1
  obtain ⟨D, hD, second⟩ := qmul_estimate B.W2
  refine ⟨D * A, one_le_mul_of_one_le_of_one_le hD hA, ?_⟩
  intro x y E hE h i
  simp only [Layer.feedForward, Pi.add_apply, add_sub_add_right_eq_sub, mul_assoc]
  refine second _ _ _ (mul_nonneg (zero_le_one.trans hA) hE) ?_ i
  intro j
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  rw [add_sub_add_right_eq_sub]
  exact first x y E hE h j

theorem mix_estimate {ι : Type} [Fintype ι] (B : Layer ι) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a b : ∀ j : Fin B.H, Vec (B.width j)) (E : ℝ), 0 ≤ E →
      (∀ j k, |a j k - b j k| ≤ E) → ∀ i, |Layer.mix B a i - Layer.mix B b i| ≤ C * E := by
  obtain ⟨A, hA, mix⟩ := qmul_estimate B.WO
  refine ⟨A, hA, ?_⟩
  intro a b E hE h i
  simp only [Layer.mix, Pi.add_apply, add_sub_add_right_eq_sub]
  exact mix (fun j => a j.1 j.2) (fun j => b j.1 j.2) E hE (fun j => h j.1 j.2) i

/-- The second residual reads the stored result of the first normalization. -/
structure RoundedFinish {ι : Type} [Fintype ι] (B : Layer ι)
    (x : ι → ℝ) (a : ∀ j : Fin B.H, Vec (B.width j)) (y : ι → ℝ) (η : ℝ) where
  mid : ι → ℝ
  first : ∀ i, |mid i - layerNorm B.eps (x + Layer.mix B a) i| ≤ η
  second : ∀ i, |y i - layerNorm B.eps (mid + Layer.feedForward B mid) i| ≤ η

private theorem round_pair_bound {u v U V η E D : ℝ}
    (hu : |u - U| ≤ η) (hv : |v - V| ≤ η) (he : η ≤ E)
    (h : |U - V| ≤ D) : |u - v| ≤ 2 * E + D := by
  rw [abs_sub_comm v V] at hv
  calc
    _ ≤ |u - U| + (|U - V| + |V - v|) :=
      (abs_sub_le u U v).trans (add_le_add le_rfl (abs_sub_le U V v))
    _ ≤ E + (D + E) := add_le_add (hu.trans he) (add_le_add h (hv.trans he))
    _ = _ := by ring

theorem rounded_finish_estimate {ι : Type} [Fintype ι] [Nonempty ι] (B : Layer ι) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ (x : ι → ℝ) (a : ∀ j : Fin B.H, Vec (B.width j)) (y : ι → ℝ) (η : ℝ),
      RoundedFinish B x a y η → η ≤ 1 → ∀ i, |y i| ≤ C) ∧
      ∀ (x x' : ι → ℝ) (a a' : ∀ j : Fin B.H, Vec (B.width j)) (y y' : ι → ℝ) (η E : ℝ),
        RoundedFinish B x a y η → RoundedFinish B x' a' y' η → 0 ≤ E → η ≤ E →
        (∀ i, |x i - x' i| ≤ E) → (∀ j k, |a j k - a' j k| ≤ E) →
        ∀ i, |y i - y' i| ≤ C * E := by
  obtain ⟨A, hA, mix⟩ := mix_estimate B
  obtain ⟨F, hF, ff⟩ := feedForward_estimate B
  obtain ⟨L, hL, bound, norm⟩ := layerNorm_estimate (ι := ι) B.eps_pos
  let K := 2 + L * ((1 + F) * (2 + L * (1 + A)))
  refine ⟨max (1 + L) K, (show 1 ≤ 1 + L by linarith).trans (le_max_left _ _), ?_, ?_⟩
  · intro x a y η z hη i
    let t := layerNorm B.eps (z.mid + Layer.feedForward B z.mid)
    calc
      |y i| = |y i - t i + t i| := by rw [sub_add_cancel]
      _ ≤ |y i - t i| + |t i| := abs_add_le _ _
      _ ≤ 1 + L := add_le_add ((z.second i).trans hη) (bound _ i)
      _ ≤ _ := le_max_left _ _
  intro x x' a a' y y' η E z z' hE hη hxx haa i
  have hm (j) :
      |(x + Layer.mix B a) j - (x' + Layer.mix B a') j| ≤ (1 + A) * E := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add (hxx j) (mix a a' E hE haa j))
  let T := 2 * E + L * ((1 + A) * E)
  have hT : 0 ≤ T := by unfold T; positivity
  have huv (j) : |z.mid j - z'.mid j| ≤ T :=
    round_pair_bound (z.first j) (z'.first j) hη (norm _ _ _ (by positivity) hm j)
  have hr (j) : |(z.mid + Layer.feedForward B z.mid) j -
      (z'.mid + Layer.feedForward B z'.mid) j| ≤ (1 + F) * T := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add (huv j) (ff _ _ T hT huv j))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right (1 + L) K) hE)
  have hscale : K * E = 2 * E + L * ((1 + F) * T) := by unfold K T; ring
  rw [hscale]
  exact round_pair_bound (z.second i) (z'.second i) hη (norm _ _ _ (by positivity) hr i)

noncomputable section

/-- Row numbers in the traces start at zero. Precision uses absolute position i+1. -/
def rowError (a N i : ℕ) : ℝ := 1 / (2 : ℝ) ^ (a * (N^8 + (i+1)))

def radius (E : ℝ) (i : ℕ) : ℝ := E / Real.sqrt ((i : ℝ) + 1)

theorem radius_nonneg {E : ℝ} (h : 0 ≤ E) (i : ℕ) : 0 ≤ radius E i :=
  div_nonneg h (Real.sqrt_nonneg _)

theorem radius_le {E F : ℝ} (h : E ≤ F) (i : ℕ) : radius E i ≤ radius F i :=
  div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

theorem radius_antitone {E : ℝ} (h : 0 ≤ E) {i j : ℕ} (hij : j ≤ i) :
    radius E i ≤ radius E j :=
  div_le_div_of_nonneg_left h (Real.sqrt_pos_of_pos (by positivity))
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hij))

theorem radius_mul (C E : ℝ) (i : ℕ) : radius (C*E) i = C * radius E i :=
  mul_div_assoc _ _ _

theorem rowError_le {a : ℕ} (ha : 0 < a) (N i : ℕ) :
    rowError a N i ≤ radius 1 i ∧ radius 1 i ≤ 1 := by
  have hi : 1 ≤ (i : ℝ) + 1 := by simp
  have hs : Real.sqrt ((i : ℝ) + 1) ≤ (i : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hq : i + 1 ≤ a * (N^8 + (i+1)) :=
    le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ ha)
  have hpow : i + 1 ≤ 2 ^ (a * (N^8 + (i+1))) :=
    le_trans hq (Nat.lt_two_pow_self.le)
  exact ⟨div_le_div_of_nonneg_left zero_le_one (by positivity) (hs.trans (by exact_mod_cast hpow)),
    div_le_self zero_le_one (Real.one_le_sqrt.mpr hi)⟩

private theorem finite_upper {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i, f i ≤ M := by
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 1 C, le_max_left _ _, fun i =>
    le_trans (hC (Set.mem_range_self i)) (le_max_right _ _)⟩

private theorem triangle_error {x y x' y' D E : ℝ}
    (hx : |x - x'| ≤ E) (hy : |y - y'| ≤ E) (hd : |x' - y'| ≤ D) :
    |x - y| ≤ D + 2 * E := by
  rw [abs_sub_comm] at hy
  linarith [abs_sub_le x x' y, abs_sub_le x' y' y]

private theorem triangle_bound {x y C : ℝ} (hx : |x - y| ≤ 1) (hy : |y| ≤ C) :
    |x| ≤ C + 1 := by
  linarith [abs_sub_abs_le_abs_sub x y]

def Bounded {ι : Type*} (x : ι → ℝ) (M : ℝ) := ∀ j, |x j| ≤ M

def Near {ι : Type*} (x y : ι → ℝ) (E : ℝ) := ∀ j, |x j - y j| ≤ E

theorem Near.mono {ι : Type*} {x y : ι → ℝ} {D E : ℝ}
    (h : Near x y D) (h' : D ≤ E) : Near x y E := fun j => (h j).trans h'

/-- A coordinate rounded at birth is shared by all subsequent reads.
The current key and value are already present in this prefix. -/
def historyAt {d : ℕ} (kv : ℕ → KV d) (i : ℕ) : Cache (i+1) d := fun j => kv j.val

theorem historyAt_frozen {d : ℕ} (kv : ℕ → KV d) (i : ℕ) (j : Fin (i+1)) :
    historyAt kv (i+1) j.castSucc = historyAt kv i j := rfl

theorem historyAt_birth {d : ℕ} (kv : ℕ → KV d) (i : ℕ) :
    historyAt kv i (Fin.last i) = kv i := rfl

private theorem radius_average (E : ℝ) (hE : 0 ≤ E) (i : ℕ) :
    (∑ j : Fin (i+1), radius E j.val) / ((i : ℝ)+1) ≤ 2 * radius E i := by
  have hp : 0 < (i : ℝ)+1 := by positivity
  have hW := mul_le_mul_of_nonneg_left (weight_sum i) hE
  rw [Finset.mul_sum] at hW
  simp only [← mul_div_assoc, mul_one] at hW
  apply (div_le_iff₀ hp).mpr
  refine hW.trans ?_
  have hh := Real.sq_sqrt hp.le
  have hs := Real.sqrt_pos_of_pos hp
  unfold radius
  apply le_of_eq
  field_simp
  nlinarith [congrArg (fun z : ℝ => E*z) hh]

/-- Local stability of a fixed rational projection, allowing errors in the
stored output. For the exact query, both of these errors are zero. -/
private theorem projection {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℚ) (b : ι → ℚ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x y : κ → ℝ) (u v : ι → ℝ) (E : ℝ),
      Bounded x R → Bounded y R → Near x y E →
      Near u (qmul W x + fun i => (b i : ℝ)) (min 1 E) →
      Near v (qmul W y + fun i => (b i : ℝ)) (min 1 E) →
      0 ≤ E → Bounded u C ∧ Bounded v C ∧ Near u v (C * E) := by
  obtain ⟨L, hL, hlip⟩ := qmul_estimate W
  obtain ⟨K, hK, hk⟩ := finite_upper (fun i => |qmul W 0 i + (b i : ℝ)|)
  let C := max (L * R + K + 1) (L + 2)
  have hC : L + 2 ≤ C := le_max_right _ _
  have bound (x : κ → ℝ) (u : ι → ℝ) (E : ℝ) (hx : Bounded x R)
      (hu : Near u (qmul W x + fun i => (b i : ℝ)) (min 1 E)) : Bounded u C := by
    intro i
    apply le_trans _ (le_max_left _ _)
    refine triangle_bound ((hu i).trans (min_le_left _ _)) ?_
    have hi := hlip x 0 R (by linarith) (fun j => by simpa using hx j) i
    change |qmul W x i + (b i : ℝ)| ≤ _
    rw [show qmul W x i + (b i : ℝ) = qmul W x i - qmul W 0 i +
      (qmul W 0 i + (b i : ℝ)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hi (hk i))
  refine ⟨C, by linarith, ?_⟩
  intro x y u v E hx hy hxy hu hv he
  refine ⟨bound x u E hx hu, bound y v E hy hv, ?_⟩
  intro i
  have hd : |(qmul W x + fun i => (b i : ℝ)) i -
      (qmul W y + fun i => (b i : ℝ)) i| ≤ L * E := by
    simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using hlip x y E he hxy i
  exact (triangle_error ((hu i).trans (min_le_right _ _)) ((hv i).trans (min_le_right _ _)) hd).trans
    (by linarith [mul_le_mul_of_nonneg_right hC he])

def headQuery {ι : Type} [Fintype ι] {d : ℕ} (h : AffineHead ι d) (x : ι → ℝ) : Vec d :=
  qmul h.WQ x + fun i => (h.bQ i : ℝ)

def headKV {ι : Type} [Fintype ι] {d : ℕ} (h : AffineHead ι d) (x : ι → ℝ) : KV d :=
  ⟨qmul h.WK x + fun i => (h.bK i : ℝ), qmul h.WV x + fun i => (h.bV i : ℝ)⟩

/-- Per-head numerical contract of J.5 (1)–(2). `saved` is indexed by
birth row. The read includes the just-stored, rounded current pair. -/
structure HeadTrace {ι : Type} [Fintype ι] {d : ℕ} (h : AffineHead ι d) (a N : ℕ) (x : ℕ → ι → ℝ) where
  saved : ℕ → KV d
  output : ℕ → Vec d
  key_error : ∀ i, Near (saved i).key (headKV h (x i)).key (rowError a N i)
  value_error : ∀ i, Near (saved i).value (headKV h (x i)).value (rowError a N i)
  read_error : ∀ i, Near (output i) (cacheRead (headQuery h (x i)) (historyAt saved i))
    (rowError a N i)

private theorem head_stability {ι : Type} [Fintype ι] {d : ℕ} (h : AffineHead ι d) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a N : ℕ} {x y : ℕ → ι → ℝ},
      0 < a → ∀ (X : HeadTrace h a N x) (Y : HeadTrace h a N y)
      (i : ℕ) (E : ℝ), 1 ≤ E →
      (∀ j ≤ i, Bounded (x j) R) → (∀ j ≤ i, Bounded (y j) R) →
      (∀ j ≤ i, Near (x j) (y j) (radius E j)) →
      Near (X.output i) (Y.output i) (C * radius E i) := by
  obtain ⟨Q, hQ, q⟩ := projection h.WQ h.bQ hR
  obtain ⟨K, hK, k⟩ := projection h.WK h.bK hR
  obtain ⟨V, hV, v⟩ := projection h.WV h.bV hR
  let M := Q + K + V
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have mq : Q ≤ M := by dsimp [M]; linarith
  have mk : K ≤ M := by dsimp [M]; linarith
  have mv : V ≤ M := by dsimp [M]; linarith
  obtain ⟨C,hC,read⟩ := cacheRead_estimate (d := d) hM
  refine ⟨C * (2*M) + 2, by nlinarith, ?_⟩
  intro a N x y ha X Y i E he hx hy hxy
  have he0 : 0 ≤ E := by linarith
  have err (j : ℕ) : rowError a N j ≤ min 1 (radius E j) :=
    le_min ((rowError_le ha N j).1.trans (rowError_le ha N j).2)
      ((rowError_le ha N j).1.trans (radius_le he j))
  have hz := radius_nonneg he0 i
  obtain ⟨qx, qy, qd⟩ := q (x i) (y i) (headQuery h (x i)) (headQuery h (y i)) (radius E i)
    (hx i le_rfl) (hy i le_rfl) (hxy i le_rfl) (fun j => by simp [headQuery]; exact hz)
    (fun j => by simp [headQuery]; exact hz) (radius_nonneg he0 i)
  have keys (j : Fin (i+1)) := k (x j) (y j) (X.saved j).key (Y.saved j).key (radius E j)
    (hx j (Nat.le_of_lt_succ j.isLt)) (hy j (Nat.le_of_lt_succ j.isLt))
    (hxy j (Nat.le_of_lt_succ j.isLt)) ((X.key_error j).mono (err j)) ((Y.key_error j).mono (err j))
    (radius_nonneg he0 j)
  have vals (j : Fin (i+1)) := v (x j) (y j) (X.saved j).value (Y.saved j).value (radius E j)
    (hx j (Nat.le_of_lt_succ j.isLt)) (hy j (Nat.le_of_lt_succ j.isLt))
    (hxy j (Nat.le_of_lt_succ j.isLt)) ((X.value_error j).mono (err j)) ((Y.value_error j).mono (err j))
    (radius_nonneg he0 j)
  have bound := read i (headQuery h (x i)) (headQuery h (y i)) (historyAt X.saved i) (historyAt Y.saved i)
    (fun j => M * radius E j.val) (fun l => (qx l).trans mq) (fun l => (qy l).trans mq)
    (fun j l => ((keys j).1 l).trans mk) (fun j l => ((keys j).2.1 l).trans mk)
    (fun j l => ((vals j).2.1 l).trans mv)
    (fun j l => (qd l).trans (mul_le_mul mq (radius_antitone he0 (Nat.le_of_lt_succ j.isLt))
      (radius_nonneg he0 _) (by linarith)))
    (fun j l => ((keys j).2.2 l).trans (mul_le_mul_of_nonneg_right mk (radius_nonneg he0 _)))
    (fun j l => ((vals j).2.2 l).trans (mul_le_mul_of_nonneg_right mv (radius_nonneg he0 _)))
  intro l
  have hb := triangle_error (X.read_error i l) (Y.read_error i l) (bound l)
  rw [← Finset.mul_sum, mul_div_assoc] at hb
  have avg := mul_le_mul_of_nonneg_left (radius_average E he0 i) (show 0 ≤ M by linarith)
  refine hb.trans ((add_le_add (mul_le_mul_of_nonneg_left avg (show 0 ≤ C by linarith))
    (mul_le_mul_of_nonneg_left ((err i).trans (min_le_right _ _)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_)
  exact le_of_eq (by ring)

/-- A layer-by-layer account of J.5. Each actual intermediate row is shared
by the cache writes of all heads and by the residual path. Vectors are
stored as real values, so the contract also permits smaller local errors. -/
inductive Layers {ι : Type} [Fintype ι] [Nonempty ι] (a N : ℕ) :
    List (Layer ι) → (ℕ → ι → ℝ) → (ℕ → ι → ℝ) → Prop where
  | nil (x : ℕ → ι → ℝ) : Layers a N [] x x
  | cons {B : Layer ι} {bs : List (Layer ι)}
      {x y z : ℕ → ι → ℝ}
      (heads : ∀ j, HeadTrace (B.heads j) a N x)
      (finish : ∀ i, RoundedFinish B (x i) (fun j => (heads j).output i) (y i) (rowError a N i))
      (tail : Layers a N bs y z) : Layers a N (B :: bs) x z

/-- The POST-LN bound works at every row, including the feedback rows.
For a zero-layer list the implication is the identity. -/
theorem layers_bounded {ι : Type} [Fintype ι] [Nonempty ι] (bs : List (Layer ι)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {a N : ℕ} {x y : ℕ → ι → ℝ},
      0 < a → Layers a N bs x y → ∀ (i : ℕ) (R : ℝ), M ≤ R →
      Bounded (x i) R → Bounded (y i) R := by
  induction bs with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    intro a N x y _ h i R _ hx
    cases h
    exact hx
  | cons B bs ih =>
    obtain ⟨M,hM,tail⟩ := ih
    obtain ⟨K,_,bound,_⟩ := rounded_finish_estimate B
    refine ⟨max M K, hM.trans (le_max_left _ _), ?_⟩
    intro a N x y ha h i R hr _
    cases h with
    | cons heads finish rest =>
      apply tail ha rest i R ((le_max_left _ _).trans hr)
      intro j
      exact (bound _ _ _ _ (finish i) ((rowError_le ha N i).1.trans
        (rowError_le ha N i).2) j).trans ((le_max_right _ _).trans hr)

/-- Weighted form of (6.1) on two *stored* prefixes. The head estimate
averages the actual historical differences, and the row budget pays for
both runs' fresh errors. No per-position factor is incurred during prefill. -/
theorem layers_stability {ι : Type} [Fintype ι] [Nonempty ι] (bs : List (Layer ι))
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {a N : ℕ} {x y x' y' : ℕ → ι → ℝ},
      0 < a → Layers a N bs x y → Layers a N bs x' y' →
      ∀ (m : ℕ) (E : ℝ), 1 ≤ E →
      (∀ i ≤ m, Bounded (x i) R) → (∀ i ≤ m, Bounded (x' i) R) →
      (∀ i ≤ m, Near (x i) (x' i) (radius E i)) →
      ∀ i ≤ m, Near (y i) (y' i) (radius (A * E) i) := by
  induction bs generalizing R with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    intro a N x y x' y' _ h h' m E _ _ _ hxy
    cases h
    cases h'
    simpa only [one_mul] using hxy
  | cons B bs ih =>
    obtain ⟨K,hK,bound,finish⟩ := rounded_finish_estimate B
    obtain ⟨A,hA,tail⟩ := ih hK
    choose c hc heads using fun j => head_stability (B.heads j) hR
    obtain ⟨C,hC,hc'⟩ := finite_upper c
    have hk : 1 ≤ K * C := one_le_mul_of_one_le_of_one_le hK hC
    refine ⟨A * (K*C), one_le_mul_of_one_le_of_one_le hA hk, ?_⟩
    intro a N x y x' y' ha run run' m E he hx hx' hxy
    cases run with
    | @cons _ _ _ z _ X f next =>
      cases run' with
      | @cons _ _ _ z' _ Y f' next' =>
        rw [mul_assoc A]
        refine tail ha next next' m _ (one_le_mul_of_one_le_of_one_le hk he) ?_ ?_ ?_
        · intro i _
          exact bound _ _ _ _ (f i) ((rowError_le ha N i).1.trans (rowError_le ha N i).2)
        · intro i _
          exact bound _ _ _ _ (f' i) ((rowError_le ha N i).1.trans (rowError_le ha N i).2)
        intro i hi
        have h0 := radius_nonneg (show 0 ≤ E by linarith) i
        have hu : radius E i ≤ C * radius E i := le_mul_of_one_le_left h0 hC
        rw [radius_mul, mul_assoc]
        refine finish _ _ _ _ _ _ _ _ (f i) (f' i) (h0.trans hu)
          (((rowError_le ha N i).1.trans (radius_le he i)).trans hu)
          ((hxy i hi).mono hu) ?_
        intro j
        exact (heads j ha (X j) (Y j) i E he
          (fun k h => hx k (h.trans hi)) (fun k h => hx' k (h.trans hi))
          (fun k h => hxy k (h.trans hi))).mono (mul_le_mul_of_nonneg_right (hc' j) h0)

/-- Embeddings are fixed across lengths. The bound works even for arbitrary
real embeddings of this finite alphabet. -/
structure Tokens (ι : Type) where
  bos : ι → ℝ
  bit : Bool → ι → ℝ
  eos : ι → ℝ

def Tokens.prompt {ι : Type} (T : Tokens ι) (w : List Bool) : ℕ → (ι → ℝ)
  | 0 => T.bos
  | j+1 => match w[j]? with
    | some b => T.bit b
    | none => T.eos

theorem Tokens.prompt_same {ι : Type} (T : Tokens ι) (u : List Bool) (i : ℕ) (hi : i ≠ 1) :
    T.prompt (true :: u) i = T.prompt (false :: u) i := by
  match i with
  | 0 => rfl
  | 1 => contradiction
  | j+2 => simp [Tokens.prompt]

theorem Tokens.prompt_bound {ι : Type} [Fintype ι] (T : Tokens ι) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ w i, Bounded (T.prompt w i) K := by
  obtain ⟨K,hK,h⟩ := finite_upper (fun j => max (max |T.bos j| |T.eos j|)
    (max |T.bit true j| |T.bit false j|))
  refine ⟨K,hK,?_⟩
  intro w i j
  specialize h j
  simp only [max_le_iff] at h
  cases i with
  | zero => exact h.1.1
  | succ i =>
    simp only [Tokens.prompt]
    cases w[i]? with
    | none => exact h.1.2
    | some b => cases b with
      | false => exact h.2.2
      | true => exact h.2.1

/-- The two row sequences are the block-stack inputs and stored last-layer
outputs of the same execution. Position 0 is BOS, hence EOS has index n+1. -/
structure StoredRun {ι : Type} [Fintype ι] [Nonempty ι]
    (T : Tokens ι) (bs : List (Layer ι)) (a : ℕ) (w : List Bool) where
  input : ℕ → (ι → ℝ)
  output : ℕ → (ι → ℝ)
  layers : Layers a (w.length + 2) bs input output
  prompt : ∀ i ≤ w.length + 1, input i = T.prompt w i
  feedback : ∀ i, w.length + 1 ≤ i → input (i+1) = output i

variable {ι : Type} [Fintype ι] [Nonempty ι]
    {T : Tokens ι} {bs : List (Layer ι)} {a : ℕ}

def storedCoordinate (run : ∀ w, StoredRun T bs a w) (j : ι) : Readout :=
  fun w s => (run w).output (w.length + 1 + s) j

private theorem input_bound (T : Tokens ι) (bs : List (Layer ι)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {a : ℕ} {w : List Bool}, 0 < a →
      ∀ (X : StoredRun T bs a w) i, Bounded (X.input i) R := by
  obtain ⟨K,hK,hk⟩ := T.prompt_bound
  obtain ⟨M,_,hm⟩ := layers_bounded bs
  refine ⟨max K M, hK.trans (le_max_left _ _), ?_⟩
  intro a w ha X i
  have raw (j : ℕ) (hj : j ≤ w.length + 1) : Bounded (X.input j) (max K M) := by
    rw [X.prompt j hj]
    exact fun l => (hk w j l).trans (le_max_left _ _)
  induction i with
  | zero => exact raw 0 (Nat.zero_le _)
  | succ i ih =>
    by_cases h : i+1 ≤ w.length + 1
    · exact raw _ h
    rw [X.feedback i (by omega)]
    exact hm ha X.layers i _ (le_max_right _ _) ih

private theorem radius_next {E : ℝ} (he : 0 ≤ E) (i : ℕ) :
    radius E i ≤ radius (2 * E) (i+1) := by
  have h : Real.sqrt (((i+1 : ℕ) : ℝ)+1) ≤ 2 * Real.sqrt ((i : ℝ)+1) := by
    rw [Nat.cast_add_one]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    nlinarith [Real.sq_sqrt (show 0 ≤ (i : ℝ)+1 by positivity), Nat.cast_nonneg (α:=ℝ) i]
  apply (div_le_div_iff₀ (by positivity : 0 < Real.sqrt ((i : ℝ)+1))
    (by positivity : 0 < Real.sqrt (((i+1 : ℕ) : ℝ)+1))).mpr
  linarith [mul_le_mul_of_nonneg_left h he]

/-- All constants are chosen before the input, suffix and observation time.
The two stored runs may incur different rounding errors at every operation. -/
theorem stored_separation (T : Tokens ι) (bs : List (Layer ι)) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ {a : ℕ}, 0 < a →
      ∀ (run : ∀ w, StoredRun T bs a w) (u : List Bool) (s : ℕ) (j : ι),
      |storedCoordinate run j (true :: u) s - storedCoordinate run j (false :: u) s| ≤
        C * A^s / Real.sqrt (((u.length+1 : ℕ) : ℝ) + 2) := by
  obtain ⟨R,hR,hinput⟩ := input_bound T bs
  obtain ⟨A,hA,hlayer⟩ := layers_stability bs hR
  have hF : 1 ≤ 2 * A := by linarith
  have hR0 : 0 < R := by linarith
  have hA0 : 0 < A := by linarith
  let E := fun s : ℕ => 4 * R * (2 * A)^s
  have hE (s : ℕ) : 1 ≤ E s :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hF)
  refine ⟨2 * A, A * (4 * R), hF, by positivity, ?_⟩
  intro a ha run u s j
  let X := run (true :: u)
  let Y := run (false :: u)
  let m := u.length + 1 + 1
  have step (t : ℕ) := hlayer ha X.layers Y.layers (m+t) (E t) (hE t)
    (fun i _ => hinput ha X i) (fun i _ => hinput ha Y i)
  have pref (t : ℕ) : ∀ i ≤ m+t, Near (X.input i) (Y.input i) (radius (E t) i) := by
    induction t with
    | zero =>
      intro i hi
      by_cases h : i = 1
      · subst i
        have hs : Real.sqrt ((1 : ℝ)+1) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
        intro l
        have ht := (abs_sub _ _).trans (add_le_add (hinput ha X 1 l) (hinput ha Y 1 l))
        refine ht.trans ?_
        simp only [radius, Nat.cast_one, E, pow_zero, mul_one]
        exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)
      rw [X.prompt i hi, Y.prompt i hi, T.prompt_same u i h]
      intro l
      rw [sub_self, abs_zero]
      exact radius_nonneg (by linarith [hE 0]) _
    | succ t ih =>
      intro i hi
      have hstep : E (t+1) = 2 * (A * E t) := by dsimp [E]; rw [pow_succ]; ring
      by_cases old : i ≤ m+t
      · apply (ih i old).mono
        apply radius_le
        rw [hstep]
        nlinarith [hE t]
      have heq : i = m+t+1 := by omega
      subst i
      rw [X.feedback _ (Nat.le_add_right m t), Y.feedback _ (Nat.le_add_right m t), hstep]
      exact (step t ih _ le_rfl).mono
        (radius_next (mul_nonneg hA0.le (by linarith [hE t])) _)
  have result := step s (pref s) (m+s) le_rfl j
  refine result.trans ?_
  rw [show A * E s = A * (4*R) * (2*A)^s by dsimp [E]; ring]
  unfold radius
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply Real.sqrt_le_sqrt
  dsimp [m]
  push_cast
  linarith

/-- Theorem 7, NoPE lower bound. The time bound holds uniformly over all
suffixes of a given length and includes both observation conventions. -/
theorem first_lower (ha : 0 < a) (run : ∀ w, StoredRun T bs a w) (j : ι)
    {deadline : Option (ℕ → ℕ)} {low high : ℝ}
    (D : RecognizesFIRST (storedCoordinate run j) deadline low high) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ u : List Bool, n₀ ≤ u.length + 1 →
      ∃ s : ℕ, FirstHit (storedCoordinate run j) deadline high (true :: u) s ∧
        c * Real.log (((u.length+1 : ℕ) : ℝ) + 2) ≤ (s : ℝ) := by
  obtain ⟨A,C,hA,hC,sep⟩ := stored_separation T bs
  obtain ⟨c,hc,n₀,barrier⟩ := log_barrier hA hC (sub_pos.mpr D.gap)
  refine ⟨c,hc,n₀,?_⟩
  intro u hu
  obtain ⟨s,hit⟩ := D.firstHit (true :: u) rfl
  exact ⟨s,hit,barrier _ _ hu ((gap_at_hit D u s hit).trans (sep ha run u s j))⟩

end

/-- J.1 downward rounding at absolute row i+1, including storage guard bits. -/
noncomputable def floorRow (a N guard i : ℕ) (x : ℝ) : ℝ :=
  let scale := (2 : ℝ) ^ (a * (N^8 + (i+1)) + guard)
  (⌊scale * x⌋ : ℝ) / scale

private theorem floorRow_grid (a N guard i : ℕ) (x : ℝ) :
    |floorRow a N guard i x - x| ≤ 1 / (2 : ℝ) ^ (a * (N^8 + (i+1)) + guard) := by
  let B := (2 : ℝ) ^ (a * (N^8 + (i+1)) + guard)
  have hB : 0 < B := by unfold B; positivity
  have hl : (⌊B*x⌋ : ℝ) / B ≤ x := by
    rw [div_le_iff₀ hB, mul_comm x]
    exact Int.floor_le _
  have hu : x ≤ (⌊B*x⌋ : ℝ) / B + 1 / B := by
    rw [← add_div, le_div_iff₀ hB, mul_comm x]
    exact (Int.lt_floor_add_one _).le
  change |(⌊B*x⌋ : ℝ) / B - x| ≤ 1 / B
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

theorem floorRow_error (a N guard i : ℕ) (x : ℝ) :
    |floorRow a N guard i x - x| ≤ rowError a N i := by
  refine (floorRow_grid a N guard i x).trans ?_
  unfold rowError
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))

theorem floorRow_half (a N guard i : ℕ) (hg : 1 ≤ guard) (x : ℝ) :
    |floorRow a N guard i x - x| ≤ rowError a N i / 2 := by
  refine (floorRow_grid a N guard i x).trans ?_
  rw [rowError, div_div, ← pow_succ]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hg _))

def CausalRows {ι : Type} (F : (ℕ → ι → ℝ) → ℕ → ι → ℝ) : Prop :=
  ∀ (x y : ℕ → ι → ℝ) (i : ℕ), (∀ j ≤ i, x j = y j) → F x i = F y i

/-- Start with the prompt. Every later input row comes from the immediately
preceding output, evaluated on the rows already constructed. -/
noncomputable def inputRows {ι : Type} (T : Tokens ι)
    (F : (ℕ → ι → ℝ) → ℕ → ι → ℝ) (w : List Bool) (i : ℕ) : ι → ℝ :=
  if i ≤ w.length + 1 then T.prompt w i
  else F (fun j => if _hj : j < i then inputRows T F w j else 0) (i - 1)
termination_by i

theorem inputRows_prompt {ι : Type} (T : Tokens ι) (F : (ℕ → ι → ℝ) → ℕ → ι → ℝ)
    (w : List Bool) (i : ℕ) (hi : i ≤ w.length + 1) :
    inputRows T F w i = T.prompt w i := by
  rw [inputRows.eq_def]
  simp only [hi, if_true]

theorem inputRows_feedback {ι : Type} (T : Tokens ι) (F : (ℕ → ι → ℝ) → ℕ → ι → ℝ)
    (w : List Bool) (hF : CausalRows F) (i : ℕ) (hi : w.length + 1 ≤ i) :
    inputRows T F w (i+1) = F (inputRows T F w) i := by
  rw [inputRows.eq_def]
  simp only [show ¬i+1 ≤ w.length+1 by omega, if_false, Nat.add_sub_cancel]
  apply hF
  intro j hj
  simp [Nat.lt_succ_of_le hj]

noncomputable section

/-! Operational specialization to the persistent grid of J.1 and J.5.
Only the two local numerical routines are parameters. They can use the
row, layer and head indices to select their internal guard precisions. -/

variable {ι : Type} [Fintype ι] [Nonempty ι] {a : ℕ}

/-- Head and normalization tolerances on their own incoming operands.
In I.4–I.5, ζ ≤ η/3 since Cev ≥ 1 and M ≥ 3. -/
structure Arithmetic (ι : Type) [Fintype ι] (a : ℕ) where
  guard : ℕ
  guard_pos : 1 ≤ guard
  read : ∀ (N _l i : ℕ) (B : Layer ι) (j : Fin B.H)
    (q : Vec (B.width j)) (history : Cache (i+1) (B.width j)),
    {v : Vec (B.width j) // Near v (cacheRead q history) (rowError a N i)}
  normalize : ∀ (N _l i : ℕ) (B : Layer ι) (_second : Bool) (x : ι → ℝ),
    {v : ι → ℝ // Near v (layerNorm B.eps x) (rowError a N i / 2)}

/-- All heads and the last hidden output use the same row grid. -/
def gridKV (ops : Arithmetic ι a) (N : ℕ) {d : ℕ} (h : AffineHead ι d)
    (x : ℕ → ι → ℝ) (i : ℕ) : KV d :=
  let raw := headKV h (x i)
  ⟨fun k => floorRow a N ops.guard i (raw.key k),
   fun k => floorRow a N ops.guard i (raw.value k)⟩

def evalHead (ops : Arithmetic ι a) (N l : ℕ) (B : Layer ι) (j : Fin B.H)
    (x : ℕ → ι → ℝ) : HeadTrace (B.heads j) a N x where
  saved := gridKV ops N (B.heads j) x
  output i := (ops.read N l i B j (headQuery (B.heads j) (x i))
    (historyAt (gridKV ops N (B.heads j) x) i)).val
  key_error i _k := floorRow_error a N ops.guard i _
  value_error i _k := floorRow_error a N ops.guard i _
  read_error i := (ops.read N l i B j _ _).property

omit [Nonempty ι] in
theorem gridKV_append (ops : Arithmetic ι a) (N : ℕ) {d : ℕ} (h : AffineHead ι d)
    (x : ℕ → ι → ℝ) (i : ℕ) :
    historyAt (gridKV ops N h x) i =
      appendKV (fun j : Fin i => gridKV ops N h x j.val) (gridKV ops N h x i) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [appendKV_current, historyAt_birth]
  · rw [appendKV_old]
    rfl

def evalResidual (ops : Arithmetic ι a) (N l i : ℕ) (B : Layer ι)
    (last : Bool) (x : ι → ℝ) (heads : ∀ j, Vec (B.width j)) : ι → ℝ :=
  let mid := (ops.normalize N l i B false (x + B.mix heads)).val
  let out := (ops.normalize N l i B true (mid + B.feedForward mid)).val
  if last then fun k => floorRow a N ops.guard i (out k) else out

private def residualCertificate (ops : Arithmetic ι a) (N l i : ℕ) (B : Layer ι)
    (last : Bool) (x : ι → ℝ) (heads : ∀ j, Vec (B.width j)) :
    RoundedFinish B x heads (evalResidual ops N l i B last x heads) (rowError a N i) := by
  let mid := ops.normalize N l i B false (x + B.mix heads)
  let out := ops.normalize N l i B true (mid.val + B.feedForward mid.val)
  have hη : rowError a N i / 2 ≤ rowError a N i :=
    half_le_self (by unfold rowError; positivity)
  refine ⟨mid.val, fun k => (mid.property k).trans hη, ?_⟩
  intro k
  cases last with
  | false => exact (out.property k).trans hη
  | true =>
    refine (abs_sub_le _ (out.val k) _).trans ?_
    exact (add_le_add (floorRow_half a N ops.guard i ops.guard_pos (out.val k))
      (out.property k)).trans (le_of_eq (add_halves _))

def evalLayer (ops : Arithmetic ι a) (N l : ℕ) (B : Layer ι)
    (last : Bool) (x : ℕ → ι → ℝ) (i : ℕ) : ι → ℝ :=
  evalResidual ops N l i B last (x i) (fun j => (evalHead ops N l B j x).output i)

def evalStack (ops : Arithmetic ι a) (N : ℕ) :
    ℕ → List (Layer ι) → (ℕ → ι → ℝ) → ℕ → ι → ℝ
  | _, [], x => x
  | l, B :: bs, x => evalStack ops N (l+1) bs (evalLayer ops N l B bs.isEmpty x)

theorem evalStack_layers (ops : Arithmetic ι a) (N l : ℕ) (bs : List (Layer ι)) (x : ℕ → ι → ℝ) :
    Layers a N bs x (evalStack ops N l bs x) := by
  induction bs generalizing l x with
  | nil => exact .nil _
  | cons B bs ih =>
    exact .cons (fun j => evalHead ops N l B j x)
      (fun i => residualCertificate ops N l i B bs.isEmpty (x i) _)
      (ih (l+1) (evalLayer ops N l B bs.isEmpty x))

omit [Nonempty ι] in
theorem evalLayer_causal (ops : Arithmetic ι a) (N l : ℕ) (B : Layer ι)
    (last : Bool) : CausalRows (evalLayer ops N l B last) := by
  intro x y i h
  have hh (j : Fin B.H) :
      historyAt (gridKV ops N (B.heads j) x) i = historyAt (gridKV ops N (B.heads j) y) i := by
    funext k
    simp only [historyAt, gridKV, h k.val (Nat.le_of_lt_succ k.isLt)]
  unfold evalLayer
  rw [h i le_rfl]
  apply congrArg (evalResidual ops N l i B last (y i))
  funext j
  simp only [evalHead]
  rw [hh j, h i le_rfl]

omit [Nonempty ι] in
theorem evalStack_causal (ops : Arithmetic ι a) (N l : ℕ) (bs : List (Layer ι)) :
    CausalRows (evalStack ops N l bs) := by
  induction bs generalizing l with
  | nil => exact fun _ _ i h => h i le_rfl
  | cons B bs ih =>
    intro x y i h
    apply ih (l+1)
    intro j hj
    exact evalLayer_causal ops N l B bs.isEmpty x y j (fun k hk => h k (hk.trans hj))

/-- Sequential feedback is determined by the finite prefix already available.
The stored output at EOS is used for the first feedback position. -/
def evaluatedRun (T : Tokens ι) (bs : List (Layer ι)) (ops : Arithmetic ι a)
    (w : List Bool) : StoredRun T bs a w :=
  let F := evalStack ops (w.length+2) 0 bs
  let x := inputRows T F w
  { input := x
    output := F x
    layers := evalStack_layers ops _ _ _ _
    prompt := inputRows_prompt T F w
    feedback := inputRows_feedback T F w (evalStack_causal ops _ _ _) }

/-- The decoder, the arithmetic and the observed coordinate are fixed
before quantifying over the length, suffix and first observation. -/
theorem evaluated_first_lower (T : Tokens ι) (bs : List (Layer ι))
    (ha : 0 < a) (ops : Arithmetic ι a) (j : ι)
    {deadline : Option (ℕ → ℕ)} {low high : ℝ}
    (D : RecognizesFIRST (storedCoordinate (evaluatedRun T bs ops) j) deadline low high) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ u : List Bool, n₀ ≤ u.length + 1 →
      ∃ s : ℕ, FirstHit (storedCoordinate (evaluatedRun T bs ops) j) deadline high (true :: u) s ∧
        c * Real.log (((u.length+1 : ℕ) : ℝ) + 2) ≤ (s : ℝ) :=
  first_lower ha (evaluatedRun T bs ops) j D

end

/-! ## Reached rational operands, Appendix J -/

namespace Reached

/-- Exact rational operands of a realized J.5 row. -/
def liftVec {ι : Type} (x : ι → ℚ) : ι → ℝ := fun k => x k

def affine {ι κ : Type} [Fintype κ] (W : Matrix ι κ ℚ) (b : ι → ℚ) (x : κ → ℚ) :
    ι → ℚ := fun k => (∑ j, W k j * x j) + b k

theorem lift_affine {ι κ : Type} [Fintype κ] (W : Matrix ι κ ℚ) (b : ι → ℚ) (x : κ → ℚ) :
    liftVec (affine W b x) = qmul W (liftVec x) + fun i => (b i : ℝ) := by
  funext i
  simp [liftVec, affine, qmul]

def roundQ (s : ℕ) (x : ℚ) : ℚ := (⌊(2 : ℚ)^s * x⌋ : ℚ) / (2 : ℚ)^s

theorem roundQ_cast (s : ℕ) (x : ℚ) :
    (roundQ s x : ℝ) = (⌊(2 : ℝ)^s * (x : ℝ)⌋ : ℝ) / (2 : ℝ)^s := by
  have hf : ⌊(2 : ℚ)^s * x⌋ = ⌊(2 : ℝ)^s * (x : ℝ)⌋ := by
    symm
    apply Int.floor_eq_iff.mpr
    constructor
    · exact_mod_cast Int.floor_le ((2:ℚ)^s * x)
    · exact_mod_cast Int.lt_floor_add_one ((2:ℚ)^s * x)
  simp [roundQ, hf]

theorem roundQ_error (s : ℕ) (x : ℚ) :
    |(roundQ s x : ℝ) - (x : ℝ)| ≤ 1/(2:ℝ)^s := by
  rw [roundQ_cast]
  simpa only [floorRow, zero_mul, zero_add] using floorRow_grid 0 0 s 0 (x:ℝ)

def grid (a N guard i : ℕ) (x : ℚ) : ℚ := roundQ (a * (N^8 + (i+1)) + guard) x

theorem grid_eq (a N guard i : ℕ) (x : ℚ) :
    (grid a N guard i x : ℝ) = floorRow a N guard i (x:ℝ) :=
  roundQ_cast _ _

structure Entry (d : ℕ) where
  key : Fin d → ℚ
  value : Fin d → ℚ

def Entry.real {d : ℕ} (z : Entry d) : KV d := ⟨liftVec z.key, liftVec z.value⟩

variable {ι : Type} [Fintype ι] {d : ℕ}

def born (a N guard : ℕ) (h : AffineHead ι d) (x : ℕ → ι → ℚ) (i : ℕ) : Entry d :=
  ⟨fun k => grid a N guard i (affine h.WK h.bK (x i) k),
   fun k => grid a N guard i (affine h.WV h.bV (x i) k)⟩

def residual₁ (B : Layer ι) (x : ι → ℚ) (o : ∀ j, Fin (B.width j) → ℚ) : ι → ℚ :=
  x + affine B.WO B.bO (fun j => o j.1 j.2)

def residual₂ (B : Layer ι) (mid : ι → ℚ) : ι → ℚ :=
  mid + affine B.W2 B.b2 (fun j => max (affine B.W1 B.b1 mid j) 0)

omit [Fintype ι] in
theorem lift_residual₁ (B : Layer ι) (x : ι → ℚ) (o : ∀ j, Fin (B.width j) → ℚ) :
    liftVec (residual₁ B x o) = liftVec x + B.mix (fun j => liftVec (o j)) := by
  funext k
  simp [liftVec, residual₁, affine, Layer.mix, qmul]

theorem lift_residual₂ (B : Layer ι) (mid : ι → ℚ) :
    liftVec (residual₂ B mid) = liftVec mid + B.feedForward (liftVec mid) := by
  funext k
  simp [liftVec, residual₂, affine, Layer.feedForward, qmul, relu]

def center (x : ι → ℚ) : ι → ℚ := fun j => x j - (∑ k, x k) / (Fintype.card ι : ℚ)
def radicand (x : ι → ℚ) (eps : ℚ) : ℚ :=
  (∑ k, (center x k)^2) / (Fintype.card ι : ℚ) + eps

theorem lift_center (x : ι → ℚ) (k : ι) :
    (center x k : ℝ) = liftVec x k - mean (liftVec x) := by
  simp [center, mean, liftVec]

theorem lift_radicand (x : ι → ℚ) (eps : ℚ) :
    (radicand x eps : ℝ) = variance (liftVec x) + (eps : ℝ) := by
  simp [radicand, center, variance, mean, liftVec]

end Reached

/-- Rational exponential used on nonpositive shifted scores. -/
def j2exp (b : ℕ) (x : ℚ) : ℚ :=
  if x = 0 then 1 else if x < -(b:ℚ) then 0 else
    max 0 (min 1 (∑ j ∈ Finset.range (6*b+3), x^j / (j.factorial:ℚ)))

@[simp] theorem j2exp_zero (b : ℕ) : j2exp b 0 = 1 := by simp [j2exp]

theorem j2exp_nonneg (b : ℕ) (x : ℚ) : 0 ≤ j2exp b x := by
  unfold j2exp
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact le_max_left _ _

theorem j2exp_le_one (b : ℕ) (x : ℚ) : j2exp b x ≤ 1 := by
  unfold j2exp
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact max_le zero_le_one (min_le_left _ _)

private theorem j2_tail {x : ℝ} {r : ℕ} (h : |x| / (r.succ : ℝ) ≤ 1/2) :
    |Real.exp x - ∑ j ∈ Finset.range r, x^j / (j.factorial:ℝ)| ≤
      |x|^r / (r.factorial:ℝ) * 2 := by
  have hc : ‖(x : ℂ)‖ / (r.succ : ℝ) ≤ 1/2 := by simpa using h
  convert Complex.exp_bound' (x := (x : ℂ)) (n := r) hc using 2 <;> norm_cast

private theorem j2_term (b r : ℕ) {x : ℝ} (hx : |x| ≤ b) :
    (2 : ℝ)^r * (|x|^r / (r.factorial : ℝ)) ≤ (2 : ℝ)^(4*b) := by
  have h1 : Real.exp 1 ≤ 3 := by
    have he := Real.abs_exp_sub_one_le (x := 1) (by norm_num)
    norm_num at he
    linarith [(abs_le.mp he).2]
  have h2 : Real.exp 2 ≤ (2 : ℝ)^4 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  calc
    _ = (2*|x|)^r / (r.factorial:ℝ) := by rw [← mul_div_assoc, mul_pow]
    _ ≤ ∑ j ∈ Finset.range (r+1), (2*|x|)^j / (j.factorial:ℝ) :=
      Finset.single_le_sum (f := fun j => (2*|x|)^j / (j.factorial:ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self r))
    _ ≤ Real.exp (2*|x|) := Real.sum_le_exp_of_nonneg (by positivity) _
    _ ≤ Real.exp ((b : ℝ)*2) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [Real.exp_nat_mul, pow_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le h2 _

private theorem j2_taylor_bound (b : ℕ) {x : ℝ} (hx : |x| ≤ b) :
    |Real.exp x - ∑ j ∈ Finset.range (6*b+3), x^j / (j.factorial:ℝ)| ≤ 1/(2:ℝ)^b := by
  let r := 6*b+3
  have h : |x| / (r.succ : ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity : 0 < (r.succ : ℝ))]
    unfold r
    push_cast
    linarith
  refine (j2_tail h).trans ?_
  have hpow : 2 ^ ((4*b + b) + 1) ≤ (2:ℝ)^r :=
    pow_le_pow_right₀ (by norm_num) (by unfold r; omega)
  rw [pow_succ, pow_add] at hpow
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^r)
  rw [← mul_assoc, ← mul_div_assoc ((2:ℝ)^r) 1, mul_one, le_div_iff₀ (by positivity : 0 < (2:ℝ)^b)]
  calc
    _ ≤ (2:ℝ)^(4*b) * 2 * 2^b := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (j2_term b r hx) (by norm_num)) (by positivity)
    _ = (2:ℝ)^(4*b) * 2^b * 2 := by ring
    _ ≤ _ := hpow

private theorem j2_clip {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (x : ℝ) :
    |max 0 (min 1 x) - y| ≤ |y - x| := by
  rcases le_total x 0 with h | h
  · rw [max_eq_left ((min_le_right 1 x).trans h), zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonneg (sub_nonneg.mpr (h.trans hy))]
    linarith
  rcases le_total x 1 with h' | h'
  · rw [min_eq_right h', max_eq_right h, abs_sub_comm]
  · rw [min_eq_left h', max_eq_right zero_le_one, abs_of_nonneg (sub_nonneg.mpr hy1),
      abs_of_nonpos (sub_nonpos.mpr (hy1.trans h'))]
    linarith

theorem j2exp_error (b : ℕ) (x : ℚ) (hb : 1 ≤ b) (hx : x ≤ 0) :
    |(j2exp b x : ℝ) - Real.exp (x : ℝ)| ≤ 1/(2:ℝ)^b := by
  have hx' : (x : ℝ) ≤ 0 := by exact_mod_cast hx
  unfold j2exp
  split_ifs with h0 hsmall
  · subst x
    simp
  · have hxb : (x : ℝ) < -(b:ℝ) := by exact_mod_cast hsmall
    have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have he : (2:ℝ)^b ≤ Real.exp (b:ℝ) := by
      simpa using (pow_le_pow_left₀ (by norm_num) h1 b).trans
        (Real.exp_nat_mul 1 b).symm.le
    rw [Rat.cast_zero, zero_sub, abs_neg, Real.abs_exp]
    apply (Real.exp_le_exp.mpr hxb.le).trans
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) he
  · have hg : - (b:ℝ) ≤ (x:ℝ) := by exact_mod_cast (not_lt.mp hsmall)
    have hg' : |(x:ℝ)| ≤ (b:ℝ) := abs_le.mpr ⟨hg, hx'.trans (by exact_mod_cast (Nat.zero_le 1).trans hb)⟩
    have hex : Real.exp (x:ℝ) ≤ 1 := by simpa using Real.exp_le_exp.mpr hx'
    push_cast
    exact (j2_clip (Real.exp_pos _).le hex _).trans (j2_taylor_bound b hg')

/-- The scaled dot product is controlled by the guard for the inverse square root. -/
theorem j3_scale_error (dot γ σ D ls : ℝ) (hd : |dot| ≤ D) (hl : 0 ≤ ls)
    (hg : |γ - σ| ≤ ls / max 1 D) : |γ*dot - σ*dot| ≤ ls := by
  have hD : 0 < max 1 D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [← sub_mul, abs_mul]
  exact (mul_le_mul hg (hd.trans (le_max_right _ _)) (abs_nonneg _) (div_nonneg hl hD.le)).trans
    (div_mul_cancel₀ ls hD.ne').le

private theorem relative_exp_diff {x y δ : ℝ} (hxy : |x - y| ≤ δ) (hδ : δ ≤ 1/2) :
    |Real.exp x - Real.exp y| ≤ 2 * Real.exp x * δ := by
  have h0 := (abs_nonneg _).trans hxy
  have slope {a b : ℝ} (hab : a - b ≤ δ) : Real.exp a - Real.exp b ≤ Real.exp a * δ := by
    have ht := Real.add_one_le_exp (b - a)
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos a)] at ht
    exact le_trans (by linarith : Real.exp a - Real.exp b ≤ Real.exp a * (a - b))
      (mul_le_mul_of_nonneg_left hab (Real.exp_pos _).le)
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp hxy
  have hi := slope h₂
  have hb : Real.exp y ≤ 2 * Real.exp x := by
    linarith [mul_le_mul_of_nonneg_left hδ (Real.exp_pos y).le]
  exact abs_sub_le_iff.mpr
    ⟨(slope h₁).trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos x]) h0),
      hi.trans (mul_le_mul_of_nonneg_right hb h0)⟩

/-- Budget (J.6) for changing the scores while keeping the written values fixed. -/
theorem j3_score_error {n : ℕ} (s t v : Fin (n+1) → ℝ) {V τ : ℝ}
    (hv : ∀ j, |v j| ≤ V) (ht : 0 < τ) (ht1 : τ ≤ 1)
    (hs : ∀ j, |s j - t j| ≤ τ / (8 * max 1 V)) :
    |(∑ j, softmax s j * v j) - (∑ j, softmax t j * v j)| ≤ τ / 2 := by
  let K := max 1 V
  let δ := τ / (8 * K)
  have hK : 1 ≤ K := le_max_left _ _
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hδ : δ ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 8 * K)).mpr (by linarith)
  have hd : 0 < δ := by unfold δ; positivity
  let y := ∑ j, softmax t j * v j
  have hy : |y| ≤ V := by
    calc
      _ ≤ ∑ j, |softmax t j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, softmax t j * V := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_pos (softmax_pos _ _)]
        exact mul_le_mul_of_nonneg_left (hv j) (softmax_pos t j).le
      _ = V := by rw [← Finset.sum_mul, softmax_sum, one_mul]
  have point (j) :
      |(Real.exp (s j) - Real.exp (t j)) * (v j - y)| ≤ Real.exp (s j) * (τ / 2) := by
    have hval : |v j - y| ≤ 2 * K := by
      apply (abs_sub _ _).trans
      linarith [hv j, show V ≤ K from le_max_right _ _]
    rw [abs_mul]
    calc
      _ ≤ 2 * Real.exp (s j) * δ * (2 * K) :=
        mul_le_mul (relative_exp_diff (hs j) hδ) hval (abs_nonneg _) (by positivity)
      _ = _ := by unfold δ; field_simp; ring
  have hcenter :
      partition s * ((∑ j, softmax s j * v j) - y) =
        ∑ j, (Real.exp (s j) - Real.exp (t j)) * (v j - y) := by
    have hty : partition t * y = ∑ j, Real.exp (t j) * v j := partition_mean t v
    rw [mul_sub, partition_mean]
    calc
      _ = ((∑ j, Real.exp (s j) * v j) - partition s * y) -
          ((∑ j, Real.exp (t j) * v j) - partition t * y) := by rw [hty, sub_self, sub_zero]
      _ = _ := by
        unfold partition
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
  apply le_of_mul_le_mul_left _ (partition_pos s)
  change partition s * |(∑ j, softmax s j * v j) - y| ≤ _
  rw [← abs_of_pos (partition_pos s), ← abs_mul, hcenter, abs_of_pos (partition_pos s)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ => point j).trans (Finset.sum_mul _ _ _).symm.le)

theorem j3_weight_error {n : ℕ} (s v : Fin (n+1) → ℝ) (e : Fin (n+1) → ℚ) (M : ℝ)
    {V τ : ℝ} (hv : ∀ j, |v j| ≤ V) (ht : 0 < τ) (he : ∀ j, 0 ≤ e j)
    (hone : ∃ j, e j = 1)
    (herr : ∀ j, |(e j : ℝ) - Real.exp (s j - M)| ≤
      τ / (8 * ((n : ℝ)+1) * max 1 V)) :
    |(∑ j, (e j : ℝ) * v j) / (∑ j, (e j : ℝ)) - (∑ j, softmax s j * v j)| ≤ τ / 4 := by
  let y := ∑ j, softmax s j * v j
  let D := ∑ j, (e j : ℝ)
  let B := max 1 V
  let δ := τ / (8 * ((n : ℝ) + 1) * B)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hD : 1 ≤ D := by
    obtain ⟨j₀, hj₀⟩ := hone
    calc
      1 = (e j₀ : ℝ) := by simp [hj₀]
      _ ≤ D := Finset.single_le_sum (f := fun j => (e j : ℝ)) (fun j _ => by change 0 ≤ (e j : ℝ); exact_mod_cast he j) (Finset.mem_univ j₀)
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hy : |y| ≤ V := by
    calc
      _ ≤ ∑ j, |softmax s j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, softmax s j * V := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_pos (softmax_pos _ _)]
        exact mul_le_mul_of_nonneg_left (hv j) (softmax_pos s j).le
      _ = V := by rw [← Finset.sum_mul, softmax_sum, one_mul]
  have shift (j) : Real.exp (s j - M) = softmax s j * (partition s / Real.exp M) := by
    rw [Real.exp_sub, softmax]
    field_simp [(partition_pos s).ne', (Real.exp_pos M).ne']
  have hcenter : ∑ j, Real.exp (s j - M) * (v j - y) = 0 := by
    calc
      _ = (∑ j, (softmax s j * v j - softmax s j * y)) * (partition s / Real.exp M) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [shift]
        ring
      _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, softmax_sum, one_mul]; simp [y]
  have hid : D * ((∑ j, (e j : ℝ) * v j) / D - y) =
      ∑ j, ((e j : ℝ) - Real.exp (s j - M)) * (v j - y) := by
    rw [mul_sub, mul_div_cancel₀ _ hDp.ne']
    calc
      _ = ∑ j, (e j : ℝ) * (v j - y) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = _ := by simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, hcenter, sub_zero]
  have hp (j) : |((e j : ℝ) - Real.exp (s j - M)) * (v j - y)| ≤ δ * (2 * B) := by
    rw [abs_mul]
    apply mul_le_mul (herr j) _ (abs_nonneg _) hδ
    exact (abs_sub _ _).trans (by linarith [hv j, le_max_right (1 : ℝ) V])
  have hsum : |D * ((∑ j, (e j : ℝ) * v j) / D - y)| ≤ τ / 4 := by
    rw [hid]
    calc
      _ ≤ ∑ j, |((e j : ℝ) - Real.exp (s j - M)) * (v j - y)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (n+1), δ * (2 * B) := Finset.sum_le_sum (fun j _ => hp j)
      _ = τ / 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
        dsimp only [δ]
        field_simp [hB.ne', hn.ne']
        ring
  rw [abs_mul, abs_of_pos hDp] at hsum
  exact (le_mul_of_one_le_left (abs_nonneg _) hD).trans hsum

/-- The positive upper endpoint from root bisection gives a safe reciprocal. -/
theorem j4_reciprocal {L A δ : ℝ} (σ : ℚ) (hL : 0 < L) (hroot : L ≤ Real.sqrt A)
    (hlo : Real.sqrt A ≤ (σ : ℝ)) (hhi : (σ : ℝ) - Real.sqrt A ≤ δ) :
    |1 / (σ : ℝ) - 1 / Real.sqrt A| ≤ δ / L^2 := by
  have hs := hL.trans_le hroot
  have hσ := hs.trans_le hlo
  have hd : L^2 ≤ Real.sqrt A * (σ : ℝ) := by
    rw [sq]
    exact mul_le_mul hroot (hroot.trans hlo) hL.le hs.le
  rw [abs_sub_comm]
  have heq : 1 / Real.sqrt A - 1 / (σ : ℝ) =
      ((σ : ℝ) - Real.sqrt A) / (Real.sqrt A * (σ : ℝ)) := by
    field_simp
  rw [heq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hlo) (mul_nonneg hs.le hσ.le))]
  exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hlo) (sq_pos_of_pos hL) hd).trans
    (div_le_div_of_nonneg_right hhi (sq_nonneg _))

/-- The bisection and final component rounding each use half the tolerance. -/
theorem j4_coord {x L U A δ τ : ℝ} (σ y : ℚ) (hL : 0 < L) (hroot : L ≤ Real.sqrt A)
    (hu : |x| ≤ U) (hlo : Real.sqrt A ≤ (σ : ℝ)) (hhi : (σ : ℝ) - Real.sqrt A ≤ δ)
    (hbudget : δ ≤ τ * L^2 / (2 * max 1 U)) (hr : |(y : ℝ) - x / (σ : ℝ)| ≤ τ/2) :
    |(y : ℝ) - x / Real.sqrt A| ≤ τ := by
  have hm : 0 < max 1 U := zero_lt_one.trans_le (le_max_left _ _)
  have hdiv : |x / (σ : ℝ) - x / Real.sqrt A| ≤ τ/2 := by
    calc
      _ = |x| * |1 / (σ : ℝ) - 1 / Real.sqrt A| := by
        rw [← abs_mul, mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_one]
      _ ≤ max 1 U * (δ / L^2) :=
        mul_le_mul (hu.trans (le_max_right _ _)) (j4_reciprocal σ hL hroot hlo hhi)
          (abs_nonneg _) hm.le
      _ ≤ max 1 U * (τ * L^2 / (2 * max 1 U) / L^2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbudget (sq_nonneg _)) hm.le
      _ = τ/2 := by field_simp
  exact (abs_sub_le _ (x / (σ : ℝ)) _).trans ((add_le_add hr hdiv).trans (by linarith))

/-- A rational upper endpoint with its one-sided error. -/
structure RootBracket (A δ : ℝ) where
  top : ℚ
  above : Real.sqrt A ≤ (top : ℝ)
  width : (top : ℝ) - Real.sqrt A ≤ δ

/-- Project a terminal bisection interval with certified endpoint squares. -/
def bracketOfSquares {A δ : ℝ} (lo hi : ℚ) (hhi : 0 ≤ hi)
    (hl : (lo : ℝ)^2 ≤ A) (hu : A ≤ (hi : ℝ)^2) (hw : (hi : ℝ) - (lo : ℝ) ≤ δ) :
    RootBracket A δ where
  top := hi
  above := by
    exact (Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_sq (by exact_mod_cast hhi))
  width := (sub_le_sub_left (Real.le_sqrt_of_sq_le hl) _).trans hw

/-- Use the upper endpoint returned by the executable dyadic square-root search.
Its strict upper enclosure can differ from J.4 on equality.
The construction in `Reached.Allocation.block` uses J.4 bisection. -/
def dyadicRoot (x : ℚ) (hx : 0 ≤ x) (r : ℕ) : RootBracket (x : ℝ) (1/(2 : ℝ)^r) := by
  let z := DyadicSqrtEnclosure.enclose x.num.toNat x.den r
  have he : (x.num.toNat : ℝ) / (x.den : ℝ) = (x : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)]
    exact Rat.cast_def x |>.symm
  have h := DyadicSqrtEnclosure.enclose_spec x.num.toNat x.den_pos r
  change (z.1 : ℝ) ≤ Real.sqrt _ ∧ Real.sqrt _ ≤ (z.2 : ℝ) ∧ z.2 - z.1 ≤ 1/(2 : ℚ)^r at h
  rw [he] at h
  refine ⟨z.2, h.2.1, (sub_le_sub_left h.1 _).trans ?_⟩
  have hw : ((z.2 - z.1 : ℚ) : ℝ) ≤ ((1/(2 : ℚ)^r : ℚ) : ℝ) := Rat.cast_le.mpr h.2.2
  push_cast at hw
  exact hw

namespace Reached

variable {ι : Type} [Fintype ι] {d i : ℕ}

/-- J.4 guards at the particular rational residual passed to one LN.
The root endpoint can come from a rational bisection or dyadicRoot.
U bounds the centered coordinates (paper Uᵤ), not the upper root endpoint. -/
structure NormCall (x : ι → ℚ) (eps : ℚ) (η : ℝ) where
  τ : ℝ
  L : ℝ
  U : ℝ
  δ : ℝ
  bits : ℕ
  budget : τ ≤ η/2
  pos : 0 < L
  lower : L^2 ≤ eps
  range_bound : ∀ k, |(center x k : ℝ)| ≤ U
  root : RootBracket (radicand x eps : ℝ) δ
  root_guard : δ ≤ τ * L^2 / (2 * max 1 U)
  grid_guard : 1 / (2:ℝ)^bits ≤ τ/2

def NormCall.result {x : ι → ℚ} {eps : ℚ} {η : ℝ} (c : NormCall x eps η) : ι → ℚ :=
  fun k => roundQ c.bits (center x k / c.root.top)

theorem NormCall.accurate {x : ι → ℚ} {eps : ℚ} {η : ℝ} (c : NormCall x eps η) :
    Near (liftVec c.result) (layerNorm eps (liftVec x)) (η/2) := by
  have hvar : 0 ≤ variance (liftVec x) := by
    unfold variance mean
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hroot : c.L ≤ Real.sqrt (radicand x eps : ℝ) := by
    rw [lift_radicand]
    have h := c.lower
    exact (Real.le_sqrt c.pos.le (by nlinarith)).mpr (by linarith)
  intro k
  have hg := (roundQ_error c.bits (center x k / c.root.top)).trans c.grid_guard
  rw [Rat.cast_div] at hg
  have e := j4_coord c.root.top (c.result k) c.pos hroot (c.range_bound k)
    c.root.above c.root.width c.root_guard hg
  rw [lift_radicand, lift_center] at e
  exact e.trans c.budget

def dotQ (q : Fin d → ℚ) (z : Entry d) : ℚ := ∑ k, q k * z.key k

/-- Precision choices for this query and its actual visible prefix.
All value and dot-product bounds refer to the entries rounded at birth. -/
structure HeadBudget (q : Fin d → ℚ) (z : Fin (i+1) → Entry d) (η : ℝ) where
  τ : ℝ
  V : ℝ
  D : ℝ
  δ : ℝ
  bits : ℕ
  b : ℕ
  bpos : 1 ≤ b
  width_pos : 0 < d
  pos : 0 < τ
  unit : τ ≤ 1
  budget : τ ≤ η/2
  value_bound : ∀ j k, |((z j).value k : ℝ)| ≤ V
  dot_bound : ∀ j, |(dotQ q (z j) : ℝ)| ≤ D
  root : RootBracket (d:ℝ) δ
  scale_guard : δ ≤ τ / (8 * max 1 V) / max 1 D
  weight_guard : 1/(2:ℝ)^b ≤ τ / (8 * ((i:ℝ)+1) * max 1 V)
  grid_guard : 1/(2:ℝ)^bits ≤ τ/2

variable {q : Fin d → ℚ} {z : Fin (i+1) → Entry d} {η : ℝ}

def HeadBudget.scores (c : HeadBudget q z η) (j : Fin (i+1)) : ℚ :=
  (1 / c.root.top) * dotQ q (z j)

theorem HeadBudget.scores_close (c : HeadBudget q z η) (j : Fin (i+1)) :
    |(c.scores j : ℝ) - score (liftVec q) (z j).real.key| ≤ c.τ / (8 * max 1 c.V) := by
  have hr : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast c.width_pos)
  have hg := j4_reciprocal c.root.top zero_lt_one hr c.root.above c.root.width
  rw [one_pow, div_one] at hg
  have hp : 0 ≤ c.τ / (8 * max 1 c.V) :=
    div_nonneg c.pos.le (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _)))
  have hd := j3_scale_error _ _ _ _ _ (c.dot_bound j) hp (hg.trans c.scale_guard)
  unfold HeadBudget.scores score
  rw [Rat.cast_mul, Rat.cast_div, Rat.cast_one]
  have hdot : (dotQ q (z j) : ℝ) = ∑ k, liftVec q k * (z j).real.key k := by
    simp [dotQ, liftVec, Entry.real]
  rw [← hdot, div_eq_inv_mul (dotQ q (z j) : ℝ), ← one_div]
  exact hd

/-- A certificate for J.2 is used only at the shifted rational scores
actually seen by this head. -/
structure HeadCall (q : Fin d → ℚ) (z : Fin (i+1) → Entry d) (η : ℝ) where
  plan : HeadBudget q z η
  peak : Fin (i+1)
  maximal : ∀ j, plan.scores j ≤ plan.scores peak
  weights : Fin (i+1) → ℚ
  nonneg : ∀ j, 0 ≤ weights j
  exact_one : weights peak = 1
  error : ∀ j, |(weights j : ℝ) -
    Real.exp ((plan.scores j : ℝ) - plan.scores peak)| ≤ 1/(2:ℝ)^plan.b

def HeadCall.result (c : HeadCall q z η) (k : Fin d) : ℚ :=
  roundQ c.plan.bits ((∑ j, c.weights j * (z j).value k) / (∑ j, c.weights j))

theorem HeadCall.accurate (c : HeadCall q z η) :
    Near (liftVec c.result) (cacheRead (liftVec q) (fun j => (z j).real)) η := by
  intro k
  let s := fun j => (c.plan.scores j : ℝ)
  let t := fun j => score (liftVec q) (z j).real.key
  let v := fun j => ((z j).value k : ℝ)
  have hv : ∀ j, |v j| ≤ c.plan.V := fun j => c.plan.value_bound j k
  have hs := j3_score_error s t v hv c.plan.pos c.plan.unit c.plan.scores_close
  have hw := j3_weight_error s v c.weights (s c.peak) hv c.plan.pos c.nonneg
    ⟨c.peak,c.exact_one⟩ (fun j => (c.error j).trans c.plan.weight_guard)
  let mid := (∑ j, (c.weights j : ℝ) * v j) / (∑ j, (c.weights j : ℝ))
  have hg : |(c.result k : ℝ) - mid| ≤ c.plan.τ / 2 := by
    have he := (roundQ_error c.plan.bits
      ((∑ j, c.weights j * (z j).value k) / (∑ j, c.weights j))).trans c.plan.grid_guard
    simp only [Rat.cast_div, Rat.cast_sum, Rat.cast_mul] at he
    exact he
  let approx := ∑ j, softmax s j * v j
  let exactValue := ∑ j, softmax t j * v j
  change |(c.result k : ℝ) - exactValue| ≤ η
  refine (abs_sub_le _ mid _).trans ((add_le_add hg
    ((abs_sub_le mid approx exactValue).trans (add_le_add hw hs))).trans ?_)
  linarith [c.plan.budget,c.plan.pos]

end Reached

namespace Reached

/-- J.3 with an actual maximum and the rational algorithm of J.2.
The selected index is immaterial, even for tied scores. -/
noncomputable def HeadBudget.evaluate {d i : ℕ} {q : Fin d → ℚ} {z : Fin (i+1) → Entry d}
    {η : ℝ} (c : HeadBudget q z η) : HeadCall q z η := by
  have best : ∃ k : Fin (i+1), k ∈ Finset.univ ∧
      ∀ j ∈ Finset.univ, c.scores j ≤ c.scores k :=
    Finset.exists_max_image Finset.univ c.scores Finset.univ_nonempty
  let peak := Classical.choose best
  have hp (j) : c.scores j ≤ c.scores peak :=
    (Classical.choose_spec best).2 j (Finset.mem_univ _)
  refine { plan := c, peak := peak, maximal := hp,
           weights := fun j => j2exp c.b (c.scores j - c.scores peak),
           nonneg := fun _ => j2exp_nonneg _ _, exact_one := by simp only [sub_self, j2exp_zero], error := ?_ }
  intro j
  have e := j2exp_error c.b (c.scores j - c.scores peak) c.bpos (sub_nonpos.mpr (hp j))
  rw [Rat.cast_sub] at e
  exact e

variable {ι : Type} [Fintype ι] {a N guard d : ℕ} {h : AffineHead ι d}
  {x : ℕ → ι → ℚ}

/-- History up to and including i. Each entry is rounded on its own row. -/
def visible (a N guard : ℕ) (h : AffineHead ι d) (x : ℕ → ι → ℚ)
    (i : ℕ) (j : Fin (i+1)) : Entry d := born a N guard h x j.val

theorem visible_old (i : ℕ) (j : Fin (i+1)) :
    visible a N guard h x (i+1) j.castSucc = visible a N guard h x i j := rfl

theorem visible_new (i : ℕ) :
    visible a N guard h x i (Fin.last i) = born a N guard h x i := rfl

abbrev Plan (a N guard : ℕ) (h : AffineHead ι d) (x : ℕ → ι → ℚ) :=
  ∀ i, HeadBudget (affine h.WQ h.bQ (x i)) (visible a N guard h x i) (rowError a N i)

noncomputable def toHeadTrace (p : Plan a N guard h x) :
    HeadTrace h a N (fun i => liftVec (x i)) where
  saved i := (born a N guard h x i).real
  output i := liftVec (p i).evaluate.result
  key_error i k := by
    change |(grid a N guard i (affine h.WK h.bK (x i) k) : ℝ) -
      (qmul h.WK (liftVec (x i)) + fun j => (h.bK j : ℝ)) k| ≤ _
    rw [grid_eq, ← lift_affine]
    exact floorRow_error _ _ _ _ _
  value_error i k := by
    change |(grid a N guard i (affine h.WV h.bV (x i) k) : ℝ) -
      (qmul h.WV (liftVec (x i)) + fun j => (h.bV j : ℝ)) k| ≤ _
    rw [grid_eq, ← lift_affine]
    exact floorRow_error _ _ _ _ _
  read_error i := by
    have e := (p i).evaluate.accurate
    rw [lift_affine] at e
    exact e

noncomputable def answers (B : Layer ι) (p : ∀ j, Plan a N guard (B.heads j) x) (i : ℕ) :
    ∀ j, Fin (B.width j) → ℚ := fun j => (p j i).evaluate.result

def Applies (v y : ι → ℚ) (eps : ℚ) (η : ℝ) (bits : Option ℕ) : Prop :=
  ∃ n : NormCall v eps η, y = n.result ∧ ∀ r, bits = some r → n.bits = r

theorem Applies.accurate {v y : ι → ℚ} {eps : ℚ} {η : ℝ} {bits : Option ℕ}
    (p : Applies v y eps η bits) : Near (liftVec y) (layerNorm eps (liftVec v)) (η/2) := by
  obtain ⟨n,rfl,_⟩ := p
  exact n.accurate

/-- J.5 (1)–(3). Both normalizations receive exactly their rational
predecessors in (J.9), including the first LN's rounded output.
For the last LN the persistent grid is used once (p.136). -/
structure Block (a N guard : ℕ) (B : Layer ι) (last : Bool) (x : ℕ → ι → ℚ) where
  heads : ∀ j, Plan a N guard (B.heads j) x
  mid : ℕ → ι → ℚ
  output : ℕ → ι → ℚ
  first : ∀ i, Applies (residual₁ B (x i) (answers B heads i)) (mid i) B.eps
    (rowError a N i) none
  second : ∀ i, Applies (residual₂ B (mid i)) (output i) B.eps (rowError a N i)
    (if last then some (a * (N^8 + (i+1)) + guard) else none)

variable {B : Layer ι} {last : Bool}

theorem Block.last_grid (c : Block a N guard B true x) (i : ℕ) :
    ∃ n : NormCall (residual₂ B (c.mid i)) B.eps (rowError a N i),
      ∀ k, c.output i k = grid a N guard i (center (residual₂ B (c.mid i)) k / n.root.top) := by
  obtain ⟨n,e,p⟩ := c.second i
  refine ⟨n, fun k => ?_⟩
  rw [e, NormCall.result, grid, p _ rfl]

noncomputable def Block.finish (c : Block a N guard B last x) (i : ℕ) :
    RoundedFinish B (liftVec (x i)) (fun j => (toHeadTrace (c.heads j)).output i)
      (liftVec (c.output i)) (rowError a N i) := by
  have hη : rowError a N i / 2 ≤ rowError a N i :=
    half_le_self (by unfold rowError; positivity)
  refine ⟨liftVec (c.mid i), ?_, ?_⟩
  · have e := (c.first i).accurate
    rw [lift_residual₁] at e
    exact fun k => (e k).trans hη
  · have e := (c.second i).accurate
    rw [lift_residual₂] at e
    exact fun k => (e k).trans hη

/-- A certificate only mentions rows in the actual word trace. There is
no assumption on inexact real-valued operations away from these rows. -/
inductive Graph (a N guard : ℕ) :
    List (Layer ι) → (ℕ → ι → ℚ) → (ℕ → ι → ℚ) → Prop where
  | nil (x : ℕ → ι → ℚ) : Graph a N guard [] x x
  | cons {B : Layer ι} {bs : List (Layer ι)} {x z : ℕ → ι → ℚ}
      (c : Block a N guard B bs.isEmpty x)
      (tail : Graph a N guard bs c.output z) : Graph a N guard (B :: bs) x z

variable [Nonempty ι] {bs : List (Layer ι)} {z : ℕ → ι → ℚ}

theorem Graph.layers (p : Graph a N guard bs x z) :
    Layers a N bs (fun i => liftVec (x i)) (fun i => liftVec (z i)) := by
  induction p with
  | nil => exact .nil _
  | cons c _ ih => exact .cons (fun j => toHeadTrace (c.heads j)) c.finish ih

structure Alphabet (ι : Type) where
  bos : ι → ℚ
  bit : Bool → ι → ℚ
  eos : ι → ℚ

def Alphabet.tokens (T : Alphabet ι) : Tokens ι :=
  ⟨liftVec T.bos, fun b => liftVec (T.bit b), liftVec T.eos⟩

def Alphabet.prompt (T : Alphabet ι) (w : List Bool) : ℕ → ι → ℚ
  | 0 => T.bos
  | j+1 => match w[j]? with
    | some b => T.bit b
    | none => T.eos

omit [Fintype ι] [Nonempty ι] in
theorem Alphabet.lift_prompt (T : Alphabet ι) (w : List Bool) (i : ℕ) :
    liftVec (T.prompt w i) = T.tokens.prompt w i := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Alphabet.prompt, Tokens.prompt]
    cases w[i]? <;> rfl

/-- The same stored final vector is observed and fed back without re-encoding. -/
structure Run (T : Alphabet ι) (bs : List (Layer ι)) (a guard : ℕ) (w : List Bool) where
  input : ℕ → ι → ℚ
  output : ℕ → ι → ℚ
  graph : Graph a (w.length+2) guard bs input output
  prompt : ∀ i ≤ w.length + 1, input i = T.prompt w i
  feedback : ∀ i, w.length + 1 ≤ i → input (i+1) = output i

variable {T : Alphabet ι} {w : List Bool}

def Run.stored (r : Run T bs a guard w) : StoredRun T.tokens bs a w where
  input i := liftVec (r.input i)
  output i := liftVec (r.output i)
  layers := r.graph.layers
  prompt i hi := by rw [r.prompt i hi, Alphabet.lift_prompt]
  feedback i hi := by rw [r.feedback i hi]

def readout (run : ∀ w, Run T bs a guard w) (j : ι) : Readout :=
  fun w s => liftVec ((run w).output (w.length + 1 + s)) j

/-- A fixed recognizer with certified rational traces satisfies Theorem 7.
The separation recurrence and local operation errors are derived here.
Only the range and precision choices along the graph
need to be certified. -/
theorem first_lower (ha : 0 < a) (run : ∀ w, Run T bs a guard w) (j : ι)
    {deadline : Option (ℕ → ℕ)} {low high : ℝ}
    (D : RecognizesFIRST (readout run j) deadline low high) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ u : List Bool, n₀ ≤ u.length + 1 →
      ∃ s : ℕ, FirstHit (readout run j) deadline high (true :: u) s ∧
        c * Real.log (((u.length+1 : ℕ) : ℝ) + 2) ≤ (s : ℝ) :=
  Coconut.T7FirstLower.first_lower ha (fun w => (run w).stored) j D

end Reached

/-! ## Constructing the local certificates from I.4–J.5 range and guard data -/

namespace Reached

private theorem precision_exists (width δ : ℚ) (hδ : 0 < δ) :
    ∃ t : ℕ, width / (2:ℚ)^t ≤ δ := by
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (width / δ) (show (1:ℚ) < 2 by norm_num)
  exact ⟨t, (div_le_iff₀ (by positivity)).mpr
    ((div_le_iff₀ hδ).mp ht.le |>.trans_eq (mul_comm _ _))⟩

/-- Least number of halvings meeting a rational width test (J.7).
For unit width this is the fractional-bit selection test. -/
noncomputable def precision (width δ : ℚ) (hδ : 0 < δ) : ℕ :=
  Nat.find (precision_exists width δ hδ)

theorem precision_spec (width δ : ℚ) (hδ : 0 < δ) :
    width / (2:ℚ)^precision width δ hδ ≤ δ ∧
    ∀ t < precision width δ hδ, δ < width / (2:ℚ)^t :=
  ⟨Nat.find_spec (precision_exists width δ hδ), fun _ ht =>
    lt_of_not_ge (Nat.find_min (precision_exists width δ hδ) ht)⟩

/-- J.4 uses the exact midpoint when it is a root. Otherwise the right
endpoint of the last interval is returned. -/
def bisect (A : ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, _, U => U
  | t+1, L, U =>
    let m := (L+U)/2
    if m^2 = A then m
    else if m^2 < A then bisect A t m U else bisect A t L m

theorem bisect_spec (A : ℚ) (t : ℕ) (L U : ℚ) (hp : 0 ≤ L) (hlu : L ≤ U)
    (hl : L^2 ≤ A) (hu : A ≤ U^2) :
    Real.sqrt A ≤ (bisect A t L U : ℝ) ∧
      (bisect A t L U : ℝ) - Real.sqrt A ≤ (((U-L)/(2:ℚ)^t : ℚ) : ℝ) := by
  induction t generalizing L U with
  | zero =>
    simp only [bisect, pow_zero, div_one, Rat.cast_sub]
    exact ⟨Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hp.trans hlu, by exact_mod_cast hu⟩,
      sub_le_sub_left (Real.le_sqrt_of_sq_le (by exact_mod_cast hl)) _⟩
  | succ t ih =>
    let m := (L+U)/2
    have hm : L ≤ m := by dsimp [m]; linarith
    have hM : m ≤ U := by dsimp [m]; linarith
    have hmp := hp.trans hm
    rw [bisect]
    change Real.sqrt A ≤ ((if m^2 = A then m else if m^2 < A then bisect A t m U
      else bisect A t L m : ℚ) : ℝ) ∧ _
    by_cases he : m^2 = A
    · simp only [m] at he hmp
      simp only [m, he, ↓reduceIte]
      have eq : Real.sqrt (A : ℝ) = (((L+U)/2 : ℚ) : ℝ) := by
        rw [← he, Rat.cast_pow, Real.sqrt_sq (by exact_mod_cast hmp)]
      rw [eq, sub_self]
      exact ⟨le_rfl, Rat.cast_nonneg.mpr (div_nonneg (sub_nonneg.mpr hlu) (by positivity))⟩
    · by_cases hlt : m^2 < A
      · have hw : (U-L)/(2:ℚ)^(t+1) = (U-m)/2^t := by
          rw [pow_succ]; dsimp [m]; field_simp; ring
        rw [hw]
        simpa only [m, if_neg (show ¬((L+U)/2)^2 = A from he),
          if_pos (show ((L+U)/2)^2 < A from hlt)] using ih m U hmp hM hlt.le hu
      · have hw : (U-L)/(2:ℚ)^(t+1) = (m-L)/2^t := by
          rw [pow_succ]; dsimp [m]; field_simp; ring
        rw [hw]
        simpa only [m, if_neg (show ¬((L+U)/2)^2 = A from he),
          if_neg (show ¬((L+U)/2)^2 < A from hlt)] using ih L m hp hm hl (le_of_not_gt hlt)

noncomputable def bisection (A L U δ : ℚ) (hδ : 0 < δ) (hp : 0 ≤ L) (hlu : L ≤ U)
    (hl : L^2 ≤ A) (hu : A ≤ U^2) : RootBracket (A : ℝ) (δ : ℝ) :=
  let t := precision (U-L) δ hδ
  let h := bisect_spec A t L U hp hlu hl hu
  ⟨bisect A t L U, h.1, h.2.trans (Rat.cast_le.mpr (precision_spec (U-L) δ hδ).1)⟩

end Reached

namespace Reached

/-- The part of I.4 and the persistent-guard test needed for one layer.
The paper's extra dimension factor in the guard is at least one. -/
structure Allocation (guard : ℕ) where
  Cev : ℚ
  M : ℚ
  c_bound : 1 ≤ Cev
  m_bound : 3 ≤ M
  store : 2 * Cev * M ≤ (2:ℚ)^guard

variable {i guard : ℕ}

def Allocation.zeta (A : Allocation guard) (a N i : ℕ) : ℚ :=
  1 / (2:ℚ)^(a * (N^8 + (i+1))) / A.Cev / A.M

theorem Allocation.bounds (A : Allocation guard) (a N i : ℕ) :
    0 < A.zeta a N i ∧ A.zeta a N i ≤ 1 ∧
    (A.zeta a N i : ℝ) ≤ rowError a N i / 2 ∧
    1 / (2:ℚ)^(a * (N^8 + (i+1)) + guard) ≤ A.zeta a N i / 2 := by
  let q := a * (N^8 + (i+1))
  have hc := A.c_bound
  have hm := A.m_bound
  have cp : 0 < A.Cev := by linarith
  have mp : 0 < A.M := by linarith
  have hq : 1 ≤ (2:ℚ)^q := one_le_pow₀ (by norm_num)
  have hcm : 2 ≤ A.Cev * A.M := by nlinarith
  have hhalf : A.zeta a N i ≤ 1/(2:ℚ)^q / 2 := by
    unfold Allocation.zeta
    rw [div_div, div_div, div_div]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hcm (by positivity))
  refine ⟨by unfold Allocation.zeta; positivity, ?_, ?_, ?_⟩
  · exact hhalf.trans (by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1) hq])
  · have h : (A.zeta a N i : ℝ) ≤ ((1/(2:ℚ)^q / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hhalf
    push_cast at h
    exact h
  · unfold Allocation.zeta
    rw [pow_add, div_div, div_div, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ = (2:ℚ)^q * (2 * A.Cev * A.M) := by dsimp [q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left A.store (by positivity)

/-- Instantiate J.4 on the actual head width, with initial interval [1,d+1]. -/
noncomputable def scaleBracket (d : ℕ) (hd : 0 < d) (δ : ℚ) (hδ : 0 < δ) :
    RootBracket (d : ℝ) (δ : ℝ) := by
  have h : (1:ℚ) ≤ d := by exact_mod_cast hd
  have r := bisection (d:ℚ) 1 (d+1) δ hδ zero_le_one (by linarith) (by simpa using h) (by nlinarith)
  rw [Rat.cast_natCast] at r
  exact r

theorem precision_grid {τ : ℚ} (hp : 0 < τ) {dim : ℚ} (hd : 1 ≤ dim) :
    1/(2:ℚ)^(precision 1 (τ / (2 * dim)) (by positivity)) ≤
      τ/2 :=
  (precision_spec _ _ _).1.trans
    (div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith))

/-- Given effective range bounds at this query/prefix, the scale and
exponential precision are determined by J.3–J.4. Temporary grid bits
can use any vector dimension bound meeting the coordinate test. -/
noncomputable def Allocation.head {d : ℕ} (A : Allocation guard) (a N : ℕ)
    (q : Fin d → ℚ) (z : Fin (i+1) → Entry d) (hd : 0 < d)
    (V D : ℚ) (hv : ∀ j k, |(z j).value k| ≤ V) (hD : ∀ j, |dotQ q (z j)| ≤ D)
    (bits : ℕ) (hg : 1/(2:ℚ)^bits ≤ A.zeta a N i / 2) :
    HeadBudget q z (rowError a N i) := by
  let τ := A.zeta a N i
  obtain ⟨hp,hu,hη,_⟩ := A.bounds a N i
  have ht : 0 < τ := hp
  have v : 1 ≤ max 1 V := le_max_left _ _
  have d' : 1 ≤ max 1 D := le_max_left _ _
  let δ := τ / (8 * max 1 V) / max 1 D
  let μ := τ / (8 * ((i:ℚ)+1) * max 1 V)
  have hδ : 0 < δ := by unfold δ; positivity
  have hμ : 0 < μ := by unfold μ; positivity
  have hlt : μ < 1 := by
    unfold μ
    rw [div_lt_iff₀ (by positivity)]
    have hz : 8 ≤ 8 * ((i:ℚ)+1) := by linarith [(Nat.cast_nonneg (α := ℚ) i)]
    change τ ≤ 1 at hu
    nlinarith
  let b := precision 1 μ hμ
  have hb : 1/(2:ℚ)^b ≤ μ := (precision_spec 1 μ hμ).1
  have hpos : 1 ≤ b := by
    by_contra! h
    have : b = 0 := by omega
    rw [this, pow_zero, div_one] at hb
    exact not_lt_of_ge hb hlt
  refine { τ := τ, V := V, D := D, δ := δ, bits := bits, b := b, bpos := hpos,
           width_pos := hd, pos := by exact_mod_cast ht, unit := by exact_mod_cast hu,
           budget := hη, value_bound := ?_, dot_bound := ?_, root := scaleBracket d hd δ hδ,
           scale_guard := ?_, weight_guard := ?_, grid_guard := ?_ }
  · intro j k
    exact_mod_cast hv j k
  · intro j
    exact_mod_cast hD j
  · simp [δ]
  · unfold μ at hb
    have h := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at h
    exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr hg
    push_cast at h
    exact h

/-- I.5/J.4 range data. The only input-specific tests concern the
centered values and the radicand of this particular residual. -/
structure NormRange {ι : Type} [Fintype ι] (x : ι → ℚ) (eps : ℚ) where
  L : ℚ
  U : ℚ
  K : ℚ
  positive : 0 < L
  ordered : L ≤ U
  lower : L^2 ≤ eps
  upper : radicand x eps ≤ U^2
  bound : ∀ k, |center x k| ≤ K

variable {ι : Type} [Fintype ι] {x : ι → ℚ} {eps : ℚ}

noncomputable def Allocation.norm (A : Allocation guard) (a N i : ℕ)
    (r : NormRange x eps) (bits : ℕ) (hg : 1/(2:ℚ)^bits ≤ A.zeta a N i / 2) :
    NormCall x eps (rowError a N i) := by
  let τ := A.zeta a N i
  let δ := τ * r.L^2 / (2 * max 1 r.K)
  have ht : 0 < τ := (A.bounds a N i).1
  have hl := r.positive
  have hδ : 0 < δ := by unfold δ; positivity
  have hlow : r.L^2 ≤ radicand x eps := by
    apply r.lower.trans
    unfold radicand
    exact le_add_of_nonneg_left
      (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  refine { τ := τ, L := r.L, U := r.K, δ := δ, bits := bits,
           budget := (A.bounds a N i).2.2.1, pos := by exact_mod_cast hl,
           lower := by exact_mod_cast r.lower, range_bound := ?_,
           root := bisection _ _ _ _ hδ hl.le r.ordered hlow r.upper,
           root_guard := ?_, grid_guard := ?_ }
  · intro k
    exact_mod_cast r.bound k
  · simp [δ]
  · have h := (Rat.cast_le (K := ℝ)).mpr hg
    push_cast at h
    exact h

/-- Specialize the last LN to the same persistent grid as every new KV.
No intermediate rounding, and no second storage pass. -/
noncomputable def Allocation.finalNorm (A : Allocation guard) (a N i : ℕ)
    (r : NormRange x eps) : NormCall x eps (rowError a N i) :=
  A.norm a N i r (a * (N^8 + (i+1)) + guard) (A.bounds a N i).2.2.2

theorem Allocation.last_applies (A : Allocation guard) (a N i : ℕ) (r : NormRange x eps) :
    Applies x (A.finalNorm a N i r).result eps (rowError a N i)
      (some (a * (N^8 + (i+1)) + guard)) := by
  refine ⟨A.finalNorm a N i r, rfl, ?_⟩
  intro s hs
  cases hs
  rfl

end Reached

namespace Reached

/-- Numeric bounds checked on a visible prefix. The coordinate tolerance
uses the supplied effective dimension factor, e.g. an upper bound on √d. -/
structure HeadRange {d i : ℕ} (q : Fin d → ℚ) (z : Fin (i+1) → Entry d) where
  V : ℚ
  D : ℚ
  value : ∀ j k, |(z j).value k| ≤ V
  dot : ∀ j, |dotQ q (z j)| ≤ D
  dim : ℚ
  dim_one : 1 ≤ dim

variable {guard d : ℕ} {ι : Type} [Fintype ι]

noncomputable def Allocation.plan (A : Allocation guard) (a N : ℕ)
    (h : AffineHead ι d) (x : ℕ → ι → ℚ)
    (r : ∀ i, HeadRange (affine h.WQ h.bQ (x i)) (visible a N guard h x i)) :
    Plan a N guard h x :=
  fun i => A.head a N _ _ h.width_pos (r i).V (r i).D (r i).value (r i).dot _
    (precision_grid (A.bounds a N i).1 (r i).dim_one)

noncomputable def Allocation.tempNorm (A : Allocation guard) (a N i : ℕ)
    {x : ι → ℚ} {eps : ℚ} (r : NormRange x eps) (dim : ℚ) (hd : 1 ≤ dim) :
    NormCall x eps (rowError a N i) :=
  A.norm a N i r _ (precision_grid (A.bounds a N i).1 hd)

/-- Assemble a J.5 block from scalar ranges on this input alone.
The head calculations determine the first residual. Its actual normalized
value determines the inputs required by the second range witness. -/
noncomputable def Allocation.block (A : Allocation guard) (a N : ℕ)
    (B : Layer ι) (last : Bool) (x : ℕ → ι → ℚ)
    (dim : ℚ) (hd : 1 ≤ dim)
    (rh : ∀ j i, HeadRange (affine (B.heads j).WQ (B.heads j).bQ (x i))
      (visible a N guard (B.heads j) x i))
    (r₁ : ∀ i, NormRange (residual₁ B (x i)
      (answers B (fun j => A.plan a N (B.heads j) x (rh j)) i)) B.eps)
    (r₂ : ∀ i, NormRange (residual₂ B (A.tempNorm a N i (r₁ i) dim hd).result) B.eps) :
    Block a N guard B last x := by
  let second := fun i => if last then A.finalNorm a N i (r₂ i)
    else A.tempNorm a N i (r₂ i) dim hd
  refine { heads := fun j => A.plan a N (B.heads j) x (rh j),
           mid := fun i => (A.tempNorm a N i (r₁ i) dim hd).result,
           output := fun i => (second i).result, first := ?_, second := ?_ }
  · intro i
    exact ⟨A.tempNorm a N i (r₁ i) dim hd, rfl, fun _ e => by contradiction⟩
  · intro i
    cases last with
    | false => exact ⟨A.tempNorm a N i (r₂ i) dim hd, rfl, fun _ e => by contradiction⟩
    | true => exact A.last_applies a N i (r₂ i)

end Reached

end Coconut.T7FirstLower

/-! ## Theorem 7 from fixed rational parameters (145 pages, I.1–I.5 and J.5)

`Coconut.T7FirstLower.Reached.Fixed.first_lower` takes a rational alphabet,
a list of layers, a positive schedule coefficient and the recognition
hypothesis at a stored coordinate. The run and all range certificates are
constructed below. We fix conservative rational upper bounds via sums of
absolute entries and integer dimension bounds. The radius is uniform over
the word, length, layer and feedback time. A bounded prefix is extended
one row at a time. This construction never appeals to a bound whose
hypotheses already require a completed run.

The numerical result here concerns the stored coordinates used in §6.3.
It does not require a cost bound for a bit-machine implementation. -/

namespace Coconut.T7FirstLower.Reached.Fixed

section

namespace Budget

variable {ι : Type} [Fintype ι]

/-- I.5 bounds a Euclidean operator norm by the sum of the absolute entries. -/
def amp {α β : Type} [Fintype α] [Fintype β] (W : Matrix α β ℚ) : ℚ :=
  ∑ a, ∑ b, |W a b|

def bias {α : Type} [Fintype α] (b : α → ℚ) : ℚ := ∑ i, |b i|

theorem amp_nonneg {α β : Type} [Fintype α] [Fintype β] (W : Matrix α β ℚ) : 0 ≤ amp W :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg (W a b)

theorem bias_nonneg {α : Type} [Fintype α] (b : α → ℚ) : 0 ≤ bias b :=
  Finset.sum_nonneg fun i _ => abs_nonneg (b i)

/-- Rational bound on the norm of a vector with common coordinate radius R. -/
def inputRadius (ι : Type) [Fintype ι] (R : ℚ) : ℚ :=
  ((Fintype.card ι : ℚ) + 1) * max 1 R

def Q {d : ℕ} (R : ℚ) (h : AffineHead ι d) : ℚ :=
  ((d : ℚ) + 1) * (amp h.WQ * inputRadius ι R + bias h.bQ)

def K {d : ℕ} (R : ℚ) (h : AffineHead ι d) : ℚ :=
  ((d : ℚ) + 1) * (amp h.WK * inputRadius ι R + bias h.bK + 1)

def V {d : ℕ} (R : ℚ) (h : AffineHead ι d) : ℚ :=
  ((d : ℚ) + 1) * (amp h.WV * inputRadius ι R + bias h.bV + 1)

def D {d : ℕ} (R : ℚ) (h : AffineHead ι d) : ℚ :=
  amp h.WV + 2 * V R h * (K R h * amp h.WQ + Q R h * amp h.WK)

def G {d : ℕ} (R : ℚ) (h : AffineHead ι d) : ℚ := 1 + 2 * V R h * Q R h

def residualFF (B : Layer ι) : ℚ := 1 + amp B.W2 * amp B.W1

def f (B : Layer ι) : ℚ := residualFF B / B.eps

/-- (I.9) with scale bounded by one and the head norm bounded by a sum. -/
def A (R : ℚ) (B : Layer ι) : ℚ :=
  f B * (1 + amp B.WO * ∑ j, D R (B.heads j))

/-- (I.11), using H as an integer upper bound on its square root. -/
def M (R : ℚ) (B : Layer ι) : ℚ :=
  3 + f B * amp B.WO * ((∑ j, G R (B.heads j)) + (B.H : ℚ))
    + max 1 (1 / B.eps) * residualFF B

theorem three_le_M (R : ℚ) (B : Layer ι) : 3 ≤ M R B := by
  have hrad : 0 ≤ inputRadius ι R :=
    mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
  have hQ {d} (h : AffineHead ι d) : 0 ≤ Q R h :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (amp_nonneg _) hrad) (bias_nonneg _))
  have hV {d} (h : AffineHead ι d) : 0 ≤ V R h :=
    mul_nonneg (by positivity)
      (add_nonneg (add_nonneg (mul_nonneg (amp_nonneg _) hrad) (bias_nonneg _)) zero_le_one)
  have hG {d} (h : AffineHead ι d) : 0 ≤ G R h :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) (hV h)) (hQ h))
  have hw : 0 ≤ residualFF B := add_nonneg zero_le_one (mul_nonneg (amp_nonneg _) (amp_nonneg _))
  have hf : 0 ≤ f B := div_nonneg hw B.eps_pos.le
  have headCost : 0 ≤ f B * amp B.WO * ((∑ j, G R (B.heads j)) + (B.H : ℚ)) := mul_nonneg (mul_nonneg hf (amp_nonneg B.WO))
    (add_nonneg (Finset.sum_nonneg fun j _ => hG (B.heads j))
      (show (0 : ℚ) ≤ B.H by positivity))
  have tailCost := mul_nonneg (zero_le_one.trans (le_max_left 1 (1 / B.eps))) hw
  unfold M
  linarith

/-- Max over a finite list of nonnegative budget entries, also valid for no heads/layers. -/
def high : List ℚ → ℚ
  | [] => 0
  | x :: xs => max x (high xs)

theorem le_high {x : ℚ} {xs : List ℚ} (hx : x ∈ xs) : x ≤ high xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · exact h ▸ le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- Every layer contributes its key and value coefficient using its incoming
r. Only the terminal hidden error uses the final recursively updated r. -/
def recordGains (R : ℚ) : List (Layer ι) → ℚ → List ℚ
  | [], r => [r]
  | B :: bs, r =>
    List.ofFn (fun j : Fin B.H =>
      max (amp (B.heads j).WK * r + 1) (amp (B.heads j).WV * r + 1))
      ++ recordGains R bs (A R B * r + 1)

def Cev (R : ℚ) (bs : List (Layer ι)) : ℚ := max 1 (high (recordGains R bs 0))

def maxM (R : ℚ) (bs : List (Layer ι)) : ℚ := max 3 (high (bs.map (M R)))

theorem le_maxM (R : ℚ) {bs : List (Layer ι)} (B : Layer ι) (hb : B ∈ bs) :
    M R B ≤ maxM R bs :=
  (le_high (List.mem_map.mpr ⟨B, hb, rfl⟩)).trans (le_max_right _ _)

/-- The residual width and each head width cover the persistent hidden, key
and value vectors. The unit floor also covers an empty layer list. -/
def headDim (B : Layer ι) : ℚ := high (List.ofFn (fun j : Fin B.H => (B.width j : ℚ)))

def dStar (bs : List (Layer ι)) : ℚ :=
  max 1 (max (Fintype.card ι : ℚ) (high (bs.map headDim)))

theorem head_width_le {bs : List (Layer ι)} (B : Layer ι) (hb : B ∈ bs) (j : Fin B.H) :
    (B.width j : ℚ) ≤ dStar bs := by
  have hh : (B.width j : ℚ) ≤ headDim B :=
    le_high (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hB : headDim B ≤ high (bs.map headDim) := le_high (List.mem_map.mpr ⟨B, hb, rfl⟩)
  exact hh.trans (hB.trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem hidden_width_le (bs : List (Layer ι)) : (Fintype.card ι : ℚ) ≤ dStar bs :=
  (le_max_left _ _).trans (le_max_right _ _)

end Budget

variable {ι : Type} [Fintype ι]

noncomputable def storeBits (R : ℚ) (bs : List (Layer ι)) : ℕ :=
  precision (2 * Budget.dStar bs * Budget.Cev R bs * Budget.maxM R bs) 1 (by norm_num)

theorem storeBits_spec (R : ℚ) (bs : List (Layer ι)) :
    2 * Budget.dStar bs * Budget.Cev R bs * Budget.maxM R bs ≤ (2 : ℚ)^(storeBits R bs) := by
  have hp := (precision_spec
    (2 * Budget.dStar bs * Budget.Cev R bs * Budget.maxM R bs) 1 (by norm_num)).1
  exact ((div_le_iff₀ (by positivity)).mp hp).trans_eq (one_mul _)

noncomputable def allocation (R : ℚ) (bs : List (Layer ι)) (B : Layer ι) (hb : B ∈ bs) :
    Allocation (storeBits R bs) where
  Cev := Budget.Cev R bs
  M := Budget.M R B
  c_bound := le_max_left _ _
  m_bound := Budget.three_le_M _ _
  store := by
    have hc : 0 ≤ Budget.Cev R bs := zero_le_one.trans (le_max_left _ _)
    have hm : 0 ≤ Budget.maxM R bs :=
      (show (0 : ℚ) ≤ 3 by norm_num).trans (le_max_left _ _)
    have hd : 1 ≤ Budget.dStar bs := le_max_left _ _
    calc
      _ ≤ 2 * Budget.Cev R bs * Budget.maxM R bs :=
        mul_le_mul_of_nonneg_left (Budget.le_maxM R B hb) (by positivity)
      _ = 1 * (2 * Budget.Cev R bs * Budget.maxM R bs) := (one_mul _).symm
      _ ≤ Budget.dStar bs * (2 * Budget.Cev R bs * Budget.maxM R bs) :=
        mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by ring
      _ ≤ _ := storeBits_spec R bs

end

namespace Budget

variable {ι : Type} [Fintype ι]

/-- The hidden-error multiplier after executing exactly this prefix. -/
def hiddenGain (R : ℚ) : List (Layer ι) → ℚ → ℚ
  | [], r => r
  | B :: bs, r => hiddenGain R bs (A R B * r + 1)

theorem terminal_mem (R : ℚ) (bs : List (Layer ι)) (r : ℚ) :
    hiddenGain R bs r ∈ recordGains R bs r := by
  induction bs generalizing r with
  | nil => simp [hiddenGain, recordGains]
  | cons B bs ih => exact List.mem_append_right _ (ih _)

theorem terminal_le_Cev (R : ℚ) (bs : List (Layer ι)) : hiddenGain R bs 0 ≤ Cev R bs :=
  (le_high (terminal_mem R bs 0)).trans (le_max_right _ _)

theorem head_gain_mem (R : ℚ) (pre : List (Layer ι)) (B : Layer ι)
    (post : List (Layer ι)) (j : Fin B.H) (r : ℚ) :
    max (amp (B.heads j).WK * hiddenGain R pre r + 1)
        (amp (B.heads j).WV * hiddenGain R pre r + 1) ∈
      recordGains R (pre ++ B :: post) r := by
  induction pre generalizing r with
  | nil =>
    apply List.mem_append_left
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  | cons L pre ih => exact List.mem_append_right _ (ih _)

theorem head_gain_le_Cev (R : ℚ) (pre : List (Layer ι)) (B : Layer ι)
    (post : List (Layer ι)) (j : Fin B.H) :
    amp (B.heads j).WK * hiddenGain R pre 0 + 1 ≤ Cev R (pre ++ B :: post) ∧
    amp (B.heads j).WV * hiddenGain R pre 0 + 1 ≤ Cev R (pre ++ B :: post) := by
  have h := (le_high (head_gain_mem R pre B post j 0)).trans (le_max_right 1 _)
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

end Budget

section

/-! ## A radius fixed before the prompt, and bounded causal prefixes -/

variable {ι : Type} [Fintype ι]

/-- A common coordinate enclosure for raw and feedback inputs. Each
token's Euclidean norm is also bounded by its sum of absolute entries. -/
def radiusQ (T : Alphabet ι) : ℚ :=
  (Fintype.card ι : ℚ) + 1 +
    ∑ k, (|T.bos k| + |T.eos k| + |T.bit false k| + |T.bit true k|)

theorem radiusQ_large (T : Alphabet ι) : (Fintype.card ι : ℚ) + 1 ≤ radiusQ T :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

theorem radiusQ_nonneg (T : Alphabet ι) : 0 ≤ radiusQ T :=
  le_trans (by positivity) (radiusQ_large T)

theorem prompt_le (T : Alphabet ι) (w : List Bool) (i : ℕ) (k : ι) :
    |T.prompt w i k| ≤ radiusQ T := by
  let f := fun j => |T.bos j| + |T.eos j| + |T.bit false j| + |T.bit true j|
  have hk : f k ≤ ∑ j, f j :=
    Finset.single_le_sum (f := f) (fun _ _ => by dsimp [f]; positivity) (Finset.mem_univ k)
  have h : f k ≤ radiusQ T := hk.trans (le_add_of_nonneg_left (by positivity))
  dsimp [f] at h
  have hb := abs_nonneg (T.bos k)
  have he := abs_nonneg (T.eos k)
  have hf := abs_nonneg (T.bit false k)
  have ht := abs_nonneg (T.bit true k)
  cases i with
  | zero => change |T.bos k| ≤ _; linarith
  | succ i =>
    simp only [Alphabet.prompt]
    cases w[i]? with
    | none => change |T.eos k| ≤ _; linarith
    | some b => cases b <;> dsimp <;> linarith

abbrev Row (ι : Type) (R : ℚ) := {v : ι → ℚ // ∀ k, |v k| ≤ R}
abbrev Rows (ι : Type) (R : ℚ) := ℕ → Row ι R

variable {R : ℚ} {a N g : ℕ} {bs : List (Layer ι)}

def raw (x : Rows ι R) (i : ℕ) : ι → ℚ := (x i).val

def PrefixCausal (f : Rows ι R → Rows ι R) : Prop :=
  ∀ x y i, (∀ j ≤ i, raw x j = raw y j) → raw (f x) i = raw (f y) i

/-- Internal invariant of each suffix of the stack, with the same common
grid and bounds throughout. -/
structure Stack (ι : Type) [Fintype ι] (R : ℚ) (a N g : ℕ) (bs : List (Layer ι)) where
  eval : Rows ι R → Rows ι R
  causal : PrefixCausal eval
  graph : ∀ x, Graph a N g bs (raw x) (raw (eval x))

def emptyStack : Stack ι R a N g [] where
  eval x := x
  causal _ _ i h := h i le_rfl
  graph _ := .nil _

def prepend (B : Layer ι) (tail : Stack ι R a N g bs)
    (c : ∀ x : Rows ι R, Block a N g B bs.isEmpty (raw x))
    (bound : ∀ x i k, |(c x).output i k| ≤ R)
    (step : ∀ x y i, (∀ j ≤ i, raw x j = raw y j) → (c x).output i = (c y).output i) :
    Stack ι R a N g (B :: bs) where
  eval x := tail.eval (fun i => ⟨(c x).output i, bound x i⟩)
  causal x y i h := tail.causal _ _ i (fun j hj => step x y j (fun k hk => h k (hk.trans hj)))
  graph x := .cons (c x) (tail.graph (fun i => ⟨(c x).output i, bound x i⟩))

/-- At feedback row i only positions strictly before i are available.
A dummy zero completes the function outside that prefix. It is invisible
to the computation by causality. The subtype proves boundedness as each
row is built, before a Run exists. -/
noncomputable def feed (T : Alphabet ι) (w : List Bool)
    (F : Rows ι (radiusQ T) → Rows ι (radiusQ T)) (i : ℕ) : Row ι (radiusQ T) :=
  if i ≤ w.length + 1 then ⟨T.prompt w i, prompt_le T w i⟩
  else F (fun j => if _hj : j < i then feed T w F j
        else ⟨0, fun _ => by simpa using radiusQ_nonneg T⟩) (i - 1)
termination_by i

theorem feed_prompt (T : Alphabet ι) (w : List Bool) (F : Rows ι (radiusQ T) → Rows ι (radiusQ T))
    (i : ℕ) (hi : i ≤ w.length + 1) : raw (feed T w F) i = T.prompt w i := by
  unfold raw
  rw [feed.eq_def, if_pos hi]

theorem feed_feedback (T : Alphabet ι) (w : List Bool)
    (F : Rows ι (radiusQ T) → Rows ι (radiusQ T)) (hf : PrefixCausal F)
    (i : ℕ) (hi : w.length + 1 ≤ i) :
    raw (feed T w F) (i+1) = raw (F (feed T w F)) i := by
  unfold raw
  rw [feed.eq_def, if_neg (show ¬i+1 ≤ w.length+1 by omega), Nat.add_sub_cancel]
  apply hf
  intro j hj
  simp [raw, Nat.lt_succ_of_le hj]

noncomputable def Stack.run (T : Alphabet ι) (w : List Bool)
    (s : Stack ι (radiusQ T) a (w.length+2) g bs) : Run T bs a g w where
  input := raw (feed T w s.eval)
  output := raw (s.eval (feed T w s.eval))
  graph := s.graph _
  prompt := feed_prompt T w s.eval
  feedback := feed_feedback T w s.eval s.causal

end

/-- A rational bound valid for every row of an affine map on the box of radius R. -/
def affineCap {ι κ : Type} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℚ) (b : ι → ℚ) (R : ℚ) : ℚ :=
  ∑ j, ((∑ k, |W j k| * R) + |b j|)

theorem affineCap_nonneg {ι κ : Type} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℚ) (b : ι → ℚ) {R : ℚ} (hr : 0 ≤ R) : 0 ≤ affineCap W b R :=
  Finset.sum_nonneg fun _ _ => add_nonneg
    (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) hr) (abs_nonneg _)

theorem affine_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℚ) (b : ι → ℚ) {R : ℚ} (hr : 0 ≤ R) {x : κ → ℚ}
    (hx : ∀ k, |x k| ≤ R) (j : ι) : |affine W b x j| ≤ affineCap W b R := by
  classical
  unfold affine affineCap
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ (∑ k, |W j k| * R) + |b j| := by
      apply add_le_add_left
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx k) (abs_nonneg _)
    _ ≤ _ := Finset.single_le_sum (f := fun l => (∑ k, |W l k| * R) + |b l|)
      (fun _ _ => add_nonneg
        (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) hr) (abs_nonneg _))
      (Finset.mem_univ j)

/-- Account for a full unit of error at birth, including a dimension factor for the value. -/
def valueCap {ι : Type} [Fintype ι] {d : ℕ} (h : AffineHead ι d) (R : ℚ) : ℚ :=
  ((d : ℚ) + 1) * (affineCap h.WV h.bV R + 1)

theorem valueCap_pos {ι : Type} [Fintype ι] {d : ℕ} (h : AffineHead ι d)
    {R : ℚ} (hr : 0 ≤ R) : 0 ≤ valueCap h R :=
  mul_nonneg (by positivity) (add_nonneg (affineCap_nonneg _ _ hr) zero_le_one)

def dotCap {ι : Type} [Fintype ι] {d : ℕ} (h : AffineHead ι d) (R : ℚ) : ℚ :=
  (d : ℚ) * (affineCap h.WQ h.bQ R * (affineCap h.WK h.bK R + 1))

def mkHeadRange {ι : Type} [Fintype ι] {d i : ℕ} (h : AffineHead ι d) (R : ℚ)
    (q : Fin d → ℚ) (z : Fin (i+1) → Entry d) (hv : ∀ j k, |(z j).value k| ≤ valueCap h R)
    (hd : ∀ j, |dotQ q (z j)| ≤ dotCap h R) : HeadRange q z where
  V := valueCap h R
  D := dotCap h R
  value := hv
  dot := hd
  dim := (d : ℚ) + 1
  dim_one := by simp

private theorem gridAbs (a N g i : ℕ) (v : ℚ) : |grid a N g i v| ≤ |v| + 1 := by
  have he : |(grid a N g i v : ℝ) - (v : ℝ)| ≤ 1 := by
    apply (roundQ_error (a * (N^8 + (i+1)) + g) v).trans
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans_eq (one_div_one)
  have he' : |grid a N g i v - v| ≤ 1 := by exact_mod_cast he
  linarith [abs_sub_abs_le_abs_sub (grid a N g i v) v]

def headRange {ι : Type} [Fintype ι] {d : ℕ} (R : ℚ) (hr : 0 ≤ R) (a N g : ℕ)
    (h : AffineHead ι d) (x : ℕ → ι → ℚ) (hx : ∀ i k, |x i k| ≤ R) (i : ℕ) :
    HeadRange (affine h.WQ h.bQ (x i)) (visible a N g h x i) := by
  refine mkHeadRange h R _ _ ?_ ?_
  · intro j k
    have hV := affine_le h.WV h.bV hr (hx j.val) k
    exact (gridAbs a N g j.val _).trans ((add_le_add hV le_rfl).trans
      (le_mul_of_one_le_left (add_nonneg (affineCap_nonneg _ _ hr) zero_le_one)
        (by simp : 1 ≤ (d : ℚ) + 1)))
  · intro j
    unfold dotQ dotCap
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin d, affineCap h.WQ h.bQ R * (affineCap h.WK h.bK R + 1) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        have hK := affine_le h.WK h.bK hr (hx j.val) k
        exact mul_le_mul (affine_le h.WQ h.bQ hr (hx i) k)
          ((gridAbs a N g j.val _).trans (add_le_add hK le_rfl))
          (abs_nonneg _) (affineCap_nonneg _ _ hr)
      _ = _ := by simp

theorem result_le {d i : ℕ} {q : Fin d → ℚ} {z : Fin (i+1) → Entry d} {η : ℝ}
    (c : HeadBudget q z η) (hη : η ≤ 1) (V : ℝ) (hv : ∀ j l, |((z j).value l : ℝ)| ≤ V)
    (k : Fin d) : |c.evaluate.result k| ≤ V + 1 := by
  let s := fun j => score (liftVec q) (z j).real.key
  let y := cacheRead (liftVec q) (fun j => (z j).real) k
  have hy : |y| ≤ V := by
    calc
      _ ≤ ∑ j, |softmax s j * ((z j).value k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, softmax s j * V := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_pos (softmax_pos _ _)]
        exact mul_le_mul_of_nonneg_left (hv j k) (softmax_pos _ _).le
      _ = V := by rw [← Finset.sum_mul, softmax_sum, one_mul]
  have he : |(c.evaluate.result k : ℝ) - y| ≤ 1 := (c.evaluate.accurate k).trans hη
  have h := abs_sub_abs_le_abs_sub (c.evaluate.result k : ℝ) y
  have ho : |(c.evaluate.result k : ℝ)| ≤ V + 1 := by linarith
  simpa only [Rat.cast_abs] using ho

/-- Fixed rational limits for every invocation on the input box. The bound
on the centered vector also dominates its one-norm. -/
def normRange {ι : Type} [Fintype ι] [Nonempty ι] (R : ℚ) (hR : 0 ≤ R)
    (x : ι → ℚ) (hx : ∀ k, |x k| ≤ R) (eps : ℚ) (he : 0 < eps) : NormRange x eps := by
  have hd : (0 : ℚ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hd1 : (1 : ℚ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  have hm : |(∑ k, x k) / (Fintype.card ι : ℚ)| ≤ R := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    calc
      _ ≤ ∑ k, |x k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, R := Finset.sum_le_sum fun k _ => hx k
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hc (k : ι) : |center x k| ≤ 2 * R := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hx k) hm)
  let U := 1 + eps + (2 * R)^2
  refine ⟨min 1 eps, U, (Fintype.card ι : ℚ) * (2 * R), lt_min zero_lt_one he, ?_, ?_, ?_, ?_⟩
  · exact (min_le_left _ _).trans (by unfold U; linarith [sq_nonneg (2 * R)])
  · rw [sq]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_min zero_le_one he.le)).trans
      (by rw [one_mul]; exact min_le_right _ _)
  · have hv : (∑ k, (center x k)^2) / (Fintype.card ι : ℚ) ≤ (2 * R)^2 := by
      rw [div_le_iff₀ hd]
      calc
        _ ≤ ∑ _ : ι, (2 * R)^2 := by
          apply Finset.sum_le_sum
          intro k _
          rw [← sq_abs (center x k)]
          exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hc k)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    unfold radicand
    have hU : 1 ≤ U := by unfold U; linarith [sq_nonneg (2 * R)]
    exact (show _ ≤ U by unfold U; linarith).trans (by nlinarith)
  · intro k
    exact (hc k).trans (le_mul_of_one_le_left (by positivity) hd1)

/-- The last rounding adds at most one to a width-only coordinate bound. -/
theorem normBound {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → ℚ} {eps : ℚ} {η : ℝ}
    (c : NormCall x eps η) (hη : η ≤ 1) (he : 0 < eps) (k : ι) :
    |c.result k| ≤ (Fintype.card ι : ℚ) + 1 := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  have he' : (0 : ℝ) < eps := by exact_mod_cast he
  let v := liftVec x
  have hv : 0 ≤ variance v := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg _)
  have hp := add_pos_of_nonneg_of_pos hv he'
  have hn : |layerNorm eps v k| ≤ (Fintype.card ι : ℝ) := by
    unfold layerNorm
    rw [abs_div, abs_of_pos (Real.sqrt_pos_of_pos hp), div_le_iff₀ (Real.sqrt_pos_of_pos hp),
      ← sq_le_sq₀ (abs_nonneg _) (mul_nonneg hd.le (Real.sqrt_nonneg _)), sq_abs, mul_pow,
      Real.sq_sqrt hp.le]
    have hcard : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ)^2 := by nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard hp.le)
    rw [mul_add]
    unfold variance mean
    rw [mul_div_cancel₀ _ hd.ne']
    exact le_add_of_le_of_nonneg
      (Finset.single_le_sum (f := fun j => (v j - mean v) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ k))
      (mul_nonneg hd.le he'.le)
  have herr : |(c.result k : ℝ) - layerNorm eps v k| ≤ η / 2 := c.accurate k
  have h : |(c.result k : ℝ)| ≤ (Fintype.card ι : ℝ) + 1 := by
    calc
      _ = |(c.result k : ℝ) - layerNorm eps v k + layerNorm eps v k| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  exact_mod_cast h

section

variable {ι : Type} [Fintype ι] {R : ℚ} {g d : ℕ}

/-- Uniform coordinate bounds for concatenation and the two inputs of (J.9). -/
def concatCap (B : Layer ι) (R : ℚ) : ℚ := ∑ j, (valueCap (B.heads j) R + 1)

def firstCap (B : Layer ι) (R : ℚ) : ℚ := R + affineCap B.WO B.bO (concatCap B R)

def reluCap (B : Layer ι) (R : ℚ) : ℚ := affineCap B.W1 B.b1 R

def secondCap (B : Layer ι) (R : ℚ) : ℚ := R + affineCap B.W2 B.b2 (reluCap B R)

theorem concat_nonneg (B : Layer ι) (hr : 0 ≤ R) : 0 ≤ concatCap B R :=
  Finset.sum_nonneg fun j _ => add_nonneg (valueCap_pos (B.heads j) hr) zero_le_one

theorem first_nonneg (B : Layer ι) (hr : 0 ≤ R) : 0 ≤ firstCap B R :=
  add_nonneg hr (affineCap_nonneg _ _ (concat_nonneg B hr))

theorem second_nonneg (B : Layer ι) (hr : 0 ≤ R) : 0 ≤ secondCap B R :=
  add_nonneg hr (affineCap_nonneg _ _ (affineCap_nonneg _ _ hr))

theorem first_le (B : Layer ι) (hr : 0 ≤ R) (v : ι → ℚ)
    (hv : ∀ k, |v k| ≤ R) (o : ∀ j, Fin (B.width j) → ℚ)
    (ho : ∀ j k, |o j k| ≤ valueCap (B.heads j) R + 1) (k : ι) :
    |residual₁ B v o k| ≤ firstCap B R := by
  have hc : ∀ j : Σ j : Fin B.H, Fin (B.width j), |o j.1 j.2| ≤ concatCap B R := by
    intro j
    refine (ho j.1 j.2).trans ?_
    exact Finset.single_le_sum (f := fun l => valueCap (B.heads l) R + 1)
      (fun l _ => add_nonneg (valueCap_pos (B.heads l) hr) zero_le_one) (Finset.mem_univ _)
  exact (abs_add_le _ _).trans (add_le_add (hv k)
    (affine_le B.WO B.bO (concat_nonneg B hr) (x := fun j => o j.1 j.2) hc k))

theorem second_le (B : Layer ι) (hr : 0 ≤ R) (v : ι → ℚ)
    (hv : ∀ k, |v k| ≤ R) (k : ι) : |residual₂ B v k| ≤ secondCap B R := by
  have hp : 0 ≤ reluCap B R := affineCap_nonneg _ _ hr
  have hc : ∀ j, |max (affine B.W1 B.b1 v j) 0| ≤ reluCap B R := by
    intro j
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (affine_le _ _ hr hv j)) hp
  exact (abs_add_le _ _).trans (add_le_add (hv k)
    (affine_le B.W2 B.b2 hp (x := fun j => max (affine B.W1 B.b1 v j) 0) hc k))

theorem error_unit (a N i : ℕ) : rowError a N i ≤ 1 := by
  unfold rowError
  rw [div_le_iff₀ (by positivity), one_mul]
  exact one_le_pow₀ (by norm_num)

noncomputable def plan (A : Allocation g) (a N : ℕ) (hr : 0 ≤ R)
    (h : AffineHead ι d) (x : Rows ι R) : Plan a N g h (raw x) :=
  A.plan a N h (raw x) (headRange R hr a N g h (raw x) (fun i => (x i).property))

theorem plan_bound (A : Allocation g) (a N : ℕ) (hr : 0 ≤ R)
    (h : AffineHead ι d) (x : Rows ι R) (i : ℕ) (k : Fin d) :
    |(plan A a N hr h x i).evaluate.result k| ≤ valueCap h R + 1 := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_add, Rat.cast_one]
  exact result_le (plan A a N hr h x i) (error_unit a N i) (valueCap h R)
    (fun j l => by
      exact_mod_cast (show |(visible a N g h (raw x) i j).value l| ≤ valueCap h R from
        (headRange R hr a N g h (raw x) (fun t => (x t).property) i).value j l)) k

/-- The rational query and the frozen cache are the only data used
by a head besides its fixed scalar parameters and row indices. -/
private theorem head_same (A : Allocation g) (a N i : ℕ) (R : ℚ) (h : AffineHead ι d)
    {q q' : Fin d → ℚ} {z z' : Fin (i+1) → Entry d}
    (hv : ∀ j k, |(z j).value k| ≤ valueCap h R) (hd : ∀ j, |dotQ q (z j)| ≤ dotCap h R)
    (hv' : ∀ j k, |(z' j).value k| ≤ valueCap h R) (hd' : ∀ j, |dotQ q' (z' j)| ≤ dotCap h R)
    (eq : q = q') (ez : z = z') :
    (A.head a N q z h.width_pos _ _ hv hd _
      (precision_grid (A.bounds a N i).1 (mkHeadRange h R q z hv hd).dim_one)).evaluate.result =
    (A.head a N q' z' h.width_pos _ _ hv' hd' _
      (precision_grid (A.bounds a N i).1 (mkHeadRange h R q' z' hv' hd').dim_one)).evaluate.result := by
  subst q' z'
  rfl

theorem plan_causal (A : Allocation g) (a N : ℕ) (hr : 0 ≤ R)
    (h : AffineHead ι d) (x y : Rows ι R) (i : ℕ)
    (he : ∀ j ≤ i, raw x j = raw y j) :
    (plan A a N hr h x i).evaluate.result = (plan A a N hr h y i).evaluate.result := by
  have eq : affine h.WQ h.bQ (raw x i) = affine h.WQ h.bQ (raw y i) :=
    congrArg _ (he i le_rfl)
  have ez : visible a N g h (raw x) i = visible a N g h (raw y) i := by
    funext j
    unfold visible born
    rw [he j.val (Nat.le_of_lt_succ j.isLt)]
  let r := fun (v : Rows ι R) => headRange R hr a N g h (raw v) (fun j => (v j).property) i
  exact head_same A a N i R h (r x).value (r x).dot (r y).value (r y).dot eq ez

end

section

variable {ι : Type} [Fintype ι] [Nonempty ι] {R : ℚ} {g : ℕ}
  (A : Allocation g) (a N : ℕ) (B : Layer ι)

def dim (ι : Type) [Fintype ι] : ℚ := (Fintype.card ι : ℚ) + 1

theorem dim_one (ι : Type) [Fintype ι] : 1 ≤ dim ι :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

omit [Nonempty ι] in
theorem radius_nonneg (hR : dim ι ≤ R) : 0 ≤ R :=
  zero_le_one.trans ((dim_one ι).trans hR)

/-- Both uses of LN have fixed intervals. Only the last call uses
the common persistent grid for the hidden output. -/
noncomputable def normAt (i : ℕ) (last : Bool) {bound : ℚ} (hb : 0 ≤ bound)
    (v : ι → ℚ) (hv : ∀ k, |v k| ≤ bound) : NormCall v B.eps (rowError a N i) :=
  let r := normRange bound hb v hv B.eps B.eps_pos
  if last then A.finalNorm a N i r else A.tempNorm a N i r (dim ι) (dim_one ι)

theorem normAt_same (i : ℕ) (last : Bool) {bound : ℚ} (hb : 0 ≤ bound)
    {v w : ι → ℚ} (hv : ∀ k, |v k| ≤ bound) (hw : ∀ k, |w k| ≤ bound) (e : v = w) :
    (normAt A a N B i last hb v hv).result = (normAt A a N B i last hb w hw).result := by
  subst w
  rfl

variable (hR : dim ι ≤ R)

noncomputable def pre₁ (x : Rows ι R) (i : ℕ) : ι → ℚ :=
  residual₁ B (raw x i) (answers B
    (fun j => plan A a N (radius_nonneg hR) (B.heads j) x) i)

omit [Nonempty ι] in
theorem pre₁_bound (x : Rows ι R) (i : ℕ) :
    ∀ k, |pre₁ A a N B hR x i k| ≤ firstCap B R :=
  first_le B (radius_nonneg hR) _ (x i).property _
    (fun j => plan_bound A a N (radius_nonneg hR) (B.heads j) x i)

omit [Nonempty ι] in
theorem pre₁_causal (x y : Rows ι R) (i : ℕ) (he : ∀ j ≤ i, raw x j = raw y j) :
    pre₁ A a N B hR x i = pre₁ A a N B hR y i := by
  unfold pre₁
  rw [he i le_rfl]
  exact congrArg (residual₁ B (raw y i))
    (funext fun j => plan_causal A a N (radius_nonneg hR) (B.heads j) x y i he)

noncomputable def middle (x : Rows ι R) (i : ℕ) : ι → ℚ :=
  (normAt A a N B i false (first_nonneg B (radius_nonneg hR))
    (pre₁ A a N B hR x i) (pre₁_bound A a N B hR x i)).result

theorem middle_bound (x : Rows ι R) (i : ℕ) (k : ι) :
    |middle A a N B hR x i k| ≤ R :=
  (normBound (normAt A a N B i false (first_nonneg B (radius_nonneg hR))
    (pre₁ A a N B hR x i) (pre₁_bound A a N B hR x i)) (error_unit a N i) B.eps_pos k).trans hR

theorem middle_causal (x y : Rows ι R) (i : ℕ) (he : ∀ j ≤ i, raw x j = raw y j) :
    middle A a N B hR x i = middle A a N B hR y i :=
  normAt_same A a N B i false (first_nonneg B (radius_nonneg hR))
    (pre₁_bound A a N B hR x i) (pre₁_bound A a N B hR y i)
    (pre₁_causal A a N B hR x y i he)

noncomputable def pre₂ (x : Rows ι R) (i : ℕ) : ι → ℚ :=
  residual₂ B (middle A a N B hR x i)

theorem pre₂_bound (x : Rows ι R) (i : ℕ) :
    ∀ k, |pre₂ A a N B hR x i k| ≤ secondCap B R :=
  second_le B (radius_nonneg hR) _ (middle_bound A a N B hR x i)

/-- Build all calls by the J.5 graph on the bounded input sequence.
Neither range is a parameter of this definition. -/
noncomputable def stage (last : Bool) (x : Rows ι R) : Block a N g B last (raw x) :=
  A.block a N B last (raw x) (dim ι) (dim_one ι)
    (fun j => headRange R (radius_nonneg hR) a N g (B.heads j) (raw x)
      (fun i => (x i).property))
    (fun i => normRange _ (first_nonneg B (radius_nonneg hR))
      (pre₁ A a N B hR x i) (pre₁_bound A a N B hR x i) _ B.eps_pos)
    (fun i => normRange _ (second_nonneg B (radius_nonneg hR))
      (pre₂ A a N B hR x i) (pre₂_bound A a N B hR x i) _ B.eps_pos)

theorem stage_bound (last : Bool) (x : Rows ι R) (i : ℕ) (k : ι) :
    |(stage A a N B hR last x).output i k| ≤ R := by
  obtain ⟨n, e, _⟩ := (stage A a N B hR last x).second i
  rw [e]
  exact (normBound n (error_unit a N i) B.eps_pos k).trans hR

theorem stage_causal (last : Bool) (x y : Rows ι R) (i : ℕ)
    (he : ∀ j ≤ i, raw x j = raw y j) :
    (stage A a N B hR last x).output i = (stage A a N B hR last y).output i :=
  normAt_same A a N B i last (second_nonneg B (radius_nonneg hR))
    (pre₂_bound A a N B hR x i) (pre₂_bound A a N B hR y i)
    (congrArg (residual₂ B) (middle_causal A a N B hR x y i he))

end

section

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Traverse a suffix using the parameters of the *entire* model, including
its one common guard. No input length, word or time enters that choice. -/
noncomputable def compileStack (T : Alphabet ι) (model : List (Layer ι)) (a N : ℕ) :
    (bs : List (Layer ι)) → bs ⊆ model →
      Stack ι (radiusQ T) a N (storeBits (radiusQ T) model) bs
  | [], _ => emptyStack
  | B :: bs, h =>
    let tail := compileStack T model a N bs (fun _ hb => h (List.mem_cons_of_mem _ hb))
    let A := allocation (radiusQ T) model B (h List.mem_cons_self)
    prepend B tail (stage A a N B (radiusQ_large T) bs.isEmpty)
      (stage_bound A a N B (radiusQ_large T) bs.isEmpty)
      (stage_causal A a N B (radiusQ_large T) bs.isEmpty)

/-- J.5 for a fixed rational NoPE network and an arbitrary word.
The row precision is a(N⁸+i) at absolute position i (BOS is 1). -/
noncomputable def run (T : Alphabet ι) (bs : List (Layer ι)) (a : ℕ) (w : List Bool) :
    Run T bs a (storeBits (radiusQ T) bs) w :=
  Stack.run T w (compileStack T bs a (w.length+2) bs (fun _ h => h))

/-- The common stored-run interface for clients, including the upper bound. -/
noncomputable def stored (T : Alphabet ι) (bs : List (Layer ι)) (a : ℕ) (w : List Bool) :
    StoredRun T.tokens bs a w :=
  (run T bs a w).stored

theorem read_stored (T : Alphabet ι) (bs : List (Layer ι)) (a : ℕ) (j : ι) :
    storedCoordinate (stored T bs a) j = readout (run T bs a) j := rfl

/-- Theorem 7, with effective fixed bounds and no run, range, local
accuracy or stability hypotheses. The deadline may be absent. -/
theorem first_lower (T : Alphabet ι) (bs : List (Layer ι)) {a : ℕ} (ha : 0 < a) (j : ι)
    {deadline : Option (ℕ → ℕ)} {low high : ℝ}
    (D : RecognizesFIRST (storedCoordinate (stored T bs a) j) deadline low high) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ u : List Bool, n₀ ≤ u.length + 1 →
      ∃ s : ℕ, FirstHit (storedCoordinate (stored T bs a) j) deadline high (true :: u) s ∧
        c * Real.log (((u.length+1 : ℕ) : ℝ) + 2) ≤ (s : ℝ) :=
  Coconut.T7FirstLower.Reached.first_lower ha (run T bs a) j D

end

section

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The exact bounded input sequence used by the run. -/
noncomputable def inputs (T : Alphabet ι) (bs : List (Layer ι)) (a : ℕ) (w : List Bool) :
    Rows ι (radiusQ T) :=
  feed T w (compileStack T bs a (w.length+2) bs (fun _ h => h)).eval

theorem input_bound (T : Alphabet ι) (bs : List (Layer ι)) (a : ℕ) (w : List Bool)
    (i : ℕ) (k : ι) : |(run T bs a w).input i k| ≤ radiusQ T :=
  (inputs T bs a w i).property k

theorem output_bound (T : Alphabet ι) (bs : List (Layer ι)) (a : ℕ) (w : List Bool)
    (i : ℕ) (k : ι) : |(run T bs a w).output i k| ≤ radiusQ T :=
  ((compileStack T bs a (w.length+2) bs (fun _ h => h)).eval (inputs T bs a w) i).property k

/-- Two-block projections for clients of Theorem 7. These expose the actual
intermediate rows and both blocks' head traces with no choice of witnesses. -/
noncomputable def front (T : Alphabet ι) (B C : Layer ι) (a : ℕ) (w : List Bool) :
    Block a (w.length+2) (storeBits (radiusQ T) [B,C]) B false (run T [B,C] a w).input :=
  stage (allocation (radiusQ T) [B,C] B List.mem_cons_self)
    a (w.length+2) B (radiusQ_large T) false (inputs T [B,C] a w)

noncomputable def back (T : Alphabet ι) (B C : Layer ι) (a : ℕ) (w : List Bool) :
    Block a (w.length+2) (storeBits (radiusQ T) [B,C]) C true (front T B C a w).output :=
  stage (allocation (radiusQ T) [B,C] C (List.mem_cons_of_mem _ List.mem_cons_self))
    a (w.length+2) C (radiusQ_large T) true
    (fun i => ⟨(front T B C a w).output i,
      stage_bound (allocation (radiusQ T) [B,C] B List.mem_cons_self)
        a (w.length+2) B (radiusQ_large T) false (inputs T [B,C] a w) i⟩)

theorem two_output (T : Alphabet ι) (B C : Layer ι) (a : ℕ) (w : List Bool) :
    (run T [B,C] a w).output = (back T B C a w).output := rfl

theorem two_stored (T : Alphabet ι) (B C : Layer ι) (a : ℕ) (w : List Bool) (i : ℕ) :
    (stored T [B,C] a w).output i = liftVec ((back T B C a w).output i) := rfl

end

end Coconut.T7FirstLower.Reached.Fixed
