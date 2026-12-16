import Coconut.NoPEPrefixToK

/-! # Full NoPE record error from BOS (H.2, I.2–I.5, J.5, K)

The two trajectories start with the same word and empty caches.
`reference` advances the real formulas on its own previously computed KV.
`slots` and `storedHidden` project the numerical execution of `Reached.Fixed.run`.
After EOS each trajectory feeds its own entire hidden vector back.

At index i there are i old rows. The next write has absolute index i+1.
Here `error ... 0` refers to the empty record, before the prompt. In (H.2)
the feedback counter instead starts at EOS. This file uses the absolute-row
recurrence of p.142, without a length-independent prefill estimate.

`record_and_mid` fixes a common gain before a and the word. The new error
enters the returned record with coefficient one. To retain that coefficient,
the block traversal uses the actual allocation and separates inherited
error from the fresh error at every layer. The last FFN input admits the
fixed factor of p.141. See also `raw_record_error`, `last_mid_error` and
`record_coordinates`. -/

namespace Coconut.NoPERawRecordError

open T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed NoPEPrefixToK

noncomputable section
set_option maxHeartbeats 1500000

/-! ## Coordinate maxima, including empty heads and caches -/

section

variable {ι : Type} {i : ℕ} {B : Layer ι}

abbrev Hist (i : ℕ) (B : Layer ι) := ∀ j, Cache i (B.width j)

def HistNear (p q : Hist i B) (E : ℝ) :=
  ∀ j t, Near (p j t).key (q j t).key E ∧ Near (p j t).value (q j t).value E

private def maxZero {α : Type} [Fintype α] (r : α → ℝ) : ℝ :=
  (insert 0 (Finset.univ.image r)).max' ⟨0, Finset.mem_insert_self _ _⟩

private theorem maxZero_le {α : Type} [Fintype α] (r : α → ℝ) (E : ℝ) :
    maxZero r ≤ E ↔ 0 ≤ E ∧ ∀ j, r j ≤ E := by
  erw [maxZero, Finset.max'_le_iff]
  constructor
  · intro h
    exact ⟨h 0 (Finset.mem_insert_self _ _), fun j =>
      h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ j)))⟩
  · rintro ⟨he, hj⟩ y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact he
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact hj j

def vecErr [Fintype ι] (x y : ι → ℝ) : ℝ :=
  maxZero fun k => |x k - y k|

theorem vecErr_le [Fintype ι] (x y : ι → ℝ) (E : ℝ) :
    vecErr x y ≤ E ↔ 0 ≤ E ∧ Near x y E :=
  maxZero_le _ _

def histErr (p q : Hist i B) : ℝ :=
  maxZero fun jt : Fin B.H × Fin i =>
    max (vecErr (p jt.1 jt.2).key (q jt.1 jt.2).key)
      (vecErr (p jt.1 jt.2).value (q jt.1 jt.2).value)

theorem histErr_le (p q : Hist i B) (E : ℝ) :
    histErr p q ≤ E ↔ 0 ≤ E ∧ HistNear p q E := by
  simp only [histErr, maxZero_le, Prod.forall, max_le_iff, vecErr_le]
  constructor
  · rintro ⟨he,h⟩
    exact ⟨he,fun j t => ⟨(h j t).1.2,(h j t).2.2⟩⟩
  · rintro ⟨he,h⟩
    exact ⟨he,fun j t => ⟨⟨he,(h j t).1⟩,⟨he,(h j t).2⟩⟩⟩

theorem histErr_zero (p q : Hist 0 B) : histErr p q = 0 := by
  refine le_antisymm ((histErr_le _ _ _).mpr ⟨le_rfl,fun _ t => Fin.elim0 t⟩) ?_
  exact ((histErr_le p q _).mp le_rfl).1

end

/-! ## Euclidean propagation through affine maps and the FFN -/

section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def gap (u v : ι → ℝ) := Real.sqrt (∑ k, (u k - v k)^2)

theorem gap_nonneg (x y : ι → ℝ) : 0 ≤ gap x y := Real.sqrt_nonneg _

theorem gap_coord (x y : ι → ℝ) (j : ι) : |x j - y j| ≤ gap x y := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun i => (x i - y i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem gap_tri (x y z : ι → ℝ) : gap x z ≤ gap x y + gap y z := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (gap_nonneg _ _) (gap_nonneg _ _), ?_⟩
  unfold gap
  rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => x i - y i) (fun i => y i - z i)
  calc
    _ = (∑ i, (x i - y i)^2) + 2 * (∑ i, (x i - y i) * (y i - z i)) +
        ∑ i, (y i - z i)^2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by linarith

theorem gap_add (x y a b : ι → ℝ) :
    gap (x+a) (y+b) ≤ gap x y + gap a b := by
  simpa only [gap, Pi.add_apply, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
    using gap_tri (x+a) (y+a) (y+b)

theorem gap_le_sum (x y : ι → ℝ) : gap x y ≤ ∑ j, |x j - y j| := by
  have hn : ∀ j ∈ Finset.univ, 0 ≤ |x j - y j| := fun _ _ => abs_nonneg _
  apply Real.sqrt_le_iff.mpr
  exact ⟨Finset.sum_nonneg hn, by simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg hn⟩

theorem gap_near {x y : ι → ℝ} {r : ℝ} (h : Near x y r) :
    gap x y ≤ (Fintype.card ι : ℝ) * r := by
  refine (gap_le_sum x y).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j)

theorem amp_gap (M : Matrix ι κ ℚ) {x y : κ → ℝ} {r : ℝ} (_hr : 0 ≤ r) (h : Near x y r) :
    gap (qmul M x) (qmul M y) ≤ (Budget.amp M : ℝ) * r := by
  refine (gap_le_sum _ _).trans ?_
  simp only [Budget.amp, Rat.cast_sum, Rat.cast_abs, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  unfold qmul
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem ff_gap (B : Layer ι) (x y : ι → ℝ) :
    gap (x+B.feedForward x) (y+B.feedForward y) ≤ (Budget.residualFF B : ℝ) * gap x y := by
  let u := fun v j => relu (qmul B.W1 v j + (B.b1 j : ℝ))
  have hw := amp_gap B.W1 (gap_nonneg x y) (show Near x y (gap x y) from gap_coord x y)
  have hu : Near (u x) (u y) (gap (qmul B.W1 x) (qmul B.W1 y)) := by
    intro j
    unfold u relu
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [add_sub_add_right_eq_sub]
    exact gap_coord _ _ j
  have hv := amp_gap B.W2 (gap_nonneg _ _) hu
  have hp : 0 ≤ (Budget.amp B.W2 : ℝ) := Rat.cast_nonneg.mpr (Budget.amp_nonneg _)
  refine (gap_add x y _ _).trans ?_
  rw [Budget.residualFF, Rat.cast_add, Rat.cast_one, Rat.cast_mul, add_mul, one_mul, mul_assoc]
  apply add_le_add (le_refl _)
  have h := hv.trans (mul_le_mul_of_nonneg_left hw hp)
  simpa only [Layer.feedForward, gap, Pi.add_apply, add_sub_add_right_eq_sub, u] using h

end

/-! ## Sharp attention bounds and the head budget in J.3 -/

section

/-- Choose the larger normalizer first. The positive part of the weight
change is then at most the new weight times the score tolerance. -/
private theorem sm_ordered {n : ℕ} (s t : Fin (n+1) → ℝ) {D : ℝ}
    (hs : ∀ j, |s j - t j| ≤ D) (h : partition t ≤ partition s) :
    ∑ j, |softmax s j - softmax t j| ≤ 2 * D := by
  have hd : 0 ≤ D := (abs_nonneg _).trans (hs 0)
  have one (j) : softmax s j - softmax t j ≤ softmax s j * D := by
    have he := Real.add_one_le_exp (t j - s j)
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at he
    have hm := mul_le_mul_of_nonneg_left (abs_le.mp (hs j)).2 (Real.exp_pos (s j)).le
    unfold softmax
    refine (sub_le_sub_left (div_le_div_of_nonneg_left (Real.exp_pos (t j)).le
      (partition_pos t) h) _).trans ?_
    rw [← sub_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (partition_pos s).le
  calc
    _ ≤ ∑ j, (softmax s j * (2*D) - (softmax s j - softmax t j)) := by
      refine Finset.sum_le_sum fun j _ => abs_le.mpr ?_
      have hp := mul_nonneg (softmax_pos s j).le hd
      constructor <;> linarith [one j]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        softmax_sum, softmax_sum, one_mul, sub_self, sub_zero]

theorem sm_sum {n : ℕ} (s t : Fin (n+1) → ℝ) {D : ℝ}
    (hs : ∀ j, |s j - t j| ≤ D) :
    ∑ j, |softmax s j - softmax t j| ≤ 2 * D := by
  rcases le_total (partition t) (partition s) with h|h
  · exact sm_ordered s t hs h
  · have e := sm_ordered t s (D := D) (fun j => by rw [abs_sub_comm]; exact hs j) h
    exact le_trans (le_of_eq (Finset.sum_congr rfl
      (fun j _ => abs_sub_comm (softmax s j) (softmax t j)))) e

theorem sm_read {n : ℕ} (s t v w : Fin (n+1) → ℝ) {D U V : ℝ}
    (hs : ∀ j, |s j - t j| ≤ D) (hv : ∀ j, |v j - w j| ≤ U) (hw : ∀ j, |w j| ≤ V) :
    |(∑ j, softmax s j * v j) - (∑ j, softmax t j * w j)| ≤ U + 2*V*D := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, (softmax s j * U + |softmax s j - softmax t j| * V) := by
      apply Finset.sum_le_sum
      intro j _
      refine (abs_sub_le _ (softmax s j * w j) _).trans ?_
      rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_pos (softmax_pos _ _)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hv j) (softmax_pos s j).le)
        (mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, softmax_sum, one_mul]
      have hV : 0 ≤ V := (abs_nonneg _).trans (hw 0)
      linarith [mul_le_mul_of_nonneg_right (sm_sum s t hs) hV]

/-- J.3 on the actual written cache. The scale, exponential and final grid
errors cost at most one quarter, one quarter and one half of the allocation. -/
theorem head_error {d i : ℕ} {q : Fin d → ℚ} {z : Fin (i+1) → Entry d} {η : ℝ}
    (c : HeadCall q z η) :
    Near (liftVec c.result) (cacheRead (liftVec q) (fun j => (z j).real)) c.plan.τ := by
  intro k
  let s := fun j => (c.plan.scores j : ℝ)
  let t := fun j => score (liftVec q) (z j).real.key
  let v := fun j => ((z j).value k : ℝ)
  have hv : ∀ j, |v j| ≤ c.plan.V := fun j => c.plan.value_bound j k
  have hs : |(∑ j, softmax s j * v j) - (∑ j, softmax t j * v j)| ≤ c.plan.τ / 4 := by
    let M := max 1 c.plan.V
    have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
    have hd : 0 ≤ c.plan.τ / (8 * M) := div_nonneg c.plan.pos.le (by positivity)
    refine (sm_read s t v v (U := 0) c.plan.scores_close (fun j => by simp) hv).trans ?_
    rw [zero_add]
    calc
      _ ≤ 2 * M * (c.plan.τ / (8 * M)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _)
          (by norm_num : (0:ℝ) ≤ 2)) hd
      _ = _ := by field_simp; ring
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
  change |(c.result k : ℝ) - exactValue| ≤ c.plan.τ
  refine (abs_sub_le _ mid _).trans ((add_le_add hg
    ((abs_sub_le mid approx exactValue).trans (add_le_add hw hs))).trans ?_)
  linarith


variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ}

private theorem h2mul_bound (M : Matrix ι κ ℚ) {x : κ → ℝ} {R : ℝ}
    (hr : 0 ≤ R) (hx : Bounded x R) : Bounded (qmul M x) ((Budget.amp M : ℝ) * R) := by
  intro i
  have hi : ∑ j, |(M i j : ℝ)| ≤ (Budget.amp M : ℝ) := by
    simp only [Budget.amp, Rat.cast_sum, Rat.cast_abs]
    exact Finset.single_le_sum (f := fun a => ∑ j, |(M a j : ℝ)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  unfold qmul
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hi hr))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

theorem aff_bound (M : Matrix ι κ ℚ) (b : ι → ℚ) {x : κ → ℝ} {R : ℝ}
    (hr : 0 ≤ R) (hx : Bounded x R) :
    Bounded (qmul M x + fun i => (b i : ℝ)) ((Budget.amp M : ℝ) * R + (Budget.bias b : ℝ)) := by
  intro i
  change |qmul M x i + (b i : ℝ)| ≤ _
  refine (abs_add_le _ _).trans (add_le_add (h2mul_bound M hr hx i) ?_)
  simp only [Budget.bias, Rat.cast_sum, Rat.cast_abs]
  exact Finset.single_le_sum (f := fun j => |(b j : ℝ)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)

theorem h2mul_change (M : Matrix ι κ ℚ) {x y : κ → ℝ} {X : ℝ}
    (hX : 0 ≤ X) (hxy : Near x y X) :
    Near (qmul M x) (qmul M y) ((Budget.amp M : ℝ) * X) := by
  intro i
  have he : qmul M x i - qmul M y i = qmul M (x-y) i := by
    simp only [qmul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  exact h2mul_bound M (x := x-y) hX hxy i

private theorem h2_input_nonneg (ι : Type) [Fintype ι] (R : ℚ) :
    0 ≤ Budget.inputRadius ι R :=
  mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))

private theorem h2_Q (R : ℚ) (h : AffineHead ι d) : 0 ≤ Budget.Q R h :=
  mul_nonneg (by positivity) (add_nonneg (mul_nonneg (Budget.amp_nonneg _)
    (h2_input_nonneg ι R)) (Budget.bias_nonneg _))

private theorem h2_V (R : ℚ) (h : AffineHead ι d) : 0 ≤ Budget.V R h :=
  mul_nonneg (by positivity) (add_nonneg (add_nonneg (mul_nonneg (Budget.amp_nonneg _)
    (h2_input_nonneg ι R)) (Budget.bias_nonneg _)) zero_le_one)

theorem D_nonneg (R : ℚ) (h : AffineHead ι d) : 0 ≤ Budget.D R h := by
  have hK : 0 ≤ Budget.K R h :=
    mul_nonneg (by positivity) (add_nonneg (add_nonneg (mul_nonneg (Budget.amp_nonneg _)
      (h2_input_nonneg ι R)) (Budget.bias_nonneg _)) zero_le_one)
  exact add_nonneg (Budget.amp_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (h2_V R h))
    (add_nonneg (mul_nonneg hK (Budget.amp_nonneg _)) (mul_nonneg (h2_Q R h) (Budget.amp_nonneg _))))

theorem G_nonneg (R : ℚ) (h : AffineHead ι d) : 0 ≤ Budget.G R h :=
  add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) (h2_V R h)) (h2_Q R h))

private theorem coord_mul_le (R : ℚ) (hR : 1 ≤ R) (M : Matrix (Fin d) ι ℚ) (b : Fin d → ℚ)
    {r : ℕ} {z : ℚ} (hr : (r : ℚ) ≤ (d:ℚ)+1)
    (hz : Budget.amp M * Budget.inputRadius ι R + Budget.bias b ≤ z) :
    (r:ℝ) * ((Budget.amp M : ℝ)*R + (Budget.bias b : ℝ)) ≤ (((d:ℚ)+1) * z : ℚ) := by
  have hrr : R ≤ Budget.inputRadius ι R :=
    (le_max_right _ _).trans (le_mul_of_one_le_left (zero_le_one.trans (le_max_left _ _))
      (le_add_of_nonneg_left (by positivity)))
  have h₁ := Budget.amp_nonneg M
  have h₂ := Budget.bias_nonneg b
  have h : (r:ℚ) * (Budget.amp M * R + Budget.bias b) ≤ ((d:ℚ)+1) * z :=
    mul_le_mul hr ((add_le_add (mul_le_mul_of_nonneg_left hrr h₁) (le_refl _)).trans hz)
      (add_nonneg (mul_nonneg h₁ (zero_le_one.trans hR)) h₂) (by positivity)
  exact_mod_cast h

private theorem score_gain {x y k l : Vec d} {Q K dQ dK : ℝ} (hd : 0 < d)
    (hx : Bounded x Q) (hl : Bounded l K) (hxy : Near x y dQ) (hkl : Near k l dK) :
    |score x k - score y l| ≤ (d:ℝ)*Q*dK + (d:ℝ)*K*dQ := by
  rw [score, score, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast hd))).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, (Q*dK + K*dQ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [show x j * k j - y j * l j =
        x j * (k j - l j) + l j * (x j - y j) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hx j) (hkl j) (abs_nonneg _) ((abs_nonneg _).trans (hx j)))
        (mul_le_mul (hl j) (hxy j) (abs_nonneg _) ((abs_nonneg _).trans (hl j)))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Exact attention with independent histories. The term U can include both
the old record error and the current write error. The key and value bounds
are required only on the second, exact history. -/
theorem read_gain {i : ℕ} (R : ℚ) (hR : 1 ≤ R) (h : AffineHead ι d) (x y : ι → ℝ)
    (p q : Cache (i+1) d) (X U : ℝ) (hX : 0 ≤ X) (hU : 0 ≤ U)
    (hx : Bounded x R) (hxy : Near x y X)
    (hk : ∀ j, Bounded (q j).key ((Budget.amp h.WK : ℝ)*R + (Budget.bias h.bK : ℝ)))
    (hv : ∀ j, Bounded (q j).value ((Budget.amp h.WV : ℝ)*R + (Budget.bias h.bV : ℝ)))
    (hk' : ∀ j, Near (p j).key (q j).key ((Budget.amp h.WK : ℝ)*X + U))
    (hv' : ∀ j, Near (p j).value (q j).value ((Budget.amp h.WV : ℝ)*X + U)) :
    Near (cacheRead (headQuery h x) p) (cacheRead (headQuery h y) q)
      ((Budget.D R h : ℝ)*X + (Budget.G R h : ℝ)*U) := by
  have hR' : (0:ℝ) ≤ R := by exact_mod_cast (zero_le_one.trans hR)
  have hQ : (d:ℝ)*((Budget.amp h.WQ : ℝ)*R + (Budget.bias h.bQ : ℝ)) ≤ (Budget.Q R h : ℝ) :=
    coord_mul_le R hR h.WQ h.bQ (le_add_of_nonneg_right zero_le_one) le_rfl
  have hK : (d:ℝ)*((Budget.amp h.WK : ℝ)*R + (Budget.bias h.bK : ℝ)) ≤ (Budget.K R h : ℝ) :=
    coord_mul_le R hR h.WK h.bK (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_right zero_le_one)
  have hV : (Budget.amp h.WV : ℝ)*R + (Budget.bias h.bV : ℝ) ≤ (Budget.V R h : ℝ) := by
    simpa only [Nat.cast_one, one_mul] using!
      coord_mul_le R hR h.WV h.bV (r := 1)
        (by simp) (le_add_of_nonneg_right zero_le_one)
  have hqx := aff_bound h.WQ h.bQ hR' hx
  have hdq : Near (headQuery h x) (headQuery h y) ((Budget.amp h.WQ : ℝ)*X) := by
    intro k
    simp only [headQuery, Pi.add_apply, add_sub_add_right_eq_sub]
    exact h2mul_change h.WQ hX hxy k
  have hkv : 0 ≤ (Budget.amp h.WK : ℝ)*X + U :=
    add_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (Budget.amp_nonneg _)) hX) hU
  have hqq : 0 ≤ (Budget.amp h.WQ : ℝ)*X :=
    mul_nonneg (Rat.cast_nonneg.mpr (Budget.amp_nonneg _)) hX
  let s := fun j => score (headQuery h x) (p j).key
  let t := fun j => score (headQuery h y) (q j).key
  have hs (j) : |s j - t j| ≤
      (Budget.Q R h : ℝ) * ((Budget.amp h.WK : ℝ)*X + U) +
      (Budget.K R h : ℝ) * ((Budget.amp h.WQ : ℝ)*X) :=
    (score_gain h.width_pos hqx (hk j) hdq (hk' j)).trans
      (add_le_add (mul_le_mul_of_nonneg_right hQ hkv) (mul_le_mul_of_nonneg_right hK hqq))
  intro k
  refine (sm_read s t (fun j => (p j).value k) (fun j => (q j).value k) hs
    (fun j => hv' j k) (fun j => (hv j k).trans hV)).trans_eq ?_
  simp only [Budget.D, Budget.G, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one]
  ring

end

/-! ## Layer normalization and the two grids of J.4–J.5 -/

section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem ln_energy {e : ℚ} (he : 0 < e) (x y : ι → ℝ) :
    (e:ℝ) * (∑ j, (layerNorm e x j - layerNorm e y j)^2) ≤ ∑ j, (x j - y j)^2 := by
  let d := (Fintype.card ι : ℝ)
  let u (x : ι → ℝ) (j : ι) := x j - mean x
  let a (x : ι → ℝ) := Real.sqrt (variance x + (e:ℝ))
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hp : (0:ℝ) < e := by exact_mod_cast he
  have hv (z : ι → ℝ) : 0 ≤ variance z :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hd.le
  have ha (z : ι → ℝ) : 0 < a z :=
    Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (hv z) hp)
  have hsq (z : ι → ℝ) : ∑ j, (u z j)^2 = d * ((a z)^2 - e) := by
    unfold a
    rw [Real.sq_sqrt (add_pos_of_nonneg_of_pos (hv z) hp).le, add_sub_cancel_right]
    exact (mul_div_cancel₀ _ hd.ne').symm
  have hc : (∑ j, (u x j - u y j)^2) ≤ ∑ j, (x j - y j)^2 := by
    let m := mean x - mean y
    have hm : ∑ j, (x j - y j) = d * m := by
      rw [Finset.sum_sub_distrib]
      unfold m mean
      rw [← sub_div]
      exact (mul_div_cancel₀ _ hd.ne').symm
    have eq (j) : (u x j - u y j)^2 = (x j - y j)^2 - 2*m*(x j - y j) + m^2 := by
      unfold u m
      ring
    simp only [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib] at hm
    rw [hm]
    change _ - _ + d * m^2 ≤ _
    linarith only [mul_nonneg hd.le (sq_nonneg m)]
  have hx := ha x
  have hy := ha y
  have key (j) : (u x j - u y j)^2 - (a x*a y) * (layerNorm e x j - layerNorm e y j)^2 =
      (a x - a y) * ((u x j)^2/a x - (u y j)^2/a y) := by
    change _ - (a x*a y) * (u x j/a x - u y j/a y)^2 = _
    field_simp
    ring
  have hδ (z : ι → ℝ) : Real.sqrt (e:ℝ) ≤ a z :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (hv z))
  have hab : (e:ℝ) ≤ a x * a y := by
    simpa only [← sq, Real.sq_sqrt hp.le] using
      mul_le_mul (hδ x) (hδ y) (Real.sqrt_nonneg _) hx.le
  refine (mul_le_mul_of_nonneg_right hab (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
    (le_trans ?_ hc)
  apply sub_nonneg.mp
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [key, ← Finset.mul_sum, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, hsq]
  have eq : (a x-a y) * (d*((a x)^2-e)/a x - d*((a y)^2-e)/a y) =
      d * (a x-a y)^2 * (1+(e:ℝ)/(a x*a y)) := by field_simp; ring
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, eq]
  positivity

theorem ln_l2 {e : ℚ} (he : 0 < e) (x y : ι → ℝ) :
    Real.sqrt (∑ j, (layerNorm e x j - layerNorm e y j)^2) ≤
      Real.sqrt (∑ j, (x j - y j)^2) / Real.sqrt (e:ℝ) := by
  have hp : (0:ℝ) < e := by exact_mod_cast he
  rw [le_div_iff₀ (Real.sqrt_pos_of_pos hp), mul_comm, ← Real.sqrt_mul hp.le]
  exact Real.sqrt_le_sqrt (ln_energy he x y)

variable {α : Type} [Fintype α] [Nonempty α]

/-- Temporary and persistent precision satisfy the same J.4 coordinate test. -/
private theorem norm_grid (R : ℚ) (model : List (Layer α)) (B : Layer α) (hB : B ∈ model)
    (a N i : ℕ) (last : Bool) {bound : ℚ} (hb : 0 ≤ bound)
    (v : α → ℚ) (hv : ∀ k, |v k| ≤ bound) :
    let A := allocation R model B hB
    let c := normAt A a N B i last hb v hv
    1 / (2:ℚ)^c.bits ≤ A.zeta a N i / (2 * (Fintype.card α : ℚ)) := by
  intro A c
  have hd : (0:ℚ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hz := (A.bounds a N i).1
  cases last with
  | false =>
    change 1 / (2:ℚ)^(precision 1 (A.zeta a N i / (2 * dim α))
      (by have := dim_one α; positivity)) ≤ _
    refine (precision_spec _ _ _).1.trans ?_
    exact div_le_div_of_nonneg_left hz.le (by positivity)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num))
  | true =>
    let q := a * (N^8 + (i+1))
    have hc : 0 < A.Cev := zero_lt_one.trans_le A.c_bound
    have hm : 0 < A.M := (by norm_num : (0:ℚ) < 3).trans_le A.m_bound
    change 1 / (2:ℚ)^(q + storeBits R model) ≤ A.zeta a N i / _
    unfold Allocation.zeta
    rw [pow_add, div_div, div_div, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ = (2:ℚ)^q * (2 * (Fintype.card α:ℚ) * A.Cev * A.M) := by dsimp [q]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (storeBits_spec R model)) (by positivity)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Budget.hidden_width_le model) (by norm_num)) hc.le)
          (Budget.le_maxM R B hB) hm.le
          (mul_nonneg (mul_nonneg (by norm_num)
            (zero_le_one.trans (le_max_left _ _))) hc.le)

/-- Apply J.4 after scaling both center and output by d, using the actual
range bound d * (2 * bound) and the same computed upper root. -/
private theorem scaled_norm_error {v : α → ℚ} {eps : ℚ} {η : ℝ}
    (c : NormCall v eps η) (k : α)
    (hu : (Fintype.card α : ℝ) * |(center v k : ℝ)| ≤ c.U)
    (hg : 1 / (2:ℝ)^c.bits ≤ c.τ / (2 * (Fintype.card α : ℝ))) :
    |liftVec c.result k - layerNorm eps (liftVec v) k| ≤ c.τ / (Fintype.card α : ℝ) := by
  let d := (Fintype.card α : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hvar : 0 ≤ variance (liftVec v) := by
    unfold variance mean
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hroot : c.L ≤ Real.sqrt (radicand v eps : ℝ) := by
    rw [lift_radicand]
    have h := c.lower
    exact (Real.le_sqrt c.pos.le (by nlinarith)).mpr (by linarith)
  have hr := (roundQ_error c.bits (center v k / c.root.top)).trans hg
  rw [Rat.cast_div] at hr
  change |(c.result k : ℝ) - (center v k : ℝ) / (c.root.top:ℝ)| ≤ c.τ / (2 * d) at hr
  have hw : |((Fintype.card α * c.result k : ℚ):ℝ) -
      d * (center v k : ℝ) / (c.root.top:ℝ)| ≤ c.τ / 2 := by
    rw [Rat.cast_mul, Rat.cast_natCast]
    change |d * _ - d * _ / _| ≤ _
    rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left hr hd.le).trans_eq (by field_simp)
  have hu' : |d * (center v k : ℝ)| ≤ c.U := by
    rw [abs_mul, abs_of_pos hd]
    exact hu
  have out := j4_coord c.root.top (Fintype.card α * c.result k) c.pos hroot hu'
    c.root.above c.root.width c.root_guard hw
  rw [Rat.cast_mul, Rat.cast_natCast, lift_radicand, lift_center] at out
  change |d * _ - d * _ / _| ≤ _ at out
  rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos hd] at out
  rw [le_div_iff₀ hd, mul_comm]
  exact out

theorem normAt_error (R : ℚ) (model : List (Layer α)) (B : Layer α) (hB : B ∈ model)
    (a N i : ℕ) (last : Bool) {bound : ℚ} (hb : 0 ≤ bound)
    (v : α → ℚ) (hv : ∀ k, |v k| ≤ bound) (k : α) :
    let A := allocation R model B hB
    |liftVec (normAt A a N B i last hb v hv).result k - layerNorm B.eps (liftVec v) k| ≤
      (A.zeta a N i : ℝ) / (Fintype.card α : ℝ) := by
  intro A
  let c := normAt A a N B i last hb v hv
  have hτ : c.τ = (A.zeta a N i : ℝ) := by cases last <;> rfl
  have hU : c.U = (((Fintype.card α : ℚ) * (2 * bound) : ℚ) : ℝ) := by cases last <;> rfl
  rw [← hτ]
  apply scaled_norm_error c
  · have hd : (0 : ℚ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    have hm : |(∑ j, v j) / (Fintype.card α : ℚ)| ≤ bound := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
      calc
        _ ≤ ∑ j, |v j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : α, bound := Finset.sum_le_sum fun j _ => hv j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hc : |center v k| ≤ 2 * bound := by
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (hv k) hm)
    rw [hU, Rat.cast_mul, Rat.cast_natCast]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (Nat.cast_nonneg _)
  · rw [hτ]
    have h : 1 / (2:ℚ)^c.bits ≤ A.zeta a N i / (2 * (Fintype.card α : ℚ)) :=
      norm_grid R model B hB a N i last hb v hv
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'

end

/-! ## New projections alongside the two distinct old histories -/

section

/-- Both new projections are rounded at the persistent resolution of this row. -/
theorem stage_write {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
    {g : ℕ} (A : Allocation g) (a N i : ℕ) (M : Matrix κ ι ℚ) (b : κ → ℚ)
    {x : ι → ℚ} {y : ι → ℝ} {X : ℝ} (hX : 0 ≤ X) (hx : Near (liftVec x) y X) :
    Near (liftVec (fun k => grid a N g i (affine M b x k)))
      (qmul M y + fun k => (b k : ℝ)) ((Budget.amp M : ℝ)*X + (A.zeta a N i : ℝ)) := by
  have hg : 1 / (2:ℝ)^(a*(N^8+(i+1))+g) ≤ (A.zeta a N i : ℝ) := by
    have ht := (A.bounds a N i).2.2.2.trans (half_le_self (A.bounds a N i).1.le)
    have hr := (Rat.cast_le (K := ℝ)).mpr ht
    push_cast at hr
    exact hr
  intro k
  rw [add_comm ((Budget.amp M : ℝ) * X)]
  refine (abs_sub_le _ (liftVec (affine M b x) k) _).trans
    (add_le_add ((roundQ_error _ (affine M b x k)).trans hg) ?_)
  rw [lift_affine]
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]
  exact h2mul_change M hX hx k

/-- The computed head result is compared to the exact read on the cache
as written, including the rounded entry at the current position. -/
private theorem plan_read {ι : Type} [Fintype ι] {d a N g : ℕ}
    {h : AffineHead ι d} {x : ℕ → ι → ℚ} (P : Plan a N g h x) (i : ℕ) :
    Near ((toHeadTrace P).output i)
      (cacheRead (headQuery h (liftVec (x i))) (past (toHeadTrace P) (i+1))) (P i).τ := by
  have e := head_error (P i).evaluate
  rw [lift_affine] at e
  exact e

/-- One head of the actual fixed-budget stage against an exact history
with independent entries. Old slots keep E, while only the current slot
pays for this input discrepancy and one new write. -/
theorem stage_head {ι : Type} [Fintype ι] [Nonempty ι]
    (R : ℚ) (hR : dim ι ≤ R) (model : List (Layer ι)) (B : Layer ι) (hB : B ∈ model)
    (a N i : ℕ) (last : Bool) (x : Rows ι R) (y : ι → ℝ) (j : Fin B.H)
    (p : Cache i (B.width j)) (X E : ℝ) (hX : 0 ≤ X) (hE : 0 ≤ E) (hy : Bounded y R)
    (hp : ∀ t, ∃ v, Bounded v R ∧ p t = headKV (B.heads j) v)
    (hx : Near (liftVec (raw x i)) y X)
    (hold : ∀ t, Near (oldKV (stage (allocation R model B hB) a N B hR last x) i j t).key
        (p t).key E ∧
      Near (oldKV (stage (allocation R model B hB) a N B hR last x) i j t).value (p t).value E) :
    let A := allocation R model B hB
    let b := stage A a N B hR last x
    let δ : ℝ := A.zeta a N i
    let h := B.heads j
    let m := oldKV b (i+1) j (Fin.last i)
    Near m.key (headKV h y).key ((Budget.amp h.WK : ℝ)*X + δ) ∧
    Near m.value (headKV h y).value ((Budget.amp h.WV : ℝ)*X + δ) ∧
    Near ((toHeadTrace (b.heads j)).output i) (exactRead h p y)
      ((Budget.D R h : ℝ)*X + (Budget.G R h : ℝ)*(E+δ) + δ) := by
  intro A b δ h m
  have hδ : 0 ≤ δ := Rat.cast_nonneg.mpr (A.bounds a N i).1.le
  have hk : Near m.key (headKV h y).key ((Budget.amp h.WK : ℝ)*X + δ) :=
    stage_write A a N i h.WK h.bK hX hx
  have hv : Near m.value (headKV h y).value ((Budget.amp h.WV : ℝ)*X + δ) :=
    stage_write A a N i h.WV h.bV hX hx
  refine ⟨hk,hv,?_⟩
  let u := liftVec (raw x i)
  let q := appendKV p (headKV h y)
  have hu : Bounded u R := by
    intro k
    simpa only [u,raw,liftVec,Rat.cast_abs] using
      (Rat.cast_le (K := ℝ)).mpr ((x i).property k)
  have hq (t : Fin (i+1)) : ∃ v, Bounded v R ∧ q t = headKV h v := by
    unfold q
    refine Fin.lastCases ?_ (fun r => ?_) t
    · exact ⟨y,hy,appendKV_current p _⟩
    · rw [appendKV_old]
      exact hp r
  have hR₀ : (0:ℝ) ≤ R := Rat.cast_nonneg.mpr (radius_nonneg hR)
  have qk (t) : Bounded (q t).key ((Budget.amp h.WK : ℝ)*R + (Budget.bias h.bK : ℝ)) := by
    obtain ⟨v,hv',eq⟩ := hq t
    rw [eq]
    exact aff_bound h.WK h.bK hR₀ hv'
  have qv (t) : Bounded (q t).value ((Budget.amp h.WV : ℝ)*R + (Budget.bias h.bV : ℝ)) := by
    obtain ⟨v,hv',eq⟩ := hq t
    rw [eq]
    exact aff_bound h.WV h.bV hR₀ hv'
  have pair (t : Fin (i+1)) :
      Near (oldKV b (i+1) j t).key (q t).key ((Budget.amp h.WK : ℝ)*X + (E+δ)) ∧
      Near (oldKV b (i+1) j t).value (q t).value ((Budget.amp h.WV : ℝ)*X + (E+δ)) := by
    unfold q
    refine Fin.lastCases ?_ (fun r => ?_) t
    · rw [appendKV_current]
      exact ⟨hk.mono (by linarith), hv.mono (by linarith)⟩
    · rw [appendKV_old, oldKV_kept]
      have he : E ≤ E + δ := le_add_of_nonneg_right hδ
      exact ⟨(hold r).1.mono (he.trans (le_add_of_nonneg_left
          (mul_nonneg (Rat.cast_nonneg.mpr (Budget.amp_nonneg _)) hX))),
        (hold r).2.mono (he.trans (le_add_of_nonneg_left
          (mul_nonneg (Rat.cast_nonneg.mpr (Budget.amp_nonneg _)) hX)))⟩
  have hτ : (b.heads j i).τ = δ := by
    simp only [b,stage,Allocation.block,Allocation.plan,Allocation.head]
    generalize A.bounds a N i = hb
    obtain ⟨_,_,_,_⟩ := hb
    rfl
  have hw : Near ((toHeadTrace (b.heads j)).output i)
      (cacheRead (headQuery h u) (oldKV b (i+1) j)) δ := by
    rw [← hτ]
    exact plan_read (b.heads j) i
  have hr := read_gain R ((dim_one ι).trans hR) h u y (oldKV b (i+1) j) q X (E+δ)
    hX (add_nonneg hE hδ) hu hx qk qv (fun t => (pair t).1) (fun t => (pair t).2)
  intro k
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add (hw k) (hr k))

end

/-! ## Propagation through the two normalizations -/

section

private theorem tail_budget {e δ : ℝ} (he : 0 < e) (hδ : 0 ≤ δ) (U : ℝ)
    {F : ℝ} (hF : 0 ≤ F) :
    δ + F * (δ + U / Real.sqrt e) / Real.sqrt e ≤
      F / e * U + (1 + max 1 (1/e) * F) * δ := by
  let r := Real.sqrt e
  have hr : 0 < r := Real.sqrt_pos_of_pos he
  have hr2 : r * r = e := Real.mul_self_sqrt he.le
  have hc : 1 / r ≤ max 1 (1/e) := by
    rcases le_total 1 r with h|h
    · exact (div_le_self zero_le_one h).trans (le_max_left _ _)
    · exact (one_div_le_one_div_of_le he (hr2 ▸ mul_le_of_le_one_right hr.le h)).trans
        (le_max_right _ _)
  have hq : 1 / r / r = 1 / e := by rw [div_div, hr2]
  calc
    _ = 1 / r / r * F * U + (1 + (1/r) * F) * δ := by
      change δ + F * (δ + U / r) / r = _
      field_simp
      ring
    _ = F / e * U + (1 + (1/r) * F) * δ := by rw [hq]; ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hF)) hδ)

variable {ι : Type} [Fintype ι] [Nonempty ι]

private theorem finish_norm (R : ℚ) (model : List (Layer ι)) (B : Layer ι)
    (hB : B ∈ model) (a N i : ℕ) (last : Bool) {bound : ℚ} (hb : 0 ≤ bound)
    (v : ι → ℚ) (hv : ∀ k, |v k| ≤ bound) (y : ι → ℝ) {U : ℝ}
    (hU : gap (liftVec v) y ≤ U) :
    let A := allocation R model B hB
    gap (liftVec (normAt A a N B i last hb v hv).result) (layerNorm B.eps y) ≤
      (A.zeta a N i : ℝ) + U / Real.sqrt B.eps := by
  intro A
  have hd : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine (gap_tri _ (layerNorm B.eps (liftVec v)) _).trans (add_le_add ?_ ?_)
  · exact (gap_near (normAt_error R model B hB a N i last hb v hv)).trans_eq
      (mul_div_cancel₀ _ hd.ne')
  · exact (ln_l2 B.eps_pos (liftVec v) y).trans
      (div_le_div_of_nonneg_right hU (Real.sqrt_nonneg _))

omit [Nonempty ι] in
private theorem finish_mix (B : Layer ι) (p s : ∀ j, Vec (B.width j))
    {H : ℝ} (hH : 0 ≤ H) (hh : ∀ j, Near (p j) (s j) H) :
    gap (B.mix p) (B.mix s) ≤ (Budget.amp B.WO : ℝ) * H := by
  let v (t : ∀ j, Vec (B.width j)) := fun j : Σ a, Fin (B.width a) => t j.1 j.2
  have h : Near (v p) (v s) H := fun j => hh j.1 j.2
  have hm := amp_gap B.WO hH h
  simpa only [Layer.mix, gap, Pi.add_apply, add_sub_add_right_eq_sub, v] using hm


/-- J.5 and I.4, from the actual head answers through both residuals and
normalizations. The non-error term uses exactly Budget.f. -/
theorem stage_finish (R : ℚ) (hR : dim ι ≤ R) (model : List (Layer ι)) (B : Layer ι)
    (hB : B ∈ model) (a N i : ℕ) (last : Bool) (x : Rows ι R)
    (y : ι → ℝ) (s : ∀ j, Vec (B.width j)) (X H : ℝ)
    (hX : gap (liftVec (raw x i)) y ≤ X) (hH : 0 ≤ H)
    (hh : ∀ j, Near ((toHeadTrace
      ((stage (allocation R model B hB) a N B hR last x).heads j)).output i) (s j) H) :
    let A := allocation R model B hB
    let b := stage A a N B hR last x
    let δ : ℝ := A.zeta a N i
    let U := X + (Budget.amp B.WO : ℝ)*H
    gap (liftVec (b.mid i)) (midFormula B y s) ≤ δ + U / Real.sqrt B.eps ∧
    gap (liftVec (b.output i)) (outFormula B y s) ≤ (Budget.f B : ℝ)*U +
      (1 + max 1 (1/(B.eps:ℝ))*(Budget.residualFF B:ℝ))*δ := by
  intro A b δ U
  have h₁ : gap (liftVec (pre₁ A a N B hR x i)) (y + B.mix s) ≤ U := by
    rw [pre₁, lift_residual₁]
    exact (gap_add _ _ _ _).trans (add_le_add hX (finish_mix B _ s hH hh))
  have hm : gap (liftVec (b.mid i)) (midFormula B y s) ≤ δ + U / Real.sqrt B.eps :=
    finish_norm R model B hB a N i false (first_nonneg B (radius_nonneg hR))
      _ (pre₁_bound A a N B hR x i) _ h₁
  refine ⟨hm, ?_⟩
  have hf : 0 ≤ (Budget.residualFF B : ℝ) := by
    exact_mod_cast add_nonneg zero_le_one
      (mul_nonneg (Budget.amp_nonneg B.W2) (Budget.amp_nonneg B.W1))
  have h₂ : gap (liftVec (pre₂ A a N B hR x i))
      (midFormula B y s + B.feedForward (midFormula B y s)) ≤
      (Budget.residualFF B:ℝ) * (δ + U / Real.sqrt B.eps) := by
    rw [pre₂, lift_residual₂]
    exact (ff_gap B _ _).trans (mul_le_mul_of_nonneg_left hm hf)
  have he : (0:ℝ) < B.eps := by exact_mod_cast B.eps_pos
  have hd : 0 ≤ δ := Rat.cast_nonneg.mpr (A.bounds a N i).1.le
  rw [Budget.f, Rat.cast_div]
  exact (finish_norm R model B hB a N i last (second_nonneg B (radius_nonneg hR))
    _ (pre₂_bound A a N B hR x i) _ h₂).trans (tail_budget he hd U hf)

end

/-! ## Charging the new KV entries -/

section

/-- Every new KV write has a coefficient in recordGains. Its inherited
error has a fixed gain S, while the layer allocation and incoming local
error together cost at most one row tolerance. -/
theorem new_gain {ι : Type} [Fintype ι] [Nonempty ι]
    (R : ℚ) (hR : dim ι ≤ R) (model : List (Layer ι)) (B : Layer ι) (hB : B ∈ model)
    (P : ℝ) (hP : 1 ≤ P) (r : ℚ) (hr : 0 ≤ r)
    (cap : ∀ j, max (Budget.amp (B.heads j).WK*r+1)
      (Budget.amp (B.heads j).WV*r+1) ≤ Budget.Cev R model) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ (a N i : ℕ) (last : Bool) (x : Rows ι R) (y : ι → ℝ) (E : ℝ),
      0 ≤ E → gap (liftVec (raw x i)) y ≤ P*E + (r:ℝ)*(rowError a N i / (Budget.Cev R model : ℝ)) →
      ∀ j, let b := stage (allocation R model B hB) a N B hR last x
           let m := oldKV b (i+1) j (Fin.last i)
           let v := headKV (B.heads j) y
           Near m.key v.key (S*E+rowError a N i) ∧
             Near m.value v.value (S*E+rowError a N i) := by
  let W := fun j : Fin B.H => max ((Budget.amp (B.heads j).WK : ℝ)*P)
    ((Budget.amp (B.heads j).WV : ℝ)*P)
  have hP₀ := zero_le_one.trans hP
  have hW (j) : 0 ≤ W j :=
    le_trans (mul_nonneg (Rat.cast_nonneg.mpr (Budget.amp_nonneg _)) hP₀) (le_max_left _ _)
  let S := max 1 (∑ j, W j)
  have hS (j) : W j ≤ S :=
    (Finset.single_le_sum (f := W) (fun k _ => hW k) (Finset.mem_univ j)).trans (le_max_right _ _)
  let A := allocation R model B hB
  have hC : 0 < (Budget.Cev R model : ℝ) := Rat.cast_pos.mpr (zero_lt_one.trans_le A.c_bound)
  refine ⟨S,le_max_left _ _,?_⟩
  intro a N i last x y E hE hx j b m v
  let u := rowError a N i / (Budget.Cev R model : ℝ)
  have hu : 0 ≤ u := div_nonneg (by unfold rowError; positivity) hC.le
  have hδ : (A.zeta a N i : ℝ) ≤ u := by
    have hm : (1:ℚ) ≤ A.M := le_trans (by norm_num) A.m_bound
    have hm' : (1:ℝ) ≤ (A.M:ℝ) := by exact_mod_cast hm
    simp only [Allocation.zeta, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]
    exact div_le_self hu hm'
  have hX := add_nonneg (mul_nonneg hP₀ hE) (mul_nonneg (Rat.cast_nonneg.mpr hr : (0:ℝ) ≤ r) hu)
  have hxy : Near (liftVec (raw x i)) y (P*E+(r:ℝ)*u) :=
    fun k => (gap_coord _ _ k).trans hx
  have bound (w : ℚ) (hw : (w:ℝ)*P ≤ W j) (hc : w*r+1 ≤ Budget.Cev R model) :
      (w:ℝ)*(P*E+(r:ℝ)*u)+(A.zeta a N i:ℝ) ≤ S*E+rowError a N i := by
    have hc' : (w:ℝ)*(r:ℝ)+1 ≤ (Budget.Cev R model:ℝ) := by exact_mod_cast hc
    calc
      _ ≤ (w:ℝ)*(P*E+(r:ℝ)*u)+u := add_le_add le_rfl hδ
      _ = (w:ℝ)*P*E + ((w:ℝ)*(r:ℝ)+1)*u := by ring
      _ ≤ S*E + (Budget.Cev R model:ℝ)*u :=
        add_le_add (mul_le_mul_of_nonneg_right (hw.trans (hS j)) hE)
          (mul_le_mul_of_nonneg_right hc' hu)
      _ = _ := by rw [show (Budget.Cev R model:ℝ)*u = rowError a N i from mul_div_cancel₀ _ hC.ne']
  exact ⟨(stage_write A a N i (B.heads j).WK (B.heads j).bK hX hxy).mono
      (bound _ (le_max_left _ _) ((le_max_left _ _).trans (cap j))),
    (stage_write A a N i (B.heads j).WV (B.heads j).bV hX hxy).mono
      (bound _ (le_max_right _ _) ((le_max_right _ _).trans (cap j)))⟩

end

/-! ## Charging the hidden stream -/

section

variable {ι : Type} [Fintype ι]

def ξ (R : ℚ) (model : List (Layer ι)) (a N i : ℕ) : ℝ :=
  rowError a N i / (Budget.Cev R model : ℝ)

theorem A_nonneg (R : ℚ) (B : Layer ι) : 0 ≤ Budget.A R B := by
  have hF : 0 ≤ Budget.residualFF B := add_nonneg zero_le_one
    (mul_nonneg (Budget.amp_nonneg B.W2) (Budget.amp_nonneg B.W1))
  exact mul_nonneg (div_nonneg hF B.eps_pos.le)
    (add_nonneg zero_le_one (mul_nonneg (Budget.amp_nonneg _)
      (Finset.sum_nonneg fun j _ => D_nonneg R (B.heads j))))

private theorem zeta_mul_M (R : ℚ) (model : List (Layer ι)) (B : Layer ι)
    (hB : B ∈ model) (a N i : ℕ) :
    (Budget.M R B : ℝ) * ((allocation R model B hB).zeta a N i : ℝ) =
      ξ R model a N i := by
  have hm : 0 < (Budget.M R B : ℝ) := by
    exact_mod_cast (by norm_num : (0:ℚ) < 3).trans_le (Budget.three_le_M R B)
  unfold ξ Allocation.zeta rowError
  push_cast
  exact mul_div_cancel₀ _ hm.ne'

private theorem output_gain (F P W D G b r ρ E δ t : ℝ) (hδ : 0 ≤ δ)
    (hv : (3 + F*W*(G+b) + t)*δ = ρ) :
    let X := P*E + r*ρ
    let H := D*X + G*(E+δ) + b*δ
    F*(X+W*H) + (1+t)*δ ≤ F*(P+W*(D*P+G))*E + (F*(1+W*D)*r+1)*ρ := by
  intro X H
  unfold H X
  linarith only [hv,hδ]

private theorem mid_gain (P W D G b r ρ E δ η q : ℝ)
    (hP : 0 ≤ P) (hW : 0 ≤ W) (hD : 0 ≤ D) (hG : 0 ≤ G) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hE : 0 ≤ E) (hη : 0 ≤ η) (hρ : ρ ≤ η) (hδ : δ ≤ η)
    (hq : 0 ≤ q) :
    let X := P*E + r*ρ
    let H := D*X + G*(E+δ) + b*δ
    δ + (X+W*H)/q ≤ (1+((P+r)+W*(D*(P+r)+G+b))/q)*(E+η) := by
  intro X H
  have he : δ ≤ E+η := hδ.trans (le_add_of_nonneg_left hE)
  have hx : X ≤ (P+r)*(E+η) := by
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη) hP)
      (mul_le_mul_of_nonneg_left (hρ.trans (le_add_of_nonneg_left hE)) hr)
  have hh : H ≤ (D*(P+r)+G+b)*(E+η) := by
    rw [add_mul, add_mul, mul_assoc D]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx hD)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hδ) hG))
      (mul_le_mul_of_nonneg_left he hb)
  calc
    _ ≤ (E+η) + ((P+r)*(E+η) + W*((D*(P+r)+G+b)*(E+η)))/q :=
      add_le_add he (div_le_div_of_nonneg_right
        (add_le_add hx (mul_le_mul_of_nonneg_left hh hW)) hq)
    _ = _ := by ring

/-- The fixed block propagates the incoming whole-history error E and the
allocated current-row error separately. Only the latter needs the sharp
coefficient given by the rational I.4 recursion. -/
theorem stage_gain [Nonempty ι] (R : ℚ) (hR : dim ι ≤ R) (model : List (Layer ι))
    (B : Layer ι) (hB : B ∈ model) (P : ℝ) (hP : 1 ≤ P) (r : ℚ) (hr : 0 ≤ r) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ (a N i : ℕ) (last : Bool) (x : Rows ι R) (y : ι → ℝ)
      (p : ∀ j, Cache i (B.width j)) (E : ℝ), 0 ≤ E → Bounded y R →
      (∀ j t, ∃ v, Bounded v R ∧ p j t = headKV (B.heads j) v) →
      gap (liftVec (raw x i)) y ≤ P*E + (r:ℝ)*ξ R model a N i →
      (∀ j t, Near (oldKV (stage (allocation R model B hB) a N B hR last x) i j t).key
          (p j t).key E ∧
        Near (oldKV (stage (allocation R model B hB) a N B hR last x) i j t).value
          (p j t).value E) →
      let b := stage (allocation R model B hB) a N B hR last x
      let s := fun j => exactRead (B.heads j) (p j) y
      gap (liftVec (b.output i)) (outFormula B y s) ≤ S*E + ((Budget.A R B*r+1:ℚ):ℝ)*ξ R model a N i ∧
      gap (liftVec (b.mid i)) (midFormula B y s) ≤ S*(E + rowError a N i) := by
  let D := ∑ j, (Budget.D R (B.heads j) : ℝ)
  let G := ∑ j, (Budget.G R (B.heads j) : ℝ)
  let W : ℝ := Budget.amp B.WO
  let F : ℝ := Budget.f B
  let T := max 1 (1/(B.eps:ℝ))*(Budget.residualFF B:ℝ)
  let L := F*(P + W*(D*P+G))
  let K := 1 + ((P+r) + W*(D*(P+r)+G+B.H))/Real.sqrt B.eps
  let S := max 1 (max L K)
  have hL : L ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hK : K ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hD (j) : 0 ≤ (Budget.D R (B.heads j) : ℝ) := Rat.cast_nonneg.mpr (D_nonneg R _)
  have hG (j) : 0 ≤ (Budget.G R (B.heads j) : ℝ) := Rat.cast_nonneg.mpr (G_nonneg R _)
  have hA : ((Budget.A R B*r+1:ℚ):ℝ) = F*(1+W*D)*(r:ℝ)+1 := by
    simp only [Budget.A, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_sum]
    rfl
  have hM : (Budget.M R B : ℝ) = 3 + F*W*(G+B.H) + T := by
    simp only [Budget.M, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_sum,
      Rat.cast_max, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
    rfl
  refine ⟨S,le_max_left _ _,?_⟩
  intro a N i last x y p E hE hy hp hx hold b s
  let A := allocation R model B hB
  let δ : ℝ := A.zeta a N i
  let X := P*E + (r:ℝ)*ξ R model a N i
  let H := D*X + G*(E+δ) + B.H*δ
  have hδ : 0 ≤ δ := Rat.cast_nonneg.mpr (A.bounds a N i).1.le
  have hX : 0 ≤ X := (gap_nonneg _ _).trans hx
  have hD' : 0 ≤ D := Finset.sum_nonneg fun j _ => hD j
  have hG' : 0 ≤ G := Finset.sum_nonneg fun j _ => hG j
  have hH : 0 ≤ H := by unfold H; positivity
  have hheads (j : Fin B.H) :
      Near ((toHeadTrace (b.heads j)).output i) (s j) H := by
    have near := (stage_head R hR model B hB a N i last x y j (p j) X E hX hE hy
      (hp j) (fun k => (gap_coord _ _ k).trans hx) (hold j)).2.2
    apply near.mono
    let q (t : Fin B.H) := (Budget.D R (B.heads t) : ℝ)*X +
      (Budget.G R (B.heads t) : ℝ)*(E+δ) + δ
    have hq (t) : 0 ≤ q t :=
      add_nonneg (add_nonneg (mul_nonneg (hD t) hX) (mul_nonneg (hG t) (add_nonneg hE hδ))) hδ
    refine (Finset.single_le_sum (f := q) (fun t _ => hq t) (Finset.mem_univ j)).trans_eq ?_
    simp only [q, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  obtain ⟨hm,ho⟩ := stage_finish R hR model B hB a N i last x y s X H hx hH hheads
  have hη : 0 ≤ rowError a N i := by unfold rowError; positivity
  constructor
  · have heq : (3+F*W*(G+B.H)+T)*δ = ξ R model a N i := by
      rw [← hM]
      exact zeta_mul_M R model B hB a N i
    rw [hA]
    exact ho.trans ((output_gain F P W D G B.H r _ E δ T hδ heq).trans
      (add_le_add (mul_le_mul_of_nonneg_right hL hE) le_rfl))
  · have hξ : ξ R model a N i ≤ rowError a N i :=
      div_le_self hη (by exact_mod_cast (show 1 ≤ Budget.Cev R model from le_max_left _ _))
    have hδ' : δ ≤ rowError a N i := (A.bounds a N i).2.2.1.trans (half_le_self hη)
    exact hm.trans ((mid_gain P W D G B.H r _ E δ _ _ (zero_le_one.trans hP)
      (Rat.cast_nonneg.mpr (Budget.amp_nonneg _)) hD' hG' (Nat.cast_nonneg _)
      (Rat.cast_nonneg.mpr hr) hE hη hξ hδ' (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hK (add_nonneg hE hη)))

end

/-! ## The independent real trajectory and the numerical cache projections -/

section

variable {ι : Type} {B L : Layer ι} {pre : List (Layer ι)} {i : ℕ}

/-- All heads at each layer, in network order. The final layer is explicit
because the handoff also compares the input to its FFN. -/
def Bank (i : ℕ) (L : Layer ι) : List (Layer ι) → Type
  | [] => Hist i L
  | B :: bs => Hist i B × Bank i L bs

def emptyBank (L : Layer ι) : (bs : List (Layer ι)) → Bank 0 L bs
  | [] => fun _ => Fin.elim0
  | _ :: bs => (fun _ => Fin.elim0, emptyBank L bs)

def bankErr (i : ℕ) (L : Layer ι) :
    (bs : List (Layer ι)) → Bank i L bs → Bank i L bs → ℝ
  | [], p, q => histErr (B := L) (i := i) p q
  | B :: bs, p, q => max (histErr (B := B) (i := i) p.1 q.1)
      (bankErr i L bs p.2 q.2)

theorem bankErr_nonneg (i : ℕ) (L : Layer ι) (bs : List (Layer ι)) (p q : Bank i L bs) :
    0 ≤ bankErr i L bs p q := by
  cases bs with
  | nil => exact ((histErr_le (B := L) (i := i) p q _).mp le_rfl).1
  | cons B bs =>
    rw [bankErr]
    exact (((histErr_le (B := B) (i := i) p.1 q.1 _).mp le_rfl).1).trans (le_max_left _ _)

theorem bankErr_zero (L : Layer ι) (bs : List (Layer ι)) (p q : Bank 0 L bs) :
    bankErr 0 L bs p q = 0 := by
  induction bs with
  | nil => exact histErr_zero (B := L) p q
  | cons B bs ih => rw [bankErr, histErr_zero, ih, max_self]

variable [Fintype ι]

def slots {a N g : ℕ} : {bs : List (Layer ι)} → {u : ℕ → ι → ℚ} →
    NoPEPrefixToK.Path a N g L bs u → (i : ℕ) → Bank i L bs
  | _, _, .last c, i => oldKV c i
  | _, _, .push c tail, i => (oldKV c i, slots tail i)

def admissible (R : ℚ) (p : Hist i B) : Prop :=
  ∀ j t, ∃ v, Bounded v R ∧ p j t = headKV (B.heads j) v

def valid (R : ℚ) (i : ℕ) (L : Layer ι) : (bs : List (Layer ι)) → Bank i L bs → Prop
  | [], p => admissible (B := L) (i := i) R p
  | B :: bs, p => admissible (B := B) (i := i) R p.1 ∧ valid R i L bs p.2

theorem valid_empty (R : ℚ) (L : Layer ι) (bs : List (Layer ι)) :
    valid R 0 L bs (emptyBank L bs) := by
  induction bs with
  | nil => exact fun _ t => Fin.elim0 t
  | cons _ _ ih => exact ⟨fun _ t => Fin.elim0 t, ih⟩

def write (B : Layer ι) (p : Hist i B) (v : ι → ℝ) : Hist (i+1) B :=
  fun j => appendKV (p j) (headKV (B.heads j) v)

theorem valid_write {R : ℚ} {p : Hist i B} (hp : admissible R p)
    {v : ι → ℝ} (hv : Bounded v R) : admissible R (write B p v) := by
  intro j t
  refine Fin.lastCases ?_ (fun k => ?_) t
  · exact ⟨v,hv,appendKV_current _ _⟩
  · rw [write, appendKV_old]
    exact hp j k

/-- This is the real computation, starting from its own empty cache.
Neither the parameters nor the arguments involve a precision or a rounded row. -/
structure ExactRow (i : ℕ) (L : Layer ι) (pre : List (Layer ι)) where
  kv : Bank i L pre
  mid : ι → ℝ
  hidden : ι → ℝ

def exactStep (i : ℕ) (L : Layer ι) :
    (bs : List (Layer ι)) → Bank i L bs → (ι → ℝ) → ExactRow (i+1) L bs
  | [], p, v =>
    let s := fun j => exactRead (L.heads j) (p j) v
    ⟨write L p v, midFormula L v s, outFormula L v s⟩
  | B :: bs, p, v =>
    let s := fun j => exactRead (B.heads j) (p.1 j) v
    let r := exactStep i L bs p.2 (outFormula B v s)
    ⟨(write B p.1 v, r.kv),r.mid,r.hidden⟩

def rowInput (T : Alphabet ι) (w : List Bool) (i : ℕ) (v : ι → ℝ) :=
  if i ≤ w.length + 1 then liftVec (T.prompt w i) else v

def reference (T : Alphabet ι) (pre : List (Layer ι)) (L : Layer ι) (w : List Bool) :
    (i : ℕ) → ExactRow i L pre
  | 0 => ⟨emptyBank L pre,0,0⟩
  | i+1 =>
    let r := reference T pre L w i
    exactStep i L pre r.kv (rowInput T w i r.hidden)

variable [Nonempty ι]

theorem real_output {R : ℚ} (hR : dim ι ≤ R) (B : Layer ι) (v : ι → ℝ)
    (s : ∀ j, Vec (B.width j)) : Bounded (outFormula B v s) R := by
  let m := midFormula B v s
  let x := m + B.feedForward m
  let d := (Fintype.card ι : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have he : (0:ℝ) < B.eps := by exact_mod_cast B.eps_pos
  have hp : 0 < variance x + B.eps := add_pos_of_nonneg_of_pos
    (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hd.le) he
  have hr : d+1 ≤ (R:ℝ) := by unfold dim at hR; unfold d; exact_mod_cast hR
  intro k
  change |(x k - mean x) / Real.sqrt (variance x + B.eps)| ≤ _
  rw [abs_div,abs_of_pos (Real.sqrt_pos_of_pos hp),div_le_iff₀ (Real.sqrt_pos_of_pos hp)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show Real.sqrt d ≤ (R:ℝ) from le_trans (by nlinarith [Real.sq_sqrt hd.le]) hr)
    (Real.sqrt_nonneg _))
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    sq_abs,mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt hp.le,mul_add]
  unfold variance mean
  rw [mul_div_cancel₀ _ hd.ne']
  exact le_add_of_le_of_nonneg
    (Finset.single_le_sum (f := fun j => (x j - mean x)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)) (mul_nonneg hd.le he.le)

theorem exactStep_valid {R : ℚ} (hR : dim ι ≤ R) (bs : List (Layer ι)) (p : Bank i L bs)
    (v : ι → ℝ) (hp : valid R i L bs p) (hv : Bounded v R) :
    valid R (i+1) L bs (exactStep i L bs p v).kv ∧
    Bounded (exactStep i L bs p v).hidden R := by
  induction bs generalizing v with
  | nil => exact ⟨valid_write (B := L) (i := i) (p := p) hp hv,real_output hR L _ _⟩
  | cons B bs ih =>
    rw [valid] at hp
    have ht := ih p.2 _ hp.2 (real_output hR B v (fun j => exactRead (B.heads j) (p.1 j) v))
    exact ⟨⟨valid_write hp.1 hv,ht.1⟩,ht.2⟩

theorem reference_valid (T : Alphabet ι) (pre : List (Layer ι)) (L : Layer ι)
    (w : List Bool) (i : ℕ) :
    valid (radiusQ T) i L pre (reference T pre L w i).kv ∧
    Bounded (reference T pre L w i).hidden (radiusQ T) := by
  induction i with
  | zero =>
    refine ⟨valid_empty _ _ _,fun j => ?_⟩
    change |(0:ℝ)| ≤ _
    rw [abs_zero]
    exact_mod_cast radiusQ_nonneg T
  | succ i ih =>
    apply exactStep_valid (radiusQ_large T) _ _ _ ih.1
    unfold rowInput
    split
    · intro k
      unfold liftVec
      exact_mod_cast prompt_le T w i k
    · exact ih.2

end

/-! ## Induction through the actual stack of the fixed model -/

section

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- A single stage, retaining both the freshly projected pair and the
untouched older pairs for every head. The input coefficient r is the
one used when traversing recordGains, including for the terminal stage. -/
theorem stage_record (R : ℚ) (hR : dim ι ≤ R) (model : List (Layer ι))
    (B : Layer ι) (hB : B ∈ model) (P : ℝ) (hP : 1 ≤ P) (r : ℚ) (hr : 0 ≤ r)
    (cap : ∀ j, max (Budget.amp (B.heads j).WK*r+1) (Budget.amp (B.heads j).WV*r+1)
      ≤ Budget.Cev R model) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ (a N i : ℕ) (last : Bool) (x : Rows ι R) (y : ι → ℝ)
      (p : Hist i B) (E : ℝ), 0 ≤ E → Bounded y R → admissible R p →
      gap (liftVec (raw x i)) y ≤ P*E + (r:ℝ)*ξ R model a N i →
      let b := stage (allocation R model B hB) a N B hR last x
      histErr (B := B) (i := i) (oldKV b i) p ≤ E →
      let s := fun j => exactRead (B.heads j) (p j) y
      histErr (B := B) (i := i+1) (oldKV b (i+1)) (write B p y) ≤ S*E + rowError a N i ∧
      gap (liftVec (b.output i)) (outFormula B y s) ≤
        S*E + ((Budget.A R B*r+1:ℚ):ℝ)*ξ R model a N i ∧
      gap (liftVec (b.mid i)) (midFormula B y s) ≤ S*(E + rowError a N i) := by
  obtain ⟨S,hS,hs⟩ := stage_gain R hR model B hB P hP r hr
  obtain ⟨K,hK,hk⟩ := new_gain R hR model B hB P hP r hr cap
  refine ⟨max S K,hS.trans (le_max_left _ _),?_⟩
  intro a N i last x y p E hE hy hp hx b he s
  have hη : 0 ≤ rowError a N i := by unfold rowError; positivity
  have ho := ((histErr_le (B := B) (i := i) _ p E).mp he).2
  have hnew := hk a N i last x y E hE hx
  obtain ⟨hout,hmid⟩ := hs a N i last x y p E hE hy hp hx ho
  have hle := mul_le_mul_of_nonneg_right (le_max_left S K) hE
  have hle' := mul_le_mul_of_nonneg_right (le_max_right S K) hE
  refine ⟨?_,hout.trans (add_le_add hle le_rfl),hmid.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hE hη))⟩
  have hlim : E ≤ max S K * E + rowError a N i :=
    ((le_mul_of_one_le_left hE hK).trans hle').trans (le_add_of_nonneg_right hη)
  apply (histErr_le (B := B) (i := i+1) _ _ _).mpr
  refine ⟨hE.trans hlim,?_⟩
  intro j t
  refine Fin.lastCases ?_ (fun k => ?_) t
  · rw [write,appendKV_current]
    exact ⟨fun l => ((hnew j).1 l).trans (add_le_add hle' le_rfl),
      fun l => ((hnew j).2 l).trans (add_le_add hle' le_rfl)⟩
  · rw [write,appendKV_old,oldKV_kept]
    exact ⟨fun l => ((ho j k).1 l).trans hlim,fun l => ((ho j k).2 l).trans hlim⟩

omit [Nonempty ι] in
private theorem current_cap (R : ℚ) (model tail : List (Layer ι)) (B : Layer ι) (r : ℚ)
    (h : ∀ v ∈ Budget.recordGains R (B :: tail) r, v ≤ Budget.Cev R model) :
    ∀ j, max (Budget.amp (B.heads j).WK*r+1) (Budget.amp (B.heads j).WV*r+1) ≤
      Budget.Cev R model := by
  intro j
  apply h
  rw [Budget.recordGains]
  exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

omit [Nonempty ι] in
private theorem final_charge (R : ℚ) (model : List (Layer ι)) (a N i : ℕ)
    {r : ℚ} (hr : r ≤ Budget.Cev R model) :
    (r:ℝ)*ξ R model a N i ≤ rowError a N i := by
  have hp : (0:ℝ) < Budget.Cev R model :=
    Rat.cast_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  have hη : 0 ≤ rowError a N i := by unfold rowError; positivity
  unfold ξ
  exact (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr hr)
    (div_nonneg hη hp.le)).trans_eq (mul_div_cancel₀ _ hp.ne')

/-- Follow the concrete suffix of the compiled stack. All intermediate
hidden errors use the corresponding incoming gain r. Only the hidden
error at the very end is charged to the returned record. -/
theorem project_record (T : Alphabet ι) (model : List (Layer ι))
    (L : Layer ι) (bs : List (Layer ι)) (h : bs ++ [L] ⊆ model)
    (P : ℝ) (hP : 1 ≤ P) (r : ℚ) (hr : 0 ≤ r)
    (cap : ∀ v ∈ Budget.recordGains (radiusQ T) (bs ++ [L]) r,
      v ≤ Budget.Cev (radiusQ T) model) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a N i : ℕ) (x : Rows ι (radiusQ T)) (y : ι → ℝ)
      (p : Bank i L bs) (E : ℝ), 0 ≤ E → Bounded y (radiusQ T) →
      valid (radiusQ T) i L bs p →
      gap (liftVec (raw x i)) y ≤ P*E + (r:ℝ)*ξ (radiusQ T) model a N i →
      let b := project T model a N L bs h x
      bankErr i L bs (slots b i) p ≤ E →
      let v := exactStep i L bs p y
      bankErr (i+1) L bs (slots b (i+1)) v.kv ≤ C*E + rowError a N i ∧
      gap (liftVec (b.lastBlock.output i)) v.hidden ≤ C*E + rowError a N i ∧
      gap (liftVec (b.lastBlock.mid i)) v.mid ≤ C*(E + rowError a N i) := by
  let R := radiusQ T
  have hR := radiusQ_large T
  induction bs generalizing P r with
  | nil =>
    have hL : L ∈ model := h List.mem_cons_self
    obtain ⟨S,hS,step⟩ := stage_record R hR model L hL P hP r hr
      (current_cap R model [] L r cap)
    have hc : Budget.A R L*r+1 ≤ Budget.Cev R model :=
      cap _ (Budget.terminal_mem R [L] r)
    refine ⟨S,hS,?_⟩
    intro a N i x y p E hE hy hp hx b he v
    obtain ⟨hk,ho,hm⟩ := step a N i true x y p E hE hy hp hx he
    exact ⟨hk,ho.trans (add_le_add le_rfl (final_charge R model a N i hc)),hm⟩
  | cons B bs ih =>
    have hB : B ∈ model := h List.mem_cons_self
    have ht : bs ++ [L] ⊆ model := fun _ hb => h (List.mem_cons_of_mem _ hb)
    obtain ⟨S,hS,step⟩ := stage_record R hR model B hB P hP r hr
      (current_cap R model (bs ++ [L]) B r cap)
    have hc : ∀ v ∈ Budget.recordGains R (bs ++ [L]) (Budget.A R B*r+1),
        v ≤ Budget.Cev R model := by
      intro v hv
      apply cap
      rw [List.cons_append,Budget.recordGains]
      exact List.mem_append_right _ hv
    obtain ⟨K,hK,tail⟩ := ih ht S hS (Budget.A R B*r+1)
      (add_nonneg (mul_nonneg (A_nonneg R B) hr) zero_le_one) hc
    refine ⟨max S K,hS.trans (le_max_left _ _),?_⟩
    intro a N i x y p E hE hy hp hx b he v
    let A := allocation R model B hB
    let l := (bs ++ [L]).isEmpty
    let c := stage A a N B hR l x
    let next : Rows ι R := fun t => ⟨c.output t,stage_bound A a N B hR l x t⟩
    let z := outFormula B y (fun j => exactRead (B.heads j) (p.1 j) y)
    rw [valid] at hp
    rw [bankErr,max_le_iff] at he
    obtain ⟨hu,ho,_⟩ := step a N i l x y p.1 E hE hy hp.1 hx he.1
    obtain ⟨hv,hout,hmid⟩ := tail a N i next z p.2 E hE
      (real_output hR B y _) hp.2 ho he.2
    have hη : 0 ≤ rowError a N i := by unfold rowError; positivity
    have h₁ := mul_le_mul_of_nonneg_right (le_max_left S K) hE
    have h₂ := mul_le_mul_of_nonneg_right (le_max_right S K) hE
    refine ⟨?_,hout.trans (add_le_add h₂ le_rfl),
      hmid.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hE hη))⟩
    rw [bankErr,max_le_iff]
    exact ⟨hu.trans (add_le_add h₁ le_rfl),hv.trans (add_le_add h₂ le_rfl)⟩

end

/-! ## Full record error from the raw word -/

section

variable {ι : Type} [Fintype ι] [Nonempty ι]
  (T : Alphabet ι) (pre : List (Layer ι)) (L : Layer ι)

/-- The last stored hidden vector, with a zero seed before BOS. -/
def storedHidden (a : ℕ) (w : List Bool) : ℕ → ι → ℝ
  | 0 => 0
  | i+1 => liftVec ((Fixed.run T (pre ++ [L]) a w).output i)

/-- The full record distance after i rows. This is the maximum over the
last hidden vector and every retained key and value at every layer. -/
def error (a : ℕ) (w : List Bool) (i : ℕ) : ℝ :=
  let r := reference T pre L w i
  max (vecErr (storedHidden T pre L a w i) r.hidden)
    (bankErr i L pre (slots (path T pre L a w) i) r.kv)

theorem error_le (a : ℕ) (w : List Bool) (i : ℕ) (E : ℝ) :
    error T pre L a w i ≤ E ↔
      (0 ≤ E ∧ Near (storedHidden T pre L a w i) (reference T pre L w i).hidden E) ∧
      bankErr i L pre (slots (path T pre L a w) i) (reference T pre L w i).kv ≤ E := by
  unfold error
  rw [max_le_iff,vecErr_le]

theorem error_zero (a : ℕ) (w : List Bool) : error T pre L a w 0 = 0 := by
  apply le_antisymm
  · rw [error_le,bankErr_zero]
    exact ⟨⟨le_rfl,fun j => by change |(0:ℝ)-0| ≤ 0; norm_num⟩,le_rfl⟩
  · exact (((error_le T pre L a w 0 _).mp le_rfl).1.1)

theorem true_input (a : ℕ) (w : List Bool) (i : ℕ) :
    liftVec ((Fixed.run T (pre ++ [L]) a w).input i) =
      rowInput T w i (storedHidden T pre L a w i) := by
  unfold rowInput
  split
  · rename_i h
    rw [(Fixed.run T (pre ++ [L]) a w).prompt i h]
  · rename_i h
    cases i with
    | zero => omega
    | succ i => rw [(Fixed.run T (pre ++ [L]) a w).feedback i (by omega)]; rfl

/-- The comparison input uses the exact token on every raw position.
After EOS each side uses its own entire preceding output. -/
theorem inputs_near (a : ℕ) (w : List Bool) (i : ℕ) :
    Near (liftVec ((Fixed.run T (pre ++ [L]) a w).input i))
      (rowInput T w i (reference T pre L w i).hidden) (error T pre L a w i) := by
  obtain ⟨⟨hp,hh⟩,_⟩ := (error_le T pre L a w i _).mp le_rfl
  rw [true_input]
  unfold rowInput
  split
  · intro k
    rw [sub_self,abs_zero]
    exact hp
  · exact hh

/-- H.2 in absolute rows, with the intermediate comparison of p.141.
The same constant works for both bounds. It is fixed before a, the word
and the row. Only the intermediate operand carries a factor on the new
noise. In the returned record its coefficient is one. -/
theorem record_and_mid :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (a : ℕ) (w : List Bool) (i : ℕ),
      error T pre L a w (i+1) ≤ Λ * error T pre L a w i + rowError a (w.length+2) i ∧
      Near (z T pre L a w i) (reference T pre L w (i+1)).mid
        (Λ * (error T pre L a w i + rowError a (w.length+2) i)) := by
  let model := pre ++ [L]
  let P := (Fintype.card ι : ℝ)
  have hP : 1 ≤ P := by
    unfold P
    exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos : 1 ≤ Fintype.card ι)
  have hc : ∀ v ∈ Budget.recordGains (radiusQ T) model 0, v ≤ Budget.Cev (radiusQ T) model :=
    fun _ hv => (Budget.le_high hv).trans (le_max_right _ _)
  obtain ⟨Λ,hΛ,h⟩ := project_record T model L pre (fun _ h => h) P hP 0 le_rfl hc
  refine ⟨Λ,hΛ,?_⟩
  intro a w i
  let x := Fixed.inputs T model a w
  let p := path T pre L a w
  let r := reference T pre L w i
  let y := rowInput T w i r.hidden
  let E := error T pre L a w i
  have hw := reference_valid T pre L w i
  have hy : Bounded y (radiusQ T) := by
    unfold y rowInput
    split
    · intro k
      unfold liftVec
      exact_mod_cast prompt_le T w i k
    · exact hw.2
  obtain ⟨⟨hp,_⟩,hkv⟩ := (error_le T pre L a w i _).mp le_rfl
  have hv : gap (liftVec (raw x i)) y ≤
      P*E + ((0:ℚ):ℝ)*ξ (radiusQ T) model a (w.length+2) i := by
    rw [Rat.cast_zero,zero_mul,add_zero]
    exact gap_near (inputs_near T pre L a w i)
  obtain ⟨hb,ho,hm⟩ := h a (w.length+2) i x y r.kv E hp hy hw.1 hv hkv
  constructor
  · apply (error_le T pre L a w (i+1) _).mpr
    refine ⟨⟨(gap_nonneg _ _).trans ho,?_⟩,hb⟩
    rw [storedHidden,← path_output]
    exact fun j => (gap_coord _ _ j).trans ho
  · exact fun j => (gap_coord _ _ j).trans hm

/-- Input for the absolute-row induction in K, including BOS, EOS and
all intermediate feedback positions. The zero index is before BOS. -/
theorem raw_record_error :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (a : ℕ), 0 < a → ∀ w : List Bool,
      error T pre L a w 0 = 0 ∧
      ∀ i, error T pre L a w (i+1) ≤ Λ * error T pre L a w i + rowError a (w.length+2) i := by
  obtain ⟨Λ,hΛ,h⟩ := record_and_mid T pre L
  exact ⟨Λ,hΛ,fun a _ w => ⟨error_zero T pre L a w,fun i => (h a w i).1⟩⟩

/-- The actual first LN of the last block versus the first LN reached
by the separate exact run on the same word, with its own old cache. -/
theorem last_mid_error :
    ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ (a : ℕ), 0 < a → ∀ (w : List Bool) (i : ℕ),
      Near (z T pre L a w i) (reference T pre L w (i+1)).mid
        (C₂ * (error T pre L a w i + rowError a (w.length+2) i)) := by
  obtain ⟨Λ,hΛ,h⟩ := record_and_mid T pre L
  exact ⟨Λ,hΛ,fun a _ w i => (h a w i).2⟩

end

/-! ## Coordinate access for downstream bounds -/

section

variable {ι : Type}

/-- Pointwise view of the entire cache, including the terminal layer. -/
def bankNear (i : ℕ) (L : Layer ι) (E : ℝ) :
    (bs : List (Layer ι)) → Bank i L bs → Bank i L bs → Prop
  | [], p, q => HistNear (B := L) (i := i) p q E
  | B :: bs, p, q => HistNear (B := B) (i := i) p.1 q.1 E ∧
      bankNear i L E bs p.2 q.2

theorem bankErr_le (i : ℕ) (L : Layer ι) (E : ℝ) (bs : List (Layer ι)) (p q : Bank i L bs) :
    bankErr i L bs p q ≤ E ↔ 0 ≤ E ∧ bankNear i L E bs p q := by
  induction bs with
  | nil => exact histErr_le (B := L) (i := i) p q E
  | cons B bs ih =>
    rw [bankErr,max_le_iff,histErr_le,ih,bankNear]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

variable [Fintype ι] [Nonempty ι] (T : Alphabet ι) (pre : List (Layer ι))
  (L : Layer ι) (a : ℕ) (w : List Bool) (i : ℕ)

theorem record_coordinates :
    let E := error T pre L a w i
    let r := reference T pre L w i
    0 ≤ E ∧ Near (storedHidden T pre L a w i) r.hidden E ∧
      bankNear i L E pre (slots (path T pre L a w) i) r.kv := by
  obtain ⟨⟨hp,hh⟩,hk⟩ := (error_le T pre L a w i _).mp le_rfl
  exact ⟨hp,hh,((bankErr_le _ _ _ _ _ _).mp hk).2⟩

theorem hidden_error :
    Near (liftVec ((Fixed.run T (pre ++ [L]) a w).output i))
      (reference T pre L w (i+1)).hidden (error T pre L a w (i+1)) :=
  (record_coordinates T pre L a w (i+1)).2.1

theorem feedback_error (hi : w.length+2 ≤ i) :
    Near (liftVec ((Fixed.run T (pre ++ [L]) a w).input i))
      (reference T pre L w i).hidden (error T pre L a w i) := by
  simpa only [rowInput,if_neg (show ¬i ≤ w.length+1 by omega)] using
    inputs_near T pre L a w i

end

end
end Coconut.NoPERawRecordError
