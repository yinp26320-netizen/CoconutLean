import Coconut.T7FirstLower
import Coconut.DyadicSqrtEnclosure
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Floor.Ring

/-! Theorem 7, Appendix L.2. Rows in the implementation are zero based:
`t` old positions means absolute position `i = t+1`. Comparison is local
to the actual incoming record. Only writes at this position incur new errors.
The two layers use the full physical residual even off the paired subspace. -/
namespace Coconut.T7FirstLog

open T7FirstLower AttentionBlock
noncomputable section
set_option maxHeartbeats 1200000

abbrev I := Fin 9 ⊕ Fin 9
abbrev V := Phys 9
abbrev Hist (t : ℕ) := History 2 t 9
abbrev Units := (I ⊕ I) ⊕ Fin 2

/-- h, x, b, m, f, u, v, and two unused lanes. -/
def frame (x b m : ℝ) : Vec 9 :=
  fun i => if i = 0 then 1 else if i = 1 then x else if i = 2 then b else
    if i = 3 then m else 0

def slot (y : V) (j : Fin 9) : ℝ := (y (.inl j) - y (.inr j)) / 2
def dot (r : I → ℚ) (y : V) : ℝ := ∑ j, (r j : ℝ) * y j
def pick (k : Fin 9) : I → ℚ :=
  Sum.elim (fun j => if k = j then 1/2 else 0) (fun j => if k = j then -1/2 else 0)

theorem dot_pick (k : Fin 9) (y : V) : dot (pick k) y = slot y k := by
  simp [dot, pick, slot, Fintype.sum_sum_type, apply_ite]
  ring

theorem dot_add (r s : I → ℚ) (y : V) : dot (r+s) y = dot r y + dot s y := by
  simp [dot, add_mul, Finset.sum_add_distrib]
theorem dot_scale (a : ℚ) (r : I → ℚ) (y : V) :
    dot (a • r) y = (a : ℝ) * dot r y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, Finset.mul_sum]

/-- false is block one. Only head zero is projected. -/
def readRow (d : Bool) : I → ℚ :=
  if d then pick 3 + (-1/8 : ℚ) • pick 2 else pick 2

def reader (d : Bool) : Head 9 9 where
  width_pos := by decide
  WQ := 0
  WK := 0
  WV := fun k => if k = 0 then readRow d else 0
  bQ := 0
  bK := 0
  bV := 0

def gateRow (d : Bool) : I → ℚ :=
  if d then (2 : ℚ) • pick 1 + pick 6
  else (12 : ℚ) • pick 5 + (12 : ℚ) • pick 4 + (-33/2 : ℚ) • pick 0

def keep (d : Bool) (i : Fin 9) : I → ℚ :=
  if i = 0 ∨ (d = false ∧ (i = 1 ∨ i = 2)) then pick i else 0

def markLane (d : Bool) : Fin 9 := if d then 1 else 3
def obsLane (d : Bool) : Fin 9 := if d then 6 else 5
def pairQ {α : Type} [Neg α] (y : Fin 9 → α) : I → α := Sum.elim y (-y)
def unitQ (i j : I) : ℚ := if i = j then 1 else 0

def w₁ (d : Bool) : Units → I → ℚ :=
  Sum.elim (Sum.elim unitQ (-unitQ))
    (fun k => if k = 0 then gateRow d else gateRow d + (-1 : ℚ) • pick 0)

def tap (d : Bool) : I → ℚ := pairQ (fun i => if i = markLane d then 1 else 0)

def w₂ (d : Bool) (K : ℚ) (i : I) : Units → ℚ :=
  let a := K • pairQ (keep d) i + (-1 : ℚ) • unitQ i
  Sum.elim (Sum.elim a (-a)) (fun k => if k = 0 then K * tap d i else -(K * tap d i))

def reindex : Hidden 9 20 ≃ Units :=
  Fintype.equivOfCardEq (by simp [Hidden, Units, I, Fintype.card_sum])

def gain (e : ℚ) := 32 * (1 + e)

structure Config where
  eps : ℚ
  pos : 0 < eps

def block (c : Config) (d : Bool) : Parameters 9 2 9 20 where
  physical_pos := by decide
  head_count_pos := by decide
  eps := c.eps
  eps_pos := c.pos
  heads := fun _ => reader d
  WO := fun i a => if a = (0,0) then pairQ (fun j => if j = obsLane d then (1 : ℚ) else 0) i else 0
  bO := 0
  W1 := fun k => w₁ d (reindex k)
  b1 := 0
  W2 := fun i k => w₂ d (gain c.eps) i (reindex k)
  b2 := 0

def network (c : Config) : CausalNetwork.Network 9 2 9 20 := [block c false, block c true]

def logic (d : Bool) (x : Vec 9) : Vec 9 :=
  let g := if d then 2*x 1 + x 6 else 12*x 5 + 12*x 4 - 33*x 0/2
  fun i => (if i = 0 ∨ (d = false ∧ (i = 1 ∨ i = 2)) then x i else 0) +
    (if i = markLane d then relu g - relu (g - x 0) else 0)

private theorem unit_eval (a : I → ℚ) (y : V) :
    (∑ j, (a j : ℝ) * relu (dot (unitQ j) y)) +
      (∑ j, ((-a j : ℚ) : ℝ) * relu (dot (-unitQ j) y)) = dot a y := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h : dot (unitQ j) y = y j := by simp [dot, unitQ, apply_ite]
  have hn : dot (-unitQ j) y = -y j := by simp [dot, unitQ, apply_ite]
  rw [h, hn, Rat.cast_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub, relu_sub_neg]

private theorem ffn_row (c : Config) (d : Bool) (y : V) (i : I) :
    (y + feedForward (block c d) y) i =
    (gain c.eps : ℝ) * (dot (pairQ (keep d) i) y +
      (tap d i : ℝ) * (relu (dot (gateRow d) y) - relu (dot (gateRow d) y - slot y 0))) := by
  let K := gain c.eps
  change y i + ((∑ k, (w₂ d K i (reindex k) : ℝ) *
    relu (dot (w₁ d (reindex k)) y + ((0 : ℚ) : ℝ))) + ((0 : ℚ) : ℝ)) = _
  simp only [Rat.cast_zero, add_zero]
  rw [Equiv.sum_comp reindex (fun k => (w₂ d K i k : ℝ) * relu (dot (w₁ d k) y))]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [w₂, w₁, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
  rw [unit_eval, Fin.sum_univ_two]
  have hi : dot (unitQ i) y = y i := by simp [dot, unitQ, apply_ite]
  have hn (r : I → ℚ) : dot (-r) y = -dot r y := by simp [dot, Finset.sum_neg_distrib]
  norm_num [dot_add, dot_scale, dot_pick, hi, K, hn]
  ring_nf

theorem full_residual (c : Config) (d : Bool) (y : V) :
    y + feedForward (block c d) y = (gain c.eps : ℝ) • pair (logic d (slot y)) := by
  funext i
  rw [ffn_row]
  have h (r : I → ℚ) : dot (-r) y = -dot r y := by simp [dot, Finset.sum_neg_distrib]
  have h0 : dot 0 y = 0 := by simp [dot]
  have hk (j : Fin 9) : dot (keep d j) y =
      (if j = 0 ∨ (d = false ∧ (j = 1 ∨ j = 2)) then slot y j else 0) := by
    unfold keep
    split <;> simp only [dot_pick, h0]
  have hg : dot (gateRow d) y = (if d then 2*slot y 1 + slot y 6
      else 12*slot y 5 + 12*slot y 4 - 33*slot y 0/2) := by
    cases d <;> norm_num [gateRow, dot_add, dot_scale, dot_pick, h]
    ring
  rw [hg]
  rcases i with j|j <;> by_cases hj : j = markLane d <;>
    simp only [logic, tap, pairQ, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      h, hk, Pi.smul_apply, smul_eq_mul, pair_inl, pair_inr, hj,
      if_true, if_false, Rat.cast_neg, Rat.cast_zero, Rat.cast_one] <;> ring

def inc (d : Bool) (u : ℝ) : Vec 9 := fun i => if i = obsLane d then u else 0

theorem mix_eq (c : Config) (d : Bool) (v : Fin 2 → Vec 9) :
    mix (block c d) v = pair (inc d (v 0 0)) := by
  funext i
  rcases i with j|j <;> by_cases hj : j = obsLane d <;>
    simp [mix, block, qmul, pairQ, inc, hj, apply_ite]

theorem slot_mix (d : Bool) (y : V) (u : ℝ) (j : Fin 9) :
    slot (y + pair (inc d u)) j = slot y j + inc d u j := by
  simp [slot]
  ring

def total {t : ℕ} (h : Hist t) : ℝ := ∑ j, (h 0 j).value 0

def avg {t : ℕ} (d : Bool) (h : Hist t) (y : V) :=
  (total h + dot (readRow d) y) / ((t : ℝ) + 1)

theorem uniform {t : ℕ} (d : Bool) (h : Hist t) (y : V) :
    attention (reader d) (h 0) y 0 = avg d h y := by
  have hz (k : Vec 9) : score (query (reader d) y) k = 0 := by
    simp [score, query, reader, qmul]
  have he : (bornKV (reader d) y).value 0 = dot (readRow d) y := by
    simp [reader, bornKV, qmul, dot]
  simp only [attention, hz, softmax, partition, Real.exp_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one, ← Finset.mul_sum]
  rw [Fin.sum_univ_castSucc, appendKV_current, he]
  simp only [appendKV_old, avg, total]
  ring

def localOut (c : Config) (d : Bool) (z : V) : V :=
  let y := layerNorm c.eps z
  layerNorm c.eps (y + feedForward (block c d) y)

theorem row_eq {t : ℕ} (c : Config) (d : Bool) (h : Hist t) (y : V) :
    (step (block c d) h y).1 =
      localOut c d (y + pair (inc d (avg d h y))) := by
  simp only [step, finish, mix_eq]
  change localOut c d (y + pair (inc d (attention (reader d) (h 0) y 0))) = _
  rw [uniform]

theorem frame_energy {x b m : ℝ} (hx : |x| ≤ 2) (hb : |b| ≤ 1) (hm : |m| ≤ 1) :
    1/9 ≤ energy (frame x b m) ∧ energy (frame x b m) ≤ 7/9 := by
  simp +decide [energy, Fin.sum_univ_succ, frame]
  constructor
  · nlinarith [sq_nonneg x, sq_nonneg b, sq_nonneg m]
  · nlinarith [sq_le_sq.mpr (show |x| ≤ |(2:ℝ)| by simpa using hx),
      sq_le_sq.mpr (show |b| ≤ |(1:ℝ)| by simpa using hb),
      sq_le_sq.mpr (show |m| ≤ |(1:ℝ)| by simpa using hm)]

private theorem mean_bound {z : V} {a : ℝ} (hz : ∀ j, |z j| ≤ a) : |mean z| ≤ a := by
  have hc : (0:ℝ) < Fintype.card I := by norm_num [I, Fintype.card_sum]
  unfold mean
  rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ((Finset.sum_le_sum
    (fun j _ => hz j)).trans ?_)
  simp [mul_comm]

private theorem var_bound {z : V} (hz : ∀ j, |z j| ≤ 7) :
    0 ≤ variance z ∧ variance z ≤ 196 := by
  refine ⟨div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity),
    (le_abs_self _).trans (mean_bound ?_)⟩
  intro j
  rw [abs_of_nonneg (sq_nonneg _)]
  have h := (abs_sub _ _).trans (add_le_add (hz j) (mean_bound hz))
  nlinarith [sq_abs (z j - mean z), pow_le_pow_left₀ (abs_nonneg _) h 2]

private theorem homogeneous (d : Bool) (x : Vec 9) {a : ℝ} (ha : 0 ≤ a) :
    logic d (a • x) = a • logic d x := by
  let g := if d then 2*x 1 + x 6 else 12*x 5 + 12*x 4 - 33*x 0/2
  have hg : (if d then 2*(a • x) 1 + (a • x) 6
      else 12*(a • x) 5 + 12*(a • x) 4 - 33*(a • x) 0/2) = a * g := by
    cases d <;> simp [g] <;> ring
  funext i
  simp only [logic, hg]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, relu_mul ha]
  unfold g
  split_ifs <;> ring

private theorem carrier (c : Config) {H V₀ : ℝ} (hH : 1/2 ≤ H)
    (hV : 0 ≤ V₀ ∧ V₀ ≤ 196) (v : Vec 9) (hv : 1/9 ≤ energy v ∧ energy v ≤ 7/9) :
    let t := (gain c.eps : ℝ) * (H / Real.sqrt (V₀ + c.eps))
    1 ≤ scale c.eps t v ∧ scale c.eps t v ≤ 3 := by
  intro t
  have he : (0:ℝ) < c.eps := by exact_mod_cast c.pos
  have hD : 0 < V₀ + c.eps := by linarith [hV.1]
  have hg : (gain c.eps : ℝ) = 32 * (1 + (c.eps:ℝ)) := by norm_num [gain]
  have ht : 0 < t := by
    have hh : 0 < H := by linarith
    dsimp [t]
    rw [hg]
    positivity
  have ht2 : t^2 * (V₀ + c.eps) = (32 * (1 + (c.eps:ℝ)) * H)^2 := by
    dsimp [t]
    rw [hg, ← mul_div_assoc, div_pow, Real.sq_sqrt hD.le, div_mul_cancel₀ _ hD.ne']
  have ht3 : 5 * (c.eps:ℝ) ≤ t^2 := by
    apply le_of_mul_le_mul_right _ hD
    rw [ht2]
    have h₁ : 16*(1+(c.eps:ℝ)) ≤ 32*(1+(c.eps:ℝ))*H := by nlinarith
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    nlinarith [mul_le_mul_of_nonneg_left hV.2 he.le, sq_nonneg ((c.eps:ℝ)-1)]
  have hp : 0 < t^2 * energy v + (c.eps:ℝ) := by
    linarith [mul_nonneg (sq_nonneg t) (energy_nonneg v)]
  have hs := Real.sqrt_pos.mpr hp
  have hsq := Real.sq_sqrt hp.le
  constructor
  · rw [scale, le_div_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left hv.2 (sq_nonneg t)]
  · rw [scale, div_le_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left hv.1 (sq_nonneg t)]

theorem normalized (c : Config) (d : Bool) {z : V} {H : ℝ} {v : Vec 9}
    (hz : ∀ j, |z j| ≤ 7) (hH : 1/2 ≤ H) (hv : 1/9 ≤ energy v ∧ energy v ≤ 7/9)
    (h : logic d (slot z) = H • v) :
    ∃ k : ℝ, 1 ≤ k ∧ k ≤ 3 ∧ localOut c d z = k • pair v := by
  have he : (0:ℝ) < c.eps := by exact_mod_cast c.pos
  let D := Real.sqrt (variance z + c.eps)
  have hd : 0 < D := Real.sqrt_pos.mpr (by linarith [(var_bound hz).1])
  have hs : slot (layerNorm c.eps z) = D⁻¹ • slot z := by
    funext i
    simp only [slot, layerNorm, Pi.smul_apply, smul_eq_mul, D]
    ring
  have hc := carrier c hH (var_bound hz) v hv
  refine ⟨_, hc.1, hc.2, ?_⟩
  have heq : D⁻¹ * H = H / D := by ring
  simp only [localOut, full_residual, hs, homogeneous d _ (inv_nonneg.mpr hd.le), h,
    smul_smul, heq, pair_smul, layerNorm_pair (by decide : 0 < 9)]
  rfl

private theorem clip_mul {H : ℝ} (h : 0 < H) (g : ℝ) :
    relu g - relu (g - H) = H * clip (g / H) := by
  rw [clip, mul_sub, ← relu_mul h.le, ← relu_mul h.le, mul_sub, mul_div_cancel₀ _ h.ne', mul_one]

def gateArg (y : V) (u : ℝ) :=
  (12 * (slot y 5 + u) + 12 * slot y 4 - 33 * slot y 0 / 2) / slot y 0

private theorem first_logic (y : V) (u : ℝ) (h : 0 < slot y 0) :
    logic false (slot (y + pair (inc false u))) =
    slot y 0 • frame (slot y 1 / slot y 0) (slot y 2 / slot y 0) (clip (gateArg y u)) := by
  funext j
  fin_cases j <;> simp +decide [logic, markLane, slot_mix, inc, obsLane, frame,
    gateArg, mul_div_cancel₀ _ h.ne', clip_mul h]

theorem slot_pair (v : Vec 9) (k : ℝ) (i : Fin 9) : slot (k • pair v) i = k * v i := by
  simp [slot]

private theorem second_logic (x b m v k : ℝ) (hk : 0 < k) :
    logic true (slot (k • pair (frame x b m) + pair (inc true v))) =
      k • frame (clip (2*x + v/k)) 0 0 := by
  have he : (2 * (k*x) + v) / k = 2*x + v/k := by field_simp
  funext j
  fin_cases j <;> simp +decide [logic, markLane, slot_mix, inc, obsLane, frame,
    slot_pair, clip_mul hk, he]

private theorem clip_bounds (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 := by
  by_cases h : x ≤ 0
  · rw [clip_of_nonpos h]; norm_num
  by_cases h' : 1 ≤ x
  · rw [clip_of_one_le h']; norm_num
  rw [clip, relu_of_nonneg (by linarith), relu_of_nonpos (by linarith)]
  constructor <;> linarith

private theorem block_one {t : ℕ} (c : Config) (p : Hist t) (y : V)
    (h : 1/2 ≤ slot y 0) (hy : ∀ j, |y j| ≤ 4)
    (hx : |slot y 1 / slot y 0| ≤ 2) (hb : |slot y 2 / slot y 0| ≤ 1)
    (hu : |avg false p y| ≤ 2) :
    ∃ k : ℝ, 1 ≤ k ∧ k ≤ 3 ∧ (step (block c false) p y).1 =
      k • pair (frame (slot y 1 / slot y 0) (slot y 2 / slot y 0)
        (clip (gateArg y (avg false p y)))) := by
  rw [row_eq]
  apply normalized _ _ _ h (frame_energy hx hb ?_) (first_logic _ _ (by linarith))
  · intro j
    refine (abs_add_le _ _).trans ((add_le_add (hy j) ?_).trans
      (show (4:ℝ)+2 ≤ 7 by norm_num))
    cases j <;> simp only [pair_inl, pair_inr, abs_neg, inc] <;> split <;> first | exact hu | norm_num
  · rw [abs_of_nonneg (clip_bounds _).1]
    exact (clip_bounds _).2

private theorem block_two {t : ℕ} (c : Config) (p : Hist t) (x b m k : ℝ)
    (hk : 1 ≤ k) (hk' : k ≤ 3) (hx : |x| ≤ 2) (hb : |b| ≤ 1) (hm : |m| ≤ 1)
    (hv : |avg true p (k • pair (frame x b m))| ≤ 4) :
    ∃ a : ℝ, 1 ≤ a ∧ a ≤ 3 ∧ (step (block c true) p (k • pair (frame x b m))).1 =
      a • pair (frame (clip (2*x + avg true p (k • pair (frame x b m))/k)) 0 0) := by
  rw [row_eq]
  refine normalized _ _ ?_ (by linarith : 1/2 ≤ k)
    (frame_energy ?_ (by norm_num) (by norm_num)) (second_logic _ _ _ _ _ (by linarith))
  · have hk0 : 0 ≤ k := by linarith
    intro j
    rcases j with i|i <;> by_cases hi : i = 6
    all_goals try subst i; simp +decide [frame, inc]; linarith
    all_goals
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pair_inl, pair_inr, inc,
        show obsLane true = 6 from rfl, if_neg hi, neg_zero, add_zero, abs_mul, abs_neg,
        abs_of_nonneg hk0]
      have hf : |frame x b m i| ≤ 2 := by
        unfold frame
        split_ifs <;> norm_num <;> linarith
      exact (mul_le_mul hk' hf (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [abs_of_nonneg (clip_bounds _).1]
    linarith [(clip_bounds (2*x + avg true p (k • pair (frame x b m))/k)).2]

/-! The schedule is indexed by the absolute row. We use a slightly tighter
geometric budget than (L.1) needs, so every finite partial sum telescopes. -/
def bits (a N i : ℕ) := a * (N^8 + i)
def budget (t : ℕ) : ℝ := 1 / (16384 * 2^t)
def spent (t : ℕ) : ℝ := 1/4096 - 4 * budget t

theorem budget_pos (t : ℕ) : 0 < budget t := by unfold budget; positivity
theorem budget_step (t : ℕ) : budget (t+1) = budget t / 2 := by
  unfold budget
  rw [pow_succ]
  ring
theorem budget_time (t : ℕ) : ((t:ℝ)+1) * budget t ≤ 1/16384 := by
  have h : (t:ℝ)+1 ≤ 2^t := by
    induction t with
    | zero => norm_num
    | succ t ih => rw [Nat.cast_succ, pow_succ]; linarith [Nat.cast_nonneg (α := ℝ) t]
  unfold budget
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith
theorem budget_small (t : ℕ) : budget t ≤ 1/16384 := by
  nlinarith [budget_time t, budget_pos t, Nat.cast_nonneg (α := ℝ) t]
theorem spent_step (t : ℕ) : spent (t+1) = spent t + 2 * budget t := by
  unfold spent
  rw [budget_step]
  ring
theorem bits_bound {a : ℕ} (ha : 16 ≤ a) (N t : ℕ) :
    (1:ℝ) / 2 ^ bits a N (t+1) ≤ budget (t+1) := by
  apply one_div_le_one_div_of_le (by positivity : (0:ℝ) < 16384 * 2^(t+1))
  rw [show (16384:ℝ) = 2^14 by norm_num, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold bits
  have h := Nat.mul_le_mul_right (N^8 + (t+1)) ha
  omega

/-- No uniform precision for the past is assumed. Separate perturbations are
allowed even for the unused head and for every key. -/
inductive Port
  | hidden (j : I)
  | key (layer : Bool) (head : Fin 2) (j : Fin 9)
  | value (layer : Bool) (head : Fin 2) (j : Fin 9)

structure Writer where
  store : ℕ → Port → ℕ → ℕ → ℝ → ℝ
  err : ∀ t p a n x, |store t p a n x - x| ≤ rowError a n t

/-- J.1 downward rounding on the same persistent grid as the lower bound. -/
def floorWriter : Writer where
  store t _ a n x := floorRow a n 5 t x
  err t _ a n x := floorRow_error a n 5 t x

structure Model extends Config where
  a : ℕ
  size : 16 ≤ a
  writer : Writer

def N (w : List Bool) := w.length + 2

def store (c : Model) (w : List Bool) (t : ℕ) (p : Port) (x : ℝ) :=
  c.writer.store t p c.a (N w) x

theorem store_error (c : Model) (w : List Bool) (t : ℕ) (p : Port) (x : ℝ) :
    |store c w t p x - x| ≤ budget (t+1) :=
  (c.writer.err _ _ _ _ _).trans (bits_bound c.size _ _)

def writeCache (c : Model) (w : List Bool) {t : ℕ} (d : Bool) (p : Hist t)
    (y : V) : Hist (t+1) := fun a =>
  let kv := bornKV (reader d) y
  appendKV (p a) ⟨fun j => store c w t (.key d a j) (kv.key j),
    fun j => store c w t (.value d a j) (kv.value j)⟩

theorem write_total (c : Model) (w : List Bool) {t : ℕ} (d : Bool) (p : Hist t) (y : V) :
    |total (writeCache c w d p y) - (total p + dot (readRow d) y)| ≤ budget (t+1) := by
  have he : (bornKV (reader d) y).value 0 = dot (readRow d) y := by
    simp [reader, bornKV, qmul, dot]
  unfold total
  rw [Fin.sum_univ_castSucc]
  simp only [writeCache, appendKV_old, appendKV_current, he, add_sub_add_left_eq_sub]
  exact store_error _ _ _ _ _

open scoped Classical

def bos (t : ℕ) : ℝ := if t = 0 then 1 else 0
def symbol (w : List Bool) : ℕ → ℝ
  | 0 => 0
  | j+1 => if w[j]? = some true then 1 else 0
def mark (w : List Bool) (t : ℕ) : ℝ := if t = 1 ∧ FIRST w then 1 else 0

def raw (w : List Bool) (t : ℕ) : V :=
  pair (fun j => if j = 0 then 1 else if j = 2 then bos t else
    if j = 4 then symbol w t else 0)

/-- The same rational embedding table is used at every length.
The zero symbol and EOS have the same vector. -/
def embed (isBos isOne : Bool) : I → ℚ :=
  pairQ (fun j => if j = 0 then 1 else if j = 2 then (if isBos then 1 else 0)
    else if j = 4 then (if isOne then 1 else 0) else 0)

private theorem raw_eq {w : List Bool} {t : ℕ} {b f : Bool}
    (hb : bos t = if b then 1 else 0) (hf : symbol w t = if f then 1 else 0) :
    raw w t = fun j => (embed b f j : ℝ) := by
  funext j
  cases j <;> simp only [raw, embed, pairQ, pair_inl, pair_inr, Sum.elim_inl,
    Sum.elim_inr, Pi.neg_apply, hb, hf] <;> split_ifs <;> norm_num

theorem raw_prompt (w : List Bool) :
    raw w 0 = (fun j => (embed true false j : ℝ)) ∧
    (∀ i : Fin w.length, raw w (i.val+1) = fun j => (embed false (w.get i) j : ℝ)) ∧
    raw w (w.length+1) = fun j => (embed false false j : ℝ) := by
  refine ⟨raw_eq (by simp [bos]) (by simp [symbol]),?_,raw_eq (by simp [bos]) ?_⟩
  · intro i
    apply raw_eq (by simp [bos])
    simp [symbol]
  · simp [symbol]

structure State (t : ℕ) where
  hidden : V
  p : Hist t
  q : Hist t

def input (w : List Bool) {t : ℕ} (s : State t) : V :=
  if t < N w then raw w t else feedback s.hidden

def middle (c : Model) {t : ℕ} (p : Hist t) (y : V) :=
  (step (block c.toConfig false) p y).1

def exactRow (c : Model) {t : ℕ} (p q : Hist t) (y : V) :=
  (step (block c.toConfig true) q (middle c p y)).1

/-- The exact comparison traverses the same two rational blocks, with the
current row included in both reads and no recomputation of the past. -/
theorem pass_eq (c : Model) {t : ℕ} (p q : Hist t) (y : V) :
    (CausalNetwork.pass (network c.toConfig) (n := t) (p,q,PUnit.unit) y).1 =
      exactRow c p q y := rfl

def advance (c : Model) (w : List Bool) {t : ℕ} (s : State t) : State (t+1) :=
  let y := input w s
  ⟨fun j => store c w t (.hidden j) (exactRow c s.p s.q y j),
    writeCache c w false s.p y, writeCache c w true s.q (middle c s.p y)⟩

def run (c : Model) (w : List Bool) : (t : ℕ) → State t
  | 0 => ⟨0, fun _ => Fin.elim0, fun _ => Fin.elim0⟩
  | t+1 => advance c w (run c w t)

theorem empty_start (c : Model) (w : List Bool) :
    CausalNetwork.empty (network c.toConfig) =
      ((run c w 0).p,(run c w 0).q,PUnit.unit) := rfl

def history (s : State t) (d : Bool) : Hist t := if d then s.q else s.p

theorem frozen (c : Model) (w : List Bool) (t k : ℕ) (d : Bool) (a : Fin 2) (j : Fin t) :
    history (run c w (t+k)) d a (j.castAdd k) = history (run c w t) d a j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    cases d <;> exact appendKV_old _ _ (j.castAdd k)

theorem birth (c : Model) (w : List Bool) (t : ℕ) (d : Bool) (a : Fin 2) (j : Fin 9) :
    let s := run c w t
    let y := input w s
    let kv := bornKV (reader d) (if d then middle c s.p y else y)
    let entry := history (run c w (t+1)) d a (Fin.last t)
    |entry.key j - kv.key j| ≤ 1 / (2:ℝ)^bits c.a (N w) (t+1) ∧
    |entry.value j - kv.value j| ≤ 1 / (2:ℝ)^bits c.a (N w) (t+1) := by
  cases d <;> simp only [history, run, advance, writeCache, appendKV_current,
    Bool.false_eq_true, if_false, if_true] <;>
    exact ⟨c.writer.err _ _ _ _ _, c.writer.err _ _ _ _ _⟩

structure Output (t : ℕ) (y : V) (z : ℝ) : Prop where
  lo : 0 ≤ z
  hi : z ≤ 1
  near : ∃ h : ℝ, 1 ≤ h ∧ h ≤ 3 ∧
    ∀ j, |y j - (h • pair (frame z 0 0)) j| ≤ budget t

structure Incoming (w : List Bool) (t : ℕ) (y : V) (z : ℝ) : Prop where
  small : ∀ j, |y j| ≤ 4
  carrier : 1/2 ≤ slot y 0
  ratio : |slot y 1 / slot y 0| ≤ 2
  close : |slot y 1 / slot y 0 - z| ≤ 4 * budget t
  b : |slot y 2 - bos t| ≤ budget t
  bnorm : |slot y 2 / slot y 0| ≤ 1
  bdiff : |slot y 2 / slot y 0 - bos t| ≤ 2 * budget t
  u : |slot y 5| ≤ budget t
  mode : (slot y 0 = 1 ∧ slot y 4 = symbol w t) ∨
    (2 ≤ t ∧ |slot y 4| ≤ budget t)

theorem raw_incoming (w : List Bool) (t : ℕ) : Incoming w t (raw w t) 0 := by
  have h := budget_pos t
  have hb : |bos t| ≤ 1 := by unfold bos; split <;> norm_num
  have hf : |symbol w t| ≤ 1 := by
    cases t with
    | zero => simp [symbol]
    | succ j => rw [symbol]; split <;> norm_num
  have hs (v : Vec 9) (i : Fin 9) : slot (pair v) i = v i := by
    simpa using slot_pair v 1 i
  constructor
  · rintro (j|j) <;> simp only [raw, pair_inl, pair_inr, abs_neg] <;>
      split_ifs <;> norm_num <;> linarith
  all_goals simp +decide [raw, hs, h.le, hb] <;> linarith

private theorem half_error {y : V} {v : Vec 9} {h r : ℝ}
    (hy : ∀ j, |y j - (h • pair v) j| ≤ r) (i : Fin 9) : |slot y i - h*v i| ≤ r := by
  have hp := abs_le.mp (hy (.inl i))
  have hm := abs_le.mp (hy (.inr i))
  simp only [Pi.smul_apply, smul_eq_mul, pair_inl, pair_inr] at hp hm
  rw [slot, abs_le]
  constructor <;> linarith

theorem feedback_incoming {t : ℕ} (w : List Bool) {y : V} {z : ℝ}
    (ht : N w ≤ t) (ho : Output t y z) : Incoming w t y z := by
  obtain ⟨hz,hz',h,h₁,h₃,hy⟩ := ho
  have ht2 : 2 ≤ t := by unfold N at ht; omega
  have hb : bos t = 0 := if_neg (by omega)
  have he := half_error hy
  have H := he 0
  have X := he 1
  have B := he 2
  have F := he 4
  have U := he 5
  simp +decide [frame] at H X B F U
  have hs := budget_small t
  have hp := budget_pos t
  have hH : 1/2 ≤ slot y 0 := by linarith [(abs_le.mp H).1]
  have Hpos : 0 < slot y 0 := by linarith
  have hx : |slot y 1 / slot y 0 - z| ≤ 4 * budget t := by
    rw [div_sub' Hpos.ne', abs_div, abs_of_pos Hpos, div_le_iff₀ Hpos]
    have hh := mul_le_mul_of_nonneg_right (abs_le.mp H).1 hz
    have hh' := mul_le_mul_of_nonneg_right (abs_le.mp H).2 hz
    rw [abs_le]
    constructor <;> nlinarith [(abs_le.mp X).1, (abs_le.mp X).2]
  have hb' : |slot y 2 / slot y 0| ≤ 2 * budget t := by
    rw [abs_div, abs_of_pos Hpos, div_le_iff₀ Hpos]
    nlinarith
  refine ⟨?_,hH,?_,hx,by simpa [hb] using B,by linarith,by simpa [hb] using hb',U,
    Or.inr ⟨ht2,F⟩⟩
  · intro j
    have hj : |(h • pair (frame z 0 0)) j| ≤ 3 := by
      have hh : 0 ≤ h := by linarith
      cases j <;> simp only [Pi.smul_apply, smul_eq_mul, pair_inl, pair_inr,
        abs_mul, abs_neg, abs_of_nonneg hh, frame] <;>
        split_ifs <;> simp [abs_of_nonneg hz] <;> nlinarith
    exact le_trans (abs_le.mpr (by constructor <;>
      linarith [(abs_le.mp (hy j)).1, (abs_le.mp (hy j)).2,
        (abs_le.mp hj).1, (abs_le.mp hj).2])) (le_refl _)
  · rw [abs_le]
    constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]

private theorem read_eq (y : V) :
    dot (readRow false) y = slot y 2 := dot_pick 2 y
private theorem read₂_eq (k x b m : ℝ) :
    dot (readRow true) (k • pair (frame x b m)) = k*m - k*b/8 := by
  have hn (r : I → ℚ) : dot (-r) (k • pair (frame x b m)) =
      -dot r (k • pair (frame x b m)) := by simp [dot, Finset.sum_neg_distrib]
  simp +decide [readRow, dot_add, dot_scale, dot_pick, slot_pair, frame]
  ring

def FirstCache {t : ℕ} (p : Hist t) := |total p - (1 - bos t)| ≤ spent t

theorem first_read {w : List Bool} {t : ℕ} {y : V} {z : ℝ}
    (c : Model) (p : Hist t) (hp : FirstCache p) (hy : Incoming w t y z) :
    |((t:ℝ)+1)*avg false p y - 1| ≤ 1/4096 ∧ FirstCache (writeCache c w false p y) := by
  have ha : |total p + dot (readRow false) y - 1| ≤ spent t + budget t := by
    rw [read_eq]
    unfold FirstCache at hp
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hp).1, (abs_le.mp hp).2,
      (abs_le.mp hy.b).1, (abs_le.mp hy.b).2]
  constructor
  · rw [avg, mul_div_cancel₀ _ (by positivity : (t:ℝ)+1 ≠ 0)]
    exact ha.trans (by unfold spent; linarith [budget_pos t])
  · have e := write_total c w false p y
    unfold FirstCache
    rw [spent_step]
    rw [budget_step] at e
    rw [show bos (t+1) = 0 from if_neg (by omega), sub_zero, abs_le]
    constructor <;> linarith [(abs_le.mp e).1, (abs_le.mp e).2,
      (abs_le.mp ha).1, (abs_le.mp ha).2, budget_pos t]

private theorem average_bound {t : ℕ} {u : ℝ} (hu : |((t:ℝ)+1)*u-1| ≤ 1/4096) :
    0 ≤ u ∧ u ≤ 2 ∧ (2 ≤ t → u ≤ 17/50) := by
  have ht : (0:ℝ) ≤ t := by positivity
  have hh := abs_le.mp hu
  have hp : 0 ≤ u := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (t:ℝ)+1)
    linarith
  refine ⟨hp,by nlinarith,?_⟩
  intro h
  have h' : (2:ℝ) ≤ t := by exact_mod_cast h
  nlinarith

/-- The only live marker is at absolute position two on a positive word.
In particular a one-bit word, the empty word's EOS and feedback use the
same gate. The residual in the observation lane is included. -/
theorem first_marker {w : List Bool} {t : ℕ} {y : V} {z u : ℝ}
    (hy : Incoming w t y z) (hu : |((t:ℝ)+1)*u-1| ≤ 1/4096) :
    clip (gateArg y u) = mark w t := by
  have hs := budget_small t
  have hb := abs_le.mp hy.u
  have hc := hy.carrier
  have hpos : 0 < slot y 0 := by linarith
  have hau := average_bound hu
  have huu := abs_le.mp hu
  unfold gateArg
  rcases hy.mode with ⟨h₀,h₄⟩ | ⟨ht,h₄⟩
  · rw [h₀,h₄,div_one]
    rcases t with _|(_|j)
    · simp only [Nat.cast_zero] at huu
      simp [mark, symbol]
      apply clip_of_nonpos
      linarith
    · norm_num at huu
      have hw : w[0]? = w.head? := by cases w <;> rfl
      by_cases hp : FIRST w
      · simp [mark, symbol, hw, hp, show w.head? = some true from hp]
        apply clip_of_one_le
        linarith
      · simp [mark, symbol, hw, hp, show w.head? ≠ some true from hp]
        apply clip_of_nonpos
        linarith
    · have ha := hau.2.2 (by omega)
      rw [show mark w (j+2) = 0 from if_neg (by omega), symbol]
      apply clip_of_nonpos
      split <;> linarith
  · have ha := hau.2.2 ht
    rw [show mark w t = 0 from if_neg (by omega)]
    apply clip_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp h₄).2]) hpos.le

/-- The ideal cumulative mass is an interval, since the first two carriers
are independently normalized. No knowledge of either carrier is supplied. -/
def target (w : List Bool) (t : ℕ) (s : ℝ) : Prop :=
  if t = 0 then s = 0 else
  if 2 ≤ t ∧ FIRST w then 5/8 ≤ s ∧ s ≤ 23/8 else -3/8 ≤ s ∧ s ≤ -1/8

def SecondCache (w : List Bool) {t : ℕ} (q : Hist t) :=
  ∃ s, target w t s ∧ |total q - s| ≤ spent t

private theorem target_add {w : List Bool} {t : ℕ} {s k : ℝ}
    (hs : target w t s) (hk : 1 ≤ k) (hk' : k ≤ 3) :
    target w (t+1) (s + (k*mark w t - k*bos t/8)) := by
  rcases t with _|(_|j)
  · simp [target] at hs
    norm_num [target, mark, bos, hs]
    constructor <;> linarith
  · norm_num [target] at hs
    by_cases hp : FIRST w <;> norm_num [target, mark, bos, hp] <;> constructor <;> linarith
  · have h : 2 ≤ j.succ.succ := by omega
    have h' : 2 ≤ j.succ.succ+1 := by omega
    simp [target, mark, bos, h, h'] at hs ⊢
    exact hs

private theorem bound_read {w : List Bool} {t : ℕ} {s v : ℝ}
    (hs : target w (t+1) s) (hv : |((t:ℝ)+1)*v - s| ≤ 1/4096) : |v| ≤ 4 := by
  have hh : -3 ≤ s ∧ s ≤ 3 := by
    unfold target at hs
    rw [if_neg (Nat.succ_ne_zero t)] at hs
    split at hs <;> constructor <;> linarith only [hs.1,hs.2]
  have ht : (0:ℝ) ≤ t := by positivity
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (by positivity : 0 < (t:ℝ)+1) <;>
    linarith only [ht, hh.1, hh.2, (abs_le.mp hv).1, (abs_le.mp hv).2]

/-- Inclusive physical read: the old values retain all their original
errors, while the last contribution uses the exact projection at this row. -/
theorem signed_read {w : List Bool} {t : ℕ} {y : V} {z k : ℝ}
    (c : Model) (q : Hist t) (hq : SecondCache w q) (hy : Incoming w t y z)
    (hk : 1 ≤ k) (hk' : k ≤ 3) :
    let a := k • pair (frame (slot y 1 / slot y 0) (slot y 2 / slot y 0) (mark w t))
    let v := avg true q a
    |v| ≤ 4 ∧ SecondCache w (writeCache c w true q a) ∧
    (N w ≤ t+1 → (FIRST w → 1/2 ≤ ((t:ℝ)+1)*v) ∧
      (¬FIRST w → ((t:ℝ)+1)*v ≤ -1/16)) := by
  intro a v
  obtain ⟨s,hs,he⟩ := hq
  let s' := s + (k*mark w t - k*bos t/8)
  have hs' : target w (t+1) s' := target_add hs hk hk'
  have hnear : |total q + dot (readRow true) a - s'| ≤ spent t + budget t := by
    unfold a s'
    rw [read₂_eq, abs_le]
    have hd := abs_le.mp hy.bdiff
    have hb₁ := mul_le_mul_of_nonneg_left hd.1 (by linarith : 0 ≤ k)
    have hb₂ := mul_le_mul_of_nonneg_left hd.2 (by linarith : 0 ≤ k)
    have hb₃ := mul_le_mul_of_nonneg_right hk' (budget_pos t).le
    constructor <;> linarith [(abs_le.mp he).1, (abs_le.mp he).2, budget_pos t]
  have hval : |((t:ℝ)+1)*v - s'| ≤ 1/4096 := by
    unfold v avg
    rw [mul_div_cancel₀ _ (by positivity : (t:ℝ)+1 ≠ 0)]
    exact hnear.trans (by unfold spent; linarith [budget_pos t])
  have hv := abs_le.mp hval
  refine ⟨?_,⟨s',hs',?_⟩,?_⟩
  · exact bound_read hs' hval
  · have hw := write_total c w true q a
    rw [budget_step] at hw
    rw [spent_step, abs_le]
    constructor <;> linarith [(abs_le.mp hw).1, (abs_le.mp hw).2,
      (abs_le.mp hnear).1, (abs_le.mp hnear).2, budget_pos t]
  · intro ht
    have ht' : 2 ≤ t+1 := by unfold N at ht; omega
    constructor <;> intro hp <;> simp [target, ht', hp] at hs' <;> linarith

private theorem clip_above {a b : ℝ} (h : b ≤ a) : min 1 b ≤ clip a := by
  by_cases ha : 1 ≤ a
  · rw [clip_of_one_le ha]; exact min_le_left _ _
  apply (min_le_right _ _).trans
  rw [clip, relu_of_nonpos (by linarith : a-1 ≤ 0), sub_zero]
  exact h.trans (le_max_left _ _)

/-- One step of local exact amplification relative to the preceding local
ratio, with the full stored feedback error. The same bound starts at EOS
with z = 0. -/
theorem feedback_step {t : ℕ} {x z k v : ℝ} (hx : |x - z| ≤ 4 * budget t)
    (hk : 1 ≤ k) (hk' : k ≤ 3) :
    (1/2 ≤ ((t:ℝ)+1)*v →
      min 1 (2*z + 1/(8*((t:ℝ)+1))) ≤ clip (2*x + v/k)) ∧
    (((t:ℝ)+1)*v ≤ -1/16 → z = 0 → clip (2*x + v/k) = 0) := by
  have ht : 0 < (t:ℝ)+1 := by positivity
  have kp : 0 < k := by linarith
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ht.le
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 ht.le
  have he := budget_time t
  constructor
  · intro hp
    apply clip_above
    have hv : 1/6 ≤ ((t:ℝ)+1)*(v/k) := by
      rw [← mul_div_assoc, le_div_iff₀ kp]
      linarith
    apply le_of_mul_le_mul_left _ ht
    rw [mul_add, show ((t:ℝ)+1) * (1/(8*((t:ℝ)+1))) = 1/8 by field_simp]
    linarith
  · intro hn hz
    apply clip_of_nonpos
    have hv : ((t:ℝ)+1)*(v/k) ≤ -1/48 := by
      rw [← mul_div_assoc, div_le_iff₀ kp]
      linarith
    apply le_of_mul_le_mul_left _ ht
    rw [hz] at hu
    linarith

structure AdvanceSpec (w : List Bool) (t : ℕ) (z r : ℝ) : Prop where
  pos : FIRST w → min 1 (2*z + 1/(8*((t:ℝ)+1))) ≤ r
  neg : ¬ FIRST w → z = 0 → r = 0

theorem advance_spec (c : Model) (w : List Bool) {t : ℕ} (s : State t) {z : ℝ}
    (hp : FirstCache s.p) (hq : SecondCache w s.q) (hy : Incoming w t (input w s) z) :
    FirstCache (advance c w s).p ∧ SecondCache w (advance c w s).q ∧
    ∃ r, Output (t+1) (advance c w s).hidden r ∧ (N w ≤ t+1 → AdvanceSpec w t z r) := by
  let y := input w s
  let x := slot y 1 / slot y 0
  let b := slot y 2 / slot y 0
  let m := mark w t
  have hm : |m| ≤ 1 := by unfold m mark; split <;> norm_num
  obtain ⟨hu,hp'⟩ := first_read c s.p hp hy
  have hmark := first_marker hy hu
  have ha := average_bound hu
  obtain ⟨k,hk,hk',hmid⟩ := block_one c.toConfig s.p y hy.carrier hy.small
    hy.ratio hy.bnorm (by rw [abs_of_nonneg ha.1]; exact ha.2.1)
  change middle c s.p y = k • pair (frame x b (clip (gateArg (input w s)
    (avg false s.p (input w s))))) at hmid
  rw [hmark] at hmid
  let a := k • pair (frame x b m)
  let v := avg true s.q a
  obtain ⟨hv,hq',hs⟩ := signed_read c s.q hq hy hk hk'
  obtain ⟨h,hh,hh',hout⟩ := block_two c.toConfig s.q x b m k hk hk' hy.ratio hy.bnorm hm hv
  let r := clip (2*x+v/k)
  have ho : exactRow c s.p s.q y = h • pair (frame r 0 0) := by
    unfold exactRow
    rw [hmid]
    exact hout
  refine ⟨hp',?_,r,⟨(clip_bounds _).1,(clip_bounds _).2,h,hh,hh',?_⟩,?_⟩
  · change SecondCache w (writeCache c w true s.q (middle c s.p y))
    rw [hmid]
    exact hq'
  · intro j
    rw [← ho]
    exact store_error _ _ _ _ _
  · intro ht
    have hf := feedback_step (x := x) (z := z) (v := v) (k := k) hy.close hk hk'
    exact ⟨fun hw => hf.1 ((hs ht).1 hw), fun hw => hf.2 ((hs ht).2 hw)⟩

theorem run_spec (c : Model) (w : List Bool) (t : ℕ) :
    FirstCache (run c w t).p ∧ SecondCache w (run c w t).q ∧
    (0 < t → ∃ z, Output t (run c w t).hidden z) := by
  induction t with
  | zero =>
    refine ⟨?_,⟨0,?_,?_⟩,by omega⟩ <;> norm_num [FirstCache, total, run, bos, target, spent, budget]
  | succ t ih =>
    obtain ⟨hp,hq,ho⟩ := ih
    have hin : ∃ z, Incoming w t (input w (run c w t)) z := by
      unfold input
      split
      · exact ⟨0,raw_incoming w t⟩
      · rename_i h
        obtain ⟨z,hz⟩ := ho (by unfold N at h; omega)
        exact ⟨z,feedback_incoming w (le_of_not_gt h) hz⟩
    obtain ⟨z,hz⟩ := hin
    obtain ⟨ha,hb,r,hr,_⟩ := advance_spec c w _ hp hq hz
    exact ⟨ha,hb,fun _ => ⟨r,hr⟩⟩

private theorem eos (c : Model) (w : List Bool) :
    ∃ r, Output (N w) (run c w (N w)).hidden r ∧ AdvanceSpec w (w.length+1) 0 r := by
  let t := w.length+1
  have hi : input w (run c w t) = raw w t := if_pos (by unfold N t; omega)
  have hin : Incoming w t (input w (run c w t)) 0 := by rw [hi]; exact raw_incoming w t
  obtain ⟨hp,hq,_⟩ := run_spec c w t
  obtain ⟨_,_,r,hr,hs⟩ := advance_spec c w _ hp hq hin
  exact ⟨r,hr,hs (le_refl _)⟩

private theorem next_output (c : Model) (w : List Bool) {t : ℕ} {z : ℝ}
    (ht : N w ≤ t) (ho : Output t (run c w t).hidden z) :
    ∃ r, Output (t+1) (run c w (t+1)).hidden r ∧ AdvanceSpec w t z r := by
  have hin : Incoming w t (input w (run c w t)) z := by
    rw [input, if_neg (not_lt.mpr ht)]
    exact feedback_incoming w ht ho
  obtain ⟨hp,hq,_⟩ := run_spec c w t
  obtain ⟨_,_,r,hr,hs⟩ := advance_spec c w _ hp hq hin
  exact ⟨r,hr,hs (by omega)⟩

/-- Uniform in the observation window, including all negative feedback
steps even when the run has no deadline. -/
theorem amplification (c : Model) (w : List Bool) (s : ℕ) :
    ∃ z, Output (N w+s) (run c w (N w+s)).hidden z ∧
      (FIRST w → min 1 ((2:ℝ)^s / (8*(N w:ℝ))) ≤ z) ∧ (¬ FIRST w → z = 0) := by
  induction s with
  | zero =>
    obtain ⟨z,ho,hs⟩ := eos c w
    refine ⟨z,ho,fun hw => ?_, fun hw => hs.neg hw rfl⟩
    have hn : (N w:ℝ) = ((w.length+1:ℕ):ℝ)+1 := Nat.cast_succ _
    simpa only [pow_zero, hn, mul_zero, zero_add] using hs.pos hw
  | succ s ih =>
    obtain ⟨z,ho,hp,hn⟩ := ih
    obtain ⟨r,hr,hstep⟩ := next_output c w (Nat.le_add_right _ s) ho
    refine ⟨r,hr,fun hw => ?_, fun hw => hstep.neg hw (hn hw)⟩
    apply le_trans _ (hstep.pos hw)
    have hb := hp hw
    have hδ : 0 ≤ 1 / (8*(((N w+s:ℕ):ℝ)+1)) := by positivity
    rw [pow_succ]
    apply le_min (min_le_left _ _)
    rw [min_le_iff] at hb
    rcases hb with h|h
    · linarith [min_le_left (1:ℝ) ((2:ℝ)^s*2 / (8*(N w:ℝ)))]
    · apply le_trans (min_le_right _ _)
      rw [mul_comm, mul_div_assoc]
      linarith

/-- The observation is a stored physical coordinate, not a decoded ratio. -/
def readout (c : Model) : Readout := fun w s =>
  (run c w (N w+s)).hidden (.inl 1)

def bound (n : ℕ) := Nat.clog 2 (8*(n+2))

theorem positive (c : Model) (w : List Bool) (hw : FIRST w) (s : ℕ)
    (hs : bound w.length ≤ s) : 1/2 ≤ readout c w s := by
  have hpow : 8*N w ≤ 2^s := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hs
  have hr : 8*(N w:ℝ) ≤ 2^s := by exact_mod_cast hpow
  have hN : (0:ℝ) < (N w:ℝ) := by unfold N; positivity
  have h₁ := (le_div_iff₀ (by positivity : (0:ℝ) < 8*(N w:ℝ))).mpr (by simpa using hr :
    1 * (8*(N w:ℝ)) ≤ 2^s)
  obtain ⟨z,⟨_,hz,h,hlo,_,he⟩,hp,_⟩ := amplification c w s
  have ho := hp hw
  rw [min_eq_left h₁] at ho
  have hz' : z = 1 := le_antisymm hz ho
  have he' := he (.inl 1)
  simp +decide [frame,hz'] at he'
  unfold readout
  linarith only [hlo, (abs_le.mp he').1, budget_small (N w+s)]

theorem negative (c : Model) (w : List Bool) (hw : ¬ FIRST w) (s : ℕ) :
    readout c w s ≤ 1/4 := by
  obtain ⟨z,⟨_,_,h,_,_,he⟩,_,hn⟩ := amplification c w s
  have he' := he (.inl 1)
  simp +decide [frame,hn hw] at he'
  unfold readout
  linarith only [(abs_le.mp he').2, budget_small (N w+s)]

theorem deadline (n : ℕ) : bound n ≤ n + 4 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ + 4 = n+4+1 by omega, pow_succ]
    omega

theorem recognizes (c : Model) {D : Option (ℕ → ℕ)}
    (hd : ∀ n, Observed D n (bound n)) :
    RecognizesFIRST (readout c) D (1/4) (1/2) :=
  ⟨by norm_num, fun w hw => ⟨_,hd _,positive c w hw _ (le_refl _)⟩,
    fun w hw s _ => negative c w hw s⟩

theorem first_log (c : Model) :
    RecognizesFIRST (readout c) none (1/4) (1/2) ∧
    RecognizesFIRST (readout c) (some (fun n => n+4)) (1/4) (1/2) ∧
    ∀ w, FIRST w → ∃ s, s ≤ Nat.clog 2 (8*N w) ∧ FirstHit (readout c) none (1/2) w s := by
  refine ⟨recognizes c (fun _ => trivial), recognizes c deadline, ?_⟩
  intro w hw
  have hd : RecognizesFIRST (readout c) (some bound) (1/4) (1/2) :=
    recognizes c (fun _ => le_refl _)
  obtain ⟨s,hs,hv,hprev⟩ := hd.firstHit w hw
  exact ⟨s,hs,trivial,hv,hprev⟩

/-! Interface for a row evaluator such as H.1. It may correlate the errors
of different coordinates, layers and times and do additional rounding
internally. Only local comparison of new writes and exact retention are used.
The error sequence is a proof device, never a feature of the network. -/

def localPass (c : Config) (w : List Bool) {t : ℕ} (s : State t) : State (t+1) :=
  let a := CausalNetwork.pass (network c) (n := t) (s.p,s.q,PUnit.unit) (input w s)
  ⟨a.1,a.2.1,a.2.2.1⟩

def current {t : ℕ} (s : State (t+1)) : Port → ℝ
  | .hidden j => s.hidden j
  | .key d u j => (history s d u (Fin.last t)).key j
  | .value d u j => (history s d u (Fin.last t)).value j

theorem advance_current (c : Model) (w : List Bool) {t : ℕ} (s : State t) (p : Port) :
    current (advance c w s) p = store c w t p (current (localPass c.toConfig w s) p) := by
  cases p with
  | hidden j => rfl
  | key d u j | value d u j =>
    cases d <;> simp only [current, history, Bool.false_eq_true, if_false, if_true,
      advance, writeCache, appendKV_current, localPass, network, CausalNetwork.pass,
      step, write, middle] <;> rfl

theorem advance_old (c : Model) (w : List Bool) {t : ℕ} (s : State t)
    (d : Bool) (u : Fin 2) (j : Fin t) :
    history (advance c w s) d u j.castSucc = history s d u j := by
  cases d <;> exact appendKV_old _ _ j

private theorem record_ext {t : ℕ} (a b : State (t+1))
    (old : ∀ d u (j : Fin t), history a d u j.castSucc = history b d u j.castSucc)
    (now : ∀ p, current a p = current b p) : a = b := by
  have hh : a.hidden = b.hidden := funext (fun j => now (.hidden j))
  have hk (d : Bool) : history a d = history b d := by
    funext u j
    refine Fin.lastCases ?_ (old d u) j
    have hkey : (history a d u (Fin.last t)).key = (history b d u (Fin.last t)).key :=
      funext (fun j => now (.key d u j))
    have hvalue : (history a d u (Fin.last t)).value = (history b d u (Fin.last t)).value :=
      funext (fun j => now (.value d u j))
    exact congrArg₂ KV.mk hkey hvalue
  have hp : a.p = b.p := hk false
  have hq : a.q = b.q := hk true
  cases a; cases b
  congr

abbrev Trace := List Bool → (t : ℕ) → State t

structure LocalComparison (c : Config) (a : ℕ) (R : Trace) : Prop where
  initial : ∀ w, (R w 0).hidden = 0
  retained : ∀ w t d u (j : Fin t), history (R w (t+1)) d u j.castSucc =
    history (R w t) d u j
  error : ∀ w t p, |current (R w (t+1)) p - current (localPass c w (R w t)) p| ≤
    1 / (2:ℝ)^bits a (N w) (t+1)

theorem run_comparison (c : Model) : LocalComparison c.toConfig c.a (run c) := by
  refine ⟨fun _ => rfl,fun w t => advance_old c w (run c w t),?_⟩
  intro w t p
  rw [run, advance_current]
  exact c.writer.err _ _ _ _ _

/-- Replay with the same network and the local error of each new coordinate.
This equality is for the entire stored record, not just the readout. -/
theorem replay {c : Config} {a : ℕ} {R : Trace} (ha : 16 ≤ a)
    (h : LocalComparison c a R) (w : List Bool) :
    ∃ W : Writer, ∀ t, run ⟨c,a,ha,W⟩ w t = R w t := by
  let residual (t : ℕ) (p : Port) :=
    current (R w (t+1)) p - current (localPass c w (R w t)) p
  let W : Writer := {
    store := fun t p b n x =>
      if b = a ∧ n = N w then x + residual t p else x
    err := by
      intro t p b n x
      split
      · rename_i h'
        rw [add_sub_cancel_left,h'.1,h'.2]
        exact h.error _ _ _
      · rw [sub_self,abs_zero]
        unfold rowError
        positivity }
  let M : Model := ⟨c,a,ha,W⟩
  refine ⟨W,?_⟩
  intro t
  induction t with
  | zero =>
    have hp : (R w 0).p = fun _ => Fin.elim0 := by funext u j; exact Fin.elim0 j
    have hq : (R w 0).q = fun _ => Fin.elim0 := by funext u j; exact Fin.elim0 j
    change State.mk 0 (fun _ => Fin.elim0) (fun _ => Fin.elim0) = R w 0
    rw [← h.initial w]
    exact congrArg₂ (State.mk (R w 0).hidden) hp.symm hq.symm
  | succ t ih =>
    change advance M w (run M w t) = R w (t+1)
    change run M w t = _ at ih
    rw [ih]
    apply record_ext
    · intro d u j
      rw [advance_old, h.retained]
    · intro p
      rw [advance_current]
      change (if a = a ∧ N w = N w then
          current (localPass c w (R w t)) p + residual t p
        else current (localPass c w (R w t)) p) = _
      rw [if_pos ⟨rfl,rfl⟩]
      unfold residual
      ring

def traceReadout (R : Trace) : Readout := fun w s => (R w (N w+s)).hidden (.inl 1)

theorem first_log_local {c : Config} {a : ℕ} {R : Trace} (ha : 16 ≤ a)
    (h : LocalComparison c a R) :
    RecognizesFIRST (traceReadout R) none (1/4) (1/2) ∧
    RecognizesFIRST (traceReadout R) (some (fun n => n+4)) (1/4) (1/2) ∧
    ∀ w, FIRST w → ∃ s, s ≤ Nat.clog 2 (8*N w) ∧
      FirstHit (traceReadout R) none (1/2) w s := by
  have hp (w : List Bool) (hw : FIRST w) :
      1/2 ≤ traceReadout R w (bound w.length) := by
    obtain ⟨W,hW⟩ := replay ha h w
    unfold traceReadout
    rw [← hW]
    exact positive ⟨c,a,ha,W⟩ w hw _ (le_refl _)
  have hn (w : List Bool) (hw : ¬ FIRST w) (s : ℕ) : traceReadout R w s ≤ 1/4 := by
    obtain ⟨W,hW⟩ := replay ha h w
    unfold traceReadout
    rw [← hW]
    exact negative ⟨c,a,ha,W⟩ w hw s
  have hd {D : Option (ℕ → ℕ)} (ok : ∀ n, Observed D n (bound n)) :
      RecognizesFIRST (traceReadout R) D (1/4) (1/2) :=
    ⟨by norm_num,fun w hw => ⟨_,ok _,hp w hw⟩,fun w hw s _ => hn w hw s⟩
  refine ⟨hd (fun _ => trivial),hd deadline,?_⟩
  intro w hw
  obtain ⟨s,hs,hv,hprev⟩ := (hd (D := some bound) (fun _ => le_refl _)).firstHit w hw
  exact ⟨s,hs,trivial,hv,hprev⟩

/-- Concrete witness for the local write contract. We floor the local exact
coordinates with five guard bits. This is a mathematical rounding map,
not a bit-cost implementation of the elementary functions of Appendix J. -/
def fixed (c : Config) : Model := ⟨c,16,by decide,floorWriter⟩

theorem fixed_write (c : Config) (w : List Bool) (t : ℕ) (p : Port) :
    current (run (fixed c) w (t+1)) p =
      floorRow 16 (N w) 5 t (current (localPass c w (run (fixed c) w t)) p) :=
  advance_current (fixed c) w (run (fixed c) w t) p

theorem fixed_grid (c : Config) (w : List Bool) (t : ℕ) (p : Port) :
    ∃ m : ℤ, current (run (fixed c) w (t+1)) p =
      (m:ℝ) / 2^(bits 16 (N w) (t+1)+5) := by
  rw [run, advance_current]
  exact ⟨_,rfl⟩

theorem fixed_first (eps : ℚ) (he : 0 < eps) :
    let c : Config := ⟨eps,he⟩
    let M := fixed c
    (network c).length = 2 ∧ LocalComparison c 16 (run M) ∧
    RecognizesFIRST (readout M) none (1/4) (1/2) ∧
    RecognizesFIRST (readout M) (some (fun n => n+4)) (1/4) (1/2) ∧
    ∀ w, FIRST w → ∃ s, s ≤ Nat.clog 2 (8*N w) ∧ FirstHit (readout M) none (1/2) w s := by
  intro c M
  exact ⟨rfl,run_comparison M,first_log M⟩

/-! J.5 interface. Transport only indices, keeping both heads, all full
residual coordinates, all biases and every matrix entry of the L.2 network. -/

def asHead (d : Bool) : AffineHead I 9 :=
  let h := reader d
  ⟨h.width_pos,h.WQ,h.WK,h.WV,h.bQ,h.bK,h.bV⟩

def units38 : Fin 38 ≃ Hidden 9 20 :=
  Fintype.equivOfCardEq (by simp [Hidden, Fintype.card_sum])

def asLayer (c : Config) (d : Bool) : Layer I :=
  let b := block c d
  { H := 2, width := fun _ => 9, heads := fun _ => asHead d
    eps := c.eps, eps_pos := c.pos, r := 38
    WO := fun i j => b.WO i (j.1,j.2), bO := b.bO
    W1 := fun j => b.W1 (units38 j), b1 := fun j => b.b1 (units38 j)
    W2 := fun i j => b.W2 i (units38 j), b2 := b.b2 }

def layers (c : Config) := [asLayer c false,asLayer c true]

theorem layer_ff (c : Config) (d : Bool) (x : V) :
    (asLayer c d).feedForward x = feedForward (block c d) x := by
  funext i
  let b := block c d
  exact congrArg (fun t => t + (b.b2 i : ℝ)) (Equiv.sum_comp units38
    (fun j => (b.W2 i j : ℝ) * relu (qmul b.W1 x j + (b.b1 j : ℝ))))

theorem layer_mix (c : Config) (d : Bool) (v : Fin 2 → Vec 9) :
    (asLayer c d).mix v = mix (block c d) v := by
  funext i
  simp only [Layer.mix, mix, qmul, Pi.add_apply, asLayer]
  apply congrArg (fun z : ℝ => z + ((block c d).bO i : ℝ))
  exact (Fintype.sum_sigma' (fun h : Fin 2 => fun j : Fin 9 =>
    ((block c d).WO i (h,j) : ℝ) * v h j)).trans
    (Fintype.sum_prod_type (fun hj : Fin 2 × Fin 9 =>
      ((block c d).WO i hj : ℝ) * v hj.1 hj.2)).symm

def tokens : Tokens I where
  bos j := embed true false j
  bit b j := embed false b j
  eos j := embed false false j

theorem prompt_eq (w : List Bool) (i : ℕ) : tokens.prompt w i = raw w i := by
  cases i with
  | zero => exact (raw_prompt w).1.symm
  | succ j =>
    rw [Tokens.prompt]
    cases hw : w[j]? with
    | none => exact (raw_eq (b := false) (f := false) (by simp [bos]) (by simp [symbol,hw])).symm
    | some b => exact (raw_eq (b := false) (f := b) (by simp [bos]) (by simp [symbol,hw])).symm

variable {a : ℕ}

def saved (ops : Arithmetic I a) (n : ℕ) (d : Bool) (x : ℕ → V) (t : ℕ) : Hist t :=
  fun _ j => gridKV ops n (asHead d) x j.val

def headsAt (ops : Arithmetic I a) (n l t : ℕ) (c : Config) (d : Bool) (x : ℕ → V) :
    Fin 2 → Vec 9 := fun u => (evalHead ops n l (asLayer c d) u x).output t

def referenceHeads (p : Hist t) (d : Bool) (y : V) :=
  fun u => attention (reader d) (p u) y

theorem finish_exact (c : Config) (d : Bool) (y : V) (v : Fin 2 → Vec 9)
    (η : ℝ) (hη : 0 ≤ η) :
    Nonempty (RoundedFinish (asLayer c d) y v (finish (block c d) y v) η) := by
  refine ⟨⟨layerNorm c.eps (y + mix (block c d) v),?_,?_⟩⟩
  · intro i
    rw [layer_mix]
    exact (show |(layerNorm c.eps (y + mix (block c d) v)) i -
      (layerNorm c.eps (y + mix (block c d) v)) i| ≤ η by simpa)
  · intro i
    rw [layer_ff]
    unfold finish
    rw [show (asLayer c d).eps = c.eps by rfl, show (block c d).eps = c.eps by rfl, sub_self, abs_zero]
    exact hη

/-- A precision bound per primitive, always relative to its own
operands. In particular there is no output or hidden error field. -/
structure Accuracy (ops : Arithmetic I a) (n t : ℕ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  floor : ∀ x, |floorRow a n ops.guard t x - x| ≤ η / 2
  head : ∀ l (B : Layer I) (u : Fin B.H) q h,
    Near (ops.read n l t B u q h).val (cacheRead q h) η
  norm : ∀ l (B : Layer I) b x,
    Near (ops.normalize n l t B b x).val (layerNorm B.eps x) (η / 2)

theorem basic_accuracy (ops : Arithmetic I a) (n t : ℕ) :
    Accuracy ops n t (rowError a n t) :=
  ⟨by unfold rowError; positivity, floorRow_half a n _ t ops.guard_pos,
   fun l B u q h => (ops.read n l t B u q h).property,
   fun l B b x => (ops.normalize n l t B b x).property⟩

theorem finish_numeric (ops : Arithmetic I a) (n l t : ℕ) (c : Config)
    (d last : Bool) (x : ℕ → V) {η : ℝ} (ha : Accuracy ops n t η) :
    Nonempty (RoundedFinish (asLayer c d) (x t) (headsAt ops n l t c d x)
      (evalLayer ops n l (asLayer c d) last x t) η) := by
  let B := asLayer c d
  let m := ops.normalize n l t B false (x t + B.mix (headsAt ops n l t c d x))
  let y := ops.normalize n l t B true (m.val + B.feedForward m.val)
  have hh : η / 2 ≤ η := half_le_self ha.nonneg
  have hm := ha.norm l B false (x t + B.mix (headsAt ops n l t c d x))
  have hout := ha.norm l B true (m.val + B.feedForward m.val)
  refine ⟨⟨m.val,fun i => (hm i).trans hh,?_⟩⟩
  intro i
  cases last with
  | false => exact (hout i).trans hh
  | true =>
    exact (abs_sub_le _ (y.val i) _).trans ((add_le_add
      (ha.floor (y.val i)) (hout i)).trans
        (le_of_eq (add_halves _)))

private theorem same_scores {t : ℕ} (p q : Cache (t+1) 9) {E : ℝ}
    (h : ∀ j k, |(p j).value k - (q j).value k| ≤ E) (k : Fin 9) :
    |cacheRead 0 p k - cacheRead 0 q k| ≤ E := by
  let s : Fin (t+1) → ℝ := fun _ => 0
  have hz (v : Vec 9) : score 0 v = 0 := by simp [score]
  simp only [cacheRead,hz,← Finset.sum_sub_distrib,← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j, softmax s j * E := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_pos (softmax_pos s j)]
      exact mul_le_mul_of_nonneg_left (h j k) (softmax_pos _ _).le
    _ = E := by rw [← Finset.sum_mul, softmax_sum, one_mul]

def BirthNear (p q : KV 9) (D : ℝ) := Near p.key q.key D ∧ Near p.value q.value D

private theorem heads_near (ops : Arithmetic I a) (n l t : ℕ) (c : Config)
    (d : Bool) (x : ℕ → V) (y : V) {D : ℝ} (hD : 0 ≤ D)
    (hkv : BirthNear (gridKV ops n (asHead d) x t) (bornKV (reader d) y) D)
    {η : ℝ} (ha : Accuracy ops n t η) :
    ∀ u k, |headsAt ops n l t c d x u k -
      referenceHeads (saved ops n d x t) d y u k| ≤ η + D := by
  intro u k
  have h := ha.head l (asLayer c d) u (headQuery (asHead d) (x t))
    (historyAt (gridKV ops n (asHead d) x) t)
  refine (abs_sub_le _ _ _).trans (add_le_add (h k) ?_)
  have hz : headQuery (asHead d) (x t) = 0 := by
    funext j
    simp [headQuery,asHead,reader,qmul]
  have hy : query (reader d) y = 0 := by
    funext j
    simp [query,reader,qmul]
  change |cacheRead (headQuery (asHead d) (x t)) (historyAt (gridKV ops n (asHead d) x) t) k -
    cacheRead (query (reader d) y) (appendKV ((saved ops n d x t) u)
      (bornKV (reader d) y)) k| ≤ D
  rw [hz,hy,gridKV_append]
  apply same_scores
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [appendKV_current,appendKV_current]
    exact hkv.2
  · rw [appendKV_old,appendKV_old]
    intro m
    simp only [saved,sub_self,abs_zero,hD]

private theorem birth_estimate (d : Bool) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a : ℕ} (ops : Arithmetic I a) (n t : ℕ)
      (x : ℕ → V) (y : V) (E : ℝ) {η : ℝ}, Accuracy ops n t η → η ≤ E → Near (x t) y E →
      BirthNear (gridKV ops n (asHead d) x t) (bornKV (reader d) y) (K*E) := by
  obtain ⟨L,hL,hval⟩ := qmul_estimate (reader d).WV
  refine ⟨1+L,by linarith,?_⟩
  intro a ops n t x y E η ha he hx
  have hE : 0 ≤ E := ha.nonneg.trans he
  have hf (z : ℝ) := (ha.floor z).trans (half_le_self ha.nonneg)
  have hkey (v : V) (k : Fin 9) : (bornKV (reader d) v).key k = 0 := by
    simp [bornKV,reader,qmul]
  constructor
  · intro k
    change |floorRow a n ops.guard t ((bornKV (reader d) (x t)).key k) -
      (bornKV (reader d) y).key k| ≤ _
    rw [hkey,hkey,add_mul,one_mul]
    exact (hf _).trans
      (he.trans (le_add_of_nonneg_right (mul_nonneg (by linarith) hE)))
  · intro k
    rw [add_mul,one_mul]
    refine (abs_sub_le _ ((bornKV (reader d) (x t)).value k) _).trans
      (add_le_add ((hf _).trans he) ?_)
    simp only [bornKV,Pi.add_apply,add_sub_add_right_eq_sub]
    exact hval _ _ E hE hx k

/-- Comparison for one layer on *its own* old cache. An incoming discrepancy
costs one fixed factor, independent of the row and the cached values. -/
theorem layer_estimate (c : Config) (d : Bool) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a : ℕ} (ops : Arithmetic I a) (n l t : ℕ) (last : Bool)
        (x : ℕ → V) (y : V) (E : ℝ) {η : ℝ}, Accuracy ops n t η → η ≤ E → Near (x t) y E →
      BirthNear (gridKV ops n (asHead d) x t) (bornKV (reader d) y) (K*E) ∧
      Near (evalLayer ops n l (asLayer c d) last x t)
        (step (block c d) (saved ops n d x t) y).1 (K*E) := by
  obtain ⟨B,hB,hbirth⟩ := birth_estimate d
  obtain ⟨F,hF,_,hf⟩ := rounded_finish_estimate (asLayer c d)
  refine ⟨F*(1+B),by nlinarith,?_⟩
  intro a ops n l t last x y E η ha he hx
  have hη := ha.nonneg
  have hE := le_trans hη he
  have hb := hbirth ops n t x y E ha he hx
  have hD : 0 ≤ B*E := mul_nonneg (by linarith) hE
  have hh := heads_near ops n l t c d x y hD hb ha
  have h₁ : E ≤ (1+B)*E := by linarith
  have h₂ : B*E ≤ F*(1+B)*E := mul_le_mul_of_nonneg_right (by nlinarith) hE
  refine ⟨⟨fun j => (hb.1 j).trans h₂,fun j => (hb.2 j).trans h₂⟩,?_⟩
  obtain ⟨hm⟩ := finish_numeric ops n l t c d last x ha
  obtain ⟨hr⟩ := finish_exact c d y (referenceHeads (saved ops n d x t) d y) _ hη
  rw [mul_assoc]
  exact hf _ _ _ _ _ _ _ _ hm hr (hE.trans h₁) (he.trans h₁)
    (fun i => (hx i).trans h₁) (fun j k => (hh j k).trans (by linarith))

/-- A view of the two actual birth arrays of `evaluatedRun`. Prefix
restriction does not reevaluate any old KV at a later precision. -/
def stage (ops : Arithmetic I a) (c : Config) (n : ℕ) (x : ℕ → V) :=
  evalLayer ops n 0 (asLayer c false) false x

def rows (ops : Arithmetic I a) (c : Config) (w : List Bool) :=
  (evaluatedRun tokens (layers c) ops w).input

def actual (ops : Arithmetic I a) (c : Config) : Trace := fun w t =>
  let x := rows ops c w
  let y := stage ops c (N w) x
  { hidden := match t with
    | 0 => 0
    | i+1 => (evaluatedRun tokens (layers c) ops w).output i
    p := saved ops (N w) false x t
    q := saved ops (N w) true y t }

theorem actual_input (ops : Arithmetic I a) (c : Config) (w : List Bool) (t : ℕ) :
    input w (actual ops c w t) = rows ops c w t := by
  let R := evaluatedRun tokens (layers c) ops w
  unfold input
  split
  · rename_i h
    rw [← prompt_eq]
    exact (R.prompt t (by unfold N at h; omega)).symm
  · rename_i h
    unfold N at h
    cases t with
    | zero => omega
    | succ i => exact (R.feedback i (by omega)).symm

theorem actual_coordinate (ops : Arithmetic I a) (c : Config) :
    traceReadout (actual ops c) =
      storedCoordinate (evaluatedRun tokens (layers c) ops) (.inl 1) := by
  funext w s
  unfold traceReadout
  rw [show N w+s = w.length+1+s+1 by unfold N; omega]
  rfl

theorem actual_frozen (ops : Arithmetic I a) (c : Config) (w : List Bool) (t k : ℕ)
    (d : Bool) (u : Fin 2) (j : Fin t) :
    history (actual ops c w (t+k)) d u (j.castAdd k) =
      history (actual ops c w t) d u j := by
  cases d <;> rfl

theorem actual_birth (ops : Arithmetic I a) (c : Config) (w : List Bool) (t : ℕ)
    (d : Bool) (u : Fin 2) :
    let x := rows ops c w
    history (actual ops c w (t+1)) d u (Fin.last t) =
      gridKV ops (N w) (asHead d) (if d then stage ops c (N w) x else x) t := by
  cases d <;> rfl

private theorem exact_birth (c : Config) (w : List Bool) {t : ℕ}
    (s : State t) (d : Bool) (u : Fin 2) :
    history (localPass c w s) d u (Fin.last t) =
      bornKV (reader d) (if d then (step (block c false) s.p (input w s)).1
        else input w s) := by
  cases d <;> exact appendKV_current _ _

/-- The bound includes every new key and value, not only the hidden vector.
Both local comparisons use exactly the old cache of the evaluated run. -/
theorem two_layer_error (c : Config) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a : ℕ} (ops : Arithmetic I a) w t p {E : ℝ},
      Accuracy ops (N w) t E →
      |current (actual ops c w (t+1)) p -
        current (localPass c w (actual ops c w t)) p| ≤ C * E := by
  obtain ⟨K,hK,h₁⟩ := layer_estimate c false
  obtain ⟨L,hL,h₂⟩ := layer_estimate c true
  refine ⟨L*K,one_le_mul_of_one_le_of_one_le hL hK,?_⟩
  intro a ops w t p E hacc
  let x := rows ops c w
  let y := stage ops c (N w) x
  have he := hacc.nonneg
  have hk : E ≤ K*E := le_mul_of_one_le_left he hK
  have hl : K*E ≤ L*(K*E) := le_mul_of_one_le_left (he.trans hk) hL
  have hx : Near (x t) (x t) E := fun i => by rw [sub_self,abs_zero]; exact he
  obtain ⟨b₁,m₁⟩ := h₁ ops (N w) 0 t false x (x t) E hacc le_rfl hx
  let z := (step (block c false) (saved ops (N w) false x t) (x t)).1
  obtain ⟨b₂,m₂⟩ := h₂ ops (N w) 1 t true y z (K*E) hacc hk m₁
  rw [mul_assoc]
  cases p with
  | hidden j =>
    change |(evaluatedRun tokens (layers c) ops w).output t j -
      (step (block c true) (actual ops c w t).q
        (step (block c false) (actual ops c w t).p (input w (actual ops c w t))).1).1 j| ≤ _
    rw [actual_input]
    exact m₂ j
  | key d u j =>
    rw [current,current,actual_birth,exact_birth,actual_input]
    cases d
    · exact (b₁.1 j).trans hl
    · exact b₂.1 j
  | value d u j =>
    rw [current,current,actual_birth,exact_birth,actual_input]
    cases d
    · exact (b₁.2 j).trans hl
    · exact b₂.2 j

private theorem row_schedule (C : ℝ) :
    ∃ a₀ : ℕ, 16 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ n t, C * rowError a n t ≤ rowError 16 n t := by
  obtain ⟨r,hr⟩ := exists_nat_gt C
  have hp : (r:ℝ) + 1 ≤ 2^r := by
    clear hr
    induction r with
    | zero => norm_num
    | succ r ih => rw [Nat.cast_succ,pow_succ]; linarith [Nat.cast_nonneg (α := ℝ) r]
  refine ⟨16+r,by omega,?_⟩
  intro a ha n t
  let m := n^8 + (t+1)
  have hm : 1 ≤ m := by unfold m; omega
  have hmul : r + 16*m ≤ a*m := by
    have := Nat.mul_le_mul_right m ha
    rw [Nat.add_mul] at this
    have := Nat.mul_le_mul_left r hm
    omega
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hmul
  rw [pow_add] at hpow
  change C * (1 / (2:ℝ)^(a*m)) ≤ 1 / 2^(16*m)
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (by linarith : C ≤ (2:ℝ)^r) (by positivity)).trans hpow

/-- Choose the multiplier once, before the input or observation time.
The evaluator uses precision a, the comparison certificate needs only 16. -/
theorem evaluated_comparison (c : Config) :
    ∃ a₀ : ℕ, 16 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ ops : Arithmetic I a,
      LocalComparison c 16 (actual ops c) := by
  obtain ⟨C,_,h⟩ := two_layer_error c
  obtain ⟨a₀,h₀,hprec⟩ := row_schedule C
  refine ⟨a₀,h₀,?_⟩
  intro a ha ops
  refine ⟨fun _ => rfl,?_,fun w t p => (h ops w t p (basic_accuracy ops _ _)).trans (hprec a ha (N w) t)⟩
  intro w t d u j
  exact actual_frozen ops c w t 1 d u j

def logSpec (r : Readout) : Prop :=
    RecognizesFIRST r none (1/4) (1/2) ∧
    RecognizesFIRST r (some (fun n => n+4)) (1/4) (1/2) ∧
    ∀ w, FIRST w → ∃ s, s ≤ Nat.clog 2 (8*N w) ∧ FirstHit r none (1/2) w s

theorem evaluated_first_log (c : Config) :
    ∃ a₀ : ℕ, 16 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ ops : Arithmetic I a,
      logSpec (storedCoordinate (evaluatedRun tokens (layers c) ops) (.inl 1)) := by
  obtain ⟨a₀,h₀,h⟩ := evaluated_comparison c
  refine ⟨a₀,h₀,?_⟩
  intro a ha ops
  rw [← actual_coordinate]
  exact first_log_local (le_refl _) (h a ha ops)

/-! J.3–J.5 numerical instance. For these heads every score is zero, so the
maximum shift is zero, every exponential is exactly one, and a single
division of a rational sum suffices. The four normalization calls use
one integer-bisected upper endpoint each, shared by all coordinates. -/

def upperQ (r : ℕ) (q : ℚ) : ℚ :=
  let b := DyadicSqrtEnclosure.enclose q.num.natAbs q.den r
  if b.1^2 = q then b.1 else b.2

private theorem upperQ_spec (r : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    Real.sqrt (q:ℝ) ≤ (upperQ r q : ℝ) ∧
    (upperQ r q : ℝ) ≤ Real.sqrt (q:ℝ) + 1 / (2:ℝ)^r := by
  let b := DyadicSqrtEnclosure.enclose q.num.natAbs q.den r
  have habs := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
  have he : (q.num.natAbs : ℚ) / (q.den : ℚ) = q := by
    rw [← Int.cast_natCast, habs]; exact q.num_div_den
  have hr := congrArg (fun z : ℚ => (z:ℝ)) he
  push_cast at hr
  obtain ⟨hl, hu, hw⟩ := DyadicSqrtEnclosure.enclose_spec q.num.natAbs q.pos r
  rw [hr] at hl hu
  have hd : ((b.2 - b.1 : ℚ):ℝ) ≤ ((1 / (2:ℚ)^r : ℚ):ℝ) := by exact_mod_cast hw
  push_cast at hd
  change (b.1:ℝ) ≤ _ at hl
  change _ ≤ (b.2:ℝ) at hu
  change Real.sqrt (q:ℝ) ≤ ((if b.1^2 = q then b.1 else b.2 : ℚ) : ℝ) ∧ _
  by_cases h : b.1^2 = q
  · have hp : (0:ℝ) ≤ (b.1:ℝ) := by
      unfold b DyadicSqrtEnclosure.enclose
      split <;> simp
      positivity
    have hh : (b.1:ℝ)^2 = (q:ℝ) := by exact_mod_cast h
    have heq : Real.sqrt (q:ℝ) = (b.1:ℝ) := by rw [← hh,Real.sqrt_sq hp]
    have huq : upperQ r q = b.1 := if_pos h
    rw [if_pos h,huq,heq]
    exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
  · have huq : upperQ r q = b.2 := if_neg h
    rw [if_neg h,huq]
    exact ⟨hu,by linarith⟩

/-- Total extension to the real domain of Arithmetic. On all the operands
of our evaluated run the rational branch is selected (proved below). -/
def upper (r : ℕ) (s : ℝ) : ℝ :=
  if h : ∃ q : ℚ, (q:ℝ) = s then (upperQ r h.choose : ℝ) else Real.sqrt s

theorem upper_rat (r : ℕ) (s : ℚ) : upper r s = (upperQ r s : ℝ) := by
  have h : ∃ q : ℚ, (q:ℝ) = (s:ℝ) := ⟨s,rfl⟩
  have hs : h.choose = s := Rat.cast_injective h.choose_spec
  rw [upper,dif_pos h,hs]

private theorem upper_spec (r : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt s ≤ upper r s ∧ upper r s ≤ Real.sqrt s + 1 / 2^r := by
  by_cases h : ∃ q : ℚ, (q:ℝ) = s
  · obtain ⟨q,rfl⟩ := h
    rw [upper_rat]
    exact upperQ_spec r (by exact_mod_cast hs)
  · rw [upper,dif_neg h]
    exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩

def extra (e : ℚ) : ℕ := Nat.clog 2 ⌈(20:ℚ)/min 1 e⌉₊

private theorem extra_bound {e : ℚ} (he : 0 < e) (q : ℕ) :
    (1:ℝ) / 2^(q + extra e) ≤ (1/2^q) * min 1 (e:ℝ) / 20 := by
  have h : (20:ℚ) / min 1 e ≤ 2^extra e :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈(20:ℚ)/min 1 e⌉₊)
  have h' : (20:ℝ) ≤ 2 ^ extra e * min 1 (e:ℝ) := by
    exact_mod_cast (div_le_iff₀ (lt_min (by norm_num) he)).mp h
  rw [pow_add,div_mul_eq_mul_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h' (show (0:ℝ) ≤ 2^q by positivity)]

private theorem root_division {S e u U η : ℝ} (he : 0 < e) (hS : e ≤ S)
    (hu : u^2 ≤ 18*S) (hη : 0 ≤ η) (hU : Real.sqrt S ≤ U)
    (hd : U ≤ Real.sqrt S + η * min 1 e / 20) :
    |u/U - u/Real.sqrt S| ≤ η/4 := by
  let D := Real.sqrt S
  have hD : 0 < D := Real.sqrt_pos.mpr (he.trans_le hS)
  have hD2 : D^2 = S := Real.sq_sqrt (he.le.trans hS)
  have hL : min 1 e ≤ D := by
    rcases le_total e 1 with h|h
    · rw [min_eq_right h]; nlinarith
    · rw [min_eq_left h]; nlinarith
  have h₁ : 0 < U := hD.trans_le hU
  have h₂ : |u| ≤ 5*D := by nlinarith [sq_abs u]
  have h₃ : U-D ≤ η*U/20 := by
    linarith [mul_le_mul_of_nonneg_left (hL.trans hU) hη]
  change |u/U - u/D| ≤ _
  rw [div_sub_div _ _ h₁.ne' hD.ne', mul_comm U u, ← mul_sub,abs_div,abs_mul,
    abs_of_pos (mul_pos h₁ hD),abs_of_nonpos (sub_nonpos.mpr hU),neg_sub,
    div_le_iff₀ (mul_pos h₁ hD)]
  exact (mul_le_mul h₂ h₃ (sub_nonneg.mpr hU) (by positivity)).trans (by apply le_of_eq; ring)

def normalizedInput (e : ℚ) (x : V) := variance x + (e:ℝ)

def innerError (a g n t : ℕ) : ℝ := 1 / 2^(bits a n (t+1)+g)

private theorem inner_le (a g n t : ℕ) : innerError a g n t ≤ rowError a n t :=
  one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^bits a n (t+1))
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))

def approxLN (a g n t : ℕ) (e : ℚ) (x : V) : V :=
  let U := upper (bits a n (t+1) + g + extra e) (normalizedInput e x)
  fun j => floorRow a n (g+5) t ((x j - mean x)/U)

private theorem quarter (a g n t : ℕ) (x : ℝ) :
    |floorRow a n (g+5) t x - x| ≤ innerError a g n t / 4 := by
  have h := floorRow_half 1 0 4 (bits a n (t+1) + g) (by decide) x
  have hf : floorRow a n (g+5) t x = floorRow 1 0 4 (bits a n (t+1) + g) x := by
    simp only [floorRow,bits,show (0:ℕ)^8 = 0 by rfl,zero_add,one_mul,Nat.add_assoc]
  rw [hf]
  refine h.trans (le_of_eq ?_)
  simp only [rowError,innerError,show (0:ℕ)^8 = 0 by rfl,zero_add,one_mul,pow_succ]
  ring

theorem approxLN_error (a g n t : ℕ) {e : ℚ} (he : 0 < e) (x : V) :
    Near (approxLN a g n t e x) (layerNorm e x) (innerError a g n t / 2) := by
  intro j
  have hp : (0:ℝ) < e := by exact_mod_cast he
  have hs : (e:ℝ) ≤ normalizedInput e x :=
    le_add_of_nonneg_left (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
  have hu : (x j - mean x)^2 ≤ 18 * normalizedInput e x := by
    have hh := Finset.single_le_sum (f := fun k => (x k - mean x)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    unfold normalizedInput variance
    have hv : (Fintype.card I:ℝ) = 18 := by norm_num [I,Fintype.card_sum]
    unfold mean at hh ⊢
    simp only [hv] at hh ⊢
    linarith
  let r := bits a n (t+1) + g + extra e
  obtain ⟨hl,hh⟩ := upper_spec r (hp.le.trans hs)
  have h := root_division hp hs hu (by unfold innerError; positivity : 0 ≤ innerError a g n t) hl
    (hh.trans (add_le_add le_rfl (extra_bound he _)))
  exact (abs_sub_le _ _ _).trans ((add_le_add (quarter a g n t _) h).trans (by linarith))

/-- The same g+5 guard bits are used for all persistent writes. Double
rounding to the same grid at the last normalization is idempotent. -/
def numerical (a g : ℕ) : Arithmetic I a where
  guard := g+5
  guard_pos := by omega
  read n _ t _ _ q p :=
    ⟨fun j => floorRow a n (g+5) t (cacheRead q p j), fun _ => floorRow_error _ _ _ _ _⟩
  normalize n _ t B _ x := ⟨approxLN a g n t B.eps x, fun j =>
    (approxLN_error a g n t B.eps_pos x j).trans (div_le_div_of_nonneg_right
      (inner_le a g n t) (by norm_num))⟩

theorem refloor (a n g t : ℕ) (x : ℝ) :
    floorRow a n g t (floorRow a n g t x) = floorRow a n g t x := by
  let L := (2:ℝ)^(bits a n (t+1)+g)
  have hL : 0 < L := by unfold L; positivity
  change (⌊L * ((⌊L*x⌋ : ℝ)/L)⌋ : ℝ)/L = (⌊L*x⌋ : ℝ)/L
  rw [mul_div_cancel₀ _ hL.ne',Int.floor_intCast]

theorem numerical_read (a g n l t : ℕ) (c : Config) (d : Bool) (x : ℕ → V)
    (u : Fin 2) (k : Fin 9) :
    headsAt (numerical a g) n l t c d x u k =
      floorRow a n (g+5) t ((∑ j : Fin (t+1),
        (gridKV (numerical a g) n (asHead d) x j.val).value k) / ((t:ℝ)+1)) := by
  have hz : headQuery (asHead d) (x t) = 0 := by
    funext j
    simp [headQuery,asHead,reader,qmul]
  change floorRow a n (g+5) t (cacheRead (headQuery (asHead d) (x t))
    (historyAt (gridKV (numerical a g) n (asHead d) x) t) k) = _
  rw [hz]
  congr 1
  have hs (v : Vec 9) : score 0 v = 0 := by simp [score]
  simp only [cacheRead,hs,softmax,partition,Real.exp_zero,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one,← Finset.mul_sum,historyAt]
  ring

def RationalCoord (x : ℝ) : Prop := ∃ q : ℚ, (q:ℝ) = x
def RationalVec {ι : Type} (x : ι → ℝ) : Prop := ∀ j, RationalCoord (x j)

private theorem rat_grid (a n g t : ℕ) (x : ℝ) : RationalCoord (floorRow a n g t x) := by
  let b := bits a n (t+1)+g
  refine ⟨(⌊(2:ℝ)^b*x⌋ : ℚ)/2^b,?_⟩
  push_cast
  rfl

private theorem rat_add {ι : Type} {x y : ι → ℝ} (h : RationalVec x) (k : RationalVec y) :
    RationalVec (x+y) := by
  intro j
  obtain ⟨s,hs⟩ := h j
  obtain ⟨r,hr⟩ := k j
  exact ⟨s+r,by rw [Rat.cast_add,hs,hr]; rfl⟩

private theorem rat_affine {ι κ : Type} [Fintype κ] {x : κ → ℝ}
    (M : Matrix ι κ ℚ) (v : ι → ℚ) (h : RationalVec x) :
    RationalVec (qmul M x + fun i => (v i : ℝ)) := by
  choose r hr using h
  intro i
  refine ⟨(∑ j, M i j * r j) + v i,?_⟩
  simp [qmul, Rat.cast_sum,hr]

private theorem rat_ff (B : Layer I) {x : V} (h : RationalVec x) :
    RationalVec (B.feedForward x) := by
  apply rat_affine B.W2 B.b2
  intro i
  obtain ⟨r,hr⟩ := rat_affine B.W1 B.b1 h i
  refine ⟨max r 0,?_⟩
  simp only [Rat.cast_max, Rat.cast_zero,hr,relu,Pi.add_apply]

private theorem rat_argument (e : ℚ) {x : V} (hx : RationalVec x) :
    RationalCoord (normalizedInput e x) := by
  choose r hr using hx
  let m := (∑ i, r i) / (Fintype.card I:ℚ)
  refine ⟨(∑ i, (r i-m)^2) / (Fintype.card I:ℚ) + e,?_⟩
  simp only [normalizedInput,variance,mean,m,Rat.cast_add,Rat.cast_div,Rat.cast_sum,
    Rat.cast_pow,Rat.cast_sub,Rat.cast_natCast,hr]

def preNorm (a g n l t : ℕ) (c : Config) (d : Bool) (x : ℕ → V) : V :=
  x t + (asLayer c d).mix (headsAt (numerical a g) n l t c d x)

def postNorm (a g n l t : ℕ) (c : Config) (d : Bool) (x : ℕ → V) : V :=
  let m := approxLN a g n t c.eps (preNorm a g n l t c d x)
  m + (asLayer c d).feedForward m

theorem numerical_layer (a g n l t : ℕ) (c : Config) (d last : Bool) (x : ℕ → V) :
    evalLayer (numerical a g) n l (asLayer c d) last x t =
      approxLN a g n t c.eps (postNorm a g n l t c d x) := by
  cases last with
  | false => rfl
  | true =>
    funext i
    exact refloor a n (g+5) t _

/-- The integer search is actually used on these operands. All eighteen
coordinates share the same denominator before their coordinatewise floors. -/
def Bisected (a g n t : ℕ) (c : Config) (x : V) : Prop :=
  RationalVec x ∧ ∃ q : ℚ, 0 < q ∧ (q:ℝ) = normalizedInput c.eps x ∧
    approxLN a g n t c.eps x = fun j =>
      floorRow a n (g+5) t ((x j - mean x) / (upperQ (bits a n (t+1) + g + extra c.eps) q : ℝ))

private theorem bisected_of_rat (a g n t : ℕ) (c : Config) {x : V} (hx : RationalVec x) :
    Bisected a g n t c x := by
  obtain ⟨q,hq⟩ := rat_argument c.eps hx
  have hp : (0:ℝ) < c.eps := by exact_mod_cast c.pos
  have hv : 0 ≤ variance x :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  have hpq : (0:ℝ) < q := hq.symm ▸ (show 0 < normalizedInput c.eps x from add_pos_of_nonneg_of_pos hv hp)
  refine ⟨hx,q,by exact_mod_cast hpq,hq,?_⟩
  unfold approxLN
  rw [← hq,upper_rat]

private theorem rat_layer (a g n l t : ℕ) (c : Config) (d last : Bool) (x : ℕ → V) :
    RationalVec (evalLayer (numerical a g) n l (asLayer c d) last x t) := by
  rw [numerical_layer]
  exact fun _ => rat_grid _ _ _ _ _

theorem numerical_input (a g : ℕ) (c : Config) (w : List Bool) (t : ℕ) :
    RationalVec (rows (numerical a g) c w t) := by
  let R := evaluatedRun tokens (layers c) (numerical a g) w
  change RationalVec (R.input t)
  by_cases h : t ≤ w.length + 1
  · rw [R.prompt t h]
    cases t with
    | zero => exact fun i => ⟨embed true false i,rfl⟩
    | succ j =>
      rw [Tokens.prompt]
      cases w[j]? with
      | none => exact fun i => ⟨embed false false i,rfl⟩
      | some b => exact fun i => ⟨embed false b i,rfl⟩
  · cases t with
    | zero => omega
    | succ i =>
      rw [R.feedback i (by omega)]
      exact rat_layer a g (N w) 1 i c true true (stage (numerical a g) c (N w) R.input)

private theorem rational_layer_operands (a g n l t : ℕ) (c : Config) (d : Bool) (x : ℕ → V)
    (hx : RationalVec (x t)) :
    Bisected a g n t c (preNorm a g n l t c d x) ∧
      Bisected a g n t c (postNorm a g n l t c d x) := by
  have hheads (u : Fin 2) (k : Fin 9) :
      RationalCoord (headsAt (numerical a g) n l t c d x u k) := by
    rw [numerical_read]
    exact rat_grid _ _ _ _ _
  have hm : RationalVec (approxLN a g n t c.eps (preNorm a g n l t c d x)) :=
    fun _ => rat_grid _ _ _ _ _
  refine ⟨bisected_of_rat _ _ _ _ _ (rat_add hx ?_),
    bisected_of_rat _ _ _ _ _ (rat_add hm (rat_ff (asLayer c d) hm))⟩
  rw [layer_mix]
  exact rat_affine (block c d).WO (block c d).bO
    (fun j => hheads j.1 j.2)

theorem all_normalizations (a g : ℕ) (c : Config) (w : List Bool) (t : ℕ) :
    let x := rows (numerical a g) c w
    let y := stage (numerical a g) c (N w) x
    (Bisected a g (N w) t c (preNorm a g (N w) 0 t c false x) ∧
      Bisected a g (N w) t c (postNorm a g (N w) 0 t c false x)) ∧
    (Bisected a g (N w) t c (preNorm a g (N w) 1 t c true y) ∧
      Bisected a g (N w) t c (postNorm a g (N w) 1 t c true y)) := by
  intro x y
  exact ⟨rational_layer_operands _ _ _ _ _ _ _ x (numerical_input a g c w t),
    rational_layer_operands _ _ _ _ _ _ _ y (rat_layer a g (N w) 0 t c false false x)⟩

theorem numerical_accuracy (a g n t : ℕ) :
    Accuracy (numerical a g) n t (innerError a g n t) := by
  have hp : 0 ≤ innerError a g n t := by unfold innerError; positivity
  exact ⟨hp,fun x => (quarter a g n t x).trans (by linarith),
    fun _ _ _ _ _ _ => (quarter a g n t _).trans (by linarith),
    fun _ B _ x => approxLN_error a g n t B.eps_pos x⟩

/-- The amplification constant is independent of the input and of the
operational precision. Absorb it in the fixed guard, without changing a. -/
theorem numerical_comparison (c : Config) :
    ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ a : ℕ,
      LocalComparison c a (actual (numerical a g) c) := by
  obtain ⟨C,_,h⟩ := two_layer_error c
  obtain ⟨r,hr⟩ := exists_nat_gt C
  have hp : (r:ℝ)+1 ≤ 2^r := by
    clear hr
    induction r with
    | zero => norm_num
    | succ r ih => rw [Nat.cast_succ,pow_succ]; linarith [Nat.cast_nonneg (α := ℝ) r]
  refine ⟨r,?_⟩
  intro g hg a
  have hC : C ≤ (2:ℝ)^g := le_trans (by linarith : C ≤ (2:ℝ)^r)
    (pow_le_pow_right₀ (by norm_num) hg)
  refine ⟨fun _ => rfl, fun w t d u j => actual_frozen _ _ w t 1 d u j,?_⟩
  intro w t p
  apply le_trans (h _ w t p (numerical_accuracy a g _ _))
  unfold innerError
  rw [pow_add, mul_comm _ ((2:ℝ)^g), ← mul_div_assoc, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right hC (by positivity)

/-- One fixed decoder, multiplier and guard suffice for all words and
observation times. No numerical operations or errors are supplied by the
caller. The readout belongs to the operational run of the lower bound. -/
theorem numerical_first_log (eps : ℚ) (he : 0 < eps) :
    let c : Config := ⟨eps,he⟩
    ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ a ≥ 16,
      LocalComparison c a (actual (numerical a g) c) ∧
      logSpec (storedCoordinate (evaluatedRun tokens (layers c) (numerical a g)) (.inl 1)) := by
  intro c
  obtain ⟨g₀,h⟩ := numerical_comparison c
  refine ⟨g₀,?_⟩
  intro g hg a ha
  have hc := h g hg a
  rw [← actual_coordinate]
  exact ⟨hc,first_log_local ha hc⟩

/-! Executable rational forms of the two non-affine operations on reachable
operands. Only the correctness statements require the real semantic types. -/

def gridQ (a g n t : ℕ) (x : ℚ) : ℚ :=
  let L : ℚ := 2^(bits a n (t+1)+(g+5))
  (⌊L*x⌋ : ℚ) / L

def normalizeQ (a g n t : ℕ) (eps : ℚ) (x : I → ℚ) : I → ℚ :=
  let m := (∑ j, x j) / 18
  let s := (∑ j, (x j-m)^2) / 18 + eps
  let U := upperQ (bits a n (t+1)+g+extra eps) s
  fun j => gridQ a g n t ((x j-m)/U)

def averageQ (a g n t : ℕ) (v : Fin (t+1) → ℚ) :=
  gridQ a g n t ((∑ j, v j) / ((t:ℚ)+1))

theorem gridQ_eq (a g n t : ℕ) (x : ℚ) :
    (gridQ a g n t x : ℝ) = floorRow a n (g+5) t (x:ℝ) := by
  have hf (z : ℚ) : ⌊(z:ℝ)⌋ = ⌊z⌋ :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast Int.floor_le z,by exact_mod_cast Int.lt_floor_add_one z⟩
  let L : ℚ := 2^(bits a n (t+1)+(g+5))
  change (((⌊L*x⌋:ℚ)/L:ℚ):ℝ) = _
  rw [← hf]
  simp only [floorRow,L,bits,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat, Rat.cast_intCast]

theorem normalizeQ_eq (a g n t : ℕ) (e : ℚ) (v : I → ℚ) :
    (fun j => (normalizeQ a g n t e v j : ℝ)) =
      approxLN a g n t e (fun j => (v j:ℝ)) := by
  let m := (∑ j, v j) / 18
  let s := (∑ j, (v j-m)^2) / 18 + e
  let x : V := fun j => v j
  have hd : (Fintype.card I:ℝ) = 18 := by norm_num [I,Fintype.card_sum]
  have hm : mean x = (m:ℝ) := by simp only [x,m,mean,hd,Rat.cast_div,Rat.cast_sum,Rat.cast_ofNat]
  have hs : normalizedInput e x = (s:ℝ) := by
    unfold normalizedInput variance
    rw [hm]
    simp only [s,mean,x,hd,Rat.cast_add,Rat.cast_div,Rat.cast_sum,Rat.cast_pow,
      Rat.cast_sub,Rat.cast_ofNat]
  funext j
  change (gridQ a g n t ((v j-m) / upperQ (bits a n (t+1)+g+extra e) s) : ℝ) =
    approxLN a g n t e x j
  rw [gridQ_eq,approxLN,hs,upper_rat,hm,Rat.cast_div,Rat.cast_sub]

theorem Bisected.rational_form {a g n t : ℕ} {c : Config} {x : V}
    (h : Bisected a g n t c x) :
    ∃ v : I → ℚ, (∀ i, (v i:ℝ) = x i) ∧
      (fun j => (normalizeQ a g n t c.eps v j : ℝ)) = approxLN a g n t c.eps x := by
  choose v hv using h.1
  refine ⟨v,hv,?_⟩
  rw [normalizeQ_eq,show (fun i => (v i:ℝ)) = x from funext hv]

theorem averageQ_eq (a g n l t : ℕ) (c : Config) (d : Bool) (x : ℕ → V)
    (u : Fin 2) (k : Fin 9) :
    ∃ v : Fin (t+1) → ℚ,
      (∀ j, (v j : ℝ) = (gridKV (numerical a g) n (asHead d) x j.val).value k) ∧
      (averageQ a g n t v : ℝ) = headsAt (numerical a g) n l t c d x u k := by
  have h (j : Fin (t+1)) :
      RationalCoord ((gridKV (numerical a g) n (asHead d) x j.val).value k) :=
    rat_grid _ _ _ _ _
  choose v hv using h
  refine ⟨v,hv,?_⟩
  rw [numerical_read,averageQ,gridQ_eq]
  simp only [Rat.cast_div,Rat.cast_sum,hv,Rat.cast_add,Rat.cast_one,Rat.cast_natCast]

/-! Theorem 7 on the common StoredRun boundary.

These statements quantify over the layer witnesses of the given execution.
No layer is evaluated again to fill the past. The only comparison run is a
single exact pass on precisely that prefix, as required by Appendix L. -/

abbrev RowHeads (d : Bool) (a n : ℕ) (x : ℕ → V) :=
  Fin 2 → HeadTrace (asHead d) a n x

variable {d : Bool} {n : ℕ} {x : ℕ → V}

/-- The entries are the actual birth records, including the unused head. -/
def kept (P : RowHeads d a n x) (t : ℕ) : Hist t :=
  fun u j => (P u).saved j.val

def readHeads (P : RowHeads d a n x) (t : ℕ) : Fin 2 → Vec 9 :=
  fun u => (P u).output t

theorem kept_error (P : RowHeads d a n x) (t : ℕ) (u : Fin 2) (j : Fin t) :
    BirthNear (kept P t u j) (bornKV (reader d) (x j.val)) (rowError a n j.val) :=
  ⟨(P u).key_error j.val,(P u).value_error j.val⟩

theorem kept_append (P : RowHeads d a n x) (t : ℕ) (u : Fin 2) :
    historyAt (P u).saved t = appendKV (kept P t u) ((P u).saved t) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [appendKV_current,historyAt_birth]
  · rw [appendKV_old]
    rfl

private theorem stored_birth_estimate (d : Bool) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a n : ℕ} {x : ℕ → V} (P : RowHeads d a n x)
      (t : ℕ) (y : V) (E : ℝ), rowError a n t ≤ E → Near (x t) y E →
      ∀ u, BirthNear ((P u).saved t) (bornKV (reader d) y) (K*E) := by
  obtain ⟨L,hL,hval⟩ := qmul_estimate (reader d).WV
  refine ⟨1+L,by linarith,?_⟩
  intro a n x P t y E he hx u
  have hE := le_trans (show 0 ≤ rowError a n t by unfold rowError; positivity) he
  have hb := kept_error P (t+1) u (Fin.last t)
  change BirthNear ((P u).saved t) (bornKV (reader d) (x t)) (rowError a n t) at hb
  have hz (v : V) (k : Fin 9) : (bornKV (reader d) v).key k = 0 := by
    simp [bornKV,reader,qmul]
  rw [add_mul,one_mul]
  constructor
  · intro k
    rw [hz,← hz (x t)]
    exact (hb.1 k).trans (he.trans (le_add_of_nonneg_right (mul_nonneg (by linarith) hE)))
  · intro k
    refine (abs_sub_le _ _ _).trans (add_le_add ((hb.2 k).trans he) ?_)
    simp only [bornKV,Pi.add_apply,add_sub_add_right_eq_sub]
    exact hval _ _ E hE hx k

private theorem stored_read_estimate (P : RowHeads d a n x) (t : ℕ) (y : V)
    {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ u, BirthNear ((P u).saved t) (bornKV (reader d) y) D) :
    ∀ u k, |readHeads P t u k - referenceHeads (kept P t) d y u k| ≤ rowError a n t + D := by
  intro u k
  refine (abs_sub_le _ _ _).trans (add_le_add ((P u).read_error t k) ?_)
  have hz : headQuery (asHead d) (x t) = 0 := by
    funext j
    simp [headQuery,asHead,reader,qmul]
  have hy : query (reader d) y = 0 := by
    funext j
    simp [query,reader,qmul]
  change |cacheRead (headQuery (asHead d) (x t)) (historyAt (P u).saved t) k -
    cacheRead (query (reader d) y) (appendKV (kept P t u) (bornKV (reader d) y)) k| ≤ D
  rw [hz,hy,kept_append]
  apply same_scores
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [appendKV_current,appendKV_current]
    exact (hb u).2
  · rw [appendKV_old,appendKV_old]
    intro r
    rw [sub_self,abs_zero]
    exact hD

/-- The actual, possibly history-dependent rounding of the two LNs is
taken from the row witness. Only the current value write can change in
the attention comparison because the exact pass keeps all old KV. -/
theorem stored_layer_estimate (c : Config) (d : Bool) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a n : ℕ} {x : ℕ → V} (P : RowHeads d a n x)
      (t : ℕ) (y z : V) (E : ℝ),
      RoundedFinish (asLayer c d) (x t) (readHeads P t) z (rowError a n t) →
      rowError a n t ≤ E → Near (x t) y E →
      (∀ u, BirthNear ((P u).saved t) (bornKV (reader d) y) (K*E)) ∧
      Near z (step (block c d) (kept P t) y).1 (K*E) := by
  obtain ⟨B,hB,hbirth⟩ := stored_birth_estimate d
  obtain ⟨F,hF,_,hf⟩ := rounded_finish_estimate (asLayer c d)
  refine ⟨F*(1+B),by nlinarith,?_⟩
  intro a n x P t y z E f he hx
  have hη : 0 ≤ rowError a n t := by unfold rowError; positivity
  have hE := hη.trans he
  have hb := hbirth P t y E he hx
  have hD : 0 ≤ B*E := mul_nonneg (by linarith) hE
  have hh := stored_read_estimate P t y hD hb
  have h₁ : E ≤ (1+B)*E := by linarith
  have h₂ : B*E ≤ F*(1+B)*E := mul_le_mul_of_nonneg_right (by nlinarith) hE
  refine ⟨fun u => ⟨fun j => ((hb u).1 j).trans h₂,fun j => ((hb u).2 j).trans h₂⟩,?_⟩
  obtain ⟨hr⟩ := finish_exact c d y (referenceHeads (kept P t) d y) _ hη
  rw [mul_assoc]
  exact hf _ _ _ _ _ _ _ _ f hr (hE.trans h₁) (he.trans h₁)
    (fun i => (hx i).trans h₁) (fun j k => (hh j k).trans (by linarith))

/-- The intermediate stream and the two head families of a two-block
Layers.cons proof. This is only a decomposition of that proof. -/
structure TwoRows (c : Config) (a n : ℕ) (x z : ℕ → V) where
  mid : ℕ → V
  first : RowHeads false a n x
  second : RowHeads true a n mid
  firstFinish : ∀ t, RoundedFinish (asLayer c false) (x t)
    (readHeads first t) (mid t) (rowError a n t)
  secondFinish : ∀ t, RoundedFinish (asLayer c true) (mid t)
    (readHeads second t) (z t) (rowError a n t)

theorem split_layers {c : Config} {z : ℕ → V} (h : Layers a n (layers c) x z) :
    Nonempty (TwoRows c a n x z) := by
  cases h with
  | cons f u tail =>
    cases tail with
    | cons g v rest =>
      cases rest
      exact ⟨⟨_,f,g,u,v⟩⟩


abbrev SharedRun (c : Config) (a : ℕ) := ∀ w, StoredRun tokens (layers c) a w

variable {c : Config}

abbrev Witnesses (R : SharedRun c a) :=
  ∀ w, TwoRows c a (N w) (R w).input (R w).output

def storedTrace (R : SharedRun c a) (D : Witnesses R) : Trace := fun w t =>
  { hidden := match t with
    | 0 => 0
    | i+1 => (R w).output i
    p := kept (D w).first t
    q := kept (D w).second t }

theorem stored_input (R : SharedRun c a) (D : Witnesses R) (w : List Bool) (t : ℕ) :
    input w (storedTrace R D w t) = (R w).input t := by
  unfold input
  split
  · rename_i h
    rw [← prompt_eq]
    exact ((R w).prompt t (by unfold N at h; omega)).symm
  · rename_i h
    unfold N at h
    cases t with
    | zero => omega
    | succ i => exact ((R w).feedback i (by omega)).symm

theorem stored_coordinate (R : SharedRun c a) (D : Witnesses R) :
    traceReadout (storedTrace R D) = storedCoordinate R (.inl 1) := by
  funext w s
  unfold traceReadout
  rw [show N w+s = w.length+1+s+1 by unfold N; omega]
  rfl

theorem stored_frozen (R : SharedRun c a) (D : Witnesses R) (w : List Bool) (t k : ℕ)
    (d : Bool) (u : Fin 2) (j : Fin t) :
    history (storedTrace R D w (t+k)) d u (j.castAdd k) =
      history (storedTrace R D w t) d u j := by
  cases d <;> rfl

theorem stored_birth (R : SharedRun c a) (D : Witnesses R) (w : List Bool) (t : ℕ)
    (d : Bool) (u : Fin 2) (j : Fin t) :
    BirthNear (history (storedTrace R D w t) d u j)
      (bornKV (reader d) (if d then (D w).mid j.val else (R w).input j.val))
      (rowError a (N w) j.val) := by
  cases d
  · exact kept_error (D w).first t u j
  · exact kept_error (D w).second t u j

/-- One local comparison at the true precision. The factor depends only
on the two fixed blocks, including their positive LN constant. -/
theorem stored_error (c : Config) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a : ℕ} (R : SharedRun c a) (D : Witnesses R) w t p,
      |current (storedTrace R D w (t+1)) p -
        current (localPass c w (storedTrace R D w t)) p| ≤ C * rowError a (N w) t := by
  obtain ⟨K,hK,h₁⟩ := stored_layer_estimate c false
  obtain ⟨L,hL,h₂⟩ := stored_layer_estimate c true
  refine ⟨L*K,one_le_mul_of_one_le_of_one_le hL hK,?_⟩
  intro a R D w t p
  let x := (R w).input
  let E := rowError a (N w) t
  have he : 0 ≤ E := by unfold E rowError; positivity
  have hk : E ≤ K*E := le_mul_of_one_le_left he hK
  have hl : K*E ≤ L*(K*E) := le_mul_of_one_le_left (he.trans hk) hL
  have hx : Near (x t) (x t) E := fun i => by rw [sub_self,abs_zero]; exact he
  obtain ⟨b₁,m₁⟩ := h₁ (D w).first t (x t) ((D w).mid t) E ((D w).firstFinish t) le_rfl hx
  let z := (step (block c false) (kept (D w).first t) (x t)).1
  obtain ⟨b₂,m₂⟩ := h₂ (D w).second t z ((R w).output t) (K*E) ((D w).secondFinish t) hk m₁
  rw [mul_assoc]
  cases p with
  | hidden j =>
    change |(R w).output t j -
      (step (block c true) (storedTrace R D w t).q
        (step (block c false) (storedTrace R D w t).p (input w (storedTrace R D w t))).1).1 j| ≤ _
    rw [stored_input]
    exact m₂ j
  | key d u j =>
    rw [current,current,exact_birth,stored_input]
    cases d
    · exact ((b₁ u).1 j).trans hl
    · exact (b₂ u).1 j
  | value d u j =>
    rw [current,current,exact_birth,stored_input]
    cases d
    · exact ((b₁ u).2 j).trans hl
    · exact (b₂ u).2 j

/-- The 16 in LocalComparison is a bound on error, not a change to the
storage grid of R. Entries retain their original birth precision. -/
theorem stored_comparison (c : Config) :
    ∃ a₀ : ℕ, 16 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ (R : SharedRun c a) (D : Witnesses R),
      LocalComparison c 16 (storedTrace R D) := by
  obtain ⟨C,_,h⟩ := stored_error c
  obtain ⟨a₀,h₀,hc⟩ := row_schedule C
  refine ⟨a₀,h₀,?_⟩
  intro a ha R D
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro w t d u j
    exact stored_frozen R D w t 1 d u j
  · intro w t p
    exact (h R D w t p).trans (hc a ha (N w) t)

theorem stored_first_log (c : Config) :
    ∃ a₀ : ℕ, 16 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ R : SharedRun c a,
      logSpec (storedCoordinate R (.inl 1)) := by
  obtain ⟨a₀,h₀,h⟩ := stored_comparison c
  refine ⟨a₀,h₀,?_⟩
  intro a ha R
  let D : Witnesses R := fun w => Classical.choice (split_layers (R w).layers)
  rw [← stored_coordinate R D]
  exact first_log_local (le_refl _) (h a ha R D)

/-! J.5 rational instances. Decompose the actual graph, retaining the
intermediate rational stream used by the second layer. In particular, no
identity between a bisection endpoint and the earlier upperQ is needed. -/

def alphabet : Reached.Alphabet I :=
  ⟨embed true false, fun b => embed false b, embed false false⟩

theorem alphabet_tokens : alphabet.tokens = tokens := rfl

abbrev RationalRun (c : Config) (a g : ℕ) :=
  ∀ w, Reached.Run alphabet (layers c) a g w

variable {g : ℕ}

def asStored (R : RationalRun c a g) : SharedRun c a := fun w => (R w).stored

theorem reached_coordinate (R : RationalRun c a g) (D : Witnesses (asStored R)) :
    traceReadout (storedTrace (asStored R) D) = Reached.readout R (.inl 1) :=
  stored_coordinate _ D

/-- Keep both actual blocks, including their internal LN calls. The
recorded output is the last LN result on the persistent grid. -/
structure Blocks (c : Config) (a n g : ℕ) (x y : ℕ → I → ℚ) where
  first : Reached.Block a n g (asLayer c false) false x
  second : Reached.Block a n g (asLayer c true) true first.output
  last : second.output = y

variable {v z : ℕ → I → ℚ}

theorem split_graph (p : Reached.Graph a n g (layers c) v z) :
    Nonempty (Blocks c a n g v z) := by
  cases p with
  | cons l tail =>
    cases tail with
    | cons r rest =>
      cases rest
      exact ⟨⟨l,r,rfl⟩⟩

def Blocks.rows (b : Blocks c a n g v z) :
    TwoRows c a n (fun i => Reached.liftVec (v i)) (fun i => Reached.liftVec (z i)) where
  mid i := Reached.liftVec (b.first.output i)
  first u := Reached.toHeadTrace (b.first.heads u)
  second u := Reached.toHeadTrace (b.second.heads u)
  firstFinish := b.first.finish
  secondFinish i := by rw [← congrFun b.last i]; exact b.second.finish i

abbrev RunBlocks (R : RationalRun c a g) :=
  ∀ w, Blocks c a (N w) g (R w).input (R w).output

theorem run_blocks (R : RationalRun c a g) : Nonempty (RunBlocks R) :=
  ⟨fun w => Classical.choice (split_graph (R w).graph)⟩

def rowWitnesses (R : RationalRun c a g) (B : RunBlocks R) : Witnesses (asStored R) :=
  fun w => (B w).rows

def reachedTrace (R : RationalRun c a g) (B : RunBlocks R) : Trace :=
  storedTrace (asStored R) (rowWitnesses R B)

/-- At any later time the stored slot is still exactly the J.5 birth
on the original grid. The second pair of heads uses the first block's
actual output, including the rounding of both normalizations. -/
theorem reached_history (R : RationalRun c a g) (B : RunBlocks R)
    (w : List Bool) (t k : ℕ) (d : Bool) (u : Fin 2) (j : Fin t) :
    history (reachedTrace R B w (t+k)) d u (j.castAdd k) =
      (Reached.born a (N w) g (asHead d)
        (if d then (B w).first.output else (R w).input) j.val).real := by
  cases d <;> rfl

theorem reached_last (R : RationalRun c a g) (B : RunBlocks R) (w : List Bool) (i : ℕ) :
    let x := Reached.residual₂ (asLayer c true) ((B w).second.mid i)
    ∃ r : Reached.NormCall x c.eps (rowError a (N w) i),
      ∀ j, (R w).output i j = Reached.grid a (N w) g i (Reached.center x j / r.root.top) := by
  rw [← congrFun (B w).last i]
  exact (B w).second.last_grid i

/-- Uniform over every admissible choice of the intermediate operations
and every word. The same graph supplies the local comparison, the old KV
and the observed coordinate, starting at the EOS row. -/
theorem reached_comparison (c : Config) :
    ∃ a₀ : ℕ, 16 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ g (R : RationalRun c a g) (B : RunBlocks R),
      LocalComparison c 16 (reachedTrace R B) ∧
      logSpec (Reached.readout R (.inl 1)) := by
  obtain ⟨a₀,h₀,h⟩ := stored_comparison c
  refine ⟨a₀,h₀,?_⟩
  intro a ha g R B
  have hc := h a ha (asStored R) (rowWitnesses R B)
  refine ⟨hc,?_⟩
  rw [← reached_coordinate R (rowWitnesses R B)]
  exact first_log_local (le_refl _) hc

theorem reached_first_log (c : Config) :
    ∃ a₀ : ℕ, 16 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ g (R : RationalRun c a g),
      logSpec (Reached.readout R (.inl 1)) := by
  obtain ⟨a₀,h₀,h⟩ := reached_comparison c
  refine ⟨a₀,h₀,?_⟩
  intro a ha g R
  obtain ⟨B⟩ := run_blocks R
  exact (h a ha g R B).2

/-! Theorem 7, NoPE. Use the fixed-model J.5 implementation itself.
The two blocks below are projections of that implementation, so the
observation, feedback and every entry in the past refer to one execution. -/

abbrev fixedGuard (c : Config) :=
  Reached.Fixed.storeBits (Reached.Fixed.radiusQ alphabet) (layers c)

abbrev fixedRun (c : Config) (a : ℕ) : RationalRun c a (fixedGuard c) :=
  Reached.Fixed.run alphabet (layers c) a

def fixedBlocks (c : Config) (a : ℕ) : RunBlocks (fixedRun c a) := fun w =>
  ⟨Reached.Fixed.front alphabet (asLayer c false) (asLayer c true) a w,
   Reached.Fixed.back alphabet (asLayer c false) (asLayer c true) a w,
   (Reached.Fixed.two_output alphabet (asLayer c false) (asLayer c true) a w).symm⟩

abbrev fixedTrace (c : Config) (a : ℕ) : Trace :=
  reachedTrace (fixedRun c a) (fixedBlocks c a)

abbrev fixedReadout (c : Config) (a : ℕ) : Readout :=
  storedCoordinate (Reached.Fixed.stored alphabet (layers c) a) (.inl 1)

theorem fixed_coordinate (c : Config) (a : ℕ) :
    traceReadout (fixedTrace c a) = fixedReadout c a := by
  rw [fixedReadout, Reached.Fixed.read_stored]
  exact reached_coordinate _ (rowWitnesses _ (fixedBlocks c a))

theorem fixed_history (c : Config) (a : ℕ) (w : List Bool)
    (t k : ℕ) (d : Bool) (u : Fin 2) (j : Fin t) :
    history (fixedTrace c a w (t+k)) d u (j.castAdd k) =
      (Reached.born a (N w) (fixedGuard c) (asHead d)
        (if d then (Reached.Fixed.front alphabet (asLayer c false) (asLayer c true) a w).output
          else (fixedRun c a w).input) j.val).real :=
  reached_history _ (fixedBlocks c a) w t k d u j

/-- The threshold for a depends only on the two fixed blocks. The storage
guard is fixedGuard c for every input length and every position. -/
theorem fixed_two_comparison (c : Config) :
    ∃ a₀ : ℕ, 16 ≤ a₀ ∧ ∀ a ≥ a₀,
      LocalComparison c 16 (fixedTrace c a) ∧ logSpec (fixedReadout c a) := by
  obtain ⟨a₀,h₀,h⟩ := reached_comparison c
  refine ⟨a₀,h₀,?_⟩
  intro a ha
  rw [fixedReadout, Reached.Fixed.read_stored]
  exact h a ha (fixedGuard c) (fixedRun c a) (fixedBlocks c a)

/-- Theorem 7, first NoPE bullet. For each positive rational epsilon the
decoder is fixed before the suffix is supplied. The same first hit works
both without a deadline and with the inclusive deadline n+4. -/
theorem theorem7_nope_upper (eps : ℚ) (he : 0 < eps) :
    let c : Config := ⟨eps,he⟩
    ∃ a₀ : ℕ, 16 ≤ a₀ ∧ ∀ a ≥ a₀,
      let r := fixedReadout c a
      logSpec r ∧
      (∀ w, ¬ FIRST w → ∀ s, r w s ≤ 1/4) ∧
      ∀ u : List Bool, ∃ s, s ≤ Nat.clog 2 (8*N (true :: u)) ∧
        FirstHit r none (1/2) (true :: u) s ∧
        FirstHit r (some (fun n => n+4)) (1/2) (true :: u) s := by
  intro c
  obtain ⟨a₀,h₀,h⟩ := fixed_two_comparison c
  refine ⟨a₀,h₀,?_⟩
  intro a ha r
  have hr : logSpec r := (h a ha).2
  refine ⟨hr,fun w hw s => hr.1.negative w hw s trivial,?_⟩
  intro u
  obtain ⟨s,hs,hit⟩ := hr.2.2 (true :: u) rfl
  exact ⟨s,hs,hit,hs.trans (deadline (true :: u).length),hit.2⟩

/-- Theorem 7, second NoPE bullet. The constant and cutoff work for all
suffixes. Every threshold crossing is at least as late as this first hit,
including when the first hit occurs at the deadline. -/
theorem theorem7_nope_lower {ι : Type} [Fintype ι] [Nonempty ι]
    (T : Reached.Alphabet ι) (bs : List (Layer ι)) {a : ℕ} (ha : 0 < a) (j : ι)
    {window : Option (ℕ → ℕ)} {low high : ℝ}
    (D : RecognizesFIRST (storedCoordinate (Reached.Fixed.stored T bs a) j) window low high) :
    let r := storedCoordinate (Reached.Fixed.stored T bs a) j
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ u : List Bool, n₀ ≤ u.length + 1 →
      ∃ s : ℕ, FirstHit r window high (true :: u) s ∧
        C * Real.log (N (true :: u) : ℝ) ≤ (s : ℝ) ∧
        ∀ t, high ≤ r (true :: u) t → s ≤ t := by
  intro r
  obtain ⟨C,hC,n₀,h⟩ := Reached.Fixed.first_lower T bs ha j D
  refine ⟨C,hC,n₀,?_⟩
  intro u hu
  obtain ⟨s,hit,hlog⟩ := h u hu
  refine ⟨s,hit,?_,fun t ht => le_of_not_gt fun hts => not_lt_of_ge ht (hit.2.2 t hts)⟩
  simpa only [N,List.length_cons,Nat.cast_add,Nat.cast_ofNat] using hlog

end
end Coconut.T7FirstLog
