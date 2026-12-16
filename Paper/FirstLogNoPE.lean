import FirstLogRun
import Coconut.CausalNetwork
import Mathlib.Tactic.FinCases

/-!
# L.2 for the fixed FIRST precision

The half-vector identities, clip tests and amplification argument are
adapted from T7FirstLog (81c45915). Here the local comparison is made
directly at the two layers of the shared J.5 execution. Cumulative errors
telescope with the square-law budget, including every saved birth value.
-/

namespace Coconut.FirstLogNoPE
open AttentionBlock
open CoconutDecember.FirstLog (bits err unit_decay)
open CoconutDecember.PET7FirstEOS (FIRST tokens)
noncomputable section
set_option maxHeartbeats 1800000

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

def N (w : List Bool) := w.length + 2

/-- At t=0 there is no earlier rounding. The unused positive allowance
at zero simplifies the input bounds. -/
def budget (t : ℕ) : ℝ :=
  if t = 0 then 1/131072 else 1 / (4096 * ((t:ℝ)+2)^2)

def spent (t : ℕ) : ℝ :=
  if t = 0 then 0 else 1/4096 - 1/(4096*((t:ℝ)+1)) - 1/(4096*((t:ℝ)+2))

theorem budget_pos (t : ℕ) : 0 < budget t := by
  unfold budget
  split <;> positivity

theorem budget_time (t : ℕ) : ((t:ℝ)+1) * budget t ≤ 1/16384 := by
  unfold budget
  split
  · subst t; norm_num
  · field_simp
    nlinarith [sq_nonneg (t:ℝ)]

theorem budget_small (t : ℕ) : budget t ≤ 1/16384 := by
  nlinarith [budget_time t, budget_pos t, Nat.cast_nonneg (α := ℝ) t]

theorem fits (n t : ℕ) : err n (t+1) ≤ budget (t+1) := by
  rw [err]
  apply (unit_decay n (t+1)).trans
  rw [budget,if_neg (Nat.succ_ne_zero t),div_div]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem spent_step (t : ℕ) : spent t + budget t + budget (t+1) ≤ spent (t+1) := by
  cases t with
  | zero => norm_num [spent,budget]
  | succ t =>
    simp only [spent,budget, Nat.succ_ne_zero, if_false,Nat.cast_succ]
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity

theorem spent_read (t : ℕ) : spent t + budget t ≤ 1/4096 := by
  have h : spent (t+1) ≤ 1/4096 := by
    rw [spent, if_neg (Nat.succ_ne_zero t)]
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
  linarith [spent_step t,budget_pos (t+1)]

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

def middle (c : Config) {t : ℕ} (p : Hist t) (y : V) :=
  (step (block c false) p y).1

def exactRow (c : Config) {t : ℕ} (p q : Hist t) (y : V) :=
  (step (block c true) q (middle c p y)).1

private theorem first_head (w : List Bool) : FIRST w ↔ w.head? = some true := by
  cases w with
  | nil => simp [FIRST]
  | cons b l => simp [FIRST]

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
  simp +decide [readRow, dot_add, dot_scale, dot_pick, slot_pair, frame]
  ring

def FirstCache {t : ℕ} (p : Hist t) := |total p - (1 - bos t)| ≤ spent t

theorem first_read {w : List Bool} {t : ℕ} {y : V} {z : ℝ}
    (p : Hist t) (hp : FirstCache p) (hy : Incoming w t y z)
    (p' : Hist (t+1)) (e : |total p' - (total p + dot (readRow false) y)| ≤ budget (t+1)) :
    |((t:ℝ)+1)*avg false p y - 1| ≤ 1/4096 ∧ FirstCache p' := by
  have ha : |total p + dot (readRow false) y - 1| ≤ spent t + budget t := by
    rw [read_eq]
    unfold FirstCache at hp
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hp).1, (abs_le.mp hp).2,
      (abs_le.mp hy.b).1, (abs_le.mp hy.b).2]
  constructor
  · rw [avg, mul_div_cancel₀ _ (by positivity : (t:ℝ)+1 ≠ 0)]
    exact ha.trans (spent_read t)
  · unfold FirstCache
    apply le_trans _ (spent_step t)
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
      · simp [mark, symbol, hw, hp, (first_head w).mp hp]
        apply clip_of_one_le
        linarith
      · simp [mark, symbol, hw, hp, show w.head? ≠ some true from mt (first_head w).mpr hp]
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
    (q : Hist t) (hq : SecondCache w q) (hy : Incoming w t y z)
    (hk : 1 ≤ k) (hk' : k ≤ 3) :
    let a := k • pair (frame (slot y 1 / slot y 0) (slot y 2 / slot y 0) (mark w t))
    let v := avg true q a
    ∀ q' : Hist (t+1), |total q' - (total q + dot (readRow true) a)| ≤ budget (t+1) →
    |v| ≤ 4 ∧ SecondCache w q' ∧
    (N w ≤ t+1 → (FIRST w → 1/2 ≤ ((t:ℝ)+1)*v) ∧
      (¬FIRST w → ((t:ℝ)+1)*v ≤ -1/16)) := by
  intro a v q' hw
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
    exact hnear.trans (spent_read t)
  have hv := abs_le.mp hval
  refine ⟨?_,⟨s',hs',?_⟩,?_⟩
  · exact bound_read hs' hval
  · apply le_trans _ (spent_step t)
    rw [abs_le]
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


/-- A projection of a stored trajectory to the lanes needed by L.2.
Both mass estimates refer to this row and to the old stored history. -/
structure Trace extends Config where
  run : List Bool → (t : ℕ) → State t
  first : ∀ w t, let s := run w t;
                  |total (run w (t+1)).p - (total s.p + dot (readRow false) (input w s))| ≤ budget (t+1)
  second : ∀ w t, let s := run w t;
                   let y := middle toConfig s.p (input w s);
                   |total (run w (t+1)).q - (total s.q + dot (readRow true) y)| ≤ budget (t+1)
  final : ∀ w t j, let s := run w t;
                    |(run w (t+1)).hidden j - exactRow toConfig s.p s.q (input w s) j| ≤ budget (t+1)

open Trace (run)

theorem advance_spec (c : Trace) (w : List Bool) {t : ℕ} {z : ℝ}
    (hp : FirstCache (run c w t).p) (hq : SecondCache w (run c w t).q)
    (hy : Incoming w t (input w (run c w t)) z) :
    FirstCache (run c w (t+1)).p ∧ SecondCache w (run c w (t+1)).q ∧
    ∃ r, Output (t+1) (run c w (t+1)).hidden r ∧ (N w ≤ t+1 → AdvanceSpec w t z r) := by
  let s := run c w t
  let y := input w s
  let x := slot y 1 / slot y 0
  let b := slot y 2 / slot y 0
  let m := mark w t
  have hm : |m| ≤ 1 := by unfold m mark; split <;> norm_num
  obtain ⟨hu,hp'⟩ := first_read s.p hp hy _ (c.first w t)
  have hmark := first_marker hy hu
  have ha := average_bound hu
  obtain ⟨k,hk,hk',hmid⟩ := block_one c.toConfig s.p y hy.carrier hy.small
    hy.ratio hy.bnorm (by rw [abs_of_nonneg ha.1]; exact ha.2.1)
  change middle c.toConfig s.p y = k • pair (frame x b (clip (gateArg (input w s)
    (avg false s.p (input w s))))) at hmid
  rw [hmark] at hmid
  let a := k • pair (frame x b m)
  let v := avg true s.q a
  have hw : |total (run c w (t+1)).q - (total s.q + dot (readRow true) a)| ≤ budget (t+1) := by
    change |total (run c w (t+1)).q - (total s.q + dot (readRow true)
      (k • pair (frame x b m)))| ≤ _
    rw [← hmid]
    exact c.second w t
  obtain ⟨hv,hq',hs⟩ := signed_read s.q hq hy hk hk' _ hw
  obtain ⟨h,hh,hh',hout⟩ := block_two c.toConfig s.q x b m k hk hk' hy.ratio hy.bnorm hm hv
  let r := clip (2*x+v/k)
  have ho : exactRow c.toConfig s.p s.q y = h • pair (frame r 0 0) := by
    unfold exactRow
    rw [hmid]
    exact hout
  refine ⟨hp',?_,r,⟨(clip_bounds _).1,(clip_bounds _).2,h,hh,hh',?_⟩,?_⟩
  · exact hq'
  · intro j
    rw [← ho]
    exact c.final w t j
  · intro ht
    have hf := feedback_step (x := x) (z := z) (v := v) (k := k) hy.close hk hk'
    exact ⟨fun hw => hf.1 ((hs ht).1 hw), fun hw => hf.2 ((hs ht).2 hw)⟩

theorem run_spec (c : Trace) (w : List Bool) (t : ℕ) :
    FirstCache (run c w t).p ∧ SecondCache w (run c w t).q ∧
    (0 < t → ∃ z, Output t (run c w t).hidden z) := by
  induction t with
  | zero =>
    refine ⟨?_,⟨0,?_,?_⟩,by omega⟩ <;> norm_num [FirstCache, total, bos, target, spent, budget]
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
    obtain ⟨ha,hb,r,hr,_⟩ := advance_spec c w hp hq hz
    exact ⟨ha,hb,fun _ => ⟨r,hr⟩⟩

private theorem eos (c : Trace) (w : List Bool) :
    ∃ r, Output (N w) (run c w (N w)).hidden r ∧ AdvanceSpec w (w.length+1) 0 r := by
  let t := w.length+1
  have hi : input w (run c w t) = raw w t := if_pos (by unfold N t; omega)
  have hin : Incoming w t (input w (run c w t)) 0 := by rw [hi]; exact raw_incoming w t
  obtain ⟨hp,hq,_⟩ := run_spec c w t
  obtain ⟨_,_,r,hr,hs⟩ := advance_spec c w hp hq hin
  exact ⟨r,hr,hs (le_refl _)⟩

private theorem next_output (c : Trace) (w : List Bool) {t : ℕ} {z : ℝ}
    (ht : N w ≤ t) (ho : Output t (run c w t).hidden z) :
    ∃ r, Output (t+1) (run c w (t+1)).hidden r ∧ AdvanceSpec w t z r := by
  have hin : Incoming w t (input w (run c w t)) z := by
    rw [input, if_neg (not_lt.mpr ht)]
    exact feedback_incoming w ht ho
  obtain ⟨hp,hq,_⟩ := run_spec c w t
  obtain ⟨_,_,r,hr,hs⟩ := advance_spec c w hp hq hin
  exact ⟨r,hr,hs (by omega)⟩

/-- Uniform in the observation window, including all negative feedback
steps even when the run has no deadline. -/
theorem amplification (c : Trace) (w : List Bool) (s : ℕ) :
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
def readout (c : Trace) : List Bool → ℕ → ℝ := fun w s =>
  (run c w (N w+s)).hidden (.inl 1)

def bound (n : ℕ) := Nat.clog 2 (8*(n+2))

theorem positive (c : Trace) (w : List Bool) (hw : FIRST w) (s : ℕ)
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

theorem negative (c : Trace) (w : List Bool) (hw : ¬ FIRST w) (s : ℕ) :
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


/-! The physical coordinates used by PEJ5KVOnline. -/

open CoconutDecember CoconutDecember.I4 CoconutDecember.I10
open CoconutDecember.PEJ5KVRow
open PldrLlm (rowMean rowVar lnEps)

def lanes : I ≃ Fin 18 := finSumFinEquiv
def ff : Fin 38 ≃ Hidden 9 20 :=
  ((Equiv.sumCongr (Equiv.refl (Fin 9)) (finSumFinEquiv : Fin 9 ⊕ Fin 20 ≃ Fin 29)).trans
    (finSumFinEquiv : Fin 9 ⊕ Fin 29 ≃ Fin 38)).symm

abbrev Z := EuclideanSpace ℝ (Fin 18)
def lift (x : Z) : V := fun j => x (lanes j)

abbrev head (d : Bool) (_ : Fin 2) : HeadWeights 18 where
  qkDim := 9
  valueDim := 9
  WQ := 0
  WK := 0
  WV i k := if i = 0 then readRow d (lanes.symm k) else 0
  bQ := 0
  bK := 0
  bV := 0

def active (d : Bool) : Fin (∑ j, (head d j).valueDim) :=
  finSigmaFinEquiv (n := fun j => (head d j).valueDim) ⟨0,0⟩

abbrev physical (c : Config) (d : Bool) : LayerWeights 18 where
  headCount := 2
  heads := head d
  ffnDim := 38
  WO j k := if k = active d then pairQ (fun i => if i = obsLane d then (1:ℚ) else 0)
    (lanes.symm j) else 0
  W1 j i := (block c d).W1 (ff j) (lanes.symm i)
  W2 i j := (block c d).W2 (lanes.symm i) (ff j)

def net (c : Config) (j : Fin 2) := physical c (decide (j = 1))

def table (t : Fin 4) (j : Fin 18) : ℚ :=
  embed (decide (t = 0)) (decide (t = 2)) (lanes.symm j)

def decoder (c : Config) : FirstLog.Decoder (net c) :=
  ⟨table, fun j => LayerBiases.zero (net c j), c.eps, false, 18, lanes (.inl 1), 1/4, 1/2⟩

theorem valid (c : Config) : (decoder c).Valid :=
  ⟨c.pos, le_rfl, fun _ _ => by change 0 < 9; decide, fun _ _ => by change 9 ≤ 18; decide,
    fun _ _ => by change 9 ≤ 18; decide⟩

theorem paper (c : Config) : (decoder c).Paper c.eps false :=
  ⟨valid c,rfl,rfl,by decide,rfl,fun _ => by change 0 < 2; decide,
    fun _ _ => rfl,fun _ => rfl⟩

abbrev Past (t : ℕ) := Fin 2 → Fin t → CoconutDecember.I10.KV 9 9
def kept {t : ℕ} (p : Past t) : Hist t :=
  fun h i => ⟨fun j => ((p h i).key j : ℝ),fun j => ((p h i).value j : ℝ)⟩

private theorem sum_lanes (f : I → ℝ) : (∑ j, f (lanes.symm j)) = ∑ j, f j :=
  lanes.symm.sum_comp f

private theorem value_eq (d : Bool) (x : Z) :
    affineProjection (head d 0).WV (head d 0).bV (WithLp.ofLp x) 0 =
      dot (readRow d) (lift x) := by
  change (∑ k, (readRow d (lanes.symm k) : ℝ) * x k) + ((0 : ℚ) : ℝ) = _
  rw [Rat.cast_zero,add_zero]
  simpa only [dot,lift,Equiv.apply_symm_apply] using
    sum_lanes (fun j => (readRow d j : ℝ) * lift x j)

private theorem uniform_read (d : Bool) {t : ℕ} (p : Past t) (x : Z) :
    exactProjectedHead (head d 0) (p 0) x 0 = avg d (kept p) (lift x) := by
  let keys : Fin (t+1) → EuclideanSpace ℝ (Fin 9) :=
    Fin.snoc (fun i => realVector (p 0 i).key)
      (affineProjection (head d 0).WK (head d 0).bK (WithLp.ofLp x))
  let vals : Fin (t+1) → EuclideanSpace ℝ (Fin 9) :=
    Fin.snoc (fun i => realVector (p 0 i).value)
      (affineProjection (head d 0).WV (head d 0).bV (WithLp.ofLp x))
  let scores := headScores (head d 0).scale
    (affineProjection (head d 0).WQ (head d 0).bQ (WithLp.ofLp x)) keys
  have hs : scores = 0 := by
    have hq : affineProjection (head d 0).WQ (head d 0).bQ (WithLp.ofLp x) = 0 := by
      ext k
      change (∑ j : Fin 18, ((0:ℚ):ℝ) * x j) + ((0:ℚ):ℝ) = 0
      simp
    funext j
    simp [scores, headScores,hq]
  change mixture (PldrLlm.softmax scores) vals 0 = _
  rw [hs]
  have h : mixture (PldrLlm.softmax (0 : Fin (t+1) → ℝ)) vals 0 =
      ∑ j, (1/((t:ℝ)+1)) * vals j 0 := by
    simp [mixture, PldrLlm.softmax]
  rw [h, ← Finset.mul_sum, Fin.sum_univ_castSucc]
  simp only [vals, Fin.snoc_castSucc, Fin.snoc_last]
  rw [value_eq]
  simp only [avg, total, kept, realVector]
  ring

private theorem projected (c : Config) (d : Bool)
    (u : (h : Fin 2) → Fin (head d h).valueDim → ℝ) :
    lift (affineProjection (physical c d).WO (LayerBiases.zero (physical c d)).bO
      (concatHeads (physical c d).valueDims u)) = pair (inc d (u 0 0)) := by
  have ha : concatHeads (physical c d).valueDims u (active d) = u 0 0 := by
    change concatHeads (fun h => (head d h).valueDim) u (active d) = _
    unfold concatHeads active
    rw [Equiv.symm_apply_apply]
  funext j
  have hcast (p : Prop) [Decidable p] (a b : ℚ) :
      ((if p then a else b : ℚ) : ℝ) = if p then (a:ℝ) else (b:ℝ) := by split <;> rfl
  change (∑ k, ((physical c d).WO (lanes j) k : ℝ) *
    concatHeads (physical c d).valueDims u k) + ((0:ℚ):ℝ) = _
  simp only [physical,Equiv.symm_apply_apply,hcast,ite_mul,Rat.cast_zero,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,add_zero]
  rw [ha]
  rcases j with i|i <;> by_cases hi : i = obsLane d <;> simp [pairQ,inc,hi]

private theorem mean_eq (x : Z) : rowMean (WithLp.ofLp x) = mean (lift x) := by
  unfold rowMean mean
  rw [show (∑ j, lift x j) = ∑ j, x j from lanes.sum_comp (WithLp.ofLp x)]
  simp [Fintype.card_sum]

private theorem normalize_eq (c : Config) (x : Z) :
    lift (exactNormalize c.eps x) = layerNorm c.eps (lift x) := by
  have hv : rowVar (WithLp.ofLp x) = variance (lift x) := by
    unfold rowVar variance mean
    rw [mean_eq]
    have h := lanes.sum_comp (fun i => (x i - mean (lift x))^2)
    unfold mean at *
    simp only [lift] at *
    rw [h]
    simp [I,Fintype.card_sum]
  funext j
  simp only [lift,exactNormalize,lnEps,WithLp.ofLp_toLp,one_mul,add_zero,layerNorm]
  rw [hv,mean_eq]

private theorem ffn_eq (c : Config) (d : Bool) (x : Z) :
    lift (exactFfnResidual (physical c d) (LayerBiases.zero _) x) =
      lift x + feedForward (block c d) (lift x) := by
  have h (k : Fin 38) :
      affineProjection (physical c d).W1 (LayerBiases.zero (physical c d)).b1
        (WithLp.ofLp x) k =
      qmul (block c d).W1 (lift x) (ff k) + ((0:ℚ):ℝ) := by
    change (∑ j, ((block c d).W1 (ff k) (lanes.symm j) : ℝ) * x j) +
      ((0:ℚ):ℝ) = _
    congr 1
  funext i
  let y := affineProjection (physical c d).W1 (LayerBiases.zero (physical c d)).b1 (WithLp.ofLp x)
  change lift x i + ((∑ j, ((block c d).W2 (lanes.symm (lanes i)) (ff j) : ℝ) *
    relu (y j)) + ((0:ℚ):ℝ)) = lift x i + ((∑ j, ((block c d).W2 i j : ℝ) *
      relu (qmul (block c d).W1 (lift x) j + ((0:ℚ):ℝ))) + ((0:ℚ):ℝ))
  simp only [y,h,Equiv.symm_apply_apply]
  rw [ff.sum_comp (fun j => ((block c d).W2 i j : ℝ) *
    relu (qmul (block c d).W1 (lift x) j + ((0:ℚ):ℝ)))]

theorem block_eq (c : Config) (d : Bool) {t : ℕ} (p : Past t) (x : Z) :
    lift (exactLayer (physical c d) (LayerBiases.zero _) c.eps p x) =
      (step (block c d) (kept p) (lift x)).1 := by
  have ha (u v : Z) : lift (u + v) = lift u + lift v := rfl
  rw [row_eq]
  unfold exactLayer exactLayerTail localOut
  dsimp only
  rw [normalize_eq,ffn_eq,normalize_eq,ha,projected,uniform_read]


private theorem reached (c : Config) (w : List Bool) (t : ℕ) :
    ∃ r, (decoder c).run w t = some r := by
  cases t with
  | zero => exact ⟨_,rfl⟩
  | succ t =>
    obtain ⟨r,_,hr,_⟩ := (decoder c).exists_hidden w t
    exact ⟨_,hr⟩

def stateAt (c : Config) (w : List Bool) (t : ℕ) := Classical.choose (reached c w t)

theorem state_eq (c : Config) (w : List Bool) (t : ℕ) :
    (decoder c).run w t = some (stateAt c w t) := Classical.choose_spec (reached c w t)

def project {c : Config} {t : ℕ} (s : PEJ5KVOnline.State (net c) t) : State t :=
  ⟨lift (realVector (s.hidden.getD 0)), kept (s.cache 0), kept (s.cache 1)⟩

theorem prepared {c : Config} {t : ℕ} (w : List Bool)
    (s : PEJ5KVOnline.State (net c) t) (x : Fin 18 → ℚ)
    (hx : ((decoder c).event w t).prepare s.hidden = some x) :
    lift (realVector x) = input w (project s) := by
  have hraw (r : Fin 4) (hr : tokens w t = some r) :
      lift (realVector x) = fun j =>
        ((embed (decide (r = 0)) (decide (r = 2)) j : ℚ) : ℝ) := by
    have eq : table r = x := by
      simpa only [FirstLog.Decoder.event, PEJ6StandardOnlineTrajectory.standardMode,
        FirstLog.Decoder.model, hr, PEJ6OnlineTrajectoryError.numericInput,
        PEJ5KVOnline.Input.prepare, FirstLog.Decoder.offset, decoder, Bool.false_eq_true,
        if_false,add_zero,Option.some.injEq] using hx
    subst x
    funext j
    simp only [lift,realVector,table,Equiv.symm_apply_apply]
  unfold input
  split
  · rename_i ht
    unfold N at ht
    cases t with
    | zero => exact (hraw 0 rfl).trans (raw_prompt w).1.symm
    | succ t =>
      by_cases h : t < w.length
      · let i : Fin w.length := ⟨t,h⟩
        rw [hraw _ (PET7FirstEOS.tokens_bit w i), (raw_prompt w).2.1 i]
        change (fun j => (embed _ _ j : ℝ)) = fun j => (embed false w[i.val] j : ℝ)
        cases w[i.val] <;> rfl
      · obtain rfl : t = w.length := by omega
        exact (hraw 3 (PET7FirstEOS.tokens_eos w)).trans (raw_prompt w).2.2.symm
  · rename_i ht
    have ef : (decoder c).event w t = .feedback 0 := by
      simp only [FirstLog.Decoder.event, PEJ6StandardOnlineTrajectory.standardMode,
        FirstLog.Decoder.model, PET7FirstEOS.tokens_feedback w (le_of_not_gt ht),
        PEJ6OnlineTrajectoryError.numericInput, FirstLog.Decoder.offset, decoder,
        Bool.false_eq_true, if_false]
    rw [ef] at hx
    have he : s.hidden = some x := by simpa [PEJ5KVOnline.Input.prepare] using hx
    simp only [project,he,Option.getD_some,feedback]

private theorem update_sum {t : ℕ} {p : Past t} {q : Past (t+1)}
    (old : ∀ i, q 0 i.castSucc = p 0 i)
    {d : Bool} {x : Z} {b : ℝ}
    (h : dist (realVector (q 0 (Fin.last t)).value)
      (affineProjection (head d 0).WV (head d 0).bV (WithLp.ofLp x)) ≤ b) :
    |total (kept q) - (total (kept p) + dot (readRow d) (lift x))| ≤ b := by
  have hk := (PiLp.dist_apply_le _ _ 0).trans h
  rw [Real.dist_eq,value_eq] at hk
  unfold total
  rw [Fin.sum_univ_castSucc]
  simp only [kept,old,add_sub_add_left_eq_sub]
  exact hk

private theorem estimates (c : Config) (w : List Bool) (t : ℕ) :
    let s := project (stateAt c w t)
    let r := project (stateAt c w (t+1))
    let x := input w s
    |total r.p - (total s.p + dot (readRow false) x)| ≤ budget (t+1) ∧
    |total r.q - (total s.q + dot (readRow true) (middle c s.p x))| ≤ budget (t+1) ∧
    ∀ j, |r.hidden j - exactRow c s.p s.q x j| ≤ budget (t+1) := by
  have ha := state_eq c w (t+1)
  obtain ⟨prev,x,z,hp,hx,hz,hout,hkv⟩ :=
    (decoder c).local_update (valid c) (by decide) ha
  have eq := Option.some.inj (hp.symm.trans (state_eq c w t))
  subst prev
  let p := stateAt c w t
  let q := stateAt c w (t+1)
  let u := realVector x
  let v := exactLayer (physical c false) (LayerBiases.zero _) c.eps (p.cache 0) u
  let y := exactLayer (physical c true) (LayerBiases.zero _) c.eps (p.cache 1) v
  have hu : lift u = input w (project p) := prepared w p x hx
  have hv : lift v = middle c (project p).p (input w (project p)) := by
    rw [← hu]
    exact block_eq c false (p.cache 0) u
  have hy : lift y = exactRow c (project p).p (project p).q (input w (project p)) := by
    unfold exactRow
    rw [← hv]
    exact block_eq c true (p.cache 1) v
  have hkeep := (decoder c).persists (Nat.le_succ t) (state_eq c w t) ha
  have e₁ := update_sum (p := p.cache 0) (q := q.cache 0)
    (fun i => (hkeep 0 (0 : Fin 2) i).1) (d := false) (x := u)
    (b := err w.length (t+1)) (hkv 0 (0 : Fin 2)).2.2
  have e₂ := update_sum (p := p.cache 1) (q := q.cache 1)
    (fun i => (hkeep 1 (0 : Fin 2) i).1) (d := true) (x := v)
    (b := err w.length (t+1)) (hkv 1 (0 : Fin 2)).2.2
  rw [hu] at e₁
  rw [hv] at e₂
  refine ⟨e₁.trans (fits _ _), e₂.trans (fits _ _), ?_⟩
  intro j
  have h : dist (realVector z) y ≤ err w.length (t+1) := hout
  have h' := ((PiLp.dist_apply_le _ _ (lanes j)).trans h).trans (fits _ _)
  rw [Real.dist_eq] at h'
  change |lift (realVector (q.hidden.getD 0)) j -
    exactRow c (project p).p (project p).q (input w (project p)) j| ≤ _
  change q.hidden = some z at hz
  rw [hz, Option.getD_some, ← hy]
  exact h'

def projectedTrace (c : Config) : Trace where
  toConfig := c
  run w t := project (stateAt c w t)
  first w t := (estimates c w t).1
  second w t := (estimates c w t).2.1
  final w t := (estimates c w t).2.2

theorem read_eq_physical (c : Config) (w : List Bool) (s : ℕ) :
    ((decoder c).read w s : ℝ) = readout (projectedTrace c) w s := by
  rw [FirstLog.Decoder.read,FirstLog.Decoder.obs,state_eq,Option.bind_some]
  rfl

theorem first_nope (ε : ℚ) (hε : 0 < ε) :
    let D := decoder ⟨ε,hε⟩
    D.Valid ∧ D.Recognizes none ∧ D.Recognizes (some (fun n => n+4)) ∧
    (∀ w, ¬FIRST w → ∀ s, D.read w s ≤ D.low) ∧ (∀ s, D.read [] s ≤ D.low) ∧
    (∀ w, D.window w (w.length+4) = true ↔ FIRST w) ∧
    ∀ u : List Bool, ∃ s ≤ Nat.clog 2 (8*((true::u).length+2)),
      D.First (true::u) s ∧ s ≤ (true::u).length+4 ∧
        ∀ H, D.window (true::u) H = true ↔ s ≤ H := by
  intro D
  let c : Config := ⟨ε,hε⟩
  have hp (w) (hw : FIRST w) : D.high ≤ D.read w (bound w.length) := by
    have h := positive (projectedTrace c) w hw _ le_rfl
    rw [← read_eq_physical] at h
    change (1:ℚ)/2 ≤ (decoder c).read w _
    have hr : ((1/2:ℚ):ℝ) ≤ ((decoder c).read w (bound w.length) : ℝ) := by
      push_cast
      exact h
    exact Rat.cast_le.mp hr
  have hn (w) (hw : ¬FIRST w) (s) : D.read w s ≤ D.low := by
    have h := negative (projectedTrace c) w hw s
    rw [← read_eq_physical] at h
    change (decoder c).read w s ≤ (1:ℚ)/4
    have hr : ((decoder c).read w s : ℝ) ≤ ((1/4:ℚ):ℝ) := by
      push_cast
      exact h
    exact Rat.cast_le.mp hr
  have gap : D.low < D.high := by change (1:ℚ)/4 < 1/2; norm_num
  have hD : D.Recognizes (some (fun n => n+4)) :=
    ⟨gap,fun w hw => ⟨_,deadline _,hp w hw⟩,fun w hw s _ => hn w hw s⟩
  refine ⟨valid c,⟨gap,fun w hw => ⟨_,trivial,hp w hw⟩,fun w hw s _ => hn w hw s⟩,
    hD,hn,hn [] (by simp [FIRST]),D.decision hD,?_⟩
  intro u
  obtain ⟨s,hs,hit⟩ := D.first_of_hit _ _ (hp (true::u) ⟨_,rfl⟩)
  exact ⟨s,hs,hit,hs.trans (deadline _),hit.windows⟩

end
end Coconut.FirstLogNoPE
