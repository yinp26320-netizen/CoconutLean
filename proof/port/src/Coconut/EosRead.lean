import Coconut.BosBounds

/-! Actual section 5.2 projections. The FFN interface remains explicit: the
section 5.3 initialization and cleanup program is not supplied by this module. -/
namespace Coconut.EosRead

open scoped BigOperators
open FiniteCircuit

structure Layout (p : ℕ) where
  base : BosRead.Layout p
  room : 17 ≤ p

def slot {p : ℕ} (L : Layout p) (i : Fin 17) : Fin p := ⟨i.val, lt_of_lt_of_le i.isLt L.room⟩
def pos {p : ℕ} (L : Layout p) (i : Fin 17) : Fin p ⊕ Fin p := .inl (slot L i)

theorem axes_ne {p : ℕ} (L : Layout p) : slot L 0 ≠ slot L 1 := by
  norm_num [slot]

def channels {p : ℕ} (L : Layout p) (a b : ℝ) : Vec p :=
  fun i => if i = slot L 0 then a else if i = slot L 1 then b else 0

theorem channel_zero {p : ℕ} (L : Layout p) (a b : ℝ) : channels L a b (slot L 0) = a := by simp [channels]
theorem channel_one {p : ℕ} (L : Layout p) (a b : ℝ) : channels L a b (slot L 1) = b := by
  simp [channels, (axes_ne L).symm]

def head {p : ℕ} (L : Layout p) (enhanced : Bool) : Head p p where
  width_pos := by have := L.room; omega
  WQ i := if i = slot L 0 then (L.base.root : ℚ) • basis (pos L 8)
    else if i = slot L 1 then (if enhanced then (L.base.root : ℚ) else 0) • basis (pos L 9) else 0
  WK i := if i = slot L 0 then (1 / (p : ℚ)) • basis (pos L 5)
    else if i = slot L 1 then (1 / (p : ℚ)) • basis (pos L 4) else 0
  WV i := if i = slot L 0 then (1 / (2 * (p : ℚ))) • basis (pos L 3)
    else if i = slot L 1 then (1 / (p : ℚ)) • basis (pos L 1) else 0
  bQ := 0
  bK := 0
  bV := 0

theorem query_eq {p : ℕ} (L : Layout p) (e : Bool) (x : Phys p) :
    query (head L e) x = channels L ((L.base.root : ℝ) * x (pos L 8))
      (if e then (L.base.root : ℝ) * x (pos L 9) else 0) := by
  funext i
  simp only [query, head, Pi.add_apply, Pi.zero_apply, Rat.cast_zero, add_zero]
  change dot (if i = slot L 0 then (L.base.root : ℚ) • basis (pos L 8)
    else if i = slot L 1 then (if e then (L.base.root : ℚ) else 0) • basis (pos L 9) else 0) x = _
  by_cases h0 : i = slot L 0 <;> by_cases h1 : i = slot L 1 <;> cases e <;>
    simp [h0, h1, channels, (axes_ne L).symm]

theorem born_key {p : ℕ} (L : Layout p) (e : Bool) (x : Phys p) :
    (bornKV (head L e) x).key = channels L (x (pos L 5) / p) (x (pos L 4) / p) := by
  funext i
  simp only [bornKV, head, Pi.add_apply, Pi.zero_apply, Rat.cast_zero, add_zero]
  change dot (if i = slot L 0 then (1 / (p : ℚ)) • basis (pos L 5)
    else if i = slot L 1 then (1 / (p : ℚ)) • basis (pos L 4) else 0) x = _
  by_cases h0 : i = slot L 0 <;> by_cases h1 : i = slot L 1 <;>
    simp [h0, h1, channels, (axes_ne L).symm, div_eq_mul_inv, mul_comm]

theorem born_value {p : ℕ} (L : Layout p) (e : Bool) (x : Phys p) :
    (bornKV (head L e) x).value = channels L (x (pos L 3) / (2 * p)) (x (pos L 1) / p) := by
  funext i
  simp only [bornKV, head, Pi.add_apply, Pi.zero_apply, Rat.cast_zero, add_zero]
  change dot (if i = slot L 0 then (1 / (2 * (p : ℚ))) • basis (pos L 3)
    else if i = slot L 1 then (1 / (p : ℚ)) • basis (pos L 1) else 0) x = _
  by_cases h0 : i = slot L 0 <;> by_cases h1 : i = slot L 1 <;>
    simp [h0, h1, channels, (axes_ne L).symm, div_eq_mul_inv, mul_comm]

theorem born_same {p : ℕ} (L : Layout p) (x : Phys p) : bornKV (head L true) x = bornKV (head L false) x := rfl

theorem score_channels {p : ℕ} (L : Layout p) (a b c d : ℝ) :
    score (channels L a b) (channels L c d) = (a * c + b * d) / Real.sqrt (p : ℝ) := by
  have h : (fun i => channels L a b i * channels L c d i) =
      fun i => (if i = slot L 0 then a * c else 0) + (if i = slot L 1 then b * d else 0) := by
    funext i
    by_cases h0 : i = slot L 0 <;> by_cases h1 : i = slot L 1 <;> simp_all [channels, axes_ne L, (axes_ne L).symm]
  simp only [score, h, Finset.sum_add_distrib]
  simp

theorem score_born {p : ℕ} (L : Layout p) (e : Bool) (x y : Phys p) :
    score (query (head L e) x) (bornKV (head L e) y).key =
      x (pos L 8) * (y (pos L 5) / p) + if e then x (pos L 9) * (y (pos L 4) / p) else 0 := by
  rw [query_eq, born_key, score_channels, BosRead.sqrt_width L.base]
  have hn : (L.base.root : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast BosRead.root_pos L.base)
  have hp : (p : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < p by have := L.room; omega))
  cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true, zero_mul, add_zero]
  all_goals field_simp [hn, hp]

def target {p : ℕ} (L : Layout p) (j : Fin 17) : (Fin p ⊕ Fin p) → ℚ :=
  Sum.elim (fun i => if i = slot L j then 1 else 0) (fun i => if i = slot L j then -1 else 0)

def parameters {p r : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ) :
    AttentionBlock.Parameters p 2 p r where
  physical_pos := by have := L.room; omega
  head_count_pos := by decide
  eps := eps
  eps_pos := heps
  heads a := if a = 0 then head L false else head L true
  WO i j := (if j.1 = 0 then (1 : ℚ) else -1) *
    ((if j.2 = slot L 0 then target L 15 i else 0) + (if j.2 = slot L 1 then target L 16 i else 0))
  bO := 0
  W1 := firstWeights C
  b1 := 0
  W2 := secondWeights K A D
  b2 := 0

noncomputable def observations {p : ℕ} (L : Layout p) (a : Fin 2 → Vec p) : Vec p :=
  (a 0 (slot L 0) - a 1 (slot L 0)) • BosRead.unit (slot L 15) +
  (a 0 (slot L 1) - a 1 (slot L 1)) • BosRead.unit (slot L 16)

theorem mix_eq {p r : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ)
    (a : Fin 2 → Vec p) : AttentionBlock.mix (parameters L eps K heps A C D) a = pair (observations L a) := by
  funext i
  cases i <;> simp [AttentionBlock.mix, parameters, qmul, Fintype.sum_prod_type, Fin.sum_univ_two,
    target, observations, pair, BosRead.unit, mul_add, add_mul, Finset.sum_add_distrib,
    mul_ite, ite_mul] <;> split_ifs <;>
    simp [apply_ite, ite_mul, Finset.sum_ite_eq'] <;> ring

theorem ffn_eq {p r : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ)
    (x : Phys p) : AttentionBlock.feedForward (parameters L eps K heps A C D) x = ffn K A C D x := by
  simp [AttentionBlock.feedForward, parameters, ffn]
  rfl

theorem finish_eq {p r : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ)
    (x : Phys p) (a : Fin 2 → Vec p) :
    AttentionBlock.finish (parameters L eps K heps A C D) x a =
      computationBlock eps K A C D (x + pair (observations L a)) := by
  simp only [AttentionBlock.finish, mix_eq, ffn_eq, computationBlock, add_zero]
  rfl

theorem finish_paired {p r : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ)
    (v : Vec p) (a : Fin 2 → Vec p) :
    AttentionBlock.finish (parameters L eps K heps A C D) (pair v) a =
      nextScale eps K A C D 1 (v + observations L a) • pair (source A C D (v + observations L a)) := by
  rw [finish_eq]
  have h : pair v + pair (observations L a) = (1 : ℝ) • pair (v + observations L a) := by
    funext i
    cases i <;> simp [pair, add_comm]
  rw [h, computationBlock_pair (by have := L.room; omega) heps hK A C D (by norm_num)]

theorem inactive_attention {p t : ℕ} (L : Layout p) (past : Cache t p) (x : Phys p) (hx : x (pos L 9) = 0) :
    attention (head L true) past x = attention (head L false) past x := by
  unfold attention
  rw [born_same]
  simp [query_eq, hx]

theorem write_equal {p r t : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ)
    (past : AttentionBlock.History 2 t p) (x : Phys p) (hp : past 1 = past 0) :
    (AttentionBlock.step (parameters L eps K heps A C D) past x).2 1 =
      (AttentionBlock.step (parameters L eps K heps A C D) past x).2 0 := by
  change appendKV (past 1) (bornKV (head L true) x) = appendKV (past 0) (bornKV (head L false) x)
  rw [hp, born_same]

end Coconut.EosRead
