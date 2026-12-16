import Coconut.BosRead

/-! Section 5.1 component contract, connected to actual finite-token prefill:
raw prefixes produce the BOS fingerprint; inactive generated inputs preserve
all logical coordinates through both full POST-LNs, with no history deletion. -/
namespace Coconut.BosProtocol

open BosRead

inductive Token | bos | bit0 | bit1 | eos
  deriving DecidableEq

def tag : Token → Fin 6 | .bos => 1 | .bit0 => 2 | .bit1 => 3 | .eos => 4

def half {p : ℕ} (L : Layout p) (t : Token) : Vec p := unit (slot L 0) + unit (slot L (tag t))
def embed {p : ℕ} (L : Layout p) (t : Token) : Phys p := pair (half L t)

theorem raw_embed {p : ℕ} (L : Layout p) (t : Token) : raw L (embed L t) = 1 := by
  cases t <;> norm_num [raw, embed, half, pair, unit, pos, slot, tag, Fin.coe_ofNat_eq_mod]

theorem bos_embed {p : ℕ} (L : Layout p) (t : Token) : bos L (embed L t) = if t = .bos then 1 else 0 := by
  cases t <;> simp [bos, embed, half, pair, unit, pos, slot, tag, Fin.coe_ofNat_eq_mod]

theorem half_carrier {p : ℕ} (L : Layout p) (t : Token) : half L t (slot L 0) = 1 := by
  cases t <;> norm_num [half, unit, slot, tag, Fin.coe_ofNat_eq_mod]

theorem half_observation {p : ℕ} (L : Layout p) (t : Token) : half L t (slot L 5) = 0 := by
  cases t <;> norm_num [half, unit, slot, tag, Fin.coe_ofNat_eq_mod]

theorem bos_value {p : ℕ} (L : Layout p) (e : Bool) :
    (bornKV (head L e) (embed L .bos)).value (slot L 0) = 1 := by
  rw [born_value, bos_embed]
  simp [pulse]

theorem source_identity {p r : ℕ} (v : Vec p) : source 1 (0 : Matrix (Fin r) (Fin p) ℚ) 0 v = v := by
  funext i
  simp [source, qmul, Matrix.one_apply, apply_ite, ite_mul]

noncomputable def gainScale {p : ℕ} (eps K : ℚ) (c : ℝ) (v : Vec p) : ℝ :=
  scale eps (scale eps c v * (K : ℝ)) v

theorem gainScale_pos {p : ℕ} {eps K : ℚ} (heps : 0 < eps) (hK : 0 < K) {c : ℝ} (hc : 0 < c) (v : Vec p) :
    0 < gainScale eps K c v := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  exact scale_pos heps (mul_pos (scale_pos heps hc v) hK') v

theorem computation_identity_pair {p r : ℕ} (hp : 0 < p) {eps K : ℚ} (heps : 0 < eps) (hK : 0 < K)
    {c : ℝ} (hc : 0 < c) (v : Vec p) :
    computationBlock eps K 1 (0 : Matrix (Fin r) (Fin p) ℚ) 0 (c • pair v) = gainScale eps K c v • pair v := by
  rw [computationBlock_pair hp heps hK _ _ _ hc, source_identity]
  simp only [nextScale, source_identity, gainScale]

/-- A supplied raw prefix has BOS exactly once at position zero. Other positions
may contain bit0, bit1 or EOS. This includes the standard BOS,w,EOS prompt. -/
theorem prefill_formula {p r n : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (seed : Phys p)
    (tokens : Fin (n + 1) → Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    (Prefill.prefill [parameters (r := r) L eps K heps] seed (fun j => embed L (tokens j))).hidden =
      computationBlock eps K 1 (0 : Matrix (Fin r) (Fin p) ℚ) 0
        (embed L (tokens (Fin.last n)) + fingerprint n • pair (unit (slot L 5))) := by
  rw [Prefill.prefill_hidden]
  let x : Fin (n + 1) → Phys p := fun j => embed L (tokens j)
  change AttentionBlock.full (parameters L eps K heps) (AttentionPrefix.extend x) n = _
  have hx : AttentionPrefix.extend x n = x (Fin.last n) := AttentionPrefix.extend_at x (Fin.last n)
  have hr : raw L (AttentionPrefix.extend x n) = 1 := by rw [hx]; exact raw_embed L _
  have hb : ∀ j ≤ n, bos L (AttentionPrefix.extend x j) = if j = 0 then 1 else 0 := by
    intro j hj
    have hlt : j < n + 1 := Nat.lt_succ_iff.mpr hj
    simp only [AttentionPrefix.extend, dif_pos hlt]
    change bos L (embed L (tokens ⟨j, hlt⟩)) = _
    simp only [bos_embed, ht]
  rw [raw_block L eps K heps _ n hr hb, hx]

/-- Both complete normalizations preserve the fingerprint-to-carrier ratio.
The exact common scale retains both square roots through gainScale. -/
theorem prefill_paired {p r n : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K) (seed : Phys p)
    (tokens : Fin (n + 1) → Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ c : ℝ, 0 < c ∧
      (Prefill.prefill [parameters (r := r) L eps K heps] seed (fun j => embed L (tokens j))).hidden =
        c • pair (half L (tokens (Fin.last n)) + fingerprint n • unit (slot L 5)) := by
  let v := half L (tokens (Fin.last n)) + fingerprint n • unit (slot L 5)
  refine ⟨gainScale eps K 1 v, gainScale_pos heps hK (by norm_num) v, ?_⟩
  rw [prefill_formula L eps K heps seed tokens ht]
  have he : embed L (tokens (Fin.last n)) + fingerprint n • pair (unit (slot L 5)) = (1 : ℝ) • pair v := by
    funext i
    cases i <;> simp [v, embed, pair, mul_neg, add_comm]
  rw [he]
  exact computation_identity_pair (p := p) (r := r) (c := 1) (by have := L.room; omega) heps hK (by norm_num) v

theorem observation_invariant {p r n : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K) (seed : Phys p)
    (tokens : Fin (n + 1) → Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    let out := (Prefill.prefill [parameters (r := r) L eps K heps] seed (fun j => embed L (tokens j))).hidden
    ∃ c : ℝ, 0 < c ∧ out (pos L 0) = c ∧ out (pos L 5) = c * fingerprint n ∧
      out (pos L 5) / out (pos L 0) = fingerprint n := by
  dsimp only
  obtain ⟨c, hc, he⟩ := prefill_paired (r := r) L eps K heps hK seed tokens ht
  have h0 : (half L (tokens (Fin.last n)) + fingerprint n • unit (slot L 5)) (slot L 0) = 1 := by
    have hne : slot L 0 ≠ slot L 5 := by norm_num [slot, Fin.coe_ofNat_eq_mod]
    simp [half_carrier, unit, hne]
  have h5 : (half L (tokens (Fin.last n)) + fingerprint n • unit (slot L 5)) (slot L 5) = fingerprint n := by
    simp [half_observation, unit]
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · simp only [he, pos, Pi.smul_apply, smul_eq_mul, pair_inl, h0, mul_one]
  · simp only [he, pos, Pi.smul_apply, smul_eq_mul, pair_inl, h5]
  · simp only [he, pos, Pi.smul_apply, smul_eq_mul, pair_inl, h0, h5, mul_one]
    field_simp

theorem observation_positive {p r n : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K) (seed : Phys p)
    (tokens : Fin (n + 1) → Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (hn : 0 < n) :
    0 < (Prefill.prefill [parameters (r := r) L eps K heps] seed (fun j => embed L (tokens j))).hidden (pos L 5) := by
  obtain ⟨c, hc, _, ho, _⟩ := observation_invariant (r := r) L eps K heps hK seed tokens ht
  rw [ho]
  exact mul_pos hc (fingerprint_pos hn)

theorem inactive_attention {p t : ℕ} (L : Layout p) (past : Cache t p) (x : Phys p) (hx : raw L x = 0) :
    attention (head L true) past x = attention (head L false) past x := by
  unfold attention
  rw [born_same]
  simp [query_eq, hx]

/-- Both heads have the same birth KV for every input, not just raw tokens.
Their cache equality is maintained by actual append on every later call. -/
theorem write_equal {p r t : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (past : AttentionBlock.History 2 t p) (x : Phys p) (hp : past 1 = past 0) :
    (AttentionBlock.step (parameters (r := r) L eps K heps) past x).2 1 =
      (AttentionBlock.step (parameters (r := r) L eps K heps) past x).2 0 := by
  change appendKV (past 1) (bornKV (head L true) x) = appendKV (past 0) (bornKV (head L false) x)
  rw [hp, born_same]

theorem prefill_heads_equal {p r n : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (seed : Phys p) (x : Fin n → Phys p) :
    (Prefill.prefill [parameters (r := r) L eps K heps] seed x).caches.1 1 =
      (Prefill.prefill [parameters (r := r) L eps K heps] seed x).caches.1 0 := by
  rw [Prefill.prefill_caches]
  rfl

/-- No old KV is deleted or zeroed. Equal queries on identical complete caches
cancel through the actual nonzero output matrix before the first LN. -/
theorem inactive_block {p r t : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (past : AttentionBlock.History 2 t p) (x : Phys p) (hp : past 1 = past 0) (hx : raw L x = 0) :
    (AttentionBlock.step (parameters (r := r) L eps K heps) past x).1 =
      computationBlock eps K 1 (0 : Matrix (Fin r) (Fin p) ℚ) 0 x := by
  change AttentionBlock.finish (parameters L eps K heps) x (fun a => attention _ (past a) x) = _
  rw [finish_eq]
  simp only [parameters, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [hp, inactive_attention L _ x hx]
  simp

theorem inactive_paired {p r t : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : AttentionBlock.History 2 t p) {c : ℝ} (hc : 0 < c) (v : Vec p)
    (hp : past 1 = past 0) (hx : raw L (c • pair v) = 0) :
    (AttentionBlock.step (parameters (r := r) L eps K heps) past (c • pair v)).1 = gainScale eps K c v • pair v := by
  rw [inactive_block L eps K heps past _ hp hx]
  exact computation_identity_pair (by have := L.room; omega) heps hK hc v

theorem inactive_zero_coordinate {p r t : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : AttentionBlock.History 2 t p) {c : ℝ} (hc : 0 < c) (v : Vec p)
    (hp : past 1 = past 0) (hx : raw L (c • pair v) = 0) (i : Fin p) (hi : v i = 0) :
    (AttentionBlock.step (parameters (r := r) L eps K heps) past (c • pair v)).1 (.inl i) = 0 ∧
    (AttentionBlock.step (parameters (r := r) L eps K heps) past (c • pair v)).1 (.inr i) = 0 := by
  rw [inactive_paired L eps K heps hK past hc v hp hx]
  simp [pair_inl, pair_inr, hi]

end Coconut.BosProtocol
