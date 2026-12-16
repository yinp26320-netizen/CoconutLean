import Coconut.InitProtocol

/-! Reachable raw cleanup for the two actual reading blocks, including finite
prompt prefill followed by complete-hidden feedback. The downstream interpreter
is not part of this two-block network. No runtime scale or logical state is added. -/
namespace Coconut.ReadoutFeedback

open Initialization

def network {p : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) : CausalNetwork.Network p 2 p 0 :=
  [BosRead.parameters L.reader.base eps K heps, parameters L eps K c heps]

theorem fixed_depth {p : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) :
    (network L eps K c heps).length = 2 := rfl

/-- Arbitrary paired inputs stay paired through the first block, regardless of
history or whether its raw query is active. This retains both actual LNs. -/
theorem first_paired {p t : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : AttentionBlock.History 2 t p) (v : Vec p) :
    ∃ w : Vec p, (AttentionBlock.step (BosRead.parameters (r := 0) L.reader.base eps K heps) past (pair v)).1 = pair w := by
  let B := BosRead.parameters (r := 0) L.reader.base eps K heps
  let a : Fin 2 → Vec p := fun j => attention (B.heads j) (past j) (pair v)
  let z := v + (a 1 (BosRead.slot L.reader.base 0) - a 0 (BosRead.slot L.reader.base 0)) •
    BosRead.unit (BosRead.slot L.reader.base 5)
  refine ⟨BosProtocol.gainScale eps K 1 z • z, ?_⟩
  change AttentionBlock.finish B (pair v) a = _
  rw [BosRead.finish_eq]
  have hz : pair v + (a 1 (BosRead.slot L.reader.base 0) - a 0 (BosRead.slot L.reader.base 0)) •
      pair (BosRead.unit (BosRead.slot L.reader.base 5)) = (1 : ℝ) • pair z := by
    funext i
    cases i <;> simp [z, pair, mul_neg, add_comm]
  rw [hz, BosProtocol.computation_identity_pair (by have := L.room; omega) heps hK (by norm_num), pair_smul]

theorem pass_ready {p t : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c heps) t) (v : Vec p) :
    ∃ w : Vec p, Ready L w ∧ (CausalNetwork.pass (network L eps K c heps) past (pair v)).1 = pair w := by
  obtain ⟨u, hu⟩ := first_paired L eps K heps hK past.1 v
  change ∃ w, Ready L w ∧ (AttentionBlock.step (parameters L eps K c heps) past.2.1
    (AttentionBlock.step (BosRead.parameters L.reader.base eps K heps) past.1 (pair v)).1).1 = pair w
  rw [hu]
  exact InitProtocol.step_ready L eps K c heps hK past.2.1 u

/-- Every nonempty raw prompt ends in a genuinely cleaned hidden vector. No
constraint on its seed, BOS uniqueness, or prior raw flags is needed for cleanup. -/
theorem prefill_ready {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) :
    ∃ w : Vec p, Ready L w ∧
      (Prefill.prefill (network L eps K c heps) seed (fun j => BosProtocol.embed L.reader.base (tokens j))).hidden = pair w := by
  change ∃ w, Ready L w ∧ feedback (CausalNetwork.pass (network L eps K c heps)
    (Prefill.prefill (network L eps K c heps) seed
      (fun j : Fin n => BosProtocol.embed L.reader.base (tokens j.castSucc))).caches
      (pair (BosProtocol.half L.reader.base (tokens (Fin.last n))))).1 = pair w
  exact pass_ready L eps K c heps hK _ _

theorem continue_ready {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (k : ℕ) :
    ∃ w : Vec p, Ready L w ∧
      (Prefill.continueRun (network L eps K c heps)
        (Prefill.prefill (network L eps K c heps) seed (fun j => BosProtocol.embed L.reader.base (tokens j))) k).hidden = pair w := by
  induction k with
  | zero => exact prefill_ready L eps K c heps hK seed tokens
  | succ k ih =>
    obtain ⟨v, _, hv⟩ := ih
    change ∃ w, Ready L w ∧ feedback (CausalNetwork.pass (network L eps K c heps) _ _).1 = pair w
    rw [hv]
    exact pass_ready L eps K c heps hK _ v

theorem ready_raw {p : ℕ} (L : Layout p) (v : Vec p) (hv : Ready L v) :
    BosRead.raw L.reader.base (pair v) = 0 := by
  have hz (i : Fin 6) (hi : 1 ≤ i.val ∧ i.val ≤ 4) : v (BosRead.slot L.reader.base i) = 0 :=
    hv.1 _ (by simpa [BosRead.slot] using And.intro hi.1 (le_trans hi.2 (by decide)))
  simp only [BosRead.raw, BosRead.pos, pair_inl,
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide)]
  norm_num

theorem first_ready {p t : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : AttentionBlock.History 2 t p) (hp : past 1 = past 0) (v : Vec p) (hv : Ready L v) :
    (AttentionBlock.step (BosRead.parameters (r := 0) L.reader.base eps K heps) past (pair v)).1 =
      BosProtocol.gainScale eps K 1 v • pair v := by
  simpa using BosProtocol.inactive_paired (c := 1) L.reader.base eps K heps hK past (by norm_num) v hp
    (by simpa using ready_raw L v hv)

/-- Both heads have equal caches along the actual multi-layer prefill/feedback
execution because their birth projections coincide at every past position. -/
theorem continue_heads {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (seed : Phys p) (x : Fin n → Phys p) (k : ℕ) :
    let cs := (Prefill.continueRun (network L eps K c heps) (Prefill.prefill (network L eps K c heps) seed x) k).caches
    cs.1 1 = cs.1 0 ∧ cs.2.1 1 = cs.2.1 0 := by
  dsimp only
  rw [Prefill.continue_caches]
  exact ⟨rfl, rfl⟩

theorem ready_birth_zero {p : ℕ} (L : Layout p) (v : Vec p) (hv : Ready L v) (h : Bool) :
    (bornKV (EosRead.head L.reader h) (pair v)).key = 0 ∧
      (bornKV (EosRead.head L.reader h) (pair v)).value = 0 := by
  apply EosSources.generated_zero L.reader h (pair v)
  all_goals apply hv.1
  all_goals norm_num [EosRead.pos, EosRead.slot, Fin.coe_ofNat_eq_mod]

/-- This zero birth is derived from the actual previous output and first block.
It is not an imposed condition on four coordinates. Current KV is still appended. -/
theorem generated_birth_zero {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (k : ℕ) (a : Fin 2) :
    let s := Prefill.continueRun (network L eps K c heps)
      (Prefill.prefill (network L eps K c heps) seed (fun j => BosProtocol.embed L.reader.base (tokens j))) k
    let kv := (CausalNetwork.pass (network L eps K c heps) s.caches s.hidden).2.2.1 a (Fin.last (n + 1 + k))
    kv.key = 0 ∧ kv.value = 0 := by
  dsimp only
  obtain ⟨v, hv, he⟩ := continue_ready L eps K c heps hK seed tokens k
  rw [he]
  change let y := (AttentionBlock.step (BosRead.parameters (r := 0) L.reader.base eps K heps) _ (pair v)).1
    let kv := (AttentionBlock.step (parameters L eps K c heps) _ y).2 a (Fin.last (n + 1 + k))
    kv.key = 0 ∧ kv.value = 0
  rw [first_ready L eps K heps hK _ (continue_heads L eps K c heps seed _ k).1 v hv]
  dsimp only
  rw [InitProtocol.step_birth, ← pair_smul]
  exact ready_birth_zero L _ (ready_smul L _ v hv) _

theorem first_full_raw {p n : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    AttentionBlock.full (BosRead.parameters (r := 0) L.reader.base eps K heps)
      (AttentionPrefix.extend (fun j => BosProtocol.embed L.reader.base (tokens j))) n =
      BosBounds.kappa p eps K n • pair (BosBounds.profile L.reader.base (tokens (Fin.last n)) n) := by
  have he := BosBounds.prefill_exact_scale (r := 0) L.reader.base eps K heps hK (0 : Phys p) tokens ht
  rw [Prefill.prefill_hidden] at he
  exact he

/-- Initialization of the final supplied token is connected to the complete
two-block cached prefill, not just to a separately supplied source vector. -/
theorem prefill_formula {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    (Prefill.prefill (network L eps K c heps) seed (fun j => BosProtocol.embed L.reader.base (tokens j))).hidden =
      nextScale eps K (matrix L c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 (BosBounds.kappa p eps K n)
        (BosBounds.profile L.reader.base (tokens (Fin.last n)) n) •
          pair (InitProtocol.bootState L c (BosRead.fingerprint n)) := by
  rw [Prefill.prefill_hidden, CausalNetwork.prefix_eq_full]
  let y := AttentionBlock.full (BosRead.parameters (r := 0) L.reader.base eps K heps)
    (AttentionPrefix.extend (fun j => BosProtocol.embed L.reader.base (tokens j)))
  change AttentionBlock.full (parameters L eps K c heps) y n = _
  have hh := AttentionBlock.step_history (parameters L eps K c heps) y n
  have he : y n = BosBounds.kappa p eps K n • pair (BosBounds.profile L.reader.base (tokens (Fin.last n)) n) :=
    first_full_raw L eps K heps hK tokens ht
  have hf := congrArg Prod.fst hh
  change (AttentionBlock.step (parameters L eps K c heps) (AttentionBlock.history (parameters L eps K c heps) y n) (y n)).1 =
    AttentionBlock.full (parameters L eps K c heps) y n at hf
  rw [← hf, he]
  exact InitProtocol.raw_step L eps K c heps hK _ rfl _ n (BosBounds.kappa_pos heps hK n)

/-- The cache retains raw input KV even though the same position's second FFN
has now cleared those coordinates in its outgoing hidden vector. -/
theorem prefill_raw_birth {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (a : Fin 2) :
    (Prefill.prefill (network L eps K c heps) seed
      (fun j => BosProtocol.embed L.reader.base (tokens j))).caches.2.1 a (Fin.last n) =
      bornKV (EosRead.head L.reader (a ≠ 0))
        (BosBounds.kappa p eps K n • pair (BosBounds.profile L.reader.base (tokens (Fin.last n)) n)) := by
  rw [Prefill.prefill_caches]
  change bornKV ((parameters L eps K c heps).heads a)
    (AttentionBlock.full (BosRead.parameters (r := 0) L.reader.base eps K heps)
      (AttentionPrefix.extend (fun j => BosProtocol.embed L.reader.base (tokens j))) n) = _
  rw [first_full_raw L eps K heps hK tokens ht]
  by_cases ha : a = 0 <;> simp [parameters, EosRead.parameters, ha]

theorem boot_ready {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) :
    Ready L (InitProtocol.bootState L c (BosRead.fingerprint n)) := by
  rw [← InitProtocol.update_profile L c .eos n]
  exact update_ready L c _

theorem boot_capture {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) :
    InitProtocol.bootState L c (BosRead.fingerprint n) (slot L 9) = 0 := by
  rw [← InitProtocol.update_profile L c .eos n]
  have hb : slot L 9 ≠ boot L := by
    have hh := boot_large L
    intro h
    have he := congrArg Fin.val h
    norm_num [slot, EosRead.slot, Fin.coe_ofNat_eq_mod] at he
    omega
  have hd : slot L 9 ≠ constant L := by
    have hh := constant_large L
    intro h
    have he := congrArg Fin.val h
    norm_num [slot, EosRead.slot, Fin.coe_ofNat_eq_mod] at he
    omega
  rw [update_preserved L c _ (slot L 9) (by right; norm_num [slot, EosRead.slot, Fin.coe_ofNat_eq_mod]) hb hd]
  exact InitProtocol.profile_capture_zero L .eos n

/-- Proof-side recurrence for the actual common scale. It is not a runtime
field, a reset, a decoder, or an extra feedback operation. -/
noncomputable def bootScale {p : ℕ} (L : Layout p) (eps K c : ℚ) (n : ℕ) : ℕ → ℝ
  | 0 => nextScale eps K (matrix L c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 (BosBounds.kappa p eps K n)
      (BosBounds.profile L.reader.base .eos n)
  | k + 1 => BosProtocol.gainScale eps K
      (BosProtocol.gainScale eps K (bootScale L eps K c n k) (InitProtocol.bootState L c (BosRead.fingerprint n)))
      (InitProtocol.bootState L c (BosRead.fingerprint n))

theorem bootScale_pos {p : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K) (n k : ℕ) :
    0 < bootScale L eps K c n k := by
  induction k with
  | zero => exact nextScale_pos heps hK _ _ _ (BosBounds.kappa_pos heps hK n) _
  | succ k ih => exact BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ih _) _

theorem inactive_initialized {p t : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : AttentionBlock.History 2 t p) (hp : past 1 = past 0) (v : Vec p) (hv : Ready L v)
    (hc : v (slot L 9) = 0) {a : ℝ} (ha : 0 < a) :
    (AttentionBlock.step (parameters L eps K c heps) past (a • pair v)).1 = BosProtocol.gainScale eps K a v • pair v := by
  rw [InitProtocol.inactive_step L eps K c heps past _ hp (by change a * v (slot L 9) = 0; rw [hc, mul_zero])]
  rw [computationBlock_pair (by have := L.room; omega) heps hK _ _ _ ha, source_eq, update_of_ready L c v hv]
  simp only [nextScale, source_eq, update_of_ready L c v hv, BosProtocol.gainScale]

/-- A nonempty BOS,...,EOS prompt initializes once. Every subsequent complete
hidden feedback through these two blocks retains its exact BOOT profile. The
interpreter's BOOT-to-length transition belongs to downstream blocks, not here. -/
theorem continue_boot {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (heos : tokens (Fin.last n) = .eos) (k : ℕ) :
    (Prefill.continueRun (network L eps K c heps)
      (Prefill.prefill (network L eps K c heps) seed (fun j => BosProtocol.embed L.reader.base (tokens j))) k).hidden =
      bootScale L eps K c n k • pair (InitProtocol.bootState L c (BosRead.fingerprint n)) := by
  induction k with
  | zero => simpa only [Prefill.continueRun, bootScale, heos] using prefill_formula L eps K c heps hK seed tokens ht
  | succ k ih =>
    let v := InitProtocol.bootState L c (BosRead.fingerprint n)
    have hv : Ready L v := boot_ready L c n
    change (AttentionBlock.step (parameters L eps K c heps) _
      (AttentionBlock.step (BosRead.parameters (r := 0) L.reader.base eps K heps) _ _).1).1 = _
    rw [ih]
    have hraw : BosRead.raw L.reader.base (bootScale L eps K c n k • pair v) = 0 := by
      rw [← pair_smul]
      exact ready_raw L _ (ready_smul L _ v hv)
    rw [BosProtocol.inactive_paired L.reader.base eps K heps hK _ (bootScale_pos L eps K c heps hK n k)
      v (continue_heads L eps K c heps seed _ k).1 hraw]
    exact inactive_initialized L eps K c heps hK _ (continue_heads L eps K c heps seed _ k).2
      v hv (boot_capture L c n) (BosProtocol.gainScale_pos heps hK (bootScale_pos L eps K c heps hK n k) v)

theorem snapshot_ratio {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (heos : tokens (Fin.last n) = .eos) (k : ℕ) :
    let out := (Prefill.continueRun (network L eps K c heps)
      (Prefill.prefill (network L eps K c heps) seed (fun j => BosProtocol.embed L.reader.base (tokens j))) k).hidden
    0 < out (.inl (slot L 0)) ∧ out (.inl (slot L 7)) / out (.inl (slot L 0)) = BosRead.fingerprint n := by
  dsimp only
  rw [continue_boot L eps K c heps hK seed tokens ht heos k]
  simp only [Pi.smul_apply, smul_eq_mul, pair_inl, InitProtocol.boot_carrier, InitProtocol.boot_snapshot, mul_one]
  exact ⟨bootScale_pos L eps K c heps hK n k,
    mul_div_cancel_left₀ _ (ne_of_gt (bootScale_pos L eps K c heps hK n k))⟩

theorem first_full_raw_at {p n : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (tokens : Fin n → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (j : Fin n) :
    AttentionBlock.full (BosRead.parameters (r := 0) L.reader.base eps K heps)
      (AttentionPrefix.extend (fun a => BosProtocol.embed L.reader.base (tokens a))) j.val =
      BosBounds.kappa p eps K j.val • pair (BosBounds.profile L.reader.base (tokens j) j.val) := by
  let ts : Fin (j.val + 1) → BosProtocol.Token := fun a => tokens ⟨a.val, by have := a.isLt; have := j.isLt; omega⟩
  have ht' : ∀ a, ts a = .bos ↔ a.val = 0 := fun a => ht _
  have he := first_full_raw L eps K heps hK ts ht'
  have hh : AttentionBlock.full (BosRead.parameters (r := 0) L.reader.base eps K heps)
      (AttentionPrefix.extend (fun a => BosProtocol.embed L.reader.base (tokens a))) j.val =
      AttentionBlock.full (BosRead.parameters (r := 0) L.reader.base eps K heps)
      (AttentionPrefix.extend (fun a => BosProtocol.embed L.reader.base (ts a))) j.val := by
    apply AttentionBlock.full_causal
    intro k hk
    have hn : k < n := lt_of_le_of_lt hk j.isLt
    have hj : k < j.val + 1 := by omega
    simp [AttentionPrefix.extend, hn, hj, ts]
  rw [hh, he]
  rfl

theorem prefill_birth_at {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin n → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (a : Fin 2) (j : Fin n) :
    (Prefill.prefill (network L eps K c heps) seed
      (fun b => BosProtocol.embed L.reader.base (tokens b))).caches.2.1 a j =
      bornKV (EosRead.head L.reader (a ≠ 0))
        (BosBounds.kappa p eps K j.val • pair (BosBounds.profile L.reader.base (tokens j) j.val)) := by
  rw [Prefill.prefill_caches]
  change bornKV ((parameters L eps K c heps).heads a)
    (AttentionBlock.full (BosRead.parameters (r := 0) L.reader.base eps K heps)
      (AttentionPrefix.extend (fun b => BosProtocol.embed L.reader.base (tokens b))) j.val) = _
  rw [first_full_raw_at L eps K heps hK tokens ht j]
  by_cases ha : a = 0 <;> simp [parameters, EosRead.parameters, ha]

/-- All raw BOS/bit/EOS entries retain the exact nonzero source table at their
birth scales, despite later cleanup and arbitrarily many whole-hidden feedbacks. -/
theorem raw_birth_frozen {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin n → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (k : ℕ) (a : Fin 2) (j : Fin n) :
    (Prefill.continueRun (network L eps K c heps)
      (Prefill.prefill (network L eps K c heps) seed (fun b => BosProtocol.embed L.reader.base (tokens b))) k).caches.2.1
      a (j.castAdd k) = bornKV (EosRead.head L.reader (a ≠ 0))
        (BosBounds.kappa p eps K j.val • pair (BosBounds.profile L.reader.base (tokens j) j.val)) := by
  have hh := Prefill.prompt_frozen (network L eps K c heps) seed
    (fun b => BosProtocol.embed L.reader.base (tokens b)) k ⟨1, by change 1 < 2; decide⟩ a j
  change (Prefill.continueRun (network L eps K c heps)
      (Prefill.prefill (network L eps K c heps) seed (fun b => BosProtocol.embed L.reader.base (tokens b))) k).caches.2.1
      a (j.castAdd k) = (Prefill.prefill (network L eps K c heps) seed
        (fun b => BosProtocol.embed L.reader.base (tokens b))).caches.2.1 a j at hh
  rw [hh, prefill_birth_at L eps K c heps hK seed tokens ht a j]

end Coconut.ReadoutFeedback
