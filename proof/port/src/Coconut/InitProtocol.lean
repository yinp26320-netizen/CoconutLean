import Coconut.Initialization

/-! Actual second-block execution of the initialization matrix. The observations
are produced before both full normalizations; the matrix retains them exactly.
Raw KV is born from the incoming vector before this matrix clears raw and u. -/
namespace Coconut.InitProtocol

open Initialization

def bootState {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) : Vec p :=
  BosRead.unit (slot L 0) + BosRead.unit (slot L 6) + f • BosRead.unit (slot L 7) +
    BosRead.unit (boot L) + (c : ℝ) • BosRead.unit (constant L)

theorem update_profile {p : ℕ} (L : Layout p) (c : ℚ) (t : BosProtocol.Token) (n : ℕ) :
    update L c (BosBounds.profile L.reader.base t n) = bootState L c (BosRead.fingerprint n) := by
  have hb := boot_large L
  have hd := constant_large L
  have hbd : (boot L).val ≠ (constant L).val := by
    intro he
    exact boot_ne_constant L (Fin.ext he)
  funext i
  by_cases h0 : i.val = 0
  all_goals by_cases h1 : i.val = 1
  all_goals by_cases h2 : i.val = 2
  all_goals by_cases h3 : i.val = 3
  all_goals by_cases h4 : i.val = 4
  all_goals by_cases h5 : i.val = 5
  all_goals try omega
  all_goals by_cases h6 : i.val = 6
  all_goals try omega
  all_goals by_cases h7 : i.val = 7
  all_goals try omega
  all_goals by_cases hboot : i.val = (boot L).val
  all_goals try omega
  all_goals by_cases hconst : i.val = (constant L).val
  all_goals try omega
  all_goals have hclear : (1 ≤ i.val ∧ i.val ≤ 5) ↔ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  all_goals cases t <;>
    simp only [update, BosBounds.profile, BosProtocol.half, BosProtocol.tag, bootState,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, BosRead.unit, slot, EosRead.slot,
      BosRead.slot, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    norm_num at * <;> simp_all

theorem boot_carrier {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) : bootState L c f (slot L 0) = 1 := by
  have hb := boot_large L
  have hd := constant_large L
  simp only [bootState, Pi.add_apply, Pi.smul_apply, smul_eq_mul, BosRead.unit,
    slot, EosRead.slot, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  norm_num
  split_ifs <;> simp_all <;> omega

theorem boot_snapshot {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) : bootState L c f (slot L 7) = f := by
  have hb := boot_large L
  have hd := constant_large L
  simp only [bootState, Pi.add_apply, Pi.smul_apply, smul_eq_mul, BosRead.unit,
    slot, EosRead.slot, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  norm_num
  split_ifs <;> simp_all <;> omega

theorem observations_outside {p : ℕ} (L : Layout p) (a : Fin 2 → Vec p) (i : Fin p)
    (h15 : i.val ≠ 15) (h16 : i.val ≠ 16) : EosRead.observations L.reader a i = 0 := by
  simp [EosRead.observations, BosRead.unit, Fin.ext_iff, EosRead.slot, Fin.coe_ofNat_eq_mod, h15, h16]

theorem observations_ready {p : ℕ} (L : Layout p) (a : Fin 2 → Vec p) : Ready L (EosRead.observations L.reader a) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    exact observations_outside L a i (by omega) (by omega)
  · rw [observations_outside L a (slot L 6) (by norm_num [slot, EosRead.slot, Fin.coe_ofNat_eq_mod]) (by norm_num [slot, EosRead.slot, Fin.coe_ofNat_eq_mod]),
        observations_outside L a (slot L 0) (by norm_num [slot, EosRead.slot]) (by norm_num [slot, EosRead.slot])]

theorem ready_add_observations {p : ℕ} (L : Layout p) (v : Vec p) (hv : Ready L v) (a : Fin 2 → Vec p) :
    Ready L (v + EosRead.observations L.reader a) := by
  have ho := observations_ready L a
  refine ⟨?_, ?_⟩
  · intro i hi
    simp [hv.1 i hi, ho.1 i hi]
  · simp only [Pi.add_apply, hv.2, ho.2]

theorem update_add_observations {p : ℕ} (L : Layout p) (c : ℚ) (v : Vec p) (a : Fin 2 → Vec p) :
    update L c (v + EosRead.observations L.reader a) = update L c v + EosRead.observations L.reader a := by
  rw [← matrix_apply, qmul_add, matrix_apply, matrix_apply, update_of_ready L c _ (observations_ready L a)]

theorem finish_paired {p : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (v : Vec p) (a : Fin 2 → Vec p) :
    AttentionBlock.finish (parameters L eps K c heps) (pair v) a =
      nextScale eps K (matrix L c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 1
        (v + EosRead.observations L.reader a) • pair (update L c v + EosRead.observations L.reader a) := by
  rw [parameters, EosRead.finish_paired L.reader eps K heps hK, source_eq, update_add_observations]

/-- No raw-zero premise: arbitrary paired input and arbitrary past caches are
cleared by the implemented FFN, after the actual inclusive attention read. -/
theorem step_ready {p t : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : AttentionBlock.History 2 t p) (v : Vec p) :
    ∃ w : Vec p, Ready L w ∧ (AttentionBlock.step (parameters L eps K c heps) past (pair v)).1 = pair w := by
  let a : Fin 2 → Vec p := fun j => attention ((parameters L eps K c heps).heads j) (past j) (pair v)
  let s := nextScale eps K (matrix L c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 1 (v + EosRead.observations L.reader a)
  refine ⟨s • (update L c v + EosRead.observations L.reader a),
    ready_smul L s _ (ready_add_observations L _ (update_ready L c v) a), ?_⟩
  change AttentionBlock.finish (parameters L eps K c heps) (pair v) a = _
  rw [finish_paired L eps K c heps hK, pair_smul]

/-- Once initialized, the same FFN preserves every persistent register and the
newly read observations; the two LayerNorm scales remain explicit. -/
theorem finish_initialized {p : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (v : Vec p) (hv : Ready L v) (a : Fin 2 → Vec p) :
    AttentionBlock.finish (parameters L eps K c heps) (pair v) a =
      nextScale eps K (matrix L c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 1
        (v + EosRead.observations L.reader a) • pair (v + EosRead.observations L.reader a) := by
  rw [finish_paired L eps K c heps hK, update_of_ready L c v hv]

theorem step_carrier {p t : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : AttentionBlock.History 2 t p) (v : Vec p) (hv : 0 < v (slot L 0)) :
    0 < (AttentionBlock.step (parameters L eps K c heps) past (pair v)).1 (.inl (slot L 0)) := by
  change 0 < AttentionBlock.finish (parameters L eps K c heps) (pair v) _ _
  rw [finish_paired L eps K c heps hK]
  simp only [Pi.smul_apply, smul_eq_mul, pair_inl, Pi.add_apply, update_carrier,
    observations_outside L _ (slot L 0) (by norm_num [slot, EosRead.slot]) (by norm_num [slot, EosRead.slot]), add_zero]
  exact mul_pos (nextScale_pos heps hK _ _ _ (by norm_num) _) hv

theorem inactive_step {p t : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (past : AttentionBlock.History 2 t p) (x : Phys p) (hp : past 1 = past 0)
    (hx : x (EosRead.pos L.reader 9) = 0) :
    (AttentionBlock.step (parameters L eps K c heps) past x).1 =
      computationBlock eps K (matrix L c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 x := by
  change AttentionBlock.finish (EosRead.parameters L.reader eps K heps (matrix L c) 0 0) x _ = _
  rw [EosRead.finish_eq]
  change computationBlock eps K (matrix L c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0
    (x + pair (EosRead.observations L.reader
      (fun a : Fin 2 => attention (if a = 0 then EosRead.head L.reader false else EosRead.head L.reader true) (past a) x))) = _
  simp only [EosRead.observations, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [hp, EosRead.inactive_attention L.reader _ x hx]
  have hz : pair (0 : Vec p) = 0 := by funext i; cases i <;> simp [pair]
  simp [hz]

theorem profile_capture_zero {p : ℕ} (L : Layout p) (t : BosProtocol.Token) (n : ℕ) :
    BosBounds.profile L.reader.base t n (slot L 9) = 0 := by
  cases t <;> norm_num [BosBounds.profile, BosProtocol.half, BosProtocol.tag,
    BosRead.unit, BosRead.slot, slot, EosRead.slot, Fin.coe_ofNat_eq_mod]

theorem raw_step {p t : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : AttentionBlock.History 2 t p) (hp : past 1 = past 0) (token : BosProtocol.Token) (n : ℕ)
    {a : ℝ} (ha : 0 < a) :
    (AttentionBlock.step (parameters L eps K c heps) past
      (a • pair (BosBounds.profile L.reader.base token n))).1 =
      nextScale eps K (matrix L c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 a
        (BosBounds.profile L.reader.base token n) • pair (bootState L c (BosRead.fingerprint n)) := by
  rw [inactive_step L eps K c heps past _ hp (by
    change a * BosBounds.profile L.reader.base token n (slot L 9) = 0
    rw [profile_capture_zero, mul_zero])]
  rw [computationBlock_pair (by have := L.room; omega) heps hK _ _ _ ha, source_eq, update_profile]

theorem step_birth {p t : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (past : AttentionBlock.History 2 t p) (x : Phys p) (a : Fin 2) :
    (AttentionBlock.step (parameters L eps K c heps) past x).2 a (Fin.last t) =
      bornKV (EosRead.head L.reader (a ≠ 0)) x := by
  rw [AttentionBlock.step_current]
  by_cases ha : a = 0 <;> simp [parameters, EosRead.parameters, ha]

/-- The nonzero EOS-reading formula remains valid after the actual initialized
FFN, not merely before it. Any preexisting observation is added to the new read;
no implicit reset or division is inserted. -/
theorem cached_capture_initialized {p : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (x : AttentionPrefix.Stream p) (n : ℕ) (e : Fin (n + 1)) (v : Vec p) (hx : x n = pair v)
    (hv : Ready L v) (hu : EosProtocol.UniqueEOS L.reader x n e)
    (heA : x e.val (EosRead.pos L.reader 3) = 0) (heB : x e.val (EosRead.pos L.reader 1) = 0) :
    let w := v + EosProtocol.observationVector L.reader x n e
    (AttentionBlock.step (parameters L eps K c heps)
      (AttentionBlock.history (parameters L eps K c heps) x n) (x n)).1 =
        nextScale eps K (matrix L c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 1 w • pair w := by
  dsimp only
  have ho := EosProtocol.observations_formula L.reader eps K heps (matrix L c)
    (0 : Matrix (Fin 0) (Fin p) ℚ) 0 x n e hu heA heB
  have hr : Ready L (v + EosProtocol.observationVector L.reader x n e) := by
    rw [← ho]
    exact ready_add_observations L v hv _
  rw [parameters, EosProtocol.cached_paired L.reader eps K heps hK (matrix L c) 0 0 x n e v hx hu heA heB,
    source_eq, update_of_ready L c _ hr]

end Coconut.InitProtocol
