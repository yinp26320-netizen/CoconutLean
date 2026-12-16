import Coconut.BootNetwork

/-! Whole-hidden feedback of the six-block BOOT handoff fragment. Cleanup is
proved on its actual reachable outputs; prompt KV retains the birth values
computed before cleanup. LENGTH execution is not implemented in this fragment. -/
namespace Coconut.BootFeedback

open BootTransition BootNetwork Initialization

theorem prefill_ready {p n : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) :
    ∃ w : Vec p, Ready L.base w ∧
      (Prefill.prefill (network L eps K c heps) seed (fun j => BosProtocol.embed L.base.reader.base (tokens j))).hidden = pair w := by
  change ∃ w, Ready L.base w ∧ feedback (CausalNetwork.pass (network L eps K c heps)
    (Prefill.prefill (network L eps K c heps) seed
      (fun j : Fin n => BosProtocol.embed L.base.reader.base (tokens j.castSucc))).caches
      (pair (BosProtocol.half L.base.reader.base (tokens (Fin.last n))))).1 = pair w
  exact pass_ready L eps K c heps hK _ _

theorem continue_ready {p n : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (k : ℕ) :
    ∃ w : Vec p, Ready L.base w ∧
      (Prefill.continueRun (network L eps K c heps)
        (Prefill.prefill (network L eps K c heps) seed (fun j => BosProtocol.embed L.base.reader.base (tokens j))) k).hidden = pair w := by
  induction k with
  | zero => exact prefill_ready L eps K c heps hK seed tokens
  | succ k ih =>
    obtain ⟨v, _, hv⟩ := ih
    simp only [Prefill.continueRun, FeedbackPrefix.advance, feedback]
    rw [hv]
    exact pass_ready L eps K c heps hK _ v

theorem continue_heads {p n : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (seed : Phys p) (x : Fin n → Phys p) (k : ℕ) :
    let cs := (Prefill.continueRun (network L eps K c heps) (Prefill.prefill (network L eps K c heps) seed x) k).caches
    cs.1 1 = cs.1 0 ∧ cs.2.1 1 = cs.2.1 0 := by
  dsimp only
  rw [Prefill.continue_caches]
  exact ⟨rfl, rfl⟩

/-- Current KV is still written before reading. Its zero value at generated
positions follows from the actual cleaned feedback and the actual first block. -/
theorem generated_birth_zero {p n : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (k : ℕ) (a : Fin 2) :
    let s := Prefill.continueRun (network L eps K c heps)
      (Prefill.prefill (network L eps K c heps) seed (fun j => BosProtocol.embed L.base.reader.base (tokens j))) k
    let kv := (CausalNetwork.pass (network L eps K c heps) s.caches s.hidden).2.2.1 a (Fin.last (n + 1 + k))
    kv.key = 0 ∧ kv.value = 0 := by
  dsimp only
  obtain ⟨v, hv, he⟩ := continue_ready L eps K c heps hK seed tokens k
  rw [he]
  change let y := (AttentionBlock.step (BosRead.parameters (r := 2) L.base.reader.base eps K heps) _ (pair v)).1
    let kv := (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base eps K c heps) _ y).2 a (Fin.last (n + 1 + k))
    kv.key = 0 ∧ kv.value = 0
  rw [ReaderPadding.bos_step_extra (s := 0),
    ReadoutFeedback.first_ready L.base eps K heps hK _ (continue_heads L eps K c heps seed _ k).1 v hv]
  dsimp only
  rw [ReaderPadding.initial_step_zero, InitProtocol.step_birth, ← pair_smul]
  exact ReadoutFeedback.ready_birth_zero L.base _ (ready_smul L.base _ v hv) _

theorem prefill_birth_at {p n : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin n → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (a : Fin 2) (j : Fin n) :
    (Prefill.prefill (network L eps K c heps) seed
      (fun b => BosProtocol.embed L.base.reader.base (tokens b))).caches.2.1 a j =
      bornKV (EosRead.head L.base.reader (a ≠ 0))
        (BosBounds.kappa p eps K j.val • pair (BosBounds.profile L.base.reader.base (tokens j) j.val)) := by
  rw [Prefill.prefill_caches]
  change bornKV ((ReaderPadding.initial (r := 2) L.base eps K c heps).heads a)
    (AttentionBlock.full (BosRead.parameters (r := 2) L.base.reader.base eps K heps)
      (AttentionPrefix.extend (fun b => BosProtocol.embed L.base.reader.base (tokens b))) j.val) = _
  rw [ReaderPadding.bos_full_extra (s := 0), ReadoutFeedback.first_full_raw_at L.base eps K heps hK tokens ht j]
  by_cases ha : a = 0 <;> simp [ReaderPadding.initial, EosRead.parameters, ha]

/-- Every raw prompt entry retains its nonzero reading table after adding the
four downstream blocks and any number of actual full-hidden feedback steps. -/
theorem raw_birth_frozen {p n : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin n → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (k : ℕ) (a : Fin 2) (j : Fin n) :
    (Prefill.continueRun (network L eps K c heps)
      (Prefill.prefill (network L eps K c heps) seed (fun b => BosProtocol.embed L.base.reader.base (tokens b))) k).caches.2.1
      a (j.castAdd k) = bornKV (EosRead.head L.base.reader (a ≠ 0))
        (BosBounds.kappa p eps K j.val • pair (BosBounds.profile L.base.reader.base (tokens j) j.val)) := by
  have hh := Prefill.prompt_frozen (network L eps K c heps) seed
    (fun b => BosProtocol.embed L.base.reader.base (tokens b)) k ⟨1, by change 1 < 6; decide⟩ a j
  change (Prefill.continueRun (network L eps K c heps)
      (Prefill.prefill (network L eps K c heps) seed (fun b => BosProtocol.embed L.base.reader.base (tokens b))) k).caches.2.1
      a (j.castAdd k) = (Prefill.prefill (network L eps K c heps) seed
        (fun b => BosProtocol.embed L.base.reader.base (tokens b))).caches.2.1 a j at hh
  rw [hh, prefill_birth_at L eps K c heps hK seed tokens ht a j]

/-- A positive common scale is a proof witness, never a feedback field. -/
theorem prefill_handoff {p n : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ a : ℝ, 0 < a ∧
      (Prefill.prefill (network L eps K c heps) seed (fun j => BosProtocol.embed L.base.reader.base (tokens j))).hidden =
        a • pair (profile L c (BosRead.fingerprint n) true) := by
  refine ⟨_, ?_, BootNetwork.prefill_formula L eps K c heps hK seed tokens ht⟩
  exact Groups.runScale_pos eps K heps hK _
    (nextScale_pos heps hK _ _ _ (BosBounds.kappa_pos heps hK n) _) _

theorem handoff_ready {p : ℕ} (L : BootTransition.Layout p) (c : ℚ) (n : ℕ) :
    Ready L.base (profile L c (BosRead.fingerprint n) true) := by
  rw [← run_profile L c (BosRead.fingerprint n) false]
  exact run_ready L _ (ReadoutFeedback.boot_ready L.base c n)

/-- The unimplemented LENGTH entry is stationary in this handoff fragment.
This is only a boundary invariant, not execution of the length subprogram. -/
theorem pass_handoff {p t : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c heps) t)
    (hh : past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ (CausalNetwork.pass (network L eps K c heps) past
      (a • pair (profile L c (BosRead.fingerprint n) true))).1 =
        b • pair (profile L c (BosRead.fingerprint n) true) := by
  let v := profile L c (BosRead.fingerprint n) true
  have hv : Ready L.base v := handoff_ready L c n
  have hraw : BosRead.raw L.base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw L.base _ (ready_smul L.base _ v hv)
  have hc : v (slot L.base 9) = 0 := by
    exact profile_front L c (BosRead.fingerprint n) true 9
  change ∃ b, 0 < b ∧ (CausalNetwork.pass (tail L eps K heps (groups L)) past.2.2
    (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base eps K c heps) past.2.1
      (AttentionBlock.step (BosRead.parameters (r := 2) L.base.reader.base eps K heps) past.1 (a • pair v)).1).1).1 = b • pair v
  rw [BosProtocol.inactive_paired L.base.reader.base eps K heps hK _ ha v hh.1 hraw,
    ReaderPadding.initial_step_zero,
    ReadoutFeedback.inactive_initialized L.base eps K c heps hK _ hh.2 v hv hc
      (BosProtocol.gainScale_pos heps hK ha v),
    tail_profile L eps K c heps hK _
      (BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ha v) v)]
  exact ⟨_, Groups.runScale_pos eps K heps hK _
    (BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ha v) v) _, rfl⟩

theorem continue_handoff {p n : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (k : ℕ) :
    ∃ a : ℝ, 0 < a ∧
      (Prefill.continueRun (network L eps K c heps)
        (Prefill.prefill (network L eps K c heps) seed (fun j => BosProtocol.embed L.base.reader.base (tokens j))) k).hidden =
        a • pair (profile L c (BosRead.fingerprint n) true) := by
  induction k with
  | zero => exact prefill_handoff L eps K c heps hK seed tokens ht
  | succ k ih =>
    obtain ⟨a, ha, he⟩ := ih
    simp only [Prefill.continueRun, FeedbackPrefix.advance, feedback]
    rw [he]
    exact pass_handoff L eps K c heps hK _ (continue_heads L eps K c heps seed _ k) n ha

end Coconut.BootFeedback
