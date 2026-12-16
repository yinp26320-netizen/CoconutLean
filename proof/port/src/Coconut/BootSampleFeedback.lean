import Coconut.BootSampleNetwork

/-! Initialization and idle conditions are derived from raw prefill in the
same network used for every complete hidden feedback position. -/
namespace Coconut.BootSampleFeedback

open SampleSlots BootSampleSlots BootSampleNetwork SampleFeedback

noncomputable def state {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (k : ℕ) :
    FeedbackPrefix.State (network L eps K c theta heps) (n + 1 + k) :=
  Prefill.continueRun (network L eps K c theta heps)
    (Prefill.prefill (network L eps K c theta heps) seed (fun j => BosProtocol.embed L.base.base.reader.base (tokens j))) k

theorem simulation {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (v : Vec p)
    (hv : SampleCommit.Idle L v) (hr : Initialization.Ready L.base.base v) (h0 : v (reg L 0) = 1)
    (hb : v (boot L) = 0) {a : ℝ} (ha : 0 < a) (hi : initial.hidden = a • pair v) (k : ℕ) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps) initial k).hidden = b • pair (sourceRun L theta v k) ∧
      EqualHeads L eps K c theta heps (Prefill.continueRun (network L eps K c theta heps) initial k).caches := by
  induction k with
  | zero => exact ⟨a, ha, hi, hh⟩
  | succ k ih =>
    obtain ⟨b, hp, he, hc⟩ := ih
    obtain ⟨d, hd, hout⟩ := pass_sample L eps K c theta heps hK _ hc _
      (source_ready L theta v hv hr k) (source_idle L theta v hv k)
      ((source_reg L theta v hv k 0).trans h0) ((source_keeps_boot L theta v k).trans hb) hp
    refine ⟨d, hd, ?_, ?_⟩
    · rw [continue_hidden, he]
      exact hout
    · rw [continue_cache]
      exact pass_heads L eps K c theta heps _ _ hc

/-- No supplied initialized hidden, Idle predicate, scale, snapshot or cache
agreement premise remains. Only the raw prompt's unique BOS shape is supplied. -/
theorem raw_simulation {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (k : ℕ) :
    ∃ b : ℝ, 0 < b ∧ (state L eps K c theta heps seed tokens k).hidden =
      b • pair (sourceRun L theta (BootTransition.profile L.base c (BosRead.fingerprint n) true) k) := by
  obtain ⟨a, ha, hi⟩ := prefill_profile L eps K c theta heps hK seed tokens ht
  obtain ⟨hv, hr, h0, _, _, _⟩ := SampleHandoff.entry_conditions L c n
  have hb : BootTransition.profile L.base c (BosRead.fingerprint n) true (boot L) = 0 :=
    BootTransition.profile_boot L.base c _ true
  obtain ⟨b, hp, he, _⟩ := simulation L eps K c theta heps hK _
    (continue_heads L eps K c theta heps seed _ 0) _ hv hr h0 hb ha hi k
  exact ⟨b, hp, he⟩

theorem raw_ready {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (k : ℕ) :
    ∃ w : Vec p, Initialization.Ready L.base.base w ∧ (state L eps K c theta heps seed tokens k).hidden = pair w := by
  obtain ⟨b, _, he⟩ := raw_simulation L eps K c theta heps hK seed tokens ht k
  obtain ⟨hv, hr, _, _, _, _⟩ := SampleHandoff.entry_conditions L c n
  refine ⟨b • sourceRun L theta (BootTransition.profile L.base c (BosRead.fingerprint n) true) k,
    Initialization.ready_smul L.base.base b _ (source_ready L theta _ hv hr k), ?_⟩
  rw [he, pair_smul]

theorem raw_idle {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (k : ℕ) (j : Fin 17) (hj : 9 ≤ j.val ∧ j.val ≤ 14) :
    (state L eps K c theta heps seed tokens k).hidden (.inl (reg L j)) = 0 := by
  obtain ⟨b, _, he⟩ := raw_simulation L eps K c theta heps hK seed tokens ht k
  have hv := SampleHandoff.profile_idle L c (BosRead.fingerprint n)
  rw [he]
  change b * sourceRun L theta _ k (reg L j) = 0
  rw [source_reg L theta _ hv k j, hv j hj, mul_zero]

theorem generated_birth_zero {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (k : ℕ) (head : Fin 2) :
    let s := state L eps K c theta heps seed tokens k
    let kv := (CausalNetwork.pass (network L eps K c theta heps) s.caches s.hidden).2.2.1 head (Fin.last (n + 1 + k))
    kv.key = 0 ∧ kv.value = 0 := by
  dsimp only
  obtain ⟨w, hw, he⟩ := raw_ready L eps K c theta heps hK seed tokens ht k
  have hh : EqualHeads L eps K c theta heps (state L eps K c theta heps seed tokens k).caches :=
    continue_heads L eps K c theta heps seed (fun j => BosProtocol.embed L.base.base.reader.base (tokens j)) k
  rw [he]
  change let y := (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps) _ (pair w)).1
    let kv := (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base.base eps K c heps) _ y).2 head (Fin.last (n + 1 + k))
    kv.key = 0 ∧ kv.value = 0
  rw [ReaderPadding.bos_step_extra (s := 0),
    ReadoutFeedback.first_ready L.base.base eps K heps hK _ hh.1 w hw]
  dsimp only
  rw [ReaderPadding.initial_step_zero, InitProtocol.step_birth, ← pair_smul]
  exact ReadoutFeedback.ready_birth_zero L.base.base _ (Initialization.ready_smul L.base.base _ w hw) _

/-- Exact first length decision for every valid raw prefix with at least two
tokens. Both feedback positions use the same 44-block network and its caches. -/
theorem raw_first_two {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (hn : 1 ≤ n) :
    ∃ b : ℝ, 0 < b ∧
      (∀ j : Fin 4, (state L eps K c (23 / 100) heps seed tokens 2).hidden (.inl (pc L j)) =
        b * (if j = SampleFlow.target (decide (n ≤ 2)) then 1 else 0)) ∧
      (state L eps K c (23 / 100) heps seed tokens 2).hidden (.inl (bit L)) = b * SampleFlow.boolReal (decide (n ≤ 2)) ∧
      (∀ i : Fin p, NoPELayout.workStart L.base ≤ i.val →
        (state L eps K c (23 / 100) heps seed tokens 2).hidden (.inl i) = 0) := by
  obtain ⟨b, hp, he⟩ := raw_simulation L eps K c (23 / 100) heps hK seed tokens ht 2
  obtain ⟨_, _, _, hc, hb, hu⟩ := SampleHandoff.entry_conditions L c n
  obtain ⟨_, _, hcontrol, hbit⟩ := first_two_source L _ hn (SampleProtected.control_of_full L _ 0 hc) hb hu
  refine ⟨b, hp, ?_, ?_, ?_⟩
  · intro j
    rw [he]
    change b * sourceRun L (23 / 100) _ 2 (pc L j) = _
    rw [hcontrol j]
  · rw [he]
    change b * sourceRun L (23 / 100) _ 2 (bit L) = _
    rw [hbit]
  · intro i hi
    rw [he]
    change b * SampleCommit.finish L _ _ i = 0
    rw [SampleCommit.finish_work L _ _ i hi, mul_zero]

/-- The two physical outputs each have one active coordinate in the entire
allocated control region, including BOOT and all unused controls. -/
theorem raw_first_two_global {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (hn : 1 ≤ n) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ i : Fin p, 24 ≤ i.val → i.val < NoPELayout.digitalStart L.base →
        (state L eps K c (23 / 100) heps seed tokens 1).hidden (.inl i) = a * (if i = pc L 1 then 1 else 0)) ∧
      (state L eps K c (23 / 100) heps seed tokens 1).hidden (.inl (bit L)) = a * SampleFlow.boolReal (decide (n ≤ 2)) ∧
      (∀ i : Fin p, 24 ≤ i.val → i.val < NoPELayout.digitalStart L.base →
        (state L eps K c (23 / 100) heps seed tokens 2).hidden (.inl i) =
          b * (if i = pc L (SampleFlow.target (decide (n ≤ 2))) then 1 else 0)) := by
  obtain ⟨a, ha, hea⟩ := raw_simulation L eps K c (23 / 100) heps hK seed tokens ht 1
  obtain ⟨b, hb, heb⟩ := raw_simulation L eps K c (23 / 100) heps hK seed tokens ht 2
  obtain ⟨_, _, _, hc, hbit, hu⟩ := SampleHandoff.entry_conditions L c n
  obtain ⟨h1, h2⟩ := first_two_full_control L _ hn hc hbit hu
  obtain ⟨_, hbread, _, _⟩ := first_two_source L _ hn (SampleProtected.control_of_full L _ 0 hc) hbit hu
  refine ⟨a, b, ha, hb, ?_, ?_, ?_⟩
  · intro i hlo hhi
    rw [hea]
    change a * sourceRun L (23 / 100) _ 1 i = _
    rw [h1 i hlo hhi]
  · rw [hea]
    change a * sourceRun L (23 / 100) _ 1 (bit L) = _
    rw [hbread]
  · intro i hlo hhi
    rw [heb]
    change b * sourceRun L (23 / 100) _ 2 i = _
    rw [h2 i hlo hhi]

/-- The same positive carrier scales digital stacks and shadows throughout
feedback. The runtime neither decodes nor rescales these coordinates. -/
theorem raw_protected {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (k : ℕ) :
    ∃ b : ℝ, 0 < b ∧
      (∀ j : Fin L.base.digitalCount,
        (state L eps K c theta heps seed tokens k).hidden (.inl (NoPELayout.digital L.base j)) =
          b * BootTransition.profile L.base c (BosRead.fingerprint n) true (NoPELayout.digital L.base j)) ∧
      (∀ j : Fin L.base.shadowCount,
        (state L eps K c theta heps seed tokens k).hidden (.inl (NoPELayout.shadow L.base j)) =
          b * BootTransition.profile L.base c (BosRead.fingerprint n) true (NoPELayout.shadow L.base j)) := by
  obtain ⟨b, hb, he⟩ := raw_simulation L eps K c theta heps hK seed tokens ht k
  refine ⟨b, hb, ?_, ?_⟩
  · intro j
    rw [he]
    change b * sourceRun L theta _ k (NoPELayout.digital L.base j) = _
    rw [source_digital]
  · intro j
    rw [he]
    change b * sourceRun L theta _ k (NoPELayout.shadow L.base j) = _
    rw [source_shadow]

end Coconut.BootSampleFeedback
