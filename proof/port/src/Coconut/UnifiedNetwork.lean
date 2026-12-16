import Coconut.UnifiedCompile

/-! One fixed network contains BOOT/SAMPLE, READY and WAIT, with one pair of
readers, one clock pair, one ordinary group table and one final commit. -/
namespace Coconut.UnifiedNetwork

open ReadySlots SampleSlots WaitClock WaitState

def network {p : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) : CausalNetwork.Network p 2 p 2 :=
  BootSampleNetwork.withTail L.base.base eps K c heps (UnifiedCommit.groups L theta)

theorem fixed_depth {p : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) :
    (network L eps K c theta heps).length = width L.base + 44 := by
  simp [network, BootSampleNetwork.withTail, BootNetwork.tail, UnifiedCommit.fixed_groups]

def EqualHeads {p t : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t) : Prop :=
  past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0

theorem pass_heads {p t : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t) (x : Phys p)
    (hh : EqualHeads L eps K c theta heps past) :
    EqualHeads L eps K c theta heps (CausalNetwork.pass (network L eps K c theta heps) past x).2 := by
  refine ⟨BosProtocol.write_equal L.base.base.base.base.reader.base eps K heps _ _ hh.1, ?_⟩
  change appendKV (past.2.1 1) (bornKV (EosRead.head L.base.base.base.base.reader true) _) =
    appendKV (past.2.1 0) (bornKV (EosRead.head L.base.base.base.base.reader false) _)
  rw [hh.2]
  rfl

theorem pass_old {p t : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (v : Vec p)
    (hr : Initialization.Ready L.base.base.base.base v) (hi : SampleCommit.Idle L.base.base v)
    (hb : Box v) (h0 : v (reg L.base.base 0) = 1) (hR : v (ready L.base) = 0)
    {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).1 =
      b • pair (BootSampleCommit.step L.base.base theta v) := by
  obtain ⟨b, hp, he⟩ := WaitNetwork.reading_tail L.base.base eps K c heps hK (UnifiedCommit.groups L theta) past hh v hr (hi 9 (by decide)) ha
  rw [UnifiedCompile.compiled_old L theta v hi hb h0 hR] at he
  exact ⟨b, hp, he⟩

theorem pass_ready {p t : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (m : ℕ) (v : Vec p)
    (hv : ReadyNetwork.Prepared L.base m v) (hb : Box v) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).1 =
      b • pair (ReadyReset.reset L.base v) := by
  obtain ⟨b, hp, he⟩ := WaitNetwork.reading_tail L.base.base eps K c heps hK (UnifiedCommit.groups L theta) past hh v hv.initialized hv.capture_zero ha
  rw [UnifiedCompile.compiled_ready L theta v hb hv.carrier hv.branch hv.waiting hv.clock] at he
  exact ⟨b, hp, he⟩

theorem pass_wait {p t m : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (v : Vec p) (hv : Waiting L.base.base m v)
    {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).1 =
      b • pair (step L.base.base v) := by
  obtain ⟨b, hp, he⟩ := WaitNetwork.reading_tail L.base.base eps K c heps hK (UnifiedCommit.groups L theta) past hh v hv.ready hv.capture ha
  rw [UnifiedCompile.compiled_wait L theta v hv] at he
  exact ⟨b, hp, he⟩

theorem continue_heads {p n : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (seed : Phys p) (x : Fin n → Phys p) (k : ℕ) :
    EqualHeads L eps K c theta heps
      (Prefill.continueRun (network L eps K c theta heps) (Prefill.prefill (network L eps K c theta heps) seed x) k).caches := by
  unfold EqualHeads
  rw [Prefill.continue_caches]
  exact ⟨rfl, rfl⟩

theorem pass_birth_zero {p t : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (v : Vec p) (hr : Initialization.Ready L.base.base.base.base v)
    {a : ℝ} (ha : 0 < a) (head : Fin 2) :
    let kv := (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).2.2.1 head (Fin.last t)
    kv.key = 0 ∧ kv.value = 0 := by
  have hraw : BosRead.raw L.base.base.base.base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw L.base.base.base.base _ (Initialization.ready_smul L.base.base.base.base _ v hr)
  change let y := (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.base.base.reader.base eps K heps) past.1 (a • pair v)).1
    let kv := (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base.base.base.base eps K c heps) past.2.1 y).2 head (Fin.last t)
    kv.key = 0 ∧ kv.value = 0
  rw [BosProtocol.inactive_paired L.base.base.base.base.reader.base eps K heps hK _ ha v hh.1 hraw]
  dsimp only
  rw [ReaderPadding.initial_step_zero, InitProtocol.step_birth, ← pair_smul]
  exact ReadoutFeedback.ready_birth_zero L.base.base.base.base _ (Initialization.ready_smul L.base.base.base.base _ v hr) _

theorem old_frozen {p t : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t) (k : ℕ)
    (i : Fin (network L eps K c theta heps).length) (head : Fin 2) (j : Fin t) :
    CausalNetwork.cacheAt (network L eps K c theta heps)
      (Prefill.continueRun (network L eps K c theta heps) initial k).caches i head (j.castAdd k) =
        CausalNetwork.cacheAt (network L eps K c theta heps) initial.caches i head j :=
  SampleFeedback.old_frozen _ initial k i head j

def exampleLayout : UnifiedSlots.Layout 196 where
  base := {
    base := {
      base := {
        base := {
          reader := { base := ⟨by decide, 14, by decide⟩, room := by decide }
          states := 1
          controls := 11
          controls_ge := by decide
          room := by decide }
        digitalCount := 3
        digital_ge := by decide
        shadowCount := 1
        analogCount := 40
        analog_ge := by decide
        room := by decide }
      controls_ge := by decide
      work_ge := by decide }
    room := by decide }
  room := by decide

theorem example_sizes (eps K c theta : ℚ) (heps : 0 < eps) :
    (network exampleLayout eps K c theta heps).length = 124 ∧
    Fintype.card (Fin 196 ⊕ Fin 196) = 392 ∧ Fintype.card (Hidden 196 2) = 394 := by
  refine ⟨?_, by simp, by simp [Hidden]⟩
  rw [fixed_depth]
  rfl

end Coconut.UnifiedNetwork
