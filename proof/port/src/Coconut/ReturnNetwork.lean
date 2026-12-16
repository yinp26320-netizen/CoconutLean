import Coconut.ReturnCompatible

/-! Both real readers and the controlled capture/restore tail in one fixed
network. Every theorem uses this network's own caches. Source compatibility
is proved by the actual gates; no physical scale or old cache is transported. -/
namespace Coconut.ReturnNetwork

open ReadySlots SampleSlots WaitClock WaitState

def network {p : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) : CausalNetwork.Network p 2 p 2 :=
  BootSampleNetwork.withTail (SeedSlots.sl L.base) eps K c heps (ReturnCommit.groups L theta)

theorem fixed_depth {p : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) :
    (network L eps K c theta heps).length = 8 * SeedSlots.width L.base + 51 := by
  simp [network, BootSampleNetwork.withTail, BootNetwork.tail, ReturnCommit.fixed_groups]

def EqualHeads {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t) : Prop :=
  past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0

theorem pass_heads {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t) (x : Phys p)
    (hh : EqualHeads L eps K c theta heps past) :
    EqualHeads L eps K c theta heps (CausalNetwork.pass (network L eps K c theta heps) past x).2 := by
  refine ⟨BosProtocol.write_equal ((SeedSlots.nl L.base)).base.reader.base eps K heps _ _ hh.1, ?_⟩
  change appendKV (past.2.1 1) (bornKV (EosRead.head ((SeedSlots.nl L.base)).base.reader true) _) =
    appendKV (past.2.1 0) (bornKV (EosRead.head ((SeedSlots.nl L.base)).base.reader false) _)
  rw [hh.2]
  rfl

theorem pass_old {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (v : Vec p)
    (hr : Initialization.Ready ((SeedSlots.nl L.base)).base v) (hi : SampleCommit.Idle (SeedSlots.sl L.base) v)
    (hb : Box v) (h0 : v (reg (SeedSlots.sl L.base) 0) = 1) (hR : v (ready (SeedSlots.rl L.base)) = 0) (hq : PrepareCompile.Quiet (SeedSlots.pl L.base) v)
    (h13 : v (SeedSlots.pc L.base 13) = 0) (h14 : v (SeedSlots.pc L.base 14) = 0)
    (hflags : ∀ k, v (ReturnOrdinary.flag L k) = 0)
    {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).1 =
      b • pair (BootSampleCommit.step (SeedSlots.sl L.base) theta v) := by
  obtain ⟨b, hp, he⟩ := WaitNetwork.reading_tail (SeedSlots.sl L.base) eps K c heps hK (ReturnCommit.groups L theta) past hh v hr (hi 9 (by decide)) ha
  rw [ReturnCommit.compiled_off L theta v hb h0 (fun k => Or.inl ⟨hflags k,hi 10 (by decide)⟩),
    SeedCompile.compatible L.base theta v hi hb h0 hR h13 h14,
    PrepareCompile.compiled_old (SeedSlots.pl L.base) theta v hi hb h0 hR hq] at he
  exact ⟨b, hp, he⟩

theorem pass_ready {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (m : ℕ) (v : Vec p)
    (hv : ReadyNetwork.Prepared (SeedSlots.rl L.base) m v) (hb : Box v)
    (hf : PrepareData.Control (SeedSlots.pl L.base) v 7) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).1 =
      b • pair (ReadyReset.reset (SeedSlots.rl L.base) v) := by
  obtain ⟨b, hp, he⟩ := WaitNetwork.reading_tail (SeedSlots.sl L.base) eps K c heps hK (ReturnCommit.groups L theta) past hh v hv.initialized hv.capture_zero ha
  rw [ReturnCompatible.ready_off L theta v hv hb hf,SeedSuppression.compiled_ready L.base theta v hb hv.carrier hv.branch hv.waiting hv.clock] at he
  exact ⟨b, hp, he⟩

theorem pass_wait {p t m : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (v : Vec p) (hv : Waiting (SeedSlots.sl L.base) m v)
    {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).1 =
      b • pair (step (SeedSlots.sl L.base) v) := by
  obtain ⟨b, hp, he⟩ := WaitNetwork.reading_tail (SeedSlots.sl L.base) eps K c heps hK (ReturnCommit.groups L theta) past hh v hv.ready hv.capture ha
  rw [ReturnCompatible.wait_off L theta v hv,SeedSuppression.compiled_wait L.base theta v hv] at he
  exact ⟨b, hp, he⟩

theorem continue_heads {p n : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (seed : Phys p) (x : Fin n → Phys p) (k : ℕ) :
    EqualHeads L eps K c theta heps
      (Prefill.continueRun (network L eps K c theta heps) (Prefill.prefill (network L eps K c theta heps) seed x) k).caches := by
  unfold EqualHeads
  rw [Prefill.continue_caches]
  exact ⟨rfl, rfl⟩

theorem pass_birth_zero {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (v : Vec p) (hr : Initialization.Ready ((SeedSlots.nl L.base)).base v)
    {a : ℝ} (ha : 0 < a) (head : Fin 2) :
    let kv := (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).2.2.1 head (Fin.last t)
    kv.key = 0 ∧ kv.value = 0 := by
  have hraw : BosRead.raw ((SeedSlots.nl L.base)).base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw ((SeedSlots.nl L.base)).base _ (Initialization.ready_smul ((SeedSlots.nl L.base)).base _ v hr)
  change let y := (AttentionBlock.step (BosRead.parameters (r := 2) ((SeedSlots.nl L.base)).base.reader.base eps K heps) past.1 (a • pair v)).1
    let kv := (AttentionBlock.step (ReaderPadding.initial (r := 2) ((SeedSlots.nl L.base)).base eps K c heps) past.2.1 y).2 head (Fin.last t)
    kv.key = 0 ∧ kv.value = 0
  rw [BosProtocol.inactive_paired ((SeedSlots.nl L.base)).base.reader.base eps K heps hK _ ha v hh.1 hraw]
  dsimp only
  rw [ReaderPadding.initial_step_zero, InitProtocol.step_birth, ← pair_smul]
  exact ReadoutFeedback.ready_birth_zero ((SeedSlots.nl L.base)).base _ (Initialization.ready_smul ((SeedSlots.nl L.base)).base _ v hr) _

theorem old_frozen {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t) (k : ℕ)
    (i : Fin (network L eps K c theta heps).length) (head : Fin 2) (j : Fin t) :
    CausalNetwork.cacheAt (network L eps K c theta heps)
      (Prefill.continueRun (network L eps K c theta heps) initial k).caches i head (j.castAdd k) =
        CausalNetwork.cacheAt (network L eps K c theta heps) initial.caches i head j :=
  SampleFeedback.old_frozen _ initial k i head j

theorem pass_phase {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (k : Fin 5) (v : Vec p)
    (hv : PrepareData.State (SeedSlots.pl L.base) (PrepareSlots.phase k) v) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).1 =
      b • pair (PrepareSource.target (SeedSlots.pl L.base) k v) := by
  obtain ⟨b, hp, he⟩ := WaitNetwork.reading_tail (SeedSlots.sl L.base) eps K c heps hK (ReturnCommit.groups L theta) past hh v hv.initialized (hv.idle 9 (by decide)) ha
  rw [ReturnCompatible.state_off L theta v _ hv (by fin_cases k <;> decide),SeedCompile.compiled_phase L.base theta v k hv] at he
  exact ⟨b, hp, he⟩

theorem pass_setup {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (v : Vec p)
    (hv : PrepareData.State (SeedSlots.pl L.base) 13 v)  {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).1 =
      b • pair (SeedSource.setup L.base v) := by
  obtain ⟨b, hp, he⟩ := WaitNetwork.reading_tail (SeedSlots.sl L.base) eps K c heps hK (ReturnCommit.groups L theta) past hh v hv.initialized (hv.idle 9 (by decide)) ha
  rw [ReturnCompatible.state_off L theta v 13 hv (by decide),SeedCompile.compiled_setup L.base theta v hv] at he
  exact ⟨b, hp, he⟩

theorem pass_advance {p t m : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (v : Vec p)
    (hv : PrepareData.State (SeedSlots.pl L.base) 14 v) (hn : v (SeedSlots.counter L.base) = SeedCounter.code (m + 1)) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).1 =
      b • pair (SeedSource.advance L.base v) := by
  obtain ⟨b, hp, he⟩ := WaitNetwork.reading_tail (SeedSlots.sl L.base) eps K c heps hK (ReturnCommit.groups L theta) past hh v hv.initialized (hv.idle 9 (by decide)) ha
  rw [ReturnCompatible.state_off L theta v 14 hv (by decide),SeedCompile.compiled_advance L.base theta v hv hn] at he
  exact ⟨b, hp, he⟩

theorem pass_finish {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps past) (v : Vec p)
    (hv : PrepareData.State (SeedSlots.pl L.base) 14 v) (hn : v (SeedSlots.counter L.base) = 0) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ (CausalNetwork.pass (network L eps K c theta heps) past (a • pair v)).1 =
      b • pair (SeedSource.finish L.base v) := by
  obtain ⟨b, hp, he⟩ := WaitNetwork.reading_tail (SeedSlots.sl L.base) eps K c heps hK (ReturnCommit.groups L theta) past hh v hv.initialized (hv.idle 9 (by decide)) ha
  rw [ReturnCompatible.state_off L theta v 14 hv (by decide),SeedCompile.compiled_finish L.base theta v hv hn] at he
  exact ⟨b, hp, he⟩

theorem example_sizes (eps K c theta : ℚ) (heps : 0 < eps) :
    (network ReturnTail.exampleLayout eps K c theta heps).length = 763 ∧
    Fintype.card (Fin 400 ⊕ Fin 400) = 800 ∧ Fintype.card (Hidden 400 2) = 802 := by
  refine ⟨?_, by simp, by simp [Hidden]⟩
  rw [fixed_depth]
  rfl

end Coconut.ReturnNetwork
