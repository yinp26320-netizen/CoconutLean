import Coconut.ReturnInitialized

/-! Initialization and raw-slot cleanup are established for all actual
feedback positions of the new full network, without a legal-phase premise. -/
namespace Coconut.ReturnTrajectory

open ReturnSlots

set_option maxHeartbeats 1000000

noncomputable def readInput {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (ReturnNetwork.network L eps K c theta heps) t) : Phys p :=
  (AttentionBlock.step (BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps) s.caches.1 s.hidden).1

noncomputable def outputs {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (ReturnNetwork.network L eps K c theta heps) t) : Fin 2 → Vec p :=
  fun h => attention ((Initialization.parameters (nl L).base eps K c heps).heads h)
    (s.caches.2.1 h) (readInput L eps K c theta heps s)

noncomputable def result {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (ReturnNetwork.network L eps K c theta heps) t) : Phys p :=
  (AttentionBlock.step (ReaderPadding.initial (r := 2) (nl L).base eps K c heps)
    s.caches.2.1 (readInput L eps K c theta heps s)).1

theorem reading_tail {p t : ℕ} (L : SampleSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (gs : List (Groups.Group p 2))
    (past : CausalNetwork.Caches (BootSampleNetwork.withTail L eps K c heps gs) t) (x : Phys p) :
    (CausalNetwork.pass (BootSampleNetwork.withTail L eps K c heps gs) past x).1 =
      Groups.runBlocks eps K gs
        (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base.base eps K c heps) past.2.1
          (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps) past.1 x).1).1 := by
  change (CausalNetwork.pass (BootNetwork.tail L.base eps K heps gs) past.2.2 _).1 = _
  exact BootNetwork.tail_pass L.base eps K heps gs past.2.2 _

theorem pass_tail {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (ReturnNetwork.network L eps K c theta heps) t) :
    (CausalNetwork.pass (ReturnNetwork.network L eps K c theta heps) s.caches s.hidden).1 =
      Groups.runBlocks eps K (ReturnCommit.groups L theta) (result L eps K c theta heps s) :=
  reading_tail (sl L) eps K c heps (ReturnCommit.groups L theta) s.caches s.hidden

theorem pass_ready {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (ReturnNetwork.network L eps K c theta heps) t) (v : Vec p) :
    ∃ w, Initialization.Ready (nl L).base w ∧
      (CausalNetwork.pass (ReturnNetwork.network L eps K c theta heps) past (pair v)).1 = pair w :=
  SeedTrajectory.tail_ready (sl L) eps K c heps hK (ReturnCommit.groups L theta) (ReturnInitialized.groups_ready L theta) past v
theorem prefill_ready {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) :
    ∃ w, Initialization.Ready (nl L).base w ∧
      (Prefill.prefill (ReturnNetwork.network L eps K c theta heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))).hidden = pair w :=
  SeedTrajectory.paired_prefill _ _ (fun _ => pass_ready L eps K c theta heps hK) seed _

theorem continue_ready {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :
    ∃ w, Initialization.Ready (nl L).base w ∧
      (Prefill.continueRun (ReturnNetwork.network L eps K c theta heps)
        (Prefill.prefill (ReturnNetwork.network L eps K c theta heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) k).hidden = pair w :=
  SeedTrajectory.paired_continue _ _ (fun _ => pass_ready L eps K c theta heps hK) _
    (prefill_ready L eps K c theta heps hK seed tokens) k

theorem read_ready {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :
    ∃ w, Initialization.Ready (nl L).base w ∧
      readInput L eps K c theta heps
        (Prefill.continueRun (ReturnNetwork.network L eps K c theta heps)
          (Prefill.prefill (ReturnNetwork.network L eps K c theta heps) seed
            (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) k) = pair w := by
  obtain ⟨v,hv,he⟩ := continue_ready L eps K c theta heps hK seed tokens k
  have hh := ReturnNetwork.continue_heads L eps K c theta heps seed
    (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j)) k
  refine ⟨BosProtocol.gainScale eps K 1 v • v,Initialization.ready_smul (nl L).base _ v hv,?_⟩
  rw [readInput,he,ReaderPadding.bos_step_extra (s := 0),
    ReadoutFeedback.first_ready (nl L).base eps K heps hK _ hh.1 v hv,pair_smul]

end Coconut.ReturnTrajectory
