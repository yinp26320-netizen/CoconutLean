import Coconut.SeedInitialized

/-! The initialized subspace is reached and preserved by the actual enlarged
network, for every feedback position. No program-state or clock bound is used.
The statement deliberately concerns cleanup, not arbitrary program correctness. -/
namespace Coconut.SeedTrajectory

open SeedSlots

theorem tail_ready {p t : ℕ} (L : SampleSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (gs : List (Groups.Group p 2))
    (hg : ∀ v, Initialization.Ready L.base.base v → Initialization.Ready L.base.base (Groups.run gs v))
    (past : CausalNetwork.Caches (BootSampleNetwork.withTail L eps K c heps gs) t) (v : Vec p) :
    ∃ w, Initialization.Ready L.base.base w ∧
      (CausalNetwork.pass (BootSampleNetwork.withTail L eps K c heps gs) past (pair v)).1 = pair w := by
  obtain ⟨u,hu⟩ := ReadoutFeedback.first_paired L.base.base eps K heps hK past.1 v
  obtain ⟨z,hz,he⟩ := InitProtocol.step_ready L.base.base eps K c heps hK past.2.1 u
  refine ⟨Groups.runScale eps K gs 1 z • Groups.run gs z,
    Initialization.ready_smul L.base.base _ _ (hg z hz),?_⟩
  change (CausalNetwork.pass (BootNetwork.tail L.base eps K heps gs) past.2.2
    (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base.base eps K c heps) past.2.1
      (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps) past.1 (pair v)).1).1).1 = _
  rw [ReaderPadding.bos_step_extra (s := 0),hu,ReaderPadding.initial_step_zero,he,BootNetwork.tail_pass]
  have hp : 0 < p := by have := L.base.base.room; omega
  simpa only [one_smul,pair_smul] using Groups.runBlocks_pair hp eps K heps hK gs (c := 1) (by norm_num) z

theorem pass_ready {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (SeedNetwork.network L eps K c theta heps) t) (v : Vec p) :
    ∃ w, Initialization.Ready (nl L).base w ∧
      (CausalNetwork.pass (SeedNetwork.network L eps K c theta heps) past (pair v)).1 = pair w :=
  tail_ready (sl L) eps K c heps hK (SeedCommit.groups L theta) (SeedInitialized.groups_ready L theta) past v

theorem paired_prefill {p H d r n : ℕ} (bs : CausalNetwork.Network p H d r) (P : Vec p → Prop)
    (hp : ∀ t (past : CausalNetwork.Caches bs t) v, ∃ w, P w ∧ (CausalNetwork.pass bs past (pair v)).1 = pair w)
    (seed : Phys p) (x : Fin (n+1) → Vec p) :
    ∃ w, P w ∧ (Prefill.prefill bs seed (fun j => pair (x j))).hidden = pair w := by
  change ∃ w, P w ∧ feedback (CausalNetwork.pass bs
    (Prefill.prefill bs seed (fun j : Fin n => pair (x j.castSucc))).caches (pair (x (Fin.last n)))).1 = pair w
  exact hp n _ _

theorem paired_continue {p H d r n : ℕ} (bs : CausalNetwork.Network p H d r) (P : Vec p → Prop)
    (hp : ∀ t (past : CausalNetwork.Caches bs t) v, ∃ w, P w ∧ (CausalNetwork.pass bs past (pair v)).1 = pair w)
    (initial : FeedbackPrefix.State bs n) (hi : ∃ w, P w ∧ initial.hidden = pair w) (k : ℕ) :
    ∃ w, P w ∧ (Prefill.continueRun bs initial k).hidden = pair w := by
  induction k with
  | zero => exact hi
  | succ k ih =>
    obtain ⟨v,_,hv⟩ := ih
    rw [SampleFeedback.continue_hidden,hv]
    exact hp _ _ v

theorem prefill_ready {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) :
    ∃ w, Initialization.Ready (nl L).base w ∧
      (Prefill.prefill (SeedNetwork.network L eps K c theta heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))).hidden = pair w :=
  paired_prefill _ _ (fun _ => pass_ready L eps K c theta heps hK) seed _

theorem continue_ready {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :
    ∃ w, Initialization.Ready (nl L).base w ∧
      (Prefill.continueRun (SeedNetwork.network L eps K c theta heps)
        (Prefill.prefill (SeedNetwork.network L eps K c theta heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) k).hidden = pair w :=
  paired_continue _ _ (fun _ => pass_ready L eps K c theta heps hK) _
    (prefill_ready L eps K c theta heps hK seed tokens) k

theorem read_ready {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :
    ∃ w, Initialization.Ready (nl L).base w ∧
      CaptureScale.readInput L eps K c theta heps
        (Prefill.continueRun (SeedNetwork.network L eps K c theta heps)
          (Prefill.prefill (SeedNetwork.network L eps K c theta heps) seed
            (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) k) = pair w := by
  obtain ⟨v,hv,he⟩ := continue_ready L eps K c theta heps hK seed tokens k
  have hh := SeedNetwork.continue_heads L eps K c theta heps seed
    (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j)) k
  refine ⟨BosProtocol.gainScale eps K 1 v • v,Initialization.ready_smul (nl L).base _ v hv,?_⟩
  rw [CaptureScale.readInput,he,ReaderPadding.bos_step_extra (s := 0),
    ReadoutFeedback.first_ready (nl L).base eps K heps hK _ hh.1 v hv,pair_smul]

end Coconut.SeedTrajectory
