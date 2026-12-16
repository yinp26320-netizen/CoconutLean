import Coconut.DispatchMergeCommit

/-! One new fixed full network contains both real readers and the merged
ordinary table with one Fend. Its caches are its own indexed runtime state.
The old-source compatibility below is logical compatibility, not an equality
between caches or physical scales of two different networks. Raw-prefill
reachability and a uniform gain budget are separate obligations. -/
namespace Coconut.DispatchMergeNetwork

open ReturnSlots


def network {p : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) :
    CausalNetwork.Network p 2 p 2 :=
  BootSampleNetwork.withTail (sl L) eps K c heps (DispatchMergeCommit.groups L theta q)

def EqualHeads {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (past : CausalNetwork.Caches (network L eps K c theta q heps) t) : Prop :=
  past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0


theorem groups_length {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) :
    (DispatchMergeCommit.groups L theta q).length ≤ 9*width L+50 := by
  have ho := ReturnCommit.fixed_groups L theta
  rw [ReturnBudget.decomposition] at ho
  simp only [List.length_append,List.length_singleton] at ho
  have hn := DispatchMergeOrdinary.fixed_length L (DispatchMergeCommit.radius L theta) q
  simp only [DispatchMergeCommit.groups,DispatchMergeCommit.selectedPrefix,
    List.length_append,List.length_singleton]
  change (DispatchMergeFront.body L theta).length+1+
    (DispatchMergeOrdinary.groups L (DispatchMergeCommit.radius L theta) q).length+1 ≤ _
  change (ReturnBudget.body L theta).length+1+
    (DispatchMergeOrdinary.groups L (DispatchMergeCommit.radius L theta) q).length+1 ≤ _
  omega


theorem fixed_depth {p : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) :
    (network L eps K c theta q heps).length ≤ 9*width L+52 := by
  have h := groups_length L theta q
  simp only [network,BootSampleNetwork.withTail,BootNetwork.tail,List.length_cons,List.length_map]
  omega


theorem pass_heads {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (past : CausalNetwork.Caches (network L eps K c theta q heps) t) (x : Phys p)
    (hh : EqualHeads L eps K c theta q heps past) :
    EqualHeads L eps K c theta q heps (CausalNetwork.pass (network L eps K c theta q heps) past x).2 := by
  refine ⟨BosProtocol.write_equal (nl L).base.reader.base eps K heps _ _ hh.1,?_⟩
  change appendKV (past.2.1 1) (bornKV (EosRead.head (nl L).base.reader true) _) =
    appendKV (past.2.1 0) (bornKV (EosRead.head (nl L).base.reader false) _)
  rw [hh.2]
  rfl


theorem continue_heads {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (seed : Phys p) (x : Fin n → Phys p) (k : ℕ) :
    EqualHeads L eps K c theta q heps
      (Prefill.continueRun (network L eps K c theta q heps)
        (Prefill.prefill (network L eps K c theta q heps) seed x) k).caches := by
  unfold EqualHeads
  rw [Prefill.continue_caches]
  exact ⟨rfl,rfl⟩


theorem old_frozen {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (initial : FeedbackPrefix.State (network L eps K c theta q heps) t) (k : ℕ)
    (layer : Fin (network L eps K c theta q heps).length) (head : Fin 2) (j : Fin t) :
    CausalNetwork.cacheAt (network L eps K c theta q heps)
      (Prefill.continueRun (network L eps K c theta q heps) initial k).caches layer head (j.castAdd k) =
    CausalNetwork.cacheAt (network L eps K c theta q heps) initial.caches layer head j :=
  SampleFeedback.old_frozen _ initial k layer head j


noncomputable def readInput {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c theta q heps) t) : Phys p :=
  (AttentionBlock.step (BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps) s.caches.1 s.hidden).1

noncomputable def result {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c theta q heps) t) : Phys p :=
  (AttentionBlock.step (ReaderPadding.initial (r := 2) (nl L).base eps K c heps)
    s.caches.2.1 (readInput L eps K c theta q heps s)).1


theorem pass_tail {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c theta q heps) t) :
    (CausalNetwork.pass (network L eps K c theta q heps) s.caches s.hidden).1 =
      Groups.runBlocks eps K (DispatchMergeCommit.groups L theta q) (result L eps K c theta q heps s) :=
  ReturnTrajectory.reading_tail (sl L) eps K c heps (DispatchMergeCommit.groups L theta q) s.caches s.hidden


theorem pass_off {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta q heps) t)
    (hh : EqualHeads L eps K c theta q heps past) (v : Vec p)
    (hr : Initialization.Ready (nl L).base v) (hv : WaitClock.Box v)
    (h0 : v (SeedSlots.reg L.base 0) = 1) (hC : v (SampleSlots.reg (sl L) 9) = 0)
    (hs : DispatchSelector.value L (DispatchMergeFront.pending L theta v) = 0)
    {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (network L eps K c theta q heps) past (a • pair v)).1 =
        b • pair (Groups.run (ReturnCommit.groups L theta) v) := by
  obtain ⟨b,hb,he⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK
    (DispatchMergeCommit.groups L theta q) past hh v hr hC ha
  rw [DispatchMergeCommit.compiled_off L theta q v hv hr h0 hs] at he
  exact ⟨b,hb,he⟩


theorem pass_dispatch {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta q heps) t)
    (hh : EqualHeads L eps K c theta q heps past) (v : Vec p)
    (hr : Initialization.Ready (nl L).base v) (_hv : WaitClock.Box v)
    (h0 : v (SeedSlots.reg L.base 0) = 1) (hC : v (SampleSlots.reg (sl L) 9) = 0)
    (hi : ReturnCommit.Stopped L v) (hp : v (PrepareSlots.pc (pl L) 4) = 1)
    (hd : v (NoPELayout.dret (nl L)) = Stack.encode PrepareSlots.returnWord)
    {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (network L eps K c theta q heps) past (a • pair v)).1 =
        b • pair (DispatchSource.target L 3 q v) := by
  obtain ⟨b,hb,he⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK
    (DispatchMergeCommit.groups L theta q) past hh v hr hC ha
  rw [DispatchMergeCommit.compiled_dispatch L theta q v h0 hi hp hd] at he
  exact ⟨b,hb,he⟩


theorem pass_birth_zero {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta q heps) t)
    (hh : EqualHeads L eps K c theta q heps past) (v : Vec p)
    (hr : Initialization.Ready (nl L).base v) {a : ℝ} (ha : 0 < a) (head : Fin 2) :
    let kv := (CausalNetwork.pass (network L eps K c theta q heps) past (a • pair v)).2.2.1 head (Fin.last t)
    kv.key = 0 ∧ kv.value = 0 := by
  have hraw : BosRead.raw (nl L).base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw (nl L).base _ (Initialization.ready_smul (nl L).base _ v hr)
  change let y := (AttentionBlock.step (BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps)
    past.1 (a • pair v)).1
    let kv := (AttentionBlock.step (ReaderPadding.initial (r := 2) (nl L).base eps K c heps) past.2.1 y).2 head (Fin.last t)
    kv.key = 0 ∧ kv.value = 0
  rw [BosProtocol.inactive_paired (nl L).base.reader.base eps K heps hK _ ha v hh.1 hraw]
  dsimp only
  rw [ReaderPadding.initial_step_zero,InitProtocol.step_birth,← pair_smul]
  exact ReadoutFeedback.ready_birth_zero (nl L).base _ (Initialization.ready_smul (nl L).base _ v hr) _

end Coconut.DispatchMergeNetwork
