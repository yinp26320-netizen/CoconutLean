import Coconut.DispatchMergeInput
import Coconut.SeedTrajectory

/-! The actual second-reader stream and frozen cache of the merged network.
The raw prefix has its own first-reader formula; every generated entry is
born from an initialized paired vector. Zero generated entries stay in the
cache and hence in the inclusive softmax denominator. No old network run,
cache or physical scale is transported. -/
namespace Coconut.DispatchMergeHistory

open ReturnSlots DispatchMergeNetwork

def lowIndex {p : ℕ} (L : Layout p) (j : Fin 17) : Index L :=
  ⟨(SeedSlots.reg L.base j).val,SeedSlots.reg_before L.base j⟩

theorem low_persistent {p : ℕ} (L : Layout p) (j : Fin 17) :
    persistent L (lowIndex L j) = SeedSlots.reg L.base j := Fin.ext rfl

theorem pending_low_work {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) (j : Fin 17) (hj : j.val ≤ 6) :
    DispatchMergeFront.pending L theta v (work L (lowIndex L j)) = 0 := by
  unfold DispatchMergeFront.pending DispatchMergeFront.body ReturnBudget.body
  rw [Groups.run_append,ReturnOrdinary.groups_work]
  exact ReturnInitialized.total_low L theta v hv j hj

theorem selected_low_work {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) (j : Fin 17) (hj : 1 ≤ j.val ∧ j.val ≤ 6) :
    DispatchMergeCommit.selected L theta v (work L (lowIndex L j)) = 0 := by
  have hn : (lowIndex L j).val ≠ 0 := by change j.val ≠ 0; omega
  rw [DispatchMergeCommit.selected,DispatchSelector.group_eval,
    Function.update_of_ne (Ne.symm (DispatchProgram.slot_ne_work L (lowIndex L j) hn)),
    pending_low_work L theta v hv j hj.2]

theorem seed_pending_low {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) (j : Fin 17) (hj : j.val ≤ 6) :
    Groups.eval (SeedCommit.commit L.base) (DispatchMergeFront.pending L theta v)
      (SeedSlots.reg L.base j) = v (SeedSlots.reg L.base j) := by
  rw [old_commit_congr L _ _ (fun i hi => DispatchMergeFront.pending_before L theta v i hi),
    ReturnInitialized.old_commit_before]
  exact SeedInitialized.groups_low L.base theta v hv j hj

theorem commit_low {p : ℕ} (L : Layout p) (theta : ℚ) (v u : Vec p)
    (hv : Initialization.Ready (nl L).base v)
    (hu : ∀ i : Fin p, i.val < start L → u i = DispatchMergeFront.pending L theta v i)
    (j : Fin 17) (hj : j.val ≤ 6) (hw : u (work L (lowIndex L j)) = 0) :
    Groups.eval (ReturnCommit.commit L) u (SeedSlots.reg L.base j) = v (SeedSlots.reg L.base j) := by
  have hs := congrFun (old_commit_congr L u (DispatchMergeFront.pending L theta v) hu) (SeedSlots.reg L.base j)
  have hx : ReturnCommit.extra L (fun i => u (work L i)) (SeedSlots.reg L.base j) = 0 := by
    rw [ReturnCommit.extra,dif_pos (SeedSlots.reg_before L.base j)]
    change 2*u (work L (lowIndex L j)) = 0
    rw [hw,mul_zero]
  rw [ReturnCommit.commit_eval]
  change Groups.eval (SeedCommit.commit L.base) u (SeedSlots.reg L.base j) +
    ReturnCommit.extra L (fun i => u (work L i)) (SeedSlots.reg L.base j) = _
  rw [hs,seed_pending_low L theta v hv j hj,hx,add_zero]

theorem difference_low {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) (v u : Vec p)
    (hv : Initialization.Ready (nl L).base v)
    (hu : ∀ i : Fin p, i.val < start L → u i = DispatchMergeFront.pending L theta v i)
    (j : Fin 17) (hj : j.val ≤ 6) (hw : u (work L (lowIndex L j)) = 0) :
    DispatchMergeOrdinary.difference L q u (lowIndex L j) = 0 := by
  have ht : DispatchSource.target L 3 q u (SeedSlots.reg L.base j) = v (SeedSlots.reg L.base j) := by
    change DispatchSource.target L 3 q u (ReturnSource.reg (pl L) ⟨j.val,by omega⟩) = _
    rw [DispatchSource.target_reg]
    exact (hu _ (persistent_before L _ (SeedSlots.reg_before L.base j))).trans
      (DispatchMergeFront.pending_low L theta v j (by fin_cases j <;> norm_num at hj <;> norm_num <;> decide))
  rw [DispatchMergeOrdinary.difference,low_persistent,ht,commit_low L theta v u hv hu j hj hw,sub_self]

theorem coordinate_low_work {p : ℕ} (L : Layout p) (theta R : ℚ) (q : Fin 15) (v u : Vec p)
    (hv : Initialization.Ready (nl L).base v)
    (hu : ∀ i : Fin p, i.val < start L → u i = DispatchMergeFront.pending L theta v i)
    (j : Fin 17) (hj : j.val ≤ 6) (hw : u (work L (lowIndex L j)) = 0) (i : Index L) :
    Groups.eval (DispatchMergeOrdinary.coordinate L R q i) u (work L (lowIndex L j)) = 0 := by
  rw [DispatchMergeOrdinary.coordinate_eval]
  by_cases hi : i = lowIndex L j
  · subst i
    have hg : DispatchMergeOrdinary.gate L R q u (lowIndex L j) = 0 := by
      simp [DispatchMergeOrdinary.gate,difference_low L theta q v u hv hu j hj hw]
    rw [Function.update_self,hg,add_zero,hw]
  · have hn : work L (lowIndex L j) ≠ work L i := by
      intro he
      exact hi ((work_inj L (lowIndex L j) i).mp he).symm
    rw [Function.update_of_ne hn]
    exact hw

theorem run_low_work {p : ℕ} (L : Layout p) (theta R : ℚ) (q : Fin 15)
    (xs : List (Index L)) (v u : Vec p) (hv : Initialization.Ready (nl L).base v)
    (hu : ∀ i : Fin p, i.val < start L → u i = DispatchMergeFront.pending L theta v i)
    (j : Fin 17) (hj : j.val ≤ 6) (hw : u (work L (lowIndex L j)) = 0) :
    Groups.run (xs.map (DispatchMergeOrdinary.coordinate L R q)) u (work L (lowIndex L j)) = 0 := by
  induction xs generalizing u with
  | nil => exact hw
  | cons i xs ih =>
    rw [List.map_cons,Groups.run]
    apply ih
    · intro a ha
      exact (DispatchMergeOrdinary.coordinate_before L R q u i a ha).trans (hu a ha)
    · exact coordinate_low_work L theta R q v u hv hu j hj hw i

/-- Initialized low coordinates survive arbitrary controls and work contents;
the selector need not be Boolean. Its low-row difference is exactly zero. -/
theorem groups_low {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) (j : Fin 17) (hj : j.val ≤ 6) :
    Groups.run (DispatchMergeCommit.groups L theta q) v (SeedSlots.reg L.base j) =
      v (SeedSlots.reg L.base j) := by
  by_cases h0 : j = 0
  · subst j
    rw [DispatchMergeCommit.run_finish,DispatchMergeFront.fend_zero,
      DispatchMergeOrdinary.groups_before L (DispatchMergeCommit.radius L theta) q _ _
        (persistent_before L _ (SeedSlots.reg_before L.base 0)),DispatchMergeCommit.selected_carrier]
  · have hj0 : j.val ≠ 0 := by intro he; exact h0 (Fin.ext he)
    let u := Groups.run (DispatchMergeOrdinary.groups L (DispatchMergeCommit.radius L theta) q)
      (DispatchMergeCommit.selected L theta v)
    have hu : ∀ i : Fin p, i.val < start L → u i = DispatchMergeFront.pending L theta v i := by
      intro i hi
      exact (DispatchMergeOrdinary.groups_before L (DispatchMergeCommit.radius L theta) q _ i hi).trans
        (DispatchMergeCommit.selected_before L theta v i hi)
    have hw : u (work L (lowIndex L j)) = 0 :=
      run_low_work L theta (DispatchMergeCommit.radius L theta) q (DispatchProgram.indices L) v _ hv
        (DispatchMergeCommit.selected_before L theta v) j hj
        (selected_low_work L theta v hv j ⟨by omega,hj⟩)
    rw [DispatchMergeCommit.run_finish,DispatchMergeFront.fend_eval]
    rw [if_neg (show (SeedSlots.reg L.base j).val ≠ 0 from hj0)]
    exact commit_low L theta v u hv hu j hj hw

theorem groups_ready {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) :
    Initialization.Ready (nl L).base (Groups.run (DispatchMergeCommit.groups L theta q) v) :=
  SeedInitialized.ready_transfer (sl L) v _ hv (groups_low L theta q v hv)

theorem pass_ready {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta q heps) t) (v : Vec p) :
    ∃ w, Initialization.Ready (nl L).base w ∧
      (CausalNetwork.pass (network L eps K c theta q heps) past (pair v)).1 = pair w :=
  SeedTrajectory.tail_ready (sl L) eps K c heps hK (DispatchMergeCommit.groups L theta q)
    (groups_ready L theta q) past v

theorem prefill_ready {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) :
    ∃ w, Initialization.Ready (nl L).base w ∧
      (Prefill.prefill (network L eps K c theta q heps) seed
        (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))).hidden = pair w :=
  SeedTrajectory.paired_prefill _ _ (fun _ => pass_ready L eps K c theta q heps hK) seed _

theorem continue_ready {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :
    ∃ w, Initialization.Ready (nl L).base w ∧
      (Prefill.continueRun (network L eps K c theta q heps)
        (Prefill.prefill (network L eps K c theta q heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) k).hidden = pair w :=
  SeedTrajectory.paired_continue _ _ (fun _ => pass_ready L eps K c theta q heps hK) _
    (prefill_ready L eps K c theta q heps hK seed tokens) k

theorem read_ready {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :
    ∃ w, Initialization.Ready (nl L).base w ∧
      readInput L eps K c theta q heps
        (Prefill.continueRun (network L eps K c theta q heps)
          (Prefill.prefill (network L eps K c theta q heps) seed
            (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) k) = pair w := by
  obtain ⟨v,hv,he⟩ := continue_ready L eps K c theta q heps hK seed tokens k
  have hh := continue_heads L eps K c theta q heps seed
    (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j)) k
  refine ⟨BosProtocol.gainScale eps K 1 v • v,Initialization.ready_smul (nl L).base _ v hv,?_⟩
  rw [readInput,he,ReaderPadding.bos_step_extra (s := 0),
    ReadoutFeedback.first_ready (nl L).base eps K heps hK _ hh.1 v hv,pair_smul]

noncomputable def state {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :=
  Prefill.continueRun (network L eps K c theta q heps)
    (Prefill.prefill (network L eps K c theta q heps) seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) k

noncomputable def inputs {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) : AttentionPrefix.Stream p :=
  AttentionBlock.full (BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps)
    (Prefill.combined (network L eps K c theta q heps) seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j)))

noncomputable def outputs {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c theta q heps) t) : Fin 2 → Vec p :=
  fun h => attention ((Initialization.parameters (nl L).base eps K c heps).heads h)
    (s.caches.2.1 h) (readInput L eps K c theta q heps s)

theorem caches {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :
    (state L eps K c theta q heps seed tokens k).caches.2.1 =
      AttentionBlock.history (ReaderPadding.initial (r := 2) (nl L).base eps K c heps)
        (inputs L eps K c theta q heps seed tokens) (n+1+k) := by
  unfold state
  rw [Prefill.continue_caches]
  rfl

theorem current {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :
    readInput L eps K c theta q heps (state L eps K c theta q heps seed tokens k) =
      inputs L eps K c theta q heps seed tokens (n+1+k) := by
  unfold readInput state
  rw [Prefill.continue_caches,← Prefill.combined_generated]
  change (AttentionBlock.step _ (AttentionBlock.history _ _ _) _).1 = _
  rw [AttentionBlock.step_history]
  rfl

theorem raw {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (j : Fin (n+1)) :
    inputs L eps K c theta q heps seed tokens j.val =
      BosBounds.kappa p eps K j.val • pair (BosBounds.profile (nl L).base.reader.base (tokens j) j.val) := by
  have he : inputs L eps K c theta q heps seed tokens j.val =
      AttentionBlock.full (BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps)
        (AttentionPrefix.extend (fun a => BosProtocol.embed (nl L).base.reader.base (tokens a))) j.val := by
    apply AttentionBlock.full_causal
    intro i hi
    have h : i < n+1 := lt_of_le_of_lt hi j.isLt
    simp [Prefill.combined,AttentionPrefix.extend,h]
  rw [he,ReaderPadding.bos_full_extra (s := 0)]
  exact ReadoutFeedback.first_full_raw_at (nl L).base eps K heps hK tokens ht j

theorem generated_ready {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :
    ∃ w, Initialization.Ready (nl L).base w ∧ inputs L eps K c theta q heps seed tokens (n+1+k) = pair w := by
  rw [← current]
  exact read_ready L eps K c theta q heps hK seed tokens k

theorem generated_coordinate {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (j : ℕ) (hj : n+1 ≤ j) (i : Fin 17) (hi : 1 ≤ i.val ∧ i.val ≤ 5) :
    inputs L eps K c theta q heps seed tokens j (EosRead.pos (nl L).base.reader i) = 0 := by
  obtain ⟨w,hw,he⟩ := generated_ready L eps K c theta q heps hK seed tokens (j-(n+1))
  have hn : n+1+(j-(n+1)) = j := by omega
  rw [hn] at he
  rw [he]
  exact hw.1 _ hi

theorem generated_birth {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (k : ℕ) (h : Bool) :
    let kv := bornKV (EosRead.head (nl L).base.reader h) (inputs L eps K c theta q heps seed tokens (n+1+k))
    kv.key = 0 ∧ kv.value = 0 := by
  obtain ⟨w,hw,he⟩ := generated_ready L eps K c theta q heps hK seed tokens k
  dsimp only
  rw [he]
  exact ReadoutFeedback.ready_birth_zero (nl L).base w hw h

theorem cache_birth {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) (h : Fin 2) (j : Fin (n+1+k)) :
    (state L eps K c theta q heps seed tokens k).caches.2.1 h j =
      bornKV (EosRead.head (nl L).base.reader (h ≠ 0)) (inputs L eps K c theta q heps seed tokens j.val) := by
  rw [caches]
  by_cases hh : h = 0 <;> simp [AttentionBlock.history,AttentionPrefix.bornPrefix,ReaderPadding.initial,EosRead.parameters,hh]

theorem raw_birth {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (k : ℕ) (h : Fin 2) (j : Fin (n+1)) :
    (state L eps K c theta q heps seed tokens k).caches.2.1 h (j.castAdd k) =
      bornKV (EosRead.head (nl L).base.reader (h ≠ 0))
        (BosBounds.kappa p eps K j.val • pair (BosBounds.profile (nl L).base.reader.base (tokens j) j.val)) := by
  rw [cache_birth]
  simp only [Fin.val_castAdd]
  rw [raw L eps K c theta q heps hK seed tokens ht j]

theorem generated_cached_birth {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (k : ℕ) (h : Fin 2) (j : Fin k) :
    let kv := (state L eps K c theta q heps seed tokens k).caches.2.1 h ⟨n+1+j.val,by omega⟩
    kv.key = 0 ∧ kv.value = 0 := by
  dsimp only
  rw [cache_birth]
  exact generated_birth L eps K c theta q heps hK seed tokens j.val (h ≠ 0)

theorem current_birth {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (k : ℕ) (h : Fin 2) :
    let s := state L eps K c theta q heps seed tokens k
    let kv := (CausalNetwork.pass (network L eps K c theta q heps) s.caches s.hidden).2.2.1 h (Fin.last (n+1+k))
    kv.key = 0 ∧ kv.value = 0 := by
  obtain ⟨v,hv,he⟩ := continue_ready L eps K c theta q heps hK seed tokens k
  dsimp only [state]
  rw [he]
  simpa only [one_smul] using DispatchMergeNetwork.pass_birth_zero L eps K c theta q heps hK _
    (continue_heads L eps K c theta q heps seed _ k) v hv (a := 1) (by norm_num) h

theorem outputs_full {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :
    outputs L eps K c theta q heps (state L eps K c theta q heps seed tokens k) =
      fun h => AttentionPrefix.full ((Initialization.parameters (nl L).base eps K c heps).heads h)
        (inputs L eps K c theta q heps seed tokens) (n+1+k) := by
  funext h
  unfold outputs
  rw [caches,current]
  exact AttentionPrefix.attention_full _ _ _

end Coconut.DispatchMergeHistory
