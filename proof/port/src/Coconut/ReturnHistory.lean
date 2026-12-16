import Coconut.ReturnTrajectory

/-! A proof-side view of the real second-layer input stream. Its prefix is
the raw first-reader output and its suffix comes from full-hidden feedback.
All cached positions, including generated zero entries, remain present. -/
namespace Coconut.ReturnHistory

open ReturnSlots

noncomputable def state {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :=
  Prefill.continueRun (ReturnNetwork.network L eps K c theta heps)
    (Prefill.prefill (ReturnNetwork.network L eps K c theta heps) seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) k

noncomputable def inputs {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) : AttentionPrefix.Stream p :=
  AttentionBlock.full (BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps)
    (Prefill.combined (ReturnNetwork.network L eps K c theta heps) seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j)))

theorem caches {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :
    (state L eps K c theta heps seed tokens k).caches.2.1 =
      AttentionBlock.history (ReaderPadding.initial (r := 2) (nl L).base eps K c heps)
        (inputs L eps K c theta heps seed tokens) (n+1+k) := by
  unfold state
  rw [Prefill.continue_caches]
  rfl

theorem current {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :
    ReturnTrajectory.readInput L eps K c theta heps (state L eps K c theta heps seed tokens k) =
      inputs L eps K c theta heps seed tokens (n+1+k) := by
  unfold ReturnTrajectory.readInput state
  rw [Prefill.continue_caches,← Prefill.combined_generated]
  change (AttentionBlock.step _ (AttentionBlock.history _ _ _) _).1 = _
  rw [AttentionBlock.step_history]
  rfl

theorem raw {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (j : Fin (n+1)) :
    inputs L eps K c theta heps seed tokens j.val =
      BosBounds.kappa p eps K j.val • pair (BosBounds.profile (nl L).base.reader.base (tokens j) j.val) := by
  have he : inputs L eps K c theta heps seed tokens j.val =
      AttentionBlock.full (BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps)
        (AttentionPrefix.extend (fun a => BosProtocol.embed (nl L).base.reader.base (tokens a))) j.val := by
    apply AttentionBlock.full_causal
    intro i hi
    have h : i < n+1 := lt_of_le_of_lt hi j.isLt
    simp [Prefill.combined,AttentionPrefix.extend,h]
  rw [he,ReaderPadding.bos_full_extra (s := 0)]
  exact ReadoutFeedback.first_full_raw_at (nl L).base eps K heps hK tokens ht j

theorem generated_ready {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :
    ∃ w, Initialization.Ready (nl L).base w ∧ inputs L eps K c theta heps seed tokens (n+1+k) = pair w := by
  rw [← current]
  exact ReturnTrajectory.read_ready L eps K c theta heps hK seed tokens k

theorem generated_coordinate {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (j : ℕ) (hj : n+1 ≤ j)
    (i : Fin 17) (hi : 1 ≤ i.val ∧ i.val ≤ 5) :
    inputs L eps K c theta heps seed tokens j (EosRead.pos (nl L).base.reader i) = 0 := by
  obtain ⟨w,hw,he⟩ := generated_ready L eps K c theta heps hK seed tokens (j-(n+1))
  have hn : n+1+(j-(n+1)) = j := by omega
  rw [hn] at he
  rw [he]
  exact hw.1 _ hi

theorem generated_birth {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) (h : Bool) :
    let kv := bornKV (EosRead.head (nl L).base.reader h) (inputs L eps K c theta heps seed tokens (n+1+k))
    kv.key = 0 ∧ kv.value = 0 := by
  obtain ⟨w,hw,he⟩ := generated_ready L eps K c theta heps hK seed tokens k
  dsimp only
  rw [he]
  exact ReadoutFeedback.ready_birth_zero (nl L).base w hw h

theorem outputs {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) :
    ReturnTrajectory.outputs L eps K c theta heps (state L eps K c theta heps seed tokens k) =
      fun h => AttentionPrefix.full ((Initialization.parameters (nl L).base eps K c heps).heads h)
        (inputs L eps K c theta heps seed tokens) (n+1+k) := by
  funext h
  unfold ReturnTrajectory.outputs
  rw [caches,current]
  exact AttentionPrefix.attention_full _ _ _

end Coconut.ReturnHistory
