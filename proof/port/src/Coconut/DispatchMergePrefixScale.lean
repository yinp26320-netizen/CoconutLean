import Coconut.DispatchMergeSampleScale
import Coconut.DispatchMergePhase

/-! Actual new-network reachability with the new fixed scale bound: second
SAMPLE and the existing five-instruction request prefix. The endpoint is
SEED_CONT (13), before the finite counter loop, READY, WAIT or capture. The
literal zero-query/t=0 caller is unchanged; no old network run is reused. -/
namespace Coconut.DispatchMergePrefixScale
open ReturnSlots DispatchMergeBudget ScaleBounds

theorem second_entry {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 3 ≤ n) (seed : Phys p)
    (tokens : Fin (n+1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ b : ℝ, Invariant p (bound L (23/100) q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps)
        (Prefill.prefill (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) 2).hidden =
        b • pair (PrepareSample.second (pl L) c n) ∧
      PrepareData.State (pl L) 9 (PrepareSample.second (pl L) c n) := by
  obtain ⟨a,ha,_,_,_,he,hv⟩ := DispatchMergeSampleScale.sample_entry L eps c q heps hc seed tokens ht
  obtain ⟨b,_,hout⟩ := DispatchMergePhase.raw_successor L eps (gain L (23/100) eps q) c q heps
    (gain_pos L (23/100) eps q heps) hc seed tokens ht
  have hactual := hout
  rw [SampleFeedback.continue_hidden,he] at hout
  have hw := PrepareSample.second_state (pl L) c hc hn
  obtain ⟨hb,hb2,hlo,hup⟩ := DispatchMergeTransfer.actual_transfer L eps c (23/100) q heps _
    (DispatchMergeNetwork.continue_heads L eps (gain L (23/100) eps q) c (23/100) q heps seed _ 1)
    _ _ hv.box hv.initialized hv.carrier (hv.idle 9 (by decide)) hw.box hw.carrier ha hout
  exact ⟨b,hb,hb2,hlo,hup,hactual,hw⟩

theorem bounded_prefix {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 3 ≤ n) (seed : Phys p)
    (tokens : Fin (n+1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (k : ℕ) (hk : k ≤ 5) :
    ∃ b : ℝ, Invariant p (bound L (23/100) q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps)
        (Prefill.prefill (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) (2+k)).hidden =
        b • pair (PreparePrefix.run (pl L) (PrepareSample.second (pl L) c n) k) ∧
      PrepareData.State (pl L) (PreparePrefix.nextPC k)
        (PreparePrefix.run (pl L) (PrepareSample.second (pl L) c n) k) := by
  induction k with
  | zero => exact second_entry L eps c q heps hc hn seed tokens ht
  | succ k ih =>
    have hk' : k < 5 := by omega
    obtain ⟨a,ha,_,_,_,he,hv⟩ := ih (by omega)
    simp only [PreparePrefix.nextPC,dif_pos hk'] at hv
    obtain ⟨b,_,hout⟩ := DispatchMergePhase.pass_phase L eps (gain L (23/100) eps q) c (23/100) q heps
      (gain_pos L (23/100) eps q heps) _
      (DispatchMergeNetwork.continue_heads L eps (gain L (23/100) eps q) c (23/100) q heps seed _ (2+k))
      ⟨k,hk'⟩ _ hv ha.1
    have hw := PrepareData.target_state (pl L) ⟨k,hk'⟩ _ hv
    obtain ⟨hb,hb2,hlo,hup⟩ := DispatchMergeTransfer.actual_transfer L eps c (23/100) q heps _
      (DispatchMergeNetwork.continue_heads L eps (gain L (23/100) eps q) c (23/100) q heps seed _ (2+k))
      _ _ hv.box hv.initialized hv.carrier (hv.idle 9 (by decide)) hw.box hw.carrier ha hout
    refine ⟨b,hb,hb2,hlo,hup,?_,?_⟩
    · rw [show 2+(k+1)=(2+k)+1 by omega,SampleFeedback.continue_hidden,he,
        PreparePrefix.run,dif_pos hk']
      exact hout
    · rw [PreparePrefix.run,dif_pos hk',PreparePrefix.nextPC_succ ⟨k,hk'⟩]
      exact hw

theorem word_prefix {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p)
    (bits : Fin n → Bool) (k : ℕ) (hk : k ≤ 5) :
    ∃ b : ℝ, Invariant p (bound L (23/100) q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps)
        (Prefill.prefill (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (2+k)).hidden =
        b • pair (PreparePrefix.run (pl L) (PrepareSample.second (pl L) c (n+1)) k) ∧
      PrepareData.State (pl L) (PreparePrefix.nextPC k)
        (PreparePrefix.run (pl L) (PrepareSample.second (pl L) c (n+1)) k) :=
  bounded_prefix L eps c q heps hc (by omega) seed _ (BootSampleInput.prompt_bos bits) k hk

theorem raw_request {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let v := PreparePrefix.run (pl L) (PrepareSample.second (pl L) c (n+1)) 5
    ∃ b : ℝ, Invariant p (bound L (23/100) q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps)
        (Prefill.prefill (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) 7).hidden = b • pair v ∧
      PrepareData.State (pl L) 13 v ∧ v (ReadySlots.qprep (rl L)) = 0 ∧ v (ReadySlots.seedprep (rl L)) = 1/4 ∧
      v (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord ∧
      v (NoPELayout.dret (nl L)) = Stack.encode PrepareSlots.returnWord := by
  dsimp only
  obtain ⟨b,hb,hb2,hlo,hup,he,hv⟩ := word_prefix L eps c q heps hc hn seed bits 5 (by decide)
  have hh := (PrepareSample.second_state (pl L) c hc (by omega : 3 ≤ n+1)).carrier
  have hd := PreparePrefix.endpoint_codes (pl L) (PrepareSample.second (pl L) c (n+1)) hh
  exact ⟨b,hb,hb2,hlo,hup,he,hv,PreparePrefix.endpoint_query _ _,
    PreparePrefix.endpoint_seed _ _ hh,hd.1,hd.2.1⟩

end Coconut.DispatchMergePrefixScale
