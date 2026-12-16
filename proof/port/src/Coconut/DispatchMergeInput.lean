import Coconut.DispatchMergeNetwork
import Coconut.DispatchMergeCompatible

/-! Raw inputs are loaded by the new network itself. Old source behavior is
transported only through the proved merged-table compatibility; caches and
physical scales are never identified with those of the old network. -/
namespace Coconut.DispatchMergeInput
open ReturnSlots DispatchMergeNetwork

theorem run_boot {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) (c : ℚ) (f : ℝ)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hf : -1 ≤ f ∧ f ≤ 1) :
    Groups.run (DispatchMergeCommit.groups L theta q) (BootTransition.profile (nl L) c f false) =
      BootTransition.profile (nl L) c f true := by
  rw [DispatchMergeCompatible.profile L theta q c f false hc hf]
  exact ReturnInput.run_boot L c theta f hc hf

theorem prefill_profile {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ a : ℝ, 0 < a ∧ (Prefill.prefill (network L eps K c theta q heps) seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))).hidden =
        a • pair (BootTransition.profile (nl L) c (BosRead.fingerprint n) true) := by
  have he := BootSampleNetwork.prefill_tail (sl L) eps K c heps hK (DispatchMergeCommit.groups L theta q) seed tokens ht
  dsimp only at he
  rw [run_boot L theta q c _ hc (UnifiedInput.fingerprint_box n)] at he
  refine ⟨_,?_,he⟩
  exact Groups.runScale_pos eps K heps hK _ (nextScale_pos heps hK _ _ _ (BosBounds.kappa_pos heps hK n) _) _

theorem first_source {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) :
    Groups.run (ReturnCommit.groups L (23/100)) (BootTransition.profile (nl L) c (BosRead.fingerprint n) true) =
      PrepareSample.first (pl L) c n := by
  let v := BootTransition.profile (nl L) c (BosRead.fingerprint n) true
  have hb := UnifiedInput.profile_box (sl L) c (BosRead.fingerprint n) true hc (UnifiedInput.fingerprint_box n)
  have hi := BootSampleFlow.profile_idle (sl L) c (BosRead.fingerprint n) true
  have hh := BootTransition.profile_front (nl L) c (BosRead.fingerprint n) true 0
  rw [ReturnCompatible.profile_off L c (23/100) _ true hc (UnifiedInput.fingerprint_box n),
    SeedCompile.compatible L.base (23/100) _ hi hb hh (UnifiedInput.profile_ready (rl L) c _ true)
      (ReturnInput.profile_inactive L c _ true 13 (by decide) (by decide))
      (ReturnInput.profile_inactive L c _ true 14 (by decide) (by decide)),
    PrepareCompile.compiled_old (pl L) (23/100) _ hi hb hh (UnifiedInput.profile_ready (rl L) c _ true)
      (PrepareInput.profile_quiet (pl L) c _ true),
    BootSampleCommit.step_sample (sl L) (23/100) _ (BootTransition.profile_boot (nl L) c _ true)]
  rfl

theorem raw_sample_entry {p n : ℕ} (L : Layout p) (eps K c : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c (23/100) q heps)
        (Prefill.prefill (network L eps K c (23/100) q heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) 1).hidden =
            b • pair (PrepareSample.first (pl L) c n) := by
  obtain ⟨a,ha,he⟩ := prefill_profile L eps K c (23/100) q heps hK hc seed tokens ht
  have hb := UnifiedInput.profile_box (sl L) c (BosRead.fingerprint n) true hc (UnifiedInput.fingerprint_box n)
  have hr := DispatchMergeCompatible.profile_initialized L c (BosRead.fingerprint n) true
  have hh := BootTransition.profile_front (nl L) c (BosRead.fingerprint n) true 0
  have hi := BootSampleFlow.profile_idle (sl L) c (BosRead.fingerprint n) true
  have hs : DispatchSelector.value L (DispatchMergeFront.pending L (23/100)
      (BootTransition.profile (nl L) c (BosRead.fingerprint n) true)) = 0 := by
    rw [DispatchMergeCompatible.selector_pending]
    exact DispatchSelector.inactive L _ hh (ReturnInput.profile_inactive L c _ true 4 (by decide) (by decide))
      (hb _) (Or.inl (hi 10 (by decide)))
  obtain ⟨b,hpos,hout⟩ := pass_off L eps K c (23/100) q heps hK _
    (continue_heads L eps K c (23/100) q heps seed _ 0) _ hr hb hh (hi 9 (by decide)) hs ha
  rw [first_source L c n hc] at hout
  refine ⟨b,hpos,?_⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass _ _ (Prefill.prefill _ _ _).hidden).1 = _
  rw [he]
  exact hout

theorem prefill_birth_at {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (a : Fin 2) (j : Fin (n+1)) :
    (Prefill.prefill (network L eps K c theta q heps) seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))).caches.2.1 a j =
      bornKV (EosRead.head (nl L).base.reader (a ≠ 0))
        (BosBounds.kappa p eps K j.val • pair (BosBounds.profile (nl L).base.reader.base (tokens j) j.val)) := by
  rw [Prefill.prefill_caches]
  change bornKV ((ReaderPadding.initial (r := 2) (nl L).base eps K c heps).heads a)
    (AttentionBlock.full (BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps)
      (AttentionPrefix.extend (fun b => BosProtocol.embed (nl L).base.reader.base (tokens b))) j.val) = _
  rw [ReaderPadding.bos_full_extra (s := 0),ReadoutFeedback.first_full_raw_at (nl L).base eps K heps hK tokens ht j]
  by_cases ha : a = 0 <;> simp [ReaderPadding.initial,EosRead.parameters,ha]

theorem raw_birth_frozen {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (k : ℕ) (a : Fin 2) (j : Fin (n+1)) :
    (Prefill.continueRun (network L eps K c theta q heps) (Prefill.prefill (network L eps K c theta q heps) seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) k).caches.2.1 a (j.castAdd k) =
      bornKV (EosRead.head (nl L).base.reader (a ≠ 0))
        (BosBounds.kappa p eps K j.val • pair (BosBounds.profile (nl L).base.reader.base (tokens j) j.val)) := by
  have hlen : 1 < (network L eps K c theta q heps).length := by
    simp only [network,BootSampleNetwork.withTail,List.length_cons]; omega
  have hh := Prefill.prompt_frozen (network L eps K c theta q heps) seed
    (fun b => BosProtocol.embed (nl L).base.reader.base (tokens b)) k ⟨1,hlen⟩ a j
  change (Prefill.continueRun (network L eps K c theta q heps) (Prefill.prefill (network L eps K c theta q heps) seed
    (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) k).caches.2.1 a (j.castAdd k) =
      (Prefill.prefill (network L eps K c theta q heps) seed
        (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))).caches.2.1 a j at hh
  rw [hh,prefill_birth_at L eps K c theta q heps hK seed tokens ht a j]

end Coconut.DispatchMergeInput
