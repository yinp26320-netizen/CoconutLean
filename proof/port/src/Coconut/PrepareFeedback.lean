import Coconut.PreparePrefix

/-! This fixed network executes every step of the finite caller prefix using
its full hidden output as the next input. Scales and source vectors below are
proof witnesses only. The endpoint is not a complete query or loader. -/
namespace Coconut.PrepareFeedback

open PrepareSlots PrepareData PrepareNetwork PreparePrefix

theorem simulation {p t : ℕ} (L : PrepareSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (network L eps K c theta heps) t) (v : Vec p) (hv : State L 9 v)
    (hh : EqualHeads L eps K c theta heps s.caches) {a : ℝ} (ha : 0 < a) (he : s.hidden = a • pair v)
    (k : ℕ) (hk : k ≤ 5) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps) s k).hidden = b • pair (run L v k) ∧
      EqualHeads L eps K c theta heps (Prefill.continueRun (network L eps K c theta heps) s k).caches := by
  induction k with
  | zero => exact ⟨a, ha, he, hh⟩
  | succ k ih =>
    have hk' : k < 5 := by omega
    obtain ⟨b, hb, hout, hheads⟩ := ih (by omega)
    have hs := run_state L v hv k (by omega)
    simp only [nextPC, dif_pos hk'] at hs
    obtain ⟨d, hd, hpass⟩ := pass_phase L eps K c theta heps hK _ hheads ⟨k, hk'⟩ _ hs hb
    refine ⟨d, hd, ?_, ?_⟩
    · rw [SampleFeedback.continue_hidden, hout, run, dif_pos hk']
      exact hpass
    · rw [SampleFeedback.continue_cache]
      exact pass_heads L eps K c theta heps _ _ hheads

theorem raw_prefix {p n : ℕ} (L : PrepareSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 3 ≤ n)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (k : ℕ) (hk : k ≤ 5) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c (23 / 100) heps)
        (Prefill.prefill (network L eps K c (23 / 100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) (2 + k)).hidden =
        b • pair (run L (PrepareSample.second L c n) k) := by
  induction k with
  | zero => exact PrepareInput.raw_successor L eps K c heps hK hc seed tokens ht
  | succ k ih =>
    have hk' : k < 5 := by omega
    obtain ⟨b, hb, he⟩ := ih (by omega)
    have hs := run_state L _ (PrepareSample.second_state L c hc hn) k (by omega)
    simp only [nextPC, dif_pos hk'] at hs
    obtain ⟨d, hd, hout⟩ := pass_phase L eps K c (23 / 100) heps hK _
      (continue_heads L eps K c (23 / 100) heps seed _ (2 + k)) ⟨k, hk'⟩ _ hs hb
    refine ⟨d, hd, ?_⟩
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, SampleFeedback.continue_hidden, he, run, dif_pos hk']
    exact hout

/-- Every binary word of length at least two executes this fixed zero-query
prefix. There is no query or seed value supplied as a run-time hypothesis. -/
theorem word_prefix {p n : ℕ} (L : PrepareSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) (hk : k ≤ 5) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c (23 / 100) heps)
        (Prefill.prefill (network L eps K c (23 / 100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (2 + k)).hidden =
        b • pair (run L (PrepareSample.second L c (n + 1)) k) :=
  raw_prefix L eps K c heps hK hc (by omega) seed _ (BootSampleInput.prompt_bos bits) k hk

/-- Cleanup applies at each generated prefix state. The zero entry is still
appended before attention and still contributes to its softmax denominator. -/
theorem prefix_birth_zero {p n : ℕ} (L : PrepareSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 3 ≤ n)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (k : ℕ) (hk : k ≤ 5) (head : Fin 2) :
    let s := Prefill.continueRun (network L eps K c (23 / 100) heps)
      (Prefill.prefill (network L eps K c (23 / 100) heps) seed
        (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) (2 + k)
    let kv := (CausalNetwork.pass (network L eps K c (23 / 100) heps) s.caches s.hidden).2.2.1 head (Fin.last (n + 1 + (2 + k)))
    kv.key = 0 ∧ kv.value = 0 := by
  dsimp only
  obtain ⟨b, hb, he⟩ := raw_prefix L eps K c heps hK hc hn seed tokens ht k hk
  rw [he]
  exact pass_birth_zero L eps K c (23 / 100) heps hK _
    (continue_heads L eps K c (23 / 100) heps seed _ (2 + k)) _
    (run_state L _ (PrepareSample.second_state L c hc hn) k hk).initialized hb head

/-- The visible physical endpoint: literal request data, saved caller fields,
query zero, seed one quarter and canonical SEED_CONT. It is deliberately not
identified with Prepared or with the completed seed routine. -/
theorem word_endpoint {p n : ℕ} (L : PrepareSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let v := PrepareSample.second L c (n + 1)
    let x := (Prefill.continueRun (network L eps K c (23 / 100) heps)
        (Prefill.prefill (network L eps K c (23 / 100) heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) 7).hidden
    ∃ b : ℝ, 0 < b ∧ x = b • pair (run L v 5) ∧
      x (.inl (ReadySlots.qprep (rl L))) = 0 ∧
      x (.inl (ReadySlots.seedprep (rl L))) = b / 4 ∧
      (∀ i, PrepareSource.InControl L i → x (.inl i) = b * (if i = PrepareSlots.pc L 13 then 1 else 0)) ∧
      (∀ i, width L ≤ i.val → x (.inl i) = 0) ∧
      (∀ j : Fin 6, x (.inl (shadow L j)) = b * PrepareSource.target L 0 v (caller L j)) ∧
      x (.inl (NoPELayout.dreq (nl L))) = b * Stack.encode requestWord ∧
      x (.inl (NoPELayout.dret (nl L))) = b * Stack.encode returnWord := by
  dsimp only
  have hv := PrepareSample.second_state L c hc (by omega : 3 ≤ n + 1)
  have hs := run_state L _ hv 5 (le_refl _)
  obtain ⟨b, hb, he⟩ := word_prefix L eps K c heps hK hc hn seed bits 5 (le_refl _)
  refine ⟨b, hb, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]; simp [endpoint_query, pair]
  · rw [he]; simp [endpoint_seed L _ hv.carrier, pair, div_eq_mul_inv]
  · intro i hi
    rw [he]; change b * run L (PrepareSample.second L c (n + 1)) 5 i = _
    rw [hs.control i hi]
    rfl
  · intro i hi
    rw [he]; change b * run L (PrepareSample.second L c (n + 1)) 5 i = _
    rw [hs.clean i hi, mul_zero]
  · intro j
    rw [he]; change b * run L (PrepareSample.second L c (n + 1)) 5 (shadow L j) = _
    rw [endpoint_shadow]
  · rw [he]; change b * run L (PrepareSample.second L c (n + 1)) 5 (NoPELayout.dreq (nl L)) = _
    rw [(endpoint_codes L _ hv.carrier).1]
  · rw [he]; change b * run L (PrepareSample.second L c (n + 1)) 5 (NoPELayout.dret (nl L)) = _
    rw [(endpoint_codes L _ hv.carrier).2.1]

end Coconut.PrepareFeedback
