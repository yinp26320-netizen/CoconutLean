import Coconut.BootSampleFeedback

/-! Raw birth entries are computed before initialization and remain frozen in
this very network, including after BOOT and SAMPLE feedback. -/
namespace Coconut.BootSampleBirth

open SampleSlots BootSampleNetwork BootSampleFeedback

theorem prefill_birth_at {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (a : Fin 2) (j : Fin (n + 1)) :
    (Prefill.prefill (network L eps K c theta heps) seed
      (fun b => BosProtocol.embed L.base.base.reader.base (tokens b))).caches.2.1 a j =
      bornKV (EosRead.head L.base.base.reader (a ≠ 0))
        (BosBounds.kappa p eps K j.val • pair (BosBounds.profile L.base.base.reader.base (tokens j) j.val)) := by
  rw [Prefill.prefill_caches]
  change bornKV ((ReaderPadding.initial (r := 2) L.base.base eps K c heps).heads a)
    (AttentionBlock.full (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps)
      (AttentionPrefix.extend (fun b => BosProtocol.embed L.base.base.reader.base (tokens b))) j.val) = _
  rw [ReaderPadding.bos_full_extra (s := 0), ReadoutFeedback.first_full_raw_at L.base.base eps K heps hK tokens ht j]
  by_cases ha : a = 0 <;> simp [ReaderPadding.initial, EosRead.parameters, ha]

theorem raw_birth_frozen {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (k : ℕ) (a : Fin 2) (j : Fin (n + 1)) :
    (state L eps K c theta heps seed tokens k).caches.2.1 a (j.castAdd k) =
      bornKV (EosRead.head L.base.base.reader (a ≠ 0))
        (BosBounds.kappa p eps K j.val • pair (BosBounds.profile L.base.base.reader.base (tokens j) j.val)) := by
  have hh := Prefill.prompt_frozen (network L eps K c theta heps) seed
    (fun b => BosProtocol.embed L.base.base.reader.base (tokens b)) k ⟨1, by rw [fixed_depth]; decide⟩ a j
  change (state L eps K c theta heps seed tokens k).caches.2.1 a (j.castAdd k) =
    (Prefill.prefill (network L eps K c theta heps) seed
      (fun b => BosProtocol.embed L.base.base.reader.base (tokens b))).caches.2.1 a j at hh
  rw [hh, prefill_birth_at L eps K c theta heps hK seed tokens ht a j]

/-- All layers append the current key/value computed from the real layer input
before reading the inclusive cache. This specializes the standard runtime law. -/
theorem current_birth {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (k : ℕ)
    (i : Fin (network L eps K c theta heps).length) (a : Fin 2) :
    CausalNetwork.cacheAt (network L eps K c theta heps) (state L eps K c theta heps seed tokens (k + 1)).caches
      i a (Fin.last (n + 1 + k)) =
      bornKV (CausalNetwork.layerHead (network L eps K c theta heps) i a)
        (CausalNetwork.passInput (network L eps K c theta heps) (state L eps K c theta heps seed tokens k).caches
          (state L eps K c theta heps seed tokens k).hidden i) :=
  CausalNetwork.pass_current _ _ _ i a

end Coconut.BootSampleBirth
