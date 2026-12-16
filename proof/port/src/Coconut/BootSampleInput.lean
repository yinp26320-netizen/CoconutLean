import Coconut.BootSampleBirth

/-! Literal BOS, input bits, EOS prompts, including the empty input word.
The fixed network parameters do not depend on the word or its length. -/
namespace Coconut.BootSampleInput

open SampleSlots BootSampleNetwork BootSampleFeedback

def prompt {n : ℕ} (bits : Fin n → Bool) (i : Fin (n + 2)) : BosProtocol.Token :=
  if h0 : i.val = 0 then .bos
  else if he : i.val = n + 1 then .eos
  else if bits ⟨i.val - 1, by have := i.isLt; omega⟩ then .bit1 else .bit0

theorem prompt_bos {n : ℕ} (bits : Fin n → Bool) (i : Fin (n + 2)) :
    prompt bits i = .bos ↔ i.val = 0 := by
  unfold prompt
  split_ifs <;> simp_all

theorem prompt_eos {n : ℕ} (bits : Fin n → Bool) (i : Fin (n + 2)) :
    prompt bits i = .eos ↔ i.val = n + 1 := by
  unfold prompt
  split_ifs <;> simp_all

theorem prompt_bit {n : ℕ} (bits : Fin n → Bool) (j : Fin n) :
    prompt bits ⟨j.val + 1, by omega⟩ = if bits j then .bit1 else .bit0 := by
  have hj := j.isLt
  simp [prompt, show j.val ≠ n by omega]

/-- At feedback index zero the last supplied EOS output is already LENGTH.
No extra seed token, external reset or different-network handoff is inserted. -/
theorem word_entry {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (bits : Fin n → Bool) :
    ∃ a : ℝ, 0 < a ∧
      (state L eps K c theta heps seed (prompt bits) 0).hidden =
        a • pair (BootTransition.profile L.base c (BosRead.fingerprint (n + 1)) true) :=
  prefill_profile L eps K c theta heps hK seed (prompt bits) (prompt_bos bits)

/-- Raw-word theorem: every finite binary word reaches the first exact length
branch after two full-hidden feedback positions in one fixed rational network. -/
theorem word_first_two {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (bits : Fin n → Bool) :
    ∃ b : ℝ, 0 < b ∧
      (∀ j : Fin 4, (state L eps K c (23 / 100) heps seed (prompt bits) 2).hidden (.inl (pc L j)) =
        b * (if j = SampleFlow.target (decide (n ≤ 1)) then 1 else 0)) ∧
      (state L eps K c (23 / 100) heps seed (prompt bits) 2).hidden (.inl (bit L)) =
        b * SampleFlow.boolReal (decide (n ≤ 1)) ∧
      (∀ i : Fin p, NoPELayout.workStart L.base ≤ i.val →
        (state L eps K c (23 / 100) heps seed (prompt bits) 2).hidden (.inl i) = 0) := by
  have h := raw_first_two L eps K c heps hK seed (prompt bits) (prompt_bos bits) (by omega)
  have he : decide (n + 1 ≤ 2) = decide (n ≤ 1) := by
    simp only [show n + 1 ≤ 2 ↔ n ≤ 1 by omega]
  simpa only [he] using h

theorem word_ready {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :
    ∃ w : Vec p, Initialization.Ready L.base.base w ∧
      (state L eps K c theta heps seed (prompt bits) k).hidden = pair w :=
  raw_ready L eps K c theta heps hK seed (prompt bits) (prompt_bos bits) k

end Coconut.BootSampleInput
