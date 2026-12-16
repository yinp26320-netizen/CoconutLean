import Coconut.UnifiedInput

/-! The BOOT/SAMPLE/READY/WAIT network stays fixed across the READY/WAIT
segment, ending at CaptureReady. The physical hidden vector and the same layer caches are the only
recursive execution state. Request preparation remains a caller obligation. -/
namespace Coconut.UnifiedFeedback

open ReadySlots ReadyReset SampleSlots WaitClock WaitState UnifiedNetwork

set_option maxHeartbeats 800000

theorem simulation {p t : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (m : ℕ) (v : Vec p)
    (hv : ReadyNetwork.Prepared L.base m v) (hbox : Box v)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) (k : ℕ) :
    k ≤ m + 1 → ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps) initial (k + 1)).hidden =
        b • pair (WaitFeedback.run L.base.base (reset L.base v) k) ∧
      EqualHeads L eps K c theta heps
        (Prefill.continueRun (network L eps K c theta heps) initial (k + 1)).caches := by
  induction k with
  | zero =>
    intro _
    obtain ⟨b, hb, hout⟩ := pass_ready L eps K c theta heps hK initial.caches hh m v hv hbox ha
    refine ⟨b, hb, ?_, ?_⟩
    · rw [SampleFeedback.continue_hidden]
      simp only [Prefill.continueRun, WaitFeedback.run]
      rw [he]
      exact hout
    · rw [SampleFeedback.continue_cache]
      simp only [Prefill.continueRun]
      exact pass_heads L eps K c theta heps _ _ hh
  | succ k ih =>
    intro hk
    obtain ⟨b, hb, heq, hc⟩ := ih (by omega)
    have hd : Waiting L.base.base (m - k) (WaitFeedback.run L.base.base (reset L.base v) k) :=
      WaitFeedback.run_wait L.base.base (m - k) k _ (by rw [Nat.sub_add_cancel (by omega : k ≤ m)]; exact ReadyNetwork.prepared_waiting L.base m v hv)
    obtain ⟨d, hdpos, hout⟩ := pass_wait L eps K c theta heps hK _ hc _ hd hb
    refine ⟨d, hdpos, ?_, ?_⟩
    · rw [SampleFeedback.continue_hidden, heq]
      exact hout
    · rw [SampleFeedback.continue_cache]
      exact pass_heads L eps K c theta heps _ _ hc

/-- One reset pass, m doubling passes and one terminal pass. Live digital
stacks, including Dconst, stay zero; saved shadows retain their old values. -/
theorem terminal {p t : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (m : ℕ) (v : Vec p)
    (hv : ReadyNetwork.Prepared L.base m v) (hbox : Box v)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps) initial (m + 2)).hidden =
        b • pair (WaitFeedback.run L.base.base (reset L.base v) (m + 1)) ∧
      CaptureReady L.base.base (WaitFeedback.run L.base.base (reset L.base v) (m + 1)) ∧
      (∀ j, WaitFeedback.run L.base.base (reset L.base v) (m + 1) (ReadySlots.control L.base j) = if j.val = 2 then 1 else 0) ∧
      (∀ i, Shadow L.base i → WaitFeedback.run L.base.base (reset L.base v) (m + 1) i = v i) ∧
      (∀ j, WaitFeedback.run L.base.base (reset L.base v) (m + 1) (NoPELayout.digital L.base.base.base j) = 0) := by
  obtain ⟨b, hb, hout, _⟩ := simulation L eps K c theta heps hK initial hh m v hv hbox ha he (m + 1) (le_refl _)
  refine ⟨b, hb, hout, WaitFeedback.run_terminal L.base.base m _ (ReadyNetwork.prepared_waiting L.base m v hv),
    ?_, ReadyFeedback.saved_shadows L.base v _, ReadyFeedback.cleared_digital L.base v _⟩
  intro j
  rw [ReadyFeedback.canonical_controls, hv.carrier]

/-- The READY entry does not require old U, work slots or other program
flags to be zero. Their zero/canonical outputs follow from the actual Fend. -/
theorem reset_physical {p t : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (m : ℕ) (v : Vec p)
    (hv : ReadyNetwork.Prepared L.base m v) (hbox : Box v)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps) initial 1).hidden = b • pair (reset L.base v) ∧
      Waiting L.base.base m (reset L.base v) ∧ reset L.base v (reg L.base.base 7) = 0 ∧
      (∀ i, width L.base ≤ i.val → reset L.base v i = 0) ∧
      (∀ j, reset L.base v (ReadySlots.control L.base j) = if j.val = 2 then 1 else 0) := by
  obtain ⟨b, hb, hout, _⟩ := simulation L eps K c theta heps hK initial hh m v hv hbox ha he 0 (by omega)
  refine ⟨b, hb, hout, ReadyNetwork.prepared_waiting L.base m v hv, ?_, reset_clean L.base v, ?_⟩
  · simp [reset_reg]
  · intro j; rw [reset_control, hv.carrier]

/-- Every generated second-reader zero KV is still inclusively appended,
so it contributes exp(0) to subsequent softmax denominators. -/
theorem generated_birth_zero {p t : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (m : ℕ) (v : Vec p)
    (hv : ReadyNetwork.Prepared L.base m v) (hbox : Box v)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) (k : ℕ) (hk : k ≤ m + 1) (head : Fin 2) :
    let s := Prefill.continueRun (network L eps K c theta heps) initial k
    let kv := (CausalNetwork.pass (network L eps K c theta heps) s.caches s.hidden).2.2.1 head (Fin.last (t + k))
    kv.key = 0 ∧ kv.value = 0 := by
  cases k with
  | zero =>
    dsimp only [Prefill.continueRun]
    rw [he]
    exact pass_birth_zero L eps K c theta heps hK _ hh v hv.initialized ha head
  | succ k =>
    obtain ⟨b, hb, hout, hc⟩ := simulation L eps K c theta heps hK initial hh m v hv hbox ha he k (by omega)
    have hd : Waiting L.base.base (m - k) (WaitFeedback.run L.base.base (reset L.base v) k) :=
      WaitFeedback.run_wait L.base.base (m - k) k _ (by rw [Nat.sub_add_cancel (by omega : k ≤ m)]; exact ReadyNetwork.prepared_waiting L.base m v hv)
    dsimp only
    rw [hout]
    exact pass_birth_zero L eps K c theta heps hK _ hc _ hd.ready hb head

/-- This conditional caller interface uses the unified network's own
prefill, feedback and caches. Reaching Prepared still requires a program. -/
theorem prefill_entry {p n : ℕ} (L : UnifiedSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (x : Fin n → Phys p) (j m : ℕ) (v : Vec p)
    (hv : ReadyNetwork.Prepared L.base m v) (hbox : Box v)
    {a : ℝ} (ha : 0 < a)
    (he : (Prefill.continueRun (network L eps K c theta heps) (Prefill.prefill (network L eps K c theta heps) seed x) j).hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps)
        (Prefill.continueRun (network L eps K c theta heps) (Prefill.prefill (network L eps K c theta heps) seed x) j) (m + 2)).hidden =
          b • pair (WaitFeedback.run L.base.base (reset L.base v) (m + 1)) ∧
      CaptureReady L.base.base (WaitFeedback.run L.base.base (reset L.base v) (m + 1)) := by
  obtain ⟨b, hb, hout, hc, _, _, _⟩ := terminal L eps K c theta heps hK _
    (continue_heads L eps K c theta heps seed x j) m v hv hbox ha he
  exact ⟨b, hb, hout, hc⟩

end Coconut.UnifiedFeedback
