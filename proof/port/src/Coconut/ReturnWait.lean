import Coconut.ReturnEntry

/-! READY and WAIT execute in the same 763-block example network as the
finite counter loop. The endpoint is CaptureReady, before actual capture or
return. Raw zero-query preparation is supplied by ReturnEntry.raw_prepared. -/
namespace Coconut.ReturnWait

open ReadySlots ReadyReset SampleSlots WaitClock WaitState ReturnNetwork

set_option maxHeartbeats 800000

theorem simulation {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (m : ℕ) (v : Vec p)
    (hv : ReadyNetwork.Prepared (SeedSlots.rl L.base) m v) (hbox : Box v)
    (hf : PrepareData.Control (SeedSlots.pl L.base) v 7)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) (k : ℕ) :
    k ≤ m + 1 → ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps) initial (k + 1)).hidden =
        b • pair (WaitFeedback.run (SeedSlots.sl L.base) (reset (SeedSlots.rl L.base) v) k) ∧
      EqualHeads L eps K c theta heps
        (Prefill.continueRun (network L eps K c theta heps) initial (k + 1)).caches := by
  induction k with
  | zero =>
    intro _
    obtain ⟨b, hb, hout⟩ := pass_ready L eps K c theta heps hK initial.caches hh m v hv hbox hf ha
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
    have hd : Waiting (SeedSlots.sl L.base) (m - k) (WaitFeedback.run (SeedSlots.sl L.base) (reset (SeedSlots.rl L.base) v) k) :=
      WaitFeedback.run_wait (SeedSlots.sl L.base) (m - k) k _ (by rw [Nat.sub_add_cancel (by omega : k ≤ m)]; exact ReadyNetwork.prepared_waiting (SeedSlots.rl L.base) m v hv)
    obtain ⟨d, hdpos, hout⟩ := pass_wait L eps K c theta heps hK _ hc _ hd hb
    refine ⟨d, hdpos, ?_, ?_⟩
    · rw [SampleFeedback.continue_hidden, heq]
      exact hout
    · rw [SampleFeedback.continue_cache]
      exact pass_heads L eps K c theta heps _ _ hc

/-- One reset pass, m doubling passes and one terminal pass. Live digital
stacks, including Dconst, stay zero; saved shadows retain their old values. -/
theorem terminal {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (m : ℕ) (v : Vec p)
    (hv : ReadyNetwork.Prepared (SeedSlots.rl L.base) m v) (hbox : Box v)
    (hf : PrepareData.Control (SeedSlots.pl L.base) v 7)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps) initial (m + 2)).hidden =
        b • pair (WaitFeedback.run (SeedSlots.sl L.base) (reset (SeedSlots.rl L.base) v) (m + 1)) ∧
      CaptureReady (SeedSlots.sl L.base) (WaitFeedback.run (SeedSlots.sl L.base) (reset (SeedSlots.rl L.base) v) (m + 1)) ∧
      (∀ j, WaitFeedback.run (SeedSlots.sl L.base) (reset (SeedSlots.rl L.base) v) (m + 1) (ReadySlots.control (SeedSlots.rl L.base) j) = if j.val = 2 then 1 else 0) ∧
      (∀ i, Shadow (SeedSlots.rl L.base) i → WaitFeedback.run (SeedSlots.sl L.base) (reset (SeedSlots.rl L.base) v) (m + 1) i = v i) ∧
      (∀ j, WaitFeedback.run (SeedSlots.sl L.base) (reset (SeedSlots.rl L.base) v) (m + 1) (NoPELayout.digital (SeedSlots.nl L.base) j) = 0) := by
  obtain ⟨b, hb, hout, _⟩ := simulation L eps K c theta heps hK initial hh m v hv hbox hf ha he (m + 1) (le_refl _)
  refine ⟨b, hb, hout, WaitFeedback.run_terminal (SeedSlots.sl L.base) m _ (ReadyNetwork.prepared_waiting (SeedSlots.rl L.base) m v hv),
    ?_, ReadyFeedback.saved_shadows (SeedSlots.rl L.base) v _, ReadyFeedback.cleared_digital (SeedSlots.rl L.base) v _⟩
  intro j
  rw [ReadyFeedback.canonical_controls, hv.carrier]

/-- The READY entry does not require old U, work slots or other program
non-control values to be zero. READY control is explicit here and derived on the raw path. -/
theorem reset_physical {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (m : ℕ) (v : Vec p)
    (hv : ReadyNetwork.Prepared (SeedSlots.rl L.base) m v) (hbox : Box v)
    (hf : PrepareData.Control (SeedSlots.pl L.base) v 7)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps) initial 1).hidden = b • pair (reset (SeedSlots.rl L.base) v) ∧
      Waiting (SeedSlots.sl L.base) m (reset (SeedSlots.rl L.base) v) ∧ reset (SeedSlots.rl L.base) v (reg (SeedSlots.sl L.base) 7) = 0 ∧
      (∀ i, width (SeedSlots.rl L.base) ≤ i.val → reset (SeedSlots.rl L.base) v i = 0) ∧
      (∀ j, reset (SeedSlots.rl L.base) v (ReadySlots.control (SeedSlots.rl L.base) j) = if j.val = 2 then 1 else 0) := by
  obtain ⟨b, hb, hout, _⟩ := simulation L eps K c theta heps hK initial hh m v hv hbox hf ha he 0 (by omega)
  refine ⟨b, hb, hout, ReadyNetwork.prepared_waiting (SeedSlots.rl L.base) m v hv, ?_, reset_clean (SeedSlots.rl L.base) v, ?_⟩
  · simp [reset_reg]
  · intro j; rw [reset_control, hv.carrier]

/-- Every generated second-reader zero KV is still inclusively appended,
so it contributes exp(0) to subsequent softmax denominators. -/
theorem generated_birth_zero {p t : ℕ} (L : ReturnSlots.Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (m : ℕ) (v : Vec p)
    (hv : ReadyNetwork.Prepared (SeedSlots.rl L.base) m v) (hbox : Box v)
    (hf : PrepareData.Control (SeedSlots.pl L.base) v 7)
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
    obtain ⟨b, hb, hout, hc⟩ := simulation L eps K c theta heps hK initial hh m v hv hbox hf ha he k (by omega)
    have hd : Waiting (SeedSlots.sl L.base) (m - k) (WaitFeedback.run (SeedSlots.sl L.base) (reset (SeedSlots.rl L.base) v) k) :=
      WaitFeedback.run_wait (SeedSlots.sl L.base) (m - k) k _ (by rw [Nat.sub_add_cancel (by omega : k ≤ m)]; exact ReadyNetwork.prepared_waiting (SeedSlots.rl L.base) m v hv)
    dsimp only
    rw [hout]
    exact pass_birth_zero L eps K c theta heps hK _ hc _ hd.ready hb head

/-- The concrete caller, seed loop and READY/WAIT segment are connected
using this network's own hidden state and unchanged caches at the boundary. -/
theorem raw_capture_ready {p n : ℕ} (L : ReturnSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let bs := network L eps K c (23 / 100) heps
    let s := Prefill.continueRun bs (Prefill.prefill bs seed
      (fun j => BosProtocol.embed (SeedSlots.nl L.base).base.reader.base (BootSampleInput.prompt bits j))) (SeedCounter.rounds p 0 + 9)
    let v := SeedEntry.endpoint L.base c n
    ∃ b : ℝ, 0 < b ∧ (Prefill.continueRun bs s (SeedCounter.rounds p 0 + 2)).hidden =
      b • pair (WaitFeedback.run (SeedSlots.sl L.base) (reset (SeedSlots.rl L.base) v) (SeedCounter.rounds p 0 + 1)) ∧
      CaptureReady (SeedSlots.sl L.base) (WaitFeedback.run (SeedSlots.sl L.base) (reset (SeedSlots.rl L.base) v) (SeedCounter.rounds p 0 + 1)) := by
  dsimp only
  obtain ⟨a,ha,he,hp,hbox⟩ := ReturnEntry.raw_prepared L eps K c heps hK hc hn seed bits
  obtain ⟨b,hb,hout,hcap,_,_,_⟩ := terminal L eps K c (23 / 100) heps hK _
    (continue_heads L eps K c (23 / 100) heps seed _ (SeedCounter.rounds p 0 + 9)) _ _ hp hbox (ReturnEntry.endpoint_control L c hc hn) ha he
  exact ⟨b,hb,hout,hcap⟩

theorem example_timing : SeedCounter.rounds 400 0 + 9 = 22 ∧
    (SeedCounter.rounds 400 0 + 9) + (SeedCounter.rounds 400 0 + 2) = 37 := by
  have hu : Nat.clog 2 400 ≤ 9 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by norm_num)
  have hl : 8 < Nat.clog 2 400 := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by norm_num)
  unfold SeedCounter.rounds
  omega

end Coconut.ReturnWait
