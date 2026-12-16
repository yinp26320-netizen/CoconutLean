import Coconut.ReadyNetwork

/-! READY reset and its ensuing bounded WAIT phase use one fixed network and
one cache type. Only the real hidden vector is fed back; no cleanup, scale
repair or logical witness is inserted between positions. -/
namespace Coconut.ReadyFeedback

open ReadySlots ReadyReset ReadyNetwork SampleSlots WaitClock WaitState

theorem simulation {p t : ℕ} (L : ReadySlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c heps) t)
    (hh : EqualHeads L eps K c heps initial.caches) (m : ℕ) (v : Vec p) (hv : Prepared L m v)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) (k : ℕ) :
    k ≤ m + 1 → ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c heps) initial (k + 1)).hidden =
        b • pair (WaitFeedback.run L.base (reset L v) k) ∧
      EqualHeads L eps K c heps (Prefill.continueRun (network L eps K c heps) initial (k + 1)).caches := by
  induction k with
  | zero =>
    intro _
    obtain ⟨b, hb, hout⟩ := pass_ready L eps K c heps hK initial.caches hh m v hv ha
    refine ⟨b, hb, ?_, ?_⟩
    · change (CausalNetwork.pass (network L eps K c heps) initial.caches initial.hidden).1 = b • pair (reset L v)
      rw [he]
      exact hout
    · exact pass_heads L eps K c heps _ _ hh
  | succ k ih =>
    intro hk
    obtain ⟨b, hb, heq, hc⟩ := ih (by omega)
    have hd : Waiting L.base (m - k) (WaitFeedback.run L.base (reset L v) k) :=
      WaitFeedback.run_wait L.base (m - k) k _ (by convert prepared_waiting L m v hv using 1; omega)
    obtain ⟨d, hdpos, hout⟩ := pass_wait L eps K c heps hK _ hc (m - k) _ hd hb
    refine ⟨d, hdpos, ?_, ?_⟩
    · rw [SampleFeedback.continue_hidden, heq]
      exact hout
    · rw [SampleFeedback.continue_cache]
      exact pass_heads L eps K c heps _ _ hc

theorem canonical_controls {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (k : ℕ)
    (j : Fin L.base.base.base.controls) :
    WaitFeedback.run L.base (reset L v) k (control L j) = if j.val = 2 then v (reg L.base 0) else 0 := by
  rw [WaitFeedback.run_high L.base _ k _ (le_trans (by decide) (control_range L j).1) (control_before L j), reset_control]

theorem saved_shadows {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (k : ℕ) (i : Fin p) (hi : Shadow L i) :
    WaitFeedback.run L.base (reset L v) k i = v i := by
  have hb := bounds L
  have hlo : 17 ≤ i.val := by unfold Shadow at hi; omega
  rw [WaitFeedback.run_high L.base _ k i hlo (shadow_before L i hi), reset_shadow L v i hi]

theorem cleared_digital {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (k : ℕ) (j : Fin L.base.base.digitalCount) :
    WaitFeedback.run L.base (reset L v) k (NoPELayout.digital L.base.base j) = 0 := by
  have hb := bounds L
  have hd := NoPELayout.digital_range L.base.base j
  have hlo : 17 ≤ (NoPELayout.digital L.base.base j).val := by omega
  have hhi : (NoPELayout.digital L.base.base j).val < width L := by omega
  rw [WaitFeedback.run_high L.base _ k _ hlo hhi, reset_digital]

/-- READY consumes one pass; m clock doublings and the terminal WAIT pass
follow. C is enabled only after the final pass's two readers have run. -/
theorem terminal {p t : ℕ} (L : ReadySlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c heps) t)
    (hh : EqualHeads L eps K c heps initial.caches) (m : ℕ) (v : Vec p) (hv : Prepared L m v)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c heps) initial (m + 2)).hidden =
        b • pair (WaitFeedback.run L.base (reset L v) (m + 1)) ∧
      CaptureReady L.base (WaitFeedback.run L.base (reset L v) (m + 1)) ∧
      (∀ j, WaitFeedback.run L.base (reset L v) (m + 1) (control L j) = if j.val = 2 then 1 else 0) ∧
      (∀ i, Shadow L i → WaitFeedback.run L.base (reset L v) (m + 1) i = v i) := by
  obtain ⟨b, hb, hout, _⟩ := simulation L eps K c heps hK initial hh m v hv ha he (m + 1) (le_refl _)
  refine ⟨b, hb, hout, WaitFeedback.run_terminal L.base m _ (prepared_waiting L m v hv), ?_, saved_shadows L v _⟩
  intro j
  rw [canonical_controls, hv.carrier]

/-- In particular old U, compiler work and every non-CAPTURE program flag
need no zero-entry premise: their first-pass values come from the real reset. -/
theorem reset_physical {p t : ℕ} (L : ReadySlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c heps) t)
    (hh : EqualHeads L eps K c heps initial.caches) (m : ℕ) (v : Vec p) (hv : Prepared L m v)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c heps) initial 1).hidden = b • pair (reset L v) ∧
      Waiting L.base m (reset L v) ∧ reset L v (reg L.base 7) = 0 ∧
      (∀ i, width L ≤ i.val → reset L v i = 0) ∧
      (∀ j, reset L v (control L j) = if j.val = 2 then 1 else 0) := by
  obtain ⟨b, hb, hout, _⟩ := simulation L eps K c heps hK initial hh m v hv ha he 0 (by omega)
  refine ⟨b, hb, hout, prepared_waiting L m v hv, ?_, reset_clean L v, ?_⟩
  · simp [reset_reg]
  · intro j; rw [reset_control, hv.carrier]

theorem old_frozen {p t : ℕ} (L : ReadySlots.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (initial : FeedbackPrefix.State (network L eps K c heps) t) (k : ℕ)
    (i : Fin (network L eps K c heps).length) (head : Fin 2) (j : Fin t) :
    CausalNetwork.cacheAt (network L eps K c heps)
      (Prefill.continueRun (network L eps K c heps) initial k).caches i head (j.castAdd k) =
        CausalNetwork.cacheAt (network L eps K c heps) initial.caches i head j :=
  SampleFeedback.old_frozen _ initial k i head j

/-- Every generated second-reader entry through the terminating WAIT pass
is zero but remains stored, contributing exp(0) to each later denominator. -/
theorem generated_birth_zero {p t : ℕ} (L : ReadySlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c heps) t)
    (hh : EqualHeads L eps K c heps initial.caches) (m : ℕ) (v : Vec p) (hv : Prepared L m v)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) (k : ℕ) (hk : k ≤ m + 1) (head : Fin 2) :
    let s := Prefill.continueRun (network L eps K c heps) initial k
    let kv := (CausalNetwork.pass (network L eps K c heps) s.caches s.hidden).2.2.1 head (Fin.last (t + k))
    kv.key = 0 ∧ kv.value = 0 := by
  cases k with
  | zero =>
    dsimp only [Prefill.continueRun]
    rw [he]
    exact pass_birth_zero L eps K c heps hK _ hh v hv.initialized ha head
  | succ k =>
    obtain ⟨b, hb, hout, hc⟩ := simulation L eps K c heps hK initial hh m v hv ha he k (by omega)
    have hd : Waiting L.base (m - k) (WaitFeedback.run L.base (reset L v) k) :=
      WaitFeedback.run_wait L.base (m - k) k _ (by convert prepared_waiting L m v hv using 1; omega)
    dsimp only
    rw [hout]
    exact pass_birth_zero L eps K c heps hK _ hc _ hd.ready hb head

/-- A caller may supply a prepared state reached by this same network's
prefill/feedback. Its head-history equality is derived, not assumed. This
does not establish that a raw BOS/input/EOS prefix reaches Prepared. -/
theorem prefill_entry {p n : ℕ} (L : ReadySlots.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (x : Fin n → Phys p) (j m : ℕ) (v : Vec p) (hv : Prepared L m v)
    {a : ℝ} (ha : 0 < a)
    (he : (Prefill.continueRun (network L eps K c heps) (Prefill.prefill (network L eps K c heps) seed x) j).hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c heps)
        (Prefill.continueRun (network L eps K c heps) (Prefill.prefill (network L eps K c heps) seed x) j) (m + 2)).hidden =
          b • pair (WaitFeedback.run L.base (reset L v) (m + 1)) ∧
      CaptureReady L.base (WaitFeedback.run L.base (reset L v) (m + 1)) := by
  obtain ⟨b, hb, hout, hc, _, _⟩ := terminal L eps K c heps hK _ (continue_heads L eps K c heps seed x j) m v hv ha he
  exact ⟨b, hb, hout, hc⟩

end Coconut.ReadyFeedback
