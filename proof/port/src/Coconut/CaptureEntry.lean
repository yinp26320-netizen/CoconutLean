import Coconut.CaptureScale

/-! The CAPTURE read-input scale is a consequence of the same network's
execution. The raw corollary is the fixed zero-query caller of round 19. -/
namespace Coconut.CaptureEntry

open SeedSlots WaitNorm ScaleProfile CaptureScale

set_option maxHeartbeats 1000000

def coeff {p : ℕ} (L : Layout p) (eps K theta : ℚ) (m : ℕ) : ℚ × ℚ :=
  coefficients p eps K (readRows (SeedNorm.body L theta).length m)
noncomputable def residual {p : ℕ} (L : Layout p) (eps K : ℚ) (m : ℕ) (a : ℝ) : ℝ :=
  (beta eps K : ℝ)^((m+1)*(6*width L+51)+1) * a⁻¹^2
noncomputable def denominator {p : ℕ} (L : Layout p) (eps K theta : ℚ) (m : ℕ) (v : Vec p) (a : ℝ) : ℝ :=
  (coeff L eps K theta m).1 * base (rl L) v + (coeff L eps K theta m).2 + residual L eps K m a

theorem denominator_positive {p m : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (v : Vec p) (hv : ReadyNetwork.Prepared (rl L) m v) {a : ℝ} (ha : 0 < a) :
    0 < denominator L eps K theta m v a := by
  have h : (readScale L eps K theta a v m)⁻¹^2 = denominator L eps K theta m v a :=
    read_inverse L eps K theta heps hK v hv ha
  rw [← h]
  exact sq_pos_of_pos (inv_pos.mpr (readScale_pos L eps K theta heps hK ha v m))

theorem residual_positive {p : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (m : ℕ) (a : ℝ) : 0 ≤ residual L eps K m a :=
  ScaleProfile.residual_nonneg eps K heps hK _ a

theorem paper_decomposition {p : ℕ} (L : Layout p) (eps K theta : ℚ) (m : ℕ) (v : Vec p) (a : ℝ) :
    denominator L eps K theta m v a =
      ((coeff L eps K theta m).1 * (4 + saved (rl L) v) + (coeff L eps K theta m).2) +
        (coeff L eps K theta m).1 * v (ReadySlots.qprep (rl L))^2 + residual L eps K m a := by
  unfold denominator base
  ring

theorem from_prepared {p t m : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t)
    (hh : SeedNetwork.EqualHeads L eps K c theta heps initial.caches)
    (v : Vec p) (hv : ReadyNetwork.Prepared (rl L) m v) (hb : WaitClock.Box v)
    {a0 : ℝ} (ha0 : 0 < a0) (he0 : initial.hidden = a0 • pair v) :
    let bs := SeedNetwork.network L eps K c theta heps
    let committed := Prefill.continueRun bs initial 1
    let terminal := Prefill.continueRun bs committed (m+1)
    let w := WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (m+1)
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧
      committed.hidden = a • pair (ReadyReset.reset (rl L) v) ∧
      readInput L eps K c theta heps terminal = r • pair w ∧
      r⁻¹^2 = denominator L eps K theta m v a ∧
      0 < denominator L eps K theta m v a ∧ 0 ≤ residual L eps K m a ∧
      readInput L eps K c theta heps terminal (Sum.inl (reg L 8)) =
        -v (ReadySlots.qprep (rl L)) / Real.sqrt (denominator L eps K theta m v a) ∧
      WaitState.CaptureReady (sl L) w := by
  dsimp only
  obtain ⟨a,ha,he,hh'⟩ := SeedWait.simulation L eps K c theta heps hK initial hh m v hv hb ha0 he0 0 (by omega)
  have hc : (Prefill.continueRun (SeedNetwork.network L eps K c theta heps) initial 1).hidden =
      a • pair (ReadyReset.reset (rl L) v) := he
  have hout := readInput_pair L eps K c theta heps hK _ hh' v hv ha hc
  have hi : (readScale L eps K theta a v m)⁻¹^2 = denominator L eps K theta m v a :=
    read_inverse L eps K theta heps hK v hv ha
  refine ⟨a,readScale L eps K theta a v m,ha,readScale_pos L eps K theta heps hK ha v m,hc,hout,hi,
    denominator_positive L eps K theta heps hK v hv ha,residual_positive L eps K heps hK m a,?_,?_⟩
  · rw [hout]
    exact coordinate_formula L v (readScale_pos L eps K theta heps hK ha v m) hi
  · exact WaitFeedback.run_terminal (sl L) m _ (ReadyNetwork.prepared_waiting (rl L) m v hv)

theorem raw_entry {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let bs := SeedNetwork.network L eps K c (23/100) heps
    let prepared := Prefill.continueRun bs (Prefill.prefill bs seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (SeedCounter.rounds p 0+9)
    let committed := Prefill.continueRun bs prepared 1
    let terminal := Prefill.continueRun bs committed (SeedCounter.rounds p 0+1)
    let v := SeedEntry.endpoint L c n
    let w := WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (SeedCounter.rounds p 0+1)
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ committed.hidden = a • pair (ReadyReset.reset (rl L) v) ∧
      readInput L eps K c (23/100) heps terminal = r • pair w ∧
      r⁻¹^2 = denominator L eps K (23/100) (SeedCounter.rounds p 0) v a ∧
      0 < denominator L eps K (23/100) (SeedCounter.rounds p 0) v a ∧
      0 ≤ residual L eps K (SeedCounter.rounds p 0) a ∧
      readInput L eps K c (23/100) heps terminal (Sum.inl (reg L 8)) =
        -v (ReadySlots.qprep (rl L)) / Real.sqrt (denominator L eps K (23/100) (SeedCounter.rounds p 0) v a) ∧
      WaitState.CaptureReady (sl L) w := by
  dsimp only
  obtain ⟨a0,ha0,he0,hv,hb⟩ := SeedEntry.raw_prepared L eps K c heps hK hc hn seed bits
  exact from_prepared L eps K c (23/100) heps hK _
    (SeedNetwork.continue_heads L eps K c (23/100) heps seed _ (SeedCounter.rounds p 0+9)) _ hv hb ha0 he0

end Coconut.CaptureEntry
