import Coconut.SeedScale

/-! The scale entering CAPTURE's second reader is computed from the real
READY/WAIT recurrence, including CAPTURE's first full POST-LN block. -/
namespace Coconut.CaptureScale

open SeedSlots SeedScale WaitNorm ScaleProfile

set_option maxHeartbeats 1000000

def readRows (N m : ℕ) : List (ℚ × ℚ) := runRows N m (m+1) ++ [(0,0)]
theorem readRows_length (N m : ℕ) : (readRows N m).length = (m+1)*(N+5)+1 := by
  simp [readRows,runRows_length]

noncomputable def readScale {p : ℕ} (L : Layout p) (eps K theta : ℚ) (a : ℝ) (v : Vec p) (m : ℕ) : ℝ :=
  BosProtocol.gainScale eps K (runScale L eps K theta a (ReadyReset.reset (rl L) v) (m+1))
    (WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (m+1))

theorem readScale_pos {p : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    {a : ℝ} (ha : 0 < a) (v : Vec p) (m : ℕ) : 0 < readScale L eps K theta a v m :=
  BosProtocol.gainScale_pos heps hK (runScale_pos L eps K theta heps hK ha _ _) _

theorem read_inverse {p m : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (v : Vec p) (hv : ReadyNetwork.Prepared (rl L) m v) {a : ℝ} (ha : 0 < a) :
    (readScale L eps K theta a v m)⁻¹^2 =
      (coefficients p eps K (readRows (SeedNorm.body L theta).length m)).1 * base (rl L) v +
      (coefficients p eps K (readRows (SeedNorm.body L theta).length m)).2 +
        (beta eps K : ℝ)^((m+1)*(6*width L+51)+1) * a⁻¹^2 := by
  have he : (readScale L eps K theta a v m)⁻¹^2 =
      evolve p eps K ((readRows (SeedNorm.body L theta).length m).map (row (base (rl L) v))) (a⁻¹^2) := by
    rw [readScale,gain_inverse eps K heps hK (runScale_pos L eps K theta heps hK ha _ _),
      WaitProfile.terminal_norm (rl L) v hv,run_inverse L eps K theta heps hK v hv ha _ (le_refl _),
      readRows,List.map_append,evolve_append]
    simp [evolve,row]
  rw [he,evolve_coefficients,readRows_length,SeedNorm.body_length]

theorem run_pair {p t m : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t)
    (hh : SeedNetwork.EqualHeads L eps K c theta heps initial.caches)
    (v : Vec p) (hv : WaitState.Waiting (sl L) m v) {a : ℝ} (ha : 0 < a)
    (he : initial.hidden = a • pair v) (k : ℕ) (hk : k ≤ m+1) :
    (Prefill.continueRun (SeedNetwork.network L eps K c theta heps) initial k).hidden =
      runScale L eps K theta a v k • pair (WaitFeedback.run (sl L) v k) ∧
    SeedNetwork.EqualHeads L eps K c theta heps
      (Prefill.continueRun (SeedNetwork.network L eps K c theta heps) initial k).caches := by
  induction k with
  | zero => exact ⟨he,hh⟩
  | succ k ih =>
    obtain ⟨heq,hc⟩ := ih (by omega)
    have hw : WaitState.Waiting (sl L) (m-k) (WaitFeedback.run (sl L) v k) :=
      WaitFeedback.run_wait (sl L) (m-k) k v (by rwa [Nat.sub_add_cancel (by omega : k ≤ m)])
    refine ⟨?_,?_⟩
    · rw [SampleFeedback.continue_hidden,heq,pass_pair L eps K c theta heps hK _ hc _ hw.ready hw.capture
        (runScale_pos L eps K theta heps hK ha _ _),SeedSuppression.compiled_wait L theta _ hw]
      rfl
    · rw [SampleFeedback.continue_cache]
      exact SeedNetwork.pass_heads L eps K c theta heps _ _ hc

noncomputable def readInput {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t) : Phys p :=
  (AttentionBlock.step (BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps) s.caches.1 s.hidden).1

theorem readInput_pair {p t m : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t)
    (hh : SeedNetwork.EqualHeads L eps K c theta heps initial.caches)
    (v : Vec p) (hv : ReadyNetwork.Prepared (rl L) m v) {a : ℝ} (ha : 0 < a)
    (he : initial.hidden = a • pair (ReadyReset.reset (rl L) v)) :
    readInput L eps K c theta heps (Prefill.continueRun (SeedNetwork.network L eps K c theta heps) initial (m+1)) =
      readScale L eps K theta a v m • pair (WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (m+1)) := by
  obtain ⟨heq,hc⟩ := run_pair L eps K c theta heps hK initial hh _
    (ReadyNetwork.prepared_waiting (rl L) m v hv) ha he (m+1) (le_refl _)
  have hr := (WaitFeedback.run_terminal (sl L) m _ (ReadyNetwork.prepared_waiting (rl L) m v hv)).ready
  have hraw : BosRead.raw (nl L).base.reader.base
      (runScale L eps K theta a (ReadyReset.reset (rl L) v) (m+1) •
        pair (WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (m+1))) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw (nl L).base _ (Initialization.ready_smul (nl L).base _ _ hr)
  rw [readInput,heq,BosProtocol.inactive_paired (nl L).base.reader.base eps K heps hK _
    (runScale_pos L eps K theta heps hK ha _ _) _ hc.1 hraw]
  rfl

theorem coordinate_formula {p m : ℕ} (L : Layout p) (v : Vec p) {r d : ℝ} (hr : 0 < r)
    (hd : r⁻¹^2 = d) :
    (r • pair (WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (m+1))) (Sum.inl (reg L 8)) =
      -v (ReadySlots.qprep (rl L)) / Real.sqrt d := by
  have hs : Real.sqrt d = r⁻¹ := by rw [← hd,Real.sqrt_sq_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  change r * WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (m+1) (reg L 8) = _
  rw [WaitProfile.query_preserved,hs,div_inv_eq_mul]
  ring

end Coconut.CaptureScale
