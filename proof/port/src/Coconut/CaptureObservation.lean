import Coconut.CaptureEntry

/-! The actual second reader consumes the computed read-input vector and
keeps its fresh observations through both POST-LNs. This is before the
still-unimplemented CAPTURE/RETURN ordinary groups and shared commit. -/
namespace Coconut.CaptureObservation

open SeedSlots CaptureScale

set_option maxHeartbeats 1000000

noncomputable def outputs {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t) : Fin 2 → Vec p :=
  fun h => attention ((Initialization.parameters (nl L).base eps K c heps).heads h)
    (s.caches.2.1 h) (readInput L eps K c theta heps s)
noncomputable def observed {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t) : Vec p :=
  EosRead.observations (nl L).base.reader (outputs L eps K c theta heps s)
noncomputable def result {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t) : Phys p :=
  (AttentionBlock.step (ReaderPadding.initial (r := 2) (nl L).base eps K c heps)
    s.caches.2.1 (readInput L eps K c theta heps s)).1

theorem old_observations_zero {p : ℕ} (L : Layout p) (v : Vec p) (k : ℕ) :
    WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) k (reg L 15) = 0 ∧
    WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) k (reg L 16) = 0 := by
  induction k with
  | zero => simp [WaitFeedback.run,ReadyReset.reset_reg]
  | succ k ih => simpa only [WaitFeedback.run,WaitClock.step_reg,Fin.reduceEq,ite_false,false_or] using ih

theorem result_pair {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t)
    (w : Vec p) (hw : Initialization.Ready (nl L).base w) (r : ℝ)
    (he : readInput L eps K c theta heps s = r • pair w) :
    let u := r • w + observed L eps K c theta heps s
    ∃ d : ℝ, 0 < d ∧ result L eps K c theta heps s = d • pair u ∧
      Initialization.Ready (nl L).base u := by
  dsimp only
  let u := r • w + observed L eps K c theta heps s
  let d := nextScale eps K (Initialization.matrix (nl L).base c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 1 u
  refine ⟨d,nextScale_pos heps hK _ _ _ (by norm_num) u,?_,?_⟩
  · rw [result,ReaderPadding.initial_step_zero]
    change AttentionBlock.finish (Initialization.parameters (nl L).base eps K c heps)
      (readInput L eps K c theta heps s) (outputs L eps K c theta heps s) = _
    rw [he,← pair_smul,InitProtocol.finish_initialized (nl L).base eps K c heps hK _
      (Initialization.ready_smul (nl L).base r w hw)]
    rfl
  · exact InitProtocol.ready_add_observations (nl L).base _ (Initialization.ready_smul (nl L).base r w hw) _

theorem observed_coordinates {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t) :
    observed L eps K c theta heps s (reg L 15) =
      outputs L eps K c theta heps s 0 (reg L 0) - outputs L eps K c theta heps s 1 (reg L 0) ∧
    observed L eps K c theta heps s (reg L 16) =
      outputs L eps K c theta heps s 0 (reg L 1) - outputs L eps K c theta heps s 1 (reg L 1) := by
  norm_num [observed,EosRead.observations,BosRead.unit,EosRead.slot,reg,SampleSlots.reg,
    Initialization.slot,Fin.ext_iff,Fin.coe_ofNat_eq_mod]

theorem incoming_observations {p t m : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t) (v : Vec p) (r : ℝ) :
    let w := WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (m+1)
    (r • w + observed L eps K c theta heps s) (reg L 15) = observed L eps K c theta heps s (reg L 15) ∧
    (r • w + observed L eps K c theta heps s) (reg L 16) = observed L eps K c theta heps s (reg L 16) := by
  dsimp only
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,(old_observations_zero L v (m+1)).1,
    (old_observations_zero L v (m+1)).2,mul_zero,zero_add,and_self]

theorem shadow_preserved {p t m : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t) (v : Vec p) (r : ℝ)
    (i : Fin p) (hi : ReadySlots.Shadow (rl L) i) :
    (r • WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (m+1) + observed L eps K c theta heps s) i = r * v i := by
  have hb := ReadySlots.bounds (rl L)
  have h15 : i.val ≠ 15 := by unfold ReadySlots.Shadow at hi; omega
  have h16 : i.val ≠ 16 := by unfold ReadySlots.Shadow at hi; omega
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ReadyFeedback.saved_shadows (rl L) v _ i hi,
    observed,InitProtocol.observations_outside (nl L).base _ i h15 h16,add_zero]

theorem current_birth_zero {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c theta heps) t)
    (w : Vec p) (hw : Initialization.Ready (nl L).base w) (r : ℝ)
    (he : readInput L eps K c theta heps s = r • pair w) (h : Fin 2) :
    let kv := (AttentionBlock.step (ReaderPadding.initial (r := 2) (nl L).base eps K c heps)
      s.caches.2.1 (readInput L eps K c theta heps s)).2 h (Fin.last t)
    kv.key = 0 ∧ kv.value = 0 := by
  rw [ReaderPadding.initial_step_zero,InitProtocol.step_birth,he,← pair_smul]
  exact ReadoutFeedback.ready_birth_zero (nl L).base _ (Initialization.ready_smul (nl L).base r w hw) _

theorem raw_read {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let bs := SeedNetwork.network L eps K c (23/100) heps
    let prepared := Prefill.continueRun bs (Prefill.prefill bs seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (SeedCounter.rounds p 0+9)
    let committed := Prefill.continueRun bs prepared 1
    let terminal := Prefill.continueRun bs committed (SeedCounter.rounds p 0+1)
    let v := SeedEntry.endpoint L c n
    let w := WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (SeedCounter.rounds p 0+1)
    ∃ a r d : ℝ, 0 < a ∧ 0 < r ∧ 0 < d ∧
      committed.hidden = a • pair (ReadyReset.reset (rl L) v) ∧
      readInput L eps K c (23/100) heps terminal = r • pair w ∧
      r⁻¹^2 = CaptureEntry.denominator L eps K (23/100) (SeedCounter.rounds p 0) v a ∧
      result L eps K c (23/100) heps terminal =
        d • pair (r • w + observed L eps K c (23/100) heps terminal) ∧
      result L eps K c (23/100) heps terminal (Sum.inl (reg L 15)) =
        d * observed L eps K c (23/100) heps terminal (reg L 15) ∧
      result L eps K c (23/100) heps terminal (Sum.inl (reg L 16)) =
        d * observed L eps K c (23/100) heps terminal (reg L 16) := by
  dsimp only
  obtain ⟨a,r,ha,hr,hreset,hinput,hi,_,_,_,hcap⟩ := CaptureEntry.raw_entry L eps K c heps hK hc hn seed bits
  obtain ⟨d,hd,hout,_⟩ := result_pair L eps K c (23/100) heps hK _ _ hcap.ready r hinput
  refine ⟨a,r,d,ha,hr,hd,hreset,hinput,hi,hout,?_,?_⟩
  · rw [hout]
    change d * (_ + _) = _
    simp only [Pi.smul_apply,smul_eq_mul,(old_observations_zero L (SeedEntry.endpoint L c n) (SeedCounter.rounds p 0+1)).1,mul_zero,zero_add]
  · rw [hout]
    change d * (_ + _) = _
    simp only [Pi.smul_apply,smul_eq_mul,(old_observations_zero L (SeedEntry.endpoint L c n) (SeedCounter.rounds p 0+1)).2,mul_zero,zero_add]

end Coconut.CaptureObservation
