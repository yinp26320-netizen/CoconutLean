import Coconut.DispatchMergeWaitScale
import Coconut.DispatchMergeNetwork

/-! The unchanged merged network reaches the active-reader input on its own
raw feedback path. Its first reader still cancels, but C=1 is retained for
the second reader. The new fixed gain and own cache identity are explicit. -/
namespace Coconut.DispatchMergeReadEntry

open ReturnSlots DispatchMergeBudget ScaleBounds

def steps (p : ℕ) := (SeedCounter.rounds p 0+9)+(SeedCounter.rounds p 0+2)
noncomputable def terminal {p n : ℕ} (L : Layout p) (eps K c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool) :=
  Prefill.continueRun (DispatchMergeNetwork.network L eps K c (23/100) q heps)
    (Prefill.prefill (DispatchMergeNetwork.network L eps K c (23/100) q heps) seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (steps p)
noncomputable def logical {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) :=
  WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L.base c n)) (SeedCounter.rounds p 0+1)

theorem raw_terminal {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ b : ℝ, Invariant p (bound L (23/100) q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧
      1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (terminal L eps (gain L (23/100) eps q) c q heps seed bits).hidden = b • pair (logical L c n) ∧
      WaitState.CaptureReady (sl L) (logical L c n) ∧ ReturnCommit.Stopped L (logical L c n) ∧
      (∀ j : Fin 2, logical L c n (ReturnOrdinary.flag L j) = if j = 0 then 1 else 0) := by
  obtain ⟨b,hb,hb2,hlo,hhi,he,hw,hs,hf⟩ := DispatchMergeWaitScale.raw_terminal L eps c q heps hc hn seed bits
  have heq := FeedbackComposition.observe_eq
    (DispatchMergeNetwork.network L eps (gain L (23/100) eps q) c (23/100) q heps)
    (fun _ s => s.hidden) (Nat.add_assoc _ _ _) _ _
    (FeedbackComposition.continue_add _ (Prefill.prefill _ seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)))
      (SeedCounter.rounds p 0+9) (SeedCounter.rounds p 0+2))
  exact ⟨b,hb,hb2,hlo,hhi,heq.symm.trans he,hw,hs,hf⟩

theorem reader_commit {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) {a : ℝ} (ha : Invariant p (bound L theta q : ℝ) a) :
    (BosProtocol.gainScale eps (gain L theta eps q) a v)⁻¹^2 ≤ 2 := by
  let g : Groups.Group p 0 := ⟨1,0,0⟩
  have hp : 0 < p := by have := (nl L).base.room; omega
  have hb : Bounded (bound L theta q : ℝ) v := by simpa using! DispatchMergeBudget.prefix_bound L theta q v hv 0
  have he := ScaleBudget.inverse_bound hp (bound_one L theta q) heps g v hb ha.1 ha.2.2
  have hg : Groups.eval g v = v := BosProtocol.source_identity v
  rw [hg] at he
  have hev : energy v ≤ 1 := by simpa using energy_bound hp (R := 1) (by norm_num) v (fun i => abs_le.mpr (hv i))
  have he' : (BosProtocol.gainScale eps (gain L theta eps q) a v)⁻¹^2 ≤ energy v + 5/16 := by
    simpa only [g,nextScale,BosProtocol.source_identity,BosProtocol.gainScale] using! he
  linarith

theorem read_pair {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (DispatchMergeNetwork.network L eps K c theta q heps) t)
    (hh : DispatchMergeNetwork.EqualHeads L eps K c theta q heps s.caches) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) {a : ℝ} (ha : 0 < a) (he : s.hidden = a • pair v) :
    DispatchMergeNetwork.readInput L eps K c theta q heps s = BosProtocol.gainScale eps K a v • pair v := by
  have hraw : BosRead.raw (nl L).base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw (nl L).base _ (Initialization.ready_smul (nl L).base a v hv)
  rw [DispatchMergeNetwork.readInput,he,BosProtocol.inactive_paired (nl L).base.reader.base eps K heps hK _ ha v hh.1 hraw]

theorem raw_read {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ r : ℝ, Invariant p (bound L (23/100) q : ℝ) r ∧ 1/2 ≤ r ∧ r ≤ (p : ℝ) ∧
      DispatchMergeNetwork.readInput L eps (gain L (23/100) eps q) c (23/100) q heps
        (terminal L eps (gain L (23/100) eps q) c q heps seed bits) = r • pair (logical L c n) ∧
      WaitState.CaptureReady (sl L) (logical L c n) ∧ ReturnCommit.Stopped L (logical L c n) ∧
      (∀ j : Fin 2, logical L c n (ReturnOrdinary.flag L j) = if j = 0 then 1 else 0) := by
  obtain ⟨a,ha,_,_,_,he,hv,hs,hf⟩ := raw_terminal L eps c q heps hc hn seed bits
  have hi := DispatchMergePhysical.reader_invariant L (23/100) eps q heps _ hv.box hv.carrier ha
  have hb := reader_commit L (23/100) eps q heps _ hv.box ha
  have hint := DispatchMergeWaitScale.interval L (23/100) q hi hb
  refine ⟨_,hi,hint.1,hint.2,?_,hv,hs,hf⟩
  exact read_pair L eps _ c (23/100) q heps (gain_pos L (23/100) eps q heps) _
    (DispatchMergeNetwork.continue_heads L eps _ c (23/100) q heps seed _ (steps p)) _ hv.ready ha.1 he

end Coconut.DispatchMergeReadEntry
