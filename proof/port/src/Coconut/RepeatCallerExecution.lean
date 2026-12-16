import Coconut.RepeatCaller
import Coconut.RepeatCallerState
import Coconut.DispatchMergeDispatchExecution
import Coconut.DispatchMergePhase

/-! A concrete flat caller resumes at the existing ISSUE instruction and
actually executes it on the following pass of its own fixed merged network.
The network is configured at this label already at raw prefill. This is a
single reissue, not a proof of a second completed query or of LENGTH. -/
namespace Coconut.RepeatCallerExecution

open ReturnSlots DispatchMergeNetwork DispatchMergeBudget DispatchMergeMarkers

abbrev resume : Fin 15 := RepeatCaller.resumePC .repeatZero

set_option maxHeartbeats 1000000

theorem issue_step {p t : ℕ} (L : Layout p) (eps c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps (gain L theta eps resume) c theta resume heps) t)
    (hist : EqualHeads L eps (gain L theta eps resume) c theta resume heps s.caches)
    (v : Vec p) (hv : PrepareData.State (pl L) resume v)
    {a : ℝ} (ha : ScaleBounds.Invariant p (bound L theta resume : ℝ) a)
    (he : s.hidden = a • pair v) :
    ∃ b : ℝ, ScaleBounds.Invariant p (bound L theta resume : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧
      1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun (network L eps (gain L theta eps resume) c theta resume heps) s 1).hidden =
        b • pair (RepeatCaller.nextInstruction (pl L) .repeatZero v) ∧
      PrepareData.State (pl L) 5 (RepeatCaller.nextInstruction (pl L) .repeatZero v) := by
  let w := RepeatCaller.nextInstruction (pl L) .repeatZero v
  have hw : PrepareData.State (pl L) 5 w := PrepareData.target_state (pl L) 0 v hv
  obtain ⟨b,hb,hpass⟩ := DispatchMergePhase.pass_phase L eps (gain L theta eps resume) c theta
    resume heps (gain_pos L theta eps resume heps) s.caches hist 0 v hv ha.1
  have hi := DispatchMergeTransfer.actual_transfer L eps c theta resume heps s.caches hist v w
    hv.box hv.initialized hv.carrier (hv.idle 9 (by decide)) hw.box hw.carrier ha hpass
  refine ⟨b,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,?_,hw⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass _ s.caches s.hidden).1 = _
  rw [he]
  exact hpass

/-- Both passes use the actual state and caches. No control value or caller
domain is inserted between DISPATCH and ISSUE. -/
theorem dispatch_issue {p t : ℕ} (L : Layout p) (eps c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps (gain L theta eps resume) c theta resume heps) t)
    (hist : EqualHeads L eps (gain L theta eps resume) c theta resume heps s.caches)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v)
    (hh : v (reg L 0) = 1) (hC : v (reg L 9) = 0) (hs : ReturnCommit.Stopped L v)
    (hi : SampleCommit.Idle (sl L) v) (hp : v (PrepareSlots.pc (pl L) 4) = 1)
    (hd : v (NoPELayout.dret (nl L)) = Stack.encode PrepareSlots.returnWord)
    (hbit : 0 ≤ v (SampleSlots.bit (sl L)) ∧ v (SampleSlots.bit (sl L)) ≤ 1)
    {a : ℝ} (ha : ScaleBounds.Invariant p (bound L theta resume : ℝ) a)
    (he : s.hidden = a • pair v) :
    let s₁ := Prefill.continueRun (network L eps (gain L theta eps resume) c theta resume heps) s 1
    let s₂ := Prefill.continueRun (network L eps (gain L theta eps resume) c theta resume heps) s₁ 1
    ∃ b d : ℝ, ∃ w z : Vec p,
      ScaleBounds.Invariant p (bound L theta resume : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧
      ScaleBounds.Invariant p (bound L theta resume : ℝ) d ∧ d⁻¹^2 ≤ 2 ∧
      1/2 ≤ d ∧ d ≤ (p : ℝ) ∧ s₁.hidden = b • pair w ∧ s₂.hidden = d • pair z ∧
      w = DispatchSource.target L 3 resume v ∧ PrepareData.State (pl L) resume w ∧
      w (NoPELayout.dret (nl L)) = 0 ∧ z = RepeatCaller.nextInstruction (pl L) .repeatZero w ∧
      PrepareData.State (pl L) 5 z ∧
      z (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord ∧
      z (NoPELayout.dret (nl L)) = Stack.encode (RepeatCaller.word .repeatZero) ∧
      z (ReturnSource.reg (pl L) 19) = v (ReturnSource.reg (pl L) 19) ∧
      z (ReturnSource.reg (pl L) 20) = v (ReturnSource.reg (pl L) 20) := by
  dsimp only
  let bs := network L eps (gain L theta eps resume) c theta resume heps
  let s₁ := Prefill.continueRun bs s 1
  let w := DispatchSource.target L 3 resume v
  let z := RepeatCaller.nextInstruction (pl L) .repeatZero w
  obtain ⟨b,hb,hb2,_,_,he₁,hpop⟩ := DispatchMergeDispatchExecution.dispatch_step L eps c theta
    resume heps s hist v hv hr hh hC hs hp hd ha he
  have hw : PrepareData.State (pl L) resume w :=
    (RepeatCallerState.target_state L v hv hr hh hi hd hbit).1
  have hist₁ : EqualHeads L eps (gain L theta eps resume) c theta resume heps s₁.caches := by
    rw [SampleFeedback.continue_cache]
    exact pass_heads L eps (gain L theta eps resume) c theta resume heps s.caches s.hidden hist
  obtain ⟨d,hdI,hd2,hdlo,hdhi,he₂,hz⟩ := issue_step L eps c theta heps s₁ hist₁ w hw hb he₁
  have hcodes := RepeatCaller.issued_data (pl L) .repeatZero w hw.carrier
  have hpub := RepeatCaller.public_outputs (pl L) .repeatZero w
  have hdisp := DispatchSource.public_outputs L 3 resume v
  exact ⟨b,d,w,z,hb,hb2,hdI,hd2,hdlo,hdhi,he₁,he₂,rfl,hw,hpop,rfl,hz,
    hcodes.1,hcodes.2,hpub.1.trans hdisp.1,hpub.2.trans hdisp.2⟩

/-- The fixed single-entry calling convention is selected before prefill.
All dispatch and reissue premises are derived from this network's raw run. -/
theorem raw_reissue {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let bs := network L eps (gain L (23/100) eps resume) c (23/100) resume heps
    let s := DispatchMergeReturnResult.after L eps (gain L (23/100) eps resume) c resume heps seed bits 2
    let s₁ := Prefill.continueRun bs s 1
    let s₂ := Prefill.continueRun bs s₁ 1
    ∃ b d : ℝ, ∃ w z : Vec p,
      ScaleBounds.Invariant p (bound L (23/100) resume : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧
      ScaleBounds.Invariant p (bound L (23/100) resume : ℝ) d ∧ d⁻¹^2 ≤ 2 ∧
      1/2 ≤ d ∧ d ≤ (p : ℝ) ∧ s₁.hidden = b • pair w ∧ s₂.hidden = d • pair z ∧
      PrepareData.State (pl L) resume w ∧ w (NoPELayout.dret (nl L)) = 0 ∧
      z = RepeatCaller.nextInstruction (pl L) .repeatZero w ∧ PrepareData.State (pl L) 5 z ∧
      z (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord ∧
      z (NoPELayout.dret (nl L)) = Stack.encode (RepeatCaller.word .repeatZero) ∧
      z (ReturnSource.reg (pl L) 19) = w (ReturnSource.reg (pl L) 19) ∧
      z (ReturnSource.reg (pl L) 20) = w (ReturnSource.reg (pl L) 20) := by
  dsimp only
  obtain ⟨a,v,ha,_,_,_,he,hv,hr,hh,hi,hs,_,hC,_,hp,hd,_,hbit⟩ :=
    DispatchMergeDispatchEntry.raw_domain L eps c resume heps hc hn seed bits
  let bs := network L eps (gain L (23/100) eps resume) c (23/100) resume heps
  let s := DispatchMergeReturnResult.after L eps (gain L (23/100) eps resume) c resume heps seed bits 2
  have hist := continue_heads L eps (gain L (23/100) eps resume) c (23/100) resume heps seed
    (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))
    (DispatchMergeReadEntry.steps p+2)
  obtain ⟨b,d,w,z,hb,hb2,hdI,hd2,hdlo,hdhi,he₁,he₂,_,hw,hpop,hz,hstate,hreq,hret,_,_⟩ :=
    dispatch_issue L eps c (23/100) heps s hist v hv hr hh hC hs hi hp hd hbit ha he
  have hpub := RepeatCaller.public_outputs (pl L) .repeatZero w
  exact ⟨b,d,w,z,hb,hb2,hdI,hd2,hdlo,hdhi,he₁,he₂,hw,hpop,hz,hstate,hreq,hret,
    by simpa only [hz] using hpub.1,by simpa only [hz] using hpub.2⟩

/-- All previously born KV entries survive the two actual consecutive
passes. This applies in particular to the raw RETURN state above. -/
theorem caches_frozen {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c theta resume heps) t)
    (layer : Fin (network L eps K c theta resume heps).length) (head : Fin 2) (j : Fin t) :
    CausalNetwork.cacheAt (network L eps K c theta resume heps)
      (Prefill.continueRun (network L eps K c theta resume heps)
        (Prefill.continueRun (network L eps K c theta resume heps) s 1) 1).caches
        layer head ((j.castAdd 1).castAdd 1) =
      CausalNetwork.cacheAt (network L eps K c theta resume heps) s.caches layer head j := by
  exact (old_frozen L eps K c theta resume heps _ 1 layer head (j.castAdd 1)).trans
    (old_frozen L eps K c theta resume heps s 1 layer head j)

end Coconut.RepeatCallerExecution
