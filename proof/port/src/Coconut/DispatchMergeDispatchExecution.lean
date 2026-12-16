import Coconut.DispatchMergeDispatchEntry

/-! The actual merged runtime consumes the reached return word. Its next
control is exactly the label configured in the fixed network. This module
does not supply the missing source-program meaning of that caller label. -/
namespace Coconut.DispatchMergeDispatchExecution

open ReturnSlots DispatchMergeBudget DispatchMergeNetwork DispatchMergeMarkers
open DispatchMergeReturnResult

set_option maxHeartbeats 1000000

theorem dispatch_step {p t : ℕ} (L : Layout p) (eps c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps (gain L theta eps q) c theta q heps) t)
    (hhist : EqualHeads L eps (gain L theta eps q) c theta q heps s.caches)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v)
    (hh : v (reg L 0) = 1) (hC : v (reg L 9) = 0) (hs : ReturnCommit.Stopped L v)
    (hp : v (PrepareSlots.pc (pl L) 4) = 1)
    (hd : v (NoPELayout.dret (nl L)) = Stack.encode PrepareSlots.returnWord)
    {a : ℝ} (ha : ScaleBounds.Invariant p (bound L theta q : ℝ) a)
    (he : s.hidden = a • pair v) :
    ∃ b : ℝ, ScaleBounds.Invariant p (bound L theta q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧
      1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (Prefill.continueRun (network L eps (gain L theta eps q) c theta q heps) s 1).hidden =
        b • pair (DispatchSource.target L 3 q v) ∧
      DispatchSource.target L 3 q v (NoPELayout.dret (nl L)) = 0 := by
  let w := DispatchSource.target L 3 q v
  obtain ⟨b,hb,hlo,hhi,hpass,hpop⟩ := DispatchMergePhysical.dispatch_budgeted L eps c theta q heps
    s.caches hhist v hv hr hh hC hs hp hd ha
  have hw : WaitClock.Box w := DispatchSource.target_box L 3 q [] v hv hh hd
  have hwh : w (reg L 0) = 1 := (DispatchSource.target_carrier L 3 q v).trans hh
  have hb2 := (DispatchMergeTransfer.actual_transfer L eps c theta q heps s.caches hhist v w
    hv hr hh hC hw hwh ha hpass).2.1
  refine ⟨b,hb,hb2,hlo,hhi,?_,hpop⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass _ s.caches s.hidden).1 = _
  rw [he]
  exact hpass

theorem raw_dispatch {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ a b : ℝ, ∃ v w : Vec p,
      ScaleBounds.Invariant p (bound L (23/100) q : ℝ) a ∧
      ScaleBounds.Invariant p (bound L (23/100) q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧
      1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (after L eps (gain L (23/100) eps q) c q heps seed bits 2).hidden = a • pair v ∧
      (Prefill.continueRun (network L eps (gain L (23/100) eps q) c (23/100) q heps)
        (after L eps (gain L (23/100) eps q) c q heps seed bits 2) 1).hidden = b • pair w ∧
      w = DispatchSource.target L 3 q v ∧ w (NoPELayout.dret (nl L)) = 0 ∧
      PrepareData.Control (pl L) w q ∧ WaitClock.Box w ∧ Initialization.Ready (nl L).base w ∧
      w (reg L 0) = 1 ∧ w (reg L 9) = 0 ∧ WaitClock.Clean (sl L) w ∧
      (w (ReturnSource.reg (pl L) 19) = v (ReturnSource.reg (pl L) 19) ∧
       w (ReturnSource.reg (pl L) 20) = v (ReturnSource.reg (pl L) 20)) := by
  obtain ⟨a,v,ha,_,_,_,he,hv,hr,hh,_,hs,_,hC,_,hp,hd,_,_⟩ :=
    DispatchMergeDispatchEntry.raw_domain L eps c q heps hc hn seed bits
  let bs := network L eps (gain L (23/100) eps q) c (23/100) q heps
  let s := after L eps (gain L (23/100) eps q) c q heps seed bits 2
  let w := DispatchSource.target L 3 q v
  have hhisto := continue_heads L eps (gain L (23/100) eps q) c (23/100) q heps seed
    (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))
    (DispatchMergeReadEntry.steps p+2)
  obtain ⟨b,hb,hb2,hlo,hhi,hout,hpop⟩ := dispatch_step L eps c (23/100) q heps
    s hhisto v hv hr hh hC hs hp hd ha he
  have hw : WaitClock.Box w := DispatchSource.target_box L 3 q [] v hv hh hd
  have hwh : w (reg L 0) = 1 := (DispatchSource.target_carrier L 3 q v).trans hh
  refine ⟨a,b,v,w,ha,hb,hb2,hlo,hhi,he,hout,rfl,hpop,
    DispatchSource.target_control L 3 q v hh,hw,DispatchSource.target_ready L 3 q v hr,hwh,?_,
    DispatchSource.target_clean L 3 q v,DispatchSource.public_outputs L 3 q v⟩
  exact (DispatchSource.target_reg L 3 q v 9).trans hC

/-- The stored symbol alone does not identify the free compile-time label:
the same source vector is sent to different controls by different labels.
This is an interface boundary, not a counterexample to the paper. -/
theorem different_configured_targets {p : ℕ} (L : Layout p) (v : Vec p)
    (hh : v (reg L 0) = 1) (q r : Fin 15) (hne : q ≠ r) :
    DispatchSource.target L 3 q v ≠ DispatchSource.target L 3 r v := by
  intro he
  have hp := congrFun he (PrepareSlots.pc (pl L) q)
  rw [DispatchSource.target_pc,DispatchSource.target_pc] at hp
  simp [hh,hne] at hp

theorem raw_cache_frozen {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool)
    (layer : Fin (network L eps (gain L (23/100) eps q) c (23/100) q heps).length)
    (head : Fin 2) (j : Fin (n+2+(DispatchMergeReadEntry.steps p+2))) :
    CausalNetwork.cacheAt (network L eps (gain L (23/100) eps q) c (23/100) q heps)
      (Prefill.continueRun (network L eps (gain L (23/100) eps q) c (23/100) q heps)
        (after L eps (gain L (23/100) eps q) c q heps seed bits 2) 1).caches layer head (j.castAdd 1) =
      CausalNetwork.cacheAt (network L eps (gain L (23/100) eps q) c (23/100) q heps)
        (after L eps (gain L (23/100) eps q) c q heps seed bits 2).caches layer head j :=
  old_frozen L eps _ c (23/100) q heps _ 1 layer head j

end Coconut.DispatchMergeDispatchExecution
