import Coconut.DispatchMergeReturnResult
import Coconut.DispatchEntry

/-! DISPATCH's input domain follows from the merged network's own raw RETURN
trajectory, including the actual returned scale invariant. The fixed return
word and detector facts are source facts, not an external decoder. The
compile-time resume label q remains arbitrary; no caller-label mapping or
execution of the next DISPATCH pass is asserted here. -/
namespace Coconut.DispatchMergeDispatchEntry

open ReturnSlots DispatchMergeBudget DispatchMergeMarkers DispatchMergeReturnResult

theorem returned_box {p : ℕ} (L : Layout p) (z : Vec p) (hz : WaitClock.Box z) :
    WaitClock.Box (returned L z) :=
  ReturnSource.target_box (pl L) 1 _ (ReturnSource.target_box (pl L) 0 z hz)

theorem returned_ready {p : ℕ} (L : Layout p) (z : Vec p) :
    Initialization.Ready (nl L).base (returned L z) := (cleanup L z).1

theorem returned_carrier {p : ℕ} (L : Layout p) (z : Vec p) (hz : z (reg L 0) = 1) :
    returned L z (reg L 0) = 1 :=
  (ReturnRows.target_carrier (pl L) 1 _).trans ((ReturnRows.target_carrier (pl L) 0 z).trans hz)

theorem returned_idle {p : ℕ} (L : Layout p) (z : Vec p) :
    SampleCommit.Idle (sl L) (returned L z) := by
  intro j hj
  change ReturnSource.target (pl L) 1 _ (ReturnSource.reg (pl L) ⟨j.val,by omega⟩) = 0
  rw [ReturnRows.restore_reg]
  have hj' : 9 ≤ j.val ∧ j.val ≤ 14 := hj
  simp [Fin.ext_iff,Fin.coe_ofNat_eq_mod,show j.val ≠ 0 by omega,show j.val ≠ 6 by omega,
    show j.val ≠ 7 by omega,show j.val ≠ 19 by omega,show j.val ≠ 20 by omega]

theorem returned_stopped {p : ℕ} (L : Layout p) (z : Vec p) :
    ReturnCommit.Stopped L (returned L z) := ReturnFlow.target_stopped L 1 _

theorem returned_clean {p : ℕ} (L : Layout p) (z : Vec p) :
    WaitClock.Clean (sl L) (returned L z) := (cleanup L z).2.1

theorem returned_capture_zero {p : ℕ} (L : Layout p) (z : Vec p) :
    returned L z (reg L 9) = 0 := returned_idle L z 9 (by decide)

theorem returned_pc {p : ℕ} (L : Layout p) (z : Vec p) (hz : z (reg L 0) = 1) (j : Fin 15) :
    returned L z (PrepareSlots.pc (pl L) j) = if j = 4 then 1 else 0 :=
  ReturnFlow.dispatched L z hz j

/-- The literal code writes are pure request-preparation facts. -/
theorem prepared_codes {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) :
    let v := PrepareSource.target (pl L) 0 (PrepareSample.second (pl L) c (n+1))
    v (NoPELayout.dret (nl L)) = Stack.encode PrepareSlots.returnWord ∧
    v (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord ∧
    (0 ≤ v (SampleSlots.bit (sl L)) ∧ v (SampleSlots.bit (sl L)) ≤ 1) :=
  DispatchEntry.prepared_codes L c n hc hn

theorem return_code_value : Stack.encode PrepareSlots.returnWord = 2/5 :=
  DispatchEntry.return_code_value

theorem return_detector (k : ℕ) :
    Stack.detector 4 k (Stack.encode PrepareSlots.returnWord) = if k = 4 then 1 else 0 :=
  DispatchEntry.return_detector k

theorem return_pop : 10 * Stack.encode PrepareSlots.returnWord - 4 = 0 :=
  DispatchEntry.return_pop

/-- Raw inputs, rather than an installed source state, supply every domain
and scale condition needed at the next DISPATCH entry. -/
theorem raw_domain {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ b : ℝ, ∃ v : Vec p,
      ScaleBounds.Invariant p (bound L (23/100) q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (after L eps (gain L (23/100) eps q) c q heps seed bits 2).hidden = b • pair v ∧
      WaitClock.Box v ∧ Initialization.Ready (nl L).base v ∧ v (reg L 0) = 1 ∧
      SampleCommit.Idle (sl L) v ∧ ReturnCommit.Stopped L v ∧ WaitClock.Clean (sl L) v ∧
      v (reg L 9) = 0 ∧
      (∀ j : Fin 15, v (PrepareSlots.pc (pl L) j) = if j = 4 then 1 else 0) ∧
      v (PrepareSlots.pc (pl L) 4) = 1 ∧
      v (NoPELayout.dret (nl L)) = Stack.encode PrepareSlots.returnWord ∧
      v (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord ∧
      (0 ≤ v (SampleSlots.bit (sl L)) ∧ v (SampleSlots.bit (sl L)) ≤ 1) := by
  obtain ⟨r,b,z,hz,hh,_,hbl,hbh,_,he,hcaller,hpc,hbi,hb2⟩ :=
    raw_return L eps c q heps hc hn seed bits
  have hp := prepared_codes L c n hc hn
  have hret : returned L z (NoPELayout.dret (nl L)) = Stack.encode PrepareSlots.returnWord :=
    (hcaller 1).trans hp.1
  have hreq : returned L z (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord :=
    (hcaller 2).trans hp.2.1
  have hbit : 0 ≤ returned L z (SampleSlots.bit (sl L)) ∧
      returned L z (SampleSlots.bit (sl L)) ≤ 1 := by
    rw [show returned L z (SampleSlots.bit (sl L)) =
      PrepareSource.target (pl L) 0 (PrepareSample.second (pl L) c (n+1))
        (SampleSlots.bit (sl L)) from hcaller 5]
    exact hp.2.2
  exact ⟨b,_,hbi,hb2,hbl,hbh,he,returned_box L z hz,returned_ready L z,returned_carrier L z hh,
    returned_idle L z,returned_stopped L z,returned_clean L z,returned_capture_zero L z,hpc,
    by simpa using hpc 4,hret,hreq,hbit⟩

end Coconut.DispatchMergeDispatchEntry
