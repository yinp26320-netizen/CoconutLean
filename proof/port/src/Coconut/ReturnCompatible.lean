import Coconut.ReturnTail

/-! The new correction bank is disabled on the old program branches.
These are logical group-table equalities, not identifications of network
caches or physical scales. READY includes the actual one-hot control check. -/
namespace Coconut.ReturnCompatible

open ReturnSlots

theorem flags_zero {p : ℕ} (L : Layout p) (v : Vec p) (q : Fin 15)
    (hv : PrepareData.Control (pl L) v q) (hq : q ≠ 2 ∧ q ≠ 3) :
    ∀ k, v (ReturnOrdinary.flag L k) = 0 := by
  intro k
  change v (PrepareSlots.pc (pl L) (ReturnSource.phase k)) = 0
  rw [PrepareData.control_pc (pl L) v q hv]
  apply if_neg
  fin_cases k
  · simpa [ReturnSource.phase] using Ne.symm hq.1
  · simpa [ReturnSource.phase] using Ne.symm hq.2

theorem state_off {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (q : Fin 15)
    (hv : PrepareData.State (pl L) q v) (hq : q ≠ 2 ∧ q ≠ 3) :
    Groups.run (ReturnCommit.groups L theta) v = Groups.run (SeedCommit.groups L.base theta) v := by
  apply ReturnCommit.compiled_off L theta v hv.box hv.carrier
  intro k
  exact Or.inl ⟨flags_zero L v q hv.control hq k,hv.idle 10 (by decide)⟩

theorem profile_off {p : ℕ} (L : Layout p) (c theta : ℚ) (f : ℝ) (b : Bool)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hf : -1 ≤ f ∧ f ≤ 1) :
    Groups.run (ReturnCommit.groups L theta) (BootTransition.profile (nl L) c f b) =
      Groups.run (SeedCommit.groups L.base theta) (BootTransition.profile (nl L) c f b) := by
  apply ReturnCommit.compiled_off L theta _ (UnifiedInput.profile_box (sl L) c f b hc hf)
    (BootTransition.profile_front (nl L) c f b 0)
  intro k
  refine Or.inl ⟨?_,(BootSampleFlow.profile_idle (sl L) c f b) 10 (by decide)⟩
  exact SeedInput.profile_inactive L.base c f b (ReturnSource.phase k)
    (by fin_cases k <;> decide) (by fin_cases k <;> decide)

theorem wait_off {p m : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : WaitState.Waiting (sl L) m v) :
    Groups.run (ReturnCommit.groups L theta) v = Groups.run (SeedCommit.groups L.base theta) v := by
  apply ReturnCommit.compiled_off L theta v hv.box hv.carrier
  intro k
  exact Or.inr ⟨(hv.box _).2,hv.waiting⟩

theorem ready_off {p m : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : ReadyNetwork.Prepared (rl L) m v) (hb : WaitClock.Box v)
    (hf : PrepareData.Control (pl L) v 7) :
    Groups.run (ReturnCommit.groups L theta) v = Groups.run (SeedCommit.groups L.base theta) v := by
  apply ReturnCommit.compiled_off L theta v hb hv.carrier
  intro k
  exact Or.inl ⟨flags_zero L v 7 hf (by decide) k,hv.waiting⟩

end Coconut.ReturnCompatible
