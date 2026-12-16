import Coconut.DispatchMergeCommit
import Coconut.ReturnInput

/-! Old legal phases disable DISPATCH from their old control/clock values.
Compatibility is a theorem of the generated accumulating table, including
CAPTURE/RETURN; conflicting illegal control states are not silently allowed. -/
namespace Coconut.DispatchMergeCompatible

open ReturnSlots DispatchMergeFront

theorem pending_pc {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (j : Fin 15) :
    pending L theta v (PrepareSlots.pc (pl L) j) = v (PrepareSlots.pc (pl L) j) := by
  rw [pending_persistent L theta v _ (PrepareSlots.pc_before (pl L) j)]
  apply ReadyCommit.clocked_high (rl L)
  change 17 ≤ 24 + (nl L).base.states + j.val
  omega

theorem pending_dret {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    pending L theta v (NoPELayout.dret (nl L)) = v (NoPELayout.dret (nl L)) := by
  rw [pending_persistent L theta v _ (DispatchSource.dret_before L)]
  apply ReadyCommit.clocked_high (rl L)
  have h := Initialization.constant_large (nl L).base
  change 32 ≤ NoPELayout.digitalStart (nl L) at h
  change 17 ≤ NoPELayout.digitalStart (nl L)+1
  omega

theorem selector_pending {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    DispatchSelector.value L (pending L theta v) = DispatchSelector.value L v := by
  unfold DispatchSelector.value DispatchSelector.input DispatchSelector.offset
  rw [pending_dret,pending_pc,pending_low L theta v 0 (by decide),pending_low L theta v 10 (by decide)]

theorem off {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) (v : Vec p)
    (hb : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (SeedSlots.reg L.base 0) = 1)
    (hp : v (PrepareSlots.pc (pl L) 4) = 0)
    (hI : v (SeedSlots.reg L.base 10) = 0 ∨ v (SeedSlots.reg L.base 10) = 1) :
    Groups.run (DispatchMergeCommit.groups L theta q) v = Groups.run (ReturnCommit.groups L theta) v := by
  apply DispatchMergeCommit.compiled_off L theta q v hb hr hh
  rw [selector_pending]
  exact DispatchSelector.inactive L v hh hp (hb _) hI

theorem waiting {p m : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) (v : Vec p)
    (hv : WaitState.Waiting (sl L) m v) :
    Groups.run (DispatchMergeCommit.groups L theta q) v = Groups.run (ReturnCommit.groups L theta) v := by
  apply DispatchMergeCommit.compiled_off L theta q v hv.box hv.ready hv.carrier
  rw [selector_pending]
  exact DispatchSelector.waiting_off L v hv.carrier (hv.box _).2 (hv.box _) hv.waiting

theorem state {p : ℕ} (L : Layout p) (theta : ℚ) (q r : Fin 15) (v : Vec p)
    (hv : PrepareData.State (pl L) r v) (hr : r ≠ 4) :
    Groups.run (DispatchMergeCommit.groups L theta q) v = Groups.run (ReturnCommit.groups L theta) v := by
  apply off L theta q v hv.box hv.initialized hv.carrier
  · rw [PrepareData.control_pc (pl L) v r hv.control]
    exact if_neg (Ne.symm hr)
  · exact Or.inl (hv.idle 10 (by decide))

theorem profile_initialized {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    Initialization.Ready (nl L).base (BootTransition.profile (nl L) c f b) := by
  refine ⟨?_,?_⟩
  · intro i hi
    let j : Fin 17 := ⟨i.val,by omega⟩
    have he : i = BootTransition.reg (nl L) j := Fin.ext rfl
    rw [he,BootTransition.profile_front]
    have hj : 1 ≤ j.val ∧ j.val ≤ 5 := hi
    simp [Fin.ext_iff,Fin.coe_ofNat_eq_mod,show j.val ≠ 0 by omega,show j.val ≠ 6 by omega,show j.val ≠ 7 by omega]
  · change BootTransition.profile (nl L) c f b (BootTransition.reg (nl L) 6) =
      BootTransition.profile (nl L) c f b (BootTransition.reg (nl L) 0)
    rw [BootTransition.profile_front,BootTransition.profile_front]
    norm_num

theorem profile {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) (c : ℚ) (f : ℝ) (b : Bool)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hf : -1 ≤ f ∧ f ≤ 1) :
    Groups.run (DispatchMergeCommit.groups L theta q) (BootTransition.profile (nl L) c f b) =
      Groups.run (ReturnCommit.groups L theta) (BootTransition.profile (nl L) c f b) := by
  apply off L theta q _ (UnifiedInput.profile_box (sl L) c f b hc hf) (profile_initialized L c f b)
  · exact BootTransition.profile_front (nl L) c f b 0
  · exact ReturnInput.profile_inactive L c f b 4 (by decide) (by decide)
  · exact Or.inl (BootSampleFlow.profile_idle (sl L) c f b 10 (by decide))

end Coconut.DispatchMergeCompatible
