import Coconut.SampleFeedback
import Coconut.BootFeedback

/-! Compatibility with the previously proved logical BOOT handoff profile.
This is not a raw-prompt reachability theorem for the newly enlarged network. -/
namespace Coconut.SampleHandoff

open SampleSlots SampleCommit SampleFlow SampleProtected

def exampleLayout : Layout 100 where
  base := {
    base := {
      reader := { base := ⟨by decide, 10, by decide⟩, room := by decide }
      states := 1
      controls := 11
      controls_ge := by decide
      room := by decide }
    digitalCount := 3
    digital_ge := by decide
    shadowCount := 1
    analogCount := 40
    analog_ge := by decide
    room := by decide }
  controls_ge := by decide
  work_ge := by decide

theorem example_sizes (eps K c theta : ℚ) (heps : 0 < eps) :
    (SampleNetwork.network exampleLayout eps K c theta heps).length = 43 ∧
    Fintype.card (Fin 100 ⊕ Fin 100) = 200 ∧ Fintype.card (Hidden 100 2) = 202 := by
  exact ⟨SampleNetwork.fixed_depth _ _ _ _ _ _, by simp, by simp [Hidden]⟩

theorem profile_idle {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) :
    Idle L (BootTransition.profile L.base c f true) := by
  intro j hj
  have h := BootTransition.profile_front L.base c f true j
  have h0 : j ≠ 0 := by intro he; subst j; norm_num [Fin.coe_ofNat_eq_mod] at hj
  have h6 : j ≠ 6 := by intro he; subst j; norm_num [Fin.coe_ofNat_eq_mod] at hj
  have h7 : j ≠ 7 := by intro he; subst j; norm_num [Fin.coe_ofNat_eq_mod] at hj
  simpa only [if_neg h0, if_neg h6, if_neg h7] using! h

theorem profile_full_control {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) :
    FullControl L (BootTransition.profile L.base c f true) 0 := by
  intro i hlo hhi
  have hf := BootTransition.high_ne_reg L.base i (by omega)
  have hd : i ≠ Initialization.constant L.base.base := by
    intro he
    have := congrArg Fin.val he
    change i.val = NoPELayout.digitalStart L.base at this
    omega
  simp [BootTransition.profile, BosRead.unit, hf, hd, pc_length]

theorem profile_bit {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) :
    BootTransition.profile L.base c f true (bit L) = 0 := by
  have hlo : 17 ≤ (bit L).val := by
    have h := LengthCompare.vlen_high L.base
    rw [NoPELayout.vlen_index] at h
    change 17 ≤ NoPELayout.analogStart L.base + 24
    omega
  have hd : bit L ≠ Initialization.constant L.base.base := by
    intro he
    have h := congrArg Fin.val he
    change NoPELayout.analogStart L.base + 24 = NoPELayout.digitalStart L.base at h
    unfold NoPELayout.analogStart NoPELayout.shadowStart at h
    omega
  have hp : bit L ≠ BootTransition.pcLength L.base := by rw [← pc_length]; exact bit_ne_pc L 0
  simp [BootTransition.profile, BosRead.unit, BootTransition.high_ne_reg L.base _ hlo, hp, hd]

/-- All entry premises of the actual feedback theorem are supplied by this
logical profile except the separate physical state/cache relation. -/
theorem entry_conditions {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) :
    let v := BootTransition.profile L.base c (BosRead.fingerprint n) true
    Idle L v ∧ Initialization.Ready L.base.base v ∧ v (reg L 0) = 1 ∧
      FullControl L v 0 ∧ (0 ≤ v (bit L) ∧ v (bit L) ≤ 1) ∧ v (reg L 7) = BosRead.fingerprint n := by
  dsimp only
  refine ⟨profile_idle L c _, BootFeedback.handoff_ready L.base c n, ?_, profile_full_control L c _, ?_, ?_⟩
  · exact BootTransition.profile_front L.base c _ true 0
  · rw [profile_bit]; norm_num
  · exact BootTransition.profile_front L.base c _ true 7

end Coconut.SampleHandoff
