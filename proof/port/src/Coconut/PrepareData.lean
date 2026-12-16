import Coconut.PrepareSource

/-! The source prefix really writes legal finite request/return words and
copies the declared live fields. Unknown U remains an analogue coordinate. -/
namespace Coconut.PrepareData

open PrepareSlots PrepareSource SampleSlots

theorem digital_not_control {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin (nl L).digitalCount) :
    ¬ InControl L (NoPELayout.digital (nl L) j) := by
  have h := (NoPELayout.digital_range (nl L) j).1
  unfold InControl; omega
theorem digital_not_shadow {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin (nl L).digitalCount) :
    ¬ ReadySlots.Shadow (rl L) (NoPELayout.digital (nl L) j) := by
  have h := (NoPELayout.digital_range (nl L) j).2
  change ¬ (NoPELayout.shadowStart (nl L) ≤ _ ∧ _)
  omega
theorem analog_not_control {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin (nl L).analogCount) :
    ¬ InControl L (NoPELayout.analog (nl L) j) := by
  have h := (NoPELayout.analog_range (nl L) j).1
  unfold InControl NoPELayout.analogStart NoPELayout.shadowStart at *; omega
theorem analog_not_shadow {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin (nl L).analogCount) :
    ¬ ReadySlots.Shadow (rl L) (NoPELayout.analog (nl L) j) := by
  have h := (NoPELayout.analog_range (nl L) j).1
  change ¬ (_ ≤ _ ∧ _ < NoPELayout.analogStart (nl L))
  omega
theorem shadow_not_control {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 6) : ¬ InControl L (shadow L j) := by
  have h : NoPELayout.shadowStart (nl L) ≤ (shadow L j).val := (NoPELayout.shadow_range (nl L) _).1
  unfold InControl NoPELayout.shadowStart at *; omega
theorem shadow_mem {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 6) : ReadySlots.Shadow (rl L) (shadow L j) :=
  NoPELayout.shadow_range (nl L) _

theorem target_digital {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (j : Fin (nl L).digitalCount) :
    target L k v (NoPELayout.digital (nl L) j) =
      if k = 0 ∧ j.val = 2 then (requestCode : ℝ) * v (reg (sl L) 0)
      else if k = 0 ∧ j.val = 1 then (returnCode : ℝ) * v (reg (sl L) 0)
      else v (NoPELayout.digital (nl L) j) := by
  have hi : (NoPELayout.digital (nl L) j).val < width L := by
    have := (NoPELayout.digital_range (nl L) j).2
    change _ < NoPELayout.shadowStart (nl L) + (nl L).shadowCount + (nl L).analogCount
    omega
  have hq : NoPELayout.digital (nl L) j ≠ ReadySlots.qprep (rl L) := NoPELayout.digital_ne_analog _ _ _
  have hs : NoPELayout.digital (nl L) j ≠ ReadySlots.seedprep (rl L) := NoPELayout.digital_ne_analog _ _ _
  have hd (a : Fin (nl L).digitalCount) : NoPELayout.digital (nl L) j = NoPELayout.digital (nl L) a ↔ j.val = a.val := by
    rw [(NoPELayout.digital_injective (nl L)).eq_iff]; exact Fin.ext_iff
  rw [← persistent_index L _ hi, target_persistent]
  simp only [row, persistent_index, if_neg (digital_not_control L j), NoPELayout.dreq, NoPELayout.dret,
    hd, digital_not_shadow, and_false, dite_false, hq, hs, ite_false]
  split_ifs <;> simp [carrier]

theorem target_analog {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (j : Fin (nl L).analogCount) :
    target L k v (NoPELayout.analog (nl L) j) =
      if k = 2 ∧ j.val = 26 then 0
      else if k = 2 ∧ j.val = 27 then v (reg (sl L) 0)
      else if (k = 3 ∨ k = 4) ∧ j.val = 27 then v (ReadySlots.seedprep (rl L)) / 2
      else v (NoPELayout.analog (nl L) j) := by
  have hi := (NoPELayout.analog_range (nl L) j).2
  have hq : NoPELayout.analog (nl L) j ≠ NoPELayout.dreq (nl L) := (NoPELayout.digital_ne_analog _ _ _).symm
  have hr : NoPELayout.analog (nl L) j ≠ NoPELayout.dret (nl L) := (NoPELayout.digital_ne_analog _ _ _).symm
  have ha (a : Fin (nl L).analogCount) : NoPELayout.analog (nl L) j = NoPELayout.analog (nl L) a ↔ j.val = a.val := by
    rw [(NoPELayout.analog_injective (nl L)).eq_iff]; exact Fin.ext_iff
  rw [← persistent_index L _ hi, target_persistent]
  simp only [row, persistent_index, if_neg (analog_not_control L j), hq, hr, analog_not_shadow,
    and_false, ite_false, dite_false, ReadySlots.qprep, ReadySlots.seedprep, ha]
  split_ifs <;> simp [carrier, seedIndex, div_eq_mul_inv, mul_comm]
  rfl

theorem target_shadow {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (j : Fin 6) :
    target L k v (shadow L j) = if k = 1 then v (caller L j) else v (shadow L j) := by
  have hq : shadow L j ≠ NoPELayout.dreq (nl L) := (NoPELayout.digital_ne_shadow _ _ _).symm
  have hr : shadow L j ≠ NoPELayout.dret (nl L) := (NoPELayout.digital_ne_shadow _ _ _).symm
  have hqa : shadow L j ≠ ReadySlots.qprep (rl L) := NoPELayout.shadow_ne_analog _ _ _
  have hsa : shadow L j ≠ ReadySlots.seedprep (rl L) := NoPELayout.shadow_ne_analog _ _ _
  rw [← persistent_index L _ (shadow_before L j), target_persistent]
  simp only [row, persistent_index, if_neg (shadow_not_control L j), hq, hr, and_false, ite_false,
    shadow_mem, and_true, hqa, hsa]
  split_ifs with hk
  · simp [shadow, NoPELayout.shadow, index, persistent, ReadySlots.persistent]
  · simp

theorem target_value {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) :
    target L k v (value (sl L)) = v (value (sl L)) := by
  exact target_analog L k v ⟨0, by have := (nl L).analog_ge; omega⟩ |>.trans (by simp; rfl)
theorem target_bit {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) :
    target L k v (bit (sl L)) = v (bit (sl L)) := by
  exact target_analog L k v ⟨24, by have := (nl L).analog_ge; omega⟩ |>.trans (by simp; rfl)
theorem target_query {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) :
    target L k v (ReadySlots.qprep (rl L)) = if k = 2 then 0 else v (ReadySlots.qprep (rl L)) := by
  simpa using! target_analog L k v ⟨26, by have := (nl L).analog_ge; omega⟩
theorem target_seed {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) :
    target L k v (ReadySlots.seedprep (rl L)) =
      if k = 2 then v (reg (sl L) 0) else if k = 3 ∨ k = 4 then v (ReadySlots.seedprep (rl L)) / 2 else v (ReadySlots.seedprep (rl L)) := by
  simpa using! target_analog L k v ⟨27, by have := (nl L).analog_ge; omega⟩

def Control {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (q : Fin 15) : Prop :=
  ∀ i : Fin p, InControl L i → v i = if i = PrepareSlots.pc L q then 1 else 0
theorem control_pc {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (q : Fin 15) (hc : Control L v q) (j : Fin 15) :
    v (PrepareSlots.pc L j) = if j = q then 1 else 0 := by simpa using hc _ (pc_control L j)
theorem target_control {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (hh : v (reg (sl L) 0) = 1) :
    Control L (target L k v) (successor k) := by
  intro i hi
  have hb : i.val < width L := by
    have hr := ReadySlots.bounds (rl L)
    change _ ≤ i.val ∧ i.val < NoPELayout.digitalStart (nl L) at hi
    change i.val < NoPELayout.digitalStart (nl L) + (nl L).digitalCount + (nl L).shadowCount + (nl L).analogCount
    omega
  rw [← persistent_index L i hb, target_persistent]
  simp only [row, persistent_index, if_pos hi, carrier]
  split_ifs <;> simp [hh]

structure State {p : ℕ} (L : PrepareSlots.Layout p) (q : Fin 15) (v : Vec p) : Prop where
  box : WaitClock.Box v
  initialized : Initialization.Ready (nl L).base v
  carrier : v (reg (sl L) 0) = 1
  idle : SampleCommit.Idle (sl L) v
  clean : WaitClock.Clean (sl L) v
  control : Control L v q
  bit : 0 ≤ v (SampleSlots.bit (sl L)) ∧ v (SampleSlots.bit (sl L)) ≤ 1

theorem target_state {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (hv : State L (phase k) v) :
    State L (successor k) (target L k v) := by
  refine ⟨target_box L k v hv.box, target_initialized L k v hv.initialized, ?_, target_idle L k v hv.idle,
    target_clean L k v, target_control L k v hv.carrier, ?_⟩
  · rw [target_reg]; exact hv.carrier
  · rw [target_bit]; exact hv.bit

end Coconut.PrepareData
