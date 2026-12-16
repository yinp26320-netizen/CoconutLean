import Coconut.UnifiedFeedback
import Coconut.BootstrapConstant

/-! Fixed zero-query caller prefix. The six saved fields are Dconst, Dret,
Dreq, U, vlen and the sampled bit. Request/return codes are digital data;
the protocol PCs are separate coordinates. -/
namespace Coconut.PrepareSlots

structure Layout (p : ℕ) where
  base : UnifiedSlots.Layout p
  controls : 15 ≤ base.base.base.base.base.controls
  shadows : base.base.base.base.shadowCount = 6
  room : 10 + 2 * ReadySlots.width base.base ≤ NoPELayout.workCount base.base.base.base

abbrev rl {p : ℕ} (L : Layout p) := L.base.base
abbrev sl {p : ℕ} (L : Layout p) := L.base.base.base
abbrev nl {p : ℕ} (L : Layout p) := L.base.base.base.base
abbrev width {p : ℕ} (L : Layout p) := ReadySlots.width (rl L)
abbrev Index {p : ℕ} (L : Layout p) := Fin (width L)
abbrev persistent {p : ℕ} (L : Layout p) := ReadySlots.persistent (rl L)

def pc {p : ℕ} (L : Layout p) (j : Fin 15) : Fin p :=
  ReadySlots.control (rl L) ⟨j.val, lt_of_lt_of_le j.isLt L.controls⟩
def shadow {p : ℕ} (L : Layout p) (j : Fin 6) : Fin p :=
  NoPELayout.shadow (nl L) ⟨j.val, by rw [L.shadows]; exact j.isLt⟩
def caller {p : ℕ} (L : Layout p) (j : Fin 6) : Fin p :=
  if j = 0 then NoPELayout.dconst (nl L)
  else if j = 1 then NoPELayout.dret (nl L)
  else if j = 2 then NoPELayout.dreq (nl L)
  else if j = 3 then SampleSlots.reg (sl L) 7
  else if j = 4 then SampleSlots.value (sl L) else SampleSlots.bit (sl L)
def work {p : ℕ} (L : Layout p) (i : Index L) : Fin p :=
  NoPELayout.compiled (nl L) ⟨10 + width L + i.val, by
    have h : 10 + 2 * width L ≤ NoPELayout.workCount (nl L) := L.room
    have := i.isLt; omega⟩

@[simp] theorem work_index {p : ℕ} (L : Layout p) (i : Index L) :
    (work L i).val = 2 * width L + 10 + i.val := by
  change width L + (10 + width L + i.val) = _
  omega
@[simp] theorem work_inj {p : ℕ} (L : Layout p) (i j : Index L) : work L i = work L j ↔ i = j := by
  simp only [Fin.ext_iff, work_index]; omega
theorem before_work {p : ℕ} (L : Layout p) (j : Fin p) (hj : j.val < 2 * width L + 10) (i : Index L) : j ≠ work L i := by
  intro he; have := congrArg Fin.val he; rw [work_index] at this; omega
theorem pc_before {p : ℕ} (L : Layout p) (j : Fin 15) : (pc L j).val < width L := ReadySlots.control_before _ _
@[simp] theorem pc_inj {p : ℕ} (L : Layout p) (i j : Fin 15) : pc L i = pc L j ↔ i = j := by
  unfold pc
  rw [ReadySlots.control_inj]
  simp only [Fin.ext_iff]
theorem shadow_before {p : ℕ} (L : Layout p) (j : Fin 6) : (shadow L j).val < width L := by
  have h : (shadow L j).val < NoPELayout.analogStart (nl L) := (NoPELayout.shadow_range (nl L) _).2
  change _ < NoPELayout.analogStart (nl L) + (nl L).analogCount
  omega
theorem caller_before {p : ℕ} (L : Layout p) (j : Fin 6) : (caller L j).val < width L := by
  have hd (k : Fin (nl L).digitalCount) : (NoPELayout.digital (nl L) k).val < width L := by
    have := NoPELayout.digital_range (nl L) k
    change _ < NoPELayout.shadowStart (nl L) + (nl L).shadowCount + (nl L).analogCount
    omega
  unfold caller
  split_ifs
  · exact hd _
  · exact hd _
  · exact hd _
  · exact SampleSlots.reg_before _ _
  · exact SampleSlots.value_before _
  · exact SampleSlots.bit_before _

def phase : Fin 5 → Fin 15 := ![9, 5, 6, 11, 12]
def successor : Fin 5 → Fin 15 := ![5, 6, 11, 12, 13]
def requestWord : List (Fin 4) := [0, 2, 0, 2]
def returnWord : List (Fin 4) := [3]
def requestCode : ℚ := BootstrapConstant.encode requestWord
def returnCode : ℚ := BootstrapConstant.encode returnWord

theorem requestCode_bounds : 0 ≤ requestCode ∧ requestCode < 1 / 2 := BootstrapConstant.encode_interval _
theorem returnCode_bounds : 0 ≤ returnCode ∧ returnCode < 1 / 2 := BootstrapConstant.encode_interval _
theorem requestCode_cast : (requestCode : ℝ) = Stack.encode requestWord := BootstrapConstant.cast_encode _
theorem returnCode_cast : (returnCode : ℝ) = Stack.encode returnWord := BootstrapConstant.cast_encode _
theorem phase_ne_ready (k : Fin 5) : phase k ≠ 7 := by fin_cases k <;> decide
theorem phase_inj : Function.Injective phase := by intro i j; fin_cases i <;> fin_cases j <;> decide

end Coconut.PrepareSlots
