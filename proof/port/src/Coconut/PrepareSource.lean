import Coconut.PrepareSlots

/-! Five actual affine transitions: issue a fixed (zero, zero) request and a
return tag; SAVE; initialize the zero-query seed; halve twice. The final PC
is a seed-continuation label, deliberately not READY. -/
namespace Coconut.PrepareSource

open PrepareSlots SampleSlots FiniteCircuit

def index {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin p) (hj : j.val < width L) : Index L := ⟨j.val, hj⟩
@[simp] theorem persistent_index {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin p) (hj : j.val < width L) :
    persistent L (index L j hj) = j := Fin.ext rfl
def carrier {p : ℕ} (L : PrepareSlots.Layout p) : Index L := index L (reg (sl L) 0) (reg_before _ _)
def seedIndex {p : ℕ} (L : PrepareSlots.Layout p) : Index L := index L (ReadySlots.seedprep (rl L)) (ReadySlots.seedprep_before _)
def InControl {p : ℕ} (L : PrepareSlots.Layout p) (i : Fin p) : Prop :=
  (Initialization.boot (nl L).base).val ≤ i.val ∧ i.val < NoPELayout.digitalStart (nl L)
instance {p : ℕ} (L : PrepareSlots.Layout p) (i : Fin p) : Decidable (InControl L i) := inferInstanceAs (Decidable (_ ∧ _))

def row {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (i : Index L) : ℚ × Index L :=
  if InControl L (persistent L i) then
    (if persistent L i = pc L (successor k) then 1 else 0, carrier L)
  else if k = 0 ∧ persistent L i = NoPELayout.dreq (nl L) then (requestCode, carrier L)
  else if k = 0 ∧ persistent L i = NoPELayout.dret (nl L) then (returnCode, carrier L)
  else if hs : k = 1 ∧ ReadySlots.Shadow (rl L) (persistent L i) then
    let j : Fin 6 := ⟨i.val - NoPELayout.shadowStart (nl L), by
      have hb : NoPELayout.shadowStart (nl L) ≤ i.val ∧ i.val < NoPELayout.analogStart (nl L) := hs.2
      have he : (nl L).shadowCount = 6 := L.shadows
      rw [NoPELayout.analogStart, he] at hb
      omega⟩
    (1, index L (caller L j) (caller_before L j))
  else if k = 2 ∧ persistent L i = ReadySlots.qprep (rl L) then (0, carrier L)
  else if k = 2 ∧ persistent L i = ReadySlots.seedprep (rl L) then (1, carrier L)
  else if (k = 3 ∨ k = 4) ∧ persistent L i = ReadySlots.seedprep (rl L) then (1 / 2, seedIndex L)
  else (1, i)

def matrix {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (i : Index L) : Fin p → ℚ :=
  (row L k i).1 • basis (persistent L (row L k i).2)
def target {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) : Vec p := fun i =>
  if hi : i.val < width L then ((row L k ⟨i.val, hi⟩).1 : ℝ) * v (persistent L (row L k ⟨i.val, hi⟩).2) else 0

theorem target_persistent {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (i : Index L) :
    target L k v (persistent L i) = ((row L k i).1 : ℝ) * v (persistent L (row L k i).2) := by simp [target, persistent, ReadySlots.persistent, i.isLt]
theorem matrix_eval {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (i : Index L) :
    dot (matrix L k i) v = target L k v (persistent L i) := by rw [matrix, dot_smul, dot_basis, target_persistent]
theorem target_congr {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v w : Vec p)
    (he : ∀ i : Fin p, i.val < width L → v i = w i) : target L k v = target L k w := by
  funext i
  simp only [target]
  split_ifs with hi
  · rw [he _ (row L k ⟨i.val, hi⟩).2.isLt]
  · rfl

theorem row_bound {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (i : Index L) :
    |((row L k i).1 : ℝ)| ≤ 1 := by
  have hq : 0 ≤ (requestCode : ℝ) ∧ (requestCode : ℝ) < 1 / 2 := by
    constructor
    · exact_mod_cast requestCode_bounds.1
    · have h : (requestCode : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast requestCode_bounds.2
      norm_num at h; exact h
  have hr : 0 ≤ (returnCode : ℝ) ∧ (returnCode : ℝ) < 1 / 2 := by
    constructor
    · exact_mod_cast returnCode_bounds.1
    · have h : (returnCode : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast returnCode_bounds.2
      norm_num at h; exact h
  unfold row
  split_ifs <;> dsimp only <;> norm_num <;> apply abs_le.mpr <;> constructor <;> linarith

theorem target_box {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (hv : WaitClock.Box v) :
    WaitClock.Box (target L k v) := by
  intro i
  simp only [target]
  split_ifs with hi
  · apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_mul (row_bound L k ⟨i.val, hi⟩) (abs_le.mpr (hv _)) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  · norm_num

theorem target_clean {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) :
    WaitClock.Clean (sl L) (target L k v) := by
  intro i hi
  have hh : ¬ i.val < width L := Nat.not_lt_of_ge hi
  simp [target, hh]

theorem pc_control {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 15) : InControl L (pc L j) := by
  constructor
  · simp [PrepareSlots.pc, ReadySlots.control]
  · exact (ReadySlots.control_range (rl L) _).2
theorem target_pc {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (j : Fin 15) :
    target L k v (pc L j) = if j = successor k then v (reg (sl L) 0) else 0 := by
  have hi := PrepareSlots.pc_before L j
  rw [← persistent_index L (pc L j) hi, target_persistent]
  simp only [row, persistent_index, if_pos (pc_control L j), PrepareSlots.pc_inj, carrier]
  split_ifs <;> simp

theorem reg_not_control {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 17) : ¬ InControl L (reg (sl L) j) := by
  have hb : 24 ≤ (Initialization.boot (nl L).base).val := (ReadySlots.bounds (rl L)).1
  have hj := j.isLt
  change ¬ ((Initialization.boot (nl L).base).val ≤ j.val ∧ j.val < NoPELayout.digitalStart (nl L))
  omega
theorem reg_ne_digital {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 17) (d : Fin (nl L).digitalCount) :
    reg (sl L) j ≠ NoPELayout.digital (nl L) d := by
  have hd := (NoPELayout.digital_range (nl L) d).1
  have hb : 32 ≤ NoPELayout.digitalStart (nl L) := Initialization.constant_large _
  have hj := j.isLt
  intro he; have hh := congrArg Fin.val he
  change j.val = _ at hh
  omega
theorem reg_ne_analog {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 17) (d : Fin (nl L).analogCount) :
    reg (sl L) j ≠ NoPELayout.analog (nl L) d := by
  have hd := (NoPELayout.analog_range (nl L) d).1
  have hb : 32 ≤ NoPELayout.digitalStart (nl L) := Initialization.constant_large _
  have hj := j.isLt
  intro he; have hh := congrArg Fin.val he
  change j.val = _ at hh
  unfold NoPELayout.analogStart NoPELayout.shadowStart at hd
  omega

theorem target_reg {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (j : Fin 17) :
    target L k v (reg (sl L) j) = v (reg (sl L) j) := by
  have hi : (reg (sl L) j).val < width L := reg_before _ _
  rw [← persistent_index L _ hi, target_persistent]
  simp [row, persistent_index, reg_not_control, NoPELayout.dreq, NoPELayout.dret,
    reg_ne_digital, ReadySlots.reg_not_shadow, ReadySlots.qprep, ReadySlots.seedprep, reg_ne_analog]

theorem target_idle {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p) (hv : SampleCommit.Idle (sl L) v) :
    SampleCommit.Idle (sl L) (target L k v) := by intro j hj; rw [target_reg]; exact hv j hj
theorem target_initialized {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 5) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) : Initialization.Ready (nl L).base (target L k v) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    let j : Fin 17 := ⟨i.val, by omega⟩
    have he : i = reg (sl L) j := Fin.ext rfl
    rw [he, target_reg, ← he]
    exact hv.1 i hi
  · change target L k v (reg (sl L) 6) = target L k v (reg (sl L) 0)
    rw [target_reg, target_reg]
    exact hv.2

end Coconut.PrepareSource
