import Coconut.LengthSplit

/-! Fixed control and compiler storage for the initial comparison/SAMPLE macro.
All persistent coordinates retain the complete NoPE layout from round12. -/
namespace Coconut.SampleSlots

structure Layout (p : ℕ) where
  base : NoPELayout.Layout p
  controls_ge : 11 ≤ base.base.controls
  work_ge : 10 ≤ NoPELayout.workCount base

def reg {p : ℕ} (L : Layout p) (j : Fin 17) : Fin p := Initialization.slot L.base.base j
def pcOffset (j : Fin 4) : ℕ := if j = 0 then 1 else 7 + j.val
def pc {p : ℕ} (L : Layout p) (j : Fin 4) : Fin p :=
  ⟨(Initialization.boot L.base.base).val + pcOffset j, by
    have hc := L.controls_ge
    have hr := L.base.base.room
    have hj := j.isLt
    simp only [Initialization.boot, pcOffset]
    split_ifs <;> omega⟩
def work {p : ℕ} (L : Layout p) (j : Fin 10) : Fin p :=
  NoPELayout.compiled L.base ⟨j.val, lt_of_lt_of_le j.isLt L.work_ge⟩
def value {p : ℕ} (L : Layout p) : Fin p := NoPELayout.vlen L.base
def bit {p : ℕ} (L : Layout p) : Fin p := LengthCompare.resultSlot L.base

@[simp] theorem work_index {p : ℕ} (L : Layout p) (j : Fin 10) :
    (work L j).val = NoPELayout.workStart L.base + j.val := rfl

theorem pc_low {p : ℕ} (L : Layout p) (j : Fin 4) :
    (pc L j).val < NoPELayout.digitalStart L.base := by
  have hc := L.controls_ge
  have hj := j.isLt
  simp only [pc, pcOffset, NoPELayout.digitalStart, Initialization.constant, Initialization.boot]
  split_ifs <;> omega

theorem pc_high {p : ℕ} (L : Layout p) (j : Fin 4) : 24 ≤ (pc L j).val := by
  simp only [pc, Initialization.boot]
  omega

@[simp] theorem work_inj {p : ℕ} (L : Layout p) (i j : Fin 10) : work L i = work L j ↔ i = j := by
  simp only [Fin.ext_iff, work_index]
  omega

@[simp] theorem pc_inj {p : ℕ} (L : Layout p) (i j : Fin 4) : pc L i = pc L j ↔ i = j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [pc, pcOffset, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

theorem before_work {p : ℕ} (L : Layout p) (i : Fin p)
    (hi : i.val < NoPELayout.workStart L.base) (j : Fin 10) : i ≠ work L j := by
  intro he
  have h := congrArg Fin.val he
  rw [work_index] at h
  omega

theorem reg_before {p : ℕ} (L : Layout p) (j : Fin 17) : (reg L j).val < NoPELayout.workStart L.base := by
  have hw := NoPELayout.firstWork_high L.base
  have hj := j.isLt
  change 75 ≤ NoPELayout.workStart L.base at hw
  change j.val < _
  omega

theorem pc_before {p : ℕ} (L : Layout p) (j : Fin 4) : (pc L j).val < NoPELayout.workStart L.base := by
  have hp := pc_low L j
  unfold NoPELayout.workStart NoPELayout.analogStart NoPELayout.shadowStart
  omega

theorem value_before {p : ℕ} (L : Layout p) : (value L).val < NoPELayout.workStart L.base :=
  (NoPELayout.analog_range L.base _).2

theorem bit_before {p : ℕ} (L : Layout p) : (bit L).val < NoPELayout.workStart L.base :=
  (NoPELayout.analog_range L.base _).2

@[simp] theorem reg_ne_work {p : ℕ} (L : Layout p) (i : Fin 17) (j : Fin 10) : reg L i ≠ work L j :=
  before_work L _ (reg_before L i) j
@[simp] theorem pc_ne_work {p : ℕ} (L : Layout p) (i : Fin 4) (j : Fin 10) : pc L i ≠ work L j :=
  before_work L _ (pc_before L i) j
@[simp] theorem value_ne_work {p : ℕ} (L : Layout p) (j : Fin 10) : value L ≠ work L j :=
  before_work L _ (value_before L) j
@[simp] theorem bit_ne_work {p : ℕ} (L : Layout p) (j : Fin 10) : bit L ≠ work L j :=
  before_work L _ (bit_before L) j

/-- Only the ten explicitly allocated compiler coordinates are replaced. -/
def pack {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) : Vec p := fun i =>
  if h : NoPELayout.workStart L.base ≤ i.val ∧ i.val < NoPELayout.workStart L.base + 10 then
    w ⟨i.val - NoPELayout.workStart L.base, by omega⟩ else v i

@[simp] theorem pack_work {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) (j : Fin 10) :
    pack L v w (work L j) = w j := by
  have hj := j.isLt
  simp [pack, work_index, hj]

theorem pack_before {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) (i : Fin p)
    (hi : i.val < NoPELayout.workStart L.base) : pack L v w i = v i := by
  simp [pack, show ¬ NoPELayout.workStart L.base ≤ i.val by omega]

@[simp] theorem pack_reg {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) (j : Fin 17) :
    pack L v w (reg L j) = v (reg L j) := pack_before L v w _ (reg_before L j)
@[simp] theorem pack_pc {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) (j : Fin 4) :
    pack L v w (pc L j) = v (pc L j) := pack_before L v w _ (pc_before L j)
@[simp] theorem pack_value {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) :
    pack L v w (value L) = v (value L) := pack_before L v w _ (value_before L)
@[simp] theorem pack_bit {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) :
    pack L v w (bit L) = v (bit L) := pack_before L v w _ (bit_before L)

theorem pack_update {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) (j : Fin 10) (x : ℝ) :
    Function.update (pack L v w) (work L j) x = pack L v (Function.update w j x) := by
  funext i
  by_cases he : i = work L j
  · subst i
    simp
  · rw [Function.update_of_ne he]
    unfold pack
    split_ifs with hi
    · rw [Function.update_of_ne]
      intro h
      apply he
      apply Fin.ext
      have hv := congrArg Fin.val h
      simp only at hv
      change i.val = NoPELayout.workStart L.base + j.val
      omega
    · rfl

theorem pack_self {p : ℕ} (L : Layout p) (v : Vec p) : pack L v (fun j => v (work L j)) = v := by
  funext i
  unfold pack
  split_ifs with hi
  · dsimp only
    congr 1
    apply Fin.ext
    simp only [work_index]
    omega
  · rfl

@[simp] theorem reg_inj {p : ℕ} (L : Layout p) (i j : Fin 17) : reg L i = reg L j ↔ i = j := by
  simp [reg, Initialization.slot, EosRead.slot, Fin.ext_iff]

@[simp] theorem reg_ne_pc {p : ℕ} (L : Layout p) (i : Fin 17) (j : Fin 4) : reg L i ≠ pc L j := by
  have hh := pc_high L j
  have hi := i.isLt
  intro he
  have hv := congrArg Fin.val he
  change i.val = (pc L j).val at hv
  omega

@[simp] theorem value_ne_reg {p : ℕ} (L : Layout p) (i : Fin 17) : value L ≠ reg L i := by
  have hh := LengthCompare.vlen_high L.base
  have hi := i.isLt
  intro he
  have hv := congrArg Fin.val he
  change (NoPELayout.vlen L.base).val = i.val at hv
  omega

@[simp] theorem bit_ne_reg {p : ℕ} (L : Layout p) (i : Fin 17) : bit L ≠ reg L i := by
  have hh := LengthCompare.vlen_high L.base
  rw [NoPELayout.vlen_index] at hh
  have hi := i.isLt
  intro he
  have hv := congrArg Fin.val he
  change NoPELayout.analogStart L.base + 24 = i.val at hv
  omega

@[simp] theorem value_ne_pc {p : ℕ} (L : Layout p) (j : Fin 4) : value L ≠ pc L j := by
  have hh := pc_low L j
  intro he
  have hv := congrArg Fin.val he
  change NoPELayout.analogStart L.base = (pc L j).val at hv
  unfold NoPELayout.analogStart NoPELayout.shadowStart at hv
  omega

@[simp] theorem bit_ne_pc {p : ℕ} (L : Layout p) (j : Fin 4) : bit L ≠ pc L j := by
  have hh := pc_low L j
  intro he
  have hv := congrArg Fin.val he
  change NoPELayout.analogStart L.base + 24 = (pc L j).val at hv
  unfold NoPELayout.analogStart NoPELayout.shadowStart at hv
  omega

@[simp] theorem bit_ne_value {p : ℕ} (L : Layout p) : bit L ≠ value L := LengthCompare.result_ne_vlen L.base

theorem pc_length {p : ℕ} (L : Layout p) : pc L 0 = BootTransition.pcLength L.base := by
  apply Fin.ext
  norm_num [pc, pcOffset, BootTransition.pcLength]

end Coconut.SampleSlots
