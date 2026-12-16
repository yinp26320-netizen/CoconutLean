import Coconut.SeedCounter

/-! Seven new compiler slots, after all three existing work banks. The
borrowed live Dreq is used as unary counter only after its shadow is saved. -/
namespace Coconut.SeedSlots

structure Layout (p : ℕ) where
  base : PrepareSlots.Layout p
  room : 17 + 2 * PrepareSlots.width base ≤ NoPELayout.workCount (PrepareSlots.nl base)
abbrev pl {p : ℕ} (L : Layout p) := L.base
abbrev sl {p : ℕ} (L : Layout p) := PrepareSlots.sl L.base
abbrev rl {p : ℕ} (L : Layout p) := PrepareSlots.rl L.base
abbrev nl {p : ℕ} (L : Layout p) := PrepareSlots.nl L.base
abbrev width {p : ℕ} (L : Layout p) := PrepareSlots.width L.base
abbrev pc {p : ℕ} (L : Layout p) := PrepareSlots.pc L.base
abbrev reg {p : ℕ} (L : Layout p) := SampleSlots.reg (sl L)
def counter {p : ℕ} (L : Layout p) := NoPELayout.dreq (nl L)
def seedprep {p : ℕ} (L : Layout p) := ReadySlots.seedprep (rl L)
def ready {p : ℕ} (L : Layout p) := ReadySlots.ready (rl L)
def start {p : ℕ} (L : Layout p) := 3 * width L + 10

def work {p : ℕ} (L : Layout p) (j : Fin 7) : Fin p :=
  NoPELayout.compiled (nl L) ⟨10 + 2 * width L + j.val, by
    have hr : 17 + 2 * width L ≤ NoPELayout.workCount (nl L) := L.room
    have := j.isLt; omega⟩
@[simp] theorem work_index {p : ℕ} (L : Layout p) (j : Fin 7) : (work L j).val = start L + j.val := by
  change width L + (10 + 2 * width L + j.val) = 3 * width L + 10 + j.val
  omega
@[simp] theorem work_inj {p : ℕ} (L : Layout p) (i j : Fin 7) : work L i = work L j ↔ i = j := by
  simp only [Fin.ext_iff, work_index]; omega

theorem persistent_before {p : ℕ} (L : Layout p) (i : Fin p) (hi : i.val < width L) : i.val < start L := by unfold start; omega
theorem reg_before {p : ℕ} (L : Layout p) (j : Fin 17) : (reg L j).val < width L := SampleSlots.reg_before _ _
theorem pc_before {p : ℕ} (L : Layout p) (j : Fin 15) : (pc L j).val < width L := PrepareSlots.pc_before _ _
theorem counter_before {p : ℕ} (L : Layout p) : (counter L).val < width L := by
  have h := (NoPELayout.digital_range (nl L) ⟨2, by have := (nl L).digital_ge; omega⟩).2
  change NoPELayout.digitalStart (nl L) + 2 < NoPELayout.shadowStart (nl L) + (nl L).shadowCount + (nl L).analogCount
  change NoPELayout.digitalStart (nl L) + 2 < NoPELayout.shadowStart (nl L) at h
  omega
theorem seed_before {p : ℕ} (L : Layout p) : (seedprep L).val < width L := ReadySlots.seedprep_before _
theorem ready_before {p : ℕ} (L : Layout p) : (ready L).val < width L := ReadySlots.control_before _ _

def pack {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 7 → ℝ) : Vec p := fun i =>
  if h : start L ≤ i.val ∧ i.val < start L + 7 then w ⟨i.val - start L, by omega⟩ else v i
@[simp] theorem pack_work {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 7 → ℝ) (j : Fin 7) :
    pack L v w (work L j) = w j := by have := j.isLt; simp [pack, work_index, *]
theorem pack_before {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 7 → ℝ) (i : Fin p) (hi : i.val < start L) :
    pack L v w i = v i := by simp [pack, show ¬ start L ≤ i.val by omega]
@[simp] theorem pack_reg {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 7 → ℝ) (j : Fin 17) :
    pack L v w (reg L j) = v (reg L j) := pack_before L v w _ (persistent_before L _ (reg_before L j))
@[simp] theorem pack_pc {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 7 → ℝ) (j : Fin 15) :
    pack L v w (pc L j) = v (pc L j) := pack_before L v w _ (persistent_before L _ (pc_before L j))
@[simp] theorem pack_counter {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 7 → ℝ) :
    pack L v w (counter L) = v (counter L) := pack_before L v w _ (persistent_before L _ (counter_before L))
@[simp] theorem pack_seed {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 7 → ℝ) :
    pack L v w (seedprep L) = v (seedprep L) := pack_before L v w _ (persistent_before L _ (seed_before L))
@[simp] theorem pack_ready {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 7 → ℝ) :
    pack L v w (ready L) = v (ready L) := pack_before L v w _ (persistent_before L _ (ready_before L))

theorem pack_update {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 7 → ℝ) (j : Fin 7) (x : ℝ) :
    Function.update (pack L v w) (work L j) x = pack L v (Function.update w j x) := by
  funext i
  by_cases he : i = work L j
  · subst i; simp
  · rw [Function.update_of_ne he]
    unfold pack
    split_ifs with hi
    · rw [Function.update_of_ne]
      intro h; apply he; apply Fin.ext
      have hv := congrArg Fin.val h
      simp only at hv
      rw [work_index]; omega
    · rfl

theorem pack_self {p : ℕ} (L : Layout p) (v : Vec p) : pack L v (fun j => v (work L j)) = v := by
  funext i
  unfold pack
  split_ifs with hi
  · dsimp only; congr 1; apply Fin.ext; simp only [work_index]; omega
  · rfl

def exampleLayout : Layout 289 := ⟨PrepareNetwork.exampleLayout, by decide⟩

end Coconut.SeedSlots
