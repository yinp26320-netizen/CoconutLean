import Coconut.CaptureOutput

/-! The two literal copy/zero matrices of section 7.7, for the existing
six-field caller. CAPTURE protects the new observations; RETURN restores
the saved caller and copies protected observations to the public outputs.
All unlisted rows are zero. No decoding operation is part of either map. -/
namespace Coconut.ReturnSource

open PrepareSlots FiniteCircuit

def reg {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 24) : Fin p :=
  ⟨j.val, by have := (nl L).base.room; omega⟩
def ri {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 24) : Index L :=
  ⟨j.val, by have := NoPELayout.firstWork_high (nl L); change 75 ≤ width L at this; omega⟩
def si {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 6) : Index L :=
  ⟨(shadow L j).val, shadow_before L j⟩
def phase (k : Fin 2) : Fin 15 := if k = 0 then 2 else 3
def successor (k : Fin 2) : Fin 15 := if k = 0 then 3 else 4

def route {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 2) (i : Index L) : Option (Index L) :=
  if i.val = 0 ∨ i.val = 6 then some (ri L 0)
  else if PrepareSource.InControl L (persistent L i) then
    if persistent L i = pc L (successor k) then some (ri L 0) else none
  else if k = 0 then
    if ReadySlots.Shadow (rl L) (persistent L i) then some i
    else if i.val = 17 then some (ri L 15)
    else if i.val = 18 then some (ri L 16) else none
  else if persistent L i = caller L 0 then some (si L 0)
  else if persistent L i = caller L 1 then some (si L 1)
  else if persistent L i = caller L 2 then some (si L 2)
  else if persistent L i = caller L 3 then some (si L 3)
  else if persistent L i = caller L 4 then some (si L 4)
  else if persistent L i = caller L 5 then some (si L 5)
  else if i.val = 19 then some (ri L 17)
  else if i.val = 20 then some (ri L 18) else none

def matrix {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 2) (i : Fin p) : Fin p → ℚ :=
  if hi : i.val < width L then
    match route L k ⟨i.val, hi⟩ with
    | some j => basis (persistent L j)
    | none => 0
  else 0
def target {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 2) (v : Vec p) : Vec p := fun i =>
  if hi : i.val < width L then
    match route L k ⟨i.val, hi⟩ with
    | some j => v (persistent L j)
    | none => 0
  else 0

theorem matrix_eval {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 2) (v : Vec p) :
    qmul (matrix L k) v = target L k v := by
  funext i
  change dot (matrix L k i) v = _
  unfold matrix target
  split_ifs with hi
  · cases route L k ⟨i.val, hi⟩ <;> simp
  · simp

theorem target_congr {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 2) (v w : Vec p)
    (he : ∀ i : Fin p, i.val < width L → v i = w i) : target L k v = target L k w := by
  funext i
  simp only [target]
  split_ifs with hi
  · cases route L k ⟨i.val, hi⟩ with
    | none => rfl
    | some j => exact he _ j.isLt
  · rfl

theorem target_box {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 2) (v : Vec p)
    (hv : WaitClock.Box v) : WaitClock.Box (target L k v) := by
  intro i
  simp only [target]
  split_ifs with hi
  · cases route L k ⟨i.val, hi⟩ with
    | none => norm_num
    | some j => exact hv _
  · norm_num

theorem target_clean {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 2) (v : Vec p) :
    WaitClock.Clean (sl L) (target L k v) := by
  intro i hi
  simp [target, show ¬ i.val < width L from Nat.not_lt_of_ge hi]

theorem target_smul {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 2) (v : Vec p) (a : ℝ) :
    target L k (a • v) = a • target L k v := by
  erw [← matrix_eval, qmul_smul, matrix_eval]

theorem reg_before {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 24) : (reg L j).val < width L :=
  (ri L j).isLt
theorem reg_not_control {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 24) :
    ¬ PrepareSource.InControl L (reg L j) := by
  have h := Initialization.boot_large (nl L).base
  have := j.isLt
  change ¬ ((Initialization.boot (nl L).base).val ≤ j.val ∧ _)
  omega
theorem reg_not_shadow {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 24) :
    ¬ ReadySlots.Shadow (rl L) (reg L j) := by
  have h := Initialization.constant_large (nl L).base
  have := j.isLt
  change ¬ (NoPELayout.shadowStart (nl L) ≤ j.val ∧ _)
  change 32 ≤ NoPELayout.digitalStart (nl L) at h
  unfold NoPELayout.shadowStart
  omega

theorem capture_reg {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (j : Fin 24) :
    target L 0 v (reg L j) =
      if j = 0 ∨ j = 6 then v (reg L 0)
      else if j = 17 then v (reg L 15) else if j = 18 then v (reg L 16) else 0 := by
  have hc := reg_not_control L j
  have hs := reg_not_shadow L j
  simp only [target, reg_before, dif_pos]
  have he : persistent L ⟨(reg L j).val, reg_before L j⟩ = reg L j := Fin.ext rfl
  simp only [route, he, if_neg hc, if_neg hs]
  fin_cases j <;> norm_num [reg, ri, persistent, ReadySlots.persistent, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem target_pc {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 2) (v : Vec p) (j : Fin 15) :
    target L k v (pc L j) = if j = successor k then v (reg L 0) else 0 := by
  have hp := PrepareSlots.pc_before L j
  have hlo : 24 ≤ (pc L j).val := by change 24 ≤ 24 + (nl L).base.states + j.val; omega
  have hc := PrepareSource.pc_control L j
  simp only [target, hp, dif_pos]
  have he : persistent L ⟨(pc L j).val, hp⟩ = pc L j := Fin.ext rfl
  simp only [route, he, if_neg (by omega : ¬ ((pc L j).val = 0 ∨ (pc L j).val = 6)),
    if_pos hc, PrepareSlots.pc_inj]
  split_ifs <;> rfl

theorem capture_shadow {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (j : Fin 6) :
    target L 0 v (shadow L j) = v (shadow L j) := by
  have hp := shadow_before L j
  have hr := NoPELayout.shadow_range (nl L) ⟨j.val, by rw [L.shadows]; exact j.isLt⟩
  change NoPELayout.shadowStart (nl L) ≤ (shadow L j).val ∧ (shadow L j).val < NoPELayout.analogStart (nl L) at hr
  have hd : 32 ≤ NoPELayout.digitalStart (nl L) := Initialization.constant_large _
  have hds : NoPELayout.digitalStart (nl L) ≤ NoPELayout.shadowStart (nl L) := by unfold NoPELayout.shadowStart; omega
  have he : persistent L ⟨(shadow L j).val, hp⟩ = shadow L j := Fin.ext rfl
  have hs : ReadySlots.Shadow (rl L) (shadow L j) := hr
  have hc : ¬ PrepareSource.InControl L (shadow L j) := by
    change ¬ (_ ∧ (shadow L j).val < NoPELayout.digitalStart (nl L)); omega
  simp only [target, hp, dif_pos, route, he, if_neg (by omega : ¬ ((shadow L j).val = 0 ∨ (shadow L j).val = 6)),
    if_neg hc, if_pos hs]
  rfl

end Coconut.ReturnSource
