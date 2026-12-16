import Coconut.EosProtocol
import Coconut.EosSources

/-! The rational matrix of section 5.3. Indices are zero-based: initialized=6,
snapshot=7, BOOT=24+states, and the constant digital stack follows the fixed
control registers. The constant changes entries, never width or depth. -/
namespace Coconut.Initialization

open FiniteCircuit

structure Layout (p : ℕ) where
  reader : EosRead.Layout p
  states : ℕ
  controls : ℕ
  controls_ge : 8 ≤ controls
  room : 24 + states + controls < p

def slot {p : ℕ} (L : Layout p) (i : Fin 17) : Fin p := EosRead.slot L.reader i
def boot {p : ℕ} (L : Layout p) : Fin p := ⟨24 + L.states, by have := L.room; omega⟩
def constant {p : ℕ} (L : Layout p) : Fin p := ⟨24 + L.states + L.controls, L.room⟩

theorem boot_large {p : ℕ} (L : Layout p) : 24 ≤ (boot L).val := by simp [boot]
theorem constant_large {p : ℕ} (L : Layout p) : 32 ≤ (constant L).val := by
  have := L.controls_ge
  simp only [constant]
  omega
theorem boot_ne_constant {p : ℕ} (L : Layout p) : boot L ≠ constant L := by
  have := L.controls_ge
  simp only [boot, constant, ne_eq, Fin.mk.injEq]
  omega

/-- Complete rational rows, including the retained identity rows. -/
def matrix {p : ℕ} (L : Layout p) (c : ℚ) : Matrix (Fin p) (Fin p) ℚ :=
  fun i => if 1 ≤ i.val ∧ i.val ≤ 5 then 0
    else if i.val = 6 then basis (slot L 0)
    else if i.val = 7 then basis (slot L 7) + basis (slot L 5)
    else if i = boot L then basis i + basis (slot L 0) - basis (slot L 6)
    else if i = constant L then basis i + c • (basis (slot L 0) - basis (slot L 6))
    else basis i

def update {p : ℕ} (L : Layout p) (c : ℚ) (v : Vec p) : Vec p :=
  fun i => if 1 ≤ i.val ∧ i.val ≤ 5 then 0
    else if i.val = 6 then v (slot L 0)
    else if i.val = 7 then v (slot L 7) + v (slot L 5)
    else if i = boot L then v i + v (slot L 0) - v (slot L 6)
    else if i = constant L then v i + (c : ℝ) * (v (slot L 0) - v (slot L 6))
    else v i

theorem matrix_apply {p : ℕ} (L : Layout p) (c : ℚ) (v : Vec p) : qmul (matrix L c) v = update L c v := by
  funext i
  change dot (matrix L c i) v = _
  unfold matrix update
  split_ifs <;> simp

theorem source_eq {p r : ℕ} (L : Layout p) (c : ℚ) (v : Vec p) :
    source (matrix L c) (0 : Matrix (Fin r) (Fin p) ℚ) 0 v = update L c v := by
  simp only [source]
  have hz : qmul (0 : Matrix (Fin p) (Fin r) ℚ) (fun i => relu (qmul (0 : Matrix (Fin r) (Fin p) ℚ) v i)) = 0 := by
    funext i
    simp [qmul]
  rw [hz, add_zero, matrix_apply]

theorem update_smul {p : ℕ} (L : Layout p) (c : ℚ) (a : ℝ) (v : Vec p) :
    update L c (a • v) = a • update L c v := by
  rw [← matrix_apply, qmul_smul, matrix_apply]

theorem update_clear {p : ℕ} (L : Layout p) (c : ℚ) (v : Vec p) (i : Fin p)
    (hi : 1 ≤ i.val ∧ i.val ≤ 5) : update L c v i = 0 := by simp [update, hi]

theorem update_carrier {p : ℕ} (L : Layout p) (c : ℚ) (v : Vec p) :
    update L c v (slot L 0) = v (slot L 0) := by
  have hb : ¬0 = 24 + L.states := by omega
  have hd : ¬0 = 24 + L.states + L.controls := by omega
  simp [update, slot, EosRead.slot, Fin.ext_iff, boot, constant, hb, hd]

theorem update_initialized {p : ℕ} (L : Layout p) (c : ℚ) (v : Vec p) :
    update L c v (slot L 6) = v (slot L 0) := by
  norm_num [update, slot, EosRead.slot, Fin.coe_ofNat_eq_mod]

theorem update_snapshot {p : ℕ} (L : Layout p) (c : ℚ) (v : Vec p) :
    update L c v (slot L 7) = v (slot L 7) + v (slot L 5) := by
  norm_num [update, slot, EosRead.slot, Fin.coe_ofNat_eq_mod]

theorem update_boot {p : ℕ} (L : Layout p) (c : ℚ) (v : Vec p) :
    update L c v (boot L) = v (boot L) + v (slot L 0) - v (slot L 6) := by
  have hb := boot_large L
  simp only [update]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp

theorem update_constant {p : ℕ} (L : Layout p) (c : ℚ) (v : Vec p) :
    update L c v (constant L) = v (constant L) + (c : ℝ) * (v (slot L 0) - v (slot L 6)) := by
  have hd := constant_large L
  simp only [update]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (boot_ne_constant L).symm]
  simp

theorem update_preserved {p : ℕ} (L : Layout p) (c : ℚ) (v : Vec p) (i : Fin p)
    (hi : i.val = 0 ∨ 8 ≤ i.val) (hb : i ≠ boot L) (hd : i ≠ constant L) :
    update L c v i = v i := by
  simp only [update]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hb, if_neg hd]

/-- Raw flags and u are zero, and the initialized marker equals the carrier.
All other coordinates, including observations, may contain arbitrary reals. -/
def Ready {p : ℕ} (L : Layout p) (v : Vec p) : Prop :=
  (∀ i : Fin p, 1 ≤ i.val ∧ i.val ≤ 5 → v i = 0) ∧ v (slot L 6) = v (slot L 0)

theorem update_ready {p : ℕ} (L : Layout p) (c : ℚ) (v : Vec p) : Ready L (update L c v) := by
  exact ⟨update_clear L c v, by rw [update_initialized, update_carrier]⟩

theorem ready_smul {p : ℕ} (L : Layout p) (a : ℝ) (v : Vec p) (hv : Ready L v) : Ready L (a • v) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    simp [hv.1 i hi]
  · simp only [Pi.smul_apply, smul_eq_mul, hv.2]

theorem update_of_ready {p : ℕ} (L : Layout p) (c : ℚ) (v : Vec p) (hv : Ready L v) : update L c v = v := by
  funext i
  by_cases hi : 1 ≤ i.val ∧ i.val ≤ 5
  · simp [update, hi, hv.1 i hi]
  · by_cases h6 : i.val = 6
    · have he : i = slot L 6 := by apply Fin.ext; simpa [slot, EosRead.slot] using h6
      subst i
      exact (update_initialized L c v).trans hv.2.symm
    · by_cases h7 : i.val = 7
      · have he : i = slot L 7 := by apply Fin.ext; simpa [slot, EosRead.slot] using h7
        subst i
        rw [update_snapshot, hv.1 (slot L 5) (by norm_num [slot, EosRead.slot, Fin.coe_ofNat_eq_mod]), add_zero]
      · simp [update, hi, h6, h7, hv.2, add_sub_cancel_right]

/-- Standard FFN with exactly 2p hidden neurons; no extra nonlinear neurons. -/
def parameters {p : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) : AttentionBlock.Parameters p 2 p 0 :=
  EosRead.parameters L.reader eps K heps (matrix L c) 0 0

theorem residual_exact {p : ℕ} (L : Layout p) (K c : ℚ) (v : Vec p) :
    pair v + ffn K (matrix L c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 (pair v) = (K : ℝ) • pair (update L c v) := by
  rw [residual_ffn_pair, source_eq, pair_smul]

end Coconut.Initialization
