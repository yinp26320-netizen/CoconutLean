import Coconut.SampleCommit

/-! Concrete LENGTH-macro and SAMPLE control transitions. Only an already
established exact Boolean may determine the sampled successor state. -/
namespace Coconut.SampleFlow

open SampleSlots SampleCommit SignedAmplify

theorem amplify_range (x : ℝ) : -1 ≤ amplify 10 x ∧ amplify 10 x ≤ 1 :=
  clamp_range (2 * amplify 9 x)

theorem step_reg {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : Idle L v) (j : Fin 17) :
    step L theta v (reg L j) = v (reg L j) := by
  have h9 := hv 9 (by decide)
  have h10 := hv 10 (by decide)
  have h11 := hv 11 (by decide)
  have h12 := hv 12 (by decide)
  have h13 := hv 13 (by decide)
  have h14 := hv 14 (by decide)
  have hw := Nat.not_le_of_lt (reg_before L j)
  simp only [step, finish, if_neg hw, if_neg (reg_ne_pc L j 0), if_neg (reg_ne_pc L j 1),
    if_neg (reg_ne_pc L j 2), if_neg (reg_ne_pc L j 3), if_neg (value_ne_reg L j).symm,
    if_neg (bit_ne_reg L j).symm, reg_inj]
  fin_cases j <;> simp [h9, h10, h11, h12, h13, h14]

theorem step_idle {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : Idle L v) : Idle L (step L theta v) := by
  intro j hj
  rw [step_reg L theta v hv j]
  exact hv j hj

theorem step_ready {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : Idle L v)
    (hr : Initialization.Ready L.base.base v) : Initialization.Ready L.base.base (step L theta v) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    let j : Fin 17 := ⟨i.val, by omega⟩
    have he : i = reg L j := by apply Fin.ext; rfl
    rw [he, step_reg L theta v hv j, ← he]
    exact hr.1 i hi
  · change step L theta v (reg L 6) = step L theta v (reg L 0)
    rw [step_reg L theta v hv 6, step_reg L theta v hv 0]
    exact hr.2

theorem step_value {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    step L theta v (value L) = v (value L) +
      gate 2 (amplify 10 (v (reg L 7) - theta) - v (value L)) (v (pc L 0)) := by
  have hw := Nat.not_le_of_lt (value_before L)
  simp [step, finish, hw, corrections]
  ring

theorem step_bit {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    step L theta v (bit L) = v (bit L) +
      gate 2 ((amplify 10 (v (reg L 7) - theta) + 1) / 2 - v (bit L)) (v (pc L 0)) := by
  have hw := Nat.not_le_of_lt (bit_before L)
  simp [step, finish, hw, corrections]
  ring

theorem step_pc {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (j : Fin 4) :
    step L theta v (pc L j) =
      if j = 0 then v (pc L 0) - relu (v (pc L 0))
      else if j = 1 then v (pc L 1) + relu (v (pc L 0)) - relu (v (pc L 1) - v (bit L)) - relu (v (pc L 1) + v (bit L) - 1)
      else if j = 2 then v (pc L 2) + relu (v (pc L 1) - v (bit L))
      else v (pc L 3) + relu (v (pc L 1) + v (bit L) - 1) := by
  have hw := Nat.not_le_of_lt (pc_before L j)
  simp only [step, finish, if_neg hw]
  fin_cases j <;> simp [corrections]

/-- These are the four participating PC coordinates; all other persistent rows
are protected separately. This predicate makes no claim about unused PCs. -/
def Control {p : ℕ} (L : Layout p) (v : Vec p) (q : Fin 4) : Prop :=
  ∀ j : Fin 4, v (pc L j) = if j = q then 1 else 0

theorem entry_control {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hc : Control L v 0) (hb : 0 ≤ v (bit L) ∧ v (bit L) ≤ 1) :
    Control L (step L theta v) 1 := by
  have h0 : v (pc L 0) = 1 := by simpa using hc 0
  have h1 : v (pc L 1) = 0 := by simpa using hc 1
  have h2 : v (pc L 2) = 0 := by simpa using hc 2
  have h3 : v (pc L 3) = 0 := by simpa using hc 3
  intro j
  rw [step_pc]
  rw [h0, h1, h2, h3, relu_of_nonpos (by linarith : (0 : ℝ) - v (bit L) ≤ 0),
    relu_of_nonpos (by linarith : (0 : ℝ) + v (bit L) - 1 ≤ 0)]
  fin_cases j <;> norm_num [relu]

theorem entry_value {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hc : Control L v 0) :
    step L theta v (value L) = amplify 10 (v (reg L 7) - theta) ∧
    step L theta v (bit L) = (amplify 10 (v (reg L 7) - theta) + 1) / 2 := by
  have h0 : v (pc L 0) = 1 := by simpa using hc 0
  rw [step_value, step_bit, h0, gate_one, gate_one]
  constructor <;> ring

theorem nonentry_values {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hc : v (pc L 0) = 0) (hx : -1 ≤ v (value L) ∧ v (value L) ≤ 1)
    (hb : 0 ≤ v (bit L) ∧ v (bit L) ≤ 1) :
    step L theta v (value L) = v (value L) ∧ step L theta v (bit L) = v (bit L) := by
  have hr := amplify_range (v (reg L 7) - theta)
  rw [step_value, step_bit, hc, gate_zero (abs_le.mpr ⟨by linarith, by linarith⟩),
    gate_zero (abs_le.mpr ⟨by linarith, by linarith⟩)]
  exact ⟨add_zero _, add_zero _⟩

def boolReal (b : Bool) : ℝ := if b then 1 else 0
def target (b : Bool) : Fin 4 := if b then 3 else 2

theorem sample_control {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (b : Bool)
    (hc : Control L v 1) (hb : v (bit L) = boolReal b) :
    Control L (step L theta v) (target b) := by
  have h0 : v (pc L 0) = 0 := by simpa using hc 0
  have h1 : v (pc L 1) = 1 := by simpa using hc 1
  have h2 : v (pc L 2) = 0 := by simpa using hc 2
  have h3 : v (pc L 3) = 0 := by simpa using hc 3
  intro j
  rw [step_pc, h0, h1, h2, h3, hb]
  cases b <;> fin_cases j <;> norm_num [boolReal, target, relu, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem target_control {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (b : Bool)
    (hc : Control L v (target b)) (hb : 0 ≤ v (bit L) ∧ v (bit L) ≤ 1) :
    Control L (step L theta v) (target b) := by
  have h0 : v (pc L 0) = 0 := by cases b <;> simpa [target] using hc 0
  have h1 : v (pc L 1) = 0 := by cases b <;> simpa [target] using hc 1
  intro j
  rw [step_pc, h0, h1, hc 2, hc 3,
    relu_of_nonpos (by linarith : (0 : ℝ) - v (bit L) ≤ 0),
    relu_of_nonpos (by linarith : (0 : ℝ) + v (bit L) - 1 ≤ 0)]
  cases b <;> fin_cases j <;> norm_num [target, relu, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem entry_first {p n : ℕ} (L : Layout p) (v : Vec p) (hc : Control L v 0)
    (hn : 1 ≤ n) (hu : v (reg L 7) = BosRead.fingerprint n) :
    step L (23 / 100) v (value L) = (if n ≤ 2 then 1 else -1) ∧
    step L (23 / 100) v (bit L) = boolReal (decide (n ≤ 2)) := by
  rw [entry_value L (23 / 100) v hc |>.1, entry_value L (23 / 100) v hc |>.2, hu]
  norm_num only [Rat.cast_div, Rat.cast_ofNat]
  rw [LengthSplit.first_sign hn]
  by_cases h : n ≤ 2 <;> simp [h, boolReal]

end Coconut.SampleFlow
