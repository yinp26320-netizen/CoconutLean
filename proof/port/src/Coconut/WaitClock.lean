import Coconut.BootSampleInput

/-! WAIT source semantics computes both clock stages before committing.
All indices and matrices remain those of the fixed 44-block network. -/
namespace Coconut.WaitClock

open SampleSlots

def Box {p : ℕ} (v : Vec p) : Prop := ∀ i, -1 ≤ v i ∧ v i ≤ 1
def Clean {p : ℕ} (L : Layout p) (v : Vec p) : Prop :=
  ∀ i, NoPELayout.workStart L.base ≤ i.val → v i = 0

@[simp] theorem reg_inj {p : ℕ} (L : Layout p) (i j : Fin 17) : reg L i = reg L j ↔ i = j := by
  simp [reg, Initialization.slot, EosRead.slot, Fin.ext_iff]

theorem clean_work {p : ℕ} (L : Layout p) (v : Vec p) (hv : Clean L v) (j : Fin 10) : v (work L j) = 0 :=
  hv _ (by rw [work_index]; omega)

noncomputable def z1 {p : ℕ} (L : Layout p) (v : Vec p) : ℝ := relu (8 * v (reg L 11) - v (reg L 10))
noncomputable def z2 {p : ℕ} (L : Layout p) (v : Vec p) : ℝ := relu (8 * v (reg L 11) - 2 * v (reg L 10))
noncomputable def next {p : ℕ} (L : Layout p) (v : Vec p) : ℝ := relu (2 * v (reg L 11) - z1 L v + z2 L v)

noncomputable def clocked {p : ℕ} (L : Layout p) (v : Vec p) : Vec p := fun i =>
  if i = reg L 12 then z1 L v
  else if i = reg L 13 then z2 L v
  else if i = reg L 14 then next L v else v i

theorem stages {p : ℕ} (L : Layout p) (v : Vec p) :
    BootTransition.clockV L.base (BootTransition.clock12 L.base v) = clocked L v := by
  have eqreg (j : Fin 17) : BootTransition.reg L.base j = reg L j := rfl
  funext i
  simp only [BootTransition.clockV, BootTransition.clock12, eqreg, reg_inj]
  norm_num only [Fin.reduceEq, ite_false, ite_true]
  by_cases h12 : i = reg L 12 <;> by_cases h13 : i = reg L 13 <;> by_cases h14 : i = reg L 14 <;>
    simp_all [clocked, z1, z2, next]

theorem clocked_reg {p : ℕ} (L : Layout p) (v : Vec p) (j : Fin 17) :
    clocked L v (reg L j) = if j = 12 then z1 L v else if j = 13 then z2 L v else if j = 14 then next L v else v (reg L j) := by
  simp [clocked]

theorem clocked_clean {p : ℕ} (L : Layout p) (v : Vec p) (hv : Clean L v) : Clean L (clocked L v) := by
  intro i hi
  have hn (j : Fin 17) : i ≠ reg L j := by intro h; have := congrArg Fin.val h; have := reg_before L j; omega
  simp [clocked, hn, hv i hi]

theorem stage_bounds {p : ℕ} (L : Layout p) (v : Vec p) (hi : v (reg L 10) = 1)
    (ht : 0 ≤ v (reg L 11) ∧ v (reg L 11) ≤ 1 / 4) :
    (0 ≤ z1 L v ∧ z1 L v ≤ 1) ∧ z2 L v = 0 ∧ (0 ≤ next L v ∧ next L v ≤ 1 / 2) := by
  have h1 : 0 ≤ z1 L v ∧ z1 L v ≤ 1 := by
    rw [z1, hi]
    constructor
    · exact le_max_right _ _
    · exact max_le (by linarith) (by norm_num)
  have h2 : z2 L v = 0 := by rw [z2, hi]; apply relu_of_nonpos; linarith
  refine ⟨h1, h2, ?_⟩
  rw [next, h2, add_zero]
  constructor
  · exact le_max_right _ _
  · exact max_le (by linarith [h1.1]) (by norm_num)

theorem clocked_box {p : ℕ} (L : Layout p) (v : Vec p) (hb : Box v) (hi : v (reg L 10) = 1)
    (ht : 0 ≤ v (reg L 11) ∧ v (reg L 11) ≤ 1 / 4) : Box (clocked L v) := by
  obtain ⟨h1, h2, hn⟩ := stage_bounds L v hi ht
  intro i
  simp only [clocked]
  split_ifs <;> first | exact hb i | (rw [h2]; norm_num) | constructor <;> linarith

/-- One simultaneous WAIT commit. Its clock expressions use this pass's
new z1,z2,next values, never the incoming intermediate slots. -/
noncomputable def step {p : ℕ} (L : Layout p) (v : Vec p) : Vec p := fun i =>
  if NoPELayout.workStart L.base ≤ i.val then 0
  else if i = reg L 10 then v i - z1 L v + z2 L v
  else if i = reg L 9 then v i + z1 L v - z2 L v
  else if i = reg L 11 then next L v
  else if i = reg L 12 ∨ i = reg L 13 ∨ i = reg L 14 then 0
  else v i

theorem step_clean {p : ℕ} (L : Layout p) (v : Vec p) : Clean L (step L v) := by intro i hi; simp [step, hi]

theorem step_reg {p : ℕ} (L : Layout p) (v : Vec p) (j : Fin 17) :
    step L v (reg L j) =
      if j = 10 then v (reg L j) - z1 L v + z2 L v
      else if j = 9 then v (reg L j) + z1 L v - z2 L v
      else if j = 11 then next L v
      else if j = 12 ∨ j = 13 ∨ j = 14 then 0 else v (reg L j) := by
  simp [step, Nat.not_le_of_lt (reg_before L j)]

theorem step_front {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) (hi : i.val < 9) : step L v i = v i := by
  have hw : i.val < NoPELayout.workStart L.base := by
    have := NoPELayout.firstWork_high L.base
    change 75 ≤ NoPELayout.workStart L.base at this
    omega
  have hn (j : Fin 17) (hj : 9 ≤ j.val) : i ≠ reg L j := by
    intro h
    have he := congrArg Fin.val h
    change i.val = j.val at he
    omega
  simp [step, Nat.not_le_of_lt hw, hn 9 (by decide), hn 10 (by decide), hn 11 (by decide),
    hn 12 (by decide), hn 13 (by decide), hn 14 (by decide)]

theorem step_ready {p : ℕ} (L : Layout p) (v : Vec p) (hr : Initialization.Ready L.base.base v) :
    Initialization.Ready L.base.base (step L v) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [step_front L v i (by omega)]
    exact hr.1 i hi
  · change step L v (reg L 6) = step L v (reg L 0)
    rw [step_reg, step_reg]
    simpa using! hr.2

noncomputable def seed (m : ℕ) : ℝ := (1 / 2) ^ (m + 2)

@[simp] theorem seed_zero : seed 0 = 1 / 4 := by norm_num [seed]

theorem seed_succ (m : ℕ) : seed (m + 1) = seed m / 2 := by
  unfold seed
  rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
  ring

theorem seed_bounds (m : ℕ) : 0 < seed m ∧ seed m ≤ 1 / 4 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [seed_succ]; constructor <;> linarith

theorem advancing {p : ℕ} (L : Layout p) (v : Vec p) (m : ℕ)
    (hi : v (reg L 10) = 1) (ht : v (reg L 11) = seed (m + 1)) :
    z1 L v = 0 ∧ z2 L v = 0 ∧ next L v = seed m := by
  have hb := seed_bounds m
  have hsmall : v (reg L 11) ≤ 1 / 8 := by rw [ht, seed_succ]; linarith
  have hp : 0 ≤ v (reg L 11) := by rw [ht]; exact le_of_lt (seed_bounds _).1
  have h1 : z1 L v = 0 := by rw [z1, hi]; apply relu_of_nonpos; linarith
  have h2 : z2 L v = 0 := by rw [z2, hi]; apply relu_of_nonpos; linarith
  refine ⟨h1, h2, ?_⟩
  rw [next, h1, h2, sub_zero, add_zero, relu_of_nonneg (by linarith), ht, seed_succ]
  ring

theorem terminating {p : ℕ} (L : Layout p) (v : Vec p)
    (hi : v (reg L 10) = 1) (ht : v (reg L 11) = seed 0) :
    z1 L v = 1 ∧ z2 L v = 0 ∧ next L v = 0 := by
  norm_num [z1, z2, next, hi, ht, relu]

end Coconut.WaitClock
