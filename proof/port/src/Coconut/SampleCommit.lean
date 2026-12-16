import Coconut.SampleOrdinary

/-! A single simultaneous Fend after the comparison and SAMPLE correction
groups. New control and new Boolean output never feed their own ordinary pass. -/
namespace Coconut.SampleCommit

open SampleSlots FiniteCircuit SignedAmplify

def finish {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) : Vec p := fun i =>
  if NoPELayout.workStart L.base ≤ i.val then 0
  else if i = pc L 0 then v i - w 5
  else if i = pc L 1 then v i + w 5 - w 8 - w 9
  else if i = pc L 2 then v i + w 8
  else if i = pc L 3 then v i + w 9
  else if i = value L then v i + 2 * w 6
  else if i = bit L then v i + 2 * w 7
  else if i = reg L 10 then v i - v (reg L 12) + v (reg L 13)
  else if i = reg L 9 then v i + v (reg L 12) - v (reg L 13)
  else if i = reg L 11 then v (reg L 14)
  else if i = reg L 12 ∨ i = reg L 13 ∨ i = reg L 14 then 0
  else v i

def matrix {p : ℕ} (L : Layout p) : Matrix (Fin p) (Fin p) ℚ := fun i =>
  if NoPELayout.workStart L.base ≤ i.val then 0
  else if i = pc L 0 then basis i - basis (work L 5)
  else if i = pc L 1 then basis i + basis (work L 5) - basis (work L 8) - basis (work L 9)
  else if i = pc L 2 then basis i + basis (work L 8)
  else if i = pc L 3 then basis i + basis (work L 9)
  else if i = value L then basis i + (2 : ℚ) • basis (work L 6)
  else if i = bit L then basis i + (2 : ℚ) • basis (work L 7)
  else if i = reg L 10 then basis i - basis (reg L 12) + basis (reg L 13)
  else if i = reg L 9 then basis i + basis (reg L 12) - basis (reg L 13)
  else if i = reg L 11 then basis (reg L 14)
  else if i = reg L 12 ∨ i = reg L 13 ∨ i = reg L 14 then 0
  else basis i

def group {p : ℕ} (L : Layout p) : Groups.Group p 2 := ⟨matrix L, 0, 0⟩

theorem group_eval {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.eval (group L) v = finish L v (fun j => v (work L j)) := by
  have hz : qmul (0 : Matrix (Fin p) (Fin 2) ℚ) (fun j => relu (qmul (0 : Matrix (Fin 2) (Fin p) ℚ) v j)) = 0 := by
    funext i
    simp [qmul]
  change qmul (matrix L) v + qmul (0 : Matrix (Fin p) (Fin 2) ℚ)
    (fun j => relu (qmul (0 : Matrix (Fin 2) (Fin p) ℚ) v j)) = _
  rw [hz, add_zero]
  funext i
  change dot (matrix L i) v = _
  have select (P : Prop) [Decidable P] (a b : Fin p → ℚ) :
      dot (if P then a else b) v = if P then dot a v else dot b v := by
    by_cases h : P <;> simp only [h, ite_true, ite_false]
  simp only [matrix, finish, select, dot_zero, dot_basis, dot_add, dot_sub, dot_smul, Rat.cast_ofNat]

theorem group_pack {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) :
    Groups.eval (group L) (pack L v w) = finish L v w := by
  rw [group_eval]
  funext i
  by_cases hi : NoPELayout.workStart L.base ≤ i.val
  · simp [finish, hi]
  · have hb : i.val < NoPELayout.workStart L.base := by omega
    simp [finish, hi, pack_before L v w i hb]

/-- Compiler storage is cleared by this actual matrix, including unused padding. -/
theorem finish_work {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) (i : Fin p)
    (hi : NoPELayout.workStart L.base ≤ i.val) : finish L v w i = 0 := by simp [finish, hi]

def Idle {p : ℕ} (L : Layout p) (v : Vec p) : Prop :=
  ∀ j : Fin 17, 9 ≤ j.val ∧ j.val ≤ 14 → v (reg L j) = 0

theorem clock12_idle {p : ℕ} (L : Layout p) (v : Vec p) (hv : Idle L v) :
    BootTransition.clock12 L.base v = v := by
  have h10 := hv 10 (by decide)
  have h11 := hv 11 (by decide)
  have h12 := hv 12 (by decide)
  have h13 := hv 13 (by decide)
  funext i
  change (if i = reg L 12 then relu (8 * v (reg L 11) - v (reg L 10))
    else if i = reg L 13 then relu (8 * v (reg L 11) - 2 * v (reg L 10)) else v i) = v i
  by_cases h : i = reg L 12
  · subst i; simp [h10, h11, h12, relu]
  · by_cases h' : i = reg L 13
    · subst i; simp [h10, h11, h13, h, relu]
    · simp [h, h']

theorem clockV_idle {p : ℕ} (L : Layout p) (v : Vec p) (hv : Idle L v) :
    BootTransition.clockV L.base v = v := by
  have h11 := hv 11 (by decide)
  have h12 := hv 12 (by decide)
  have h13 := hv 13 (by decide)
  have h14 := hv 14 (by decide)
  funext i
  change (if i = reg L 14 then relu (2 * v (reg L 11) - v (reg L 12) + v (reg L 13)) else v i) = v i
  by_cases h : i = reg L 14
  · subst i; simp [h11, h12, h13, h14, relu]
  · simp [h]

def groups {p : ℕ} (L : Layout p) (theta : ℚ) : List (Groups.Group p 2) :=
  [BootTransition.clock12Group L.base, BootTransition.clockVGroup L.base] ++
    (SampleOrdinary.program L theta).map (SampleOrdinary.compile L) ++ [group L]

theorem fixed_groups {p : ℕ} (L : Layout p) (theta : ℚ) : (groups L theta).length = 41 := by
  simp [groups, SampleOrdinary.fixed_groups]

/-- Independent correction values of the source macro, using the old PC and
old bit. The ten fixed clipping operations are finite source circuit depth. -/
noncomputable def corrections {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) : Fin 10 → ℝ := fun j =>
  let x := amplify 10 (v (reg L 7) - theta)
  if j = 5 then relu (v (pc L 0))
  else if j = 6 then gate 2 (x - v (value L)) (v (pc L 0)) / 2
  else if j = 7 then gate 2 ((x + 1) / 2 - v (bit L)) (v (pc L 0)) / 2
  else if j = 8 then relu (v (pc L 1) - v (bit L))
  else if j = 9 then relu (v (pc L 1) + v (bit L) - 1)
  else 0

noncomputable def step {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) : Vec p :=
  finish L v (corrections L theta v)

theorem compiled_step {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hh : v (reg L 0) = 1) (hv : Idle L v) :
    Groups.run (groups L theta) v = step L theta v := by
  have hi := hv 10 (by decide)
  rw [groups, Groups.run_append, Groups.run_append]
  simp only [Groups.run, BootTransition.clock12_eval, BootTransition.clockV_eval,
    clock12_idle L v hv, clockV_idle L v hv]
  conv_lhs => rw [← pack_self L v]
  rw [SampleOrdinary.compile_run, group_pack]
  obtain ⟨_, _, h5, h6, h7, h8, h9⟩ := SampleOrdinary.program_outputs L theta v (fun j => v (work L j)) hh hi
  funext i
  simp only [step, finish, h5, h6, h7, h8, h9]
  simp only [corrections, Fin.reduceEq, ite_false, ite_true]

end Coconut.SampleCommit
