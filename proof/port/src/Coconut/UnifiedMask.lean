import Coconut.UnifiedSlots

/-! Fixed rational row budgets disable every BOOT/SAMPLE ordinary gate during
READY. Disabled groups overwrite their own work coordinate with zero, so
stale corrections cannot survive to the common commit. -/
namespace Coconut.UnifiedMask

open FiniteCircuit SampleSlots SampleOrdinary ReadySlots WaitClock
open scoped BigOperators

def budget {p : ℕ} (row : Fin p → ℚ) : ℚ := ∑ i, |row i|

theorem row_bound {p : ℕ} (row : Fin p → ℚ) (v : Vec p) (hv : Box v) : |dot row v| ≤ (budget row : ℝ) := by
  calc
    |dot row v| ≤ ∑ i, |(row i : ℝ) * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |(row i : ℝ)| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (abs_le.mpr (hv i)) (abs_nonneg (row i : ℝ))
    _ = (budget row : ℝ) := by simp [budget]

def masked {p : ℕ} (L : ReadySlots.Layout p) (g : Instruction p) : Instruction p :=
  { g with left := g.left - budget g.left • basis (ready L) - (2 * budget g.left) • basis (reg L.base 10)
           right := g.right - budget g.right • basis (ready L) - (2 * budget g.right) • basis (reg L.base 10) }
def compile {p : ℕ} (L : ReadySlots.Layout p) (g : Instruction p) := SampleOrdinary.compile L.base (masked L g)

theorem instruction_eval {p : ℕ} (L : SampleSlots.Layout p) (g : Instruction p) (v : Vec p) :
    Groups.eval (SampleOrdinary.compile L g) v = Function.update v (SampleSlots.work L g.target)
      ((g.positive : ℝ) * relu (dot g.left v) + (g.negative : ℝ) * relu (dot g.right v)) := by
  simpa only [SampleOrdinary.eval, ← SampleSlots.pack_update, SampleSlots.pack_self] using
    SampleOrdinary.compile_eval L g v (fun j => v (SampleSlots.work L j))

theorem compile_before {p : ℕ} (L : ReadySlots.Layout p) (g : Instruction p) (v : Vec p) (i : Fin p)
    (hi : i.val < width L) : Groups.eval (compile L g) v i = v i := by
  rw [compile, instruction_eval]
  exact Function.update_of_ne (SampleSlots.before_work L.base i hi g.target) _ _

theorem compile_off {p : ℕ} (L : ReadySlots.Layout p) (g : Instruction p) (v : Vec p)
    (hr : v (ready L) = 0) (hI : v (reg L.base 10) = 0) :
    Groups.eval (compile L g) v = Groups.eval (SampleOrdinary.compile L.base g) v := by
  rw [compile, instruction_eval, instruction_eval]
  simp [masked, hr, hI]

def Suppressed {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) : Prop :=
  (v (ready L) = 1 ∧ v (reg L.base 10) = 0) ∨ v (reg L.base 10) = 1

theorem budget_nonneg {p : ℕ} (row : Fin p → ℚ) : 0 ≤ budget row := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem ready_row_budget {p : ℕ} (L : ReadySlots.Layout p) (row : Fin p → ℚ) :
    budget (row - budget row • basis (ready L)) ≤ 2 * budget row := by
  calc
    budget (row - budget row • basis (ready L)) ≤ ∑ i, (|row i| + |budget row * basis (ready L) i|) := by
      apply Finset.sum_le_sum
      intro i _
      exact abs_sub _ _
    _ = budget row + budget row := by
      have hd : (∑ i, |budget row * basis (ready L) i|) = budget row := by
        rw [Finset.sum_eq_single (ready L)]
        · simp [basis, abs_of_nonneg (budget_nonneg row)]
        · intro i _ hi; simp [basis, Ne.symm hi]
        · simp
      rw [Finset.sum_add_distrib, hd]
      rfl
    _ = 2 * budget row := by ring

theorem suppressed_row {p : ℕ} (L : ReadySlots.Layout p) (row : Fin p → ℚ) (v : Vec p)
    (hv : Box v) (hs : Suppressed L v) :
    dot (row - budget row • basis (ready L) - (2 * budget row) • basis (reg L.base 10)) v ≤ 0 := by
  have hrow : dot row v ≤ (budget row : ℝ) := (le_abs_self _).trans (row_bound row v hv)
  have hp : (0 : ℝ) ≤ budget row := by exact_mod_cast budget_nonneg row
  simp only [dot_sub, dot_smul, dot_basis, Rat.cast_mul, Rat.cast_ofNat]
  rcases hs with ⟨hr, hI⟩ | hI
  · rw [hr, hI]; linarith
  · rw [hI]
    have hr := (hv (ready L)).1
    nlinarith

theorem compile_suppressed {p : ℕ} (L : ReadySlots.Layout p) (g : Instruction p) (v : Vec p)
    (hv : Box v) (hs : Suppressed L v) :
    Groups.eval (compile L g) v = Function.update v (SampleSlots.work L.base g.target) 0 := by
  rw [compile, instruction_eval]
  simp only [masked, relu_of_nonpos (suppressed_row L g.left v hv hs),
    relu_of_nonpos (suppressed_row L g.right v hv hs), mul_zero, add_zero]

theorem compile_mode {p : ℕ} (L : ReadySlots.Layout p) (g : Instruction p) (v : Vec p)
    (hs : Suppressed L v) : Suppressed L (Groups.eval (compile L g) v) := by
  simpa only [Suppressed, compile_before L g v (ready L) (control_before L _),
    compile_before L g v (reg L.base 10) (reg_before L.base 10)] using hs

theorem update_box {p : ℕ} (v : Vec p) (hv : Box v) (i : Fin p) : Box (Function.update v i 0) := by
  intro j
  by_cases he : j = i
  · subst j; simp
  · rw [Function.update_of_ne he]; exact hv j

theorem run_before {p : ℕ} (L : ReadySlots.Layout p) (xs : List (Instruction p)) (v : Vec p) (i : Fin p)
    (hi : i.val < width L) : Groups.run (xs.map (compile L)) v i = v i := by
  induction xs generalizing v with
  | nil => rfl
  | cons g xs ih => simp only [List.map_cons, Groups.run, ih, compile_before L g v i hi]

theorem run_off {p : ℕ} (L : ReadySlots.Layout p) (xs : List (Instruction p)) (v : Vec p)
    (hr : v (ready L) = 0) (hI : v (reg L.base 10) = 0) :
    Groups.run (xs.map (compile L)) v = Groups.run (xs.map (SampleOrdinary.compile L.base)) v := by
  induction xs generalizing v with
  | nil => rfl
  | cons g xs ih =>
    simp only [List.map_cons, Groups.run]
    rw [ih _ (by rw [compile_before L g v (ready L) (control_before L _)]; exact hr)
      (by rw [compile_before L g v (reg L.base 10) (reg_before L.base 10)]; exact hI), compile_off L g v hr hI]

theorem run_suppressed_box {p : ℕ} (L : ReadySlots.Layout p) (xs : List (Instruction p)) (v : Vec p)
    (hv : Box v) (hs : Suppressed L v) : Box (Groups.run (xs.map (compile L)) v) := by
  induction xs generalizing v with
  | nil => exact hv
  | cons g xs ih =>
    simp only [List.map_cons, Groups.run]
    apply ih
    · rw [compile_suppressed L g v hv hs]; exact update_box v hv _
    · exact compile_mode L g v hs

theorem run_suppressed_clean {p : ℕ} (L : ReadySlots.Layout p) (xs : List (Instruction p)) (v : Vec p)
    (hv : Box v) (hs : Suppressed L v) (hw : Clean L.base v) : Groups.run (xs.map (compile L)) v = v := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    simp only [List.map_cons, Groups.run]
    rw [compile_suppressed L g v hv hs, ← clean_work L.base v hw g.target, Function.update_eq_self, ih]

theorem run_suppressed_work {p : ℕ} (L : ReadySlots.Layout p) (xs : List (Instruction p)) (v : Vec p)
    (hv : Box v) (hs : Suppressed L v) (i : Fin 10) :
    Groups.run (xs.map (compile L)) v (SampleSlots.work L.base i) =
      if i ∈ xs.map Instruction.target then 0 else v (SampleSlots.work L.base i) := by
  induction xs generalizing v with
  | nil => simp [Groups.run]
  | cons g xs ih =>
    simp only [List.map_cons, Groups.run]
    have hb : Box (Groups.eval (compile L g) v) := by rw [compile_suppressed L g v hv hs]; exact update_box v hv _
    rw [ih _ hb (compile_mode L g v hs), compile_suppressed L g v hv hs]
    by_cases hi : i = g.target
    · subst i; simp
    · by_cases hm : i ∈ xs.map Instruction.target <;> simp [hi, hm, Function.update_of_ne, SampleSlots.work_inj]

def instructions {p : ℕ} (L : ReadySlots.Layout p) (theta : ℚ) : List (Instruction p) :=
  SampleOrdinary.program L.base theta ++ [BootSampleCommit.flag L.base]
def groups {p : ℕ} (L : ReadySlots.Layout p) (theta : ℚ) := (instructions L theta).map (compile L)

theorem fixed_groups {p : ℕ} (L : ReadySlots.Layout p) (theta : ℚ) : (groups L theta).length = 39 := by
  simp [groups, instructions, SampleOrdinary.fixed_groups]

theorem all_targets {p : ℕ} (L : ReadySlots.Layout p) (theta : ℚ) (j : Fin 10) :
    j ∈ (instructions L theta).map Instruction.target := by
  fin_cases j <;> simp [instructions, SampleOrdinary.program, SampleOrdinary.clipProgram, SampleOrdinary.clipGroup,
    SampleOrdinary.active, SampleOrdinary.start, SampleOrdinary.upper, SampleOrdinary.lower, SampleOrdinary.join,
    SampleOrdinary.form, SampleOrdinary.loadFlag, SampleOrdinary.valueDelta, SampleOrdinary.bitDelta,
    SampleOrdinary.sampleZero, SampleOrdinary.sampleOne, BootSampleCommit.flag,
    SampleOrdinary.lin, SampleOrdinary.pos, SampleOrdinary.choose]

theorem groups_suppressed_work {p : ℕ} (L : ReadySlots.Layout p) (theta : ℚ) (v : Vec p)
    (hv : Box v) (hs : Suppressed L v) (i : Fin 10) :
    Groups.run (groups L theta) v (SampleSlots.work L.base i) = 0 := by
  rw [groups, run_suppressed_work L _ v hv hs, if_pos (all_targets L theta i)]

end Coconut.UnifiedMask
