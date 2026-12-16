import Coconut.SampleSlots

/-! Actual rational ordinary groups. Their targets are compiler coordinates;
all persistent rows remain identity until the separate final commit. -/
namespace Coconut.SampleOrdinary

open FiniteCircuit SampleSlots SignedAmplify

structure Instruction (p : ℕ) where
  target : Fin 10
  left : Fin p → ℚ
  right : Fin p → ℚ
  positive : ℚ
  negative : ℚ

def compile {p : ℕ} (L : Layout p) (g : Instruction p) : Groups.Group p 2 where
  A i := if i = work L g.target then 0 else basis i
  C j := if j = 0 then g.left else g.right
  D i := if i = work L g.target then g.positive • basis 0 + g.negative • basis 1 else 0

noncomputable def eval {p : ℕ} (L : Layout p) (g : Instruction p) (v : Vec p) (w : Fin 10 → ℝ) : Fin 10 → ℝ :=
  Function.update w g.target ((g.positive : ℝ) * relu (dot g.left (pack L v w)) +
    (g.negative : ℝ) * relu (dot g.right (pack L v w)))

theorem compile_eval {p : ℕ} (L : Layout p) (g : Instruction p) (v : Vec p) (w : Fin 10 → ℝ) :
    Groups.eval (compile L g) (pack L v w) = pack L v (eval L g v w) := by
  rw [eval, ← pack_update]
  funext i
  change dot ((compile L g).A i) (pack L v w) + dot ((compile L g).D i)
    (fun j => relu (dot ((compile L g).C j) (pack L v w))) = _
  by_cases hi : i = work L g.target
  · subst i
    simp [compile]
  · simp [compile, hi]

noncomputable def run {p : ℕ} (L : Layout p) : List (Instruction p) → Vec p → (Fin 10 → ℝ) → (Fin 10 → ℝ)
  | [], _, w => w
  | g :: gs, v, w => run L gs v (eval L g v w)

theorem compile_run {p : ℕ} (L : Layout p) (gs : List (Instruction p)) (v : Vec p) (w : Fin 10 → ℝ) :
    Groups.run (gs.map (compile L)) (pack L v w) = pack L v (run L gs v w) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, Groups.run, compile_eval, run, ih]

theorem run_append {p : ℕ} (L : Layout p) (xs ys : List (Instruction p)) (v : Vec p) (w : Fin 10 → ℝ) :
    run L (xs ++ ys) v w = run L ys v (run L xs v w) := by
  induction xs generalizing w with
  | nil => rfl
  | cons g gs ih => exact ih (eval L g v w)

def lin {p : ℕ} (L : Layout p) (j : Fin 10) (row : Fin p → ℚ) (M : ℚ) : Instruction p :=
  ⟨j, row - M • basis (reg L 10), -row - M • basis (reg L 10), 1, -1⟩
def pos {p : ℕ} (L : Layout p) (j : Fin 10) (row : Fin p → ℚ) (M scale : ℚ) : Instruction p :=
  ⟨j, row - M • basis (reg L 10), 0, scale, 0⟩
def choose {p : ℕ} (L : Layout p) (j : Fin 10) (row : Fin p → ℚ) : Instruction p :=
  ⟨j, row + (2 : ℚ) • basis (pc L 0) - (2 : ℚ) • basis (reg L 0) - (6 : ℚ) • basis (reg L 10),
    -row + (2 : ℚ) • basis (pc L 0) - (2 : ℚ) • basis (reg L 0) - (6 : ℚ) • basis (reg L 10), 1 / 2, -1 / 2⟩

def active {p : ℕ} (L : Layout p) := pos L 0 (basis (reg L 0)) 1 1
def start {p : ℕ} (L : Layout p) (theta : ℚ) := lin L 1 (basis (reg L 7) - theta • basis (reg L 0)) 2
def upper {p : ℕ} (L : Layout p) := pos L 2 ((2 : ℚ) • basis (work L 1) + basis (reg L 0)) 4 (1 / 4)
def lower {p : ℕ} (L : Layout p) := pos L 3 ((2 : ℚ) • basis (work L 1) - basis (reg L 0)) 4 (1 / 4)
def join {p : ℕ} (L : Layout p) := lin L 1 ((4 : ℚ) • basis (work L 2) - (4 : ℚ) • basis (work L 3) - basis (work L 0)) 9
def form {p : ℕ} (L : Layout p) := lin L 4 ((1 / 2 : ℚ) • (basis (work L 1) + basis (work L 0))) 1
def loadFlag {p : ℕ} (L : Layout p) := pos L 5 (basis (pc L 0)) 1 1
def valueDelta {p : ℕ} (L : Layout p) := choose L 6 (basis (work L 1) - basis (value L))
def bitDelta {p : ℕ} (L : Layout p) := choose L 7 (basis (work L 4) - basis (bit L))
def sampleZero {p : ℕ} (L : Layout p) := pos L 8 (basis (pc L 1) - basis (bit L)) 2 1
def sampleOne {p : ℕ} (L : Layout p) := pos L 9 (basis (pc L 1) + basis (bit L) - basis (reg L 0)) 3 1

def clipGroup {p : ℕ} (L : Layout p) : List (Instruction p) := [upper L, lower L, join L]
def clipProgram {p : ℕ} (L : Layout p) : ℕ → List (Instruction p)
  | 0 => []
  | k + 1 => clipProgram L k ++ clipGroup L
def program {p : ℕ} (L : Layout p) (theta : ℚ) : List (Instruction p) :=
  [active L, start L theta] ++ clipProgram L 10 ++
    [form L, loadFlag L, valueDelta L, bitDelta L, sampleZero L, sampleOne L]

theorem fixed_groups {p : ℕ} (L : Layout p) (theta : ℚ) : (program L theta).length = 38 := by
  have h (k : ℕ) : (clipProgram L k).length = 3 * k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [clipProgram, clipGroup, ih]; omega
  simp [program, h]

theorem lin_eval {p : ℕ} (L : Layout p) (j : Fin 10) (row : Fin p → ℚ) (M : ℚ)
    (v : Vec p) (w : Fin 10 → ℝ) (hi : v (reg L 10) = 0) :
    eval L (lin L j row M) v w = Function.update w j (dot row (pack L v w)) := by
  simp only [eval, lin, dot_sub, dot_smul, dot_neg, dot_basis, pack_reg, hi, mul_zero, sub_zero,
    Rat.cast_one, Rat.cast_neg, one_mul, neg_mul]
  rw [← sub_eq_add_neg, relu_sub_neg]

theorem pos_eval {p : ℕ} (L : Layout p) (j : Fin 10) (row : Fin p → ℚ) (M s : ℚ)
    (v : Vec p) (w : Fin 10 → ℝ) (hi : v (reg L 10) = 0) :
    eval L (pos L j row M s) v w = Function.update w j ((s : ℝ) * relu (dot row (pack L v w))) := by
  simp [eval, pos, hi]

theorem active_eval {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ)
    (hh : v (reg L 0) = 1) (hi : v (reg L 10) = 0) :
    eval L (active L) v w = Function.update w 0 1 := by
  rw [active, pos_eval L _ _ _ _ v w hi]
  norm_num [hh, relu]

theorem start_eval {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (w : Fin 10 → ℝ)
    (hh : v (reg L 0) = 1) (hi : v (reg L 10) = 0) :
    eval L (start L theta) v w = Function.update w 1 (v (reg L 7) - theta) := by
  rw [start, lin_eval L _ _ _ v w hi]
  simp [hh]

noncomputable def clipWork (w : Fin 10 → ℝ) : Fin 10 → ℝ :=
  Function.update (Function.update (Function.update w 2 (relu (2 * w 1 + 1) / 4))
    3 (relu (2 * w 1 - 1) / 4)) 1 (clamp (2 * w 1))

theorem clip_eval {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ)
    (hh : v (reg L 0) = 1) (hi : v (reg L 10) = 0) (hw : w 0 = 1) :
    run L (clipGroup L) v w = clipWork w := by
  simp only [clipGroup, run]
  rw [upper, pos_eval L _ _ _ _ _ _ hi, lower, pos_eval L _ _ _ _ _ _ hi,
    join, lin_eval L _ _ _ _ _ hi]
  funext j
  fin_cases j <;> simp [clipWork, hh, hw, clamp_relu] <;> ring

@[simp] theorem clipWork_active (w : Fin 10 → ℝ) : clipWork w 0 = w 0 := by simp [clipWork]
@[simp] theorem clipWork_value (w : Fin 10 → ℝ) : clipWork w 1 = clamp (2 * w 1) := by simp [clipWork]

noncomputable def clipped : ℕ → (Fin 10 → ℝ) → (Fin 10 → ℝ)
  | 0, w => w
  | k + 1, w => clipWork (clipped k w)

theorem clipped_active (k : ℕ) (w : Fin 10 → ℝ) : clipped k w 0 = w 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [clipped, clipWork_active, ih]

theorem clipped_value (k : ℕ) (w : Fin 10 → ℝ) : clipped k w 1 = amplify k (w 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [clipped, clipWork_value, ih, amplify]

theorem clips_eval {p : ℕ} (L : Layout p) (k : ℕ) (v : Vec p) (w : Fin 10 → ℝ)
    (hh : v (reg L 0) = 1) (hi : v (reg L 10) = 0) (hw : w 0 = 1) :
    run L (clipProgram L k) v w = clipped k w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [clipProgram, run_append, ih, clip_eval L v _ hh hi (by rw [clipped_active, hw])]; rfl

theorem choose_eval {p : ℕ} (L : Layout p) (j : Fin 10) (row : Fin p → ℚ)
    (v : Vec p) (w : Fin 10 → ℝ) (hh : v (reg L 0) = 1) (hi : v (reg L 10) = 0) :
    eval L (choose L j row) v w =
      Function.update w j (gate 2 (dot row (pack L v w)) (v (pc L 0)) / 2) := by
  unfold eval choose
  simp [hh, hi, gate]
  ring_nf

noncomputable def initialWork {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (w : Fin 10 → ℝ) : Fin 10 → ℝ :=
  Function.update (Function.update w 0 1) 1 (v (reg L 7) - theta)

noncomputable def finishWork {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ) : Fin 10 → ℝ :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update w
    4 ((w 1 + 1) / 2)) 5 (relu (v (pc L 0))))
    6 (gate 2 (w 1 - v (value L)) (v (pc L 0)) / 2))
    7 (gate 2 ((w 1 + 1) / 2 - v (bit L)) (v (pc L 0)) / 2))
    8 (relu (v (pc L 1) - v (bit L))))
    9 (relu (v (pc L 1) + v (bit L) - 1))

theorem finish_eval {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 10 → ℝ)
    (hh : v (reg L 0) = 1) (hi : v (reg L 10) = 0) (hw : w 0 = 1) :
    run L [form L, loadFlag L, valueDelta L, bitDelta L, sampleZero L, sampleOne L] v w = finishWork L v w := by
  simp only [run]
  rw [form, lin_eval L _ _ _ _ _ hi, loadFlag, pos_eval L _ _ _ _ _ _ hi,
    valueDelta, choose_eval L _ _ _ _ hh hi, bitDelta, choose_eval L _ _ _ _ hh hi,
    sampleZero, pos_eval L _ _ _ _ _ _ hi, sampleOne, pos_eval L _ _ _ _ _ _ hi]
  funext j
  fin_cases j <;> simp [finishWork, hh, hw, div_eq_mul_inv, mul_add, mul_comm]

theorem program_eval {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (w : Fin 10 → ℝ)
    (hh : v (reg L 0) = 1) (hi : v (reg L 10) = 0) :
    run L (program L theta) v w = finishWork L v (clipped 10 (initialWork L theta v w)) := by
  rw [program, run_append, run_append]
  simp only [run, active_eval L v w hh hi, start_eval L theta v _ hh hi]
  change run L [form L, loadFlag L, valueDelta L, bitDelta L, sampleZero L, sampleOne L]
    v (run L (clipProgram L 10) v (initialWork L theta v w)) = _
  rw [clips_eval L 10 v _ hh hi (by simp [initialWork]),
    finish_eval L v _ hh hi (by rw [clipped_active]; simp [initialWork])]

theorem program_outputs {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (w : Fin 10 → ℝ)
    (hh : v (reg L 0) = 1) (hi : v (reg L 10) = 0) :
    let out := run L (program L theta) v w
    let x := amplify 10 (v (reg L 7) - theta)
    out 1 = x ∧ out 4 = (x + 1) / 2 ∧ out 5 = relu (v (pc L 0)) ∧
    out 6 = gate 2 (x - v (value L)) (v (pc L 0)) / 2 ∧
    out 7 = gate 2 ((x + 1) / 2 - v (bit L)) (v (pc L 0)) / 2 ∧
    out 8 = relu (v (pc L 1) - v (bit L)) ∧
    out 9 = relu (v (pc L 1) + v (bit L) - 1) := by
  simp [program_eval L theta v w hh hi, finishWork, clipped_value, initialWork]

/-- Every prefix preserves all persistent coordinates, including the old bit
and PC. New SAMPLE state is visible only after the separate commit. -/
theorem prefix_keeps {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (k : ℕ) (i : Fin p)
    (hi : i.val < NoPELayout.workStart L.base) :
    Groups.run (((program L theta).take k).map (compile L)) v i = v i := by
  conv_lhs => rw [← pack_self L v]
  rw [compile_run, pack_before L _ _ i hi]

end Coconut.SampleOrdinary
