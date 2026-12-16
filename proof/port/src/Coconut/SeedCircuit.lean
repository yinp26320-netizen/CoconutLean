import Coconut.SeedSource

/-! A seven-instruction finite source circuit is lowered through the existing
Circuit compiler. It tests the counter and prepares corrections without
changing persistent data; a later shared Fend performs all visible writes. -/
namespace Coconut.SeedCircuit

open SeedSlots FiniteCircuit

structure Instruction (p : ℕ) where
  target : Fin 7
  left : Fin p → ℚ
  right : Fin p → ℚ
  positive : ℚ
  negative : ℚ

def layer {p : ℕ} (L : Layout p) (g : Instruction p) : Circuit.Layer p 2 where
  writes := {work L g.target}
  linear := 0
  reluInput j := if j = 0 then g.left else g.right
  reluOutput _ := g.positive • basis 0 + g.negative • basis 1

def compile {p : ℕ} (L : Layout p) (g : Instruction p) := Circuit.compileLayer (layer L g)
noncomputable def eval {p : ℕ} (L : Layout p) (g : Instruction p) (v : Vec p) (w : Fin 7 → ℝ) : Fin 7 → ℝ :=
  Function.update w g.target ((g.positive : ℝ) * relu (dot g.left (pack L v w)) +
    (g.negative : ℝ) * relu (dot g.right (pack L v w)))

theorem compile_eval {p : ℕ} (L : Layout p) (g : Instruction p) (v : Vec p) (w : Fin 7 → ℝ) :
    Groups.eval (compile L g) (pack L v w) = pack L v (eval L g v w) := by
  rw [eval, ← pack_update, compile, Circuit.compileLayer_eval]
  funext i
  by_cases hi : i = work L g.target
  · subst i
    simp only [Circuit.evalLayer, layer, Finset.mem_singleton, Function.update_self]
    change dot 0 _ + dot (g.positive • basis 0 + g.negative • basis 1)
      (fun j : Fin 2 => relu (dot (if j = 0 then g.left else g.right) (pack L v w))) = _
    simp
  · simp [Circuit.evalLayer, layer, hi]

noncomputable def run {p : ℕ} (L : Layout p) : List (Instruction p) → Vec p → (Fin 7 → ℝ) → (Fin 7 → ℝ)
  | [], _, w => w
  | g :: gs, v, w => run L gs v (eval L g v w)

theorem compile_run {p : ℕ} (L : Layout p) (gs : List (Instruction p)) (v : Vec p) (w : Fin 7 → ℝ) :
    Groups.run (gs.map (compile L)) (pack L v w) = pack L v (run L gs v w) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, Groups.run, compile_eval, run, ih]

def inhibit {p : ℕ} (L : Layout p) (M N : ℚ) : Fin p → ℚ :=
  M • basis (ready L) + N • basis (reg L 10)
def clipped {p : ℕ} (L : Layout p) : Instruction p :=
  ⟨0, (18 : ℚ) • basis (counter L) - (4 / 5 : ℚ) • basis (reg L 0) - inhibit L 20 40,
    (18 : ℚ) • basis (counter L) - (9 / 5 : ℚ) • basis (reg L 0) - inhibit L 20 40, 1, -1⟩
def positive {p : ℕ} (L : Layout p) (j : Fin 7) (row : Fin p → ℚ) : Instruction p :=
  ⟨j, row - inhibit L 4 8, 0, 1, 0⟩
def chosen {p : ℕ} (L : Layout p) (j flag : Fin 7) (row : Fin p → ℚ) : Instruction p :=
  ⟨j, row + (10 : ℚ) • basis (work L flag) - (10 : ℚ) • basis (reg L 0) - inhibit L 32 64,
    -row + (10 : ℚ) • basis (work L flag) - (10 : ℚ) • basis (reg L 0) - inhibit L 32 64, 1 / 2, -1 / 2⟩

def program {p : ℕ} (L : Layout p) : List (Instruction p) :=
  [clipped L,
   positive L 1 (basis (work L 0) + basis (pc L 14) - basis (reg L 0)),
   positive L 2 (basis (pc L 14) - basis (work L 0)),
   positive L 3 (basis (pc L 13)),
   chosen L 4 3 (SeedCounter.rational (SeedCounter.rounds p 0) • basis (reg L 0) - basis (counter L)),
   chosen L 5 1 ((9 : ℚ) • basis (counter L) - basis (reg L 0)),
   chosen L 6 1 ((-1 / 2 : ℚ) • basis (seedprep L))]
def groups {p : ℕ} (L : Layout p) := (program L).map (compile L)

theorem fixed_groups {p : ℕ} (L : Layout p) : (groups L).length = 7 := by simp [groups, program]

noncomputable def values {p : ℕ} (L : Layout p) (v : Vec p) : Fin 7 → ℝ :=
  let s := v (counter L)
  let b := SeedCounter.nonempty s
  let go := relu (b + v (pc L 14) - 1)
  let stop := relu (v (pc L 14) - b)
  let init := relu (v (pc L 13))
  ![b, go, stop, init,
    gate 10 (SeedCounter.code (SeedCounter.rounds p 0) - s) init / 2,
    gate 10 (9 * s - 1) go / 2,
    gate 10 (-v (seedprep L) / 2) go / 2]

theorem clipped_eval {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 7 → ℝ)
    (hh : v (reg L 0) = 1) (hr : v (ready L) = 0) (hi : v (reg L 10) = 0) :
    eval L (clipped L) v w = Function.update w 0 (SeedCounter.nonempty (v (counter L))) := by
  unfold eval clipped
  simp [inhibit, hh, hr, hi, SeedCounter.nonempty, clip]
  ring_nf

theorem positive_eval {p : ℕ} (L : Layout p) (j : Fin 7) (row : Fin p → ℚ) (v : Vec p) (w : Fin 7 → ℝ)
    (hr : v (ready L) = 0) (hi : v (reg L 10) = 0) :
    eval L (positive L j row) v w = Function.update w j (relu (dot row (pack L v w))) := by
  simp [eval, positive, inhibit, hr, hi]

theorem chosen_eval {p : ℕ} (L : Layout p) (j f : Fin 7) (row : Fin p → ℚ) (v : Vec p) (w : Fin 7 → ℝ)
    (hh : v (reg L 0) = 1) (hr : v (ready L) = 0) (hi : v (reg L 10) = 0) :
    eval L (chosen L j f row) v w = Function.update w j (gate 10 (dot row (pack L v w)) (w f) / 2) := by
  simp [eval, chosen, inhibit, hh, hr, hi, gate]
  ring_nf

theorem program_values {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 7 → ℝ)
    (hh : v (reg L 0) = 1) (hr : v (ready L) = 0) (hi : v (reg L 10) = 0) :
    run L (program L) v w = values L v := by
  simp only [program, run]
  rw [clipped_eval L v w hh hr hi, positive_eval L _ _ v _ hr hi, positive_eval L _ _ v _ hr hi,
    positive_eval L _ _ v _ hr hi, chosen_eval L _ _ _ v _ hh hr hi,
    chosen_eval L _ _ _ v _ hh hr hi, chosen_eval L _ _ _ v _ hh hr hi]
  funext j
  fin_cases j <;> simp [values, hh, SeedCounter.rational_cast, div_eq_mul_inv, mul_comm]

noncomputable def calculated {p : ℕ} (L : Layout p) (v : Vec p) : Fin 7 → ℝ :=
  let h := v (reg L 0)
  let s := v (counter L)
  let r := v (ready L)
  let i := v (reg L 10)
  let b := relu (18 * s - (4 / 5) * h - (20 * r + 40 * i)) - relu (18 * s - (9 / 5) * h - (20 * r + 40 * i))
  let go := relu (b + v (pc L 14) - h - (4 * r + 8 * i))
  let stop := relu (v (pc L 14) - b - (4 * r + 8 * i))
  let init := relu (v (pc L 13) - (4 * r + 8 * i))
  let choose := fun x f => (relu (x + 10 * f - 10 * h - (32 * r + 64 * i)) - relu (-x + 10 * f - 10 * h - (32 * r + 64 * i))) / 2
  ![b, go, stop, init,
    choose ((SeedCounter.rational (SeedCounter.rounds p 0) : ℝ) * h - s) init,
    choose (9 * s - h) go,
    choose ((-1 / 2) * v (seedprep L)) go]

theorem program_calculated {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 7 → ℝ) :
    run L (program L) v w = calculated L v := by
  funext j
  fin_cases j <;> simp [program, run, eval, clipped, positive, chosen, inhibit, calculated] <;> ring_nf

theorem groups_calculated {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.run (groups L) v = pack L v (calculated L v) := by
  conv_lhs => rw [← pack_self L v]
  rw [groups, compile_run, program_calculated]

theorem calculated_values {p : ℕ} (L : Layout p) (v : Vec p)
    (hh : v (reg L 0) = 1) (hr : v (ready L) = 0) (hi : v (reg L 10) = 0) : calculated L v = values L v := by
  rw [← program_calculated L v (fun _ => 0), program_values L v _ hh hr hi]

theorem calculated_congr {p : ℕ} (L : Layout p) (v w : Vec p)
    (he : ∀ j : Fin p, j.val < width L → v j = w j) : calculated L v = calculated L w := by
  simp only [calculated]
  rw [he _ (reg_before L 0), he _ (reg_before L 10), he _ (counter_before L), he _ (seed_before L),
    he _ (ready_before L), he _ (pc_before L 13), he _ (pc_before L 14)]

theorem groups_before {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) (hi : i.val < start L) :
    Groups.run (groups L) v i = v i := by rw [groups_calculated, pack_before L v _ i hi]
theorem groups_work {p : ℕ} (L : Layout p) (v : Vec p) (j : Fin 7) :
    Groups.run (groups L) v (work L j) = calculated L v j := by rw [groups_calculated, pack_work]

end Coconut.SeedCircuit
