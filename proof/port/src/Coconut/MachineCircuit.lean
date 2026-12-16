import Coconut.FiniteCircuit
import Coconut.Machine
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FinCases

/-! Direct four-stage construction from a finite double-stack transition table.
Constants are carried by h=1. All index equivalences are explicit and computable. -/
namespace Coconut.MachineCircuit

-- Nested sum/product DecidableEq synthesis counts both argument positions in Lean 4.33.
set_option synthInstance.maxSize 1024

open scoped BigOperators
open FiniteCircuit

abbrev Data (q : ℕ) := Fin q ⊕ Fin 2
abbrev Threshold (m : ℕ) := Fin 2 × Fin (m + 2)
abbrev Cells (q m : ℕ) := Fin 3 × Machine.Branch q m
abbrev Reg (q m : ℕ) := Fin 1 ⊕ (Data q ⊕ (Threshold m ⊕ (Cells q m ⊕ Data q)))
abbrev GateWire (q m : ℕ) := Fin 2 × (Machine.Branch q m × Fin 2)
abbrev Wire (q m : ℕ) := (Threshold m × Fin 2) ⊕ (Machine.Branch q m ⊕ GateWire q m)
abbrev branches (q m : ℕ) := q * ((m + 1) * (m + 1))
abbrev width (q m : ℕ) := 1 + ((q + 2) + (2 * (m + 2) + (3 * branches q m + (q + 2))))
abbrev hidden (q m : ℕ) := (2 * (m + 2)) * 2 + (branches q m + 2 * (branches q m * 2))

def branchIndex (q m : ℕ) : Machine.Branch q m ≃ Fin (branches q m) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def regIndex (q m : ℕ) : Reg q m ≃ Fin (width q m) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finSumFinEquiv
    ((Equiv.sumCongr finProdFinEquiv
      ((Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) (branchIndex q m)).trans finProdFinEquiv)
        finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

def wireIndex (q m : ℕ) : Wire q m ≃ Fin (hidden q m) :=
  (Equiv.sumCongr ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)
    ((Equiv.sumCongr (branchIndex q m)
      ((Equiv.prodCongr (Equiv.refl _)
        ((Equiv.prodCongr (branchIndex q m) (Equiv.refl _)).trans finProdFinEquiv)).trans finProdFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

def carrier {q m : ℕ} : Reg q m := .inl 0
def old {q m : ℕ} (d : Data q) : Reg q m := .inr (.inl d)
def thresholdSlot {q m : ℕ} (t : Threshold m) : Reg q m := .inr (.inr (.inl t))
def cell {q m : ℕ} (c : Cells q m) : Reg q m := .inr (.inr (.inr (.inl c)))
def next {q m : ℕ} (d : Data q) : Reg q m := .inr (.inr (.inr (.inr d)))

def data {q : ℕ} (x : Machine.Encoded q) : Data q → ℝ :=
  Sum.elim x.control (fun s => if s = 0 then x.left else x.right)

def frame {q m : ℕ} (x : Machine.Encoded q) (T : Threshold m → ℝ)
    (F : Cells q m → ℝ) (N : Data q → ℝ) : Reg q m → ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim (data x) (Sum.elim T (Sum.elim F N)))

def pack {q m : ℕ} (x : Machine.Encoded q) : Vec (width q m) :=
  FiniteCircuit.encode (regIndex q m) (frame x 0 0 0)

@[simp] theorem frame_carrier {q m : ℕ} (x : Machine.Encoded q)
    (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) :
    frame x T F N carrier = 1 := rfl
@[simp] theorem frame_old {q m : ℕ} (x : Machine.Encoded q)
    (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) (d : Data q) :
    frame x T F N (old d) = data x d := rfl
@[simp] theorem frame_threshold {q m : ℕ} (x : Machine.Encoded q)
    (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) (t : Threshold m) :
    frame x T F N (thresholdSlot t) = T t := rfl
@[simp] theorem frame_cell {q m : ℕ} (x : Machine.Encoded q)
    (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) (f : Cells q m) :
    frame x T F N (cell f) = F f := rfl

def qbase (m : ℕ) : ℚ := 2 * m + 2
def qcap (m : ℕ) : ℚ := m / (qbase m - 1)
def qdigit {m : ℕ} (d : Fin m) : ℚ := d.val + 1

@[simp] theorem qbase_cast (m : ℕ) : (qbase m : ℝ) = Stack.base m := by simp [qbase, Stack.base]
@[simp] theorem qcap_cast (m : ℕ) : (qcap m : ℝ) = Stack.cap m := by simp [qcap, Stack.cap]
@[simp] theorem qdigit_cast {m : ℕ} (d : Fin m) : (qdigit d : ℝ) = Stack.digit d := by
  simp [qdigit, Stack.digit]

def thresholdRow {q m : ℕ} (t : Threshold m) : Reg q m → ℚ :=
  (1 / (1 - qcap m)) •
    ((qbase m) • basis (old (.inr t.1)) - ((t.2.val : ℚ) - 1 + qcap m) • basis carrier)

noncomputable def thresholds {q m : ℕ} (x : Machine.Encoded q) : Threshold m → ℝ :=
  fun t => Stack.threshold m t.2.val (data x (.inr t.1))

theorem thresholdRow_eval {q m : ℕ} (x : Machine.Encoded q) (T : Threshold m → ℝ)
    (F : Cells q m → ℝ) (N : Data q → ℝ) (t : Threshold m) :
    dot (thresholdRow t) (frame x T F N) =
      (Stack.base m * data x (.inr t.1) - ((t.2.val : ℝ) - 1 + Stack.cap m)) / (1 - Stack.cap m) := by
  simp [thresholdRow, div_eq_mul_inv, mul_comm]

def detectorRow {q m : ℕ} (s : Fin 2) (u : Fin (m + 1)) : Reg q m → ℚ :=
  if u.val = 0 then basis carrier - basis (thresholdSlot (s, ⟨1, by omega⟩))
  else basis (thresholdSlot (s, u.castSucc)) - basis (thresholdSlot (s, u.succ))

theorem detectorRow_eval {q m : ℕ} (x : Machine.Encoded q) (F : Cells q m → ℝ)
    (N : Data q → ℝ) (s : Fin 2) (u : Fin (m + 1)) :
    dot (detectorRow s u) (frame x (thresholds x) F N) =
      Stack.detector m u.val (data x (.inr s)) := by
  by_cases hu : u.val = 0 <;> simp [detectorRow, hu, thresholds, Stack.detector]

def target {q m : ℕ} (M : Machine.Program q m) (b : Machine.Branch q m) : Fin q :=
  match M.table b.1 (Machine.readTag M.blank b.2.2) with | none => b.1 | some r => r.next

def controlCoeff {q m : ℕ} (M : Machine.Program q m) (b : Machine.Branch q m) (i : Fin q) : ℚ :=
  if i = target M b then 1 else 0

theorem controlCoeff_eval {q m : ℕ} (M : Machine.Program q m) (b : Machine.Branch q m)
    (x : Machine.Encoded q) (i : Fin q) :
    (controlCoeff M b i : ℝ) = (Machine.candidate M x b).control i := by
  unfold controlCoeff target Machine.candidate
  cases ht : M.table b.1 (Machine.readTag M.blank b.2.2) with
  | none => simp [Machine.oneHot, apply_ite]
  | some r => cases hd : r.direction <;> simp [hd, Machine.oneHot, apply_ite]

def pushRow {q m : ℕ} (d : Fin m) (a : Reg q m → ℚ) : Reg q m → ℚ :=
  (1 / qbase m) • ((qdigit d) • basis carrier + a)

def candidateRows {q m : ℕ} (M : Machine.Program q m) (b : Machine.Branch q m) :
    (Reg q m → ℚ) × (Reg q m → ℚ) :=
  let l := basis (old (.inr 0)); let r := basis (old (.inr 1))
  match M.table b.1 (Machine.readTag M.blank b.2.2) with
  | none => (l, r)
  | some instr =>
    let pl := (qbase m) • l - (b.2.1.val : ℚ) • basis carrier
    let pr := (qbase m) • r - (b.2.2.val : ℚ) • basis carrier
    match instr.direction with
    | .right => (pushRow instr.write l, pr)
    | .left => (pl, pushRow (Machine.readTag M.blank b.2.1) (pushRow instr.write pr))
    | .stay => (l, pushRow instr.write pr)

theorem candidateRows_eval {q m : ℕ} (M : Machine.Program q m) (b : Machine.Branch q m)
    (x : Machine.Encoded q) (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) :
    dot (candidateRows M b).1 (frame x T F N) = (Machine.candidate M x b).left ∧
    dot (candidateRows M b).2 (frame x T F N) = (Machine.candidate M x b).right := by
  unfold candidateRows Machine.candidate
  cases ht : M.table b.1 (Machine.readTag M.blank b.2.2) with
  | none => simp [data]
  | some r =>
    cases hd : r.direction <;> simp [hd, pushRow, data, div_eq_mul_inv, mul_comm] <;> ring

@[simp] theorem candidateRows_left {q m : ℕ} (M : Machine.Program q m) (b : Machine.Branch q m)
    (x : Machine.Encoded q) (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) :
    dot (candidateRows M b).1 (frame x T F N) = (Machine.candidate M x b).left :=
  (candidateRows_eval M b x T F N).1

@[simp] theorem candidateRows_right {q m : ℕ} (M : Machine.Program q m) (b : Machine.Branch q m)
    (x : Machine.Encoded q) (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) :
    dot (candidateRows M b).2 (frame x T F N) = (Machine.candidate M x b).right :=
  (candidateRows_eval M b x T F N).2

def thresholdLayer (q m : ℕ) : Layer (Reg q m) (Wire q m) where
  writes := Finset.univ.filter (fun i => (match i with | .inr (.inr (.inl _)) => true | _ => false) = true)
  linear := 0
  reluInput w := match w with
    | .inl (t, a) => thresholdRow t - (a.val : ℚ) • basis carrier
    | _ => 0
  reluOutput i := match i with
    | .inr (.inr (.inl t)) => basis (.inl (t, 0)) - basis (.inl (t, 1))
    | _ => 0

theorem thresholdLayer_eval {q m : ℕ} (x : Machine.Encoded q) (T : Threshold m → ℝ)
    (F : Cells q m → ℝ) (N : Data q → ℝ) :
    evalLayer (thresholdLayer q m) (frame x T F N) = frame x (thresholds x) F N := by
  funext i
  rcases i with h | (d | (t | (f | n)))
  · simp [evalLayer, thresholdLayer, frame]
  · simp [evalLayer, thresholdLayer, frame]
  · change evalLayer _ _ (thresholdSlot t) = thresholds x t
    simp [evalLayer, thresholdLayer, thresholds, Stack.threshold, clip, thresholdRow_eval, thresholdSlot]
  · simp [evalLayer, thresholdLayer, frame]
  · simp [evalLayer, thresholdLayer, frame]

def flagRow {q m : ℕ} (b : Machine.Branch q m) : Reg q m → ℚ :=
  basis (old (.inl b.1)) + detectorRow 0 b.2.1 + detectorRow 1 b.2.2 - (2 : ℚ) • basis carrier

theorem flagRow_eval {q m : ℕ} (x : Machine.Encoded q) (F : Cells q m → ℝ)
    (N : Data q → ℝ) (b : Machine.Branch q m) :
    relu (dot (flagRow b) (frame x (thresholds x) F N)) = Machine.flag x b := by
  simp [flagRow, detectorRow_eval, Machine.flag, data]

def flagLayer (q m : ℕ) : Layer (Reg q m) (Wire q m) where
  writes := Finset.univ.filter (fun i => (match i with | .inr (.inr (.inr (.inl c))) => decide (c.1 = 0) | _ => false) = true)
  linear := 0
  reluInput w := match w with | .inr (.inl b) => flagRow b | _ => 0
  reluOutput i := match i with
    | .inr (.inr (.inr (.inl c))) => basis (.inr (.inl c.2))
    | _ => 0

noncomputable def withFlags {q m : ℕ} (x : Machine.Encoded q) (F : Cells q m → ℝ) : Cells q m → ℝ :=
  fun c => if c.1 = 0 then Machine.flag x c.2 else F c

theorem flagLayer_eval {q m : ℕ} (x : Machine.Encoded q) (F : Cells q m → ℝ)
    (N : Data q → ℝ) :
    evalLayer (flagLayer q m) (frame x (thresholds x) F N) =
      frame x (thresholds x) (withFlags x F) N := by
  funext i
  rcases i with h | (d | (t | (f | n)))
  · simp [evalLayer, flagLayer, frame]
  · simp [evalLayer, flagLayer, frame]
  · simp [evalLayer, flagLayer, frame]
  · change evalLayer _ _ (cell f) = withFlags x F f
    by_cases hf : f.1 = 0 <;> simp [evalLayer, flagLayer, withFlags, hf, flagRow_eval, cell]
    rfl
  · simp [evalLayer, flagLayer, frame]

def gateRow {q m : ℕ} (M : Machine.Program q m) (w : GateWire q m) : Reg q m → ℚ :=
  (if w.2.2 = 0 then (1 : ℚ) else -1) •
    (if w.1 = 0 then (candidateRows M w.2.1).1 else (candidateRows M w.2.1).2) +
    (Machine.radius m) • (basis (cell (0, w.2.1)) - basis carrier)

def gateLayer {q m : ℕ} (M : Machine.Program q m) : Layer (Reg q m) (Wire q m) where
  writes := Finset.univ.filter (fun i => (match i with | .inr (.inr (.inr (.inl c))) => decide (c.1 ≠ 0) | _ => false) = true)
  linear := 0
  reluInput w := match w with | .inr (.inr w) => gateRow M w | _ => 0
  reluOutput i := match i with
    | .inr (.inr (.inr (.inl c))) =>
      let s : Fin 2 := if c.1 = 1 then 0 else 1
      basis (.inr (.inr (s, c.2, 0))) - basis (.inr (.inr (s, c.2, 1)))
    | _ => 0

noncomputable def cells {q m : ℕ} (M : Machine.Program q m) (x : Machine.Encoded q) : Cells q m → ℝ :=
  fun c => if c.1 = 0 then Machine.flag x c.2 else if c.1 = 1 then
    gate (Machine.radius m) (Machine.candidate M x c.2).left (Machine.flag x c.2)
  else gate (Machine.radius m) (Machine.candidate M x c.2).right (Machine.flag x c.2)

theorem gateLayer_eval {q m : ℕ} (M : Machine.Program q m) (x : Machine.Encoded q)
    (F : Cells q m → ℝ) (N : Data q → ℝ) :
    evalLayer (gateLayer M) (frame x (thresholds x) (withFlags x F) N) =
      frame x (thresholds x) (cells M x) N := by
  funext i
  rcases i with h | (d | (t | (f | n)))
  · simp [evalLayer, gateLayer, frame]
  · simp [evalLayer, gateLayer, frame]
  · simp [evalLayer, gateLayer, frame]
  · rcases f with ⟨k, b⟩
    change evalLayer _ _ (cell (k, b)) = cells M x (k, b)
    fin_cases k <;>
      simp [evalLayer, gateLayer, gateRow, cells, gate, cell]
    all_goals simp [frame, withFlags]
  · simp [evalLayer, gateLayer, frame]

def outputRow {q m : ℕ} (M : Machine.Program q m) : Data q → Reg q m → ℚ
  | .inl a => ∑ b : Machine.Branch q m, (controlCoeff M b a) • basis (cell (0, b))
  | .inr s => ∑ b : Machine.Branch q m, basis (cell ((if s = 0 then 1 else 2), b))

def outputLayer {q m : ℕ} (M : Machine.Program q m) : Layer (Reg q m) (Wire q m) where
  writes := Finset.univ.filter (fun i => (match i with | .inr (.inr (.inr (.inr _))) => true | _ => false) = true)
  linear i := match i with | .inr (.inr (.inr (.inr d))) => outputRow M d | _ => 0
  reluInput := 0
  reluOutput := 0

theorem outputLayer_eval {q m : ℕ} (M : Machine.Program q m) (x : Machine.Encoded q)
    (N : Data q → ℝ) :
    evalLayer (outputLayer M) (frame x (thresholds x) (cells M x) N) =
      frame x (thresholds x) (cells M x) (data (Machine.sourceStep M x)) := by
  funext i
  rcases i with h | (d | (t | (f | n)))
  · simp [evalLayer, outputLayer, frame]
  · simp [evalLayer, outputLayer, frame]
  · simp [evalLayer, outputLayer, frame]
  · simp [evalLayer, outputLayer, frame]
  · rcases n with a | s
    · change evalLayer _ _ (next (.inl a)) = (Machine.sourceStep M x).control a
      simp [evalLayer, outputLayer, outputRow, cells, Machine.sourceStep, next,
        controlCoeff_eval M _ x, mul_comm]
    · change evalLayer _ _ (next (.inr s)) = data (Machine.sourceStep M x) (.inr s)
      fin_cases s <;> simp [evalLayer, outputLayer, outputRow, cells, data, Machine.sourceStep, next]

def layers {q m : ℕ} (M : Machine.Program q m) : List (Layer (Reg q m) (Wire q m)) :=
  [thresholdLayer q m, flagLayer q m, gateLayer M, outputLayer M]

def commit {q m : ℕ} : Reg q m → Option (Reg q m)
  | .inl h => some (.inl h)
  | .inr (.inl d) => some (next d)
  | _ => none

/-- The actual generated rational source program. No correctness argument is an input. -/
def machineProgram {q m : ℕ} (M : Machine.Program q m) : Circuit.Program (width q m) (hidden q m) where
  layers := (layers M).map (lower (regIndex q m) (wireIndex q m))
  commit := lowerCommit (regIndex q m) commit

theorem layers_eval {q m : ℕ} (M : Machine.Program q m) (x : Machine.Encoded q)
    (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) :
    run (layers M) (frame x T F N) =
      frame x (thresholds x) (cells M x) (data (Machine.sourceStep M x)) := by
  simp only [layers, run]
  rw [thresholdLayer_eval, flagLayer_eval, gateLayer_eval, outputLayer_eval]

theorem commit_frame {q m : ℕ} (x y : Machine.Encoded q) (T : Threshold m → ℝ)
    (F : Cells q m → ℝ) :
    (fun i => match commit i with | none => 0 | some j => frame x T F (data y) j) =
      frame y (0 : Threshold m → ℝ) 0 0 := by
  funext i
  rcases i with h | (d | (t | (f | n))) <;> rfl

/-- Scratch inputs may be arbitrary: every read scratch slot is generated before
use, and the final commit clears all of them. The carrier is exactly one. -/
theorem machineProgram_clean {q m : ℕ} (M : Machine.Program q m) (x : Machine.Encoded q)
    (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) :
    Circuit.eval (machineProgram M) (FiniteCircuit.encode (regIndex q m) (frame x T F N)) =
      pack (Machine.sourceStep M x) := by
  simp only [Circuit.eval, machineProgram, lower_run, layers_eval, lower_commit, pack]
  apply congrArg (FiniteCircuit.encode (regIndex q m))
  funext i
  rcases i with h | (d | (t | (f | n))) <;> rfl

theorem machineProgram_source {q m : ℕ} (M : Machine.Program q m) (x : Machine.Encoded q) :
    Circuit.eval (machineProgram M) (pack (m := m) x) = pack (Machine.sourceStep M x) :=
  machineProgram_clean M x 0 0 0

theorem machineProgram_correct {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m) :
    Circuit.eval (machineProgram M) (pack (Machine.encodeConfig c)) =
      pack (Machine.encodeConfig (Machine.step M c)) := by
  rw [machineProgram_source, Machine.sourceStep_encode]

theorem machineProgram_halt {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (h : M.table c.state (c.right.headD M.blank) = none) :
    Circuit.eval (machineProgram M) (pack (Machine.encodeConfig c)) = pack (Machine.encodeConfig c) := by
  rw [machineProgram_correct, Machine.halt_identity M c h]

theorem keeps_old {q m : ℕ} (M : Machine.Program q m) (d : Data q) :
    ∀ L ∈ (machineProgram M).layers, regIndex q m (old d) ∉ L.writes := by
  simp [machineProgram, layers, lower, thresholdLayer, flagLayer, gateLayer, outputLayer, old]

theorem keeps_carrier {q m : ℕ} (M : Machine.Program q m) :
    ∀ L ∈ (machineProgram M).layers, regIndex q m carrier ∉ L.writes := by
  simp [machineProgram, layers, lower, thresholdLayer, flagLayer, gateLayer, outputLayer, carrier]

theorem commits_carrier {q m : ℕ} (M : Machine.Program q m) :
    (machineProgram M).commit (regIndex q m carrier) = some (regIndex q m carrier) := by
  simp [machineProgram, lowerCommit, commit, carrier]

theorem pack_carrier {q m : ℕ} (x : Machine.Encoded q) : pack (m := m) x (regIndex q m carrier) = 1 := by
  simp [pack, FiniteCircuit.encode]

theorem pack_old {q m : ℕ} (x : Machine.Encoded q) (d : Data q) :
    pack (m := m) x (regIndex q m (old d)) = data x d := by simp [pack, FiniteCircuit.encode]

theorem pack_scratch {q m : ℕ} (x : Machine.Encoded q) :
    (∀ t : Threshold m, pack x (regIndex q m (thresholdSlot t)) = 0) ∧
    (∀ f : Cells q m, pack x (regIndex q m (cell f)) = 0) ∧
    (∀ d : Data q, pack x (regIndex q m (next d)) = 0) := by
  simp [pack, FiniteCircuit.encode, frame, thresholdSlot, cell, next]

theorem layout_sizes (q m : ℕ) :
    width q m = 2 * q + 5 + 2 * (m + 2) + 3 * branches q m ∧
    hidden q m = 4 * (m + 2) + 5 * branches q m := by
  constructor <;> dsimp [width, hidden, branches] <;> ring

theorem compiled_shape {q m : ℕ} (M : Machine.Program q m) (K : ℚ) :
    (Circuit.compileWeights K (machineProgram M)).length = 5 ∧
    Fintype.card (Fin (width q m) ⊕ Fin (width q m)) = 2 * width q m ∧
    Fintype.card (Hidden (width q m) (hidden q m)) = 2 * width q m + hidden q m := by
  simpa [machineProgram, layers] using Circuit.compiled_shape K (machineProgram M)

/-- One full computation pass for every finite machine and every legal configuration.
Its output includes the carrier and zeroed work slots, so the same program can be
used for the next configuration. All attention output projections remain zero. -/
theorem standard_machine_step {t q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K) (past : Fin 5 → Cache t 1)
    {scale : ℝ} (hs : 0 < scale) :
    ∃ scale' : ℝ, 0 < scale' ∧
      (Circuit.execute eps K (machineProgram M) past (scale • pair (pack (Machine.encodeConfig c)))).1 =
        scale' • pair (pack (Machine.encodeConfig (Machine.step M c))) := by
  refine ⟨Groups.runScale eps K (Circuit.compile (machineProgram M)) scale (pack (Machine.encodeConfig c)),
    Groups.runScale_pos eps K heps hK _ hs _, ?_⟩
  erw [Circuit.execute_correct (by dsimp [width]; omega) eps K heps hK (machineProgram M) past hs,
    machineProgram_correct]

end Coconut.MachineCircuit
