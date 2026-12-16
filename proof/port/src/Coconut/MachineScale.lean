import Coconut.MachineBounds
import Coconut.ScaleBounds

/-! Fixed rational gain and uniform bounds for the actual five compiled groups.
Every group prefix includes its full logical state, and the final commit is included. -/
namespace Coconut.MachineScale

open scoped BigOperators
open MachineCircuit ScaleBounds

def groups {q m : ℕ} (M : Machine.Program q m) : List (Groups.Group (width q m) (hidden q m)) :=
  Circuit.compile (machineProgram M)

theorem groups_length {q m : ℕ} (M : Machine.Program q m) : (groups M).length = 5 := by
  simp [groups, Circuit.compile_length, machineProgram, layers]

theorem prefix_properties {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m) (n : ℕ) :
    Bounded (Machine.radius m) (Groups.run ((groups M).take n) (pack (Machine.encodeConfig c))) ∧
      Groups.run ((groups M).take n) (pack (Machine.encodeConfig c)) (regIndex q m carrier) = 1 := by
  by_cases hn : n ≤ (machineProgram M).layers.length
  · rw [groups, Circuit.compile, List.take_append_of_le_length (by simpa using hn),
      ← List.map_take, Circuit.compileLayers_eval]
    refine ⟨MachineBounds.program_prefix_bound M c n, ?_⟩
    rw [Circuit.prefix_keeps _ _ (keeps_carrier M)]
    exact pack_carrier _
  · have hlen : (groups M).length ≤ n := by
      rw [groups_length]
      have hh : (machineProgram M).layers.length = 4 := by simp [machineProgram, layers]
      omega
    rw [List.take_of_length_le hlen, groups, Circuit.compile_eval]
    refine ⟨fun i => le_trans (MachineBounds.committed_bound M c i) (MachineBounds.radius_ge_one m), ?_⟩
    rw [machineProgram_correct, pack_carrier]

theorem pass_invariant {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) {s : ℝ} (hs : Invariant (width q m) (Machine.radius m) s) :
    Invariant (width q m) (Machine.radius m)
      (Groups.runScale eps (gain eps) (groups M) s (pack (Machine.encodeConfig c))) :=
  run_invariant (by dsimp [width]; omega) heps (MachineBounds.radius_ge_one m)
    (groups M) (regIndex q m carrier) _ (prefix_properties M c) hs

theorem prefix_invariant {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) {s : ℝ} (hs : Invariant (width q m) (Machine.radius m) s) (n : ℕ) :
    Invariant (width q m) (Machine.radius m)
      (Groups.runScale eps (gain eps) ((groups M).take n) s (pack (Machine.encodeConfig c))) := by
  apply run_invariant (by dsimp [width]; omega) heps (MachineBounds.radius_ge_one m)
    _ (regIndex q m carrier) _ _ hs
  intro k
  simpa [List.take_take, Nat.min_comm] using prefix_properties M c (min k n)

theorem prefix_interval {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) {s : ℝ} (hs : Invariant (width q m) (Machine.radius m) s) (n : ℕ) :
    0 < 1 / (2 * (Machine.radius m : ℝ)) ∧
    1 / (2 * (Machine.radius m : ℝ)) ≤
      Groups.runScale eps (gain eps) ((groups M).take n) s (pack (Machine.encodeConfig c)) ∧
    Groups.runScale eps (gain eps) ((groups M).take n) s (pack (Machine.encodeConfig c)) ≤ (width q m : ℝ) :=
  invariant_interval (by dsimp [width]; omega) (MachineBounds.radius_ge_one m) (prefix_invariant M c heps hs n)

theorem next_prefix {p r : ℕ} (gs : List (Groups.Group p r)) (v : Vec p) (n : ℕ) (hn : n < gs.length) :
    Groups.eval gs[n] (Groups.run (gs.take n) v) = Groups.run (gs.take (n + 1)) v := by
  rw [List.take_succ_eq_append_getElem hn, Groups.run_append]
  rfl

/-- Both complete residual vectors at any actual compiled layer have fixed
squared-norm budgets. The sums have 2p entries, not the FFN hidden width. -/
theorem residual_budgets {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) {s : ℝ} (hs : Invariant (width q m) (Machine.radius m) s)
    (n : ℕ) (hn : n < (groups M).length) :
    let v := Groups.run ((groups M).take n) (pack (Machine.encodeConfig c))
    let a := Groups.runScale eps (gain eps) ((groups M).take n) s (pack (Machine.encodeConfig c))
    let g := (groups M)[n]
    (∑ i, ((a • pair v) i) ^ 2) ≤ (2 * width q m : ℝ) * ((width q m : ℝ) * (Machine.radius m : ℝ)) ^ 2 ∧
    (let y := layerNorm eps (a • pair v)
      ∑ i, (y + ffn (gain eps) g.A g.C g.D y) i ^ 2) ≤
      (2 * width q m : ℝ) * ((width q m : ℝ) * (gain eps : ℝ) * (Machine.radius m : ℝ)) ^ 2 := by
  apply full_residual_bounds (by dsimp [width]; omega) heps (MachineBounds.radius_ge_one m)
    _ (regIndex q m carrier) _ (prefix_properties M c n).1 _ (prefix_properties M c n).2
    (prefix_invariant M c heps hs n)
  rw [next_prefix _ _ n hn]
  exact (prefix_properties M c (n + 1)).1

theorem first_LN_interval {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) {s : ℝ} (hs : Invariant (width q m) (Machine.radius m) s) (n : ℕ) :
    let v := Groups.run ((groups M).take n) (pack (Machine.encodeConfig c))
    let a := Groups.runScale eps (gain eps) ((groups M).take n) s (pack (Machine.encodeConfig c))
    0 < 1 / (1 + (1 + 4 * (eps : ℝ)) * (Machine.radius m : ℝ) ^ 2) ∧
    1 / (1 + (1 + 4 * (eps : ℝ)) * (Machine.radius m : ℝ) ^ 2) ≤ scale eps a v ∧
    scale eps a v ≤ (width q m : ℝ) :=
  first_scale_interval (by dsimp [width]; omega) heps (MachineBounds.radius_ge_one m)
    (regIndex q m carrier) _ (prefix_properties M c n).1 (prefix_properties M c n).2
    (prefix_invariant M c heps hs n)

def configurations {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m) : ℕ → Machine.Config q m
  | 0 => c
  | n + 1 => Machine.step M (configurations M c n)

/-- This recursion uses exactly the scale produced by the compiled five blocks.
It contains no clipping, replacement, or choice of a fresh runtime scale. -/
noncomputable def scales {q m : ℕ} (M : Machine.Program q m) (eps : ℚ)
    (c : Machine.Config q m) (s : ℝ) : ℕ → ℝ
  | 0 => s
  | n + 1 => Groups.runScale eps (gain eps) (groups M) (scales M eps c s n)
      (pack (Machine.encodeConfig (configurations M c n)))

theorem scales_invariant {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) {s : ℝ} (hs : Invariant (width q m) (Machine.radius m) s) (n : ℕ) :
    Invariant (width q m) (Machine.radius m) (scales M eps c s n) := by
  induction n with
  | zero => exact hs
  | succ n ih => exact pass_invariant M (configurations M c n) heps ih

theorem scales_interval {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) {s : ℝ} (hs : Invariant (width q m) (Machine.radius m) s) (n : ℕ) :
    0 < 1 / (2 * (Machine.radius m : ℝ)) ∧
    1 / (2 * (Machine.radius m : ℝ)) ≤ scales M eps c s n ∧
    scales M eps c s n ≤ (width q m : ℝ) :=
  invariant_interval (by dsimp [width]; omega) (MachineBounds.radius_ge_one m) (scales_invariant M c heps hs n)

theorem unit_initial {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) (n : ℕ) :
    Invariant (width q m) (Machine.radius m) (scales M eps c 1 n) :=
  scales_invariant M c heps
    (initial_invariant (by dsimp [width]; omega) (MachineBounds.radius_ge_one m)) n

end Coconut.MachineScale
