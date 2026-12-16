import Coconut.SeedCommit
import Coconut.MachineBounds

/-! Quantitative gating uses logical coordinate bounds. These are not
Euclidean or physical normalization bounds. The stack detector is exact on
all legal unary counters, including zero. -/
namespace Coconut.SeedModes

open SeedSlots SeedCircuit

theorem delta_bounds {p : ℕ} (L : Layout p) (v : Vec p) (hv : WaitClock.Box v) :
    |SeedCounter.code (SeedCounter.rounds p 0) - v (counter L)| ≤ 10 ∧
    |9 * v (counter L) - 1| ≤ 10 ∧ |-v (seedprep L) / 2| ≤ 10 := by
  have hc := SeedCounter.code_bounds (SeedCounter.rounds p 0)
  have hs := hv (counter L)
  have hz := hv (seedprep L)
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem inactive {p : ℕ} (L : Layout p) (v : Vec p) (hv : WaitClock.Box v)
    (h13 : v (pc L 13) = 0) (h14 : v (pc L 14) = 0) :
    values L v = ![SeedCounter.nonempty (v (counter L)), 0, 0, 0, 0, 0, 0] := by
  have hb := MachineBounds.clip_bounds (18 * v (counter L) - 4 / 5)
  change 0 ≤ SeedCounter.nonempty (v (counter L)) ∧ SeedCounter.nonempty (v (counter L)) ≤ 1 at hb
  have go : relu (SeedCounter.nonempty (v (counter L)) + 0 - 1) = 0 := relu_of_nonpos (by linarith)
  have stop : relu (0 - SeedCounter.nonempty (v (counter L))) = 0 := relu_of_nonpos (by linarith)
  have hd := delta_bounds L v hv
  simp only [values, h13, h14, go, stop, show relu (0 : ℝ) = 0 by norm_num [relu], gate_zero hd.1, gate_zero hd.2.1, gate_zero hd.2.2, zero_div]

theorem setup {p : ℕ} (L : Layout p) (v : Vec p) (hv : WaitClock.Box v)
    (h13 : v (pc L 13) = 1) (h14 : v (pc L 14) = 0) :
    values L v = ![SeedCounter.nonempty (v (counter L)), 0, 0, 1,
      (SeedCounter.code (SeedCounter.rounds p 0) - v (counter L)) / 2, 0, 0] := by
  have hb := MachineBounds.clip_bounds (18 * v (counter L) - 4 / 5)
  change 0 ≤ SeedCounter.nonempty (v (counter L)) ∧ SeedCounter.nonempty (v (counter L)) ≤ 1 at hb
  have go : relu (SeedCounter.nonempty (v (counter L)) + 0 - 1) = 0 := relu_of_nonpos (by linarith)
  have stop : relu (0 - SeedCounter.nonempty (v (counter L))) = 0 := relu_of_nonpos (by linarith)
  have hd := delta_bounds L v hv
  simp only [values, h13, h14, go, stop, show relu (1 : ℝ) = 1 by norm_num [relu], gate_one, gate_zero hd.2.1, gate_zero hd.2.2, zero_div]

theorem advance {p n : ℕ} (L : Layout p) (v : Vec p) (hv : WaitClock.Box v)
    (h13 : v (pc L 13) = 0) (h14 : v (pc L 14) = 1) (hc : v (counter L) = SeedCounter.code (n + 1)) :
    values L v = ![1, 1, 0, 0, 0, (9 * v (counter L) - 1) / 2, -v (seedprep L) / 4] := by
  have hb : SeedCounter.nonempty (v (counter L)) = 1 := by rw [hc, SeedCounter.nonempty_succ]
  have hd := delta_bounds L v hv
  simp only [values, hb, h13, h14]
  norm_num only [show (1 : ℝ) + 1 - 1 = 1 by norm_num, sub_self, relu, max_self, max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
  rw [gate_zero hd.1, gate_one, gate_one]
  norm_num
  ring

theorem finish {p : ℕ} (L : Layout p) (v : Vec p) (hv : WaitClock.Box v)
    (h13 : v (pc L 13) = 0) (h14 : v (pc L 14) = 1) (hc : v (counter L) = 0) :
    values L v = ![0, 0, 1, 0, 0, 0, 0] := by
  have hb : SeedCounter.nonempty (v (counter L)) = 0 := by rw [hc, SeedCounter.nonempty_zero]
  have hd := delta_bounds L v hv
  simp only [values, hb, h13, h14]
  norm_num only [zero_add, sub_self, sub_zero, relu, max_self, max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
  rw [gate_zero hd.1, gate_zero hd.2.1, gate_zero hd.2.2]
  norm_num

end Coconut.SeedModes
