import Coconut.MachineCircuit

/-! The legal-domain bounds of the generated machine front end. These are bounds
on logical registers, not a uniform lower bound for physical normalization scales. -/
namespace Coconut.MachineBounds

-- Keep the original DecidableEq on the nested register sum.
set_option synthInstance.maxSize 1024

open MachineCircuit FiniteCircuit

theorem clip_bounds (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 := by
  by_cases hx : x ≤ 0
  · rw [clip_of_nonpos hx]; constructor <;> norm_num
  · by_cases h1 : 1 ≤ x
    · rw [clip_of_one_le h1]; constructor <;> norm_num
    · rw [clip, relu_of_nonneg (by linarith), relu_of_nonpos (by linarith)]
      constructor <;> linarith

theorem radius_ge_one (m : ℕ) : (1 : ℝ) ≤ Machine.radius m := by
  simp only [Machine.radius, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
  have hm := Nat.cast_nonneg (α := ℝ) m
  linarith

theorem data_bound {q m : ℕ} (c : Machine.Config q m) (d : Data q) :
    |data (Machine.encodeConfig c) d| ≤ 1 := by
  rcases d with a | s
  · simp only [data, Sum.elim_inl, Machine.encodeConfig, Machine.oneHot]
    split_ifs <;> norm_num
  · by_cases hs : s = 0
    · simpa [data, Machine.encodeConfig, hs] using Machine.abs_encode_le_one c.left
    · simpa [data, Machine.encodeConfig, hs] using Machine.abs_encode_le_one c.right

theorem threshold_bound {q m : ℕ} (x : Machine.Encoded q) (t : Threshold m) :
    |thresholds x t| ≤ 1 := by
  have h := clip_bounds ((Stack.base m * data x (.inr t.1) -
    ((t.2.val : ℝ) - 1 + Stack.cap m)) / (1 - Stack.cap m))
  change |clip _| ≤ 1
  rw [abs_of_nonneg h.1]
  exact h.2

theorem flag_bound {q m : ℕ} (c : Machine.Config q m) (b : Machine.Branch q m) :
    |Machine.flag (Machine.encodeConfig c) b| ≤ 1 := by
  rw [Machine.flag_encode]
  split_ifs <;> norm_num

theorem withFlags_bound {q m : ℕ} (c : Machine.Config q m) (f : Cells q m) :
    |withFlags (Machine.encodeConfig c) 0 f| ≤ 1 := by
  simp only [withFlags]
  split_ifs
  · exact flag_bound c f.2
  · norm_num

theorem cells_bound {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m) (f : Cells q m) :
    |cells M (Machine.encodeConfig c) f| ≤ Machine.radius m := by
  have hr : (0 : ℝ) ≤ Machine.radius m := le_trans zero_le_one (radius_ge_one m)
  simp only [cells]
  split_ifs with h0 h1
  · exact le_trans (flag_bound c f.2) (radius_ge_one m)
  · rw [Machine.gated_left]
    split_ifs
    · exact (Machine.candidate_bounds M c f.2).1
    · simpa using hr
  · rw [Machine.gated_right]
    split_ifs
    · exact (Machine.candidate_bounds M c f.2).2
    · simpa using hr

theorem generated_candidates_bound {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) (b : Machine.Branch q m) :
    |dot (candidateRows M b).1 (frame (Machine.encodeConfig c) T F N)| ≤ Machine.radius m ∧
    |dot (candidateRows M b).2 (frame (Machine.encodeConfig c) T F N)| ≤ Machine.radius m := by
  simpa using Machine.candidate_bounds M c b

theorem frame_bound {q m : ℕ} (c : Machine.Config q m) (T : Threshold m → ℝ)
    (F : Cells q m → ℝ) (N : Data q → ℝ)
    (hT : ∀ t, |T t| ≤ Machine.radius m) (hF : ∀ f, |F f| ≤ Machine.radius m)
    (hN : ∀ d, |N d| ≤ Machine.radius m) (i : Reg q m) :
    |frame (Machine.encodeConfig c) T F N i| ≤ Machine.radius m := by
  rcases i with h | (d | (t | (f | n)))
  · simpa [frame] using radius_ge_one m
  · exact le_trans (data_bound c d) (radius_ge_one m)
  · exact hT t
  · exact hF f
  · exact hN n

theorem intermediate_bound {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (n : ℕ) (i : Reg q m) :
    |run ((layers M).take n) (frame (Machine.encodeConfig c) 0 0 0) i| ≤ Machine.radius m := by
  have hz {ι : Type} : ∀ j : ι, |(0 : ι → ℝ) j| ≤ Machine.radius m := by
    intro j
    simpa using le_trans zero_le_one (radius_ge_one m)
  have ht : ∀ t : Threshold m, |thresholds (Machine.encodeConfig c) t| ≤ Machine.radius m :=
    fun t => le_trans (threshold_bound _ t) (radius_ge_one m)
  have hf : ∀ f : Cells q m, |withFlags (Machine.encodeConfig c) 0 f| ≤ Machine.radius m :=
    fun f => le_trans (withFlags_bound c f) (radius_ge_one m)
  by_cases hn : n < 4
  · have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases casesN with rfl | rfl | rfl | rfl
    · simpa [layers, run] using frame_bound c 0 0 0 hz hz hz i
    · simpa [layers, run, thresholdLayer_eval] using
        frame_bound c (thresholds (Machine.encodeConfig c)) 0 0 ht hz hz i
    · simpa [layers, run, thresholdLayer_eval, flagLayer_eval] using
        frame_bound c (thresholds (Machine.encodeConfig c)) (withFlags (Machine.encodeConfig c) 0) 0 ht hf hz i
    · simpa [layers, run, thresholdLayer_eval, flagLayer_eval, gateLayer_eval] using
        frame_bound c (thresholds (Machine.encodeConfig c)) (cells M (Machine.encodeConfig c)) 0
          ht (cells_bound M c) hz i
  · rw [List.take_of_length_le (show (layers M).length ≤ n by simp [layers]; omega),
      layers_eval, Machine.sourceStep_encode]
    exact frame_bound c _ _ _ ht (cells_bound M c)
      (fun d => le_trans (data_bound (Machine.step M c) d) (radius_ge_one m)) i

/-- The bound transfers to the actual Fin-indexed generated source layers. -/
theorem program_prefix_bound {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (n : ℕ) (i : Fin (width q m)) :
    |Circuit.runLayers ((machineProgram M).layers.take n) (pack (Machine.encodeConfig c)) i| ≤
      Machine.radius m := by
  simp only [machineProgram, pack, ← List.map_take, lower_run, FiniteCircuit.encode]
  exact intermediate_bound M c n ((regIndex q m).symm i)

theorem pack_bound {q m : ℕ} (c : Machine.Config q m) (i : Fin (width q m)) :
    |pack (Machine.encodeConfig c) i| ≤ 1 := by
  change |frame (Machine.encodeConfig c) (0 : Threshold m → ℝ) 0 0 ((regIndex q m).symm i)| ≤ 1
  rcases (regIndex q m).symm i with h | (d | (t | (f | n)))
  · simp [frame]
  · exact data_bound c d
  · simp [frame]
  · simp [frame]
  · simp [frame]

theorem committed_bound {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (i : Fin (width q m)) :
    |Circuit.eval (machineProgram M) (pack (Machine.encodeConfig c)) i| ≤ 1 := by
  rw [machineProgram_correct]
  exact pack_bound (Machine.step M c) i

end Coconut.MachineBounds
