import Coconut.WaitClock

/-! Every actual ordinary group is suppressed using old I=1. Each prefix
preserves the zero work vector, rather than only clearing it at the end. -/
namespace Coconut.WaitSuppression

open SampleSlots SampleOrdinary FiniteCircuit WaitClock

def Quiet {p : ℕ} (g : Instruction p) (v : Vec p) : Prop := dot g.left v ≤ 0 ∧ dot g.right v ≤ 0

theorem compile_quiet {p : ℕ} (L : Layout p) (g : Instruction p) (v : Vec p)
    (hw : Clean L v) (hg : Quiet g v) : Groups.eval (compile L g) v = v := by
  have he : eval L g v (fun j => v (work L j)) = fun j => v (work L j) := by
    simp only [eval, pack_self, relu_of_nonpos hg.1, relu_of_nonpos hg.2, mul_zero, add_zero]
    rw [← clean_work L v hw g.target]
    exact Function.update_eq_self _ _
  conv_lhs => rw [← pack_self L v]
  rw [compile_eval, he, pack_self]

theorem quiet_lin {p : ℕ} (L : Layout p) (j : Fin 10) (row : Fin p → ℚ) (M : ℚ) (v : Vec p)
    (hi : v (reg L 10) = 1) (hr : -(M : ℝ) ≤ dot row v ∧ dot row v ≤ M) : Quiet (lin L j row M) v := by
  simp only [Quiet, lin, dot_sub, dot_smul, dot_neg, dot_basis, hi, mul_one]
  constructor <;> linarith

theorem quiet_pos {p : ℕ} (L : Layout p) (j : Fin 10) (row : Fin p → ℚ) (M s : ℚ) (v : Vec p)
    (hi : v (reg L 10) = 1) (hr : dot row v ≤ M) : Quiet (pos L j row M s) v := by
  simp only [Quiet, pos, dot_sub, dot_smul, dot_basis, dot_zero, hi, mul_one]
  exact ⟨sub_nonpos.mpr hr, le_rfl⟩

theorem quiet_choose {p : ℕ} (L : Layout p) (j : Fin 10) (row : Fin p → ℚ) (v : Vec p)
    (hi : v (reg L 10) = 1) (h0 : v (reg L 0) = 1) (hp : v (pc L 0) ≤ 1)
    (hr : -1 ≤ dot row v ∧ dot row v ≤ 1) : Quiet (choose L j row) v := by
  simp only [Quiet, choose, dot_sub, dot_add, dot_smul, dot_neg, dot_basis, hi, h0]
  norm_num
  constructor <;> linarith

theorem quiet_clip {p : ℕ} (L : Layout p) (v : Vec p) (hw : Clean L v)
    (hi : v (reg L 10) = 1) (h0 : v (reg L 0) = 1) :
    ∀ g ∈ clipGroup L, Quiet g v := by
  have hz := clean_work L v hw
  intro g hg
  simp only [clipGroup, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · apply quiet_pos L _ _ _ _ v hi
    norm_num [dot_add, dot_smul, dot_basis, hz, h0]
  · apply quiet_pos L _ _ _ _ v hi
    norm_num [dot_sub, dot_smul, dot_basis, hz, h0]
  · apply quiet_lin L _ _ _ v hi
    norm_num [dot_sub, dot_smul, dot_basis, hz]

theorem quiet_clipProgram {p : ℕ} (L : Layout p) (v : Vec p) (hw : Clean L v)
    (hi : v (reg L 10) = 1) (h0 : v (reg L 0) = 1) (k : ℕ) :
    ∀ g ∈ clipProgram L k, Quiet g v := by
  induction k with
  | zero => simp [clipProgram]
  | succ k ih =>
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact ih g h
    · exact quiet_clip L v hw hi h0 g h

theorem quiet_program {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hw : Clean L v)
    (hi : v (reg L 10) = 1) (h0 : v (reg L 0) = 1) (hb : Box v)
    (ht : -1 ≤ (theta : ℝ) ∧ (theta : ℝ) ≤ 1) : ∀ g ∈ program L theta, Quiet g v := by
  have hz := clean_work L v hw
  intro g hg
  simp only [program, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · apply quiet_pos L _ _ _ _ v hi
      simp [dot_basis, h0]
    · apply quiet_lin L _ _ _ v hi
      simp only [dot_sub, dot_smul, dot_basis, h0, mul_one, Rat.cast_ofNat]
      constructor <;> linarith [hb (reg L 7)]
  · exact quiet_clipProgram L v hw hi h0 10 g hg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · apply quiet_lin L _ _ _ v hi
      norm_num [dot_smul, dot_add, dot_basis, hz]
    · apply quiet_pos L _ _ _ _ v hi
      simpa using (hb (pc L 0)).2
    · apply quiet_choose L _ _ v hi h0 (hb (pc L 0)).2
      simp only [dot_sub, dot_basis, hz, zero_sub]
      constructor <;> linarith [hb (value L)]
    · apply quiet_choose L _ _ v hi h0 (hb (pc L 0)).2
      simp only [dot_sub, dot_basis, hz, zero_sub]
      constructor <;> linarith [hb (bit L)]
    · apply quiet_pos L _ _ _ _ v hi
      simp only [dot_sub, dot_basis, Rat.cast_ofNat]
      linarith [hb (pc L 1), hb (bit L)]
    · apply quiet_pos L _ _ _ _ v hi
      simp only [dot_sub, dot_add, dot_basis, h0, Rat.cast_ofNat]
      linarith [hb (pc L 1), hb (bit L)]

theorem quiet_boot {p : ℕ} (L : Layout p) (v : Vec p) (hi : v (reg L 10) = 1) (hb : Box v) :
    Quiet (BootSampleCommit.flag L) v := by
  apply quiet_pos L _ _ _ _ v hi
  simpa using (hb (BootSampleSlots.boot L)).2

theorem run_quiet {p : ℕ} (L : Layout p) (gs : List (Instruction p)) (v : Vec p)
    (hw : Clean L v) (hg : ∀ g ∈ gs, Quiet g v) : Groups.run (gs.map (compile L)) v = v := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, Groups.run, compile_quiet L g v hw (hg g (List.mem_cons_self))]
    exact ih (fun h hh => hg h (List.mem_cons_of_mem g hh))

/-- This is a statement about every intermediate group output. Zero-valued
KV entries remain in their actual caches; no cache filtering is performed. -/
theorem prefix_zero {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hw : Clean L v)
    (hi : v (reg L 10) = 1) (h0 : v (reg L 0) = 1) (hb : Box v)
    (ht : -1 ≤ (theta : ℝ) ∧ (theta : ℝ) ≤ 1) (k : ℕ) :
    Groups.run (((program L theta ++ [BootSampleCommit.flag L]).take k).map (compile L)) v = v := by
  apply run_quiet L _ v hw
  intro g hg
  have hm := List.mem_of_mem_take hg
  rcases List.mem_append.mp hm with h | h
  · exact quiet_program L theta v hw hi h0 hb ht g h
  · have he : g = BootSampleCommit.flag L := List.mem_singleton.mp h
    rw [he]
    exact quiet_boot L v hi hb

end Coconut.WaitSuppression
