import Coconut.ReturnFlow

/-! A new fixed rational gain is certified for the new ordinary table.
All intermediate work coordinates and both actual full POST-LN residuals
are covered. Returning to Box is proved from the selected matrix, not assumed. -/
namespace Coconut.ReturnBudget

open scoped BigOperators
open ReturnSlots ScaleBounds

def bound {p : ℕ} (L : Layout p) (theta : ℚ) : ℚ := GroupBudget.radius (ReturnCommit.groups L theta)
def gain {p : ℕ} (L : Layout p) (theta eps : ℚ) : ℚ := ScaleBudget.gain (bound L theta) eps
def body {p : ℕ} (L : Layout p) (theta : ℚ) := ReturnOrdinary.before L theta ++ ReturnOrdinary.groups L theta
theorem decomposition {p : ℕ} (L : Layout p) (theta : ℚ) :
    ReturnCommit.groups L theta = body L theta ++ [ReturnCommit.commit L] := rfl
theorem bound_one {p : ℕ} (L : Layout p) (theta : ℚ) : 1 ≤ bound L theta := GroupBudget.radius_one _
theorem gain_pos {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps) : 0 < gain L theta eps :=
  ScaleBudget.gain_pos (bound_one L theta) heps

theorem body_carrier {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (n : ℕ) :
    Groups.run ((body L theta).take n) v (SeedSlots.reg L.base 0) = v (SeedSlots.reg L.base 0) := by
  apply SeedBudget.append_keeps
  · intro w k
    apply SeedBudget.append_keeps
    · exact SeedBudget.clocks_carrier L.base
    · intro z m
      exact SeedBudget.body_keeps L.base theta z m _ (SeedSlots.reg_before L.base 0)
  · intro w k
    apply SeedBudget.prefix_keeps
    intro g hg z
    obtain ⟨i,_,hg⟩ := List.mem_flatMap.mp hg
    simp only [ReturnOrdinary.coordinate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> exact ReturnOrdinary.group_before L theta _ z i _
      (persistent_before L _ (SeedSlots.reg_before L.base 0))

theorem prefix_bound {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : WaitClock.Box v) (n : ℕ) :
    Bounded (bound L theta : ℝ) (Groups.run ((ReturnCommit.groups L theta).take n) v) :=
  GroupBudget.prefix_bound _ v hv n

theorem prefix_carrier {p : ℕ} (L : Layout p) (theta : ℚ) (k : Fin 2) (v : Vec p)
    (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1) (hc : ReturnCommit.Stopped L v)
    (hf : ∀ j : Fin 2, v (ReturnOrdinary.flag L j) = if j = k then 1 else 0) (n : ℕ) :
    Groups.run ((ReturnCommit.groups L theta).take n) v (SeedSlots.reg L.base 0) = 1 := by
  by_cases hn : n ≤ (body L theta).length
  · rw [decomposition,List.take_append_of_le_length hn,body_carrier,hh]
  · have hn' : (ReturnCommit.groups L theta).length ≤ n := by
      rw [decomposition]; simp only [List.length_append,List.length_singleton]; omega
    rw [List.take_of_length_le hn',ReturnCommit.compiled_active L theta k v hv hh hc hf]
    exact (ReturnRows.target_carrier (pl L) k v).trans hh

theorem prefix_invariant {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps) (k : Fin 2) (v : Vec p)
    (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1) (hc : ReturnCommit.Stopped L v)
    (hf : ∀ j : Fin 2, v (ReturnOrdinary.flag L j) = if j = k then 1 else 0)
    {a : ℝ} (ha : Invariant p (bound L theta : ℝ) a) (n : ℕ) :
    Invariant p (bound L theta : ℝ)
      (Groups.runScale eps (gain L theta eps) ((ReturnCommit.groups L theta).take n) a v) := by
  apply ScaleBudget.run_invariant (by have := (nl L).base.room; omega) (bound_one L theta) heps _ (SeedSlots.reg L.base 0) v _ ha
  intro j
  rw [List.take_take]
  exact ⟨prefix_bound L theta v hv _,prefix_carrier L theta k v hv hh hc hf _⟩

theorem commit_bound {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps) (k : Fin 2) (v : Vec p)
    (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1) (hc : ReturnCommit.Stopped L v)
    (hf : ∀ j : Fin 2, v (ReturnOrdinary.flag L j) = if j = k then 1 else 0)
    {a : ℝ} (ha : Invariant p (bound L theta : ℝ) a) :
    (Groups.runScale eps (gain L theta eps) (ReturnCommit.groups L theta) a v)⁻¹^2 ≤ 2 := by
  have ho : WaitClock.Box (Groups.run (ReturnCommit.groups L theta) v) := by
    rw [ReturnCommit.compiled_active L theta k v hv hh hc hf]
    exact ReturnSource.target_box (pl L) k v hv
  rw [decomposition]
  apply ScaleBudget.run_commit_bound (by have := (nl L).base.room; omega) (bound_one L theta) heps _ _ (SeedSlots.reg L.base 0) v _ _ ha
  · intro n
    have he : (body L theta).take n = (ReturnCommit.groups L theta).take (min n (body L theta).length) := by
      rw [decomposition,List.take_append_of_le_length (Nat.min_le_right _ _)]
      by_cases hn : n ≤ (body L theta).length
      · rw [Nat.min_eq_left hn]
      · rw [Nat.min_eq_right (by omega),List.take_of_length_le (by omega),List.take_length]
    rw [he]
    exact ⟨prefix_bound L theta v hv _,prefix_carrier L theta k v hv hh hc hf _⟩
  · simpa only [decomposition,Groups.run_append,Groups.run] using ho

theorem residual_bounds {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps) (k : Fin 2) (v : Vec p)
    (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1) (hc : ReturnCommit.Stopped L v)
    (hf : ∀ j : Fin 2, v (ReturnOrdinary.flag L j) = if j = k then 1 else 0)
    {a : ℝ} (ha : Invariant p (bound L theta : ℝ) a) (n : ℕ) (hn : n < (ReturnCommit.groups L theta).length) :
    let w := Groups.run ((ReturnCommit.groups L theta).take n) v
    let b := Groups.runScale eps (gain L theta eps) ((ReturnCommit.groups L theta).take n) a v
    let g := (ReturnCommit.groups L theta)[n]
    (∑ i, ((b • pair w) i)^2) ≤ (2*p : ℝ)*((p : ℝ)*(bound L theta : ℝ))^2 ∧
    (let y := layerNorm eps (b • pair w)
      ∑ i, (y + ffn (gain L theta eps) g.A g.C g.D y) i^2) ≤
        (2*p : ℝ)*((p : ℝ)*(gain L theta eps : ℝ)*(bound L theta : ℝ))^2 := by
  apply ScaleBudget.full_residual_bounds (by have := (nl L).base.room; omega) (bound_one L theta) heps _ (SeedSlots.reg L.base 0)
  · exact prefix_bound L theta v hv n
  · rw [MachineScale.next_prefix _ _ n hn]
    exact prefix_bound L theta v hv (n+1)
  · exact prefix_carrier L theta k v hv hh hc hf n
  · exact prefix_invariant L theta eps heps k v hv hh hc hf ha n

end Coconut.ReturnBudget
