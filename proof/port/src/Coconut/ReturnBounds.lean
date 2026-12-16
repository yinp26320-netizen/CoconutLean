import Coconut.ReturnInitialized

/-! Full-prefix carrier and residual budgets for the new table on the
initialized subspace. Final Box remains a local premise here; the raw
trajectory module derives it from the actual program at every position. -/
namespace Coconut.ReturnBounds

open scoped BigOperators
open ReturnSlots ReturnBudget ScaleBounds

theorem prefix_carrier {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hr : Initialization.Ready (nl L).base v) (n : ℕ) :
    Groups.run ((ReturnCommit.groups L theta).take n) v (SeedSlots.reg L.base 0) = v (SeedSlots.reg L.base 0) := by
  by_cases hn : n ≤ (ReturnBudget.body L theta).length
  · rw [decomposition,List.take_append_of_le_length hn]
    exact ReturnBudget.body_carrier L theta v n
  · have hn' : (ReturnCommit.groups L theta).length ≤ n := by rw [decomposition]; simp only [List.length_append,List.length_cons,List.length_nil]; omega
    rw [List.take_of_length_le hn']
    exact ReturnInitialized.groups_low L theta v hr 0 (by decide)

theorem prefix_bound {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : WaitClock.Box v) (n : ℕ) :
    Bounded (bound L theta : ℝ) (Groups.run ((ReturnCommit.groups L theta).take n) v) := GroupBudget.prefix_bound _ v hv n

theorem prefix_invariant {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (SeedSlots.reg L.base 0) = 1)
    {c : ℝ} (hc : Invariant p (bound L theta : ℝ) c) (n : ℕ) :
    Invariant p (bound L theta : ℝ)
      (Groups.runScale eps (gain L theta eps) ((ReturnCommit.groups L theta).take n) c v) := by
  apply ScaleBudget.run_invariant (by have := (nl L).base.room; omega) (bound_one L theta) heps _ (SeedSlots.reg L.base 0) v _ hc
  intro k
  rw [List.take_take]
  exact ⟨prefix_bound L theta v hv _,(prefix_carrier L theta v hr _).trans hh⟩

theorem prefix_interval {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (SeedSlots.reg L.base 0) = 1)
    {c : ℝ} (hc : Invariant p (bound L theta : ℝ) c) (n : ℕ) :
    1/(2*(bound L theta : ℝ)) ≤ Groups.runScale eps (gain L theta eps) ((ReturnCommit.groups L theta).take n) c v ∧
    Groups.runScale eps (gain L theta eps) ((ReturnCommit.groups L theta).take n) c v ≤ (p : ℝ) :=
  (invariant_interval (by have := (nl L).base.room; omega) (by exact_mod_cast bound_one L theta)
    (prefix_invariant L theta eps heps v hv hr hh hc n)).2

theorem commit_bound {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (SeedSlots.reg L.base 0) = 1)
    (hw : WaitClock.Box (Groups.run (ReturnCommit.groups L theta) v))
    {c : ℝ} (hc : Invariant p (bound L theta : ℝ) c) :
    (Groups.runScale eps (gain L theta eps) (ReturnCommit.groups L theta) c v)⁻¹^2 ≤ 2 := by
  rw [decomposition]
  apply ScaleBudget.run_commit_bound (by have := (nl L).base.room; omega) (bound_one L theta) heps _ _ (SeedSlots.reg L.base 0) v _ _ hc
  · intro n
    have he : (ReturnBudget.body L theta).take n = (ReturnCommit.groups L theta).take (min n (ReturnBudget.body L theta).length) := by
      rw [decomposition,List.take_append_of_le_length (Nat.min_le_right _ _)]
      by_cases hn : n ≤ (ReturnBudget.body L theta).length
      · rw [Nat.min_eq_left hn]
      · rw [Nat.min_eq_right (by omega),List.take_of_length_le (by omega),List.take_length]
    rw [he]
    exact ⟨prefix_bound L theta v hv _,(prefix_carrier L theta v hr _).trans hh⟩
  · simpa only [decomposition,Groups.run_append,Groups.run] using hw

/-- Squared Euclidean norms of the two actual residual vectors, over 2p coordinates. -/
theorem residual_budgets {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (SeedSlots.reg L.base 0) = 1)
    {c : ℝ} (hc : Invariant p (bound L theta : ℝ) c) (n : ℕ) (hn : n < (ReturnCommit.groups L theta).length) :
    let w := Groups.run ((ReturnCommit.groups L theta).take n) v
    let a := Groups.runScale eps (gain L theta eps) ((ReturnCommit.groups L theta).take n) c v
    let g := (ReturnCommit.groups L theta)[n]
    (∑ i, ((a • pair w) i)^2) ≤ (2*p : ℝ)*((p : ℝ)*(bound L theta : ℝ))^2 ∧
    (let y := layerNorm eps (a • pair w)
      ∑ i, (y + ffn (gain L theta eps) g.A g.C g.D y) i^2) ≤
        (2*p : ℝ)*((p : ℝ)*(gain L theta eps : ℝ)*(bound L theta : ℝ))^2 := by
  apply ScaleBudget.full_residual_bounds (by have := (nl L).base.room; omega) (bound_one L theta) heps _ (SeedSlots.reg L.base 0)
  · exact prefix_bound L theta v hv n
  · rw [MachineScale.next_prefix _ _ n hn]
    exact prefix_bound L theta v hv (n+1)
  · exact (prefix_carrier L theta v hr n).trans hh
  · exact prefix_invariant L theta eps heps v hv hr hh hc n

theorem first_ln_interval {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (SeedSlots.reg L.base 0) = 1)
    {c : ℝ} (hc : Invariant p (bound L theta : ℝ) c) (n : ℕ) :
    let w := Groups.run ((ReturnCommit.groups L theta).take n) v
    let a := Groups.runScale eps (gain L theta eps) ((ReturnCommit.groups L theta).take n) c v
    0 < 1/(1+(1+4*(eps : ℝ))*(bound L theta : ℝ)^2) ∧
    1/(1+(1+4*(eps : ℝ))*(bound L theta : ℝ)^2) ≤ scale eps a w ∧ scale eps a w ≤ (p : ℝ) :=
  first_scale_interval (by have := (nl L).base.room; omega) heps (by exact_mod_cast bound_one L theta)
    (SeedSlots.reg L.base 0) _ (prefix_bound L theta v hv n) ((prefix_carrier L theta v hr n).trans hh)
    (prefix_invariant L theta eps heps v hv hr hh hc n)

end Coconut.ReturnBounds
