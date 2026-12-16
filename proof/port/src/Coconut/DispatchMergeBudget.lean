import Coconut.DispatchMergeCommit

/-! Rational budgets for the actual merged table and its single Fend.
Every prefix preserves the input carrier without a legal-PC hypothesis.
The bounds concern all logical coordinates, including every working slot;
physical residual estimates sum over the complete 2p-dimensional vector.
Output Box remains a local premise, to be discharged by trajectory semantics. -/
namespace Coconut.DispatchMergeBudget

open scoped BigOperators
open ReturnSlots ScaleBounds

def body {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) :=
  DispatchMergeCommit.selectedPrefix L theta ++
    DispatchMergeOrdinary.groups L (DispatchMergeCommit.radius L theta) q

def bound {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) : ℚ :=
  GroupBudget.radius (DispatchMergeCommit.groups L theta q)
def gain {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) : ℚ :=
  ScaleBudget.gain (bound L theta q) eps

theorem decomposition {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) :
    DispatchMergeCommit.groups L theta q = body L theta q ++ [DispatchMergeFront.fend L] := rfl

theorem bound_one {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) : 1 ≤ bound L theta q :=
  GroupBudget.radius_one _

theorem gain_pos {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) (heps : 0 < eps) :
    0 < gain L theta eps q := ScaleBudget.gain_pos (bound_one L theta q) heps

theorem reader_budget {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) (heps : 0 < eps) :
    BosBounds.GainBudget eps (gain L theta eps q) :=
  ScaleBudget.reader_budget (bound_one L theta q) heps

theorem body_carrier {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) (v : Vec p) (n : ℕ) :
    Groups.run ((body L theta q).take n) v (SeedSlots.reg L.base 0) = v (SeedSlots.reg L.base 0) := by
  unfold body
  apply SeedBudget.append_keeps
  · intro w k
    change Groups.run (((ReturnBudget.body L theta) ++ [DispatchSelector.group L]).take k) w
      (SeedSlots.reg L.base 0) = w (SeedSlots.reg L.base 0)
    apply SeedBudget.append_keeps
    · exact ReturnBudget.body_carrier L theta
    · intro z m
      apply SeedBudget.prefix_keeps
      intro g hg u
      simp only [List.mem_singleton] at hg
      subst g
      exact DispatchSelector.group_keeps L u _ (SeedSlots.reg_before L.base 0)
  · intro w k
    apply SeedBudget.prefix_keeps
    intro g hg u
    unfold DispatchMergeOrdinary.groups at hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact DispatchMergeOrdinary.coordinate_before L (DispatchMergeCommit.radius L theta) q u i _
      (persistent_before L _ (SeedSlots.reg_before L.base 0))

theorem prefix_carrier {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) (v : Vec p) (n : ℕ) :
    Groups.run ((DispatchMergeCommit.groups L theta q).take n) v (SeedSlots.reg L.base 0) =
      v (SeedSlots.reg L.base 0) := by
  rw [decomposition]
  apply SeedBudget.append_keeps
  · exact body_carrier L theta q
  · intro w k
    apply SeedBudget.prefix_keeps
    intro g hg u
    simp only [List.mem_singleton] at hg
    subst g
    exact DispatchMergeFront.fend_zero L u

theorem prefix_bound {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15)
    (v : Vec p) (hv : WaitClock.Box v) (n : ℕ) :
    Bounded (bound L theta q : ℝ) (Groups.run ((DispatchMergeCommit.groups L theta q).take n) v) :=
  GroupBudget.prefix_bound _ v hv n

theorem prefix_invariant {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1)
    {c : ℝ} (hc : Invariant p (bound L theta q : ℝ) c) (n : ℕ) :
    Invariant p (bound L theta q : ℝ)
      (Groups.runScale eps (gain L theta eps q) ((DispatchMergeCommit.groups L theta q).take n) c v) := by
  apply ScaleBudget.run_invariant (by have := (nl L).base.room; omega) (bound_one L theta q) heps _ (SeedSlots.reg L.base 0) v _ hc
  intro k
  rw [List.take_take]
  exact ⟨prefix_bound L theta q v hv _,(prefix_carrier L theta q v _).trans hh⟩

theorem prefix_interval {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1)
    {c : ℝ} (hc : Invariant p (bound L theta q : ℝ) c) (n : ℕ) :
    1/(2*(bound L theta q : ℝ)) ≤ Groups.runScale eps (gain L theta eps q)
      ((DispatchMergeCommit.groups L theta q).take n) c v ∧
    Groups.runScale eps (gain L theta eps q) ((DispatchMergeCommit.groups L theta q).take n) c v ≤ (p : ℝ) :=
  (invariant_interval (by have := (nl L).base.room; omega) (by exact_mod_cast bound_one L theta q)
    (prefix_invariant L theta eps q heps v hv hh hc n)).2

theorem commit_bound {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1)
    (hw : WaitClock.Box (Groups.run (DispatchMergeCommit.groups L theta q) v))
    {c : ℝ} (hc : Invariant p (bound L theta q : ℝ) c) :
    (Groups.runScale eps (gain L theta eps q) (DispatchMergeCommit.groups L theta q) c v)⁻¹^2 ≤ 2 := by
  rw [decomposition]
  apply ScaleBudget.run_commit_bound (by have := (nl L).base.room; omega) (bound_one L theta q) heps _ _ (SeedSlots.reg L.base 0) v _ _ hc
  · intro n
    have he : (body L theta q).take n =
        (DispatchMergeCommit.groups L theta q).take (min n (body L theta q).length) := by
      rw [decomposition,List.take_append_of_le_length (Nat.min_le_right _ _)]
      by_cases hn : n ≤ (body L theta q).length
      · rw [Nat.min_eq_left hn]
      · rw [Nat.min_eq_right (by omega),List.take_of_length_le (by omega),List.take_length]
    rw [he]
    exact ⟨prefix_bound L theta q v hv _,(prefix_carrier L theta q v _).trans hh⟩
  · simpa only [decomposition,Groups.run_append,Groups.run] using hw

theorem commit_interval {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1)
    (hw : WaitClock.Box (Groups.run (DispatchMergeCommit.groups L theta q) v))
    {c : ℝ} (hc : Invariant p (bound L theta q : ℝ) c) :
    1/2 ≤ Groups.runScale eps (gain L theta eps q) (DispatchMergeCommit.groups L theta q) c v ∧
      Groups.runScale eps (gain L theta eps q) (DispatchMergeCommit.groups L theta q) c v ≤ (p : ℝ) := by
  have hi := prefix_invariant L theta eps q heps v hv hh hc (DispatchMergeCommit.groups L theta q).length
  rw [List.take_length] at hi
  have hb := commit_bound L theta eps q heps v hv hh hw hc
  have hi1 : Invariant p 1 (Groups.runScale eps (gain L theta eps q) (DispatchMergeCommit.groups L theta q) c v) := by
    refine ⟨hi.1,hi.2.1,?_⟩
    norm_num only [one_pow,mul_one]
    linarith
  simpa using (invariant_interval (by have := (nl L).base.room; omega) (by norm_num : (1 : ℝ) ≤ 1) hi1).2

/-- The complete physical residuals use 2p coordinates, not FFN hidden width. -/
theorem residual_budgets {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1)
    {c : ℝ} (hc : Invariant p (bound L theta q : ℝ) c) (n : ℕ) (hn : n < (DispatchMergeCommit.groups L theta q).length) :
    let w := Groups.run ((DispatchMergeCommit.groups L theta q).take n) v
    let a := Groups.runScale eps (gain L theta eps q) ((DispatchMergeCommit.groups L theta q).take n) c v
    let g := (DispatchMergeCommit.groups L theta q)[n]
    (∑ i, ((a • pair w) i)^2) ≤ (2*p : ℝ)*((p : ℝ)*(bound L theta q : ℝ))^2 ∧
    (let y := layerNorm eps (a • pair w)
      ∑ i, (y + ffn (gain L theta eps q) g.A g.C g.D y) i^2) ≤
        (2*p : ℝ)*((p : ℝ)*(gain L theta eps q : ℝ)*(bound L theta q : ℝ))^2 := by
  apply ScaleBudget.full_residual_bounds (by have := (nl L).base.room; omega) (bound_one L theta q) heps _ (SeedSlots.reg L.base 0)
  · exact prefix_bound L theta q v hv n
  · rw [MachineScale.next_prefix _ _ n hn]
    exact prefix_bound L theta q v hv (n+1)
  · exact (prefix_carrier L theta q v n).trans hh
  · exact prefix_invariant L theta eps q heps v hv hh hc n

theorem first_ln_interval {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1)
    {c : ℝ} (hc : Invariant p (bound L theta q : ℝ) c) (n : ℕ) :
    let w := Groups.run ((DispatchMergeCommit.groups L theta q).take n) v
    let a := Groups.runScale eps (gain L theta eps q) ((DispatchMergeCommit.groups L theta q).take n) c v
    0 < 1/(1+(1+4*(eps : ℝ))*(bound L theta q : ℝ)^2) ∧
    1/(1+(1+4*(eps : ℝ))*(bound L theta q : ℝ)^2) ≤ scale eps a w ∧ scale eps a w ≤ (p : ℝ) :=
  first_scale_interval (by have := (nl L).base.room; omega) heps (by exact_mod_cast bound_one L theta q)
    (SeedSlots.reg L.base 0) _ (prefix_bound L theta q v hv n) ((prefix_carrier L theta q v n).trans hh)
    (prefix_invariant L theta eps q heps v hv hh hc n)

end Coconut.DispatchMergeBudget
