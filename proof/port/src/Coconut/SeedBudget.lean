import Coconut.ScaleBudget
import Coconut.MachineScale

/-! Effective certificates for the actual seed network's full group list.
The carrier proof covers all prefixes, including the shared final commit. -/
namespace Coconut.SeedBudget

open scoped BigOperators
open SeedSlots ScaleBounds

set_option maxHeartbeats 800000

def bound {p : ℕ} (L : Layout p) (theta : ℚ) : ℚ := GroupBudget.radius (SeedCommit.groups L theta)
def gain {p : ℕ} (L : Layout p) (theta eps : ℚ) : ℚ := ScaleBudget.gain (bound L theta) eps

theorem bound_one {p : ℕ} (L : Layout p) (theta : ℚ) : 1 ≤ bound L theta := GroupBudget.radius_one _
theorem gain_pos {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps) : 0 < gain L theta eps :=
  ScaleBudget.gain_pos (bound_one L theta) heps

theorem run_keeps {p r : ℕ} (gs : List (Groups.Group p r)) (i : Fin p)
    (hg : ∀ g ∈ gs, ∀ v, Groups.eval g v i = v i) (v : Vec p) : Groups.run gs v i = v i := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    rw [Groups.run,ih (fun a ha => hg a (List.mem_cons_of_mem g ha)),hg g (List.mem_cons_self)]

theorem prefix_keeps {p r : ℕ} (gs : List (Groups.Group p r)) (i : Fin p)
    (hg : ∀ g ∈ gs, ∀ v, Groups.eval g v i = v i) (v : Vec p) (n : ℕ) :
    Groups.run (gs.take n) v i = v i :=
  run_keeps _ i (fun g hm => hg g (List.mem_of_mem_take hm)) v

theorem append_keeps {p r : ℕ} (xs ys : List (Groups.Group p r)) (i : Fin p)
    (hx : ∀ v n, Groups.run (xs.take n) v i = v i)
    (hy : ∀ v n, Groups.run (ys.take n) v i = v i) (v : Vec p) (n : ℕ) :
    Groups.run ((xs++ys).take n) v i = v i := by
  rw [List.take_append,Groups.run_append,hy,hx]

theorem body_keeps {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (n : ℕ) (i : Fin p)
    (hi : i.val < width L) : Groups.run ((SeedNorm.body L theta).take n) v i = v i := by
  unfold SeedNorm.body
  apply append_keeps
  · apply append_keeps
    · apply append_keeps
      · intro w k
        rw [UnifiedMask.groups,← List.map_take]
        exact UnifiedMask.run_before (rl L) _ w i hi
      · intro w k
        rw [UnifiedReady.groups,← List.map_take]
        exact UnifiedReady.run_before (pl L).base _ w i (by change i.val < width L + 10; omega)
    · intro w k
      apply prefix_keeps
      intro g hg z
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hg
      simp only [PrepareOrdinary.coordinate,List.mem_cons,List.not_mem_nil,or_false] at hj
      have he (a : Fin 5) : Groups.eval (PrepareOrdinary.group (pl L) a j) z i = z i := by
        rw [PrepareOrdinary.group_eval]
        exact Function.update_of_ne (PrepareSlots.before_work (pl L) i (by change i.val < 2*width L+10; omega) j) _ _
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact he _
  · intro w k
    exact SeedWork.prefix_before L w k i (persistent_before L i hi)

theorem clocks_carrier {p : ℕ} (L : Layout p) (v : Vec p) (n : ℕ) :
    Groups.run ([BootTransition.clock12Group (nl L),BootTransition.clockVGroup (nl L)].take n) v (reg L 0) = v (reg L 0) := by
  apply prefix_keeps
  intro g hg w
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl
  · rw [BootTransition.clock12_eval]
    simp [BootTransition.clock12,BootTransition.reg,reg,SampleSlots.reg,Initialization.slot,EosRead.slot,Fin.coe_ofNat_eq_mod]
  · rw [BootTransition.clockV_eval]
    simp [BootTransition.clockV,BootTransition.reg,reg,SampleSlots.reg,Initialization.slot,EosRead.slot,Fin.coe_ofNat_eq_mod]

def beforeCommit {p : ℕ} (L : Layout p) (theta : ℚ) : List (Groups.Group p 2) :=
  [BootTransition.clock12Group (nl L),BootTransition.clockVGroup (nl L)] ++ SeedNorm.body L theta

theorem decomposition {p : ℕ} (L : Layout p) (theta : ℚ) :
    SeedCommit.groups L theta = beforeCommit L theta ++ [SeedCommit.commit L] := SeedNorm.decomposition L theta

theorem prefix_carrier {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hr : Initialization.Ready (nl L).base v) (n : ℕ) :
    Groups.run ((SeedCommit.groups L theta).take n) v (reg L 0) = v (reg L 0) := by
  by_cases hn : n ≤ (beforeCommit L theta).length
  · rw [decomposition,List.take_append_of_le_length hn]
    exact append_keeps _ _ _ (clocks_carrier L) (fun w k => body_keeps L theta w k _ (reg_before L 0)) v n
  · have hn' : (SeedCommit.groups L theta).length ≤ n := by rw [decomposition]; simp only [List.length_append,List.length_cons,List.length_nil]; omega
    rw [List.take_of_length_le hn']
    exact SeedInitialized.groups_low L theta v hr 0 (by decide)

theorem prefix_bound {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : WaitClock.Box v) (n : ℕ) :
    Bounded (bound L theta : ℝ) (Groups.run ((SeedCommit.groups L theta).take n) v) := GroupBudget.prefix_bound _ v hv n

theorem prefix_invariant {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (reg L 0) = 1)
    {c : ℝ} (hc : Invariant p (bound L theta : ℝ) c) (n : ℕ) :
    Invariant p (bound L theta : ℝ)
      (Groups.runScale eps (gain L theta eps) ((SeedCommit.groups L theta).take n) c v) := by
  apply ScaleBudget.run_invariant (by have := (nl L).base.room; omega) (bound_one L theta) heps _ (reg L 0) v _ hc
  intro k
  rw [List.take_take]
  exact ⟨prefix_bound L theta v hv _,(prefix_carrier L theta v hr _).trans hh⟩

theorem prefix_interval {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (reg L 0) = 1)
    {c : ℝ} (hc : Invariant p (bound L theta : ℝ) c) (n : ℕ) :
    1/(2*(bound L theta : ℝ)) ≤ Groups.runScale eps (gain L theta eps) ((SeedCommit.groups L theta).take n) c v ∧
    Groups.runScale eps (gain L theta eps) ((SeedCommit.groups L theta).take n) c v ≤ (p : ℝ) :=
  (invariant_interval (by have := (nl L).base.room; omega) (by exact_mod_cast bound_one L theta)
    (prefix_invariant L theta eps heps v hv hr hh hc n)).2

theorem commit_bound {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (reg L 0) = 1)
    (hw : WaitClock.Box (Groups.run (SeedCommit.groups L theta) v))
    {c : ℝ} (hc : Invariant p (bound L theta : ℝ) c) :
    (Groups.runScale eps (gain L theta eps) (SeedCommit.groups L theta) c v)⁻¹^2 ≤ 2 := by
  rw [decomposition]
  apply ScaleBudget.run_commit_bound (by have := (nl L).base.room; omega) (bound_one L theta) heps _ _ (reg L 0) v _ _ hc
  · intro n
    have he : (beforeCommit L theta).take n = (SeedCommit.groups L theta).take (min n (beforeCommit L theta).length) := by
      rw [decomposition,List.take_append_of_le_length (Nat.min_le_right _ _)]
      by_cases hn : n ≤ (beforeCommit L theta).length
      · rw [Nat.min_eq_left hn]
      · rw [Nat.min_eq_right (by omega),List.take_of_length_le (by omega),List.take_length]
    rw [he]
    exact ⟨prefix_bound L theta v hv _,(prefix_carrier L theta v hr _).trans hh⟩
  · simpa only [decomposition,Groups.run_append,Groups.run] using hw

/-- Squared Euclidean norms of the two actual residual vectors, over 2p coordinates. -/
theorem residual_budgets {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (reg L 0) = 1)
    {c : ℝ} (hc : Invariant p (bound L theta : ℝ) c) (n : ℕ) (hn : n < (SeedCommit.groups L theta).length) :
    let w := Groups.run ((SeedCommit.groups L theta).take n) v
    let a := Groups.runScale eps (gain L theta eps) ((SeedCommit.groups L theta).take n) c v
    let g := (SeedCommit.groups L theta)[n]
    (∑ i, ((a • pair w) i)^2) ≤ (2*p : ℝ)*((p : ℝ)*(bound L theta : ℝ))^2 ∧
    (let y := layerNorm eps (a • pair w)
      ∑ i, (y + ffn (gain L theta eps) g.A g.C g.D y) i^2) ≤
        (2*p : ℝ)*((p : ℝ)*(gain L theta eps : ℝ)*(bound L theta : ℝ))^2 := by
  apply ScaleBudget.full_residual_bounds (by have := (nl L).base.room; omega) (bound_one L theta) heps _ (reg L 0)
  · exact prefix_bound L theta v hv n
  · rw [MachineScale.next_prefix _ _ n hn]
    exact prefix_bound L theta v hv (n+1)
  · exact (prefix_carrier L theta v hr n).trans hh
  · exact prefix_invariant L theta eps heps v hv hr hh hc n

theorem first_ln_interval {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (reg L 0) = 1)
    {c : ℝ} (hc : Invariant p (bound L theta : ℝ) c) (n : ℕ) :
    let w := Groups.run ((SeedCommit.groups L theta).take n) v
    let a := Groups.runScale eps (gain L theta eps) ((SeedCommit.groups L theta).take n) c v
    0 < 1/(1+(1+4*(eps : ℝ))*(bound L theta : ℝ)^2) ∧
    1/(1+(1+4*(eps : ℝ))*(bound L theta : ℝ)^2) ≤ scale eps a w ∧ scale eps a w ≤ (p : ℝ) :=
  first_scale_interval (by have := (nl L).base.room; omega) heps (by exact_mod_cast bound_one L theta)
    (reg L 0) _ (prefix_bound L theta v hv n) ((prefix_carrier L theta v hr n).trans hh)
    (prefix_invariant L theta eps heps v hv hr hh hc n)

end Coconut.SeedBudget
