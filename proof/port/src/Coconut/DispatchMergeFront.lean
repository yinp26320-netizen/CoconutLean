import Coconut.DispatchProgram
import Coconut.ReturnBounds

/-! The old ordinary prefix is kept, but its commit is removed. work0 is
zero on initialized inputs and may then hold the dispatch selector. The
single replacement commit reads the carrier directly, never from work0. -/
namespace Coconut.DispatchMergeFront

open ReturnSlots FiniteCircuit

def body {p : ℕ} (L : Layout p) (theta : ℚ) := ReturnBudget.body L theta
noncomputable def pending {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) := Groups.run (body L theta) v

theorem pending_before {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (i : Fin p) (hi : i.val < start L) :
    pending L theta v i = Groups.run (ReturnOrdinary.before L theta) v i :=
  by
    unfold pending body ReturnBudget.body
    rw [Groups.run_append]
    exact ReturnOrdinary.groups_before L theta _ i hi

theorem pending_persistent {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (i : Fin p) (hi : i.val < width L) :
    pending L theta v i = WaitClock.clocked (sl L) v i := by
  rw [pending_before L theta v i (persistent_before L i hi),ReturnCommit.before_persistent L theta v i hi]

theorem pending_work0 {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) : pending L theta v (DispatchSelector.slot L) = 0 := by
  unfold pending body ReturnBudget.body
  rw [Groups.run_append]
  change Groups.run (ReturnOrdinary.groups L theta) (Groups.run (ReturnOrdinary.before L theta) v)
    (work L (DispatchSelector.zeroIndex L)) = 0
  rw [ReturnOrdinary.groups_work]
  exact ReturnInitialized.total_low L theta v hv 0 (by decide)

theorem pending_low {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (j : Fin 17)
    (hj : j ≠ 12 ∧ j ≠ 13 ∧ j ≠ 14) :
    pending L theta v (SeedSlots.reg L.base j) = v (SeedSlots.reg L.base j) := by
  rw [pending_before L theta v _ (persistent_before L _ (SeedSlots.reg_before L.base j))]
  exact ReturnCommit.before_low L theta v j hj

theorem pending_stopped {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : ReturnCommit.Stopped L v) (i : Fin p) (hi : i.val < width L) : pending L theta v i = v i := by
  rw [pending_persistent L theta v i hi,ReturnCommit.clocked_stopped L v hv]

def fendMatrix {p : ℕ} (L : Layout p) (i : Fin p) : Fin p → ℚ :=
  if i.val = 0 then basis i else (ReturnCommit.commit L).A i
def fend {p : ℕ} (L : Layout p) : Groups.Group p 2 := ⟨fendMatrix L,0,0⟩

theorem fend_eval {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) :
    Groups.eval (fend L) v i = if i.val = 0 then v i else Groups.eval (ReturnCommit.commit L) v i := by
  change dot (fendMatrix L i) v + dot (0 : Fin 2 → ℚ) _ = _
  rw [dot_zero,add_zero]
  unfold fendMatrix
  split_ifs
  · simp
  · change _ = dot _ v + dot (0 : Fin 2 → ℚ) _
    simp

theorem fend_zero {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.eval (fend L) v (SeedSlots.reg L.base 0) = v (SeedSlots.reg L.base 0) := by
  rw [fend_eval]; rfl

theorem fend_clean {p : ℕ} (L : Layout p) (v : Vec p) : WaitClock.Clean (sl L) (Groups.eval (fend L) v) := by
  intro i hi
  change width L ≤ i.val at hi
  have hn : i.val ≠ 0 := by have hb := (DispatchSelector.zeroIndex L).isLt; change 0 < width L at hb; omega
  rw [fend_eval,if_neg hn]
  exact ReturnCommit.commit_clean L v i hi

end Coconut.DispatchMergeFront
