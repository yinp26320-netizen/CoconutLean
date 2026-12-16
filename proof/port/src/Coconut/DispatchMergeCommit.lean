import Coconut.DispatchMergeFront
import Coconut.DispatchMergeTarget
import Coconut.DispatchMergeOrdinary

/-! One global table: the old body, one selector, accumulating corrections,
and one replacement Fend. Both old commits are absent from the list. -/
namespace Coconut.DispatchMergeCommit

open ReturnSlots FiniteCircuit DispatchMergeFront
set_option maxHeartbeats 1000000

def selectedPrefix {p : ℕ} (L : Layout p) (theta : ℚ) := body L theta ++ [DispatchSelector.group L]
def radius {p : ℕ} (L : Layout p) (theta : ℚ) : ℚ := GroupBudget.radius (selectedPrefix L theta)
noncomputable def selected {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :=
  Groups.eval (DispatchSelector.group L) (pending L theta v)
def groups {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) :=
  selectedPrefix L theta ++ DispatchMergeOrdinary.groups L (radius L theta) q ++ [fend L]

theorem radius_one {p : ℕ} (L : Layout p) (theta : ℚ) : 1 ≤ radius L theta := GroupBudget.radius_one _

theorem selected_bound {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : WaitClock.Box v) :
    ScaleBounds.Bounded (radius L theta : ℝ) (selected L theta v) := by
  have h := GroupBudget.prefix_bound (selectedPrefix L theta) v hv (selectedPrefix L theta).length
  rw [List.take_length] at h
  have he : Groups.run (selectedPrefix L theta) v = selected L theta v := by
    rw [selectedPrefix,Groups.run_append]
    rfl
  rwa [he] at h

theorem selected_before {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (i : Fin p) (hi : i.val < start L) :
    selected L theta v i = pending L theta v i := by
  rw [selected,DispatchSelector.group_eval]
  exact Function.update_of_ne (before_work L i hi (DispatchSelector.zeroIndex L)) _ _

theorem selected_flag {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    selected L theta v (DispatchSelector.slot L) = DispatchSelector.value L (pending L theta v) := by
  rw [selected,DispatchSelector.group_eval,Function.update_self]

theorem selected_carrier {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    selected L theta v (SeedSlots.reg L.base 0) = v (SeedSlots.reg L.base 0) := by
  rw [selected_before L theta v _ (persistent_before L _ (SeedSlots.reg_before L.base 0)),pending_low L theta v 0 (by decide)]

theorem run_finish {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) (v : Vec p) :
    Groups.run (groups L theta q) v =
      Groups.eval (fend L) (Groups.run (DispatchMergeOrdinary.groups L (radius L theta) q) (selected L theta v)) := by
  rw [groups,Groups.run_append,Groups.run_append]
  simp only [selectedPrefix,Groups.run_append,Groups.run]
  rfl

theorem old_finish {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    Groups.eval (ReturnCommit.commit L) (pending L theta v) = Groups.run (ReturnCommit.groups L theta) v := by
  rw [ReturnBudget.decomposition,Groups.run_append,PrepareCommit.run_one]
  rfl

theorem fend_old {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : Initialization.Ready (nl L).base v) :
    Groups.eval (fend L) (pending L theta v) = Groups.run (ReturnCommit.groups L theta) v := by
  funext i
  rw [fend_eval]
  split_ifs with hi
  · have he : i = SeedSlots.reg L.base 0 := Fin.ext hi
    subst i
    rw [pending_low L theta v 0 (by decide),ReturnInitialized.groups_low L theta v hv 0 (by decide)]
  · exact congrFun (old_finish L theta v) i

theorem compiled_off {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) (v : Vec p)
    (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (SeedSlots.reg L.base 0) = 1)
    (hs : DispatchSelector.value L (pending L theta v) = 0) :
    Groups.run (groups L theta q) v = Groups.run (ReturnCommit.groups L theta) v := by
  rw [run_finish,DispatchMergeOrdinary.groups_off L (radius L theta) (radius_one L theta) q _
    (selected_bound L theta v hv) (selected_carrier L theta v |>.trans hh) (by rw [selected_flag,hs])]
  have he : selected L theta v = pending L theta v := by
    rw [selected,DispatchSelector.group_eval,hs,← pending_work0 L theta v hr]
    exact Function.update_eq_self _ _
  rw [he]
  exact fend_old L theta v hr

theorem compiled_on_pending {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) (v : Vec p)
    (hh : v (SeedSlots.reg L.base 0) = 1) (hs : DispatchSelector.value L (pending L theta v) = 1) :
    Groups.run (groups L theta q) v = DispatchSource.target L 3 q (pending L theta v) := by
  let w := selected L theta v
  let u := Groups.run (DispatchMergeOrdinary.groups L (radius L theta) q) w
  have he (i : Fin p) (hi : i.val < start L) : u i = pending L theta v i :=
    (DispatchMergeOrdinary.groups_before L (radius L theta) q w i hi).trans (selected_before L theta v i hi)
  have hd (i : Index L) : DispatchMergeOrdinary.desired L q w i = DispatchMergeOrdinary.desired L q (pending L theta v) i :=
    DispatchMergeOrdinary.desired_congr L q w _ (selected_before L theta v) i
  have hc := old_commit_congr L u (pending L theta v) he
  rw [run_finish]
  change Groups.eval (fend L) u = _
  funext i
  by_cases hz : i.val = 0
  · have hi : i = SeedSlots.reg L.base 0 := Fin.ext hz
    subst i
    rw [fend_zero,he _ (persistent_before L _ (SeedSlots.reg_before L.base 0)),DispatchSource.target_carrier]
  · rw [fend_eval,if_neg hz,ReturnCommit.commit_eval]
    change Groups.eval (SeedCommit.commit L.base) u i + ReturnCommit.extra L _ i = _
    rw [hc]
    by_cases hi : i.val < width L
    · rw [ReturnCommit.extra,dif_pos hi]
      have hw := DispatchMergeOrdinary.groups_on_work L (radius L theta) q w
        (selected_carrier L theta v |>.trans hh) (by change selected L theta v (DispatchSelector.slot L) = 1; rw [selected_flag,hs]) ⟨i.val,hi⟩ hz
      change _ + 2*u (work L ⟨i.val,hi⟩) = _
      change u (work L ⟨i.val,hi⟩) = DispatchMergeOrdinary.desired L q w ⟨i.val,hi⟩ at hw
      rw [hw,hd]
      simp only [DispatchMergeOrdinary.desired]
      have hp : persistent L ⟨i.val,hi⟩ = i := Fin.ext rfl
      rw [hp]; ring
    · have hclean := old_commit_clean L (pending L theta v) i (Nat.le_of_not_lt hi)
      simp [ReturnCommit.extra,hi,DispatchSource.target,Nat.le_of_not_lt hi,hclean]

theorem compiled_dispatch {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) (v : Vec p)
    (hh : v (SeedSlots.reg L.base 0) = 1) (hi : ReturnCommit.Stopped L v)
    (hp : v (PrepareSlots.pc (pl L) 4) = 1)
    (hd : v (NoPELayout.dret (nl L)) = Stack.encode PrepareSlots.returnWord) :
    Groups.run (groups L theta q) v = DispatchSource.target L 3 q v := by
  have he (i : Fin p) (hb : i.val < width L) := pending_stopped L theta v hi i hb
  have hs : DispatchSelector.value L (pending L theta v) = 1 := by
    have ha := DispatchSelector.active_encode L (pending L theta v) PrepareSlots.returnWord
      ((he _ (SeedSlots.reg_before L.base 0)).trans hh)
      ((he _ (PrepareSlots.pc_before (pl L) 4)).trans hp)
      ((he _ (SeedSlots.reg_before L.base 10)).trans (hi 10 (by decide)))
      ((he _ (DispatchSource.dret_before L)).trans hd)
    simpa [PrepareSlots.returnWord,Stack.top,Fin.coe_ofNat_eq_mod] using ha
  exact (compiled_on_pending L theta q v hh hs).trans
    (DispatchMergeTarget.congr L q (pending L theta v) v he)

end Coconut.DispatchMergeCommit
