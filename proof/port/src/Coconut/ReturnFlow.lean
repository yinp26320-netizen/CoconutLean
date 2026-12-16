import Coconut.ReturnCommit

/-! The two phase transitions close at the source/ordinary-table boundary.
Clock stopping, initialized cleanup, caller restoration and the next PC are
conclusions of the actual matrices. Raw reachability for a new full network
is deliberately not asserted here. -/
namespace Coconut.ReturnFlow

open ReturnSlots ReturnOrdinary ReturnCommit

theorem target_stopped {p : ℕ} (L : Layout p) (k : Fin 2) (v : Vec p) :
    Stopped L (ReturnSource.target (pl L) k v) := by
  intro j hj
  let q : Fin 24 := ⟨j.val,by have := j.isLt; omega⟩
  change ReturnSource.target (pl L) k v (ReturnSource.reg (pl L) q) = 0
  have hq : 10 ≤ q.val ∧ q.val ≤ 14 := hj
  by_cases hk : k = 0
  · rw [hk,ReturnSource.capture_reg (pl L) v q]
    simp [Fin.ext_iff,Fin.coe_ofNat_eq_mod,show q.val ≠ 0 from by omega,
      show q.val ≠ 6 from by omega,show q.val ≠ 17 from by omega,show q.val ≠ 18 from by omega]
  · have hk1 : k = 1 := by fin_cases k <;> simp_all
    rw [hk1,ReturnRows.restore_reg (pl L) v q]
    simp [Fin.ext_iff,Fin.coe_ofNat_eq_mod,show q.val ≠ 0 from by omega,
      show q.val ≠ 6 from by omega,show q.val ≠ 7 from by omega,
      show q.val ≠ 19 from by omega,show q.val ≠ 20 from by omega]

theorem capture_flags {p : ℕ} (L : Layout p) (v : Vec p) (hh : v (SeedSlots.reg L.base 0) = 1) :
    ∀ j : Fin 2, ReturnSource.target (pl L) 0 v (flag L j) = if j = 1 then 1 else 0 := by
  intro j
  change ReturnSource.target (pl L) 0 v (PrepareSlots.pc (pl L) (ReturnSource.phase j)) = _
  rw [ReturnSource.target_pc]
  fin_cases j <;> simp [ReturnSource.phase,ReturnSource.successor,show v (ReturnSource.reg (pl L) 0) = 1 from hh]

theorem restored_stacks {p : ℕ} (L : Layout p) (v : Vec p) :
    ReturnSource.target (pl L) 1 (ReturnSource.target (pl L) 0 v) (NoPELayout.dconst (nl L)) =
      v (PrepareSlots.shadow (pl L) 0) ∧
    ReturnSource.target (pl L) 1 (ReturnSource.target (pl L) 0 v) (NoPELayout.dret (nl L)) =
      v (PrepareSlots.shadow (pl L) 1) := by
  exact ⟨ReturnRows.restored_saved (pl L) v 0,ReturnRows.restored_saved (pl L) v 1⟩

theorem two_steps {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1) (hc : Stopped L v)
    (hf : ∀ j : Fin 2, v (flag L j) = if j = 0 then 1 else 0) :
    Groups.run (ReturnCommit.groups L theta) (Groups.run (ReturnCommit.groups L theta) v) =
      ReturnSource.target (pl L) 1 (ReturnSource.target (pl L) 0 v) := by
  rw [compiled_active L theta 0 v hv hh hc hf]
  apply compiled_active L theta 1
  · exact ReturnSource.target_box (pl L) 0 v hv
  · exact (ReturnRows.target_carrier (pl L) 0 v).trans hh
  · exact target_stopped L 0 v
  · exact capture_flags L v hh

theorem dispatched {p : ℕ} (L : Layout p) (v : Vec p) (hh : v (SeedSlots.reg L.base 0) = 1)
    (j : Fin 15) :
    ReturnSource.target (pl L) 1 (ReturnSource.target (pl L) 0 v) (PrepareSlots.pc (pl L) j) =
      if j = 4 then 1 else 0 := by
  rw [ReturnSource.target_pc,ReturnRows.target_carrier]
  simp [ReturnSource.successor,show v (ReturnSource.reg (pl L) 0) = 1 from hh]

end Coconut.ReturnFlow
