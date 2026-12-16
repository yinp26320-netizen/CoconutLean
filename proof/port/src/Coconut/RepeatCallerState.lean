import Coconut.DispatchMergeDispatchEntry
import Coconut.DispatchSource

/-! A pure domain bridge for the fixed repeated literal caller. Selecting
the already implemented request-write label phase 0 (PC9) yields that
instruction's State domain. This does not identify PC9 as a recovery state
of the paper's general caller, and does not execute the next instruction. -/
namespace Coconut.RepeatCallerState

open ReturnSlots

theorem target_idle {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p)
    (hv : SampleCommit.Idle (sl L) v) :
    SampleCommit.Idle (sl L) (DispatchSource.target L 3 q v) := by
  intro j hj
  change DispatchSource.target L 3 q v (ReturnSource.reg (pl L) ⟨j.val,by omega⟩) = 0
  rw [DispatchSource.target_reg]
  exact hv j hj

theorem target_bit {p : ℕ} (L : Layout p) (q : Fin 15) (v : Vec p) :
    DispatchSource.target L 3 q v (SampleSlots.bit (sl L)) = v (SampleSlots.bit (sl L)) := by
  apply DispatchSource.target_keeps L 3 q v _ (SampleSlots.bit_before (sl L))
    (NoPELayout.digital_ne_analog _ _ _).symm (PrepareData.analog_not_control (pl L) _)

/-- The destination control comes from the implemented target matrix;
there is no premise specifying the old PC or a correct-label predicate. -/
theorem target_state {p : ℕ} (L : Layout p) (v : Vec p)
    (hb : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v)
    (hh : v (SeedSlots.reg L.base 0) = 1) (hi : SampleCommit.Idle (sl L) v)
    (hd : v (NoPELayout.dret (nl L)) = Stack.encode PrepareSlots.returnWord)
    (hbit : 0 ≤ v (SampleSlots.bit (sl L)) ∧ v (SampleSlots.bit (sl L)) ≤ 1) :
    PrepareData.State (pl L) (PrepareSlots.phase 0)
        (DispatchSource.target L 3 (PrepareSlots.phase 0) v) ∧
      DispatchSource.target L 3 (PrepareSlots.phase 0) v (NoPELayout.dret (nl L)) = 0 := by
  refine ⟨⟨DispatchSource.target_box L 3 (PrepareSlots.phase 0) [] v hb hh hd,
    DispatchSource.target_ready L 3 (PrepareSlots.phase 0) v hr,
    (DispatchSource.target_carrier L 3 (PrepareSlots.phase 0) v).trans hh,
    target_idle L (PrepareSlots.phase 0) v hi,
    DispatchSource.target_clean L 3 (PrepareSlots.phase 0) v,
    DispatchSource.target_control L 3 (PrepareSlots.phase 0) v hh,?_⟩,?_⟩
  · rw [target_bit]
    exact hbit
  · exact DispatchSource.pop L 3 (PrepareSlots.phase 0) [] v hh hd

end Coconut.RepeatCallerState
