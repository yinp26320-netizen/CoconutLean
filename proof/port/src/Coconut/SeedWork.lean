import Coconut.SeedWait
import Mathlib.Tactic.IntervalCases

/-! Each prefix of the seven-instruction source circuit writes only its
own compiler slots. In READY/WAIT those slots are zero even before Fend. -/
namespace Coconut.SeedWork

open SeedSlots SeedCircuit

set_option maxHeartbeats 1600000

theorem source_prefix {p : ℕ} (L : Layout p) (v : Vec p) (w : Fin 7 → ℝ) (n : ℕ) :
    run L ((program L).take n) v w = fun j => if j.val < n then calculated L v j else w j := by
  by_cases hn : n ≤ 7
  · interval_cases n <;> funext j <;> fin_cases j <;>
      simp [program, run, eval, clipped, positive, chosen, inhibit, calculated] <;> ring_nf
  · have hl : (program L).length ≤ n := by simp [program]; omega
    rw [List.take_of_length_le hl, program_calculated]
    funext j
    rw [if_pos (by have := j.isLt; omega)]

theorem compiled_prefix {p : ℕ} (L : Layout p) (v : Vec p) (n : ℕ) :
    Groups.run ((SeedCircuit.groups L).take n) v =
      pack L v (fun j => if j.val < n then calculated L v j else v (work L j)) := by
  conv_lhs => rw [← pack_self L v]
  rw [SeedCircuit.groups, ← List.map_take, compile_run, source_prefix]

theorem prefix_before {p : ℕ} (L : Layout p) (v : Vec p) (n : ℕ) (i : Fin p) (hi : i.val < start L) :
    Groups.run ((SeedCircuit.groups L).take n) v i = v i := by
  rw [compiled_prefix, pack_before L v _ i hi]

theorem prefix_suppressed {p : ℕ} (L : Layout p) (v : Vec p) (n : ℕ) (hb : WaitClock.Box v)
    (hh : v (reg L 0) = 1) (hm : (v (ready L) = 1 ∧ v (reg L 10) = 0) ∨ v (reg L 10) = 1)
    (hw : WaitClock.Clean (sl L) v) : Groups.run ((SeedCircuit.groups L).take n) v = v := by
  rw [compiled_prefix, SeedSuppression.calculated_zero L v hb hh hm]
  have hz (j : Fin 7) : v (work L j) = 0 := hw _ (by rw [work_index]; change width L ≤ 3 * width L + 10 + j.val; omega)
  simp only [Pi.zero_apply, hz, ite_self]
  simpa only [hz] using pack_self L v

theorem ordinary_wait_prefix {p m : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : WaitState.Waiting (sl L) m v) (n : ℕ) :
    Groups.run ((UnifiedMask.groups (rl L) theta ++ UnifiedReady.groups (pl L).base ++
      PrepareOrdinary.groups (pl L) ++ SeedCircuit.groups L).take n) (WaitClock.clocked (sl L) v) =
        WaitClock.clocked (sl L) v := by
  rw [List.take_append, Groups.run_append, PrepareCompile.ordinary_wait_prefix (pl L) theta v hv]
  apply prefix_suppressed
  · exact WaitClock.clocked_box (sl L) v hv.box hv.waiting (WaitState.waiting_clock_bounds (sl L) m v hv)
  · simpa [WaitClock.clocked_reg] using hv.carrier
  · apply Or.inr; simpa [WaitClock.clocked_reg] using hv.waiting
  · exact WaitClock.clocked_clean (sl L) v hv.clean

end Coconut.SeedWork
