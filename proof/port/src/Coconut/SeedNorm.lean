import Coconut.ScaleProfile

/-! The rational norm table is proved for every actual group of the
existing seed network. The two reader rows are included explicitly. -/
namespace Coconut.SeedNorm

open SeedSlots WaitNorm WaitProfile ScaleProfile

set_option maxHeartbeats 800000

def body {p : ℕ} (L : Layout p) (theta : ℚ) : List (Groups.Group p 2) :=
  UnifiedMask.groups (rl L) theta ++ UnifiedReady.groups (pl L).base ++
    PrepareOrdinary.groups (pl L) ++ SeedCircuit.groups L

def tailRows (N m : ℕ) : List (ℚ × ℚ) :=
  [(initialOffset m,clock12Offset m),(clock12Offset m,clockVOffset m)] ++
    List.replicate N (clockVOffset m,clockVOffset m) ++ [(clockVOffset m,finalOffset m)]
def rows (N m : ℕ) : List (ℚ × ℚ) :=
  [(initialOffset m,initialOffset m),(initialOffset m,initialOffset m)] ++ tailRows N m

theorem decomposition {p : ℕ} (L : Layout p) (theta : ℚ) :
    SeedCommit.groups L theta =
      [BootTransition.clock12Group (nl L),BootTransition.clockVGroup (nl L)] ++
        body L theta ++ [SeedCommit.commit L] := by
  simp only [SeedCommit.groups,SeedCommit.ordinary,PrepareCommit.ordinary,body,List.append_assoc]

theorem body_length {p : ℕ} (L : Layout p) (theta : ℚ) :
    (body L theta).length = 6 * width L + 46 := by
  have h := SeedCommit.fixed_groups L theta
  rw [decomposition] at h
  simp only [List.length_append,List.length_cons,List.length_nil] at h
  omega

theorem rows_length (N m : ℕ) : (rows N m).length = N + 5 := by
  simp [rows,tailRows]

theorem body_quiet {p m : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : WaitState.Waiting (sl L) m v) :
    Groups.run (body L theta) (WaitClock.clocked (sl L) v) = WaitClock.clocked (sl L) v := by
  have h := SeedWork.ordinary_wait_prefix L theta v hv (body L theta).length
  change Groups.run ((body L theta).take (body L theta).length) _ = _ at h
  simpa only [List.take_length] using h

theorem commit_wait {p m : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : WaitState.Waiting (sl L) m v) :
    Groups.eval (SeedCommit.commit L) (WaitClock.clocked (sl L) v) = WaitClock.step (sl L) v := by
  have h := SeedSuppression.compiled_wait L theta v hv
  rw [decomposition,Groups.run_append,Groups.run_append] at h
  simp only [Groups.run,BootTransition.clock12_eval,BootTransition.clockV_eval,WaitClock.stages] at h
  rwa [body_quiet L theta v hv] at h

theorem tail_trace {p m : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : WaitState.Waiting (sl L) m v) (X : ℝ)
    (hn : squareSum v = X + (initialOffset m : ℝ)) :
    trace (SeedCommit.groups L theta) v =
      (tailRows (body L theta).length m).map (row X) := by
  obtain ⟨h12,hV,hF⟩ := block_norms (sl L) v hv X hn
  rw [decomposition,trace_append,trace_append]
  simp only [trace,Groups.run_append,Groups.run,BootTransition.clock12_eval,BootTransition.clockV_eval,WaitClock.stages]
  rw [trace_quiet (body L theta) _ (fun n => SeedWork.ordinary_wait_prefix L theta v hv n),body_quiet L theta v hv,
    commit_wait L theta v hv,hn,h12,hV,hF]
  simp [tailRows,row,List.map_replicate]

theorem complete_trace {p m : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : WaitState.Waiting (sl L) m v) (X : ℝ)
    (hn : squareSum v = X + (initialOffset m : ℝ)) :
    [(squareSum v,squareSum v),(squareSum v,squareSum v)] ++ trace (SeedCommit.groups L theta) v =
      (rows (body L theta).length m).map (row X) := by
  rw [tail_trace L theta v hv X hn,hn]
  rfl

end Coconut.SeedNorm
