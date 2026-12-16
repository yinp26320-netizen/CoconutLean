import Coconut.UnifiedCommit

/-! Source compatibility of the actual unified group list, with no changes
to the old networks or their cache types. The bridges are logical equalities. -/
namespace Coconut.UnifiedCompile

open ReadySlots SampleSlots WaitClock

theorem old_before {p : ℕ} (L : SampleSlots.Layout p) (xs : List (SampleOrdinary.Instruction p)) (v : Vec p)
    (i : Fin p) (hi : i.val < NoPELayout.workStart L.base) :
    Groups.run (xs.map (SampleOrdinary.compile L)) v i = v i := by
  have he := SampleOrdinary.compile_run L xs v (fun j => v (SampleSlots.work L j))
  rw [SampleSlots.pack_self] at he
  rw [he, SampleSlots.pack_before L v _ i hi]

theorem old_formula {p : ℕ} (L : UnifiedSlots.Layout p) (theta : ℚ) (v : Vec p) :
    let z := clocked L.base.base v
    let y := Groups.run ((UnifiedMask.instructions L.base theta).map (SampleOrdinary.compile L.base.base)) z
    Groups.run (BootSampleCommit.groups L.base.base theta) v =
      BootSampleCommit.finish L.base.base z (fun j => y (SampleSlots.work L.base.base j)) := by
  dsimp only
  have hs : BootSampleCommit.groups L.base.base theta =
      [BootTransition.clock12Group L.base.base.base, BootTransition.clockVGroup L.base.base.base] ++
      ((UnifiedMask.instructions L.base theta).map (SampleOrdinary.compile L.base.base)) ++ [BootSampleCommit.commit L.base.base] := by
    simp [BootSampleCommit.groups, UnifiedMask.instructions, List.append_assoc]
  rw [hs, Groups.run_append, Groups.run_append]
  simp only [Groups.run, BootTransition.clock12_eval, BootTransition.clockV_eval, stages, BootSampleCommit.commit_eval]
  have he := UnifiedCommit.finish_congr L
    (Groups.run ((UnifiedMask.instructions L.base theta).map (SampleOrdinary.compile L.base.base)) (clocked L.base.base v))
    (clocked L.base.base v)
    (fun i hi => old_before L.base.base (UnifiedMask.instructions L.base theta) (clocked L.base.base v) i hi)
    (fun j => Groups.run ((UnifiedMask.instructions L.base theta).map (SampleOrdinary.compile L.base.base))
      (clocked L.base.base v) (SampleSlots.work L.base.base j)) (fun _ => 0)
  simpa only [UnifiedCommit.finish_off] using he

theorem equals_old {p : ℕ} (L : UnifiedSlots.Layout p) (theta : ℚ) (v : Vec p)
    (hr : clocked L.base.base v (ready L.base) = 0)
    (hI : clocked L.base.base v (reg L.base.base 10) = 0)
    (hg : ∀ i, ReadyOrdinary.gate L.base (clocked L.base.base v) i = 0) :
    Groups.run (UnifiedCommit.groups L theta) v = Groups.run (BootSampleCommit.groups L.base.base theta) v := by
  rw [UnifiedCommit.compiled_formula, old_formula]
  have hg' : ReadyOrdinary.gate L.base (clocked L.base.base v) = fun _ => 0 := funext hg
  rw [hg', UnifiedCommit.finish_off, UnifiedMask.groups, UnifiedMask.run_off L.base _ _ hr hI]

theorem clocked_idle {p : ℕ} (L : SampleSlots.Layout p) (v : Vec p) (hv : SampleCommit.Idle L v) :
    clocked L v = v := by
  rw [← stages, SampleCommit.clock12_idle L v hv, SampleCommit.clockV_idle L v hv]

theorem compiled_old {p : ℕ} (L : UnifiedSlots.Layout p) (theta : ℚ) (v : Vec p)
    (hv : SampleCommit.Idle L.base.base v) (hb : Box v) (hh : v (reg L.base.base 0) = 1)
    (hr : v (ready L.base) = 0) :
    Groups.run (UnifiedCommit.groups L theta) v = BootSampleCommit.step L.base.base theta v := by
  rw [equals_old L theta v (by rw [clocked_idle _ v hv]; exact hr)
    (by rw [clocked_idle _ v hv]; exact hv 10 (by decide))
    (fun i => by rw [clocked_idle _ v hv]; exact UnifiedReady.gate_off L.base v i hb hh hr (hv 10 (by decide))),
    BootSampleCommit.compiled_step _ theta v hh hv]

theorem clocked_ready_box {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (hb : Box v)
    (hI : v (reg L.base 10) = 0) (ht : v (reg L.base 11) = 0) : Box (clocked L.base v) := by
  have h1 : z1 L.base v = 0 := by simp [z1, hI, ht, relu]
  have h2 : z2 L.base v = 0 := by simp [z2, hI, ht, relu]
  have hn : next L.base v = 0 := by simp [next, ht, h1, h2, relu]
  intro i
  simp only [clocked, h1, h2, hn]
  split_ifs <;> first | exact hb i | norm_num

theorem compiled_ready {p : ℕ} (L : UnifiedSlots.Layout p) (theta : ℚ) (v : Vec p)
    (hb : Box v) (hh : v (reg L.base.base 0) = 1) (hr : v (ready L.base) = 1)
    (hI : v (reg L.base.base 10) = 0) (ht : v (reg L.base.base 11) = 0) :
    Groups.run (UnifiedCommit.groups L theta) v = ReadyReset.reset L.base v := by
  have hc := clocked_ready_box L.base v hb hI ht
  have hrc : clocked L.base.base v (ready L.base) = 1 := by
    rw [ReadyCommit.clocked_high L.base v (ready L.base)
      (le_trans (by decide) (control_range L.base ⟨7, by have := L.base.base.controls_ge; omega⟩).1)]
    exact hr
  rw [UnifiedCommit.compiled_formula]
  have hw : (fun j => Groups.run (UnifiedMask.groups L.base theta) (clocked L.base.base v) (SampleSlots.work L.base.base j)) =
      fun _ => 0 := by
    funext j
    exact UnifiedMask.groups_suppressed_work L.base theta _ hc
      (Or.inl ⟨hrc, by simpa [clocked_reg] using hI⟩) j
  rw [hw, UnifiedCommit.finish_ready, ← ReadyCommit.compiled_formula, ReadyCommit.compiled_ready L.base v hh hr hI ht]

theorem compiled_wait {p m : ℕ} (L : UnifiedSlots.Layout p) (theta : ℚ) (v : Vec p)
    (hv : WaitState.Waiting L.base.base m v) :
    Groups.run (UnifiedCommit.groups L theta) v = step L.base.base v := by
  have ht := WaitState.waiting_clock_bounds L.base.base m v hv
  have hb := clocked_box L.base.base v hv.box hv.waiting ht
  have hh : clocked L.base.base v (reg L.base.base 0) = 1 := by simpa [clocked_reg] using hv.carrier
  have hI : clocked L.base.base v (reg L.base.base 10) = 1 := by simpa [clocked_reg] using hv.waiting
  rw [UnifiedCommit.compiled_formula]
  have hw : (fun j => Groups.run (UnifiedMask.groups L.base theta) (clocked L.base.base v) (SampleSlots.work L.base.base j)) =
      fun _ => 0 := by funext j; exact UnifiedMask.groups_suppressed_work L.base theta _ hb (Or.inr hI) j
  have hg : ReadyOrdinary.gate L.base (clocked L.base.base v) = fun _ => 0 := by
    funext i; exact ReadyOrdinary.gate_wait L.base _ i hb hh hI
  rw [hw, hg, UnifiedCommit.finish_off]
  exact WaitCompile.commit_clocked L.base.base v

theorem ordinary_wait_prefix {p m : ℕ} (L : UnifiedSlots.Layout p) (theta : ℚ) (v : Vec p)
    (hv : WaitState.Waiting L.base.base m v) (k : ℕ) :
    Groups.run ((UnifiedMask.groups L.base theta ++ UnifiedReady.groups L).take k) (clocked L.base.base v) = clocked L.base.base v := by
  have ht := WaitState.waiting_clock_bounds L.base.base m v hv
  have hb := clocked_box L.base.base v hv.box hv.waiting ht
  have hh : clocked L.base.base v (reg L.base.base 0) = 1 := by simpa [clocked_reg] using hv.carrier
  have hI : clocked L.base.base v (reg L.base.base 10) = 1 := by simpa [clocked_reg] using hv.waiting
  have hw := clocked_clean L.base.base v hv.clean
  rw [List.take_append, Groups.run_append]
  simp only [UnifiedMask.groups, UnifiedReady.groups, ← List.map_take]
  rw [UnifiedMask.run_suppressed_clean L.base _ _ hb (Or.inr hI) hw,
    UnifiedReady.run_wait_clean L _ _ hb hh hI hw]

theorem ordinary_wait_physical {p m : ℕ} (L : UnifiedSlots.Layout p) (theta eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (v : Vec p) (hv : WaitState.Waiting L.base.base m v)
    (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      Groups.runBlocks eps K ((UnifiedMask.groups L.base theta ++ UnifiedReady.groups L).take k)
        (a • pair (clocked L.base.base v)) = b • pair (clocked L.base.base v) := by
  have hp : 0 < p := lt_of_lt_of_le (by decide : 0 < 6) L.base.base.base.base.reader.base.room
  refine ⟨_, Groups.runScale_pos eps K heps hK
    ((UnifiedMask.groups L.base theta ++ UnifiedReady.groups L).take k) ha (clocked L.base.base v), ?_⟩
  rw [Groups.runBlocks_pair hp eps K heps hK _ ha, ordinary_wait_prefix L theta v hv k]

end Coconut.UnifiedCompile
