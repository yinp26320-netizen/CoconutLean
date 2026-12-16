import Coconut.DispatchMergeSeedPhase

/-! READY and WAIT retain their actual source semantics inside the merged
network. Both interfaces use this network's own caches and unchanged group
table, including the current inclusive writes of the two reading blocks.
No cache or physical scale from an earlier network is transported. -/
namespace Coconut.DispatchMergeReadyPhase

open ReturnSlots DispatchMergeNetwork

/-- The one-hot READY branch disables DISPATCH and runs the compiled reset. -/
theorem pass_ready {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta q heps) t)
    (hh : EqualHeads L eps K c theta q heps past) (m : ℕ) (v : Vec p)
    (hv : ReadyNetwork.Prepared (rl L) m v) (hb : WaitClock.Box v)
    (hf : PrepareData.Control (pl L) v 7) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (network L eps K c theta q heps) past (a • pair v)).1 =
        b • pair (ReadyReset.reset (rl L) v) := by
  have hd : v (PrepareSlots.pc (pl L) 4) = 0 := by
    rw [PrepareData.control_pc (pl L) v 7 hf]
    exact if_neg (by decide)
  obtain ⟨b,hpos,he⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK
    (DispatchMergeCommit.groups L theta q) past hh v hv.initialized hv.capture_zero ha
  rw [DispatchMergeCompatible.off L theta q v hb hv.initialized hv.carrier hd (Or.inl hv.waiting),
    ReturnCompatible.ready_off L theta v hv hb hf,
    SeedSuppression.compiled_ready L.base theta v hb hv.carrier hv.branch hv.waiting hv.clock] at he
  exact ⟨b,hpos,he⟩

/-- The actual WAIT branch executes the proved updated-clock source step. -/
theorem pass_wait {p t m : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta q heps) t)
    (hh : EqualHeads L eps K c theta q heps past) (v : Vec p)
    (hv : WaitState.Waiting (sl L) m v) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (network L eps K c theta q heps) past (a • pair v)).1 =
        b • pair (WaitClock.step (sl L) v) := by
  obtain ⟨b,hb,he⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK
    (DispatchMergeCommit.groups L theta q) past hh v hv.ready hv.capture ha
  rw [DispatchMergeCompatible.waiting L theta q v hv,
    ReturnCompatible.wait_off L theta v hv,
    SeedSuppression.compiled_wait L.base theta v hv] at he
  exact ⟨b,hb,he⟩

end Coconut.DispatchMergeReadyPhase
