import Coconut.DispatchMergePhase

/-! The seed-counter instructions execute in the merged network itself.
Its actual two readers and own caches precede the unchanged merged tail.
Only proved source group-table equalities are reused from earlier modules;
no old network trajectory, gain, or physical scale is transported. -/
namespace Coconut.DispatchMergeSeedPhase

open ReturnSlots DispatchMergeNetwork

/-- The setup instruction writes the fixed counter and enters SEED_LOOP. -/
theorem pass_setup {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta q heps) t)
    (hh : EqualHeads L eps K c theta q heps past) (v : Vec p)
    (hv : PrepareData.State (pl L) 13 v) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (network L eps K c theta q heps) past (a • pair v)).1 =
        b • pair (SeedSource.setup L.base v) := by
  obtain ⟨b,hb,he⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK
    (DispatchMergeCommit.groups L theta q) past hh v hv.initialized (hv.idle 9 (by decide)) ha
  rw [DispatchMergeCompatible.state L theta q 13 v hv (by decide),
    ReturnCompatible.state_off L theta v 13 hv (by decide),
    SeedCompile.compiled_setup L.base theta v hv] at he
  exact ⟨b,hb,he⟩

/-- A nonempty legal counter is decremented while the seed is halved. -/
theorem pass_advance {p t m : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta q heps) t)
    (hh : EqualHeads L eps K c theta q heps past) (v : Vec p)
    (hv : PrepareData.State (pl L) 14 v)
    (hn : v (SeedSlots.counter L.base) = SeedCounter.code (m+1)) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (network L eps K c theta q heps) past (a • pair v)).1 =
        b • pair (SeedSource.advance L.base v) := by
  obtain ⟨b,hb,he⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK
    (DispatchMergeCommit.groups L theta q) past hh v hv.initialized (hv.idle 9 (by decide)) ha
  rw [DispatchMergeCompatible.state L theta q 14 v hv (by decide),
    ReturnCompatible.state_off L theta v 14 hv (by decide),
    SeedCompile.compiled_advance L.base theta v hv hn] at he
  exact ⟨b,hb,he⟩

/-- A zero counter takes the actual finish branch and enters READY. -/
theorem pass_finish {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta q heps) t)
    (hh : EqualHeads L eps K c theta q heps past) (v : Vec p)
    (hv : PrepareData.State (pl L) 14 v)
    (hn : v (SeedSlots.counter L.base) = 0) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (network L eps K c theta q heps) past (a • pair v)).1 =
        b • pair (SeedSource.finish L.base v) := by
  obtain ⟨b,hb,he⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK
    (DispatchMergeCommit.groups L theta q) past hh v hv.initialized (hv.idle 9 (by decide)) ha
  rw [DispatchMergeCompatible.state L theta q 14 v hv (by decide),
    ReturnCompatible.state_off L theta v 14 hv (by decide),
    SeedCompile.compiled_finish L.base theta v hv hn] at he
  exact ⟨b,hb,he⟩

end Coconut.DispatchMergeSeedPhase
