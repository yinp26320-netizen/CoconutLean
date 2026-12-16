import Coconut.DispatchMergeInput

/-! The merged network executes the old finite request instructions through
its own readers, tail and caches. Only source group-table equalities are
reused: no old network trajectory or physical scale is identified with this
one. The second SAMPLE step is reached from this network's raw prefill. -/
namespace Coconut.DispatchMergePhase

open ReturnSlots DispatchMergeNetwork

/-- On the first SAMPLE profile, all other program branches are inactive.
This is a source equality for the generated merged table, for any threshold. -/
theorem first_step {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15) (c : ℚ) (n : ℕ)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) :
    Groups.run (DispatchMergeCommit.groups L theta q) (PrepareSample.first (pl L) c n) =
      SampleCommit.step (sl L) theta (PrepareSample.first (pl L) c n) := by
  have hv := PrepareSample.first_state (pl L) c n hc
  have hR := SeedCompile.state_ready_zero L.base _ 8 hv (by decide)
  have hQ := PrepareInput.quiet_control (pl L) _ 8 hv.control
    (fun k => (PrepareCompile.phase_not_old k).2.2)
  have hB : PrepareSample.first (pl L) c n (BootSampleSlots.boot (sl L)) = 0 := by
    rw [← PrepareCompile.pc_boot (pl L), PrepareData.control_pc (pl L) _ _ hv.control]
    exact if_neg (by decide)
  rw [DispatchMergeCompatible.state L theta q 8 _ hv (by decide),
    ReturnCompatible.state_off L theta _ 8 hv (by decide),
    SeedCompile.compatible L.base theta _ hv.idle hv.box hv.carrier hR
      (by simpa using SeedCompile.state_pc L.base _ 8 hv 13)
      (by simpa using SeedCompile.state_pc L.base _ 8 hv 14),
    PrepareCompile.compiled_old (pl L) theta _ hv.idle hv.box hv.carrier hR hQ,
    BootSampleCommit.step_sample (sl L) theta _ hB]

/-- Each request-prefix instruction runs in the same merged network, with
the actual current cache appended inclusively by its two reading blocks. -/
theorem pass_phase {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c theta q heps) t)
    (hh : EqualHeads L eps K c theta q heps past) (k : Fin 5) (v : Vec p)
    (hv : PrepareData.State (pl L) (PrepareSlots.phase k) v) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (network L eps K c theta q heps) past (a • pair v)).1 =
        b • pair (PrepareSource.target (pl L) k v) := by
  obtain ⟨b,hb,he⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK
    (DispatchMergeCommit.groups L theta q) past hh v hv.initialized (hv.idle 9 (by decide)) ha
  rw [DispatchMergeCompatible.state L theta q (PrepareSlots.phase k) v hv
      (by fin_cases k <;> decide),
    ReturnCompatible.state_off L theta v _ hv (by fin_cases k <;> decide),
    SeedCompile.compiled_phase L.base theta v k hv] at he
  exact ⟨b,hb,he⟩

/-- No initialized source profile or preinstalled cache is an input premise.
The result is the second source SAMPLE profile, not yet a general query. -/
theorem raw_successor {p n : ℕ} (L : Layout p) (eps K c : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c (23/100) q heps)
        (Prefill.prefill (network L eps K c (23/100) q heps) seed
          (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))) 2).hidden =
        b • pair (PrepareSample.second (pl L) c n) := by
  obtain ⟨a,ha,he⟩ := DispatchMergeInput.raw_sample_entry L eps K c q heps hK hc seed tokens ht
  have hv := PrepareSample.first_state (pl L) c n hc
  obtain ⟨b,hb,hout⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK
    (DispatchMergeCommit.groups L (23/100) q) _
    (continue_heads L eps K c (23/100) q heps seed _ 1) _
    hv.initialized (hv.idle 9 (by decide)) ha
  rw [first_step L (23/100) q c n hc] at hout
  refine ⟨b,hb,?_⟩
  rw [SampleFeedback.continue_hidden,he]
  exact hout

end Coconut.DispatchMergePhase
