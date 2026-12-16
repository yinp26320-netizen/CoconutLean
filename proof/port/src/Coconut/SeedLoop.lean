import Coconut.SeedNetwork

/-! Induction over encoded counter length verifies repeated execution of
one fixed POP/HALVE instruction. The counter is stored data, not a runtime
argument of the network; loop termination is the actual empty-stack test. -/
namespace Coconut.SeedLoop

open SeedSlots SeedSource

noncomputable def run {p : ℕ} (L : Layout p) (v : Vec p) : ℕ → Vec p
  | 0 => v
  | k + 1 => advance L (run L v k)

theorem invariant {p m k j : ℕ} (L : Layout p) (v : Vec p)
    (hv : PrepareData.State (pl L) 14 v) (hc : v (counter L) = SeedCounter.code m)
    (hs : v (seedprep L) = WaitClock.seed j) (hk : k ≤ m) :
    PrepareData.State (pl L) 14 (run L v k) ∧
    run L v k (counter L) = SeedCounter.code (m - k) ∧
    run L v k (seedprep L) = WaitClock.seed (j + k) := by
  induction k with
  | zero => simpa [run] using And.intro hv (And.intro hc hs)
  | succ k ih =>
    obtain ⟨hv',hc',hs'⟩ := ih (by omega)
    have he : m - k = (m - (k + 1)) + 1 := by omega
    rw [he] at hc'
    refine ⟨advance_state L _ hv' hc', ?_, ?_⟩
    · rw [run, advance, assign_counter, hc', SeedCounter.pop]
    · rw [run, advance, assign_seed, hs', show j + (k + 1) = (j + k) + 1 by omega, WaitClock.seed_succ]

theorem assign_query {p : ℕ} (L : Layout p) (v : Vec p) (q : Fin 15) (s z : ℝ) :
    assign L q s z v (ReadySlots.qprep (rl L)) = v (ReadySlots.qprep (rl L)) := by
  apply assign_other L q s z v _ (ReadySlots.qprep_before _)
    (NoPELayout.digital_ne_analog _ _ _).symm _ (PrepareData.analog_not_control _ _)
  intro he; have h := congrArg Fin.val he
  change NoPELayout.analogStart (nl L) + 26 = NoPELayout.analogStart (nl L) + 27 at h
  omega

theorem assign_shadow {p : ℕ} (L : Layout p) (v : Vec p) (q : Fin 15) (s z : ℝ) (j : Fin 6) :
    assign L q s z v (PrepareSlots.shadow (pl L) j) = v (PrepareSlots.shadow (pl L) j) := by
  exact assign_other L q s z v _ (PrepareSlots.shadow_before _ _)
    (NoPELayout.digital_ne_shadow _ _ _).symm (NoPELayout.shadow_ne_analog _ _ _) (PrepareData.shadow_not_control _ _)

theorem run_query {p : ℕ} (L : Layout p) (v : Vec p) (k : ℕ) :
    run L v k (ReadySlots.qprep (rl L)) = v (ReadySlots.qprep (rl L)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, advance, assign_query, ih]

theorem run_shadow {p : ℕ} (L : Layout p) (v : Vec p) (k : ℕ) (j : Fin 6) :
    run L v k (PrepareSlots.shadow (pl L) j) = v (PrepareSlots.shadow (pl L) j) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, advance, assign_shadow, ih]

theorem prepared {p m j : ℕ} (L : Layout p) (v : Vec p)
    (hv : PrepareData.State (pl L) 14 v) (hc : v (counter L) = SeedCounter.code m)
    (hs : v (seedprep L) = WaitClock.seed j)
    (hq : 0 ≤ v (ReadySlots.qprep (rl L)) ∧ v (ReadySlots.qprep (rl L)) ≤ 1 / 4) :
    ReadyNetwork.Prepared (rl L) (j + m) (finish L (run L v m)) ∧
    WaitClock.Box (finish L (run L v m)) := by
  obtain ⟨ha,_,hz⟩ := invariant L v hv hc hs (le_refl m)
  have hf := finish_state L _ ha
  refine ⟨⟨hf.initialized, hf.carrier, ?_, hf.idle 10 (by decide), hf.idle 9 (by decide), hf.idle 11 (by decide), ?_, ?_, ?_⟩, hf.box⟩
  · rw [← PrepareCompile.pc_ready (pl L), PrepareData.control_pc (pl L) _ _ hf.control]; simp
  · simpa only [finish, assign_query, run_query] using hq
  · exact (assign_seed L 7 _ _ _).trans hz
  · intro i _; exact hf.box i

end Coconut.SeedLoop
