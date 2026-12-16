import Coconut.DispatchMergePhysical
import Coconut.DispatchMergeInput

/-! The actual raw prefill of the merged network supplies its own scale
invariant. The gain and radius come from the new fixed merged table; no
initial-scale hypothesis or old-network physical execution is reused. -/
namespace Coconut.DispatchMergeRawBudget

open ReturnSlots DispatchMergeBudget ScaleBounds

set_option maxHeartbeats 800000

theorem initialized_scale {p : ℕ} (L : Layout p) (eps c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (token : BosProtocol.Token) (n : ℕ) :
    let K := gain L theta eps q
    let v := BosBounds.profile (nl L).base.reader.base token n
    let a := nextScale eps K (Initialization.matrix (nl L).base c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0
      (BosBounds.kappa p eps K n) v
    Invariant p (bound L theta q : ℝ) a ∧ a⁻¹^2 ≤ 2 := by
  dsimp only
  let g : Groups.Group p 0 := ⟨Initialization.matrix (nl L).base c,0,0⟩
  let v := BosBounds.profile (nl L).base.reader.base token n
  have hp : 0 < p := by have := (nl L).base.room; omega
  have hb : (1 : ℝ) ≤ bound L theta q := by exact_mod_cast bound_one L theta q
  have he := (BosBounds.profile_energy_interval (nl L).base.reader.base token n).2
  have hk := gain_pos L theta eps q heps
  have ha := BosBounds.kappa_pos (p := p) heps hk n
  have hr := BosBounds.kappa_inverse_lt_one (nl L).base.reader.base heps (reader_budget L theta eps q heps) n
  change (BosBounds.kappa p eps (gain L theta eps q) n)⁻¹^2 < 1 at hr
  have hg : Groups.eval g v = BootTransition.profile (nl L) c (BosRead.fingerprint n) false := by
    change source _ _ _ _ = _
    rw [Initialization.source_eq,InitProtocol.update_profile]
    rfl
  have hw := UnifiedInput.profile_box (sl L) c _ false hc (UnifiedInput.fingerprint_box n)
  have hew : energy (Groups.eval g v) ≤ 1 := by
    rw [hg]
    simpa using energy_bound hp (R := 1) (by norm_num) _ (fun i => abs_le.mpr (hw i))
  have hi := ScaleBudget.inverse_energy (bound_one L theta q) heps g v (by dsimp only [v] at *; nlinarith)
    ha (by nlinarith)
  change (nextScale eps (gain L theta eps q) g.A g.C g.D (BosBounds.kappa p eps (gain L theta eps q) n) v)⁻¹^2 ≤ _ at hi
  have hout : (nextScale eps (gain L theta eps q) g.A g.C g.D (BosBounds.kappa p eps (gain L theta eps q) n) v)⁻¹^2 ≤ 2 := by
    linarith
  refine ⟨⟨nextScale_pos heps hk _ _ _ ha _,?_,by change _ ≤ 4*(bound L theta q : ℝ)^2; nlinarith⟩,hout⟩
  rw [nextScale_inverse_square heps hk _ _ _ ha]
  have hh : Groups.eval g v (SeedSlots.reg L.base 0) = 1 := by
    rw [hg]
    exact BootTransition.profile_front (nl L) c _ false 0
  have hlow := carrier_energy (SeedSlots.reg L.base 0) _ hh
  exact hlow.trans (le_add_of_nonneg_right (mul_nonneg (ScaleBudget.coefficients (bound_one L theta q) heps).1
    (add_nonneg (energy_nonneg _) (mul_nonneg (by exact_mod_cast heps.le) (sq_nonneg _)))))

theorem prefill {p n : ℕ} (L : Layout p) (eps c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ a : ℝ, Invariant p (bound L theta q : ℝ) a ∧ a⁻¹^2 ≤ 2 ∧
      (Prefill.prefill (DispatchMergeNetwork.network L eps (gain L theta eps q) c theta q heps) seed
        (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))).hidden =
      a • pair (BootTransition.profile (nl L) c (BosRead.fingerprint n) true) := by
  have hk := gain_pos L theta eps q heps
  have he := BootSampleNetwork.prefill_tail (sl L) eps (gain L theta eps q) c heps hk
    (DispatchMergeCommit.groups L theta q) seed tokens ht
  dsimp only at he
  have hi := (initialized_scale L eps c theta q heps hc (tokens (Fin.last n)) n).1
  have hv := UnifiedInput.profile_box (sl L) c _ false hc (UnifiedInput.fingerprint_box n)
  have hw := UnifiedInput.profile_box (sl L) c _ true hc (UnifiedInput.fingerprint_box n)
  have hh := BootTransition.profile_front (nl L) c (BosRead.fingerprint n) false 0
  have hg := DispatchMergeInput.run_boot L theta q c _ hc (UnifiedInput.fingerprint_box n)
  have hin := prefix_invariant L theta eps q heps _ hv hh hi (DispatchMergeCommit.groups L theta q).length
  simp only [List.take_length] at hin
  have hcmt := commit_bound L theta eps q heps _ hv hh (by rwa [hg]) hi
  rw [hg] at he
  exact ⟨_,hin,hcmt,he⟩

end Coconut.DispatchMergeRawBudget
