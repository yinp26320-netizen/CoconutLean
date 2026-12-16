import Coconut.ReturnPhysical
import Coconut.ReturnInput

/-! Raw prompt prefill supplies the scale invariant, rather than requiring
it as an external initialization assumption. All parameters remain fixed. -/
namespace Coconut.ReturnRawBudget

open ReturnSlots ReturnBudget ScaleBounds

set_option maxHeartbeats 800000

theorem initialized_scale {p : ℕ} (L : Layout p) (eps c theta : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (token : BosProtocol.Token) (n : ℕ) :
    let K := gain L theta eps
    let v := BosBounds.profile (nl L).base.reader.base token n
    let a := nextScale eps K (Initialization.matrix (nl L).base c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 (BosBounds.kappa p eps K n) v
    Invariant p (bound L theta : ℝ) a ∧ a⁻¹^2 ≤ 2 := by
  dsimp only
  let g : Groups.Group p 0 := ⟨Initialization.matrix (nl L).base c,0,0⟩
  let v := BosBounds.profile (nl L).base.reader.base token n
  have hp : 0 < p := by have := (nl L).base.room; omega
  have hb : (1 : ℝ) ≤ bound L theta := by exact_mod_cast bound_one L theta
  have he := (BosBounds.profile_energy_interval (nl L).base.reader.base token n).2
  have hk := gain_pos L theta eps heps
  have ha := BosBounds.kappa_pos (p := p) heps hk n
  have hr := BosBounds.kappa_inverse_lt_one (nl L).base.reader.base heps (ScaleBudget.reader_budget (bound_one L theta) heps) n
  change (BosBounds.kappa p eps (gain L theta eps) n)⁻¹^2 < 1 at hr
  have hg : Groups.eval g v = BootTransition.profile (nl L) c (BosRead.fingerprint n) false := by
    change source _ _ _ _ = _
    rw [Initialization.source_eq,InitProtocol.update_profile]
    rfl
  have hw := UnifiedInput.profile_box (sl L) c _ false hc (UnifiedInput.fingerprint_box n)
  have hew : energy (Groups.eval g v) ≤ 1 := by
    rw [hg]
    simpa using energy_bound hp (R := 1) (by norm_num) _ (fun i => abs_le.mpr (hw i))
  have hi := ScaleBudget.inverse_energy (bound_one L theta) heps g v (by dsimp only [v] at *; nlinarith)
    ha (by nlinarith)
  change (nextScale eps (gain L theta eps) g.A g.C g.D (BosBounds.kappa p eps (gain L theta eps) n) v)⁻¹^2 ≤ _ at hi
  have hout : (nextScale eps (gain L theta eps) g.A g.C g.D (BosBounds.kappa p eps (gain L theta eps) n) v)⁻¹^2 ≤ 2 := by linarith
  refine ⟨⟨nextScale_pos heps hk _ _ _ ha _,?_,by change _ ≤ 4*(bound L theta : ℝ)^2; nlinarith⟩,hout⟩
  rw [nextScale_inverse_square heps hk _ _ _ ha]
  have hh : Groups.eval g v (SeedSlots.reg L.base 0) = 1 := by rw [hg]; exact BootTransition.profile_front (nl L) c _ false 0
  have hlow := carrier_energy (SeedSlots.reg L.base 0) _ hh
  exact hlow.trans (le_add_of_nonneg_right (mul_nonneg (ScaleBudget.coefficients (bound_one L theta) heps).1
    (add_nonneg (energy_nonneg _) (mul_nonneg (by exact_mod_cast heps.le) (sq_nonneg _)))))

theorem prefill {p n : ℕ} (L : Layout p) (eps c theta : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    ∃ a : ℝ, Invariant p (bound L theta : ℝ) a ∧ a⁻¹^2 ≤ 2 ∧
      (Prefill.prefill (ReturnNetwork.network L eps (gain L theta eps) c theta heps) seed
        (fun j => BosProtocol.embed (nl L).base.reader.base (tokens j))).hidden =
      a • pair (BootTransition.profile (nl L) c (BosRead.fingerprint n) true) := by
  have hk := gain_pos L theta eps heps
  have he := BootSampleNetwork.prefill_tail (sl L) eps (gain L theta eps) c heps hk (ReturnCommit.groups L theta) seed tokens ht
  dsimp only at he
  have hi := (initialized_scale L eps c theta heps hc (tokens (Fin.last n)) n).1
  have hv := UnifiedInput.profile_box (sl L) c _ false hc (UnifiedInput.fingerprint_box n)
  have hw := UnifiedInput.profile_box (sl L) c _ true hc (UnifiedInput.fingerprint_box n)
  have hr : Initialization.Ready (nl L).base (BootTransition.profile (nl L) c (BosRead.fingerprint n) false) :=
    ReadoutFeedback.boot_ready (nl L).base c n
  have hh := BootTransition.profile_front (nl L) c (BosRead.fingerprint n) false 0
  have hg := ReturnInput.run_boot L c theta _ hc (UnifiedInput.fingerprint_box n)
  have hin := ReturnBounds.prefix_invariant L theta eps heps _ hv hr hh hi (ReturnCommit.groups L theta).length
  simp only [List.take_length] at hin
  have hcmt := ReturnBounds.commit_bound L theta eps heps _ hv hr hh (by rwa [hg]) hi
  rw [hg] at he
  exact ⟨_,hin,hcmt,he⟩

end Coconut.ReturnRawBudget
