import Coconut.ReturnExecution

/-! The raw fixed caller reaches the end of RETURN in the original full runtime.
The next PC is DISPATCH, whose return-code consumption is not implemented here.
The six caller fields are restored to their actual request-preparation values. -/
namespace Coconut.ReturnResult

open ReturnSlots ReturnBudget ReturnMarkers

set_option maxHeartbeats 1000000

noncomputable def after {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :=
  ReturnHistory.state L eps K c (23/100) heps seed (BootSampleInput.prompt bits) (ReturnReadEntry.steps p+k)
noncomputable def returned {p : ℕ} (L : Layout p) (z : Vec p) :=
  ReturnSource.target (pl L) 1 (ReturnSource.target (pl L) 0 z)

theorem logical_shadow {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) (j : Fin 6) :
    ReturnReadEntry.logical L c n (PrepareSlots.shadow (pl L) j) =
      PrepareSource.target (pl L) 0 (PrepareSample.second (pl L) c (n+1)) (PrepareSlots.caller (pl L) j) := by
  rw [ReturnReadEntry.logical,ReadyFeedback.saved_shadows (rl L) _ _ _ (PrepareData.shadow_mem (pl L) j)]
  exact SeedEntry.endpoint_shadow L.base c n j

theorem shadow_ne_observation {p : ℕ} (L : Layout p) (j : Fin 6) :
    PrepareSlots.shadow (pl L) j ≠ reg L 15 ∧ PrepareSlots.shadow (pl L) j ≠ reg L 16 := by
  have h := (PrepareData.shadow_mem (pl L) j).1
  have hb := Initialization.constant_large (nl L).base
  change 32 ≤ NoPELayout.digitalStart (nl L) at hb
  change NoPELayout.shadowStart (nl L) ≤ (PrepareSlots.shadow (pl L) j).val at h
  have hd : NoPELayout.digitalStart (nl L) ≤ NoPELayout.shadowStart (nl L) := by unfold NoPELayout.shadowStart; omega
  constructor <;> intro he <;> have hh := congrArg Fin.val he
  · change (PrepareSlots.shadow (pl L) j).val = 15 at hh; omega
  · change (PrepareSlots.shadow (pl L) j).val = 16 at hh; omega

theorem restored_callers {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) (z : Vec p)
    (ho : ∀ i : Fin p, i ≠ reg L 15 → i ≠ reg L 16 → z i = ReturnReadEntry.logical L c n i) (j : Fin 6) :
    returned L z (PrepareSlots.caller (pl L) j) =
      PrepareSource.target (pl L) 0 (PrepareSample.second (pl L) c (n+1)) (PrepareSlots.caller (pl L) j) := by
  rw [returned,ReturnRows.restored_saved,ho _ (shadow_ne_observation L j).1 (shadow_ne_observation L j).2]
  exact logical_shadow L c n j

theorem cleanup {p : ℕ} (L : Layout p) (z : Vec p) :
    Initialization.Ready (nl L).base (returned L z) ∧ WaitClock.Clean (sl L) (returned L z) ∧
      (∀ j : Fin 6, returned L z (PrepareSlots.shadow (pl L) j) = 0) ∧
      returned L z (ReturnSource.reg (pl L) 17) = 0 ∧ returned L z (ReturnSource.reg (pl L) 18) = 0 ∧
      returned L z (ReturnSource.reg (pl L) 15) = 0 ∧ returned L z (ReturnSource.reg (pl L) 16) = 0 := by
  refine ⟨ReturnRows.target_ready (pl L) 1 _,ReturnSource.target_clean (pl L) 1 _,
    fun j => ReturnRows.restore_shadow (pl L) _ j,(ReturnRows.protected_cleared (pl L) _).1,
    (ReturnRows.protected_cleared (pl L) _).2,?_,?_⟩ <;>
    simp [returned,ReturnRows.restore_reg]

theorem raw_return {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ r b : ℝ, ∃ z : Vec p, WaitClock.Box z ∧ z (reg L 0) = 1 ∧ 0 < r ∧
      1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      ReturnTrajectory.result L eps (gain L (23/100) eps) c (23/100) heps
        (ReturnReadEntry.terminal L eps (gain L (23/100) eps) c heps seed bits) = r • pair z ∧
      (after L eps (gain L (23/100) eps) c heps seed bits 2).hidden = b • pair (returned L z) ∧
      (∀ j : Fin 6, returned L z (PrepareSlots.caller (pl L) j) =
        PrepareSource.target (pl L) 0 (PrepareSample.second (pl L) c (n+1)) (PrepareSlots.caller (pl L) j)) ∧
      (∀ j : Fin 15, returned L z (PrepareSlots.pc (pl L) j) = if j = 4 then 1 else 0) := by
  obtain ⟨z,r,a,b,hz,hh,_,_,hbl,hbh,hr,he,_,hb,ho⟩ := ReturnExecution.raw_two_passes L eps c heps hc hn seed bits
  have heq := FeedbackComposition.observe_eq
    (ReturnNetwork.network L eps (gain L (23/100) eps) c (23/100) heps) (fun _ s => s.hidden)
    (by omega) _ _ (FeedbackComposition.continue_three _ (Prefill.prefill _ seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)))
        (ReturnReadEntry.steps p) 1 1)
  exact ⟨r,b,z,hz,hh,hr,hbl,hbh,he,heq.symm.trans hb,restored_callers L c n z ho,ReturnFlow.dispatched L z hh⟩

theorem paired_ratio {p : ℕ} (L : Layout p) (z : Vec p) {r : ℝ} (hr : 0 < r)
    (hh : z (reg L 0) = 1) (x : Phys p) (he : x = r • pair z) :
    x (Sum.inl (reg L 16)) / x (Sum.inl (reg L 0)) = z (reg L 16) := by
  rw [he]
  change (r*z (reg L 16))/(r*z (reg L 0)) = _
  rw [hh,mul_one,mul_div_cancel_left₀ _ (ne_of_gt hr)]

theorem returned_anchor {p : ℕ} (L : Layout p) (z : Vec p) (b : ℝ) (x : Phys p)
    (he : x = b • pair (returned L z)) :
    x (Sum.inl (ReturnSource.reg (pl L) 20)) = b*z (reg L 16) := by
  rw [he]
  change b * returned L z (ReturnSource.reg (pl L) 20) = _
  rw [returned,(ReturnRows.fresh_outputs (pl L) z).2]
  rfl

theorem raw_return_anchor {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    1/(96*(p : ℝ)^3*(ReturnAnchor.prefixLength p n : ℝ)^2) ≤
      (after L eps (gain L (23/100) eps) c heps seed bits 2).hidden
        (Sum.inl (ReturnSource.reg (pl L) 20)) := by
  obtain ⟨r,b,z,_,hh,hr,hb,_,he,hout,_,_⟩ := raw_return L eps c heps hc hn seed bits
  have hzB := (ReturnAnchor.paper_lower L eps c heps hc hn seed bits).trans_eq (paired_ratio L z hr hh _ he)
  have hq : 0 ≤ 1/(48*(p : ℝ)^3*(ReturnAnchor.prefixLength p n : ℝ)^2) := by positivity
  have hm := mul_le_mul hb hzB hq (by linarith : 0 ≤ b)
  have hs : 1/(96*(p : ℝ)^3*(ReturnAnchor.prefixLength p n : ℝ)^2) =
      (1/2)*(1/(48*(p : ℝ)^3*(ReturnAnchor.prefixLength p n : ℝ)^2)) := by ring
  rw [hs]
  exact hm.trans_eq (returned_anchor L z b _ hout).symm

theorem raw_cache_frozen {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool) (layer : Fin (ReturnNetwork.network L eps (gain L (23/100) eps) c (23/100) heps).length)
    (head : Fin 2) (j : Fin (n+2)) :
    CausalNetwork.cacheAt (ReturnNetwork.network L eps (gain L (23/100) eps) c (23/100) heps)
      (after L eps (gain L (23/100) eps) c heps seed bits 2).caches layer head (j.castAdd (ReturnReadEntry.steps p+2)) =
    CausalNetwork.cacheAt (ReturnNetwork.network L eps (gain L (23/100) eps) c (23/100) heps)
      (Prefill.prefill (ReturnNetwork.network L eps (gain L (23/100) eps) c (23/100) heps) seed
        (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))).caches layer head j :=
  ReturnNetwork.old_frozen L eps _ c (23/100) heps _ (ReturnReadEntry.steps p+2) layer head j

end Coconut.ReturnResult
