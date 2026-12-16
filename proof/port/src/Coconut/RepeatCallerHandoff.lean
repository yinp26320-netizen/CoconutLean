import Coconut.RepeatCallerExecution

/-! Data provenance at the actual repeat-zero caller. The divisions in the
statements describe logical coordinates; they are not network instructions.
The same raw network and its actual caches execute RETURN, DISPATCH and ISSUE.
This establishes a handoff boundary for a future arithmetic caller, not the
small-denominator algorithm, a second query, or a general loading theorem. -/
namespace Coconut.RepeatCallerHandoff

open ReturnSlots DispatchMergeNetwork DispatchMergeBudget DispatchMergeMarkers
open DispatchMergeReturnResult RepeatCallerExecution

set_option maxHeartbeats 1000000

/-- Reading a logical coordinate from a paired physical vector is only a
proof identity. The run itself continues with the complete physical vector. -/
theorem coordinate_ratio {p : ℕ} (h i : Fin p) (v : Vec p) {a : ℝ}
    (ha : 0 < a) (hh : v h = 1) (x : Phys p) (hx : x = a • pair v) :
    x (Sum.inl i) / x (Sum.inl h) = v i := by
  rw [hx]
  change (a * v i) / (a * v h) = _
  rw [hh, mul_one, mul_div_cancel_left₀ _ (ne_of_gt ha)]

/-- Both public channels at the real RETURN boundary come from the same
post-L2 state, with the carrier of that state as their common unit. -/
theorem raw_return_provenance {p n : ℕ} (L : Layout p) (eps c : ℚ)
    (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let out := result L eps (gain L (23/100) eps q) c (23/100) q heps
      (DispatchMergeReadEntry.terminal L eps (gain L (23/100) eps q) c q heps seed bits)
    let ret := after L eps (gain L (23/100) eps q) c q heps seed bits 2
    ret.hidden (Sum.inl (ReturnSource.reg (pl L) 19)) / ret.hidden (Sum.inl (reg L 0)) =
        out (Sum.inl (reg L 15)) / out (Sum.inl (reg L 0)) ∧
      ret.hidden (Sum.inl (ReturnSource.reg (pl L) 20)) / ret.hidden (Sum.inl (reg L 0)) =
        out (Sum.inl (reg L 16)) / out (Sum.inl (reg L 0)) := by
  dsimp only
  obtain ⟨r,b,z,_,hh,hr,hbl,_,hout,hret,_,_,_,_⟩ :=
    raw_return L eps c q heps hc hn seed bits
  have hb : 0 < b := by linarith only [hbl]
  have hcarrier := DispatchMergeDispatchEntry.returned_carrier L z hh
  rw [coordinate_ratio _ _ _ hb hcarrier _ hret,
    coordinate_ratio _ _ _ hb hcarrier _ hret,
    coordinate_ratio _ _ _ hr hh _ hout,
    coordinate_ratio _ _ _ hr hh _ hout]
  exact ReturnRows.fresh_outputs (pl L) z

/-- The actual L2 word channel is nonnegative on the reached raw path. -/
theorem raw_read_nonneg {p n : ℕ} (L : Layout p) (eps c : ℚ)
    (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let out := result L eps (gain L (23/100) eps q) c (23/100) q heps
      (DispatchMergeReadEntry.terminal L eps (gain L (23/100) eps q) c q heps seed bits)
    0 ≤ out (Sum.inl (reg L 15)) / out (Sum.inl (reg L 0)) := by
  dsimp only
  obtain ⟨r,hrlo,_,he,hw⟩ := DispatchMergeQuery.raw_profile L eps c q heps hc hn seed bits
  obtain ⟨d,hd,hout,_⟩ := DispatchMergeObservation.result_pair L eps
    (gain L (23/100) eps q) c (23/100) q heps
    (gain_pos L (23/100) eps q heps) _ _ hw.ready r he
  have hA := (DispatchMergeRange.observed_range L eps c q heps hc hn seed bits).1.1
  have hz := (DispatchMergeObservation.old_observations_zero L
    (SeedEntry.endpoint L.base c n) (SeedCounter.rounds p 0+1)).1
  have h0 := (DispatchMergeAnchor.postLN_relative L eps c q heps hc hn seed bits).1
  apply div_nonneg _ h0.le
  rw [hout]
  change 0 ≤ d * (r * _ + _)
  change 0 ≤ d * (r * WaitFeedback.run (sl L)
    (ReadyReset.reset (rl L) (SeedEntry.endpoint L.base c n))
      (SeedCounter.rounds p 0+1) (reg L 15) + _)
  rw [hz, mul_zero, zero_add]
  exact mul_nonneg hd.le hA

/-- At both reached continuation states A/B have the exact L2 provenance.
In particular the completed ISSUE pass retains a positive, quantitatively
bounded logical B. No caller state or cache is installed between passes. -/
theorem raw_handoff {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let bs := network L eps (gain L (23/100) eps resume) c (23/100) resume heps
    let out := result L eps (gain L (23/100) eps resume) c (23/100) resume heps
      (DispatchMergeReadEntry.terminal L eps (gain L (23/100) eps resume) c resume heps seed bits)
    let ret := after L eps (gain L (23/100) eps resume) c resume heps seed bits 2
    let s₁ := Prefill.continueRun bs ret 1
    let s₂ := Prefill.continueRun bs s₁ 1
    ∃ b d : ℝ, ∃ w z : Vec p,
      ScaleBounds.Invariant p (bound L (23/100) resume : ℝ) b ∧
      ScaleBounds.Invariant p (bound L (23/100) resume : ℝ) d ∧
      1/2 ≤ d ∧ d ≤ (p : ℝ) ∧ s₁.hidden = b • pair w ∧ s₂.hidden = d • pair z ∧
      PrepareData.State (pl L) resume w ∧ PrepareData.State (pl L) 5 z ∧
      w (ReturnSource.reg (pl L) 19) = out (Sum.inl (reg L 15)) / out (Sum.inl (reg L 0)) ∧
      w (ReturnSource.reg (pl L) 20) = out (Sum.inl (reg L 16)) / out (Sum.inl (reg L 0)) ∧
      z (ReturnSource.reg (pl L) 19) = out (Sum.inl (reg L 15)) / out (Sum.inl (reg L 0)) ∧
      z (ReturnSource.reg (pl L) 20) = out (Sum.inl (reg L 16)) / out (Sum.inl (reg L 0)) ∧
      (0 ≤ z (ReturnSource.reg (pl L) 19) ∧ z (ReturnSource.reg (pl L) 19) ≤ 1) ∧
      1/(48*(p : ℝ)^3*(DispatchMergeAnchor.prefixLength p n : ℝ)^2) ≤ z (ReturnSource.reg (pl L) 20) ∧
      z (ReturnSource.reg (pl L) 20) ≤ 1 := by
  dsimp only
  obtain ⟨a,v,ha,_,_,_,he,hv,hr,hh,hi,hs,_,hC,_,hp,hd,_,hbit⟩ :=
    DispatchMergeDispatchEntry.raw_domain L eps c resume heps hc hn seed bits
  have hprov := raw_return_provenance L eps c resume heps hc hn seed bits
  dsimp only at hprov
  rw [coordinate_ratio _ _ _ ha.1 hh _ he,
    coordinate_ratio _ _ _ ha.1 hh _ he] at hprov
  have hist := continue_heads L eps (gain L (23/100) eps resume) c (23/100) resume heps seed
    (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))
    (DispatchMergeReadEntry.steps p+2)
  let ret := after L eps (gain L (23/100) eps resume) c resume heps seed bits 2
  obtain ⟨b,d,w,z,hb,_,hdI,_,hdlo,hdhi,he₁,he₂,hwdef,hw,_,hzdef,hz,_,_,hzA,hzB⟩ :=
    dispatch_issue L eps c (23/100) heps ret hist v hv hr hh hC hs hi hp hd hbit ha he
  have hwpub := DispatchSource.public_outputs L 3 resume v
  have hwA : w (ReturnSource.reg (pl L) 19) = v (ReturnSource.reg (pl L) 19) := by rw [hwdef]; exact hwpub.1
  have hwB : w (ReturnSource.reg (pl L) 20) = v (ReturnSource.reg (pl L) 20) := by rw [hwdef]; exact hwpub.2
  have hzA' := hzA.trans hprov.1
  have hzB' := hzB.trans hprov.2
  refine ⟨b,d,w,z,hb,hdI,hdlo,hdhi,he₁,he₂,hw,hz,
    hwA.trans hprov.1,hwB.trans hprov.2,hzA',hzB',?_,?_,(hz.box _).2⟩
  · exact ⟨(raw_read_nonneg L eps c resume heps hc hn seed bits).trans_eq hzA'.symm,
      (hz.box _).2⟩
  · exact (DispatchMergeAnchor.paper_lower L eps c resume heps hc hn seed bits).trans_eq hzB'.symm

/-- A physical positive anchor remains after the real ISSUE pass, despite
its new normalization scale and the two additional cache births. -/
theorem raw_issue_anchor {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let bs := network L eps (gain L (23/100) eps resume) c (23/100) resume heps
    let ret := after L eps (gain L (23/100) eps resume) c resume heps seed bits 2
    1/(96*(p : ℝ)^3*(DispatchMergeAnchor.prefixLength p n : ℝ)^2) ≤
      (Prefill.continueRun bs (Prefill.continueRun bs ret 1) 1).hidden (Sum.inl (ReturnSource.reg (pl L) 20)) := by
  dsimp only
  have hnonneg : 0 ≤ 1/(48*(p : ℝ)^3*(DispatchMergeAnchor.prefixLength p n : ℝ)^2) := by positivity
  have hhalf : (0 : ℝ) ≤ 1/2 := by norm_num
  have hs : 1/(96*(p : ℝ)^3*(DispatchMergeAnchor.prefixLength p n : ℝ)^2) =
      (1/2)*(1/(48*(p : ℝ)^3*(DispatchMergeAnchor.prefixLength p n : ℝ)^2)) := by ring
  obtain ⟨b,d,w,z,_,_,hd,_,_,hout,_,_,_,_,_,_,_,hB,_⟩ :=
    raw_handoff L eps c heps hc hn seed bits
  have houtB := congrFun hout (Sum.inl (ReturnSource.reg (pl L) 20))
  change _ = d * z (ReturnSource.reg (pl L) 20) at houtB
  exact (hs.trans_le (mul_le_mul hd hB hnonneg (hhalf.trans hd))).trans_eq houtB.symm

end Coconut.RepeatCallerHandoff
