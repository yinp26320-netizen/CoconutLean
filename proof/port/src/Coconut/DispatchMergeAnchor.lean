import Coconut.DispatchMergeQuery
import Coconut.SoftmaxEstimate

/-! A uniform quantitative BOS observation on the reached zero-query path.
The post-L2 statement is relative to its real carrier, exactly the paper's
logical Bf convention; no division operation is inserted into the network. -/
namespace Coconut.DispatchMergeAnchor

open ReturnSlots DispatchMergeBudget DispatchMergeNetwork DispatchMergeHistory DispatchMergeMarkers

set_option maxHeartbeats 800000

def prefixLength (p n : ℕ) : ℕ := n+2+DispatchMergeReadEntry.steps p+1

theorem observed_lower {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    1/(4*(p : ℝ)^2*(prefixLength p n : ℝ)^2) ≤
      DispatchMergeObservation.observed L eps (gain L (23/100) eps q) c (23/100) q heps
        (DispatchMergeReadEntry.terminal L eps (gain L (23/100) eps q) c q heps seed bits) (reg L 16) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by have := (nl L).base.room; omega)
  have hK := gain_pos L (23/100) eps q heps
  have hk := DispatchMergeBudget.reader_budget L (23/100) eps q heps
  have hv : 1/(p : ℝ) ≤ BosBounds.kappa p eps (gain L (23/100) eps q) 0 / p :=
    div_le_div_of_nonneg_right (BosBounds.kappa_interval (nl L).base.reader.base heps hk 0).1.le (by positivity)
  have h := SoftmaxEstimate.uniform_anchor_lower (eosIndex (Fin.last (n+1)) (DispatchMergeReadEntry.steps p)) hp
    (DispatchMergeQuery.boost_lower L eps c q heps hc hn seed bits) hv
  rw [DispatchMergeQuery.observed_formula L eps (gain L (23/100) eps q) c q heps hK seed bits]
  have he : EosProtocol.observationVector (nl L).base.reader
      (inputs L eps (gain L (23/100) eps q) c (23/100) q heps seed (BootSampleInput.prompt bits))
      (n+2+DispatchMergeReadEntry.steps p) (eosIndex (Fin.last (n+1)) (DispatchMergeReadEntry.steps p)) (reg L 16) =
      EosProtocol.observationB (nl L).base.reader
      (inputs L eps (gain L (23/100) eps q) c (23/100) q heps seed (BootSampleInput.prompt bits))
      (n+2+DispatchMergeReadEntry.steps p) (eosIndex (Fin.last (n+1)) (DispatchMergeReadEntry.steps p)) := by
    simp [EosProtocol.observationVector,BosRead.unit,EosRead.slot,reg,SeedSlots.reg,SampleSlots.reg,
      Initialization.slot,Fin.ext_iff,Fin.coe_ofNat_eq_mod]
  rw [he,EosProtocol.observationB,DispatchMergeReadout.anchor L eps (gain L (23/100) eps q) c (23/100) q heps hK seed _
    (BootSampleInput.prompt_bos bits),DispatchMergeQuery.scores_zero L eps c q heps hc hn seed bits]
  convert h using 1; simp only [prefixLength,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]; ring

theorem observations_carrier_zero {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (s : FeedbackPrefix.State (DispatchMergeNetwork.network L eps K c theta q heps) t) :
    DispatchMergeObservation.observed L eps K c theta q heps s (reg L 0) = 0 :=
  InitProtocol.observations_outside (nl L).base _ _
    (by norm_num [reg,SeedSlots.reg,SampleSlots.reg,Initialization.slot,EosRead.slot])
    (by norm_num [reg,SeedSlots.reg,SampleSlots.reg,Initialization.slot,EosRead.slot])

theorem postLN_relative {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let out := DispatchMergeNetwork.result L eps (gain L (23/100) eps q) c (23/100) q heps
      (DispatchMergeReadEntry.terminal L eps (gain L (23/100) eps q) c q heps seed bits)
    0 < out (Sum.inl (reg L 0)) ∧
      (1/(4*(p : ℝ)^3*(prefixLength p n : ℝ)^2))*out (Sum.inl (reg L 0)) ≤ out (Sum.inl (reg L 16)) := by
  dsimp only
  obtain ⟨r,hrlo,hrhi,he,hw⟩ := DispatchMergeQuery.raw_profile L eps c q heps hc hn seed bits
  have hr : 0 < r := by linarith
  obtain ⟨d,hd,hout,_⟩ := DispatchMergeObservation.result_pair L eps (gain L (23/100) eps q) c (23/100) q heps
    (gain_pos L (23/100) eps q heps) _ _ hw.ready r he
  have hB := observed_lower L eps c q heps hc hn seed bits
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := (nl L).base.room; omega)
  have hi : (0 : ℝ) < prefixLength p n := by exact_mod_cast (show 0 < prefixLength p n by unfold prefixLength; omega)
  have hmul := mul_le_mul_of_nonneg_left hrhi (by positivity : 0 ≤ 1/(4*(p : ℝ)^3*(prefixLength p n : ℝ)^2))
  have halg : (1/(4*(p : ℝ)^3*(prefixLength p n : ℝ)^2))*(p : ℝ) = 1/(4*(p : ℝ)^2*(prefixLength p n : ℝ)^2) := by
    field_simp
  rw [halg] at hmul
  have hb := mul_le_mul_of_nonneg_left (hmul.trans hB) hd.le
  rw [hout]
  change 0 < d*(r*_+_) ∧ _*(d*(r*_+_)) ≤ d*(r*_+_)
  rw [hw.carrier,observations_carrier_zero]
  simp only [DispatchMergeReadEntry.logical,mul_one,add_zero,(DispatchMergeObservation.old_observations_zero L (SeedEntry.endpoint L.base c n) (SeedCounter.rounds p 0+1)).2,mul_zero,zero_add]
  exact ⟨mul_pos hd hr,by nlinarith only [hb]⟩

theorem paper_lower {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let out := DispatchMergeNetwork.result L eps (gain L (23/100) eps q) c (23/100) q heps
      (DispatchMergeReadEntry.terminal L eps (gain L (23/100) eps q) c q heps seed bits)
    1/(48*(p : ℝ)^3*(prefixLength p n : ℝ)^2) ≤ out (Sum.inl (reg L 16)) / out (Sum.inl (reg L 0)) := by
  dsimp only
  obtain ⟨h0,hB⟩ := postLN_relative L eps c q heps hc hn seed bits
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := (nl L).base.room; omega)
  have hi : (0 : ℝ) < prefixLength p n := by exact_mod_cast (show 0 < prefixLength p n by unfold prefixLength; omega)
  apply le_trans _ ((le_div_iff₀ h0).mpr hB)
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [show 0 ≤ (p : ℝ)^3*(prefixLength p n : ℝ)^2 by positivity]

end Coconut.DispatchMergeAnchor
