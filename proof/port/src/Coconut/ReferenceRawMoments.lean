import Coconut.SeedPartition
import Coconut.ReferenceMomentWeights

/-! # Ideal moments of the raw reference input

For the 139-page draft, Lemma C.3 (pp. 58–60) determines the two
readouts at the physical query actually issued. Section F.1 (p. 99)
specializes that formula to an exact grid query before reconstruction.
-/

namespace Coconut.ReferenceRawMoments

open scoped BigOperators

noncomputable def idealQuery (n r : ℕ) : ℝ :=
  -(r : ℝ) / (8 * (ExponentialMomentNodes.queryGrid n : ℝ))

/-- Every requested grid query has magnitude at most 1/8. -/
theorem idealQuery_interval {n r : ℕ} (hr : r < n) :
    idealQuery n r ∈ Set.Icc (-(1/8 : ℝ)) 0 := by
  have hq : (0 : ℝ) < (ExponentialMomentNodes.queryGrid n : ℝ) := by
    exact_mod_cast (ExponentialMomentNodes.queryGrid_bounds n).1
  have hrq : (r : ℝ) ≤ ExponentialMomentNodes.queryGrid n := by
    exact_mod_cast (hr.le.trans (ExponentialMomentNodes.queryGrid_bounds n).2.1)
  unfold idealQuery
  refine ⟨(le_div_iff₀ (by positivity)).mpr (by linarith only [hrq]), ?_⟩
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

/-- At the target query, the raw attention factor is the r-th power of
the interpolation node at exactly the same input position. -/
theorem exp_idealQuery {p n : ℕ} (eps K : ℚ) (r : ℕ) (i : Fin n) :
    Real.exp (idealQuery n r * BosBounds.positionKey p eps K (i.val+1)) =
      (ExponentialMomentNodes.momentNodes p eps K n i)^r := by
  unfold idealQuery ExponentialMomentNodes.momentNodes ExponentialMomentNodes.rawNode
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- The real prompt contributes no BOS or EOS value to this numerator.
Its n other entries use the same indexing and bit convention as the input code. -/
theorem rawNumerator_eq {p n : ℕ} (eps K : ℚ) (hp : 0 < p)
    (heps : 0 < eps) (hK : 0 < K) (r : ℕ) (bits : Fin n → Bool) :
    SeedPartition.rawNumerator (p := p) eps K (idealQuery n r) (BootSampleInput.prompt bits) =
      (BosBounds.kappa p eps K 0 / (p : ℝ)) *
        (∑ i : Fin n, ReferenceMomentWeights.momentWeights p eps K n i *
          MomentReconstruction.bitValue bits i * (ExponentialMomentNodes.momentNodes p eps K n i)^r) := by
  let f (j : Fin (n+2)) := Real.exp (idealQuery n r * BosBounds.positionKey p eps K j.val) *
    (if BootSampleInput.prompt bits j = .bit1 then BosBounds.kappa p eps K j.val / (2*p) else 0)
  change (∑ j : Fin (n+2), f j) = _
  have hz : f 0 = 0 := by
    simp [f, (BootSampleInput.prompt_bos bits 0).2 rfl]
  have hend : f (Fin.last n).succ = 0 := by
    dsimp only [f]
    rw [(BootSampleInput.prompt_eos bits (Fin.last n).succ).2 rfl]
    simp
  rw [Fin.sum_univ_succ f, hz, zero_add,
    Fin.sum_univ_castSucc (fun j : Fin (n+1) => f j.succ), hend, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change Real.exp (idealQuery n r * BosBounds.positionKey p eps K (i.val+1)) *
      (if BootSampleInput.prompt bits ⟨i.val+1, by omega⟩ = .bit1 then
         BosBounds.kappa p eps K (i.val+1) / (2*p) else 0) = _
  rw [exp_idealQuery, BootSampleInput.prompt_bit]
  cases hb : bits i with
  | false => simp [MomentReconstruction.bitValue, hb]
  | true =>
    have hκ := (BosBounds.kappa_pos (p := p) heps hK 0).ne'
    have hp' : (p : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hp)
    simp [MomentReconstruction.bitValue, hb, ReferenceMomentWeights.momentWeights,
      ReferenceMomentWeights.rawWeight]
    field_simp [hκ, hp']

section

variable {p n : ℕ} (L : SeedSlots.Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
  (seed : Phys p) (bits : Fin n → Bool)

private abbrev reader := (SeedSlots.nl L).base.reader

/-- The inclusive input row at this feedback pass in the reference Seed network. -/
noncomputable def captureInput (k : ℕ) : Phys p :=
  SeedHistory.inputs L eps K c θ heps seed (BootSampleInput.prompt bits) (n + 2 + k)

/-- Both entries are obtained from the original two attention heads, after
subtracting the enhanced read from the ordinary read. -/
noncomputable def captureReadouts (k : ℕ) : ℝ × ℝ :=
  let source := SeedHistory.state L eps K c θ heps seed (BootSampleInput.prompt bits) k
  let values := CaptureObservation.observed L eps K c θ heps source
  (values (EosRead.slot (reader L) 15), values (EosRead.slot (reader L) 16))

noncomputable def readoutMoment (k : ℕ) : ℝ :=
  let readings := captureReadouts L eps K c θ heps seed bits k
  readings.1 / ((n : ℝ) * readings.2)

/-- Exact ideal capture for any selected feedback pass. The positive physical
control gives a genuine EOS boost. The query equality specifies this pass's
ideal target. The prefix, marker disjointness, and zero generated values come
from the existing reference history. -/
theorem observations_eq_moment (hn : 0 < n) (hK : 0 < K) (k r : ℕ)
    (hcontrol : 0 < captureInput L eps K c θ heps seed bits k (EosRead.pos (reader L) 9))
    (hquery : captureInput L eps K c θ heps seed bits k (EosRead.pos (reader L) 8) = idealQuery n r) :
    0 < (captureReadouts L eps K c θ heps seed bits k).2 ∧
    0 < (n : ℝ) * (captureReadouts L eps K c θ heps seed bits k).2 ∧
    readoutMoment L eps K c θ heps seed bits k =
      MomentReconstruction.moment (ExponentialMomentNodes.momentNodes p eps K n)
        (ReferenceMomentWeights.momentWeights p eps K n) (MomentReconstruction.bitValue bits) r := by
  let x := SeedHistory.inputs L eps K c θ heps seed (BootSampleInput.prompt bits)
  let t := n + 2 + k
  let e := SeedMarkers.eosIndex (Fin.last (n+1)) k
  have hctl : 0 < x t (EosRead.pos (reader L) 9) := hcontrol
  have hq : SeedHistory.inputs L eps K c θ heps seed (BootSampleInput.prompt bits)
      (n+1+1+k) (EosRead.pos (SeedSlots.nl L).base.reader 8) = idealQuery n r := hquery
  have he : 0 < x e.val (EosRead.pos (reader L) 4) := by
    have h := SeedMarkers.raw_eos L eps K c θ heps hK seed (BootSampleInput.prompt bits)
      (BootSampleInput.prompt_bos bits) (Fin.last (n+1))
    change 0 < SeedHistory.inputs L eps K c θ heps seed (BootSampleInput.prompt bits)
      (Fin.last (n+1)).val (EosRead.pos (SeedSlots.nl L).base.reader 4)
    rw [h, if_pos ((BootSampleInput.prompt_eos bits _).mpr rfl)]
    exact BosBounds.kappa_pos heps hK _
  have hp : 0 < p := by have := (reader L).room; omega
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hnorm : 0 < BosBounds.kappa p eps K 0 / (p : ℝ) :=
    div_pos (BosBounds.kappa_pos heps hK 0) hp'
  have hB := SeedReadout.anchor L eps K c θ heps hK seed (BootSampleInput.prompt bits)
    (BootSampleInput.prompt_bos bits) k
  have hA := SeedPartition.numerator_formula L eps K c θ heps hK seed (BootSampleInput.prompt bits)
    (BootSampleInput.prompt_bos bits) k
  have hobs : captureReadouts L eps K c θ heps seed bits k =
      (EosProtocol.observationA (reader L) x t e, EosProtocol.observationB (reader L) x t e) := by
    unfold captureReadouts
    dsimp only
    rw [SeedReadout.word_formula L eps K c θ heps hK seed bits k]
    norm_num [EosProtocol.observationVector, BosRead.unit, EosRead.slot, Fin.ext_iff, Fin.coe_ofNat_eq_mod, x, t, e]
  have hBpos : 0 < (captureReadouts L eps K c θ heps seed bits k).2 := by
    rw [hobs]
    unfold EosProtocol.observationB
    rw [hB]
    exact mul_pos (SoftmaxBoost.gamma_pos _ _ (EosProtocol.positive_boost _ _ _ _ hctl he)) hnorm
  refine ⟨hBpos, mul_pos (by exact_mod_cast hn) hBpos, ?_⟩
  unfold readoutMoment
  rw [hobs]
  change EosProtocol.observationA (reader L) x t e /
    ((n : ℝ) * EosProtocol.observationB (reader L) x t e) = _
  have hr := EosProtocol.observations_ratio (reader L) x t e hctl he
  rw [mul_comm (n : ℝ), ← div_div, hr, hA, hB, hq,
    rawNumerator_eq eps K hp heps hK r bits]
  rw [mul_div_cancel_left₀ _ hnorm.ne']
  rfl

/-- With cleared observation slots, the same ratio can be read from the
actual paired output of the reader. A common positive POST-LN scale cancels. -/
theorem result_eq_moment (hn : 0 < n) (hK : 0 < K) (k r : ℕ)
    (hcontrol : 0 < captureInput L eps K c θ heps seed bits k (EosRead.pos (reader L) 9))
    (hquery : captureInput L eps K c θ heps seed bits k (EosRead.pos (reader L) 8) = idealQuery n r)
    (hclearA : captureInput L eps K c θ heps seed bits k (EosRead.pos (reader L) 15) = 0)
    (hclearB : captureInput L eps K c θ heps seed bits k (EosRead.pos (reader L) 16) = 0) :
    let source := SeedHistory.state L eps K c θ heps seed (BootSampleInput.prompt bits) k
    let y := CaptureObservation.result L eps K c θ heps source
    0 < y (EosRead.pos (reader L) 16) ∧
    y (EosRead.pos (reader L) 15) / ((n : ℝ) * y (EosRead.pos (reader L) 16)) =
      MomentReconstruction.moment (ExponentialMomentNodes.momentNodes p eps K n)
        (ReferenceMomentWeights.momentWeights p eps K n) (MomentReconstruction.bitValue bits) r := by
  obtain ⟨v, _, hv, d, hd, hout⟩ := SeedReadout.result_formula L eps K c θ heps hK seed bits k
  have hx : captureInput L eps K c θ heps seed bits k = pair v := by
    rw [SeedHistory.current L eps K c θ heps seed (BootSampleInput.prompt bits) k] at hv
    exact hv
  have hslotA : v (EosRead.slot (reader L) 15) = 0 := by rw [hx] at hclearA; exact hclearA
  have hslotB : v (EosRead.slot (reader L) 16) = 0 := by rw [hx] at hclearB; exact hclearB
  obtain ⟨hpos, _, hread⟩ := observations_eq_moment L eps K c θ heps seed bits hn hK k r hcontrol hquery
  unfold readoutMoment at hread
  dsimp only
  rw [hout, ← SeedReadout.word_formula L eps K c θ heps hK seed bits k]
  simp only [Pi.smul_apply, smul_eq_mul, EosRead.pos, pair, Sum.elim_inl, Pi.add_apply, hslotA, hslotB, zero_add]
  change 0 < d * (captureReadouts L eps K c θ heps seed bits k).2 ∧ _
  refine ⟨mul_pos hd hpos, ?_⟩
  rw [← hread]
  change d * (captureReadouts L eps K c θ heps seed bits k).1 /
      ((n : ℝ) * (d * (captureReadouts L eps K c θ heps seed bits k).2)) = _
  rw [mul_left_comm (n : ℝ), mul_div_mul_left _ _ hd.ne']

/-- Give each requested moment a reference pass. No moment identity is an
input to the reconstruction. The caller supplies that pass's control and
query coordinates so the resulting readout is an ideal capture. -/
theorem bitCode_eq_sum_readouts (hn : 0 < n) (hK : BosBounds.GainBudget eps K)
    (pass : ℕ → ℕ)
    (hcontrol : ∀ r < n,
      0 < captureInput L eps K c θ heps seed bits (pass r) (EosRead.pos (reader L) 9))
    (hquery : ∀ r < n,
      captureInput L eps K c θ heps seed bits (pass r) (EosRead.pos (reader L) 8) = idealQuery n r) :
    BaseFourCodeInit.bitCode bits =
      ∑ r ∈ Finset.range n,
        MomentReconstruction.codeCoeff (ExponentialMomentNodes.momentNodes p eps K n)
          (ReferenceMomentWeights.momentWeights p eps K n) r *
          readoutMoment L eps K c θ heps seed bits (pass r) := by
  have hx := (ExponentialMomentNodes.momentNodes_spec (n := n) (reader L).base heps hK).2.2
  have hw (i : Fin n) : ReferenceMomentWeights.momentWeights p eps K n i ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/3)
      (ReferenceMomentWeights.weight_interval heps hK.1 i).1).ne'
  rw [MomentReconstruction.bitCode_eq_sum_moments hn _ _ hx hw bits]
  apply Finset.sum_congr rfl
  intro r hr
  have hrn := Finset.mem_range.mp hr
  rw [(observations_eq_moment L eps K c θ heps seed bits hn hK.1 (pass r) r
    (hcontrol r hrn) (hquery r hrn)).2.2]

end

end Coconut.ReferenceRawMoments
