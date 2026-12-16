import Coconut.SourcedReferenceLoader
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Query error at a reference capture

Lemma C.3 identifies the simultaneous observations at the query actually
issued. Section F.1 evaluates that same normalized moment on the ideal grid.
Section G.3 chooses a dyadic query tolerance equal to the ratio tolerance.
-/

namespace Coconut.OffGridReferenceCapture

open scoped BigOperators
open ReferenceRawMoments (captureInput captureReadouts readoutMoment idealQuery)
open SourcedReferenceLoader (idealReadout ReturnBounds)
open DecodePrecisionSchedule (precision queryBits)

private abbrev reader {p : ℕ} (L : SeedSlots.Layout p) := (SeedSlots.nl L).base.reader

/-- Physical query in the same input row used by the capture heads. -/
noncomputable def captureQuery {p n : ℕ} (L : SeedSlots.Layout p)
    (eps K c θ : ℚ) (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) : ℝ :=
  captureInput L eps K c θ heps seed bits k (EosRead.pos (reader L) 8)

/-- The moment of the frozen word at an arbitrary physical query. -/
noncomputable def referenceMoment {n : ℕ} (p : ℕ) (eps K : ℚ) (bits : Fin n → Bool) (q : ℝ) : ℝ :=
  SeedPartition.rawNumerator (p := p) eps K q (BootSampleInput.prompt bits) /
    ((n : ℝ) * (BosBounds.kappa p eps K 0 / (p : ℝ)))

/-- The actual input word supplies the weights, keys, and binary values.
The BOS and EOS entries contribute zero to the numerator. -/
theorem referenceMoment_eq_sum {p n : ℕ} (hp : 0 < p) {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K) (bits : Fin n → Bool) (q : ℝ) :
    referenceMoment p eps K bits q =
      (∑ i : Fin n, ReferenceMomentWeights.momentWeights p eps K n i *
        MomentReconstruction.bitValue bits i * Real.exp (q * BosBounds.positionKey p eps K (i.val+1))) /
        (n : ℝ) := by
  let scale := BosBounds.kappa p eps K 0 / (p : ℝ)
  have hs : 0 < scale := div_pos (BosBounds.kappa_pos heps hK 0) (by exact_mod_cast hp)
  let f (j : Fin (n+2)) : ℝ := Real.exp (q * BosBounds.positionKey p eps K j.val) *
    (if BootSampleInput.prompt bits j = .bit1 then BosBounds.kappa p eps K j.val / (2*p) else 0)
  have hz : f 0 = 0 := by
    simp [f, (BootSampleInput.prompt_bos bits 0).2 rfl]
  have hend : f (Fin.last n).succ = 0 := by
    dsimp only [f]
    rw [(BootSampleInput.prompt_eos bits (Fin.last n).succ).2 rfl]
    simp
  have hsum : (∑ j : Fin (n+2), f j) =
      scale * ∑ i : Fin n, ReferenceMomentWeights.momentWeights p eps K n i *
        MomentReconstruction.bitValue bits i * Real.exp (q * BosBounds.positionKey p eps K (i.val+1)) := by
    rw [Fin.sum_univ_succ f, hz, zero_add,
      Fin.sum_univ_castSucc (fun j : Fin (n+1) => f j.succ), hend, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change Real.exp (q * BosBounds.positionKey p eps K (i.val+1)) *
      (if BootSampleInput.prompt bits ⟨i.val+1, by omega⟩ = .bit1 then
        BosBounds.kappa p eps K (i.val+1) / (2*p) else 0) = _
    rw [BootSampleInput.prompt_bit]
    cases hb : bits i with
    | false => simp [MomentReconstruction.bitValue, hb]
    | true =>
      have hκ := (BosBounds.kappa_pos (p := p) heps hK 0).ne'
      have hp' : (p : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hp)
      simp [scale, MomentReconstruction.bitValue, hb, ReferenceMomentWeights.momentWeights,
        ReferenceMomentWeights.rawWeight]
      field_simp [hκ, hp']
  change (∑ j : Fin (n+2), f j) / ((n : ℝ) * scale) = _
  rw [hsum, mul_comm (n : ℝ), ← div_div, mul_div_cancel_left₀ _ hs.ne']

/-- Positive control gives positive observed B. The common attention factor
cancels from the simultaneous ratio while the actual query remains unchanged. -/
theorem readoutMoment_eq_referenceMoment {p n : ℕ} (L : SeedSlots.Layout p)
    (eps K c θ : ℚ) (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (bits : Fin n → Bool) (k : ℕ)
    (hcontrol : 0 < captureInput L eps K c θ heps seed bits k (EosRead.pos (reader L) 9)) :
    0 < (captureReadouts L eps K c θ heps seed bits k).2 ∧
    readoutMoment L eps K c θ heps seed bits k =
      referenceMoment p eps K bits (captureQuery L eps K c θ heps seed bits k) := by
  let tokens := BootSampleInput.prompt bits
  let x := SeedHistory.inputs L eps K c θ heps seed tokens
  let t := n + 2 + k
  let e := SeedMarkers.eosIndex (Fin.last (n+1)) k
  have hctl : 0 < x t (EosRead.pos (reader L) 9) := hcontrol
  have he : 0 < x e.val (EosRead.pos (reader L) 4) := by
    have h := SeedMarkers.raw_eos L eps K c θ heps hK seed tokens
      (BootSampleInput.prompt_bos bits) (Fin.last (n+1))
    change 0 < SeedHistory.inputs L eps K c θ heps seed tokens
      (Fin.last (n+1)).val (EosRead.pos (SeedSlots.nl L).base.reader 4)
    rw [h, if_pos ((BootSampleInput.prompt_eos bits _).mpr rfl)]
    exact BosBounds.kappa_pos heps hK _
  have hp : 0 < p := by have := (reader L).room; omega
  have hnorm : 0 < BosBounds.kappa p eps K 0 / (p : ℝ) :=
    div_pos (BosBounds.kappa_pos heps hK 0) (by exact_mod_cast hp)
  have hB := SeedReadout.anchor L eps K c θ heps hK seed tokens (BootSampleInput.prompt_bos bits) k
  have hA := SeedPartition.numerator_formula L eps K c θ heps hK seed tokens
    (BootSampleInput.prompt_bos bits) k
  have hobs : captureReadouts L eps K c θ heps seed bits k =
      (EosProtocol.observationA (reader L) x t e, EosProtocol.observationB (reader L) x t e) := by
    unfold captureReadouts
    dsimp only
    rw [SeedReadout.word_formula L eps K c θ heps hK seed bits k]
    norm_num [EosProtocol.observationVector, BosRead.unit, EosRead.slot, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      tokens, x, t, e]
  constructor
  · rw [hobs]
    unfold EosProtocol.observationB
    rw [hB]
    exact mul_pos (SoftmaxBoost.gamma_pos _ _ (EosProtocol.positive_boost _ _ _ _ hctl he)) hnorm
  · unfold readoutMoment
    rw [hobs]
    change EosProtocol.observationA (reader L) x t e /
      ((n : ℝ) * EosProtocol.observationB (reader L) x t e) = _
    rw [mul_comm (n : ℝ), ← div_div, EosProtocol.observations_ratio _ _ _ _ hctl he, hA, hB, div_div]
    unfold referenceMoment
    rw [mul_comm (n : ℝ)]
    rfl

private theorem abs_exp_sub_le {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (s := Set.Iic (0 : ℝ)) (C := 1)
    (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
      exact Real.exp_le_one_iff.mpr hz)
    (convex_Iic _) hy hx
  simpa only [Real.norm_eq_abs, one_mul] using h

/-- The C.3 sensitivity constant applies throughout the nonpositive query
half-line, in particular throughout the paper's capture interval. -/
theorem referenceMoment_sub_le {p n : ℕ} (L : BosRead.Layout p) (hn : 0 < n)
    {eps K : ℚ} (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (bits : Fin n → Bool)
    {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |referenceMoment p eps K bits x - referenceMoment p eps K bits y| ≤ |x - y| / 16 := by
  have hp : 0 < p := by have := L.room; omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let w (i : Fin n) := ReferenceMomentWeights.momentWeights p eps K n i *
    MomentReconstruction.bitValue bits i
  let key (i : Fin n) := BosBounds.positionKey p eps K (i.val+1)
  rw [referenceMoment_eq_sum hp heps hK.1, referenceMoment_eq_sum hp heps hK.1]
  change |(∑ i, w i * Real.exp (x * key i)) / (n : ℝ) -
    (∑ i, w i * Real.exp (y * key i)) / (n : ℝ)| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hn', ← Finset.sum_sub_distrib]
  apply (div_le_iff₀ hn').2
  calc
    |∑ i, (w i * Real.exp (x * key i) - w i * Real.exp (y * key i))| ≤
        ∑ i, |w i * Real.exp (x * key i) - w i * Real.exp (y * key i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, |x - y| / 16 := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hk0, hk, hcap⟩ := BosBounds.positionKey_interval L heps hK (i.val+1)
      have hk0' : 0 ≤ key i := hk0
      have hk' : key i ≤ 1 / 8 := hk.trans hcap
      have hw : 0 ≤ w i ∧ w i ≤ 1 / 2 := by
        obtain ⟨hw0, hw1⟩ := ReferenceMomentWeights.weight_interval heps hK.1 i
        cases hb : bits i with
        | false => simp [w, MomentReconstruction.bitValue, hb]
        | true => simpa [w, MomentReconstruction.bitValue, hb] using
            And.intro ((by norm_num : (0 : ℝ) ≤ 1/3).trans hw0) hw1
      have he := abs_exp_sub_le (mul_nonpos_of_nonpos_of_nonneg hx hk0')
        (mul_nonpos_of_nonpos_of_nonneg hy hk0')
      rw [← sub_mul, abs_mul, abs_of_nonneg hk0'] at he
      rw [← mul_sub, abs_mul, abs_of_nonneg hw.1]
      calc
        _ ≤ (1 / 2) * (|x - y| * key i) := mul_le_mul hw.2 he (abs_nonneg _) (by norm_num)
        _ = (|x - y| / 2) * key i := by ring
        _ ≤ (|x - y| / 2) * (1 / 8) := mul_le_mul_of_nonneg_left hk' (by positivity)
        _ = |x - y| / 16 := by ring
    _ = |x - y| / 16 * (n : ℝ) := by simp [mul_comm]

/-- A slot deviation bounds the corresponding moment deviation in the same
positive-control capture. The ideal point is taken at a valid input round. -/
theorem readoutMoment_sub_ideal_le {p n : ℕ} (L : SeedSlots.Layout p)
    (eps K c θ : ℚ) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) (r : Fin n)
    (hcontrol : 0 < captureInput L eps K c θ heps seed bits k (EosRead.pos (reader L) 9))
    (hquery : captureQuery L eps K c θ heps seed bits k ≤ 0) :
    |readoutMoment L eps K c θ heps seed bits k - idealReadout p eps K bits r.val| ≤
      |captureQuery L eps K c θ heps seed bits k - idealQuery n r.val| / 16 := by
  rw [(readoutMoment_eq_referenceMoment L eps K c θ heps hK.1 seed bits k hcontrol).2]
  exact referenceMoment_sub_le (reader L).base (Nat.zero_le r.val |>.trans_lt r.isLt) heps hK bits hquery
    (ReferenceRawMoments.idealQuery_interval r.isLt).2

/-- The scheduled dyadic query tolerance supplies the calibration component
of the loader's certificate. The F.4 return range and same-row ratio error
remain the two premises about the returned value. -/
theorem returns_of_query_errors {p n : ℕ} (L : SeedSlots.Layout p)
    (eps K c θ : ℚ) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    (seed : Phys p) (bits : Fin n → Bool) (pass : Fin n → ℕ) (returned : Fin n → ℝ)
    (hcontrol : ∀ r, 0 < captureInput L eps K c θ heps seed bits (pass r) (EosRead.pos (reader L) 9))
    (hquery : ∀ r, captureQuery L eps K c θ heps seed bits (pass r) ≤ 0)
    (hQueryError : ∀ r, |captureQuery L eps K c θ heps seed bits (pass r) - idealQuery n r.val| ≤
      precision (queryBits p n))
    (hRange : ∀ r, 0 ≤ returned r ∧ returned r ≤ 1)
    (hRatioError : ∀ r,
      |returned r - readoutMoment L eps K c θ heps seed bits (pass r)| ≤ precision (queryBits p n)) :
    ReturnBounds L eps K c θ heps seed bits pass returned := by
  refine ⟨hcontrol, hRange, hRatioError, fun r => ?_⟩
  exact (readoutMoment_sub_ideal_le L eps K c θ heps hK seed bits (pass r) r
    (hcontrol r) (hquery r)).trans (div_le_div_of_nonneg_right (hQueryError r) (by norm_num))

/-- A word containing only zero bits gives zero at every positively
controlled reference capture, even when the actual query misses its target. -/
theorem readoutMoment_zero_word {p n : ℕ} (L : SeedSlots.Layout p)
    (eps K c θ : ℚ) (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (k : ℕ)
    (hcontrol : 0 < captureInput L eps K c θ heps seed (fun _ : Fin n => false) k
      (EosRead.pos (reader L) 9)) :
    readoutMoment L eps K c θ heps seed (fun _ : Fin n => false) k = 0 := by
  have hp : 0 < p := by have := (reader L).room; omega
  rw [(readoutMoment_eq_referenceMoment L eps K c θ heps hK seed _ k hcontrol).2,
    referenceMoment_eq_sum hp heps hK]
  simp [MomentReconstruction.bitValue]

end Coconut.OffGridReferenceCapture
