import Coconut.MomentAccPrefix
import Coconut.CodeRescale
import Coconut.BaseFourCodeInit

/-! Appendix F.3–F.4, Lemmas F.5–F.7. Start with the coefficient and reading
for each completed query round. Run the scalar accumulator, restore its
scale, and initialize the logical registers of the base-four decoder. -/

namespace Coconut.MomentDecodeHandoff

open BaseFourCodeInit (Registers bitCode trueCode codeTolerance initDecoder)
open scoped BigOperators

/-- Only the accumulator is written before the base-four initializer. -/
noncomputable def run (n k : ℕ) (approx readings : ℕ → ℝ) (s : Registers) : Registers :=
  let scaled := MomentAccPrefix.acc approx readings ((2 : ℝ) ^ k) n
  initDecoder n { s with accumulator := CodeRescale.run k scaled }

/-- Given the paper's per-round hypotheses and the ideal moment identity,
the three routines produce the decoder entry conditions. The frame
equalities imply that the two stacks and the bit slot stay zero when
they start at zero. -/
theorem decoderEntry_spec {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k)
    (bits : Fin n → Bool) (a approx m readings : ℕ → ℝ) (s : Registers)
    (C ν ξ θ : ℝ)
    (hcode : (∑ j ∈ Finset.range n, a j * m j) = bitCode bits)
    (hcodeRange : 0 ≤ bitCode bits ∧ bitCode bits ≤ 1)
    (hmass : (∑ j ∈ Finset.range n, |a j|) ≤ C)
    (hscale : 4 * (n : ℝ) * (C + 1) ≤ (2 : ℝ) ^ k)
    (happrox : ∀ j < n, |approx j| ≤ C + 1)
    (hreadings : ∀ j < n, 0 ≤ readings j ∧ readings j ≤ 1)
    (hm : ∀ j < n, |readings j - m j| ≤ ν + ξ / 16)
    (ha : ∀ j < n, |approx j - a j| ≤ θ)
    (hν : 0 ≤ ν) (hξ : ξ = ν) (hprec : ν ≤ codeTolerance n / (8 * (C + 1)))
    (hθ : 0 ≤ θ) (hcoef : θ ≤ codeTolerance n / (4 * (n : ℝ))) :
    let out := run n k approx readings s
    |MomentAccPrefix.acc approx readings ((2 : ℝ) ^ k) n| ≤ 1/4 ∧
    out.ccode = ∑ i ∈ Finset.range n, (1/4 : ℝ) ^ (i+1) ∧
    |out.zcode - trueCode bits| < codeTolerance n ∧ |out.zcode| ≤ 1 ∧
    (0 ≤ out.accumulator ∧ out.accumulator ≤ 1) ∧
    (out.leftStack, out.rightStack, out.readBit) = (s.leftStack, s.rightStack, s.readBit) := by
  let scale := (2 : ℝ) ^ k
  let scaled := MomentAccPrefix.acc approx readings scale n
  let unscaled := scale * scaled
  let entry : Registers := { s with accumulator := CodeRescale.run k scaled }
  obtain ⟨htol, htolUpper⟩ := BaseFourCodeInit.codeTolerance_pos_le n hn
  have hC : 0 ≤ C := (Finset.sum_nonneg fun j _ => abs_nonneg (a j)).trans hmass
  have hscaled : |scaled| ≤ 1/4 :=
    (MomentAccPrefix.accPrefix_spec n n hn le_rfl approx readings C scale hC
      hscale happrox hreadings).2
  obtain ⟨herr, hbudget, hstrict⟩ :=
    MomentAccPrefix.accFinal_error n hn a approx m readings C scale ν ξ θ (codeTolerance n)
      hmass hscale happrox hreadings hm ha htol hν hξ hprec hθ hcoef
  have htrueErr : |unscaled - bitCode bits| < codeTolerance n := by
    rw [← hcode]
    exact herr.trans_lt (hbudget.trans_lt hstrict)
  have hscaledEq : unscaled / (2 : ℝ) ^ k = scaled := by
    change (scale * scaled) / scale = scaled
    rw [mul_comm scale scaled, mul_div_cancel_right₀ _ (by dsimp [scale]; positivity)]
  obtain ⟨_, hrestoredRange, hrestoredErr⟩ :=
    CodeRescale.restore_spec k hk unscaled (bitCode bits) (codeTolerance n) hcodeRange htrueErr
  rw [hscaledEq] at hrestoredRange hrestoredErr
  obtain ⟨hoffset, hdecodedErr, hdecodedRange, hframe⟩ :=
    BaseFourCodeInit.init_spec hn bits entry htolUpper hrestoredErr
  have hacc : (initDecoder n entry).accumulator = entry.accumulator :=
    congrArg Prod.fst hframe
  have hslots : ((initDecoder n entry).leftStack, (initDecoder n entry).rightStack,
      (initDecoder n entry).readBit) = (s.leftStack, s.rightStack, s.readBit) :=
    congrArg Prod.snd hframe
  change |scaled| ≤ 1/4 ∧ _
  refine ⟨hscaled, hoffset, hdecodedErr, hdecodedRange, ?_, hslots⟩
  change 0 ≤ (initDecoder n entry).accumulator ∧ (initDecoder n entry).accumulator ≤ 1
  rw [hacc]
  exact hrestoredRange

#print axioms decoderEntry_spec

-- A negative unscaled sum within tolerance of the zero code is clipped first.
example :
    let out := run 1 3 (fun _ => -1/1024) (fun _ => 1) ⟨7, -2, 9, 0, 0, 0⟩
    (out.zcode, out.accumulator, out.leftStack, out.rightStack, out.readBit) =
      (1/4, 0, 0, 0, 0) := by
  norm_num [run, MomentAccPrefix.acc, CodeRescale.run, clip, relu, max_def, initDecoder,
    BaseFourCodeInit.runCounter, BaseFourCodeInit.nextOffset]

-- Three signed contributions produce the unshifted code 5/64 for 110.
example :
    let out := run 3 5 (fun j => if j = 0 then -1/4 else if j = 1 then 1/4 else 5/64)
      (fun _ => 1) ⟨7, -2, 9, 0, 0, 0⟩
    (out.zcode, out.accumulator, out.leftStack, out.rightStack, out.readBit) =
      (26/64, 5/64, 0, 0, 0) := by
  norm_num [run, MomentAccPrefix.acc, CodeRescale.run, clip, relu, max_def, initDecoder,
    BaseFourCodeInit.runCounter, BaseFourCodeInit.nextOffset]

end Coconut.MomentDecodeHandoff
