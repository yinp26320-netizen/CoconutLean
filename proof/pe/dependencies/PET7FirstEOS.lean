import PEJ6StandardOnlineTrajectory
import PEGeometricHeadError

/-! Theorem 7, geometric FIRST, on the stored J.5/J.6 execution.
Rows in the evaluator start at index 0. A state after i rows includes exactly
the records at indices below i, so the first observation has i = n + 2. -/

namespace CoconutDecember.PET7FirstEOS

open I4 I10 J5 PEJ5KVOnline PEJ5KVRow PEJ5KVSavedError
open PEJ6OnlineTrajectoryError PEJ6QuadraticWindowGain PEJ6CertifiedPositionWindow
open PEJ6StandardOnlineTrajectory

set_option maxHeartbeats 1200000

section Local

variable {d L vocab : ℕ} {W : Fin L → LayerWeights d}
  (M : StandardModel W vocab) (B : ℚ) (hB : 1 < B)

/-- One actually executed row, compared to a local exact update on the very
same cached records and prepared input. The position error is separate. -/
theorem local_update [NeZero d] (first : ∃ tok, M.rows 0 = some tok)
    (hL : 0 < L) (ha : 0 < M.a) (heps : 0 < M.eps)
    (hmax : d ≤ M.dmax) (hw : ∀ j h, 0 < ((W j).heads h).qkDim)
    (hk : ∀ j h, ((W j).heads h).qkDim ≤ M.dmax)
    (hv : ∀ j h, ((W j).heads h).valueDim ≤ M.dmax)
    {i : ℕ} {next : State W (i+1)}
    (hnext : runStandardOnline M B hB (i+1) = some next) :
    ∃ (prev : State W i) (x z : Fin d → ℚ),
      runStandardOnline M B hB i = some prev ∧
      (numericInput (standardMode M i) (standardOffset M B hB i)).prepare prev.hidden = some x ∧
      next.hidden = some z ∧
      dist (realVector z) (exactPrefix W M.bias M.eps prev.cache (realVector x) L le_rfl) ≤
        (rowUnit (rowPrecision M.a M.k0 M.len (i+1)) : ℝ) / 2 ∧
      ∀ j h, let head := (W j).heads h
             let y := WithLp.ofLp (exactPrefix W M.bias M.eps prev.cache (realVector x)
               j.val j.isLt.le)
             let entry := next.cache j h (Fin.last i)
             next.birth j h (Fin.last i) = currentBirth (net := W) (standardRadius M B i)
               M.eps true M.a M.k0 M.len M.dmax i j ∧
             dist (realVector entry.key) (affineProjection head.WK head.bK y) ≤
               (rowUnit (rowPrecision M.a M.k0 M.len (i+1)) : ℝ) / 2 ∧
             dist (realVector entry.value) (affineProjection head.WV head.bV y) ≤
               (rowUnit (rowPrecision M.a M.k0 M.len (i+1)) : ℝ) / 2 := by
  let p := standardProgram M B hB
  let inputs := fun k => numericInput (standardMode M k) (standardOffset M B hB k)
  obtain ⟨prev, x, hp, hx⟩ := runOnline_birth_input_exists W (standardRadius M B)
    M.bias M.eps true M.a M.k0 M.len M.dmax inputs (Nat.lt_succ_self i) hnext
  obtain ⟨num, ideal, hn, hi, hc⟩ := runStandardOnline_trajectory_error M B hB i
    first hL ha heps hmax hw hk hv i le_rfl
  have hsame : num = prev := Option.some.inj (hn.symm.trans hp)
  subst num
  have hE : 0 ≤ (i : ℝ) * (windowGain W M.eps (standardBaseline M B) i : ℝ)^i *
      (rowUnit (rowPrecision M.a M.k0 M.len 1) : ℝ) := by
    unfold rowUnit
    positivity
  obtain ⟨y, hy, _⟩ := prepare_inputs_close (p.mode i) (p.offset i) (p.exactOffset i)
    _ prev.hidden ideal.hidden hE hc.1 hx
  have hr := standard_ranges M B hB hL ha heps hmax hk hv (i+1)
    i (Nat.lt_succ_self i) prev ideal x y hp hi hx hy
  have hR (j : Fin L) : 0 ≤ p.radii i j := by
    exact_mod_cast (norm_nonneg _).trans (hr.localExact j)
  have hg := runOnline_onGrid W p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax inputs i hp
  have hs : step (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax prev (inputs i) =
      some next := by
    change (runOnline W (standardRadius M B) M.bias M.eps true M.a M.k0 M.len M.dmax inputs i).bind
      (fun s => step (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax s (inputs i)) = some next at hnext
    rwa [hp, Option.bind_some] at hnext
  have hb := (step_cache_spec _ _ _ _ _ _ _ _ hg hs).2.1
  let out := referencePrefix W (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax
    prev.cache x L le_rfl
  have hrow : runRow W (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      prev.cache prev.birth x = some out := runRow_eq_reference W _ _ _ _ _ _ _ _ _ _ _ hg
  have he := runRow_record_error W (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax
    prev.cache prev.birth x hg heps hR hmax hw hk hv hr.numeric hr.localExact hr.key hr.value hrow
  unfold step at hs
  simp only [hx, hrow, bind, Option.bind_some, pure, Option.some.injEq] at hs
  refine ⟨prev, x, out.hidden, hp, hx, ?_, he.1, ?_⟩
  · rw [← hs]
    rfl
  · intro j h
    refine ⟨hb j h, ?_⟩
    rw [← hs]
    exact he.2 j h

theorem offset_error [NeZero d] (i : ℕ) :
    |(standardOffset M B hB i : ℝ) - exactWindow_offset B i| ≤
      (rowUnit (rowPrecision M.a M.k0 M.len (i+1)) : ℝ) / 2 := by
  have hp := standard_position_halfBudget M B hB i
  have hg : (1 : ℝ) ≤ (windowGain W M.eps (standardBaseline M B) (i+1) : ℝ) := by
    exact_mod_cast Nat.le_trans (by decide : 1 ≤ 2)
      (windowGain_ge_two W M.eps (standardBaseline M B) (i+1))
  have hd : 1 ≤ Real.sqrt (d : ℝ) := by
    exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  rw [positionError_eq] at hp
  exact (le_mul_of_one_le_left (abs_nonneg _) hd).trans
    ((le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hg).trans hp)

end Local

end CoconutDecember.PET7FirstEOS

namespace CoconutDecember.PET7FirstEOS

open PEGeometricReference PEGeometricHeadError

noncomputable section

/-- Zero-based visible rows: BOS, the raw bits, then EOS and feedback. -/
def benchmark (w : List Bool) : ℕ → ℝ
  | 0 => -1 / 6
  | j+1 => if w[j]?.getD false then 1 else 0

def firstBit (w : List Bool) : Bool := w[0]?.getD false

def benchmarkScore (j : ℕ) : ℝ := offset 4 j

theorem benchmark_abs_le (w : List Bool) (j : ℕ) : |benchmark w j| ≤ 1 := by
  cases j with
  | zero => norm_num [benchmark]
  | succ j => simp only [benchmark]; split <;> norm_num

theorem benchmark_after (w : List Bool) {j : ℕ} (hj : w.length + 1 ≤ j) :
    benchmark w j = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    simp [benchmark, List.getElem?_eq_none (show w.length ≤ j by omega)]

private theorem first_denominator_le (i : ℕ) : denominator 4 i ≤ 4/3 := by
  have h := denominator_telescope 4 i
  have hp : 0 ≤ ((4 : ℝ)⁻¹)^i := by positivity
  linarith only [h, hp]

private theorem first_tail_bounds (w : List Bool) (n : ℕ) :
    0 ≤ (∑ j : Fin n, ((4 : ℝ)⁻¹) ^ j.val * benchmark w (j.val + 2)) ∧
    (∑ j : Fin n, ((4 : ℝ)⁻¹) ^ j.val * benchmark w (j.val + 2)) ≤ 4 / 3 := by
  constructor
  · apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (by positivity)
    simp only [benchmark]
    split <;> norm_num
  · refine le_trans ?_ (first_denominator_le n)
    unfold denominator
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_of_le_one_right (by positivity)
      (le_trans (le_abs_self _) (benchmark_abs_le _ _))

private theorem first_numerator (w : List Bool) (n : ℕ) :
    (∑ j : Fin (n+2), ((4 : ℝ)⁻¹) ^ j.val * benchmark w j.val) =
      -1 / 6 + (1 / 4) * (if firstBit w then 1 else 0) +
        (1 / 16) * ∑ j : Fin n, ((4 : ℝ)⁻¹) ^ j.val * benchmark w (j.val + 2) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul]
  have htail :
      (∑ j : Fin n, ((4 : ℝ)⁻¹) ^ (j.val + 1 + 1) * benchmark w (j.val + 1 + 1)) =
        (1 / 16) * ∑ j : Fin n, ((4 : ℝ)⁻¹) ^ j.val * benchmark w (j.val + 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, pow_succ]
    ring
  rw [htail]
  simp only [benchmark, firstBit, Nat.zero_add, pow_one]
  rw [← add_assoc, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  rfl

/-- The reference head is normalized over every visible row, including
EOS and all later rows. Only the first bit is needed for the sign. -/
theorem first_reference {w : List Bool} {i : ℕ} (hi : w.length + 2 ≤ i) :
    let d := laneSum (fun j : Fin i => benchmarkScore j.val) (fun j => benchmark w j.val)
    (firstBit w = true → 1/16 ≤ d) ∧ (firstBit w = false → d ≤ -(1/16 : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n+2 := ⟨i-2, by omega⟩
  have hZ : 0 < denominator 4 (n+2) :=
    lt_of_lt_of_le (by norm_num) (denominator_ge_one (B := 4) (by norm_num) (n+1))
  have hd :
      laneSum (fun j : Fin (n+2) => benchmarkScore j.val) (fun j => benchmark w j.val) =
        (∑ j : Fin (n+2), ((4 : ℝ)⁻¹) ^ j.val * benchmark w j.val) / denominator 4 (n+2) := by
    change (∑ j : Fin (n+2), weights 4 (n+2) j * benchmark w j.val) = _
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [geometric_weights (by norm_num : (0 : ℝ) < 4), div_mul_eq_mul_div]
  dsimp only
  rw [hd, first_numerator]
  obtain ⟨ht0, ht1⟩ := first_tail_bounds w n
  have hZ' := first_denominator_le (n+2)
  constructor
  · intro h
    rw [if_pos h, le_div_iff₀ hZ]
    linarith only [hZ', ht0]
  · intro h
    rw [if_neg (by simp [h]), div_le_iff₀ hZ]
    linarith only [hZ', ht1]

theorem first_read_error {w : List Bool} {i : ℕ} (hi : w.length + 2 ≤ i)
    (score value : Fin i → ℝ)
    (hs : ∀ j, |score j - benchmarkScore j.val| ≤ 2 * (1/4096 : ℝ))
    (hv : ∀ j, |value j - benchmark w j.val| ≤ 3 * (1/4096 : ℝ)) :
    |laneSum score value -
      laneSum (fun j : Fin i => benchmarkScore j.val) (fun j => benchmark w j.val)| ≤
        7 * (1/4096 : ℝ) := by
  let _ : NeZero i := ⟨by omega⟩
  exact (laneSum_error score _ value _ _ _ (by norm_num) hs hv
    (fun j => benchmark_abs_le w j.val)).trans (by norm_num)

/-- Every visible value lies in the same fixed interval, including before EOS. -/
theorem first_read_abs_le_two {w : List Bool} {i : ℕ} [NeZero i]
    (score value : Fin i → ℝ)
    (hv : ∀ j, |value j - benchmark w j.val| ≤ 3 * (1/4096 : ℝ)) :
    |laneSum score value| ≤ 2 := by
  unfold laneSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (PldrLlm.softmax_pos score _).le]
  apply PldrLlm.softmax_avg_le score (fun j => |value j|)
  intro j
  have hm := abs_sub_abs_le_abs_sub (value j) (benchmark w j.val)
  linarith only [hm, hv j, benchmark_abs_le w j.val]

/-- Appendix L.1. Both the new and the saved rows are covered by the
pointwise hypotheses. The residual is measured before the attention write. -/
theorem first_signal {w : List Bool} {i : ℕ} (hi : w.length + 2 ≤ i)
    (score value : Fin i → ℝ)
    (hs : ∀ j, |score j - benchmarkScore j.val| ≤ 2 * (1/4096 : ℝ))
    (hv : ∀ j, |value j - benchmark w j.val| ≤ 3 * (1/4096 : ℝ))
    (r : ℝ) (hr : |r| ≤ 1/4096) :
    (firstBit w = true → 1/32 < r + laneSum score value) ∧
    (firstBit w = false → r + laneSum score value < -(1/32 : ℝ)) := by
  obtain ⟨hne, hpe⟩ := abs_le.mp (first_read_error hi score value hs hv)
  obtain ⟨hrn, hrp⟩ := abs_le.mp hr
  obtain ⟨hp, hn⟩ := first_reference hi
  constructor
  · intro hb
    linarith only [hne, hrn, hp hb]
  · intro hb
    linarith only [hpe, hrp, hn hb]

end
end CoconutDecember.PET7FirstEOS

namespace CoconutDecember.PET7FirstEOS

open I4 I10 PEJ5KVRow PEJ6OnlineTrajectoryError PldrLlm
open scoped BigOperators InnerProductSpace

noncomputable def half (z : Fin 18 → ℝ) (j : Fin 9) : ℝ :=
  (z (Fin.castAdd 9 j) - z (Fin.natAdd 9 j)) / 2

def gain (ε : ℚ) : ℚ := 256 * (1 + ε)

abbrev headWeights (h : Fin 2) : HeadWeights 18 where
  qkDim := 9
  valueDim := 9
  WQ := 0
  bQ := fun j => if h = 0 ∧ j = 0 then 3 else 0
  WK := fun j _ => if h = 0 ∧ j = 0 then 1/18 else 0
  bK := 0
  WV := fun j k => if h = 0 ∧ j = 0 then
      ((if k = 1 then 1 else 0) - (if k = 10 then 1 else 0))/2 -
      ((if k = 0 then 1 else 0) - (if k = 9 then 1 else 0))/12
    else 0
  bV := 0

private def deltaRow (ε : ℚ) (j k : Fin 18) : ℚ :=
  ((if j = 3 then gain ε else if j = 12 then -gain ε else 0) / 2) *
    ((if k = 2 then 1 else 0) - (if k = 11 then 1 else 0)) - (if k = j then 1 else 0)

private def headPort : Fin (∑ h, (headWeights h).valueDim) :=
  (finSigmaFinEquiv (n := fun h => (headWeights h).valueDim)) ⟨0, 0⟩

abbrev net (ε : ℚ) (_ : Fin 1) : LayerWeights 18 where
  headCount := 2
  heads := headWeights
  ffnDim := 18 + 18
  WO := fun j k => if k = headPort then
      if j = 2 then 1 else if j = 11 then -1 else 0
    else 0
  W1 := Fin.addCases (deltaRow ε) (fun j k => -deltaRow ε j k)
  W2 := fun j k => (if k = Fin.castAdd 18 j then 1 else 0) -
    (if k = Fin.natAdd 18 j then 1 else 0)

def bias (ε : ℚ) (j : Fin 1) : LayerBiases (net ε j) := .zero _

private theorem cast_rat_ite (c : Prop) [Decidable c] (a b : ℚ) :
    ((if c then a else b : ℚ) : ℝ) = if c then (a : ℝ) else (b : ℝ) := by
  split <;> rfl

private theorem affine_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (x : Fin n → ℝ) (i : Fin m) :
    affineProjection W b x i = (∑ k, (W i k : ℝ) * x k) + (b i : ℝ) := rfl

theorem key_zero (x : Fin 18 → ℝ) :
    affineProjection (headWeights 0).WK (headWeights 0).bK x 0 =
      (∑ k, x k) / 18 := by
  rw [affine_apply]
  simp [headWeights, ← Finset.mul_sum]
  ring

theorem value_zero (x : Fin 18 → ℝ) :
    affineProjection (headWeights 0).WV (headWeights 0).bV x 0 =
      half x 1 - half x 0 / 6 := by
  rw [affine_apply]
  change _ = (x 1 - x 10) / 2 - (x 0 - x 9) / 2 / 6
  simp [cast_rat_ite, sub_mul, div_mul_eq_mul_div, ite_mul,
    Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

private theorem deltaRow_mul (ε : ℚ) (j : Fin 18) (x : Fin 18 → ℝ) :
    (∑ k, (deltaRow ε j k : ℝ) * x k) =
      (if j = 3 then (gain ε : ℝ) else if j = 12 then -(gain ε : ℝ) else 0) *
      ((x 2 - x 11)/2) - x j := by
  simp only [deltaRow, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_neg,
    cast_rat_ite, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat]
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

private theorem first_affine_pos (ε : ℚ) (j : Fin 18) (x : Fin 18 → ℝ) :
    affineProjection (net ε 0).W1 (bias ε 0).b1 x (Fin.castAdd 18 j) =
      ∑ k, (deltaRow ε j k : ℝ) * x k := by
  rw [affine_apply]
  simp [net, bias, LayerBiases.zero]

private theorem first_affine_neg (ε : ℚ) (j : Fin 18) (x : Fin 18 → ℝ) :
    affineProjection (net ε 0).W1 (bias ε 0).b1 x (Fin.natAdd 18 j) =
      -(∑ k, (deltaRow ε j k : ℝ) * x k) := by
  rw [affine_apply]
  simp only [net, bias, LayerBiases.zero, Fin.addCases_right, Rat.cast_neg, neg_mul,
    Finset.sum_neg_distrib, Pi.zero_apply, Rat.cast_zero, add_zero]

private theorem second_affine (ε : ℚ) (j : Fin 18) (x : Fin (18 + 18) → ℝ) :
    affineProjection (net ε 0).W2 (bias ε 0).b2 x j =
      x (Fin.castAdd 18 j) - x (Fin.natAdd 18 j) := by
  rw [affine_apply]
  simp [net, bias, LayerBiases.zero, cast_rat_ite, sub_mul, ite_mul, Finset.sum_sub_distrib]

theorem exactFfnResidual_apply (ε : ℚ) (u : EuclideanSpace ℝ (Fin 18)) (j : Fin 18) :
    exactFfnResidual (net ε 0) (bias ε 0) u j =
      if j = 3 then 256 * (1 + (ε : ℝ)) * ((u 2 - u 11)/2)
      else if j = 12 then -(256 * (1 + (ε : ℝ)) * ((u 2 - u 11)/2)) else 0 := by
  have hrelu (t : ℝ) : max t 0 - max (-t) 0 = t := by
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_sub, neg_neg]
  rw [exactFfnResidual, PiLp.add_apply, second_affine ε j]
  unfold reluRow
  rw [first_affine_pos ε j, first_affine_neg ε j, hrelu, deltaRow_mul]
  split_ifs <;> simp [gain]

noncomputable def pairedAtR (s : ℝ) : EuclideanSpace ℝ (Fin 18) :=
  WithLp.toLp 2 (fun j => if j = 2 then s else if j = 11 then -s else 0)

noncomputable def headSignal (ε : ℚ) {n : ℕ} (past : RowCache (net ε) n)
    (x : EuclideanSpace ℝ (Fin 18)) : ℝ :=
  PEGeometricHeadError.laneSum
    (Fin.snoc (fun i => ((past 0 0 i).key 0 : ℝ)) ((∑ k, x k) / 18))
    (Fin.snoc (fun i => ((past 0 0 i).value 0 : ℝ))
      (half (WithLp.ofLp x) 1 - half (WithLp.ofLp x) 0 / 6))

private theorem constant_query (x : Fin 18 → ℝ) :
    affineProjection (headWeights 0).WQ (headWeights 0).bQ x =
      WithLp.toLp 2 (fun j : Fin 9 => if j = 0 then (3 : ℝ) else 0) := by
  ext j
  rw [affine_apply]
  simp [cast_rat_ite]

private theorem scaled_score {n : ℕ} (x : Fin 18 → ℝ)
    (keys : Fin n → EuclideanSpace ℝ (Fin 9)) (j : Fin n) :
    headScores (headWeights 0).scale
      (affineProjection (headWeights 0).WQ (headWeights 0).bQ x) keys j =
      keys j 0 := by
  rw [constant_query]
  have hs : (headWeights 0).scale = (1 : ℝ) / 3 := by
    change 1 / Real.sqrt ((9 : ℕ) : ℝ) = _
    rw [show ((9 : ℕ) : ℝ) = (3 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hs]
  simp [headScores, PiLp.inner_apply, mul_ite]
  ring

private theorem firstHead_eq (ε : ℚ) {n : ℕ} (past : RowCache (net ε) n)
    (x : EuclideanSpace ℝ (Fin 18)) :
    exactProjectedHead (headWeights 0) (past 0 0) x 0 = headSignal ε past x := by
  let keys : Fin (n+1) → EuclideanSpace ℝ (Fin 9) :=
    Fin.snoc (fun i => realVector (past 0 0 i).key)
      (affineProjection (headWeights 0).WK (headWeights 0).bK (WithLp.ofLp x))
  let vals : Fin (n+1) → EuclideanSpace ℝ (Fin 9) :=
    Fin.snoc (fun i => realVector (past 0 0 i).value)
      (affineProjection (headWeights 0).WV (headWeights 0).bV (WithLp.ofLp x))
  let scores := headScores (headWeights 0).scale
    (affineProjection (headWeights 0).WQ (headWeights 0).bQ (WithLp.ofLp x)) keys
  have hs : scores = Fin.snoc (fun i => ((past 0 0 i).key 0 : ℝ)) ((∑ k, x k) / 18) := by
    funext j
    unfold scores
    rw [scaled_score]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [keys, Fin.snoc_last]
      exact key_zero (WithLp.ofLp x)
    · simp only [keys, Fin.snoc_castSucc, realVector]
  have hv : (fun j => vals j 0) = Fin.snoc (fun i => ((past 0 0 i).value 0 : ℝ))
      (half (WithLp.ofLp x) 1 - half (WithLp.ofLp x) 0 / 6) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [vals, Fin.snoc_last]
      exact value_zero (WithLp.ofLp x)
    · simp only [vals, Fin.snoc_castSucc, realVector]
  change mixture (softmax scores) vals 0 = _
  unfold headSignal PEGeometricHeadError.laneSum
  rw [← hs, ← hv]
  simp [mixture]

private theorem output_projection (ε : ℚ)
    (u : (h : Fin 2) → Fin (headWeights h).valueDim → ℝ) :
    affineProjection (net ε 0).WO (bias ε 0).bO (concatHeads (net ε 0).valueDims u) =
      pairedAtR (u 0 0) := by
  have hport : concatHeads (net ε 0).valueDims u headPort = u 0 0 := by
    change concatHeads (fun h => (headWeights h).valueDim) u headPort = _
    unfold concatHeads headPort
    rw [Equiv.symm_apply_apply]
  ext j
  rw [affine_apply]
  simp only [net, bias, LayerBiases.zero, cast_rat_ite, Rat.cast_one, Rat.cast_neg,
    Rat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Pi.zero_apply, add_zero]
  rw [hport]
  simp [pairedAtR]

theorem exactPrefix_eq (ε : ℚ) {n : ℕ} (past : RowCache (net ε) n)
    (x : EuclideanSpace ℝ (Fin 18)) :
    exactPrefix (net ε) (bias ε) ε past x 1 le_rfl =
      exactLayerTail (net ε 0) (bias ε 0) ε (x + pairedAtR (headSignal ε past x)) := by
  change exactLayer (net ε 0) (bias ε 0) ε (past 0) x = _
  unfold exactLayer
  dsimp only
  rw [output_projection, firstHead_eq]

end CoconutDecember.PET7FirstEOS

namespace CoconutDecember.PET7FirstEOS

open I4 PldrLlm

/-- An exact second residual supported on the output pair. -/
private def outputPair (a : ℝ) (j : Fin 18) : ℝ :=
  if j = 3 then a else if j = 12 then -a else 0

private theorem outputPair_mean (a : ℝ) : rowMean (outputPair a) = 0 := by
  have h (j : Fin 18) :
      outputPair a j = (if j = 3 then a else 0) + (if j = 12 then -a else 0) := by
    by_cases hj : j = 3
    · subst j
      simp [outputPair, show (3 : Fin 18) ≠ 12 by decide]
    · simp [outputPair, hj]
  simp [rowMean, h, Finset.sum_add_distrib]

private theorem outputPair_var (a : ℝ) : rowVar (outputPair a) = a^2/9 := by
  have h (j : Fin 18) : (outputPair a j)^2 =
      (if j = 3 then a^2 else 0) + (if j = 12 then a^2 else 0) := by
    by_cases hj : j = 3
    · subst j
      simp [outputPair, show (3 : Fin 18) ≠ 12 by decide]
    · by_cases hk : j = 12 <;> simp [outputPair, hj, hk]
  simp only [rowVar, outputPair_mean, sub_zero, h, Finset.sum_add_distrib]
  simp
  ring

/-- Centering removes a common positional shift. Bounding the second moment
about that shift gives a uniform variance bound at every position. -/
theorem first_variance_le (z : Fin 18 → ℝ) (c : ℝ) (hz : ∀ j, |z j-c| ≤ 8) :
    rowVar z ≤ 64 := by
  have hsq : (∑ j, (z j - c)^2) ≤ ∑ _ : Fin 18, (64 : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    have h := sq_le_sq.mpr (show |z j-c| ≤ |(8 : ℝ)| by simpa using hz j)
    norm_num at h
    exact h
  norm_num at hsq
  let m := rowMean z
  have hs : (∑ j, z j) = 18*m := by
    dsimp [m, rowMean]
    ring
  have h : (∑ j, (z j - m)^2) = (∑ j, (z j - c)^2) - 18 * (m-c)^2 := by
    calc
      _ = ∑ j, ((z j-c)^2 + 2*(c-m)*z j + (m^2-c^2)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        ring
  unfold rowVar
  change (∑ j, (z j - m)^2) / (↑(18 : ℕ) : ℝ) ≤ 64
  rw [h]
  norm_num
  nlinarith [sq_nonneg (m-c)]

private theorem firstNormalize_half (z : EuclideanSpace ℝ (Fin 18)) (ε : ℝ) :
    ((exactNormalize ε z) 2 - (exactNormalize ε z) 11)/2 =
      ((z 2-z 11)/2) / Real.sqrt (rowVar (WithLp.ofLp z) + ε) := by
  simp only [exactNormalize, lnEps, WithLp.ofLp_toLp, one_mul, add_zero]
  ring

private noncomputable def preOutput (ε : ℝ) (z : EuclideanSpace ℝ (Fin 18)) : ℝ :=
  256 * (1 + ε) * (((z 2-z 11)/2) / Real.sqrt (rowVar (WithLp.ofLp z) + ε))

private theorem firstTail_eq (W : LayerWeights 18) (b : LayerBiases W) (ε : ℝ)
    (hff : ∀ (u : EuclideanSpace ℝ (Fin 18)) (j : Fin 18),
      exactFfnResidual W b u j =
      if j = 3 then 256*(1+ε)*((u 2-u 11)/2)
      else if j = 12 then -(256*(1+ε)*((u 2-u 11)/2)) else 0)
    (z : EuclideanSpace ℝ (Fin 18)) (j : Fin 18) :
    exactLayerTail W b ε z j =
      outputPair (preOutput ε z) j / Real.sqrt ((preOutput ε z)^2/9 + ε) := by
  have hpair : WithLp.ofLp (exactFfnResidual W b (exactNormalize ε z)) =
      outputPair (preOutput ε z) := by
    funext k
    change exactFfnResidual W b (exactNormalize ε z) k = _
    rw [hff, firstNormalize_half]
    rfl
  unfold exactLayerTail exactNormalize
  change lnEps ε (fun _ => 1) (fun _ => 0)
    (WithLp.ofLp (exactFfnResidual W b (exactNormalize ε z))) j = _
  rw [hpair]
  simp only [lnEps, outputPair_mean, outputPair_var, one_mul, add_zero, sub_zero]

private theorem normalizedPair_abs_le (ε : ℝ) (he : 0 < ε) (a : ℝ) :
    |a / Real.sqrt (a^2/9 + ε)| ≤ 3 := by
  have ht : 0 < a^2/9 + ε := by positivity
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr ht), div_le_iff₀ (Real.sqrt_pos.mpr ht)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt ht.le]
  linarith

/-- This property holds also on rows before EOS, without any signal assumption. -/
theorem firstTail_shape (W : LayerWeights 18) (b : LayerBiases W) (ε : ℝ) (he : 0 < ε)
    (hff : ∀ (u : EuclideanSpace ℝ (Fin 18)) (j : Fin 18),
      exactFfnResidual W b u j =
      if j = 3 then 256*(1+ε)*((u 2-u 11)/2)
      else if j = 12 then -(256*(1+ε)*((u 2-u 11)/2)) else 0)
    (z : EuclideanSpace ℝ (Fin 18)) :
    let y := exactLayerTail W b ε z
    (∀ j, j ≠ 3 → j ≠ 12 → y j = 0) ∧ y 3 + y 12 = 0 ∧ |y 3| ≤ 3 := by
  dsimp only
  refine ⟨fun j h3 h12 => ?_, ?_, ?_⟩
  · rw [firstTail_eq W b ε hff]
    simp [outputPair, h3, h12]
  · rw [firstTail_eq W b ε hff, firstTail_eq W b ε hff]
    simp [outputPair, show (12 : Fin 18) ≠ 3 by decide, neg_div]
  · rw [firstTail_eq W b ε hff]
    simpa [outputPair] using normalizedPair_abs_le ε he (preOutput ε z)

private theorem preOutput_large (ε V r : ℝ) (he : 0 < ε) (hV : 0 ≤ V)
    (hV' : V ≤ 64) (hr : 1 / 32 ≤ |r|) :
    let a := 256*(1+ε)*(r/Real.sqrt (V+ε))
    Real.sqrt (a^2/9 + ε) < |a| := by
  have h : 0 < V+ε := by positivity
  have hr2 : 1 / 1024 ≤ r^2 := by
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/32) hr 2
    rw [sq_abs] at hs
    norm_num at hs
    exact hs
  let a := 256*(1+ε)*(r/Real.sqrt (V+ε))
  have hlarge : 9*ε < 8*a^2 := by
    have heq : a^2 = 256^2*(1+ε)^2*r^2/(V+ε) := by
      unfold a
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt h.le]
      ring
    rw [heq, ← mul_div_assoc, lt_div_iff₀ h]
    have hprod := mul_le_mul_of_nonneg_left hr2 (by positivity :
      0 ≤ 8*(256^2*(1+ε)^2))
    nlinarith [mul_le_mul_of_nonneg_left hV' he.le, sq_nonneg ε]
  change Real.sqrt (a^2/9+ε) < |a|
  by_contra! hbad
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hbad 2
  rw [sq_abs, Real.sq_sqrt (by positivity)] at hsq
  linarith

theorem firstTail_spec (W : LayerWeights 18) (b : LayerBiases W) (ε : ℝ) (he : 0 < ε)
    (hff : ∀ (u : EuclideanSpace ℝ (Fin 18)) (j : Fin 18),
      exactFfnResidual W b u j =
      if j = 3 then 256*(1+ε)*((u 2-u 11)/2)
      else if j = 12 then -(256*(1+ε)*((u 2-u 11)/2)) else 0)
    (z : EuclideanSpace ℝ (Fin 18)) (c : ℝ) (hz : ∀ j, |z j-c| ≤ 8) :
    let y := exactLayerTail W b ε z
    (∀ j, j ≠ 3 → j ≠ 12 → y j = 0) ∧ y 3 + y 12 = 0 ∧ |y 3| ≤ 3 ∧
      (1/32 ≤ (z 2-z 11)/2 → 1 < y 3) ∧ ((z 2-z 11)/2 ≤ -(1/32) → y 3 < -1) := by
  obtain ⟨hs, hp, hu⟩ := firstTail_shape W b ε he hff z
  refine ⟨hs, hp, hu, ?_⟩
  rw [firstTail_eq W b ε hff]
  simp only [outputPair, ↓reduceIte]
  let V := rowVar (WithLp.ofLp z)
  have hv : 0 ≤ V := rowVar_nonneg _
  have hv' : V ≤ 64 := first_variance_le (WithLp.ofLp z) c hz
  let r := (z 2-z 11)/2
  have ha : preOutput ε z = 256 * (1+ε) * (r / Real.sqrt (V+ε)) := rfl
  have hroot : 0 < Real.sqrt ((preOutput ε z)^2/9 + ε) := by positivity
  constructor
  · intro hr
    have hbig : Real.sqrt ((preOutput ε z)^2/9 + ε) < |preOutput ε z| :=
      preOutput_large ε V r he hv hv' (hr.trans (le_abs_self r))
    have hpos : 0 < preOutput ε z := by
      have hrp : 0 < r := lt_of_lt_of_le (by norm_num) hr
      rw [ha]
      positivity
    rw [abs_of_pos hpos] at hbig
    rwa [lt_div_iff₀ hroot, one_mul]
  · intro hr
    have hbig : Real.sqrt ((preOutput ε z)^2/9 + ε) < |preOutput ε z| :=
      preOutput_large ε V r he hv hv' (by
        have hneg := neg_le_abs r
        change r ≤ -(1/32) at hr
        linarith)
    have hneg : preOutput ε z < 0 := by
      have hrn : r < 0 := lt_of_le_of_lt hr (by norm_num)
      rw [ha]
      exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos hrn (by positivity))
    rw [abs_of_neg hneg] at hbig
    rw [div_lt_iff₀ hroot]
    linarith

end CoconutDecember.PET7FirstEOS

namespace CoconutDecember.PET7FirstEOS

open I4 I10 J5 PEJ5KVOnline PEJ5KVRow PEJ5KVSavedError
open PEJ6OnlineTrajectoryError PEJ6QuadraticWindowGain PEJ6CertifiedPositionWindow
open PEJ6StandardOnlineTrajectory

set_option maxHeartbeats 1200000

/-- Token table: BOS, 0, 1, EOS. After EOS the evaluator feeds back its
stored hidden vector, including all coordinates outside the output pair. -/
def tokens (w : List Bool) : ℕ → Option (Fin 4)
  | 0 => some 0
  | j+1 => match w[j]? with
    | some bit => some (if bit then 2 else 1)
    | none => if j = w.length then some 3 else none

theorem tokens_eos (w : List Bool) : tokens w (w.length+1) = some 3 := by
  simp [tokens]

theorem tokens_bit (w : List Bool) (j : Fin w.length) :
    tokens w (j.val+1) = some (if w[j.val] then 2 else 1) := by
  simp [tokens]

theorem tokens_feedback (w : List Bool) {i : ℕ} (hi : w.length + 2 ≤ i) :
    tokens w i = none := by
  cases i with
  | zero => omega
  | succ j =>
    simp [tokens, List.getElem?_eq_none (show w.length ≤ j by omega),
      show j ≠ w.length by omega]

def embedding (t : Fin 4) (j : Fin 18) : ℚ :=
  if t = 0 then (if j = 0 then 1 else 0) - (if j = 9 then 1 else 0)
  else if t = 2 then (if j = 1 then 1 else 0) - (if j = 10 then 1 else 0)
  else 0

/-- A fixed multiplier for the geometric schedule in (2.6). -/
def multiplier : ℕ := 12

theorem linear_precision (n i : ℕ) :
    rowPrecision multiplier 1 n i = 12 * (n+2+i) := by
  simp [rowPrecision, multiplier, Nat.add_right_comm]

theorem unit_bound (n i : ℕ) :
    (rowUnit (rowPrecision multiplier 1 n i) : ℝ) ≤ 1 / 4096 := by
  have hq : 12 ≤ rowPrecision multiplier 1 n i := by rw [linear_precision]; omega
  have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq
  norm_num [rowUnit] at h ⊢
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4096) h

/-- The geometric schedule also satisfies the pointwise part of (L.1).
For this network the local proof only needs the uniform bound above. -/
theorem unit_decay (n i : ℕ) :
    (rowUnit (rowPrecision multiplier 1 n i) : ℝ) ≤
      (1 / 4096 : ℝ) / ((n + 2 + i : ℕ) : ℝ)^2 := by
  let m := n + 2 + i
  have hq : 12 + m * 2 ≤ rowPrecision multiplier 1 n i := by
    rw [linear_precision]
    dsimp [m]
    omega
  have hm : (m : ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hd : (4096 : ℝ) * (m : ℝ)^2 ≤ (2:ℝ)^(rowPrecision multiplier 1 n i) := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq)
    rw [pow_add, pow_mul]
    norm_num
    exact pow_le_pow_left₀ (by positivity) hm 2
  have hm0 : (0:ℝ) < m := by dsimp [m]; positivity
  change (rowUnit _ : ℝ) ≤ (1 / 4096 : ℝ) / (m : ℝ)^2
  unfold rowUnit
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
    show (1/4096:ℝ)/(m:ℝ)^2 = 1/(4096*(m:ℝ)^2) by ring]
  exact one_div_le_one_div_of_le (by positivity) hd

private theorem raw_sum (t : Fin 4) :
    (∑ j : Fin 18, (embedding t j : ℝ)) = 0 := by
  rw [← Rat.cast_sum]
  by_cases hb : t = 0
  · simp [embedding, hb, Finset.sum_sub_distrib]
  by_cases hf : t = 2 <;> simp [embedding, hb, hf, Finset.sum_sub_distrib]

private theorem raw_bound (t : Fin 4) (j : Fin 18) : |(embedding t j : ℝ)| ≤ 3 := by
  unfold embedding
  split_ifs <;> norm_num

private theorem raw_r (t : Fin 4) : half (fun j => (embedding t j : ℝ)) 2 = 0 := by
  change ((embedding t 2 : ℝ) - embedding t 11) / 2 = 0
  fin_cases t <;> norm_num [embedding, Fin.ext_iff]

private theorem raw_marker (w : List Bool) {i : ℕ} {t : Fin 4} (ht : tokens w i = some t) :
    half (fun j => (embedding t j : ℝ)) 1 - half (fun j => (embedding t j : ℝ)) 0 / 6 =
      benchmark w i := by
  change ((embedding t 1 : ℝ) - embedding t 10) / 2 -
    ((embedding t 0 : ℝ) - embedding t 9) / 2 / 6 = _
  cases i with
  | zero =>
    change some (0 : Fin 4) = some t at ht
    cases ht
    norm_num [Fin.ext_iff, embedding, benchmark]
  | succ i =>
    cases h : w[i]? with
    | some b =>
      cases b <;> simp [tokens, h] at ht <;> subst t <;> norm_num [Fin.ext_iff, embedding, benchmark, h]
    | none =>
      by_cases hi : i = w.length
      · simp [tokens, hi] at ht
        subst t
        norm_num [Fin.ext_iff, embedding, benchmark, h]
      · simp [tokens, h, hi] at ht

/-- The centered part used to compare a prepared row with the benchmark.
Only the previous local exact output is used at a feedback event. -/
private def Base (w : List Bool) (i : ℕ) (u : Fin 18 → ℝ) : Prop :=
  (∑ j, u j) = 0 ∧ (∀ j, |u j| ≤ 3) ∧ half u 2 = 0 ∧
    half u 1 - half u 0 / 6 = benchmark w i

private theorem feedback_base (w : List Bool) {i : ℕ} (ht : tokens w i = none)
    (u : Fin 18 → ℝ) (hs : ∀ j, j ≠ 3 → j ≠ 12 → u j = 0)
    (hp : u 3 + u 12 = 0) (hb : |u 3| ≤ 3) : Base w i u := by
  have hi : w.length + 1 ≤ i := by
    cases i with
    | zero => cases ht
    | succ j =>
      by_contra! hj
      have hl : j < w.length := by omega
      simp [tokens, List.getElem?_eq_getElem hl] at ht
  have hu : u = fun j => (if j = 3 then u 3 else 0) + (if j = 12 then u 12 else 0) := by
    funext j
    by_cases h : j = 3
    · subst j
      norm_num [Fin.ext_iff]
    by_cases hk : j = 12
    · subst j
      norm_num [Fin.ext_iff]
    simp [h, hk, hs j h hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hu]
    simpa [Finset.sum_add_distrib] using hp
  · intro j
    by_cases hj : j = 3
    · rwa [hj]
    by_cases hk : j = 12
    · rw [hk, show u 12 = -u 3 by linarith, abs_neg]
      exact hb
    rw [hs j hj hk]
    norm_num
  · change (u 2 - u 11) / 2 = 0
    rw [hs 2 (by decide) (by decide), hs 11 (by decide) (by decide)]
    norm_num
  · change (u 1 - u 10)/2 - (u 0 - u 9)/2/6 = _
    rw [hs 1 (by decide) (by decide), hs 10 (by decide) (by decide),
      hs 0 (by decide) (by decide), hs 9 (by decide) (by decide), benchmark_after w hi]
    norm_num

private def Prepared (w : List Bool) (i : ℕ) (x : Fin 18 → ℝ) (c : ℝ) : Prop :=
  |(∑ j, x j) / 18 - benchmarkScore i| ≤ 3/8192 ∧
  |half x 1 - half x 0 / 6 - benchmark w i| ≤ 2/4096 ∧
  |half x 2| ≤ 1/4096 ∧ (∀ j, |x j - c| ≤ 4)

private theorem prepared_of_base {w : List Bool} {i : ℕ} (x u : Fin 18 → ℝ) (c : ℝ)
    (hc : |c - benchmarkScore i| ≤ 1/8192) (hu : Base w i u)
    (hx : ∀ j, |x j - (u j + c)| ≤ 1/8192) : Prepared w i x c := by
  obtain ⟨hs, hb, hr, hv⟩ := hu
  have hh (j : Fin 9) : |half x j - half u j| ≤ 1/8192 := by
    obtain ⟨a,b⟩ := abs_le.mp (hx (Fin.castAdd 9 j))
    obtain ⟨d,e⟩ := abs_le.mp (hx (Fin.natAdd 9 j))
    unfold half
    apply abs_le.mpr
    constructor <;> linarith only [a,b,d,e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (Finset.abs_sum_le_sum_abs (fun j => x j - (u j + c)) Finset.univ).trans
      (Finset.sum_le_sum (fun j _ => hx j))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    obtain ⟨a,b⟩ := abs_le.mp h
    obtain ⟨d,e⟩ := abs_le.mp hc
    apply abs_le.mpr
    constructor <;> norm_num at a b <;> linarith only [a,b,d,e]
  · obtain ⟨a,b⟩ := abs_le.mp (hh 1)
    obtain ⟨d,e⟩ := abs_le.mp (hh 0)
    apply abs_le.mpr
    constructor <;> linarith only [a,b,d,e,hv]
  · have h := hh 2
    rw [hr, sub_zero] at h
    exact h.trans (by norm_num)
  · intro j
    obtain ⟨a,b⟩ := abs_le.mp (hx j)
    obtain ⟨d,e⟩ := abs_le.mp (hb j)
    apply abs_le.mpr
    constructor <;> linarith only [a,b,d,e]

/-- All parameters and the table are independent of the raw word.
Only the source events and the length in the precision plan depend on it. -/
def model (ε : ℚ) (w : List Bool) : StandardModel (net ε) 4 where
  embedding := embedding
  rows := tokens w
  bias := bias ε
  eps := ε
  a := multiplier
  k0 := 1
  len := w.length
  dmax := 18

private theorem base_gt : (1 : ℚ) < 4 := by norm_num

def run (ε : ℚ) (w : List Bool) (i : ℕ) : Option (State (net ε) i) :=
  runStandardOnline (model ε w) 4 base_gt i

def offsetAt (ε : ℚ) (w : List Bool) (i : ℕ) : ℚ :=
  standardOffset (model ε w) 4 base_gt i

def event (ε : ℚ) (w : List Bool) (i : ℕ) : Input 18 :=
  numericInput (standardMode (model ε w) i) (offsetAt ε w i)

theorem run_exists (ε : ℚ) (w : List Bool) (i : ℕ) :
    ∃ (out : State (net ε) (i+1)) (z : Fin 18 → ℚ), run ε w (i+1) = some out ∧
      out.hidden = some z := by
  have hfirst : event ε w 0 = .raw (fun j => embedding 0 j + offsetAt ε w 0) := rfl
  exact runOnline_has_hidden (net ε) (standardRadius (model ε w) 4) (bias ε)
    ε true multiplier 1 w.length 18 (event ε w) hfirst i

private theorem coord_dist {d : ℕ} (x : Fin d → ℚ) (u : EuclideanSpace ℝ (Fin d))
    {a : ℝ} (h : dist (realVector x) u ≤ a) (j : Fin d) : |(x j : ℝ) - u j| ≤ a := by
  rw [← Real.dist_eq]
  exact (PiLp.dist_apply_le (realVector x) u j).trans h

theorem offsetAt_bound (ε : ℚ) (w : List Bool) (i : ℕ) :
    |(offsetAt ε w i : ℝ) - benchmarkScore i| ≤ 1/8192 := by
  have h := offset_error (model ε w) 4 base_gt i
  have he : exactWindow_offset 4 i = benchmarkScore i := by
    norm_num [exactWindow_offset, benchmarkScore, PEGeometricReference.offset, neg_mul]
  rw [he] at h
  exact h.trans ((div_le_div_of_nonneg_right (unit_bound w.length (i+1))
    (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num))

private theorem actual_row {ε : ℚ} (he : 0 < ε) (w : List Bool) {i : ℕ}
    {next : State (net ε) (i+1)} (hn : run ε w (i+1) = some next) :
    ∃ (prev : State (net ε) i) (x z : Fin 18 → ℚ),
      run ε w i = some prev ∧ (event ε w i).prepare prev.hidden = some x ∧
      next.hidden = some z ∧
      dist (realVector z) (exactPrefix (net ε) (bias ε) ε prev.cache (realVector x) 1 le_rfl)
        ≤ 1/8192 ∧
      next.birth 0 0 (Fin.last i) = currentBirth (net := net ε)
        (standardRadius (model ε w) 4 i) ε true multiplier 1 w.length 18 i 0 ∧
      |((next.cache 0 0 (Fin.last i)).key 0 : ℝ) - (∑ j, (x j : ℝ))/18| ≤ 1/8192 ∧
      |((next.cache 0 0 (Fin.last i)).value 0 : ℝ) -
        (half (fun j => (x j : ℝ)) 1 - half (fun j => (x j : ℝ)) 0/6)| ≤ 1/8192 := by
  obtain ⟨prev, x, z, hp, hx, hz, herr, hkv⟩ :=
    local_update (model ε w) 4 base_gt ⟨0, rfl⟩ (by decide) (by change 0 < 12; decide) he
      (by change 18 ≤ 18; decide) (fun _ _ => by change 0 < 9; decide)
      (fun _ _ => by change 9 ≤ 18; decide) (fun _ _ => by change 9 ≤ 18; decide) hn
  have hu : (rowUnit (rowPrecision multiplier 1 w.length (i+1)) : ℝ) / 2 ≤ 1/8192 :=
    (div_le_div_of_nonneg_right (unit_bound w.length (i+1))
      (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)
  obtain ⟨hb,hk,hv⟩ := hkv 0 0
  refine ⟨prev,x,z,hp,hx,hz,herr.trans hu,hb,?_,?_⟩
  · rw [← key_zero (fun j => (x j : ℝ))]
    exact coord_dist _ _ (hk.trans hu) 0
  · rw [← value_zero (fun j => (x j : ℝ))]
    exact coord_dist _ _ (hv.trans hu) 0

/-- For feedback the comparison vector is the preceding *local* exact output.
Its support and pairing are independent of the size or sign of the head read. -/
private theorem prepared_at {ε : ℚ} (he : 0 < ε) (w : List Bool) {i : ℕ}
    {prev : State (net ε) i} {x : Fin 18 → ℚ} (hp : run ε w i = some prev)
    (hx : (event ε w i).prepare prev.hidden = some x) :
    Prepared w i (fun j => (x j : ℝ)) (offsetAt ε w i) := by
  have hc := offsetAt_bound ε w i
  cases ht : tokens w i with
  | some t =>
    have hx' : (fun j => embedding t j + offsetAt ε w i) = x := by
      have hr : event ε w i = .raw (fun j => embedding t j + offsetAt ε w i) := by
        simp only [event, standardMode, model, ht, numericInput]
      rw [hr] at hx
      exact Option.some.inj hx
    subst x
    apply prepared_of_base _ (fun j => (embedding t j : ℝ)) _ hc
      ⟨raw_sum t, raw_bound t, raw_r t, raw_marker w ht⟩
    intro j
    norm_num
  | none =>
    cases i with
    | zero => cases ht
    | succ k =>
      obtain ⟨before,u,z,_,_,hz,herr,_⟩ := actual_row he w hp
      have hf : event ε w (k+1) = .feedback (offsetAt ε w (k+1)) := by
        simp only [event, standardMode, model, ht, numericInput]
      rw [hf,hz] at hx
      have heq : (fun j => z j + offsetAt ε w (k+1)) = x := Option.some.inj hx
      subst x
      rw [exactPrefix_eq] at herr
      let a := realVector u + pairedAtR (headSignal ε before.cache (realVector u))
      let y := exactLayerTail (net ε 0) (bias ε 0) ε a
      have hs := firstTail_shape (net ε 0) (bias ε 0) ε (by exact_mod_cast he)
        (exactFfnResidual_apply ε) a
      have hu : Base w (k+1) (WithLp.ofLp y) :=
        feedback_base w ht _ hs.1 hs.2.1 hs.2.2
      apply prepared_of_base _ _ _ hc hu
      intro j
      rw [Rat.cast_add, add_sub_add_right_eq_sub]
      exact coord_dist z y herr j

/-- Read a physical record where it was born, then transport it without
re-rounding to the observation prefix. The record keeps its original grid. -/
theorem saved_lanes {ε : ℚ} (he : 0 < ε) (w : List Bool) {i : ℕ}
    {out : State (net ε) i} (hrun : run ε w i = some out) (j : Fin i) :
    out.birth 0 0 j = currentBirth (net := net ε) (standardRadius (model ε w) 4 j.val)
      ε true multiplier 1 w.length 18 j.val 0 ∧
    |((out.cache 0 0 j).key 0 : ℝ) - benchmarkScore j.val| ≤ 2 * (1/4096 : ℝ) ∧
    |((out.cache 0 0 j).value 0 : ℝ) - benchmark w j.val| ≤ 3 * (1/4096 : ℝ) := by
  obtain ⟨born, _, hborn, _⟩ := run_exists ε w j.val
  obtain ⟨prev, x, _, hprev, hx, _, _, hb, hk, hv⟩ := actual_row he w hborn
  obtain ⟨hmean,hval,_⟩ := prepared_at he w hprev hx
  have hkeep := standard_cache_persists (model ε w) 4 base_gt
    (show j.val + 1 ≤ i from j.isLt) hborn hrun 0 0 (Fin.last j.val)
  have hcache : out.cache 0 0 j = born.cache 0 0 (Fin.last j.val) := hkeep.1
  refine ⟨hkeep.2.trans hb, ?_, ?_⟩
  · rw [hcache]
    exact (abs_sub_le _ _ _).trans ((add_le_add hk hmean).trans (by norm_num))
  · rw [hcache]
    exact (abs_sub_le _ _ _).trans ((add_le_add hv hval).trans (by norm_num))

/-- All heads, including the inactive one, use the evaluator's actual
birth precisions and retain the stored words. -/
theorem cache_invariant (ε : ℚ) (w : List Bool) {s t : ℕ} (hst : s ≤ t)
    {before : State (net ε) s} {after : State (net ε) t}
    (hb : run ε w s = some before) (ha : run ε w t = some after) :
    OnBirthGrid after ∧ ∀ j h (i : Fin s),
      after.cache j h (i.castLE hst) = before.cache j h i ∧
      after.birth j h (i.castLE hst) = before.birth j h i := by
  exact ⟨runOnline_onGrid (net ε) (standardRadius (model ε w) 4) (bias ε)
    ε true multiplier 1 w.length 18 (event ε w) t ha,
    standard_cache_persists (model ε w) 4 base_gt hst hb ha⟩

/-- All the scores and values seen by the exact row on the incoming
record, including the fresh projection of the current position. -/
private theorem head_gap {ε : ℚ} (he : 0 < ε) (w : List Bool) {i : ℕ}
    (hi : w.length + 2 ≤ i + 1) {prev : State (net ε) i} {x : Fin 18 → ℚ}
    (hp : run ε w i = some prev) (hx : (event ε w i).prepare prev.hidden = some x) :
    let z := realVector x + pairedAtR (headSignal ε prev.cache (realVector x))
    (∀ j, |z j - (offsetAt ε w i : ℝ)| ≤ 8) ∧
    (firstBit w = true → 1/32 < (z 2 - z 11)/2) ∧
    (firstBit w = false → (z 2 - z 11)/2 < -(1/32 : ℝ)) := by
  let u := fun j => (x j : ℝ)
  let score : Fin (i+1) → ℝ := Fin.snoc (fun k => ((prev.cache 0 0 k).key 0 : ℝ))
    ((∑ k, u k) / 18)
  let value : Fin (i+1) → ℝ := Fin.snoc (fun k => ((prev.cache 0 0 k).value 0 : ℝ))
    (half u 1 - half u 0 / 6)
  obtain ⟨hm, hv, hr, hu⟩ := prepared_at he w hp hx
  have hs (j : Fin (i+1)) : |score j - benchmarkScore j.val| ≤ 2 * (1/4096 : ℝ) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [show score (Fin.last i) = (∑ k, u k) / 18 by simp [score]]
      exact hm.trans (by norm_num)
    · rw [show score k.castSucc = ((prev.cache 0 0 k).key 0 : ℝ) by simp [score]]
      exact (saved_lanes he w hp k).2.1
  have ht (j : Fin (i+1)) : |value j - benchmark w j.val| ≤ 3 * (1/4096 : ℝ) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [show value (Fin.last i) = half u 1 - half u 0 / 6 by simp [value]]
      exact hv.trans (by norm_num)
    · rw [show value k.castSucc = ((prev.cache 0 0 k).value 0 : ℝ) by simp [value]]
      exact (saved_lanes he w hp k).2.2
  let a := headSignal ε prev.cache (realVector x)
  have ha : |a| ≤ 2 := first_read_abs_le_two score value ht
  have hw (j : Fin 18) : |pairedAtR a j| ≤ 2 := by
    change |if j = 2 then a else if j = 11 then -a else 0| ≤ 2
    split_ifs
    · exact ha
    · rwa [abs_neg]
    · norm_num
  let z := realVector x + pairedAtR a
  have hz : (z 2 - z 11)/2 = half u 2 + PEGeometricHeadError.laneSum score value := by
    change (u 2 + a - (u 11 + -a))/2 = (u 2 - u 11)/2 + a
    ring
  refine ⟨?_, ?_⟩
  · intro j
    change |u j + pairedAtR a j - (offsetAt ε w i : ℝ)| ≤ 8
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add (hu j) (hw j)).trans (by norm_num))
  · change (firstBit w = true → 1 / 32 < (z 2 - z 11) / 2) ∧
      (firstBit w = false → (z 2 - z 11) / 2 < -(1/32 : ℝ))
    rw [hz]
    exact first_signal hi score value hs ht (half u 2) hr

/-- The *stored* positive-half output at EOS or any later position.
The strict inequalities give slack for the inclusive decision convention. -/
theorem stored_gap {ε : ℚ} (he : 0 < ε) (w : List Bool) {i : ℕ}
    (hi : w.length + 2 ≤ i + 1) {out : State (net ε) (i+1)} {z : Fin 18 → ℚ}
    (hr : run ε w (i+1) = some out) (hz : out.hidden = some z) :
    (firstBit w = true → 1/2 < z 3) ∧ (firstBit w = false → z 3 < 1/4) := by
  obtain ⟨prev,x,z',hp,hx,hz',herr,_⟩ := actual_row he w hr
  have hsame := Option.some.inj (hz'.symm.trans hz)
  subst z'
  obtain ⟨hrange,hpos,hneg⟩ := head_gap he w hi hp hx
  let a := realVector x + pairedAtR (headSignal ε prev.cache (realVector x))
  have htail := firstTail_spec (net ε 0) (bias ε 0) ε (by exact_mod_cast he)
    (exactFfnResidual_apply ε) a (offsetAt ε w i) hrange
  rw [exactPrefix_eq] at herr
  obtain ⟨hl,hu⟩ := abs_le.mp (coord_dist _ _ herr 3)
  constructor
  · intro hb
    have h := htail.2.2.2.1 (hpos hb).le
    have h' : (1:ℝ)/2 < (z 3 : ℝ) := by linarith only [hl,h]
    have hr' : ((1/2 : ℚ) : ℝ) < (z 3 : ℝ) := by push_cast; exact h'
    exact Rat.cast_lt.mp hr'
  · intro hb
    have h := htail.2.2.2.2 (hneg hb).le
    have h' : (z 3 : ℝ) < (1:ℝ)/4 := by linarith only [hu,h]
    have hr' : (z 3 : ℝ) < ((1/4 : ℚ) : ℝ) := by push_cast; exact h'
    exact Rat.cast_lt.mp hr'

/-- FIRST is the set of binary words beginning with 1. -/
def FIRST (w : List Bool) : Prop := ∃ u, w = true :: u

theorem firstBit_iff (w : List Bool) : firstBit w = true ↔ FIRST w := by
  cases w with
  | nil => simp [firstBit, FIRST]
  | cons b tail => simp [firstBit, FIRST]

/-- The complete hidden vector returned by the unique online execution
after EOS and exactly s feedback steps. -/
def observation (ε : ℚ) (w : List Bool) (s : ℕ) : Option (Fin 18 → ℚ) :=
  (run ε w (w.length + 2 + s)).bind State.hidden

theorem recognizes_FIRST {ε : ℚ} (he : 0 < ε) (w : List Bool) (s : ℕ) :
    ∃ z, observation ε w s = some z ∧
      (FIRST w → (1:ℚ)/2 < z 3) ∧ (¬ FIRST w → z 3 < (1:ℚ)/4) := by
  let i := w.length + 1 + s
  have hi : w.length + 2 + s = i + 1 := by dsimp [i]; omega
  obtain ⟨out,z,hr,hz⟩ := run_exists ε w i
  obtain ⟨hp,hn⟩ := stored_gap he w (by omega : w.length + 2 ≤ i+1) hr hz
  refine ⟨z, ?_, fun h => hp ((firstBit_iff w).mpr h), fun h => hn ?_⟩
  · unfold observation
    rw [hi,hr,Option.bind_some,hz]
  · cases hbit : firstBit w with
    | false => rfl
    | true => exact (h ((firstBit_iff w).mp hbit)).elim

theorem first_positive_eos {ε : ℚ} (he : 0 < ε) (u : List Bool) :
    ∃ z, observation ε (true :: u) 0 = some z ∧ (1:ℚ)/2 ≤ z 3 := by
  obtain ⟨z,hz,hp,_⟩ := recognizes_FIRST he (true :: u) 0
  exact ⟨z,hz,(hp ⟨u,rfl⟩).le⟩

theorem first_negative_all {ε : ℚ} (he : 0 < ε) (w : List Bool) (h : ¬ FIRST w) (s : ℕ) :
    ∃ z, observation ε w s = some z ∧ z 3 < (1:ℚ)/4 := by
  obtain ⟨z,hz,_,hn⟩ := recognizes_FIRST he w s
  exact ⟨z,hz,hn h⟩

theorem empty_negative_all {ε : ℚ} (he : 0 < ε) (s : ℕ) :
    ∃ z, observation ε [] s = some z ∧ z 3 < (1:ℚ)/4 :=
  first_negative_all he [] (by simp [FIRST]) s

/-- The comparison reads the stored rational coordinate directly. -/
def acceptsAt (ε : ℚ) (w : List Bool) (s : ℕ) : Bool :=
  (observation ε w s).any (fun z => decide ((1:ℚ)/2 ≤ z 3))

theorem acceptsAt_iff_FIRST {ε : ℚ} (he : 0 < ε) (w : List Bool) (s : ℕ) :
    acceptsAt ε w s = true ↔ FIRST w := by
  obtain ⟨z,hz,hp,hn⟩ := recognizes_FIRST he w s
  simp only [acceptsAt,hz,Option.any_some,decide_eq_true_eq]
  constructor
  · intro h
    by_contra hno
    linarith only [h,hn hno]
  · exact fun h => (hp h).le

-- Empty word, leading zeros/ones, and the change from input to feedback.
#guard List.ofFn (fun j : Fin 4 => tokens [] j.val) == [some 0, some 3, none, none]
#guard List.ofFn (fun j : Fin 5 => tokens [false,true] j.val) ==
  [some 0, some 1, some 2, some 3, none]
#guard ((model (1/2) [true]).a, (model (1/2) [true]).k0) == (12, 1)
#guard rowPrecision multiplier 1 1 3 == 72
#guard gain 1 == 512 && gain (1/2) == 384

end CoconutDecember.PET7FirstEOS
