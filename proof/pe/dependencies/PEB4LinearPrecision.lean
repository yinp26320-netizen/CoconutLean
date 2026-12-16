import PET1StandardRun

/-! The geometric five-block prompt with the linear schedule of (2.6). -/
namespace CoconutDecember.PEB4LinearPrecision

open I4 I10 J3 J5 PEJ5KVOnline PEJ5KVRow PEJ6OnlineTrajectoryError
open PEJ6StandardOnlineTrajectory PEB4StandardEOSHandoff PEB4CompactRuleWiring
open PET1RationalEps PET1StandardRun PEFixedRuleKeys
open PEJ6QuadraticWindowGain PldrLlm

variable {q m n : ℕ}

def linearModel (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (w : Fin n → Bool) :
    StandardModel (weights P eps) 4 :=
  { standardModel P eps a w with k0 := 1 }

def linearRun (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (w : Fin n → Bool) (t : ℕ) :=
  runStandardOnline (linearModel P eps a w) (compactBase m) (PEFixedBudgets.base_gt_one m) t

noncomputable def linearEvaluator (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ)
    (w : Fin n → Bool) :=
  standardProgram (linearModel P eps a w) (compactBase m) (PEFixedBudgets.base_gt_one m)

theorem linear_schedule (a n i : ℕ) :
    rowPrecision a 1 n i = a * (n+2+i) := by
  simp [rowPrecision, Nat.add_right_comm]

set_option maxHeartbeats 1500000

/-- The real reference uses the exact common offset. It does not consult a birth grid. -/
theorem ideal_linear (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (w : Fin n → Bool)
    (t : ℕ) :
    idealRun (linearEvaluator P eps a w) t = idealRun (standardEvaluator P eps a w) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [idealRun, idealRun, ih]
    rfl

private theorem first_raw (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat)
    (word : Fin n → Bool) : ∃ tok, (standardModel program eps a word).rows 0 = some tok := by
  cases hh : (standardModel program eps a word).rows 0 with
  | some x => exact ⟨x, rfl⟩
  | none =>
    have h := mode_prompt program eps a word ⟨0, by omega⟩
    simp only [standardMode, hh] at h
    contradiction

theorem linearRun_has_hidden (program : PEFixedMachine.Program q m) (eps : ℚ)
    (a : Nat) (word : Fin n → Bool) (t : Nat) :
    ∃ out y, linearRun program eps a word (t+1) = some out ∧ out.hidden = some y := by
  let model := linearModel program eps a word
  let p := linearEvaluator program eps a word
  let inputs := fun k => numericInput (p.mode k) (p.offset k)
  obtain ⟨tok, ht⟩ := first_raw program eps a word
  change model.rows 0 = some tok at ht
  have hraw : inputs 0 = .raw (fun k => model.embedding tok k + p.offset 0) := by
    change numericInput (standardMode model 0) (p.offset 0) = _
    simp only [standardMode, ht, numericInput]
  exact runOnline_has_hidden (weights program eps) p.radii p.bias p.eps p.pe p.a p.k0
    p.len p.dmax inputs hraw t

theorem linear_through_firstFeedback
    (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat) (word : Fin n → Bool) :
    let p := linearEvaluator program eps a word
    ∃ (eos : State (weights program eps) (n+2))
      (next : State (weights program eps) (n+3)) (hidden : Fin (halfWidth q m + halfWidth q m) → ℚ),
      linearRun program eps a word (n+2) = some eos ∧
      linearRun program eps a word (n+3) = some next ∧
      eos.hidden = some hidden ∧
      PEJ5KVOnline.step (p.radii (n+2)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax eos
        (.feedback (p.offset (n+2))) = some next ∧
      (Input.feedback (p.offset (n+2))).prepare eos.hidden =
        some (fun c => hidden c + p.offset (n+2)) ∧
      (∀ j h (i : Fin (n+2)), next.cache j h i.castSucc = eos.cache j h i ∧
        next.birth j h i.castSucc = eos.birth j h i) ∧ OnBirthGrid next := by
  let p := linearEvaluator program eps a word
  let inputs := fun k => numericInput (p.mode k) (p.offset k)
  obtain ⟨eos, hidden, heos, hhidden⟩ := linearRun_has_hidden program eps a word (n+1)
  obtain ⟨next, _, hnext, _⟩ := linearRun_has_hidden program eps a word (n+2)
  have he : runOnline (weights program eps) p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      inputs (n+2) = some eos := heos
  have hn : runOnline (weights program eps) p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      inputs (n+3) = some next := hnext
  have hs : PEJ5KVOnline.step (p.radii (n+2)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax eos
      (inputs (n+2)) = some next := by
    change (runOnline (weights program eps) p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      inputs (n+2)).bind (fun old => PEJ5KVOnline.step (p.radii (n+2)) p.bias p.eps p.pe p.a p.k0
        p.len p.dmax old (inputs (n+2))) = some next at hn
    simpa only [he, Option.bind_some] using hn
  have hi : inputs (n+2) = .feedback (p.offset (n+2)) := by
    change numericInput (standardMode (standardModel program eps a word) (n+2)) _ = _
    rw [mode_feedback program eps a word le_rfl]
    rfl
  rw [hi] at hs
  have hgrid := runOnline_onGrid (weights program eps) p.radii p.bias p.eps p.pe p.a p.k0 p.len
    p.dmax inputs (n+2) he
  have spec := step_cache_spec (p.radii (n+2)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax hgrid hs
  exact ⟨eos, next, hidden, heos, hnext, hhidden, hs, by simp [Input.prepare, hhidden],
    spec.1, spec.2.2⟩



section CachePropagation

variable {d i : ℕ}

/-- Upper bound for each tail and for the normalization just before the cleanup FFN. -/
def blockGain (net : Fin 5 → LayerWeights d) (eps inputGain : ℚ) : ℚ :=
  1 + |inputGain| + |eps⁻¹| +
    ∑ j, |twoNormGain eps (matrixBound (net j).W1) (matrixBound (net j).W2)|

private theorem gain_bounds (net : Fin 5 → LayerWeights d) (eps inputGain : ℚ) :
    let g : ℝ := blockGain net eps inputGain
    1 ≤ g ∧ (inputGain : ℝ) ≤ g ∧ ((eps⁻¹ : ℚ) : ℝ) ≤ g ∧
      ∀ j, (twoNormGain eps (matrixBound (net j).W1) (matrixBound (net j).W2) : ℝ) ≤ g := by
  let A (j : Fin 5) := |twoNormGain eps (matrixBound (net j).W1) (matrixBound (net j).W2)|
  have hA (j : Fin 5) : 0 ≤ A j := abs_nonneg _
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hA j)
  have hx := abs_nonneg inputGain
  have hy := abs_nonneg eps⁻¹
  dsimp only [blockGain]
  refine ⟨?_, ?_, ?_, fun j => ?_⟩
  · exact_mod_cast (show (1 : ℚ) ≤ 1 + |inputGain| + |eps⁻¹| + ∑ j, A j by linarith)
  · apply (Rat.cast_le (K := ℝ)).mpr
    change inputGain ≤ 1 + |inputGain| + |eps⁻¹| + ∑ j, A j
    linarith [le_abs_self inputGain]
  · apply (Rat.cast_le (K := ℝ)).mpr
    change eps⁻¹ ≤ 1 + |inputGain| + |eps⁻¹| + ∑ j, A j
    linarith [le_abs_self eps⁻¹]
  · apply (Rat.cast_le (K := ℝ)).mpr
    apply (le_abs_self _).trans
    have hj : A j ≤ ∑ k, A k := Finset.single_le_sum (fun k _ => hA k) (Finset.mem_univ j)
    exact hj.trans (le_add_of_nonneg_left (by positivity))

private theorem prefix_cache_gain [NeZero d] (net : Fin 5 → LayerWeights d)
    (eps inputGain : ℚ) (heps : 0 < eps) (u v : RealRowCache net i) (y : RealVector d)
    {E : ℝ} (hE : 0 ≤ E)
    (hfirst : dist (realLayerHidden (net 0) (LayerBiases.zero _) eps (u 0) y)
      (realLayerHidden (net 0) (LayerBiases.zero _) eps (v 0) y) ≤ (inputGain : ℝ) * E)
    (htail : ∀ j : Fin 4, (net j.succ).WO = 0) (t : ℕ) (ht : t ≤ 5) :
    let bias := fun j => LayerBiases.zero (net j)
    dist (realPrefix net bias eps u y t ht).hidden (realPrefix net bias eps v y t ht).hidden ≤
      (blockGain net eps inputGain : ℝ)^t * E := by
  obtain ⟨_, hf, _, hgain⟩ := gain_bounds net eps inputGain
  let G : ℝ := blockGain net eps inputGain
  let b := fun j => LayerBiases.zero (net j)
  dsimp only
  induction t with
  | zero => simpa only [realPrefix, dist_self, pow_zero, one_mul] using hE
  | succ t ih =>
    cases t with
    | zero =>
      rw [pow_one]
      exact hfirst.trans (mul_le_mul_of_nonneg_right hf hE)
    | succ t =>
      let j : Fin 4 := ⟨t, by omega⟩
      let x := (realPrefix net b eps u y (t+1) (by omega)).hidden
      let z := (realPrefix net b eps v y (t+1) (by omega)).hidden
      change dist (realLayerHidden (net j.succ) (LayerBiases.zero _) eps (u j.succ) x)
        (realLayerHidden (net j.succ) (LayerBiases.zero _) eps (v j.succ) z) ≤ G^(t+1+1) * E
      rw [realLayerHidden_zeroWO _ _ _ _ (htail j), realLayerHidden_zeroWO _ _ _ _ (htail j)]
      refine (exactLayerTail_dist_le _ _ eps heps x z).trans ?_
      have hG : 0 ≤ G := zero_le_one.trans (gain_bounds net eps inputGain).1
      rw [pow_succ G (t+1), mul_comm (G^(t+1)), mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hgain j.succ) dist_nonneg).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) hG)

/-- In the four pure computation blocks both projections of every head vanish. -/
private theorem same_fresh (P : PEFixedMachine.Program q m) (eps : ℚ)
    (u v : RealRowCache (weights P eps) i) (y : RealVector (halfWidth q m + halfWidth q m))
    (j : Fin 5) (h : Fin (weights P eps j).headCount) :
    let net := weights P eps
    let b := fun k => LayerBiases.zero (net k)
    realProjectKV ((net j).heads h) (realPrefix net b eps u y j.val j.isLt.le).hidden =
      realProjectKV ((net j).heads h) (realPrefix net b eps v y j.val j.isLt.le).hidden := by
  refine Fin.cases ?_ (fun k => ?_) j h
  · intro h
    rfl
  · intro h
    have hk : ((weights P eps k.succ).heads h).WK = 0 := by fin_cases k <;> rfl
    have hv : ((weights P eps k.succ).heads h).WV = 0 := by fin_cases k <;> rfl
    dsimp only [realProjectKV]
    rw [hk, hv]
    simp [affineProjection, Matrix.mulVec, dotProduct]

end CachePropagation


/-- The actual incoming record embedded exactly into the real state space. -/
noncomputable def shadow {d i : ℕ} {net : Fin 5 → LayerWeights d} (s : State net i) :
    RealState net i :=
  ⟨fun j h k => ⟨realVector (s.cache j h k).key, realVector (s.cache j h k).value⟩,
    s.hidden.map realVector⟩

private theorem record_shadow {d i : ℕ} {net : Fin 5 → LayerWeights d} (s : State net i) :
    RecordClose 0 s (shadow s) := by
  constructor
  · change HiddenClose 0 s.hidden (s.hidden.map realVector)
    cases s.hidden <;> simp [HiddenClose]
  · intro j h k
    simp [shadow]

private theorem shadow_weaken {d i : Nat} {net : Fin 5 → LayerWeights d}
    {num : State net i} {ideal : RealState net i} {E F : ℝ}
    (h : RecordClose E num ideal) (hle : E ≤ F) : RecordClose F num ideal := by
  refine ⟨?_, fun j k b => ⟨(h.2 j k b).1.trans hle, (h.2 j k b).2.trans hle⟩⟩
  have hh := h.1
  cases hn : num.hidden <;> cases hi : ideal.hidden <;> simp only [HiddenClose, hn, hi] at hh ⊢
  all_goals first | exact hh | exact hh.trans hle

/-- One raw numerical step is compared with a real step on precisely its own stored cache.
The positional budget is charged only on this row. -/
theorem raw_local {d vocab i : Nat} [NeZero d] {net : Fin 5 → LayerWeights d}
    (model : StandardModel net vocab) (B : ℚ) (hB : 1 < B)
    (ha : 0 < model.a) (heps : 0 < model.eps) (hmax : d ≤ model.dmax)
    (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ model.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ model.dmax)
    {num : State net i} {next : State net (i+1)} {ideal : RealState net i}
    (hnum : runStandardOnline model B hB i = some num)
    (hnext : runStandardOnline model B hB (i+1) = some next)
    (hideal : idealRun (standardProgram model B hB) i = some ideal)
    {z : Fin d → ℚ} (hraw : standardMode model i = .raw z)
    {y : RealVector d} (hy : idealInput (standardMode model i)
      (PEJ6CertifiedPositionWindow.exactWindow_offset B i) ideal.hidden = some y) :
    let p := standardProgram model B hB
    let η := (rowUnit (rowPrecision model.a model.k0 model.len (i+1)) : ℝ)
    ∃ s, idealStep p (shadow num) = some s ∧ RecordClose η next s ∧
      ∀ x, (numericInput (p.mode i) (p.offset i)).prepare num.hidden = some x →
        dist (realVector (terminalInput net (p.radii i) p.bias p.eps p.pe p.a p.k0
          p.len p.dmax num.cache x))
          (exactNormalize p.eps (realPrefix net p.bias p.eps (shadow num).cache y 4 (by decide)).hidden)
          ≤ ((max 1 p.eps : ℚ) : ℝ) * η := by
  intro p η
  let base := standardBaseline model B
  let K := windowGain net model.eps base (i+1)
  have hK : (1 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast Nat.le_trans (by decide : 1 ≤ 2) (windowGain_ge_two net model.eps base (i+1))
  have hbase (j : Fin 5) : 0 ≤ base j := by
    unfold base standardBaseline
    split
    · exact add_nonneg ((by positivity : (0 : ℚ) ≤ (d : ℚ)+1).trans
        (normalizedRadius_le_noPERadius model.embedding j))
        (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB.le))
    · unfold normalizedRadius
      positivity
  have hR (j : Fin 5) : 0 ≤ p.radii i j := by
    change 0 ≤ windowRadius base (i+1) j
    unfold windowRadius
    split
    · exact mul_nonneg (hbase j) (Nat.cast_nonneg _)
    · exact hbase j
  have hfit : GainFits net p.eps (p.radii i) (K : ℝ) :=
    gainFits_window net model.eps base (p.radii i) (i+1) heps.le hbase hR
      (fun _ => le_rfl) hwidth
  have raw : p.mode i = .raw z := hraw
  have ranges : ∀ x v, (numericInput (p.mode i) (p.offset i)).prepare num.hidden = some x →
      idealInput (p.mode i) (p.exactOffset i) (shadow num).hidden = some v →
      RowRadii p i num (shadow num) x v := by
    intro x v hx hv
    have hv' : idealInput (p.mode i) (p.exactOffset i) ideal.hidden = some v := by
      rw [raw] at hv ⊢
      exact hv
    have hr := standard_ranges model B hB (by decide) ha heps hmax hkmax hvmax
      (i+1) i (Nat.lt_succ_self i) num ideal x v hnum hideal hx hv'
    refine ⟨hr.numeric, hr.localExact, ?_, hr.key, hr.value, hr.value⟩
    rintro ⟨j, hj⟩
    cases j with
    | zero => exact hr.idealHidden ⟨0, hj⟩
    | succ t =>
      have hjr : p.radii i ⟨t+1, hj⟩ = normalizedRadius d := by
        simp [p, standardProgram, standardRadius, windowRadius, standardBaseline]
      rw [hjr]
      exact realPrefix_positive_radius net p.bias p.eps heps (shadow num).cache v t hj.le
  have hcharge : (K : ℝ) * 0 + localCharge p K i ≤ η := by
    rw [mul_zero, zero_add]
    exact localCharge_le_rowUnit p K i (standard_position_halfBudget model B hB i)
  obtain ⟨s, hs, hc⟩ := runOnline_trajectory_step_error p (le_refl (0 : ℝ)) hK
    hnum hnext (record_shadow num) heps hmax hwidth hkmax hvmax hfit ranges
  refine ⟨s, hs, shadow_weaken hc hcharge, ?_⟩
  intro x hx
  have hy' : idealInput (p.mode i) (p.exactOffset i) (shadow num).hidden = some y := by
    rw [raw]
    rw [hraw] at hy
    exact hy
  have hu : 0 ≤ ((max 1 p.eps : ℚ) : ℝ) := by
    exact_mod_cast zero_le_one.trans (le_max_left (1 : ℚ) p.eps)
  exact (terminalInput_general_step p num (shadow num) x y (ranges x y hx hy')
    heps hmax hwidth hkmax hvmax le_rfl (zero_le_one.trans hK) (record_shadow num) hfit hx hy').trans
    (mul_le_mul_of_nonneg_left hcharge hu)

section Prompt

variable {d i : ℕ}

private noncomputable def exactOut {net : Fin 5 → LayerWeights d} (p : Program net)
    (s : RealState net i) (y : RealVector d) : RealState net (i+1) :=
  let r := realPrefix net p.bias p.eps s.cache y 5 le_rfl
  ⟨fun j => r.cache j, some r.hidden⟩

private theorem exactOut_step {net : Fin 5 → LayerWeights d} (p : Program net)
    (s : RealState net i) (y : RealVector d)
    (hy : idealInput (p.mode i) (p.exactOffset i) s.hidden = some y) :
    idealStep p s = some (exactOut p s y) := by
  unfold idealStep
  rw [hy]
  rfl

private theorem normalize_gain {eps : ℚ} {g : ℝ} (heps : 0 < eps)
    (hg : 1 ≤ g) (hinv : ((eps⁻¹ : ℚ) : ℝ) ≤ g) :
    (Real.sqrt (eps : ℝ))⁻¹ ≤ g := by
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  rw [Rat.cast_inv] at hinv
  rw [← Real.sqrt_inv]
  exact (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hg, hinv.trans (by nlinarith)⟩)

/-- On a raw row the two real comparisons have exactly the same fresh projections.
Only the old entries and the new hidden can differ. -/
private theorem transport_cache (P : PEFixedMachine.Program q m) (eps : ℚ)
    (a : ℕ) (w : Fin n → Bool) (num : State (weights P eps) i)
    (next : State (weights P eps) (i+1)) (ideal : RealState (weights P eps) i)
    (y : RealVector (halfWidth q m + halfWidth q m)) {E η D : ℝ}
    (hold : E ≤ D) (hcur : η ≤ D)
    (hc : CacheClose E num.cache ideal.cache)
    (hl : CacheClose η next.cache (exactOut (linearEvaluator P eps a w) (shadow num) y).cache)
    (hn : linearRun P eps a w i = some num)
    (hn' : linearRun P eps a w (i+1) = some next) :
    CacheClose D next.cache (exactOut (linearEvaluator P eps a w) ideal y).cache := by
  let net := weights P eps
  let p := linearEvaluator P eps a w
  have out (s : RealState net i) (j : Fin 5) (h : Fin (net j).headCount) :
      (exactOut p s y).cache j h = Fin.snoc (s.cache j h)
        (realProjectKV ((net j).heads h)
          (realPrefix net p.bias p.eps s.cache y j.val j.isLt.le).hidden) :=
    congrFun (realPrefix_cache net p.bias p.eps s.cache y 5 le_rfl j) h
  intro j h k
  rw [out]
  refine Fin.lastCases ?_ (fun u => ?_) k
  · have hnow := hl j h (Fin.last i)
    rw [out, Fin.snoc_last] at hnow
    rw [Fin.snoc_last]
    have fresh := same_fresh P eps (shadow num).cache ideal.cache y j h
    change realProjectKV ((net j).heads h)
      (realPrefix net p.bias p.eps (shadow num).cache y j.val j.isLt.le).hidden =
        realProjectKV ((net j).heads h)
          (realPrefix net p.bias p.eps ideal.cache y j.val j.isLt.le).hidden at fresh
    rw [fresh] at hnow
    exact ⟨hnow.1.trans hcur, hnow.2.trans hcur⟩
  · have hk := standard_cache_persists (linearModel P eps a w) (compactBase m)
      (PEFixedBudgets.base_gt_one m) (Nat.le_succ i) hn hn' j h u
    rw [Fin.snoc_castSucc, show next.cache j h u.castSucc = num.cache j h u from hk.1]
    exact ⟨(hc j h u).1.trans hold, (hc j h u).2.trans hold⟩

/-- The same constant controls the five outputs and the input to the final FFN.
The window budget is paid only for numerical work on the present row. -/
private theorem propagate (P : PEFixedMachine.Program q m) (eps : ℚ)
    (heps : 0 < eps) (a : ℕ) (ha : 0 < a) (w : Fin n → Bool) (hi : i < n+2)
    {num : State (weights P eps) i} {next : State (weights P eps) (i+1)}
    {ideal : RealState (weights P eps) i} {E : ℝ} (hE : 0 ≤ E)
    (hn : linearRun P eps a w i = some num) (hn' : linearRun P eps a w (i+1) = some next)
    (hi' : idealRun (linearEvaluator P eps a w) i = some ideal) (hc : RecordClose E num ideal)
    (A : ℚ)
    (hfirst : let y := promptExactInput (q := q) (m := m) w ⟨i,hi⟩
              dist (realLayerHidden (weights P eps 0) (LayerBiases.zero _) eps ((shadow num).cache 0) y)
                (realLayerHidden (weights P eps 0) (LayerBiases.zero _) eps (ideal.cache 0) y)
                ≤ (A : ℝ) * E) :
    let p := linearEvaluator P eps a w
    let y := promptExactInput (q := q) (m := m) w ⟨i,hi⟩
    let D := (blockGain (weights P eps) eps A : ℝ)^5 * E + (rowUnit (rowPrecision a 1 n (i+1)) : ℝ)
    ∃ s, idealRun p (i+1) = some s ∧ RecordClose D next s ∧
      ∀ x, (numericInput (p.mode i) (p.offset i)).prepare num.hidden = some x →
        dist (realVector (terminalInput (weights P eps) (p.radii i) p.bias eps true a 1
          n p.dmax num.cache x))
          (exactNormalize eps (realPrefix (weights P eps) p.bias eps ideal.cache y 4 (by decide)).hidden)
          ≤ ((max 1 eps : ℚ) : ℝ) * D := by
  let model := linearModel P eps a w
  let p := linearEvaluator P eps a w
  let net := weights P eps
  let y := promptExactInput (q := q) (m := m) w ⟨i,hi⟩
  let H := (blockGain net eps A : ℝ)
  let η := (rowUnit (rowPrecision a 1 n (i+1)) : ℝ)
  have hH : 1 ≤ H := (gain_bounds net eps A).1
  have hH0 := zero_le_one.trans hH
  have hη : 0 ≤ η := by unfold η rowUnit; positivity
  have hscale : E ≤ H^5 * E := le_mul_of_one_le_left hE (one_le_pow₀ hH)
  have hw : 5 ≤ halfWidth q m := PEB4FiniteLayout.width_five q m (ruleCount q m)
  have : NeZero (halfWidth q m + halfWidth q m) := ⟨by omega⟩
  have hq (j : Fin 5) (h : Fin (net j).headCount) : 0 < ((net j).heads h).qkDim := by
    rw [(head_dimensions P eps j h).1]
    omega
  have hk (j : Fin 5) (h : Fin (net j).headCount) : ((net j).heads h).qkDim ≤ model.dmax := by
    rw [(head_dimensions P eps j h).1]
    exact Nat.le_add_right _ _
  have hv (j : Fin 5) (h : Fin (net j).headCount) : ((net j).heads h).valueDim ≤ model.dmax := by
    rw [(head_dimensions P eps j h).2]
    exact Nat.le_add_right _ _
  have hy : ∀ prev, idealInput (p.mode i) (p.exactOffset i) prev = some y :=
    fun prev => idealInput_prompt P eps a w ⟨i,hi⟩ prev
  obtain ⟨s, hs, hl, hterm⟩ := raw_local model (compactBase m) (PEFixedBudgets.base_gt_one m)
    ha heps le_rfl hq hk hv hn hn' hi' (mode_prompt P eps a w ⟨i,hi⟩) (hy _)
  have es : s = exactOut p (shadow num) y :=
    Option.some.inj (hs.symm.trans (exactOut_step p _ _ (hy _)))
  subst s
  have hd := prefix_cache_gain net eps A heps (shadow num).cache ideal.cache y hE hfirst
    (RationalRun.eps_tail_zeroWO P eps)
  refine ⟨exactOut p ideal y, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [idealRun, hi']
    exact exactOut_step p ideal y (hy _)
  · have hlocal := hl.1
    cases hhidden : next.hidden with
    | none =>
      rw [hhidden] at hlocal
      exact False.elim hlocal
    | some z =>
      rw [hhidden] at hlocal
      change dist (realVector z) (realPrefix net p.bias eps ideal.cache y 5 le_rfl).hidden ≤ H^5 * E + η
      rw [add_comm (H^5 * E) η]
      exact (dist_triangle _ (realPrefix net p.bias eps (shadow num).cache y 5 le_rfl).hidden _).trans
        (add_le_add hlocal (hd 5 le_rfl))
  · exact transport_cache P eps a w num next ideal y (hscale.trans (le_add_of_nonneg_right hη))
      (le_add_of_nonneg_left (hE.trans hscale)) hc.2 hl.2 hn hn'
  · intro x hx
    have hr : (0 : ℝ) < eps := by exact_mod_cast heps
    have hf : (1 : ℝ) ≤ ((max 1 eps : ℚ) : ℝ) := by exact_mod_cast le_max_left (1 : ℚ) eps
    have hb := normalize_gain heps hH (gain_bounds net eps A).2.2.1
    have hpre := hd 4 (by decide)
    have hnorm := exactNormalize_dist_le _ hr
      (realPrefix net p.bias eps (shadow num).cache y 4 (by decide)).hidden
      (realPrefix net p.bias eps ideal.cache y 4 (by decide)).hidden
    rw [div_eq_mul_inv] at hnorm
    have hD := hnorm.trans (mul_le_mul hpre hb (by positivity) (by positivity))
    rw [show H^4 * E * H = H^5 * E by ring] at hD
    have hpre' := hD.trans (le_mul_of_one_le_left (hE.trans hscale) hf)
    rw [mul_add, add_comm (((max 1 eps : ℚ) : ℝ) * (H^5 * E))]
    exact (dist_triangle _ _ _).trans (add_le_add (hterm x hx) hpre')

end Prompt

section ActiveHead
open I4 I10 J5 PldrLlm PEJ5KVOnline PEJ5KVRow
open PEJ6OnlineTrajectoryError PEJ6StandardOnlineTrajectory
open PEB4StandardEOSHandoff PET1RationalEps PERunHeadStability
open scoped BigOperators

variable {p : ℕ}

/-- The real value vector at each raw birth has mass at most one.
The offset is shared by the two halves, including at EOS. -/
private theorem raw_value_norm (hp : 3 ≤ p) (r : ℕ) (m B : ℝ) (hm : 2 ≤ m)
    (j : ℕ) (t : PEBirthRange.Birth) :
    ‖(canonicalKV hp r m B j t).value‖ ≤ 1 := by
  let z := PEGeometricReference.physicalInput hp m B j t
  let v := (canonicalKV hp r m B j t).value
  let d := PEGeometricNumeric.digitLane hp
  let b := PEGeometricNumeric.bosLane hp
  let w := PEBirthRange.idealValues m t
  obtain ⟨hd,hb,hs⟩ := PEBirthRange.ideal_good hm t
  have hdb : d ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp [d,b,PEGeometricNumeric.digitLane,PEGeometricNumeric.bosLane] at hv
  have hdigit : A7.halfDiff z (PEGeometricNumeric.digitSlot hp) = w.1 :=
    congrArg Prod.fst (PEGeometricReference.reference_value hp m B j t)
  have hbos : A7.halfDiff z (PEGeometricNumeric.bosSlot hp) = w.2 :=
    congrArg Prod.snd (PEGeometricReference.reference_value hp m B j t)
  have hcoord (i : Fin p) : |v i| =
      (if i = d then w.1 else 0) + (if i = b then w.2 else 0) := by
    have hx := current_value_apply hp r (WithLp.toLp 2 z) 0 i
    have hz : shifted (WithLp.toLp 2 z) 0 = WithLp.toLp 2 z := by
      ext k
      change z k + 0 = z k
      exact add_zero _
    dsimp only at hx
    rw [hz, WithLp.ofLp_toLp, hdigit, hbos] at hx
    change v i = if i = d then w.1 else if i = b then w.2 else 0 at hx
    rw [hx]
    change 0 ≤ w.1 at hd
    change 0 ≤ w.2 at hb
    by_cases hi : i = d
    · subst i
      simp [hdb, abs_of_nonneg hd]
    · simp only [if_neg hi, zero_add]
      split <;> simp [abs_of_nonneg hb]
  refine (norm_le_sum_abs (WithLp.ofLp v)).trans ?_
  change ∑ i, |v i| ≤ 1
  simp only [hcoord, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hs

/-- At a common current input the query is fixed. Only old keys and
values vary. The inclusive last term has zero error in both arrays. -/
private theorem active_cache_dist {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (hr : 0 < r)
    (hsq : p = r^2) (past ideal : Fin N → RealKV p p) (y : RealVector (p+p))
    {E : ℝ} (hE : 0 ≤ E)
    (hk : ∀ i, dist (past i).key (ideal i).key ≤ E)
    (hv : ∀ i, dist (past i).value (ideal i).value ≤ E)
    (hb : ∀ i, ‖(ideal i).value‖ ≤ 1)
    (hf : ‖(realProjectKV (PEGeometricNumeric.weights hp r) y).value‖ ≤ 1) :
    dist (realHead (PEGeometricNumeric.weights hp r) past y)
      (realHead (PEGeometricNumeric.weights hp r) ideal y) ≤ 3*E := by
  let W := PEGeometricNumeric.weights hp r
  let fresh : RealKV p p := realProjectKV W y
  let keys (u : Fin N → RealKV p p) : Fin (N+1) → RealVector p :=
    Fin.snoc (fun k => (u k).key) fresh.key
  let values (u : Fin N → RealKV p p) : Fin (N+1) → RealVector p :=
    Fin.snoc (fun k => (u k).value) fresh.value
  let scores (u : Fin N → RealKV p p) :=
    headScores W.scale (affineProjection W.WQ W.bQ (WithLp.ofLp y)) (keys u)
  have hs (k : Fin (N+1)) : |scores past k - scores ideal k| ≤ E := by
    dsimp only [scores, W]
    rw [active_score_eq_key_lane hp r hr hsq, active_score_eq_key_lane hp r hr hsq,
      ← Real.dist_eq]
    refine (PiLp.dist_apply_le _ _ _).trans ?_
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simpa only [keys, Fin.snoc_last, dist_self] using hE
    · simpa only [keys, Fin.snoc_castSucc] using hk j
  have hv' (k : Fin (N+1)) : ‖values past k - values ideal k‖ ≤ E := by
    rw [← dist_eq_norm]
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simpa only [values, Fin.snoc_last, dist_self] using hE
    · simpa only [values, Fin.snoc_castSucc] using hv j
  have hb' (k : Fin (N+1)) : ‖values ideal k‖ ≤ 1 := by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [values, Fin.snoc_last]
      exact hf
    · simpa only [values, Fin.snoc_castSucc] using hb j
  have hm := mixture_perturb_le (softmax (scores ideal)) (softmax (scores past))
    (values ideal) (values past) E 1
    (fun i => (softmax_pos _ i).le) (softmax_sum_one _) hv' hb'
  change dist (mixture (softmax (scores past)) (values past))
    (mixture (softmax (scores ideal)) (values ideal)) ≤ _
  rw [dist_eq_norm]
  refine hm.trans ?_
  rw [one_mul]
  linarith only [softmax_l1_le (scores past) (scores ideal) E hE hs]

/-- The second head has zero output columns. The active paired
observation is followed by this particular layer's fixed tail. -/
private theorem first_layer_gain {N : ℕ} (hp : 5 ≤ p) (r : ℕ) (K M eps : ℚ)
    (heps : 0 < eps) (t0 rs : Fin p → ℚ)
    (past ideal : RealLayerCache (PEFirstLayerWeights.weights hp r K M t0 rs) N)
    (y : RealVector (p+p)) {E : ℝ}
    (hhead : dist (realHead (PEGeometricNumeric.weights (by omega : 3 ≤ p) r)
        (past (0 : Fin 2)) y)
      (realHead (PEGeometricNumeric.weights (by omega : 3 ≤ p) r)
        (ideal (0 : Fin 2)) y) ≤ 3*E) :
    let W := PEFirstLayerWeights.weights hp r K M t0 rs
    dist (realLayerHidden W (LayerBiases.zero _) eps past y)
      (realLayerHidden W (LayerBiases.zero _) eps ideal y) ≤
      ((twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) *
        ((p+p : ℕ) : ℚ) * 6 : ℚ) : ℝ) * E := by
  let W := PEFirstLayerWeights.weights hp r K M t0 rs
  let X (u : RealLayerCache W N) (h : Fin 2) : RealVector (PEFirstLayerWeights.heads hp r h).valueDim :=
    realHead (PEFirstLayerWeights.heads hp r h) (u h) y
  have hx (u : RealLayerCache W N) :
      realLayerHidden W (LayerBiases.zero _) eps u y =
        exactLayerTail W (LayerBiases.zero _) eps (y + projectObservations hp (X u 0)) := by
    change exactLayerTail W (LayerBiases.zero _) eps
      (y + affineProjection W.WO 0 (concatHeads W.valueDims (fun h => WithLp.ofLp (X u h)))) = _
    rw [firstWO_observations hp r K M t0 rs (X u)]
    rfl
  have : NeZero (p+p) := ⟨by omega⟩
  have htail : 0 ≤ (twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) : ℝ) := by
    exact_mod_cast twoNormGain_nonneg eps _ _ heps.le (matrixBound_nonneg W.W1) (matrixBound_nonneg W.W2)
  dsimp only
  rw [hx, hx]
  refine (exactLayerTail_dist_le W _ eps heps _ _).trans ?_
  rw [dist_add_left]
  have hproj := projectObservations_dist_le hp (X past 0) (X ideal 0)
  have hobs := hproj.trans (mul_le_mul (sqrt_dim_le (p+p))
    (mul_le_mul_of_nonneg_left hhead (show (0:ℝ) ≤ 2 by norm_num))
    (mul_nonneg (by norm_num) dist_nonneg) (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left hobs htail).trans_eq ?_
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, W]
  ring

def firstGain (P : PEFixedMachine.Program q m) (eps : ℚ) : ℚ :=
  let W := weights P eps 0
  twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) * ((halfWidth q m + halfWidth q m : ℕ) : ℚ) * 6

theorem firstGain_nonneg (P : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps) :
    0 ≤ firstGain P eps :=
  mul_nonneg (mul_nonneg (twoNormGain_nonneg eps _ _ heps.le
    (matrixBound_nonneg _) (matrixBound_nonneg _)) (Nat.cast_nonneg _)) (by norm_num)

theorem first_cache_gain (P : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps)
    (a : ℕ) (w : Fin n → Bool) (hm : 2 ≤ m) {i : ℕ} (hi : i < n+2)
    {ideal : RealState (weights P eps) i} (hid : idealRun (standardEvaluator P eps a w) i = some ideal)
    (num : State (weights P eps) i) {E : ℝ} (hE : 0 ≤ E) (hc : CacheClose E num.cache ideal.cache) :
    let y := promptExactInput (q:=q) (m:=m) w ⟨i,hi⟩
    dist (realLayerHidden (weights P eps 0) (LayerBiases.zero _) eps
      (fun h k => ⟨realVector (num.cache 0 h k).key, realVector (num.cache 0 h k).value⟩) y)
      (realLayerHidden (weights P eps 0) (LayerBiases.zero _) eps (ideal.cache 0) y) ≤
      (firstGain P eps : ℝ) * E := by
  let hp := PEB4FiniteLayout.width_five q m (PEFixedRuleKeys.ruleCount q m)
  let hp3 : 3 ≤ halfWidth q m := Nat.le_trans (by decide : 3 ≤ 5) hp
  let r := PEB4FiniteLayout.root q m (PEFixedRuleKeys.ruleCount q m)
  let b := PET1StandardRun.GeneralCache.generalActive P eps
  let y := promptExactInput (q:=q) (m:=m) w ⟨i,hi⟩
  let past : RealLayerCache (weights P eps 0) i :=
    fun h k => ⟨realVector (num.cache 0 h k).key, realVector (num.cache 0 h k).value⟩
  have hr : 0 < r := by unfold r PEB4FiniteLayout.root; omega
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hbound (k : Fin i) : ‖(ideal.cache 0 b k).value‖ ≤ 1 := by
    have hk := ideal_cache_prompt P eps a w hi.le hid k
    change ideal.cache 0 b k = _ at hk
    rw [hk]
    exact raw_value_norm hp3 r _ _ hm' _ _
  have hhead := active_cache_dist hp3 r hr rfl (past b) (ideal.cache 0 b) y hE
    (fun j => (hc 0 b j).1) (fun j => (hc 0 b j).2) hbound
    (raw_value_norm hp3 r (m : ℝ) (compactBase m) hm' i (PEGeometricReference.prompt w ⟨i,hi⟩))
  exact first_layer_gain hp r (gain q m eps) (m : ℚ) eps heps
    (PEGeometricLoadQ.initTagQ (PEB4CompactRuleWiring.layout P)
      (PEB4CompactEOSDriver.initialControl P).val (PEB4CompactEOSDriver.initSlot q m))
    (PEGeometricLoadQ.unitQ (PEB4CompactRuleWiring.layout P).rightStack) past (ideal.cache 0) y hhead
end ActiveHead

section LinearTerminal

open A7 PECleanup PEEOSPhase PEEOSMargins PEFirstFeedback PERunFeedback
open PEJ5KVSavedError PERunInductionStep PET1StandardRun.RationalRun

set_option maxHeartbeats 2000000 in
theorem linear_cache_valid (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ)
    (w : Fin n → Bool) (hm : 2 ≤ m) {t : ℕ} (ht : t ≤ n+2)
    {out : State (weights P eps) t} (hrun : linearRun P eps a w t = some out) :
    PERunCachedWrite.Valid (Nat.le_trans (by decide : 3 ≤ 5)
      (PEB4FiniteLayout.width_five q m (ruleCount q m)))
      (out.cache 0 (epsActive P eps)) := by
  let net := weights P eps
  let prog := linearEvaluator P eps a w
  let inputs := fun i => numericInput (prog.mode i) (prog.offset i)
  let hp : 3 ≤ width q m := Nat.le_trans (by decide : 3 ≤ 5)
      (PEB4FiniteLayout.width_five q m (ruleCount q m))
  let radical := PEB4FiniteLayout.root q m (ruleCount q m)
  induction t with
  | zero => exact fun j => Fin.elim0 j
  | succ t ih =>
    change (linearRun P eps a w t).bind
      (fun prev => step (prog.radii t) prog.bias prog.eps prog.pe prog.a prog.k0
        prog.len prog.dmax prev (inputs t)) = some out at hrun
    cases hprev : linearRun P eps a w t with
    | none => simp [hprev] at hrun
    | some prev =>
      rw [hprev, Option.bind_some] at hrun
      have hg := runOnline_onGrid net prog.radii prog.bias prog.eps prog.pe prog.a prog.k0
        prog.len prog.dmax inputs t hprev
      have keep := (step_cache_spec (prog.radii t) prog.bias prog.eps prog.pe prog.a prog.k0
        prog.len prog.dmax hg hrun).1
      intro k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · let idx : Fin (n+2) := ⟨t, by omega⟩
        let token := PEGeometricReference.prompt w idx
        let x := PEGeometricNumeric.shifted (PEGeometricPrefix.rawEmbedding hp (m : ℚ) token)
          (prog.offset t)
        have hinput : (inputs t).prepare prev.hidden = some x := by
          change (numericInput (standardMode (standardModel P eps a w) idx.val)
            (prog.offset t)).prepare _ = _
          rw [PET1RationalEps.mode_prompt]
          rfl
        have hbirth := step_current_projectedKV net (prog.radii t) prog.bias prog.eps
          prog.pe prog.a prog.k0 prog.len prog.dmax hg hinput hrun 0 (epsActive P eps)
        rw [hbirth]
        exact roundedRaw_good_norm hp radical _ (m : ℚ) (prog.offset t) token
          (by exact_mod_cast hm)
      · rw [(keep 0 (epsActive P eps) j).1]
        exact ih (by omega) hprev j

set_option maxHeartbeats 3000000 in
theorem linear_cleanup (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (w : Fin n → Bool)
    {prev : State (weights P eps) (n+1)} {eos : State (weights P eps) (n+2)}
    {x prepared : Fin (width q m + width q m) → ℚ}
    (hprev : linearRun P eps a w (n+1) = some prev)
    (heos : linearRun P eps a w (n+2) = some eos) (hx : eos.hidden = some x)
    (hprepared : (numericInput ((linearEvaluator P eps a w).mode (n+1))
      ((linearEvaluator P eps a w).offset (n+1))).prepare prev.hidden = some prepared)
    (γ δ : ℝ) (hγ : 0 < γ) (hδ : δ ≤ γ / (32 * (((layout P).controls.card : ℝ)+1)))
    (hd : let prog := linearEvaluator P eps a w
          let v := phaseState (layout P) (PEB4CompactEOSDriver.initialControl P).val (layout P).run
            (PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) w)
          dist (realVector (terminalInput (weights P eps) (prog.radii (n+1))
            prog.bias eps true a 1 n prog.dmax prev.cache prepared))
            (WithLp.toLp 2 (γ • pair v)) ≤ δ) :
    CleanupOutput (layout P) (PEB4CompactEOSDriver.initialControl P).val x
      (rowPrecision a 1 n (n+2)) := by
  let net := weights P eps
  let prog := linearEvaluator P eps a w
  let inputs := fun i => numericInput (prog.mode i) (prog.offset i)
  let l := layout P
  let q₀ := PEB4CompactEOSDriver.initialControl P
  let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) w
  let v := phaseState l q₀.val l.run S
  let R := prog.radii (n+1)
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let plan := headWritePlan true (rowPrecision a 1 n (n+2)) prog.dmax C M (4 : Fin 5)
  let r := (referencePrefix net R prog.bias eps true a 1 n prog.dmax prev.cache prepared 4
    (by decide)).hidden
  let W := (PEFixedBudgets.cleanupCircuit l).layer (PET1RationalEps.gain q m eps)
  have hg := runOnline_onGrid net prog.radii prog.bias prog.eps prog.pe prog.a prog.k0
    prog.len prog.dmax inputs (n+1) hprev
  have hstep : step R prog.bias eps true a 1 n prog.dmax prev (inputs (n+1)) = some eos := by
    change (linearRun P eps a w (n+1)).bind
      (fun s => step R prog.bias eps true a 1 n prog.dmax s (inputs (n+1))) = some eos at heos
    rw [hprev, Option.bind_some] at heos
    exact heos
  have hout : x = rationalLayerTail W (LayerBiases.zero W) eps plan true r :=
    Option.some.inj (hx.symm.trans
      (step_hidden_terminal net R prog.bias eps true a 1 n prog.dmax hg hprepared hstep
        (eps_tail_zeroWO P eps (3 : Fin 4)) rfl))
  have hv := PEB4CompactEOSDriver.model_valid P
  have hsep : ¬ kept l l.accept := by
    rintro (h | h | h)
    · exact (by decide : (3 : Fin 6) ≠ 0) (hv.phase.fixedDistinct h)
    · exact (by decide : (3 : Fin 6) ≠ 1) (hv.phase.fixedDistinct h)
    · exact (by decide : (3 : Fin 6) ≠ 2) (hv.phase.fixedDistinct h)
  have hctl : ∀ j ∈ l.controls, ¬ kept l j ∧ j ≠ l.accept := by
    intro j hj
    refine ⟨?_, hv.phase.controlSeparate j hj 3⟩
    rintro (h | h | h)
    · exact hv.phase.controlSeparate j hj 0 h
    · exact hv.phase.controlSeparate j hj 1 h
    · exact hv.phase.controlSeparate j hj 2 h
  have href₀ : Reference l q₀.val v := runState_reference hv.phase q₀.property S
  have href : Reference l q₀.val (γ • v) := by
    refine ⟨href₀.active, mul_pos hγ href₀.positive, ?_, ?_⟩
    · intro j hj
      simp only [Pi.smul_apply, smul_eq_mul, href₀.control j hj]
      split_ifs <;> simp
    · intro j hk ha hj
      simp only [Pi.smul_apply, smul_eq_mul, href₀.other j hk ha hj]
      ring
  have hcar : (γ • v) l.carrier = γ := by
    have hc : v l.carrier = 1 := (runState_fields hv.phase q₀.property S).1
    rw [Pi.smul_apply, smul_eq_mul, hc, mul_one]
  have hpair : pair (γ • v) = γ • pair v := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [pair, Fin.append_left, Pi.smul_apply]
    · simp only [pair, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_neg]
  rw [hout]
  apply standardCleanup_of_entry_dist l q₀.val (PET1RationalEps.gain q m eps) eps r a 1 n
    (n+2) prog.dmax (fun _ => C) (fun _ => M) 4 hsep hctl hv.reserved (γ • v) δ href
    (by rw [hcar]; exact hδ)
  rw [hpair]
  exact hd

end LinearTerminal


/-- A rational full-record gain; the layer count and every matrix are fixed before the prompt. -/
def promptGain (P : PEFixedMachine.Program q m) (eps : ℚ) : ℚ :=
  blockGain (weights P eps) eps (firstGain P eps) ^ 5

theorem promptGain_ge_one (P : PEFixedMachine.Program q m) (eps : ℚ) :
    1 ≤ (promptGain P eps : ℝ) := by
  rw [promptGain, Rat.cast_pow]
  exact one_le_pow₀ (gain_bounds _ _ _).1

theorem prompt_step_gain {i : ℕ} (P : PEFixedMachine.Program q m) (eps : ℚ)
    (heps : 0 < eps) (a : ℕ) (ha : 0 < a) (w : Fin n → Bool) (hm : 2 ≤ m) (hi : i < n+2)
    {num : State (weights P eps) i} {next : State (weights P eps) (i+1)}
    {ideal : RealState (weights P eps) i} {E : ℝ} (hE : 0 ≤ E)
    (hn : linearRun P eps a w i = some num) (hn' : linearRun P eps a w (i+1) = some next)
    (hi' : idealRun (linearEvaluator P eps a w) i = some ideal) (hc : RecordClose E num ideal) :
    let p := linearEvaluator P eps a w
    let y := promptExactInput (q := q) (m := m) w ⟨i,hi⟩
    let D := (promptGain P eps : ℝ) * E + (rowUnit (rowPrecision a 1 n (i+1)) : ℝ)
    ∃ s, idealRun p (i+1) = some s ∧ RecordClose D next s ∧
      ∀ x, (numericInput (p.mode i) (p.offset i)).prepare num.hidden = some x →
        dist (realVector (terminalInput (weights P eps) (p.radii i) p.bias eps true a 1
          n p.dmax num.cache x))
          (exactNormalize eps (realPrefix (weights P eps) p.bias eps ideal.cache y 4 (by decide)).hidden)
          ≤ ((max 1 eps : ℚ) : ℝ) * D := by
  have hr := hi'
  rw [ideal_linear] at hr
  have h := propagate P eps heps a ha w hi hE hn hn' hi' hc (firstGain P eps)
    (first_cache_gain P eps heps a w hm hi hr num hE hc.2)
  simp only [promptGain, Rat.cast_pow]
  exact h

/-- A dyadic envelope that absorbs one fresh error at every prompt position. -/
def gainBits (P : PEFixedMachine.Program q m) (eps : ℚ) : ℕ :=
  guardBits (promptGain P eps + 1)

noncomputable def promptError (P : PEFixedMachine.Program q m) (eps : ℚ)
    (a n t : ℕ) : ℝ :=
  (2 : ℝ)^(gainBits P eps * t) * (rowUnit (rowPrecision a 1 n 1) : ℝ)

theorem promptError_nonneg (P : PEFixedMachine.Program q m) (eps : ℚ) (a n i : ℕ) :
    0 ≤ promptError P eps a n i := by
  unfold promptError rowUnit
  positivity

theorem promptError_step (P : PEFixedMachine.Program q m) (eps : ℚ) (a n i : ℕ) :
    (promptGain P eps : ℝ) * promptError P eps a n i +
      (rowUnit (rowPrecision a 1 n (i+1)) : ℝ) ≤ promptError P eps a n (i+1) := by
  let g := gainBits P eps
  have hG : (promptGain P eps : ℝ) + 1 ≤ (2 : ℝ)^g := by
    exact_mod_cast guardBits_spec (promptGain P eps + 1)
  have hunit := rowUnit_rowPrecision_le_initial a 1 n i
  have hle : (rowUnit (rowPrecision a 1 n (i+1)) : ℝ) ≤ promptError P eps a n i :=
    hunit.trans (le_mul_of_one_le_left (by unfold rowUnit; positivity)
      (one_le_pow₀ (by norm_num)))
  calc
    _ ≤ ((promptGain P eps : ℝ) + 1) * promptError P eps a n i := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl hle
    _ ≤ (2 : ℝ)^g * promptError P eps a n i :=
      mul_le_mul_of_nonneg_right hG (promptError_nonneg _ _ _ _ _)
    _ = _ := by
      unfold promptError
      rw [Nat.mul_succ, pow_add]
      dsimp only [g]
      ring

/-- Every prefix starts at the empty online state. The input word and all caches are shared
by the prefix estimates and the eventual EOS handoff. -/
theorem prompt_error (P : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps)
    (a : ℕ) (ha : 0 < a) (w : Fin n → Bool) (hm : 2 ≤ m) (t : ℕ) (ht : t ≤ n+2) :
    ∃ num ideal, linearRun P eps a w t = some num ∧
      idealRun (linearEvaluator P eps a w) t = some ideal ∧
      RecordClose (promptError P eps a n t) num ideal := by
  induction t with
  | zero =>
    exact ⟨_, _, rfl, rfl, True.intro, fun _ _ i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨num, ideal, hn, hi, hc⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨next, _, hn', _⟩ := linearRun_has_hidden P eps a w t
    obtain ⟨ideal', hi', hclose, _⟩ :=
      prompt_step_gain P eps heps a ha w hm ht (promptError_nonneg _ _ _ _ _) hn hn' hi hc
    exact ⟨next, ideal', hn', hi', shadow_weaken hclose (promptError_step P eps a n t)⟩

/-- Enough slack for the encoded stacks and the cleanup plateaus, respectively.
All three summands are calculated from the fixed machine and rational stabilizer. -/
def linearCoefficient (P : PEFixedMachine.Program q m) (eps : ℚ) : ℕ :=
  gainBits P eps + 3 + stackRadiusGuard m + terminalPlateauGuard eps (layout P).controls.card

theorem linearCoefficient_pos (P : PEFixedMachine.Program q m) (eps : ℚ) :
    0 < linearCoefficient P eps := by unfold linearCoefficient; omega

theorem linear_dyadic (P : PEFixedMachine.Program q m) (eps : ℚ) (n a s : ℕ)
    (ha : gainBits P eps + 3 + s ≤ a) :
    promptError P eps a n (n+2) ≤ 1/(8*2^(s*(n+1))) := by
  let g := gainBits P eps
  have hexp : g*(n+2) + 3 + s*(n+1) ≤ rowPrecision a 1 n 1 := calc
    _ ≤ (g+3+s)*(n+1+2) := by ring_nf; omega
    _ ≤ a*(n+1+2) := Nat.mul_le_mul_right _ ha
    _ = _ := by simp only [rowPrecision, pow_one]
  have hh : (2 : ℝ)^(g*(n+2)) * (8*2^(s*(n+1))) ≤ 2^(rowPrecision a 1 n 1) := by
    rw [show (8 : ℝ) = 2^3 by norm_num, ← mul_assoc, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hexp
  simp only [promptError, rowUnit, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
    mul_one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rw [one_mul]; exact hh)

theorem eos_small (P : PEFixedMachine.Program q m) (eps : ℚ) (n a : ℕ)
    (ha : linearCoefficient P eps ≤ a) :
    let E := promptError P eps a n (n+2)
    E ≤ 1/8 ∧ (PETargetDetect.stackBase m : ℝ)^n * E ≤ PERunStep.stackRadius m / 16 := by
  let s := stackRadiusGuard m
  let B := (PETargetDetect.stackBase m : ℝ)
  let E := promptError P eps a n (n+2)
  have herr : E ≤ 1/(8*2^(s*(n+1))) :=
    linear_dyadic P eps n a s ((Nat.le_add_right _ _).trans ha)
  have ht : (1 : ℝ) ≤ (2 : ℝ)^(s*(n+1)) := one_le_pow₀ (by norm_num)
  have hB : 0 ≤ B := (PETargetDetect.stackBase_pos m).le
  have hbase : B ≤ (2 : ℝ)^s := (stackRadiusGuard_spec m).2
  have hE : 0 ≤ E := promptError_nonneg _ _ _ _ _
  have hw : (2 : ℝ)^s * B^n ≤ 2^(s*(n+1)) := calc
    (2 : ℝ)^s * B^n ≤ 2^s * (2^s)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hbase _) (by positivity)
    _ = 2^(s*(n+1)) := by rw [← pow_mul, ← pow_add, Nat.mul_succ, Nat.add_comm (s*n) s]
  have hmul : E * (8*2^(s*(n+1))) ≤ 1 := (le_div_iff₀ (by positivity)).mp herr
  have hweighted : 8*E*B^n ≤ 1/(2 : ℝ)^s := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      8*E*B^n*2^s = E * (8*(2^s*B^n)) := by ring
      _ ≤ E * (8*2^(s*(n+1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by norm_num)) hE
      _ ≤ 1 := hmul
  exact ⟨herr.trans (one_div_le_one_div_of_le (by norm_num) (by linarith)),
    by linarith only [hweighted.trans (stackRadiusGuard_spec m).1]⟩

theorem terminal_small (P : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps)
    (n a : ℕ) (ha : linearCoefficient P eps ≤ a) (γ : ℝ)
    (hγ : 0 < γ) (hinv : γ⁻¹^2 ≤ 1 + 3*(eps : ℝ)) :
    ((max 1 eps : ℚ) : ℝ) * promptError P eps a n (n+2) ≤
      γ / (32*(((layout P).controls.card : ℝ)+1)) := by
  let controls := (layout P).controls.card
  let F : ℝ := (max 1 eps : ℚ)
  let H : ℝ := 1 + 3*(eps : ℝ)
  let s := terminalPlateauGuard eps controls
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hF : 0 ≤ F := by dsimp only [F]; exact_mod_cast (zero_le_one.trans (le_max_left 1 eps))
  have hH₁ : 1 ≤ H := by dsimp only [H]; linarith
  have hH : 0 < H := zero_lt_one.trans_le hH₁
  have hγ' : 1/H ≤ γ := by
    have hinv' := (Real.le_sqrt_of_sq_le hinv).trans (Real.sqrt_le_self_iff.mpr (Or.inr hH₁))
    have hm := mul_le_mul_of_nonneg_right hinv' hγ.le
    rw [inv_mul_cancel₀ hγ.ne'] at hm
    exact (div_le_iff₀ hH).mpr (by simpa only [mul_comm] using hm)
  have hg : 4*F*((controls : ℝ)+1)*H ≤ (2 : ℝ)^s := by
    have hh := (Rat.cast_le (K := ℝ)).mpr (guardBits_spec
      (4*max 1 eps*((controls : ℚ)+1)*(1+3*eps)))
    simpa only [F,H,s,terminalPlateauGuard,Rat.cast_mul,Rat.cast_add,Rat.cast_pow,Rat.cast_ofNat,
      Rat.cast_natCast,Rat.cast_one] using hh
  have hs : s ≤ s*(n+1) := Nat.le_mul_of_pos_right s (Nat.succ_pos _)
  have hdyad := linear_dyadic P eps n a s (by
    change gainBits P eps + 3 + terminalPlateauGuard eps (layout P).controls.card ≤ a
    unfold linearCoefficient at ha
    omega)
  have hu : promptError P eps a n (n+2) ≤ 1/(8*2^s) := hdyad.trans
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs) (by norm_num)))
  apply (mul_le_mul_of_nonneg_left hu hF).trans
  refine le_trans ?_ (div_le_div_of_nonneg_right hγ' (by positivity : (0:ℝ) ≤ 32*((controls : ℝ)+1)))
  rw [mul_one_div, div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [hg]



section Handoff

open A7 PECleanup PEEOSPhase PEEOSMargins PEFirstFeedback
open PERunInductionStep PERunWeighted PERunStack PEJ5KVSavedError

/-- The physical last FFN receives a point in the cleanup plateaus.
The witnesses are from the same online run as the stored EOS output. -/
theorem linear_eos_terminal (P : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps)
    (a : ℕ) (w : Fin n → Bool) (hm : 2 ≤ m) (ha : linearCoefficient P eps ≤ a)
    {eos : State (weights P eps) (n+2)} (heos : linearRun P eps a w (n+2) = some eos) :
    let p := linearEvaluator P eps a w
    let l := layout P
    let v := phaseState l (PEB4CompactEOSDriver.initialControl P).val l.run
      (PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) w)
    let δ := ((max 1 eps : ℚ) : ℝ) * promptError P eps a n (n+2)
    ∃ prev x γ, linearRun P eps a w (n+1) = some prev ∧
      (numericInput (p.mode (n+1)) (p.offset (n+1))).prepare prev.hidden = some x ∧
      0 < γ ∧ δ ≤ γ / (32 * ((l.controls.card : ℝ)+1)) ∧
      dist (realVector (terminalInput (weights P eps) (p.radii (n+1)) p.bias eps true a 1
        n p.dmax prev.cache x)) (WithLp.toLp 2 (γ • pair v)) ≤ δ := by
  let p := linearEvaluator P eps a w
  let inputs := fun i => numericInput (p.mode i) (p.offset i)
  have apos := (linearCoefficient_pos P eps).trans_le ha
  obtain ⟨prev, ideal, hn, hi, hc⟩ :=
    prompt_error P eps heps a apos w hm (n+1) (Nat.le_succ _)
  obtain ⟨prev', x, hn', hx⟩ := runOnline_birth_input_exists (weights P eps) p.radii p.bias
    p.eps p.pe p.a p.k0 p.len p.dmax inputs (b := n+1) (Nat.lt_succ_self _) heos
  obtain rfl := Option.some.inj (hn'.symm.trans hn)
  obtain ⟨_, _, _, ht⟩ := prompt_step_gain P eps heps a apos w hm (Nat.lt_succ_self (n+1))
    (promptError_nonneg _ _ _ _ _) hn' heos hi hc
  have hd := ht x hx
  rw [ideal_linear] at hi
  obtain ⟨γ, hγ, _, hinv, hseed⟩ := GeneralEOSSeed.ideal_terminal_seed P eps heps a w hm hi
  have hlim : γ⁻¹^2 ≤ 1 + 3*(eps : ℝ) := by
    have he : (0 : ℝ) < eps := by exact_mod_cast heps
    linarith only [he, hinv]
  refine ⟨prev', x, γ, hn', hx, hγ, terminal_small P eps heps n a ha γ hγ hlim, ?_⟩
  rw [← hseed]
  exact hd.trans (mul_le_mul_of_nonneg_left (promptError_step P eps a n (n+1))
    (by exact_mod_cast zero_le_one.trans (le_max_left (1 : ℚ) eps)))

/-- From BOS and the raw word to the actual first target step. The ideal state serves
only as an error reference. The feedback vector, cache and birth times all come from eos. -/
theorem linear_eos_handoff (P : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps)
    (a : ℕ) (w : Fin n → Bool) (hm : 2 ≤ m) (ha : linearCoefficient P eps ≤ a) :
    let p := linearEvaluator P eps a w
    let l := layout P
    let q₀ := (PEB4CompactEOSDriver.initialControl P).val
    let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) w
    let E := promptError P eps a n (n+2)
    ∃ (eos : State (weights P eps) (n+2)) (next : State (weights P eps) (n+3))
      (ideal : RealState (weights P eps) (n+2)) (x : RunVec q m),
      linearRun P eps a w (n+2) = some eos ∧ linearRun P eps a w (n+3) = some next ∧
      idealRun p (n+2) = some ideal ∧ RecordClose E eos ideal ∧ eos.hidden = some x ∧
      RobustEOS l q₀ S E x ∧
      CleanupOutput l q₀ x (rowPrecision a 1 n (n+2)) ∧
      PERunCachedWrite.Valid (Nat.le_trans (by decide : 3 ≤ 5)
        (PEB4FiniteLayout.width_five q m (ruleCount q m))) (eos.cache 0 (RationalRun.epsActive P eps)) ∧
      runStackError P hm w 0 x ≤ PERunStep.stackRadius m / 2 ∧
      PEJ5KVOnline.step (p.radii (n+2)) p.bias eps true a 1 n p.dmax eos
        (.feedback (p.offset (n+2))) = some next ∧
      (Input.feedback (p.offset (n+2))).prepare eos.hidden = some (fun c => x c + p.offset (n+2)) ∧
      (∀ j h (i : Fin (n+2)), next.cache j h i.castSucc = eos.cache j h i ∧
        next.birth j h i.castSucc = eos.birth j h i) ∧ OnBirthGrid eos ∧ OnBirthGrid next := by
  let p := linearEvaluator P eps a w
  let E := promptError P eps a n (n+2)
  have apos := (linearCoefficient_pos P eps).trans_le ha
  obtain ⟨eos, next, x, heos, hnext, hx, hstep, hprepare, hcache, hgrid⟩ :=
    linear_through_firstFeedback P eps a w
  obtain ⟨num, ideal, hn, hi, hc⟩ := prompt_error P eps heps a apos w hm (n+2) le_rfl
  have heq := Option.some.inj (hn.symm.trans heos)
  subst num
  have href := hi
  rw [ideal_linear] at href
  obtain ⟨gain, hg, hideal⟩ := ideal_eos_reference P eps heps a w hm href
  have err := hc.1
  rw [hx, hideal] at err
  obtain ⟨small, hstack⟩ := eos_small P eps n a ha
  have phase := (PEB4CompactEOSDriver.model_valid P).phase
  have obs := robustEOS_of_dist (layout P) phase
    (PEB4CompactEOSDriver.initialControl P).property _ gain E
    (stackEncoding_abs_le_one hm w) hg small x err
  obtain ⟨prev, prepared, γ, hprev, hprepared, hγ, hδ, hd⟩ :=
    linear_eos_terminal P eps heps a w hm ha heos
  have clean := linear_cleanup P eps a w hprev heos hx hprepared γ _ hγ hδ hd
  have hg0 := runOnline_onGrid (weights P eps) p.radii p.bias p.eps p.pe p.a p.k0 p.len
    p.dmax (fun j => numericInput (p.mode j) (p.offset j)) (n+2) heos
  exact ⟨eos, next, ideal, x, heos, hnext, hi, hc, hx, obs, clean,
    linear_cache_valid P eps a w hm le_rfl heos, obs.weighted_stacks hm w hstack,
    hstep, hprepare, hcache, hg0, hgrid⟩

/-- The seed for a linear-precision RUN induction. In particular the pairing bound in
CleanupOutput uses the actual EOS bit count, including on the empty word. -/
theorem linear_eos_stored (P : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps)
    (a : ℕ) (w : Fin n → Bool) (hm : 2 ≤ m) (ha : linearCoefficient P eps ≤ a) :
    ∃ (eos : State (weights P eps) (n+2)) (x : RunVec q m),
      linearRun P eps a w (n+2) = some eos ∧ eos.hidden = some x ∧
      CleanupOutput (layout P) (PEB4CompactEOSDriver.initialControl P).val x
        (rowPrecision a 1 n (n+2)) ∧
      1/4 ≤ positive (asReal x) (layout P).carrier ∧
      PERunCachedWrite.Valid (Nat.le_trans (by decide : 3 ≤ 5)
        (PEB4FiniteLayout.width_five q m (ruleCount q m))) (eos.cache 0 (RationalRun.epsActive P eps)) ∧
      runStackError P hm w 0 x ≤ PERunStep.stackRadius m / 2 := by
  obtain ⟨eos, _, _, x, heos, _, _, _, hx, obs, clean, valid, hstack, _⟩ :=
    linear_eos_handoff P eps heps a w hm ha
  have hh := (Rat.cast_le (K := ℝ)).mpr obs.carrier
  norm_num at hh
  exact ⟨eos, x, heos, hx, clean, hh, valid, hstack⟩

/-- In particular acceptance can be observed at time zero, with a gap of 1/4. -/
theorem linear_eos_gap (P : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps)
    (a : ℕ) (w : Fin n → Bool) (hm : 2 ≤ m) (ha : linearCoefficient P eps ≤ a)
    {eos : State (weights P eps) (n+2)} {x : RunVec q m}
    (heos : linearRun P eps a w (n+2) = some eos) (hx : eos.hidden = some x) :
    let l := layout P
    let q₀ := (PEB4CompactEOSDriver.initialControl P).val
    (q₀ ∈ l.accepting → 1/4 ≤ PEObservation.readout l x) ∧
    (q₀ ∉ l.accepting → PEObservation.readout l x = 0) := by
  obtain ⟨e, _, _, z, he, _, _, _, hz, obs, clean, _⟩ :=
    linear_eos_handoff P eps heps a w hm ha
  obtain rfl := Option.some.inj (he.symm.trans heos)
  obtain rfl := Option.some.inj (hz.symm.trans hx)
  exact ⟨obs.accept.mpr, fun h => clean.2.2.1.trans (if_neg h)⟩

end Handoff


section Weighted

private theorem rowUnit_le_geometric (a n i d : ℕ) (hd : d ≤ n+i+2) :
    (rowUnit (rowPrecision a 1 n i) : ℝ) ≤ (1/(2:ℝ)^a)^d := by
  have hprec : a*d ≤ rowPrecision a 1 n i := by
    unfold rowPrecision
    rw [pow_one]
    exact Nat.mul_le_mul_left a hd
  rw [rowUnit, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
    div_pow, one_pow, ← pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hprec)

/-- A later RUN charge is at most a geometric term with a fixed ratio.
The summation starts at transition zero, whose previous row is the
handoff row; the separate handoff error can be allocated to the base. -/
theorem weighted_dyadic_term_le (B : ℝ) (hB : 1 ≤ B) (a n I t : ℕ)
    (hI : n+2 ≤ I) (hdecay : B^2 * (1/(2:ℝ)^a) ≤ 1/2) :
    B^(n+2*t+4) * ((rowUnit (rowPrecision a 1 n (I+t)) : ℝ) +
      (rowUnit (rowPrecision a 1 n (I+t+1)) : ℝ)) ≤
    (2*B^4*(1/(2:ℝ)^a)^4) * (B^2*(1/(2:ℝ)^a))^t := by
  let q : ℝ := 1/(2:ℝ)^a
  have hq : 0 < q := by positivity
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hprev := rowUnit_le_geometric a n (I+t) (n+t+4) (by omega)
  have hcur := rowUnit_le_geometric a n (I+t+1) (n+t+4) (by omega)
  have hbase_sq : B ≤ B^2 := le_self_pow₀ hB (by decide)
  have hbase_q : B*q ≤ 1 :=
    (mul_le_mul_of_nonneg_right hbase_sq hq.le).trans
      (hdecay.trans (by norm_num))
  have hfactor : (B*q)^n ≤ 1 := pow_le_one₀ (mul_nonneg hB0 hq.le) hbase_q
  calc
    _ ≤ B^(n+2*t+4) * (q^(n+t+4) + q^(n+t+4)) :=
      mul_le_mul_of_nonneg_left (add_le_add hprev hcur) (pow_nonneg hB0 _)
    _ = (2*B^4*q^4) * (B^2*q)^t * (B*q)^n := by
      rw [pow_add B (n+2*t) 4, pow_add B n (2*t), pow_mul B 2 t,
        pow_add q (n+t) 4, pow_add q n t, mul_pow, mul_pow]
      ring
    _ ≤ (2*B^4*q^4) * (B^2*q)^t := by
      exact mul_le_of_le_one_right (by positivity) hfactor

private theorem half_geom_sum_le_two (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1/2) (t : ℕ) :
    (∑ j ∈ Finset.range t, r^j) ≤ 2 := by
  have hstrong : (∑ j ∈ Finset.range t, r^j) + 2*r^t ≤ 2 := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have ht := mul_le_mul_of_nonneg_left hr' (pow_nonneg hr t)
      linarith
  exact (le_add_of_nonneg_right (mul_nonneg two_pos.le (pow_nonneg hr _))).trans hstrong

/-- The K.2 dyadic charge has a uniform bound over all input lengths
and finite prefixes, with a single geometric PE precision multiplier. -/
theorem weighted_dyadic_sum_le (B : ℝ) (hB : 1 ≤ B) (a n I t : ℕ)
    (hI : n+2 ≤ I) (hdecay : B^2 * (1/(2:ℝ)^a) ≤ 1/2) :
    (∑ j ∈ Finset.range t, B^(n+2*j+4) *
      ((rowUnit (rowPrecision a 1 n (I+j)) : ℝ) +
        (rowUnit (rowPrecision a 1 n (I+j+1)) : ℝ))) ≤ 4*B^4*(1/(2:ℝ)^a)^4 := by
  let q : ℝ := 1/(2:ℝ)^a
  have hq : 0 < q := by positivity
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  calc
    _ ≤ ∑ j ∈ Finset.range t, (2*B^4*q^4)*(B^2*q)^j :=
      Finset.sum_le_sum (fun j _ => weighted_dyadic_term_le B hB a n I j hI hdecay)
    _ = (2*B^4*q^4) * ∑ j ∈ Finset.range t, (B^2*q)^j := (Finset.mul_sum _ _ _).symm
    _ ≤ (2*B^4*q^4) * 2 := mul_le_mul_of_nonneg_left
      (half_geom_sum_le_two _ (by positivity) hdecay t) (by positivity)
    _ = _ := by change _ = 4*B^4*q^4; ring


theorem weightedRowUnits_sum_le (B C tol : ℚ) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (htol : 0 < tol) (a n I t : ℕ) (ha : weightedPrecisionFloor B C tol ≤ a)
    (hI : n+2 ≤ I) :
    (C : ℝ) * (∑ j ∈ Finset.range t, (B : ℝ)^(n+2*j+4) *
      ((rowUnit (rowPrecision a 1 n (I+j)) : ℝ) +
        (rowUnit (rowPrecision a 1 n (I+j+1)) : ℝ))) ≤ (tol : ℝ) := by
  let u : ℝ := 1 / (2 : ℝ)^a
  have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hCR : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have htolR : (0 : ℝ) < (tol : ℝ) := by exact_mod_cast htol
  have hpow := (guardBits_le_iff _ _).mp ha
  have hBpow : 2*(B:ℝ)^2 ≤ (2 : ℝ)^a := by
    exact_mod_cast (le_max_left _ _).trans hpow
  have hCpow : 4*(C:ℝ)*(B:ℝ)^4/(tol:ℝ) ≤ (2 : ℝ)^a := by
    exact_mod_cast (le_max_right _ _).trans hpow
  have hdecay : (B:ℝ)^2*u ≤ 1/2 := by
    dsimp only [u]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith only [hBpow]
  have hu0 : 0 ≤ u := by unfold u; positivity
  have hu1 : u ≤ 1 := by
    unfold u
    exact (div_le_self zero_le_one (one_le_pow₀ (by norm_num))).trans_eq rfl
  have hu4 : u^4 ≤ u := by
    simpa only [pow_one] using pow_le_pow_of_le_one hu0 hu1 (show 1 ≤ (4 : ℕ) by decide)
  have hsum := weighted_dyadic_sum_le (B:ℝ) hBR a n I t hI hdecay
  calc
    _ ≤ (C:ℝ) * (4*(B:ℝ)^4*u^4) := mul_le_mul_of_nonneg_left hsum hCR
    _ = (4*(C:ℝ)*(B:ℝ)^4)*u^4 := by ring
    _ ≤ (4*(C:ℝ)*(B:ℝ)^4)*u := mul_le_mul_of_nonneg_left hu4 (by positivity)
    _ ≤ _ := dyadic_mul_le_of_guard htolR hCpow


end Weighted


open PEFirstFeedback PEEOSMargins PERunInductionStep

/-- Optional smaller handoff tolerance, selected before the word. -/
def coefficientFor (P : PEFixedMachine.Program q m) (eps tol : ℚ) : ℕ :=
  linearCoefficient P eps + rowMarginFloor tol

theorem linear_eos_accuracy (P : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps)
    (tol : ℚ) (htol : 0 < tol) (a : ℕ) (w : Fin n → Bool) (hm : 2 ≤ m)
    (ha : coefficientFor P eps tol ≤ a)
    {eos : State (weights P eps) (n+2)} {x : RunVec q m}
    (heos : linearRun P eps a w (n+2) = some eos) (hx : eos.hidden = some x) :
    let l := layout P
    let B := (PETargetDetect.stackBase m : ℝ)
    let S := PEGeometricReference.stackEncoding B w
    |ratio l x l.leftStack| ≤ (tol : ℝ) / B^n ∧
    |ratio l x l.rightStack - S| ≤ (tol : ℝ) / B^n := by
  have ha' : linearCoefficient P eps ≤ a := (Nat.le_add_right _ _).trans ha
  obtain ⟨e, _, _, z, he, _, _, _, hz, obs, _⟩ := linear_eos_handoff P eps heps a w hm ha'
  obtain rfl := Option.some.inj (he.symm.trans heos)
  obtain rfl := Option.some.inj (hz.symm.trans hx)
  let s := stackRadiusGuard m + rowMarginFloor tol
  let B : ℝ := PETargetDetect.stackBase m
  let E := promptError P eps a n (n+2)
  have hB : 0 < B := PETargetDetect.stackBase_pos m
  have hbase : B ≤ (2 : ℝ)^s := (stackRadiusGuard_spec m).2.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  have ht : (1 : ℝ) / (2 : ℝ)^s ≤ tol := by
    have h := dyadic_mul_le_of_guard (show (0 : ℝ) < tol by exact_mod_cast htol)
      (show (1 : ℝ)/(tol : ℝ) ≤ 2^s by
        exact_mod_cast (guardBits_le_iff _ _).mp (show rowMarginFloor tol ≤ s from Nat.le_add_left _ _))
    rwa [one_mul] at h
  have hsmall := linear_dyadic P eps n a s (by
    unfold coefficientFor linearCoefficient at ha
    dsimp only [s]
    omega)
  have hb : B^n * (2 : ℝ)^s ≤ 2^(s*(n+1)) := by
    rw [Nat.mul_succ s n, pow_add (2 : ℝ) (s*n) s, pow_mul (2 : ℝ) s n]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB.le hbase n) (by positivity)
  have hlim : 8*E ≤ (tol : ℝ)/B^n := by
    apply (le_div_iff₀ (by positivity)).mpr
    refine le_trans ?_ ht
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = E * (8 * (B^n * (2 : ℝ)^s)) := by ring
      _ ≤ E * (8 * 2^(s*(n+1))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hb (by norm_num)) (promptError_nonneg _ _ _ _ _)
      _ ≤ 1 := (le_div_iff₀ (by positivity)).mp hsmall
  exact ⟨obs.left.trans hlim, obs.right.trans hlim⟩

end CoconutDecember.PEB4LinearPrecision
