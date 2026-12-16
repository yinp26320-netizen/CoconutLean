import PEJ5KVSavedError
import PEPrefillBound

/-! Compare the executable online evaluator with a separate real trajectory.
Each trajectory keeps the K/V that it wrote when the position was born. -/

namespace CoconutDecember.PEJ6OnlineTrajectoryError

open I4 I10 J3 J5 PEJ5KVOnline PEJ5KVRow PldrLlm
open scoped BigOperators

abbrev RealVector (d : Nat) := EuclideanSpace ℝ (Fin d)

structure RealKV (k v : Nat) where
  key : EuclideanSpace ℝ (Fin k)
  value : EuclideanSpace ℝ (Fin v)

noncomputable def realProjectKV {d : Nat} (W : HeadWeights d)
    (x : EuclideanSpace ℝ (Fin d)) : RealKV W.qkDim W.valueDim :=
  ⟨affineProjection W.WK W.bK (WithLp.ofLp x), affineProjection W.WV W.bV (WithLp.ofLp x)⟩

noncomputable def realHead {n d : Nat} (W : HeadWeights d)
    (past : Fin n → RealKV W.qkDim W.valueDim) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin W.valueDim) :=
  let fresh := realProjectKV W x
  let q := affineProjection W.WQ W.bQ (WithLp.ofLp x)
  let keys := Fin.snoc (fun j => (past j).key) fresh.key
  let vals := Fin.snoc (fun j => (past j).value) fresh.value
  mixture (softmax (headScores W.scale q keys)) vals

/-- Changing the saved history at a fixed current input changes the inclusive
head output through the old keys and values. The current record is shared. -/
theorem realHead_cache_dist_le {n d : Nat} (W : HeadWeights d) (R : ℚ)
    (past ideal : Fin n → RealKV W.qkDim W.valueDim) (x : EuclideanSpace ℝ (Fin d))
    (hwidth : 0 < W.qkDim) (hx : ‖x‖ ≤ (R : ℝ))
    (hV : ∀ i, ‖(ideal i).value‖ ≤ ((W.bounds R).V : ℝ))
    {E : ℝ} (hE : 0 ≤ E) (hKerr : ∀ i, dist (past i).key (ideal i).key ≤ E)
    (hVerr : ∀ i, dist (past i).value (ideal i).value ≤ E) :
    dist (realHead W past x) (realHead W ideal x) ≤
      (1 + 2 * ((W.bounds R).V : ℝ) * W.scale * ((W.bounds R).Q : ℝ)) * E := by
  let q := affineProjection W.WQ W.bQ (WithLp.ofLp x)
  let fresh := realProjectKV W x
  let keys (a : Fin n → RealKV W.qkDim W.valueDim) : Fin (n+1) → EuclideanSpace ℝ (Fin W.qkDim) :=
    Fin.snoc (fun j => (a j).key) fresh.key
  let vals (a : Fin n → RealKV W.qkDim W.valueDim) : Fin (n+1) → EuclideanSpace ℝ (Fin W.valueDim) :=
    Fin.snoc (fun j => (a j).value) fresh.value
  let scores (a : Fin n → RealKV W.qkDim W.valueDim) := headScores W.scale q (keys a)
  let δ := W.scale * ((W.bounds R).Q : ℝ) * E
  have hq : ‖q‖ ≤ ((W.bounds R).Q : ℝ) := affine_norm_le W.WQ W.bQ R _ hx
  have hFresh : ‖fresh.value‖ ≤ ((W.bounds R).V : ℝ) := by
    refine (affine_norm_le W.WV W.bV R (WithLp.ofLp x) hx).trans ?_
    change (affineRadius W.WV W.bV R 0 : ℝ) ≤ (affineRadius W.WV W.bV R 1 : ℝ)
    unfold affineRadius
    push_cast
    linarith
  have hScore (i : Fin (n+1)) : |scores past i - scores ideal i| ≤ δ := by
    apply headScores_gap _ _ _ _ _ _ E (W.scale_bounds hwidth).1 hq
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [keys, Fin.snoc_last, dist_self] using hE
    · simpa only [keys, Fin.snoc_castSucc] using hKerr j
  have hValue (i : Fin (n+1)) : ‖vals past i - vals ideal i‖ ≤ E := by
    rw [← dist_eq_norm]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [vals, Fin.snoc_last, dist_self] using hE
    · simpa only [vals, Fin.snoc_castSucc] using hVerr j
  have hRadius (i : Fin (n+1)) : ‖vals ideal i‖ ≤ ((W.bounds R).V : ℝ) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [vals, Fin.snoc_last] using hFresh
    · simpa only [vals, Fin.snoc_castSucc] using hV j
  have hδ := (abs_nonneg _).trans (hScore (Fin.last n))
  have hRadius0 := (norm_nonneg _).trans hFresh
  have hm := mixture_perturb_le (softmax (scores ideal)) (softmax (scores past))
    (vals ideal) (vals past) E ((W.bounds R).V : ℝ)
    (fun i => (softmax_pos _ i).le) (softmax_sum_one _) hValue hRadius
  change dist (mixture (softmax (scores past)) (vals past))
    (mixture (softmax (scores ideal)) (vals ideal)) ≤ _
  rw [dist_eq_norm]
  refine (hm.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (softmax_l1_le _ _ δ hδ hScore) hRadius0) E)).trans_eq ?_
  dsimp only [δ]
  ring

inductive Mode (d : Nat) where
  | raw (x : Fin d → ℚ)
  | feedback

def numericInput {d : Nat} : Mode d → ℚ → PEJ5KVOnline.Input d
  | .raw x, c => .raw (fun i => x i + c)
  | .feedback, c => .feedback c

noncomputable def idealInput {d : Nat} (mode : Mode d) (offset : ℝ)
    (last : Option (EuclideanSpace ℝ (Fin d))) : Option (EuclideanSpace ℝ (Fin d)) :=
  let shift : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => offset)
  match mode with
  | .raw x => some (I10.realVector x + shift)
  | .feedback => last.map (fun y => y + shift)

def HiddenClose {d : Nat} (E : ℝ) (num : Option (Fin d → ℚ))
    (exact : Option (EuclideanSpace ℝ (Fin d))) : Prop :=
  match num, exact with
  | none, none => True
  | some x, some y => dist (I10.realVector x) y ≤ E
  | _, _ => False

private theorem sharedShift_dist {d : Nat} (x : Fin d → ℚ) (y : EuclideanSpace ℝ (Fin d))
    (c : ℚ) (s : ℝ) :
    dist (I10.realVector (fun i => x i + c)) (y + WithLp.toLp 2 (fun _ : Fin d => s)) ≤
      dist (I10.realVector x) y + ‖WithLp.toLp 2 (fun _ : Fin d => (c : ℝ) - s)‖ := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => (c : ℝ))
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => s)
  have hx : I10.realVector (fun i => x i + c) = I10.realVector x + u := by
    ext i
    change ((x i + c : ℚ) : ℝ) = (x i : ℝ) + (c : ℝ)
    exact Rat.cast_add _ _
  rw [hx]
  change dist (I10.realVector x + u) (y + v) ≤ dist (I10.realVector x) y + _
  calc
    _ ≤ dist (I10.realVector x + u) (y + u) + dist (y + u) (y + v) := dist_triangle _ _ _
    _ = dist (I10.realVector x) y + dist u v := by rw [dist_add_right, dist_add_left]
    _ = _ := by rw [dist_eq_norm u v]; rfl

/-- Raw inputs share an embedding. Feedback takes the hidden of each separate execution. -/
theorem prepare_inputs_close {d : Nat} (mode : Mode d) (c : ℚ) (s E : ℝ)
    (num : Option (Fin d → ℚ)) (exact : Option (EuclideanSpace ℝ (Fin d)))
    (hE : 0 ≤ E) (hclose : HiddenClose E num exact) {x : Fin d → ℚ}
    (hx : (numericInput mode c).prepare num = some x) :
    ∃ y, idealInput mode s exact = some y ∧
      dist (I10.realVector x) y ≤ E + ‖WithLp.toLp 2 (fun _ : Fin d => (c : ℝ) - s)‖ := by
  cases mode with
  | raw z =>
    have heq : (fun i => z i + c) = x := Option.some.inj hx
    subst x
    refine ⟨_, rfl, ?_⟩
    exact (sharedShift_dist z (I10.realVector z) c s).trans
      (add_le_add_left (by simpa only [dist_self] using hE) _)
  | feedback =>
    cases num with
    | none => cases hx
    | some z =>
      cases exact with
      | none => exact False.elim hclose
      | some w =>
        have heq : (fun i => z i + c) = x := Option.some.inj hx
        subst x
        exact ⟨_, rfl, (sharedShift_dist z w c s).trans (add_le_add_left hclose _)⟩

theorem commonOffset_norm (d : Nat) (u : ℝ) :
    ‖WithLp.toLp 2 (fun _ : Fin d => u)‖ = Real.sqrt d * |u| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq_eq_abs]

/-- Bound the entire window using a common upper bound on the varying local tolerances. -/
theorem finite_window_bound (E localError : Nat → ℝ) (N : Nat) (K δ : ℝ)
    (hK : 1 ≤ K) (hδ : 0 ≤ δ) (h0 : E 0 = 0)
    (hlocal : ∀ i < N, localError i ≤ δ)
    (hstep : ∀ i < N, E (i+1) ≤ K * E i + localError i) :
    ∀ i ≤ N, E i ≤ (N : ℝ) * K^N * δ := by
  have hp := PEPrefillBound.prefix_amplification E N K δ hK hδ h0
    (fun i hi => (hstep i hi).trans (add_le_add_right (hlocal i hi) _))
  intro i hi
  exact (hp i hi).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (by exact_mod_cast hi) (pow_le_pow_right₀ hK hi)
      (pow_nonneg (zero_le_one.trans hK) _) (Nat.cast_nonneg N)) hδ)

abbrev RealLayerCache {d : Nat} (W : LayerWeights d) (n : Nat) :=
  (h : Fin W.headCount) → Fin n → RealKV (W.heads h).qkDim (W.heads h).valueDim

abbrev RealRowCache {d L : Nat} (net : Fin L → LayerWeights d) (n : Nat) :=
  (j : Fin L) → RealLayerCache (net j) n

private noncomputable def liftKV {k v : Nat} (record : KV k v) : RealKV k v :=
  ⟨realVector record.key, realVector record.value⟩

/-- Exactly the existing real layer, with real old K/V supplied explicitly. -/
noncomputable def realLayerHidden {d n : Nat} (W : LayerWeights d) (bias : LayerBiases W)
    (eps : ℝ) (past : RealLayerCache W n) (x : RealVector d) : RealVector d :=
  let heads := concatHeads W.valueDims fun h => WithLp.ofLp (realHead (W.heads h) (past h) x)
  exactLayerTail W bias eps (x + affineProjection W.WO bias.bO heads)

theorem realLayerHidden_lift {d n : Nat} (W : LayerWeights d) (bias : LayerBiases W)
    (eps : ℝ) (past : LayerCache W n) (x : RealVector d) :
    realLayerHidden W bias eps (fun h i => liftKV (past h i)) x = exactLayer W bias eps past x :=
  rfl

noncomputable def layerCacheGain {d : Nat} (W : LayerWeights d) (eps R : ℚ) : ℝ :=
  (twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) : ℝ) * (matrixBound W.WO : ℝ) *
    ∑ h, ((W.heads h).bounds R).analyticG (W.heads h).scale

theorem layerCacheGain_nonneg {d : Nat} (W : LayerWeights d) (eps R : ℚ)
    (heps : 0 ≤ eps) (hR : 0 ≤ R) (hwidth : ∀ h, 0 < (W.heads h).qkDim) :
    0 ≤ layerCacheGain W eps R := by
  have ht : 0 ≤ (twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) : ℝ) := by
    exact_mod_cast twoNormGain_nonneg eps _ _ heps (matrixBound_nonneg W.W1) (matrixBound_nonneg W.W2)
  have ho : 0 ≤ (matrixBound W.WO : ℝ) := by exact_mod_cast matrixBound_nonneg W.WO
  exact mul_nonneg (mul_nonneg ht ho) (Finset.sum_nonneg fun h _ =>
    (((W.heads h).bounds R).G_bounds ((W.heads h).bounds_nonneg R hR) _
      ((W.heads h).scale_bounds (hwidth h))).1)

/-- With a common current hidden input, the only variation prior to
the two layer normalizations is carried by the historical attention outputs. -/
theorem realLayer_cache_dist_le {d n : Nat} [NeZero d] (W : LayerWeights d) (b : LayerBiases W)
    (eps R : ℚ) (past ideal : RealLayerCache W n) (x : RealVector d)
    (heps : 0 < eps) (hwidth : ∀ h, 0 < (W.heads h).qkDim) (hx : ‖x‖ ≤ (R : ℝ))
    (hV : ∀ h i, ‖(ideal h i).value‖ ≤ (((W.heads h).bounds R).V : ℝ))
    {E : ℝ} (hE : 0 ≤ E) (hKerr : ∀ h i, dist (past h i).key (ideal h i).key ≤ E)
    (hVerr : ∀ h i, dist (past h i).value (ideal h i).value ≤ E) :
    dist (realLayerHidden W b eps past x) (realLayerHidden W b eps ideal x) ≤
      layerCacheGain W eps R * E := by
  let G (h : Fin W.headCount) := ((W.heads h).bounds R).analyticG (W.heads h).scale
  let p (h : Fin W.headCount) := WithLp.ofLp (realHead (W.heads h) (past h) x)
  let q (h : Fin W.headCount) := WithLp.ofLp (realHead (W.heads h) (ideal h) x)
  let u := affineProjection W.WO b.bO (concatHeads W.valueDims p)
  let v := affineProjection W.WO b.bO (concatHeads W.valueDims q)
  have hR : 0 ≤ R := by exact_mod_cast (norm_nonneg _).trans hx
  have hg (h : Fin W.headCount) : 0 ≤ G h :=
    (((W.heads h).bounds R).G_bounds ((W.heads h).bounds_nonneg R hR) _
      ((W.heads h).scale_bounds (hwidth h))).1
  have hp := concatHeads_dist_le_sum W.valueDims p q (fun h => G h * E)
    (fun h => mul_nonneg (hg h) hE) (fun h =>
      realHead_cache_dist_le (W.heads h) R (past h) (ideal h) x
        (hwidth h) hx (hV h) hE (hKerr h) (hVerr h))
  rw [← Finset.sum_mul] at hp
  have ho : 0 ≤ (matrixBound W.WO : ℝ) := by exact_mod_cast matrixBound_nonneg W.WO
  have huv := (dist_affine_le_matrixBound W.WO b.bO _ _).trans
    (mul_le_mul_of_nonneg_left hp ho)
  have hres : dist (x + u) (x + v) ≤ (matrixBound W.WO : ℝ) * ((∑ h, G h) * E) := by
    simpa only [dist_eq_norm, add_sub_add_comm, sub_self, zero_add] using huv
  have ht : 0 ≤ (twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) : ℝ) := by
    exact_mod_cast twoNormGain_nonneg eps _ _ heps.le (matrixBound_nonneg W.W1) (matrixBound_nonneg W.W2)
  refine (exactLayerTail_dist_le W b eps heps (x + u) (x + v)).trans
    ((mul_le_mul_of_nonneg_left hres ht).trans_eq ?_)
  simp only [layerCacheGain, G, mul_assoc]

structure RealPrefix {d L : Nat} (net : Fin L → LayerWeights d) (n t : Nat) (ht : t ≤ L) where
  cache : (j : Fin t) → RealLayerCache (net (j.castLE ht)) (n+1)
  hidden : RealVector d

/-- At one position the ideal layers read their own old records, and
each appends the real projection of its actual current input. -/
noncomputable def realPrefix {d L n : Nat} (net : Fin L → LayerWeights d)
    (bias : (j : Fin L) → LayerBiases (net j)) (eps : ℝ) (past : RealRowCache net n)
    (x : RealVector d) : (t : Nat) → (ht : t ≤ L) → RealPrefix net n t ht
  | 0, _ => ⟨fun j => Fin.elim0 j, x⟩
  | t+1, ht =>
    let prev := realPrefix net bias eps past x t (Nat.le_of_succ_le ht)
    let j := (Fin.last t).castLE ht
    let saved (h : Fin (net j).headCount) :=
      Fin.snoc (past j h) (realProjectKV ((net j).heads h) prev.hidden)
    ⟨Fin.snoc prev.cache saved, realLayerHidden (net j) (bias j) eps (past j) prev.hidden⟩

theorem realPrefix_cache {d L n : Nat} (net : Fin L → LayerWeights d)
    (bias : (j : Fin L) → LayerBiases (net j)) (eps : ℝ) (past : RealRowCache net n)
    (x : RealVector d) (t : Nat) (ht : t ≤ L) (i : Fin t) :
    (realPrefix net bias eps past x t ht).cache i =
      let j := i.castLE ht
      let before := (realPrefix net bias eps past x j.val j.isLt.le).hidden
      fun h => Fin.snoc (past j h) (realProjectKV ((net j).heads h) before) := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [realPrefix, Fin.snoc_last, Fin.val_castLE, Fin.val_last]
    · dsimp only [realPrefix]
      rw [Fin.snoc_castSucc]
      exact ih (Nat.le_of_succ_le ht) k

structure RealState {d L : Nat} (net : Fin L → LayerWeights d) (n : Nat) where
  cache : RealRowCache net n
  hidden : Option (RealVector d)

/-- The model and common input stream, with separate positional offsets.
A feedback event supplies only the offsets, and each run reads its own hidden. -/
structure Program {d L : Nat} (net : Fin L → LayerWeights d) where
  radii : Nat → Fin L → ℚ
  bias : (j : Fin L) → LayerBiases (net j)
  eps : ℚ
  pe : Bool
  a : Nat
  k0 : Nat
  len : Nat
  dmax : Nat
  mode : Nat → Mode d
  offset : Nat → ℚ
  exactOffset : Nat → ℝ

section Execution

variable {d L : Nat} {net : Fin L → LayerWeights d} (p : Program net)

def numericRun (t : Nat) : Option (State net t) :=
  runOnline net p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
    (fun i => numericInput (p.mode i) (p.offset i)) t

private noncomputable def idealWrite {d L n : Nat} {net : Fin L → LayerWeights d}
    (p : Program net) (prev : RealState net n) (x : RealVector d) : RealState net (n+1) :=
  let out := realPrefix net p.bias p.eps prev.cache x L le_rfl
  ⟨fun j => out.cache j, some out.hidden⟩

noncomputable def idealStep {n : Nat} (prev : RealState net n) : Option (RealState net (n+1)) := do
  let x ← idealInput (p.mode n) (p.exactOffset n) prev.hidden
  return idealWrite p prev x

noncomputable def idealRun : (t : Nat) → Option (RealState net t)
  | 0 => some ⟨fun _ _ i => Fin.elim0 i, none⟩
  | t+1 => do
    let prev ← idealRun t
    idealStep p prev

end Execution

/-- Distances in the cache are pointwise Euclidean distances at birth slots. -/
def CacheClose {d L n : Nat} {net : Fin L → LayerWeights d}
    (E : ℝ) (num : RowCache net n) (ideal : RealRowCache net n) : Prop :=
  ∀ j h i, dist (realVector (num j h i).key) (ideal j h i).key ≤ E ∧
    dist (realVector (num j h i).value) (ideal j h i).value ≤ E

def RecordClose {d L n : Nat} {net : Fin L → LayerWeights d}
    (E : ℝ) (num : State net n) (ideal : RealState net n) : Prop :=
  HiddenClose E num.hidden ideal.hidden ∧ CacheClose E num.cache ideal.cache

private theorem recordClose_mono {d L n : Nat} {net : Fin L → LayerWeights d}
    {num : State net n} {ideal : RealState net n} {E F : ℝ}
    (h : RecordClose E num ideal) (hle : E ≤ F) : RecordClose F num ideal := by
  refine ⟨?_, fun j k i => ⟨(h.2 j k i).1.trans hle, (h.2 j k i).2.trans hle⟩⟩
  have hh := h.1
  cases hn : num.hidden <;> cases hi : ideal.hidden <;> simp only [HiddenClose, hn, hi] at hh ⊢
  all_goals first | exact hh | exact hh.trans hle

private theorem factor_nonneg {d : Nat} (W : LayerWeights d) (eps R : ℚ) (heps : 0 < eps) :
    0 ≤ W.realFactorA eps R := by
  have hf : 0 ≤ (twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) : ℝ) := by
    exact_mod_cast twoNormGain_nonneg eps _ _ heps.le
      (matrixBound_nonneg W.W1) (matrixBound_nonneg W.W2)
  have ho : 0 ≤ (matrixBound W.WO : ℝ) := by exact_mod_cast matrixBound_nonneg W.WO
  unfold LayerWeights.realFactorA analyticA
  positivity

/-- At layer zero the current input can already differ. At each following
layer the input error and the unchanged old-cache error add. -/
noncomputable def prefixGain {d L : Nat} (net : Fin L → LayerWeights d)
    (eps : ℚ) (R : Fin L → ℚ) : (t : Nat) → t ≤ L → ℝ
  | 0, _ => 1
  | t+1, ht =>
    let j := (Fin.last t).castLE ht
    (net j).realFactorA eps (R j) * prefixGain net eps R t (Nat.le_of_succ_le ht) +
      layerCacheGain (net j) eps (R j)

/-- An envelope for one position. It bounds the computed layer gains
and the new-record projections, and contains no trajectory-distance hypothesis. -/
structure GainFits {d L : Nat} (net : Fin L → LayerWeights d) (eps : ℚ)
    (R : Fin L → ℚ) (K : ℝ) : Prop where
  hidden : prefixGain net eps R L le_rfl ≤ K
  key : ∀ j h, (matrixBound ((net j).heads h).WK : ℝ) *
    prefixGain net eps R j.val j.isLt.le ≤ K
  value : ∀ j h, (matrixBound ((net j).heads h).WV : ℝ) *
    prefixGain net eps R j.val j.isLt.le ≤ K

section CompareRows

variable {d L n : Nat} [NeZero d] {net : Fin L → LayerWeights d}
  (R : Fin L → ℚ) (bias : (j : Fin L) → LayerBiases (net j)) (eps : ℚ)

/-- The two exact computations start with possibly different inputs. The
first reads the actual stored rationals, the second its independent real history. -/
theorem exactPrefix_real_dist_le (num : RowCache net n) (ideal : RealRowCache net n)
    (x y : RealVector d) {E T : ℝ}
    (hE : 0 ≤ E) (hET : E ≤ T) (hin : dist x y ≤ T)
    (hcache : CacheClose E num ideal)
    (heps : 0 < eps) (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hx : ∀ j : Fin L, ‖exactPrefix net bias eps num x j.val j.isLt.le‖ ≤ (R j : ℝ))
    (hy : ∀ j : Fin L, ‖(realPrefix net bias eps ideal y j.val j.isLt.le).hidden‖ ≤ (R j : ℝ))
    (hK : ∀ j h i, ‖realVector (num j h i).key‖ ≤ ((((net j).heads h).bounds (R j)).K : ℝ))
    (hV : ∀ j h i, ‖realVector (num j h i).value‖ ≤ ((((net j).heads h).bounds (R j)).V : ℝ))
    (hIV : ∀ j h i, ‖(ideal j h i).value‖ ≤ ((((net j).heads h).bounds (R j)).V : ℝ))
    (t : Nat) (ht : t ≤ L) :
    dist (exactPrefix net bias eps num x t ht) (realPrefix net bias eps ideal y t ht).hidden ≤
      prefixGain net eps R t ht * T := by
  induction t with
  | zero => simpa only [exactPrefix, realPrefix, prefixGain, one_mul] using hin
  | succ t ih =>
    let j := (Fin.last t).castLE ht
    let u := exactPrefix net bias eps num x t (Nat.le_of_succ_le ht)
    let v := (realPrefix net bias eps ideal y t (Nat.le_of_succ_le ht)).hidden
    have hsame := exactLayer_hidden_dist_le (net j) (bias j) eps (R j) (num j) u v
      heps (hwidth j) (hx j) (hy j) (hK j) (hV j)
    have hreal := realLayer_cache_dist_le (net j) (bias j) eps (R j)
      (fun h i => liftKV (num j h i)) (ideal j) v heps (hwidth j) (hy j) (hIV j) hE
      (fun h i => (hcache j h i).1) (fun h i => (hcache j h i).2)
    rw [realLayerHidden_lift] at hreal
    have hR : 0 ≤ R j := by exact_mod_cast (norm_nonneg _).trans (hy j)
    have hB := layerCacheGain_nonneg (net j) eps (R j) heps.le hR (hwidth j)
    have hA := factor_nonneg (net j) eps (R j) heps
    change dist (exactLayer (net j) (bias j) eps (num j) u)
      (realLayerHidden (net j) (bias j) eps (ideal j) v) ≤
      ((net j).realFactorA eps (R j) * prefixGain net eps R t (Nat.le_of_succ_le ht) +
        layerCacheGain (net j) eps (R j)) * T
    rw [add_mul, mul_assoc]
    exact (dist_triangle _ (exactLayer (net j) (bias j) eps (num j) v) _).trans
      (add_le_add (hsame.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht)) hA))
        (hreal.trans (mul_le_mul_of_nonneg_left hET hB)))

end CompareRows

section OnlineBounds

variable {d L : Nat} {net : Fin L → LayerWeights d} (p : Program net)

/-- Only gains for the current position, and norm bounds for the respective
layer inputs and frozen caches, are needed for the local comparison. -/
structure RowRadii (i : Nat) (num : State net i) (ideal : RealState net i)
    (x : Fin d → ℚ) (y : RealVector d) : Prop where
  numeric : ∀ j : Fin L,
    ‖realVector (referencePrefix net (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      num.cache x j.val j.isLt.le).hidden‖ ≤ (p.radii i j : ℝ)
  localExact : ∀ j : Fin L,
    ‖exactPrefix net p.bias p.eps num.cache (realVector x) j.val j.isLt.le‖ ≤ (p.radii i j : ℝ)
  idealHidden : ∀ j : Fin L,
    ‖(realPrefix net p.bias p.eps ideal.cache y j.val j.isLt.le).hidden‖ ≤ (p.radii i j : ℝ)
  key : ∀ j h k,
    ‖realVector (num.cache j h k).key‖ ≤ ((((net j).heads h).bounds (p.radii i j)).K : ℝ)
  value : ∀ j h k,
    ‖realVector (num.cache j h k).value‖ ≤ ((((net j).heads h).bounds (p.radii i j)).V : ℝ)
  idealValue : ∀ j h k,
    ‖(ideal.cache j h k).value‖ ≤ ((((net j).heads h).bounds (p.radii i j)).V : ℝ)

noncomputable def rowTolerance (i : Nat) : ℝ :=
  let unit := (rowUnit (rowPrecision p.a p.k0 p.len (i+1)) : ℝ)
  if p.pe then unit / 2 else unit

noncomputable def positionError (i : Nat) : ℝ :=
  ‖WithLp.toLp 2 (fun _ : Fin d => (p.offset i : ℝ) - p.exactOffset i)‖

theorem positionError_eq (i : Nat) :
    positionError p i = Real.sqrt d * |(p.offset i : ℝ) - p.exactOffset i| :=
  commonOffset_norm d _

noncomputable def localCharge (K : ℝ) (i : Nat) : ℝ :=
  rowTolerance p i + K * positionError p i

/-- The PE evaluator and the first-layer position offset share the budget
of J.12. Without PE, all of it is available to the evaluator. -/
theorem localCharge_le_rowUnit (K : ℝ) (i : Nat)
    (hshift : K * positionError p i ≤
      if p.pe then (rowUnit (rowPrecision p.a p.k0 p.len (i+1)) : ℝ) / 2 else 0) :
    localCharge p K i ≤ (rowUnit (rowPrecision p.a p.k0 p.len (i+1)) : ℝ) := by
  let u := (rowUnit (rowPrecision p.a p.k0 p.len (i+1)) : ℝ)
  cases hp : p.pe with
  | false =>
    have h0 : K * positionError p i ≤ 0 := by simpa [hp] using hshift
    simpa [localCharge, rowTolerance, hp, u] using add_le_add_left h0 u
  | true =>
    have h0 : K * positionError p i ≤ u / 2 := by simpa [hp, u] using hshift
    calc
      localCharge p K i = u / 2 + K * positionError p i := by simp [localCharge, rowTolerance, hp, u]
      _ ≤ u / 2 + u / 2 := add_le_add le_rfl h0
      _ = _ := by dsimp only [u]; ring

private theorem rowTolerance_nonneg (i : Nat) : 0 ≤ rowTolerance p i := by
  have hu : 0 ≤ (rowUnit (rowPrecision p.a p.k0 p.len (i+1)) : ℝ) := by
    unfold rowUnit
    positivity
  unfold rowTolerance
  split <;> positivity

private theorem numeric_step {i : Nat} {num : State net i} {next : State net (i+1)}
    (hnum : numericRun p i = some num) (hnext : numericRun p (i+1) = some next) :
    PEJ5KVOnline.step (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax num
      (numericInput (p.mode i) (p.offset i)) = some next := by
  unfold numericRun at hnum hnext
  simpa only [runOnline, hnum, bind, Option.bind_some] using hnext

/-- Produce the next ideal state from its own history and bound the
distance between actual returned records. The previous-record bound and
the position error enter through the one comparison of current inputs. -/
theorem runOnline_trajectory_step_error [NeZero d] {i : Nat}
    {num : State net i} {next : State net (i+1)} {ideal : RealState net i} {E K : ℝ}
    (hE : 0 ≤ E) (hK : 1 ≤ K)
    (hnum : numericRun p i = some num) (hnext : numericRun p (i+1) = some next)
    (hclose : RecordClose E num ideal)
    (heps : 0 < p.eps) (hmax : d ≤ p.dmax)
    (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ p.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ p.dmax)
    (hgain : GainFits net p.eps (p.radii i) K)
    (hbounds : ∀ x y, (numericInput (p.mode i) (p.offset i)).prepare num.hidden = some x →
      idealInput (p.mode i) (p.exactOffset i) ideal.hidden = some y → RowRadii p i num ideal x y) :
    ∃ idealNext, idealStep p ideal = some idealNext ∧
      RecordClose (K * E + localCharge p K i) next idealNext := by
  have hstep := numeric_step p hnum hnext
  obtain ⟨prev, x, hprev, hx⟩ := PEJ5KVSavedError.runOnline_birth_input_exists
    net p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
    (fun j => numericInput (p.mode j) (p.offset j)) (Nat.lt_succ_self i) hnext
  have hprev_eq := Option.some.inj (hprev.symm.trans hnum)
  subst prev
  obtain ⟨y, hy, hin⟩ := prepare_inputs_close (p.mode i) (p.offset i) (p.exactOffset i)
    E num.hidden ideal.hidden hE hclose.1 hx
  let T := E + positionError p i
  have hp0 : 0 ≤ positionError p i := norm_nonneg _
  have hET : E ≤ T := le_add_of_nonneg_right hp0
  have hT : 0 ≤ T := hE.trans hET
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hrad := hbounds x y hx hy
  have hR (j : Fin L) : 0 ≤ p.radii i j := by
    exact_mod_cast (norm_nonneg _).trans (hrad.localExact j)
  have hgrid := runOnline_onGrid net p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
    (fun j => numericInput (p.mode j) (p.offset j)) i hnum
  let out := referencePrefix net (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax num.cache x L le_rfl
  have hrow : runRow net (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      num.cache num.birth x = some out :=
    runRow_eq_reference net (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      num.cache num.birth x hgrid
  unfold PEJ5KVOnline.step at hstep
  simp only [hx, hrow, bind, Option.bind_some, pure, Option.some.injEq] at hstep
  have hlocal := runRow_record_error net (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax
    num.cache num.birth x hgrid heps hR hmax hwidth hkmax hvmax hrad.numeric
    hrad.localExact hrad.key hrad.value hrow
  have hreal := exactPrefix_real_dist_le (p.radii i) p.bias p.eps num.cache ideal.cache
    (realVector x) y hE hET hin hclose.2 heps hwidth hrad.localExact hrad.idealHidden
    hrad.key hrad.value hrad.idealValue
  have hsum : rowTolerance p i + K * T = K * E + localCharge p K i := by
    dsimp [T, localCharge]
    ring
  have hold : E ≤ K * E + localCharge p K i := by
    rw [← hsum]
    have hmul : T ≤ K * T := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hT
    exact hET.trans (hmul.trans (le_add_of_nonneg_left (rowTolerance_nonneg p i)))
  refine ⟨idealWrite p ideal y, ?_, ?_, ?_⟩
  · simp only [idealStep, hy, bind, Option.bind_some, pure]
  · have hhidden : next.hidden = some out.hidden := by rw [← hstep]; rfl
    rw [hhidden]
    change dist (realVector out.hidden) (realPrefix net p.bias p.eps ideal.cache y L le_rfl).hidden ≤ _
    rw [← hsum]
    exact (dist_triangle _ (exactPrefix net p.bias p.eps num.cache (realVector x) L le_rfl) _).trans
      (add_le_add hlocal.1 ((hreal L le_rfl).trans (mul_le_mul_of_nonneg_right hgain.hidden hT)))
  · intro j h k
    let z := (realPrefix net p.bias p.eps ideal.cache y j.val j.isLt.le).hidden
    have hc : (idealWrite p ideal y).cache j h =
        Fin.snoc (ideal.cache j h) (realProjectKV ((net j).heads h) z) :=
      congrFun (realPrefix_cache net p.bias p.eps ideal.cache y L le_rfl j) h
    refine Fin.lastCases ?_ (fun slot => ?_) k
    · have hcur : next.cache j h (Fin.last i) = out.cache j h (Fin.last i) := by
        rw [← hstep]
        rfl
      have hkey := dist_affine_le_matrixBound ((net j).heads h).WK ((net j).heads h).bK
        (WithLp.ofLp (exactPrefix net p.bias p.eps num.cache (realVector x) j.val j.isLt.le))
        (WithLp.ofLp z)
      have hval := dist_affine_le_matrixBound ((net j).heads h).WV ((net j).heads h).bV
        (WithLp.ofLp (exactPrefix net p.bias p.eps num.cache (realVector x) j.val j.isLt.le))
        (WithLp.ofLp z)
      have hAkey : 0 ≤ (matrixBound ((net j).heads h).WK : ℝ) := by
        exact_mod_cast matrixBound_nonneg ((net j).heads h).WK
      have hAval : 0 ≤ (matrixBound ((net j).heads h).WV : ℝ) := by
        exact_mod_cast matrixBound_nonneg ((net j).heads h).WV
      have hk := mul_le_mul_of_nonneg_left (hreal j.val j.isLt.le) hAkey
      have hv := mul_le_mul_of_nonneg_left (hreal j.val j.isLt.le) hAval
      rw [← mul_assoc] at hk hv
      have hk' := (hkey.trans hk).trans (mul_le_mul_of_nonneg_right (hgain.key j h) hT)
      have hv' := (hval.trans hv).trans (mul_le_mul_of_nonneg_right (hgain.value j h) hT)
      have hl := hlocal.2 j h
      rw [hc, Fin.snoc_last, hcur, ← hsum]
      exact ⟨(dist_triangle _ _ _).trans (add_le_add hl.1 hk'),
        (dist_triangle _ _ _).trans (add_le_add hl.2 hv')⟩
    · have hkeep : next.cache j h slot.castSucc = num.cache j h slot :=
        (PEJ5KVSavedError.runOnline_cache_persists
          net p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
          (fun j => numericInput (p.mode j) (p.offset j)) (Nat.le_succ i) hnum hnext j h slot).1
      rw [hc, Fin.snoc_castSucc, hkeep]
      exact ⟨(hclose.2 j h slot).1.trans hold, (hclose.2 j h slot).2.trans hold⟩

/-- The radius hypotheses are tested on the two actual prefix states and
their prepared inputs, after each execution has chosen its own feedback. -/
def WindowRadii (N : Nat) : Prop :=
  ∀ i < N, ∀ (num : State net i) (ideal : RealState net i) (x : Fin d → ℚ) (y : RealVector d),
    numericRun p i = some num → idealRun p i = some ideal →
    (numericInput (p.mode i) (p.offset i)).prepare num.hidden = some x →
    idealInput (p.mode i) (p.exactOffset i) ideal.hidden = some y →
    RowRadii p i num ideal x y

noncomputable def envelope (K : ℝ) : Nat → ℝ
  | 0 => 0
  | i+1 => K * envelope K i + localCharge p K i

private theorem envelope_nonneg (K : ℝ) (hK : 0 ≤ K) (i : Nat) : 0 ≤ envelope p K i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    exact add_nonneg (mul_nonneg hK ih)
      (add_nonneg (rowTolerance_nonneg p i) (mul_nonneg hK (norm_nonneg _)))

private theorem numericRun_exists (first : ∃ x, p.mode 0 = .raw x) (i : Nat) :
    ∃ out, numericRun p i = some out := by
  cases i with
  | zero => exact ⟨empty net, rfl⟩
  | succ i =>
    obtain ⟨x, hx⟩ := first
    have hraw : numericInput (p.mode 0) (p.offset 0) = .raw (fun j => x j + p.offset 0) := by
      simp only [hx, numericInput]
    obtain ⟨out, _, hrun, _⟩ := runOnline_has_hidden net p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      (fun n => numericInput (p.mode n) (p.offset n)) hraw i
    exact ⟨out, hrun⟩

private theorem trajectory_envelope [NeZero d] {N : Nat} {K : ℝ}
    (first : ∃ x, p.mode 0 = .raw x) (hK : 1 ≤ K)
    (heps : 0 < p.eps) (hmax : d ≤ p.dmax)
    (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ p.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ p.dmax)
    (hgain : ∀ i < N, GainFits net p.eps (p.radii i) K)
    (hradii : WindowRadii p N) (i : Nat) (hi : i ≤ N) :
    ∃ (num : State net i) (ideal : RealState net i),
      numericRun p i = some num ∧ idealRun p i = some ideal ∧
        RecordClose (envelope p K i) num ideal := by
  induction i with
  | zero =>
    let initial : RealState net 0 := ⟨fun _ _ i => Fin.elim0 i, none⟩
    exact ⟨empty net, initial, rfl, rfl, trivial, fun _ _ i => Fin.elim0 i⟩
  | succ i ih =>
    have hi' : i < N := hi
    obtain ⟨num, ideal, hnum, hideal, hclose⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨next, hnext⟩ := numericRun_exists p first (i+1)
    obtain ⟨idealNext, hstep, hcloseNext⟩ := runOnline_trajectory_step_error p
      (envelope_nonneg p K (zero_le_one.trans hK) i) hK hnum hnext hclose heps hmax hwidth
      hkmax hvmax (hgain i hi') (fun x y hx hy => hradii i hi' num ideal x y hnum hideal hx hy)
    have hNextIdeal : idealRun p (i+1) = some idealNext := by
      simp only [idealRun, hideal, bind, Option.bind_some, hstep]
    exact ⟨next, idealNext, hnext, hNextIdeal, hcloseNext⟩

/-- Start the actual and ideal machines from their empty states and common
raw prompt. Under the per-row bounds and the two-part positional budget,
every record in the window is within the J.6 amplification envelope. -/
theorem runOnline_trajectory_error [NeZero d] {N : Nat} {K η : ℝ}
    (first : ∃ x, p.mode 0 = .raw x) (hK : 1 ≤ K) (hη : 0 ≤ η)
    (heps : 0 < p.eps) (hmax : d ≤ p.dmax)
    (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ p.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ p.dmax)
    (hgain : ∀ i < N, GainFits net p.eps (p.radii i) K)
    (hradii : WindowRadii p N)
    (hshift : ∀ i < N, K * positionError p i ≤
      if p.pe then (rowUnit (rowPrecision p.a p.k0 p.len (i+1)) : ℝ) / 2 else 0)
    (hbudget : ∀ i < N, (rowUnit (rowPrecision p.a p.k0 p.len (i+1)) : ℝ) ≤ η)
    (i : Nat) (hi : i ≤ N) :
    ∃ (num : State net i) (ideal : RealState net i),
      numericRun p i = some num ∧ idealRun p i = some ideal ∧
        RecordClose ((N : ℝ) * K^N * η) num ideal := by
  obtain ⟨num, ideal, hnum, hideal, hclose⟩ := trajectory_envelope p first hK heps hmax
    hwidth hkmax hvmax hgain hradii i hi
  have hlocal (k : Nat) (hk : k < N) : localCharge p K k ≤ η :=
    (localCharge_le_rowUnit p K k (hshift k hk)).trans (hbudget k hk)
  have hbound := finite_window_bound (envelope p K) (localCharge p K) N K η hK hη rfl
    hlocal (fun _ _ => le_rfl) i hi
  exact ⟨num, ideal, hnum, hideal, recordClose_mono hclose hbound⟩

end OnlineBounds

section Checks

private def testRaw : Fin 2 → ℚ := ![1, 3]
private def noLayers (j : Fin 0) : LayerWeights 2 := Fin.elim0 j

private def feedbackTest : Program noLayers where
  radii _ j := Fin.elim0 j
  bias j := Fin.elim0 j
  eps := 16
  pe := true
  a := 1
  k0 := 0
  len := 1
  dmax := 2
  mode
    | 0 => .raw testRaw
    | _ + 1 => .feedback
  offset
    | 0 => 0
    | _ + 1 => 1/4
  exactOffset
    | 0 => 0
    | _ + 1 => ((1/2 : ℚ) : ℝ)

-- Both coordinates are fed back, once, with the respective run's offset.
#guard
  (numericRun feedbackTest 2).map (fun out => out.hidden.map List.ofFn) ==
    some (some [5/4, 13/4])

example : (idealRun feedbackTest 2).map RealState.hidden =
    some (some (realVector testRaw + WithLp.toLp 2 (fun _ : Fin 2 => (0 : ℝ)) +
      WithLp.toLp 2 (fun _ : Fin 2 => ((1/2 : ℚ) : ℝ)))) :=
  rfl

private def cacheTestNet (_ : Fin 1) : LayerWeights 1 where
  headCount := 1
  heads _ := ⟨1, 1, 0, fun _ _ => 1, fun _ _ => -1, 0, 0, 0⟩
  ffnDim := 0
  WO := 0
  W1 := 0
  W2 := 0

private def cacheTest : Program cacheTestNet where
  radii _ _ := 1
  bias j := LayerBiases.zero (cacheTestNet j)
  eps := 16
  pe := false
  a := 1
  k0 := 1
  len := 1
  dmax := 1
  mode
    | 0 => .raw (fun _ => 1/3)
    | _ + 1 => .feedback
  offset _ := 0
  exactOffset _ := 0

-- Check the actual physical row executor: the feedback append leaves the old
-- K/V untouched and is assigned its own birth precision.
#guard
  match numericRun cacheTest 1, numericRun cacheTest 2 with
  | some first, some second =>
    let h : Fin (cacheTestNet 0).headCount := ⟨0, by decide⟩
    let z : Fin 1 := 0
    let before := first.cache 0 h 0
    let after := second.cache 0 h 0
    before.key z == after.key z && before.value z == after.value z &&
      first.birth 0 h 0 == second.birth 0 h 0 && second.birth 0 h 0 != second.birth 0 h 1
  | _, _ => false

end Checks

#print axioms realHead_cache_dist_le
#print axioms realLayerHidden_lift
#print axioms layerCacheGain_nonneg
#print axioms realLayer_cache_dist_le
#print axioms realPrefix_cache
#print axioms exactPrefix_real_dist_le
#print axioms prepare_inputs_close
#print axioms commonOffset_norm
#print axioms positionError_eq
#print axioms finite_window_bound
#print axioms localCharge_le_rowUnit
#print axioms runOnline_trajectory_step_error
#print axioms runOnline_trajectory_error

end CoconutDecember.PEJ6OnlineTrajectoryError

