import PEJ3KVLayer
import LayerInputCompare

/-! A J.5 position evaluates the layers in order. Each layer receives
its own frozen history and the complete hidden vector from the previous
layer at this position. -/

namespace CoconutDecember.PEJ5KVRow

open I4 I10 J3 J5

abbrev RowCache {d L : Nat} (net : Fin L → LayerWeights d) (n : Nat) :=
  (j : Fin L) → LayerCache (net j) n

abbrev Births {d L : Nat} (net : Fin L → LayerWeights d) (n : Nat) :=
  (j : Fin L) → Fin (net j).headCount → Fin n → Nat

/-- Keep the caches of exactly the layers already executed. -/
structure Prefix {d L : Nat} (net : Fin L → LayerWeights d) (n t : Nat) (ht : t ≤ L) where
  cache : (j : Fin t) → LayerCache (net (j.castLE ht)) (n+1)
  hidden : Fin d → ℚ

section Execution

variable {d n L : Nat} (net : Fin L → LayerWeights d) (R : Fin L → ℚ)
    (bias : (j : Fin L) → LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : Nat)
    (past : RowCache net n)

/-- Reference composition of the existing rational layer at this position. -/
def referencePrefix (x : Fin d → ℚ) : (t : Nat) → (ht : t ≤ L) → Prefix net n t ht
  | 0, _ => ⟨fun j => Fin.elim0 j, x⟩
  | t+1, ht =>
    let prev := referencePrefix x t (Nat.le_of_succ_le ht)
    let j := (Fin.last t).castLE ht
    let out := rationalLayer net R j (bias j) eps pe a k0 len dmax (past j) prev.hidden
    ⟨Fin.snoc prev.cache out.1, out.2⟩

def runPrefix (birth : Births net n) (x : Fin d → ℚ) :
    (t : Nat) → (ht : t ≤ L) → Option (Prefix net n t ht)
  | 0, _ => some ⟨fun j => Fin.elim0 j, x⟩
  | t+1, ht => do
    let prev ← runPrefix birth x t (Nat.le_of_succ_le ht)
    let j := (Fin.last t).castLE ht
    let (cache, hidden) ←
      PEJ3KVLayer.runLayer net R j (bias j) eps pe a k0 len dmax (past j) (birth j) prev.hidden
    let slots := Vector.ofFn hidden
    return ⟨Fin.snoc prev.cache cache, fun i => slots[i.val]⟩

def runRow (birth : Births net n) (x : Fin d → ℚ) : Option (Prefix net n L le_rfl) :=
  runPrefix net R bias eps pe a k0 len dmax past birth x L le_rfl

theorem runPrefix_eq_reference (birth : Births net n) (x : Fin d → ℚ)
    (hold : ∀ j h i, PEJ3ScoreBits.OnKVGrid (birth j h i) (past j h i)) (t : Nat) (ht : t ≤ L) :
    runPrefix net R bias eps pe a k0 len dmax past birth x t ht =
      some (referencePrefix net R bias eps pe a k0 len dmax past x t ht) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [runPrefix, referencePrefix, ih (Nat.le_of_succ_le ht), bind, Option.bind_some,
      PEJ3KVLayer.runLayer_eq_rationalLayer _ _ _ _ _ _ _ _ _ _ _ _ _ (hold _),
      Vector.getElem_ofFn, Fin.eta]
    rfl

theorem runRow_eq_reference (birth : Births net n) (x : Fin d → ℚ)
    (hold : ∀ j h i, PEJ3ScoreBits.OnKVGrid (birth j h i) (past j h i)) :
    runRow net R bias eps pe a k0 len dmax past birth x =
      some (referencePrefix net R bias eps pe a k0 len dmax past x L le_rfl) :=
  runPrefix_eq_reference net R bias eps pe a k0 len dmax past birth x hold L le_rfl

/-- A saved cache is that layer's output on the preceding hidden, with
the layer's own unchanged history as the input cache. -/
theorem referencePrefix_cache (x : Fin d → ℚ) (t : Nat) (ht : t ≤ L) (i : Fin t) :
    (referencePrefix net R bias eps pe a k0 len dmax past x t ht).cache i =
      let j := i.castLE ht
      let before := (referencePrefix net R bias eps pe a k0 len dmax past x j.val j.isLt.le).hidden
      (rationalLayer net R j (bias j) eps pe a k0 len dmax (past j) before).1 := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [referencePrefix, Fin.snoc_last, Fin.val_castLE, Fin.val_last]
    · dsimp only [referencePrefix]
      rw [Fin.snoc_castSucc]
      exact ih (Nat.le_of_succ_le ht) k

theorem runRow_cache_spec (birth : Births net n) (x : Fin d → ℚ)
    (hold : ∀ j h i, PEJ3ScoreBits.OnKVGrid (birth j h i) (past j h i))
    {out : Prefix net n L le_rfl}
    (hrun : runRow net R bias eps pe a k0 len dmax past birth x = some out)
    (j : Fin L) (h : Fin (net j).headCount) :
    let before := (referencePrefix net R bias eps pe a k0 len dmax past x j.val j.isLt.le).hidden
    let plan := headWritePlan pe (rowPrecision a k0 len (n+1)) dmax
      (modelEvalConstant net eps R) (modelFactors net eps R) j
    out.cache j h = writeCache plan.1 (past j h) (projectKV ((net j).heads h) before) := by
  rw [runRow_eq_reference net R bias eps pe a k0 len dmax past birth x hold] at hrun
  rw [← Option.some.inj hrun]
  dsimp only
  rw [referencePrefix_cache]
  rfl

theorem runRow_cache_grid (birth : Births net n) (x : Fin d → ℚ)
    (hold : ∀ j h i, PEJ3ScoreBits.OnKVGrid (birth j h i) (past j h i))
    {out : Prefix net n L le_rfl}
    (hrun : runRow net R bias eps pe a k0 len dmax past birth x = some out)
    (j : Fin L) (h : Fin (net j).headCount) :
    let plan := headWritePlan pe (rowPrecision a k0 len (n+1)) dmax
      (modelEvalConstant net eps R) (modelFactors net eps R) j
    (∀ i : Fin n, out.cache j h i.castSucc = past j h i) ∧
      ∀ i : Fin (n+1), PEJ3ScoreBits.OnKVGrid
        (PEJ3BornWords.writeBirths plan.1 (birth j h) i) (out.cache j h i) := by
  dsimp only
  rw [runRow_cache_spec net R bias eps pe a k0 len dmax past birth x hold hrun j h]
  exact ⟨fun i => writeCache_old _ _ _ i, PEJ3BornWords.writeCache_onGrid _ _ _ _ (hold j h)⟩

end Execution

/-- Ideal hidden states at the same position, with the same frozen
cache at each layer and no rounding of that layer's current record. -/
noncomputable def exactPrefix {d n L : Nat} (net : Fin L → LayerWeights d)
    (bias : (j : Fin L) → LayerBiases (net j)) (eps : ℝ) (past : RowCache net n)
    (x : EuclideanSpace ℝ (Fin d)) : (t : Nat) → t ≤ L → EuclideanSpace ℝ (Fin d)
  | 0, _ => x
  | t+1, ht =>
    let j := (Fin.last t).castLE ht
    exactLayer (net j) (bias j) eps (past j) (exactPrefix net bias eps past x t (Nat.le_of_succ_le ht))

/-- The I.4 record budget for the actual successful J.5 row. Both
numeric and ideal layer inputs satisfy their stipulated radii. -/
theorem runRow_record_error {d n L : Nat} [NeZero d]
    (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (bias : (j : Fin L) → LayerBiases (net j))
    (eps : ℚ) (pe : Bool) (a k0 len dmax : Nat)
    (past : RowCache net n) (birth : Births net n) (x : Fin d → ℚ)
    (hold : ∀ j h i, PEJ3ScoreBits.OnKVGrid (birth j h i) (past j h i))
    (heps : 0 < eps) (hR : ∀ j, 0 ≤ R j) (hmax : d ≤ dmax)
    (hds : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ dmax)
    (hx : ∀ j : Fin L,
      ‖realVector (referencePrefix net R bias eps pe a k0 len dmax past x j.val j.isLt.le).hidden‖ ≤
        (R j : ℝ))
    (hy : ∀ j : Fin L, ‖exactPrefix net bias eps past (realVector x) j.val j.isLt.le‖ ≤ (R j : ℝ))
    (hK : ∀ j h i, ‖realVector (past j h i).key‖ ≤ ((((net j).heads h).bounds (R j)).K : ℝ))
    (hV : ∀ j h i, ‖realVector (past j h i).value‖ ≤ ((((net j).heads h).bounds (R j)).V : ℝ))
    {out : Prefix net n L le_rfl}
    (hrun : runRow net R bias eps pe a k0 len dmax past birth x = some out) :
    let η : ℝ := if pe then (rowUnit (rowPrecision a k0 len (n+1)) : ℝ)/2
      else (rowUnit (rowPrecision a k0 len (n+1)) : ℝ)
    dist (realVector out.hidden) (exactPrefix net bias eps past (realVector x) L le_rfl) ≤ η ∧
      ∀ j h,
        let W := (net j).heads h
        let y := WithLp.ofLp (exactPrefix net bias eps past (realVector x) j.val j.isLt.le)
        let stored := out.cache j h (Fin.last n)
        dist (realVector stored.key) (affineProjection W.WK W.bK y) ≤ η ∧
        dist (realVector stored.value) (affineProjection W.WV W.bV y) ≤ η := by
  let q := rowPrecision a k0 len (n+1)
  let C := modelEvalConstant net eps R
  let η : ℝ := if pe then (rowUnit q : ℝ)/2 else (rowUnit q : ℝ)
  let X (i : Fin (L+1)) :=
    (referencePrefix net R bias eps pe a k0 len dmax past x i.val (Nat.le_of_lt_succ i.isLt)).hidden
  let Y (i : Fin (L+1)) :=
    exactPrefix net bias eps past (realVector x) i.val (Nat.le_of_lt_succ i.isLt)
  let err (i : Fin (L+1)) := dist (realVector (X i)) (Y i)
  let keyErr (j : Fin L) (h : Fin (net j).headCount) :=
    let W := (net j).heads h
    dist (realVector (out.cache j h (Fin.last n)).key)
      (affineProjection W.WK W.bK (WithLp.ofLp (Y j.castSucc)))
  let valErr (j : Fin L) (h : Fin (net j).headCount) :=
    let W := (net j).heads h
    dist (realVector (out.cache j h (Fin.last n)).value)
      (affineProjection W.WV W.bV (WithLp.ofLp (Y j.castSucc)))
  have hη : 0 ≤ η := by
    have hunit : 0 ≤ (rowUnit q : ℝ) := by unfold rowUnit; positivity
    dsimp only [η]
    split
    · exact div_nonneg hunit (by norm_num)
    · exact hunit
  have hξ : (layerCompareBudget pe q C : ℝ) = η / (C : ℝ) := by
    cases pe <;> simp [η, layerCompareBudget]
  have hlocal (j : Fin L) : err j.succ ≤ (net j).realFactorA eps (R j) * err j.castSucc + η/C := by
    have h := rationalLayer_step_hidden_error net R j (bias j) eps pe a k0 len dmax (past j)
      (X j.castSucc) (Y j.castSucc) heps hR hmax (hds j) (hkmax j) (hvmax j) (hx j) (hy j) (hK j) (hV j)
    dsimp only at h
    rw [← hξ]
    exact h
  have hkv (j : Fin L) (h : Fin (net j).headCount) :
      keyErr j h ≤ (matrixBound ((net j).heads h).WK : ℝ) * err j.castSucc + η/C ∧
        valErr j h ≤ (matrixBound ((net j).heads h).WV : ℝ) * err j.castSucc + η/C := by
    let W := (net j).heads h
    let τ := (headWritePlan pe q dmax C (modelFactors net eps R) j).2
    have hτ : (τ : ℝ)/2 ≤ η/C := by
      have hM : (1 : ℝ) ≤ (modelFactors net eps R j : ℝ) := by
        exact_mod_cast (show (1 : ℚ) ≤ modelFactors net eps R j from
          (by norm_num : (1 : ℚ) ≤ 3).trans ((net j).factorM_ge_three eps (R j) heps.le (hR j)))
      have hnonneg : 0 ≤ η / (C : ℝ) :=
        div_nonneg hη (by exact_mod_cast (show 0 ≤ C from zero_le_one.trans
          (modelEvalConstant_ge_one net eps R)))
      have hdiv : (η / (C : ℝ)) / (modelFactors net eps R j : ℝ) ≤ η/C :=
        div_le_self hnonneg hM
      have hbase : (τ : ℝ) = (η / (C : ℝ)) / (modelFactors net eps R j : ℝ) := by
        dsimp only [τ]
        rw [headWritePlan_budget, Rat.cast_div, hξ]
      rw [hbase]
      have hτ0 : 0 ≤ (η / (C : ℝ)) / (modelFactors net eps R j : ℝ) :=
        div_nonneg hnonneg (zero_le_one.trans hM)
      linarith only [hdiv, hτ0]
    have heq := runRow_cache_spec net R bias eps pe a k0 len dmax past birth x hold hrun j h
    dsimp only at heq
    have hcache :
        out.cache j h = (rationalLayer net R j (bias j) eps pe a k0 len dmax
          (past j) (X j.castSucc)).1 h := heq
    obtain ⟨hk, hv⟩ := rationalLayer_cache_current_le net R j (bias j) eps pe a k0 len dmax
      (past j) (X j.castSucc) h heps hR (hkmax j h) (hvmax j h)
    rw [← hcache] at hk hv
    change dist _ (realVector (rationalAffine W.WK W.bK (X j.castSucc))) ≤ (τ : ℝ)/2 at hk
    change dist _ (realVector (rationalAffine W.WV W.bV (X j.castSucc))) ≤ (τ : ℝ)/2 at hv
    rw [realVector_rationalAffine] at hk hv
    have hkRef := dist_affine_le_matrixBound W.WK W.bK (fun i => (X j.castSucc i : ℝ))
      (WithLp.ofLp (Y j.castSucc))
    have hvRef := dist_affine_le_matrixBound W.WV W.bV (fun i => (X j.castSucc i : ℝ))
      (WithLp.ofLp (Y j.castSucc))
    exact ⟨local_compare _ _ _ _ _ _ (hk.trans hτ) hkRef,
      local_compare _ _ _ _ _ _ (hv.trans hτ) hvRef⟩
  have hzero : err 0 = 0 := dist_self _
  obtain ⟨hhidden, hrecords⟩ := model_record_error net eps R err keyErr valErr η heps.le hR
    hds hη (fun _ => dist_nonneg) hzero hlocal (fun j h => (hkv j h).1) (fun j h => (hkv j h).2)
  have hout := Option.some.inj
    ((runRow_eq_reference net R bias eps pe a k0 len dmax past birth x hold).symm.trans hrun)
  constructor
  · rw [← hout]
    exact hhidden
  · exact hrecords

section Checks

private def testHead {m : Nat} (wide : Bool) (h : Fin m) : HeadWeights 2 :=
  let width := if wide && h.val == 0 then 2 else 1
  ⟨4, width, 0, fun _ i => if i.val = h.val then 1/4 else 0,
    fun l i => if (h.val + l.val) % 2 = i.val then 1/2 else 0, 0, 0, 0⟩

private def testLayer (wide : Bool) : LayerWeights 2 where
  headCount := if wide then 2 else 1
  heads h := testHead wide h
  ffnDim := 1
  WO := fun r c => if r.val = c.val then 1/2 else 0
  W1 := 0
  W2 := 0

private def testNet (j : Fin 2) : LayerWeights 2 := testLayer (j.val == 1)
private def testBias (j : Fin 2) := LayerBiases.zero (testNet j)
private def testPast : RowCache testNet 1 :=
  fun j h _ => ⟨fun _ => (j.val : ℚ)/4, fun _ => (h.val : ℚ)/4⟩
private def testBirth : Births testNet 1 := fun j h _ => 2 + j.val + h.val
private def testX : Fin 2 → ℚ := ![1/2,-1/2]

private def layerSnapshot {n : Nat} {W : LayerWeights 2} (cache : LayerCache W n) :=
  List.ofFn fun h => List.ofFn fun i => (List.ofFn (cache h i).key, List.ofFn (cache h i).value)

private def cacheSnapshot {n : Nat} (cache : RowCache testNet n) :=
  List.ofFn fun j => layerSnapshot (cache j)

private def snapshot (out : Prefix testNet 1 2 le_rfl) :=
  (cacheSnapshot (fun j => out.cache j), List.ofFn out.hidden)

-- The second layer has more heads and one wider value output. Its
-- current record uses layer one's hidden, with a distinct frozen history.
#guard
  let first := rationalLayer testNet (fun _ => 1) 0 (testBias 0) 16 false 1 0 2 4 (testPast 0) testX
  let hidden := Vector.ofFn first.2
  let second := rationalLayer testNet (fun _ => 1) 1 (testBias 1) 16 false 1 0 2 4 (testPast 1)
    (fun i => hidden[i.val])
  let expected := ([layerSnapshot first.1, layerSnapshot second.1], List.ofFn second.2)
  (runRow testNet (fun _ => 1) testBias 16 false 1 0 2 4 testPast testBirth testX).map snapshot ==
    some expected

#guard
  (runRow testNet (fun _ => 1) testBias 16 true 1 0 2 4 testPast testBirth testX).map
    (fun out => cacheSnapshot (fun j h i => out.cache j h i.castSucc)) =
    some (cacheSnapshot testPast)

-- A prefix of zero layers preserves the input without consuming a cache.
#guard
  (runPrefix testNet (fun _ => 1) testBias 16 true 1 0 2 4 testPast testBirth testX 0
    (by omega)).map (fun out => List.ofFn out.hidden) = some (List.ofFn testX)

end Checks

#print axioms runPrefix_eq_reference
#print axioms runRow_eq_reference
#print axioms runRow_cache_spec
#print axioms runRow_cache_grid
#print axioms runRow_record_error

end CoconutDecember.PEJ5KVRow
