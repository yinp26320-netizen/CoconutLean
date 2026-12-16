import PEJ3PhysicalSameGridHead
import PEJ5KVRow

/-! Execute a single J.5 row with the same-grid physical heads. The row
uses each layer's own frozen caches and the hidden coordinates produced
by the previous layer. The PE flag selects the existing precision plan.
The numerical bound uses the existing certified row budget. -/
namespace CoconutDecember.PEJ5SameGridPhysicalRow

open I4 I10 J3 J5

open I4 I10 J3 J5

/-- Sequence the heads in index order, retaining the dependent type of
each cache. A failed head makes the layer fail. -/
private def collectHeads : {m : Nat} → {α : Fin m → Type} →
    ((h : Fin m) → Option (α h)) → Option ((h : Fin m) → α h)
  | 0, _, _ => some (fun h => Fin.elim0 h)
  | _+1, _, jobs => do
    let first ← jobs 0
    let rest ← collectHeads (fun h => jobs h.succ)
    return Fin.cases first rest

private theorem collectHeads_some {m : Nat} {α : Fin m → Type} (outputs : (h : Fin m) → α h) :
    collectHeads (fun h => some (outputs h)) = some outputs := by
  induction m with
  | zero =>
    unfold collectHeads
    apply congrArg some
    funext h
    exact Fin.elim0 h
  | succ m ih =>
    simp only [collectHeads, bind, Option.bind_some, ih]
    apply congrArg some
    funext h
    exact Fin.cases rfl (fun _ => rfl) h

/-- Run the same-grid physical head once per head index. Use each returned
cache together with its rounded readout, and evaluate the original J.5 tail. -/
def runLayer {d n L : Nat} (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (j : Fin L)
    (b : LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : Nat)
    (past : LayerCache (net j) n) (birth : Fin (net j).headCount → Fin n → Nat)
    (x : Fin d → ℚ) : Option (LayerCache (net j) (n+1) × (Fin d → ℚ)) :=
  let W := net j
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let plan := headWritePlan pe (rowPrecision a k0 len (n+1)) dmax C M j
  let jobs (h : Fin W.headCount) :
      Option ((Fin (n+1) → KV (W.heads h).qkDim (W.heads h).valueDim) ×
        (Fin (W.heads h).valueDim → ℚ)) :=
    let head := W.heads h
    (PEJ3PhysicalSameGridHead.headStep plan.1 plan.2 (head.bounds (R j)).V
      (projectQuery head x) (past h) (projectKV head x) (birth h)).map
        fun (stored, out) => (stored, out.readout)
  (collectHeads jobs).map fun heads =>
    -- Share the rounded coordinates wherever the layer tail uses them.
    let joined := Vector.ofFn (concatHeads W.valueDims (fun h => (heads h).2))
    let residual := x + rationalAffine W.WO b.bO (fun lane => joined[lane.val])
    (fun h => (heads h).1, rationalLayerTail W b eps plan (decide (j.val+1=L)) residual)

/-- Equality of the complete per-head cache and the entire hidden vector
returned by one successful layer execution. -/
theorem runLayer_eq_rationalLayer {d n L : Nat} (net : Fin L → LayerWeights d) (R : Fin L → ℚ)
    (j : Fin L) (b : LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : Nat)
    (past : LayerCache (net j) n) (birth : Fin (net j).headCount → Fin n → Nat)
    (x : Fin d → ℚ) (hold : ∀ h i, PEJ3ScoreBits.OnKVGrid (birth h i) (past h i)) :
    runLayer net R j b eps pe a k0 len dmax past birth x =
      some (rationalLayer net R j b eps pe a k0 len dmax past x) := by
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let plan := headWritePlan pe (rowPrecision a k0 len (n+1)) dmax C M j
  have hh (h : Fin (net j).headCount) :
      (PEJ3PhysicalSameGridHead.headStep plan.1 plan.2 (((net j).heads h).bounds (R j)).V
        (projectQuery ((net j).heads h) x) (past h) (projectKV ((net j).heads h) x) (birth h)).map
          (fun (stored, out) => (stored, out.readout)) =
        some (certifiedProjectedOnline ((net j).heads h) (R j) x pe a k0 len dmax C M j (past h)) :=
    PEJ3PhysicalSameGridHead.headStep_eq_certifiedHeadStep _ _ _ _ _ _ _ (hold h)
  unfold runLayer
  dsimp only
  dsimp only [plan, C, M] at hh
  simp only [hh, collectHeads_some, Option.map_some, Vector.getElem_ofFn, Fin.eta]
  rfl

/-- The replacement preserves the complete cache and hidden result of the
existing executable layer on an old cache represented at its birth grids. -/
theorem runLayer_eq_kvLayer {d n L : Nat} (net : Fin L → LayerWeights d) (R : Fin L → ℚ)
    (j : Fin L) (b : LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : Nat)
    (past : LayerCache (net j) n) (birth : Fin (net j).headCount → Fin n → Nat)
    (x : Fin d → ℚ) (hold : ∀ h i, PEJ3ScoreBits.OnKVGrid (birth h i) (past h i)) :
    runLayer net R j b eps pe a k0 len dmax past birth x =
      PEJ3KVLayer.runLayer net R j b eps pe a k0 len dmax past birth x :=
  (runLayer_eq_rationalLayer net R j b eps pe a k0 len dmax past birth x hold).trans
    (PEJ3KVLayer.runLayer_eq_rationalLayer net R j b eps pe a k0 len dmax past birth x hold).symm



section Execution

variable {d n L : Nat} (net : Fin L → LayerWeights d) (R : Fin L → ℚ)
    (bias : (j : Fin L) → LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : Nat)
    (past : PEJ5KVRow.RowCache net n)

/-- The prefix keeps each layer's returned cache. Its actual hidden
coordinates are materialized once for the next layer at this position. -/
def runPrefix (birth : PEJ5KVRow.Births net n) (x : Fin d → ℚ) :
    (t : Nat) → (ht : t ≤ L) → Option (PEJ5KVRow.Prefix net n t ht)
  | 0, _ => some ⟨fun j => Fin.elim0 j, x⟩
  | t+1, ht => do
    let prev ← runPrefix birth x t (Nat.le_of_succ_le ht)
    let j := (Fin.last t).castLE ht
    let (cache, hidden) ←
      runLayer net R j (bias j) eps pe a k0 len dmax (past j) (birth j) prev.hidden
    let slots := Vector.ofFn hidden
    return ⟨Fin.snoc prev.cache cache, fun i => slots[i.val]⟩

def runRow (birth : PEJ5KVRow.Births net n) (x : Fin d → ℚ) :
    Option (PEJ5KVRow.Prefix net n L le_rfl) :=
  runPrefix net R bias eps pe a k0 len dmax past birth x L le_rfl

theorem runPrefix_eq_kvPrefix (birth : PEJ5KVRow.Births net n) (x : Fin d → ℚ)
    (hold : ∀ j h i, PEJ3ScoreBits.OnKVGrid (birth j h i) (past j h i)) (t : Nat) (ht : t ≤ L) :
    runPrefix net R bias eps pe a k0 len dmax past birth x t ht =
      PEJ5KVRow.runPrefix net R bias eps pe a k0 len dmax past birth x t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let j := (Fin.last t).castLE ht
    have hLayer (hidden : Fin d → ℚ) :
        runLayer net R j (bias j) eps pe a k0 len dmax (past j) (birth j) hidden =
          PEJ3KVLayer.runLayer net R j (bias j) eps pe a k0 len dmax (past j) (birth j) hidden :=
      runLayer_eq_kvLayer net R j (bias j) eps pe a k0 len dmax (past j) (birth j) hidden (hold j)
    dsimp only [j] at hLayer
    simp only [runPrefix, PEJ5KVRow.runPrefix, ih (Nat.le_of_succ_le ht), hLayer]

/-- Complete equality of the per-layer inclusive KV caches and the final
hidden vector. The reference row is used in the proof of this equality. -/
theorem runRow_eq_kvRow (birth : PEJ5KVRow.Births net n) (x : Fin d → ℚ)
    (hold : ∀ j h i, PEJ3ScoreBits.OnKVGrid (birth j h i) (past j h i)) :
    runRow net R bias eps pe a k0 len dmax past birth x =
      PEJ5KVRow.runRow net R bias eps pe a k0 len dmax past birth x :=
  runPrefix_eq_kvPrefix net R bias eps pe a k0 len dmax past birth x hold L le_rfl

end Execution

section ActualPrefix

variable {d n L : Nat} (net : Fin L → LayerWeights d) (R : Fin L → ℚ)
    (bias : (j : Fin L) → LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : Nat)
    (past : PEJ5KVRow.RowCache net n)

/-- Every inclusive layer cache in the physical prefix comes from that
layer's invocation on the actual preceding prefix's hidden vector. -/
theorem runPrefix_cache_actual (birth : PEJ5KVRow.Births net n) (x : Fin d → ℚ)
    (t : Nat) (ht : t ≤ L) (i : Fin t) {out : PEJ5KVRow.Prefix net n t ht}
    (hrun : runPrefix net R bias eps pe a k0 len dmax past birth x t ht = some out) :
    let j := i.castLE ht
    ∃ before layerOut,
      runPrefix net R bias eps pe a k0 len dmax past birth x j.val j.isLt.le = some before ∧
      runLayer net R j (bias j) eps pe a k0 len dmax (past j) (birth j) before.hidden =
        some layerOut ∧
      out.cache i = layerOut.1 := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    rw [runPrefix] at hrun
    obtain ⟨prev, hp, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨⟨cache, hidden⟩, hs, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    change some _ = some out at hrun
    cases Option.some.inj hrun
    refine Fin.lastCases ?_ (fun k => ?_) i
    · refine ⟨prev, (cache, hidden), hp, hs, ?_⟩
      simp only [Fin.snoc_last]
    · obtain ⟨before, res, hBefore, hLayer, hCache⟩ := ih (Nat.le_of_succ_le ht) k hp
      refine ⟨before, res, hBefore, hLayer, ?_⟩
      simpa only [Fin.snoc_castSucc] using hCache

end ActualPrefix

#print axioms runPrefix_cache_actual
open PEJ5KVRow (RowCache Births Prefix)
open I4 I10 J3 J5

/-- The result of the physical row has the existing J.5 hidden and
current-record error bound on the same prefix. -/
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
      ‖realVector (PEJ5KVRow.referencePrefix net R bias eps pe a k0 len dmax past x j.val j.isLt.le).hidden‖ ≤
        (R j : ℝ))
    (hy : ∀ j : Fin L, ‖PEJ5KVRow.exactPrefix net bias eps past (realVector x) j.val j.isLt.le‖ ≤ (R j : ℝ))
    (hK : ∀ j h i, ‖realVector (past j h i).key‖ ≤ ((((net j).heads h).bounds (R j)).K : ℝ))
    (hV : ∀ j h i, ‖realVector (past j h i).value‖ ≤ ((((net j).heads h).bounds (R j)).V : ℝ))
    {out : Prefix net n L le_rfl}
    (hrun : runRow net R bias eps pe a k0 len dmax past birth x = some out) :
    let η : ℝ := if pe then (rowUnit (rowPrecision a k0 len (n+1)) : ℝ)/2
      else (rowUnit (rowPrecision a k0 len (n+1)) : ℝ)
    dist (realVector out.hidden) (PEJ5KVRow.exactPrefix net bias eps past (realVector x) L le_rfl) ≤ η ∧
      ∀ j h,
        let W := (net j).heads h
        let y := WithLp.ofLp (PEJ5KVRow.exactPrefix net bias eps past (realVector x) j.val j.isLt.le)
        let stored := out.cache j h (Fin.last n)
        dist (realVector stored.key) (affineProjection W.WK W.bK y) ≤ η ∧
        dist (realVector stored.value) (affineProjection W.WV W.bV y) ≤ η := by
  have hkvRun := (runRow_eq_kvRow net R bias eps pe a k0 len dmax past birth x hold).symm.trans hrun
  exact PEJ5KVRow.runRow_record_error net R bias eps pe a k0 len dmax past birth x hold
    heps hR hmax hds hkmax hvmax hx hy hK hV hkvRun

/-- Transfer the frozen-history and birth-grid guarantees to the actual
physical row result. -/
theorem runRow_cache_grid {d n L : Nat}
    (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (bias : (j : Fin L) → LayerBiases (net j))
    (eps : ℚ) (pe : Bool) (a k0 len dmax : Nat)
    (past : RowCache net n) (birth : Births net n) (x : Fin d → ℚ)
    (hold : ∀ j h i, PEJ3ScoreBits.OnKVGrid (birth j h i) (past j h i))
    {out : Prefix net n L le_rfl}
    (hrun : runRow net R bias eps pe a k0 len dmax past birth x = some out)
    (j : Fin L) (h : Fin (net j).headCount) :
    let plan := headWritePlan pe (rowPrecision a k0 len (n+1)) dmax
      (modelEvalConstant net eps R) (modelFactors net eps R) j
    (∀ i : Fin n, out.cache j h i.castSucc = past j h i) ∧
      ∀ i : Fin (n+1), PEJ3ScoreBits.OnKVGrid
        (PEJ3BornWords.writeBirths plan.1 (birth j h) i) (out.cache j h i) := by
  have hkvRun := (runRow_eq_kvRow net R bias eps pe a k0 len dmax past birth x hold).symm.trans hrun
  exact PEJ5KVRow.runRow_cache_grid net R bias eps pe a k0 len dmax past birth x hold
    hkvRun j h

/-- A radius checked on each successful physical input prefix suffices
for the numeric-radius premise of the row error certificate. -/
theorem referencePrefix_radius_of_runPrefix {d n L : Nat}
    (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (bias : (j : Fin L) → LayerBiases (net j))
    (eps : ℚ) (pe : Bool) (a k0 len dmax : Nat)
    (past : RowCache net n) (birth : Births net n) (x : Fin d → ℚ)
    (hold : ∀ j h i, PEJ3ScoreBits.OnKVGrid (birth j h i) (past j h i))
    (hx : ∀ (j : Fin L) (pref : Prefix net n j.val j.isLt.le),
      runPrefix net R bias eps pe a k0 len dmax past birth x j.val j.isLt.le = some pref →
        ‖realVector pref.hidden‖ ≤ (R j : ℝ)) :
    ∀ j : Fin L,
      ‖realVector
        (PEJ5KVRow.referencePrefix net R bias eps pe a k0 len dmax past x j.val j.isLt.le).hidden‖ ≤
          (R j : ℝ) := by
  intro j
  apply hx j
  exact (runPrefix_eq_kvPrefix net R bias eps pe a k0 len dmax past birth x hold
    j.val j.isLt.le).trans
    (PEJ5KVRow.runPrefix_eq_reference net R bias eps pe a k0 len dmax past birth x hold
      j.val j.isLt.le)

#print axioms runRow_record_error
#print axioms runRow_cache_grid
#print axioms referencePrefix_radius_of_runPrefix

#print axioms runLayer_eq_rationalLayer
#print axioms runLayer_eq_kvLayer
#print axioms runPrefix_eq_kvPrefix
#print axioms runRow_eq_kvRow

section Checks

private def checkHead (layer head : Nat) : HeadWeights 2 :=
  ⟨4, if layer = 1 ∧ head = 0 then 2 else 1, 0,
    fun _ i => if i.val = head then 1/4 else 0,
    fun l i => if (head + l.val) % 2 = i.val then 1/2 else 0, 0, 0, 0⟩

private def checkNet (j : Fin 2) : LayerWeights 2 where
  headCount := j.val+1
  heads h := checkHead j.val h.val
  ffnDim := 1
  WO r c := if r.val = c.val then 1/2 else 0
  W1 := 0
  W2 := 0

private def checkBias (j : Fin 2) := LayerBiases.zero (checkNet j)

private def checkBirth : PEJ5KVRow.Births checkNet 2 :=
  fun j h i => 2 + j.val + 2*h.val + i.val

private def checkPast : PEJ5KVRow.RowCache checkNet 2 :=
  fun j h i => ⟨fun _ => (((j.val+i.val : Nat) : ℚ)-1)/4,
    fun _ => (((h.val+2*i.val : Nat) : ℚ)-1)/4⟩

private def checkInput : Fin 2 → ℚ := ![1/2, -3/8]

private def cacheSnapshot {n : Nat} (cache : PEJ5KVRow.RowCache checkNet n) :=
  List.ofFn fun j => List.ofFn fun h => List.ofFn fun i =>
    (List.ofFn (cache j h i).key, List.ofFn (cache j h i).value)

private def snapshot (out : PEJ5KVRow.Prefix checkNet 2 2 le_rfl) :=
  (cacheSnapshot out.cache, List.ofFn out.hidden)

#guard
  let new := runRow checkNet (fun _ => 1) checkBias 16 false 1 0 2 4
    checkPast checkBirth checkInput
  let old := PEJ5KVRow.runRow checkNet (fun _ => 1) checkBias 16 false 1 0 2 4
    checkPast checkBirth checkInput
  new.isSome && new.map snapshot == old.map snapshot

#guard
  let execution := do
    let first ← runPrefix checkNet (fun _ => 1) checkBias 16 true 1 0 2 4
      checkPast checkBirth checkInput 1 (by decide)
    let out ← runRow checkNet (fun _ => 1) checkBias 16 true 1 0 2 4
      checkPast checkBirth checkInput
    let plan := headWritePlan true (rowPrecision 1 0 2 3) 4
      (modelEvalConstant checkNet 16 (fun _ => 1)) (modelFactors checkNet 16 (fun _ => 1)) 1
    let h : Fin (checkNet 1).headCount := ⟨0, by decide⟩
    let head := (checkNet 1).heads h
    let current := List.ofFn (out.cache 1 h (Fin.last 2)).key
    let expected := List.ofFn ((writeCache plan.1 (checkPast 1 h)
      (projectKV head first.hidden)) (Fin.last 2)).key
    let wrong := List.ofFn ((writeCache plan.1 (checkPast 1 h)
      (projectKV head checkInput)) (Fin.last 2)).key
    pure (current == expected && current != wrong &&
      cacheSnapshot (fun j h i => out.cache j h i.castSucc) == cacheSnapshot checkPast)
  execution = some true

#guard
  (runPrefix checkNet (fun _ => 1) checkBias 16 true 1 0 2 4
    checkPast checkBirth checkInput 0 (by decide)).map
      (fun out => List.ofFn out.hidden) = some (List.ofFn checkInput)

end Checks
end CoconutDecember.PEJ5SameGridPhysicalRow
