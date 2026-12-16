import PEJ3KVAttention
import CertifiedLayer

/-! The J.5 layer uses the actual J.3 tape readout in every head. The
PE/NoPE switch, the precision plan and the two normalizations are the
ones of the existing rational layer. -/

namespace CoconutDecember.PEJ3KVLayer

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
    (PEJ3KVAttention.headStep plan.1 plan.2 (head.bounds (R j)).V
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
      (PEJ3KVAttention.headStep plan.1 plan.2 (((net j).heads h).bounds (R j)).V
        (projectQuery ((net j).heads h) x) (past h) (projectKV ((net j).heads h) x) (birth h)).map
          (fun (stored, out) => (stored, out.readout)) =
        some (certifiedProjectedOnline ((net j).heads h) (R j) x pe a k0 len dmax C M j (past h)) :=
    PEJ3KVAttention.headStep_eq_certifiedHeadStep _ _ _ _ _ _ _ (hold h)
  unfold runLayer
  dsimp only
  dsimp only [plan, C, M] at hh
  simp only [hh, collectHeads_some, Option.map_some, Vector.getElem_ofFn, Fin.eta]
  rfl

theorem runLayer_hidden_error {d n L : Nat} [NeZero d]
    (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (j : Fin L)
    (b : LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : Nat)
    (past : LayerCache (net j) n) (birth : Fin (net j).headCount → Fin n → Nat) (x : Fin d → ℚ)
    (hold : ∀ h i, PEJ3ScoreBits.OnKVGrid (birth h i) (past h i))
    (heps : 0 < eps) (hR : ∀ l, 0 ≤ R l) (hmax : d ≤ dmax)
    (hds : ∀ h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ h, ((net j).heads h).qkDim ≤ dmax)
    (hvmax : ∀ h, ((net j).heads h).valueDim ≤ dmax)
    (hx : ‖realVector x‖ ≤ (R j : ℝ))
    (hV : ∀ h i, ‖realVector (past h i).value‖ ≤ ((((net j).heads h).bounds (R j)).V : ℝ))
    {out : LayerCache (net j) (n+1) × (Fin d → ℚ)}
    (hrun : runLayer net R j b eps pe a k0 len dmax past birth x = some out) :
    let C := modelEvalConstant net eps R
    let M := modelFactors net eps R
    let plan := headWritePlan pe (rowPrecision a k0 len (n+1)) dmax C M j
    dist (realVector out.2) (exactLayer (net j) b eps past (realVector x)) ≤
      ((M j : ℝ)-1) * (plan.2 : ℝ) := by
  rw [runLayer_eq_rationalLayer net R j b eps pe a k0 len dmax past birth x hold] at hrun
  rw [← Option.some.inj hrun]
  exact rationalLayer_hidden_error net R j b eps pe a k0 len dmax past x
    heps hR hmax hds hkmax hvmax hx hV

section Checks

private def exampleHead (h : Fin 2) : HeadWeights 2 :=
  ⟨4, 1, 0, 0, fun _ i => if h = i then 1/2 else 0, 0, 0, 0⟩

private def exampleLayer : LayerWeights 2 where
  headCount := 2
  heads := exampleHead
  ffnDim := 1
  WO := fun row col => if row.val = col.val then 1 else 0
  W1 := 0
  W2 := 0

private def model : Fin 1 → LayerWeights 2 := fun _ => exampleLayer

private def snapshot {n : Nat} (out : LayerCache exampleLayer n × (Fin 2 → ℚ)) :=
  (List.ofFn (fun h => List.ofFn (fun i => (List.ofFn (out.1 h i).key, List.ofFn (out.1 h i).value))),
    List.ofFn out.2)

private def noHistory : LayerCache exampleLayer 0 := fun _ => Fin.elim0

-- A NoPE plan with zero history still writes a current row to each head.
#guard
  let b := LayerBiases.zero (model 0)
  let x : Fin 2 → ℚ := ![1/2,-1/2]
  let expected := rationalLayer model (fun _ => 1) 0 b 16 false 1 0 2 4 noHistory x
  (runLayer model (fun _ => 1) 0 b 16 false 1 0 2 4 noHistory (fun _ => Fin.elim0) x).map snapshot =
    some (snapshot expected)

private def mixedBirth (h : Fin 2) (i : Fin 2) : Nat := h.val + i.val + 1
private def mixedPast : LayerCache exampleLayer 2 :=
  fun h _ => ⟨fun _ => 0, fun _ => if h.val = 0 then 1/2 else -1/4⟩

-- A PE plan reads the same number of records in both heads, with birth
-- precisions [1,2] and [2,3]. The full cache and every hidden slot agree.
#guard
  let b := LayerBiases.zero (model 0)
  let x : Fin 2 → ℚ := ![-1/2,1/2]
  let expected := rationalLayer model (fun _ => 1) 0 b 16 true 1 0 2 4 mixedPast x
  (runLayer model (fun _ => 1) 0 b 16 true 1 0 2 4 mixedPast mixedBirth x).map snapshot =
    some (snapshot expected)

#guard (collectHeads (α := fun _ : Fin 2 => Nat) (fun h => if h.val = 0 then some 1 else none)).isNone

end Checks

#print axioms runLayer_eq_rationalLayer
#print axioms runLayer_hidden_error

end CoconutDecember.PEJ3KVLayer
