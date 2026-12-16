import PEJ5KVOnline

/-! The error bound at which a KV record is written stays attached to
that same record in each later snapshot of the online execution. -/

namespace CoconutDecember.PEJ5KVSavedError

open I4 I10 J3 J5 PEJ5KVRow PEJ5KVOnline

variable {d L : Nat} (net : Fin L → LayerWeights d) (radii : Nat → Fin L → ℚ)
  (bias : (j : Fin L) → LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : Nat)
  (inputs : Nat → Input d)

private theorem step_of_run_succ {n : Nat} {out : State net (n+1)}
    (hrun : runOnline net radii bias eps pe a k0 len dmax inputs (n+1) = some out) :
    ∃ prev : State net n, runOnline net radii bias eps pe a k0 len dmax inputs n = some prev ∧
      step (radii n) bias eps pe a k0 len dmax prev (inputs n) = some out := by
  simp only [runOnline] at hrun
  cases hprev : runOnline net radii bias eps pe a k0 len dmax inputs n with
  | none => simp [hprev, bind, Option.bind_none] at hrun
  | some prev =>
    simp only [hprev, bind, Option.bind_some] at hrun
    exact ⟨prev, rfl, hrun⟩

private theorem run_prefix_exists {s t : Nat} (hst : s ≤ t) {out : State net t}
    (hrun : runOnline net radii bias eps pe a k0 len dmax inputs t = some out) :
    ∃ earlier : State net s, runOnline net radii bias eps pe a k0 len dmax inputs s = some earlier := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨out, hrun⟩
  | succ t hst ih =>
    obtain ⟨prev, hprev, _⟩ := step_of_run_succ net radii bias eps pe a k0 len dmax inputs hrun
    exact ih hprev

/-- Every already present record and its birth precision agree in two
successful prefixes of the same execution, however many rows separate them. -/
theorem runOnline_cache_persists {s t : Nat} (hst : s ≤ t)
    {earlier : State net s} {later : State net t}
    (hearly : runOnline net radii bias eps pe a k0 len dmax inputs s = some earlier)
    (hlate : runOnline net radii bias eps pe a k0 len dmax inputs t = some later)
    (j : Fin L) (h : Fin (net j).headCount) (i : Fin s) :
    later.cache j h (i.castLE hst) = earlier.cache j h i ∧
      later.birth j h (i.castLE hst) = earlier.birth j h i := by
  induction t, hst using Nat.le_induction with
  | base =>
    have heq : earlier = later := Option.some.inj (hearly.symm.trans hlate)
    subst later
    exact ⟨rfl, rfl⟩
  | succ t hst ih =>
    obtain ⟨prev, hprev, hstep⟩ := step_of_run_succ net radii bias eps pe a k0 len dmax inputs hlate
    have hgrid := runOnline_onGrid net radii bias eps pe a k0 len dmax inputs t hprev
    have hkeep := (step_cache_spec (radii t) bias eps pe a k0 len dmax hgrid hstep).1 j h
      (i.castLE hst)
    have hprior := ih hprev
    exact ⟨hkeep.1.trans hprior.1, hkeep.2.trans hprior.2⟩

/-- A saved position has an actual prefix just before it and a prepared
input taken from that prefix. The successful later snapshot supplies both. -/
theorem runOnline_birth_input_exists {b t : Nat} (hbt : b < t) {later : State net t}
    (hlate : runOnline net radii bias eps pe a k0 len dmax inputs t = some later) :
    ∃ (before : State net b) (x : Fin d → ℚ),
      runOnline net radii bias eps pe a k0 len dmax inputs b = some before ∧
        (inputs b).prepare before.hidden = some x := by
  obtain ⟨born, hborn⟩ := run_prefix_exists net radii bias eps pe a k0 len dmax inputs hbt hlate
  obtain ⟨before, hbefore, hstep⟩ :=
    step_of_run_succ net radii bias eps pe a k0 len dmax inputs hborn
  unfold step at hstep
  cases hx : (inputs b).prepare before.hidden with
  | none => simp [hx, bind, Option.bind_none] at hstep
  | some x => exact ⟨before, x, hbefore, hx⟩

/-- Compare against the exact update started with the prepared birth input
and that position's actual frozen cache. Only this position needs the
radius and shape bounds of the single-row error theorem. -/
theorem runOnline_savedKV_error [NeZero d] {b t : Nat} (hbt : b < t)
    {before : State net b} {later : State net t} {x : Fin d → ℚ}
    (hbefore : runOnline net radii bias eps pe a k0 len dmax inputs b = some before)
    (hlate : runOnline net radii bias eps pe a k0 len dmax inputs t = some later)
    (hinput : (inputs b).prepare before.hidden = some x)
    (heps : 0 < eps) (hR : ∀ j, 0 ≤ radii b j) (hmax : d ≤ dmax)
    (hds : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ dmax)
    (hx : ∀ j : Fin L,
      ‖realVector (referencePrefix net (radii b) bias eps pe a k0 len dmax before.cache
        x j.val j.isLt.le).hidden‖ ≤ (radii b j : ℝ))
    (hy : ∀ j : Fin L,
      ‖exactPrefix net bias eps before.cache (realVector x) j.val j.isLt.le‖ ≤ (radii b j : ℝ))
    (hK : ∀ j h i,
      ‖realVector (before.cache j h i).key‖ ≤ ((((net j).heads h).bounds (radii b j)).K : ℝ))
    (hV : ∀ j h i,
      ‖realVector (before.cache j h i).value‖ ≤ ((((net j).heads h).bounds (radii b j)).V : ℝ))
    (j : Fin L) (h : Fin (net j).headCount) :
    let slot : Fin t := ⟨b, hbt⟩
    let η : ℝ := if pe then (rowUnit (rowPrecision a k0 len (b+1)) : ℝ)/2
      else (rowUnit (rowPrecision a k0 len (b+1)) : ℝ)
    let W := (net j).heads h
    let y := WithLp.ofLp (exactPrefix net bias eps before.cache (realVector x) j.val j.isLt.le)
    let saved := later.cache j h slot
    later.birth j h slot = currentBirth (net := net) (radii b) eps pe a k0 len dmax b j ∧
      dist (realVector saved.key) (affineProjection W.WK W.bK y) ≤ η ∧
      dist (realVector saved.value) (affineProjection W.WV W.bV y) ≤ η := by
  obtain ⟨born, hborn⟩ := run_prefix_exists net radii bias eps pe a k0 len dmax inputs hbt hlate
  obtain ⟨prev, hprev, hstep⟩ := step_of_run_succ net radii bias eps pe a k0 len dmax inputs hborn
  have heq : prev = before := Option.some.inj (hprev.symm.trans hbefore)
  subst prev
  have hgrid := runOnline_onGrid net radii bias eps pe a k0 len dmax inputs b hbefore
  have hbirth := (step_cache_spec (radii b) bias eps pe a k0 len dmax hgrid hstep).2.1 j h
  have hkeep := runOnline_cache_persists net radii bias eps pe a k0 len dmax inputs hbt hborn hlate
    j h (Fin.last b)
  unfold step at hstep
  simp only [hinput, bind, Option.bind_some] at hstep
  cases hrow : runRow net (radii b) bias eps pe a k0 len dmax before.cache before.birth x with
  | none => simp [hrow, Option.bind_none] at hstep
  | some out =>
    simp only [hrow, Option.bind_some, pure, Option.some.injEq] at hstep
    have hcache : born.cache j h (Fin.last b) = out.cache j h (Fin.last b) := by
      rw [← hstep]
      rfl
    have herror := (runRow_record_error net (radii b) bias eps pe a k0 len dmax before.cache
      before.birth x hgrid heps hR hmax hds hkmax hvmax hx hy hK hV hrow).2 j h
    have hrecord : later.cache j h ⟨b, hbt⟩ = out.cache j h (Fin.last b) :=
      hkeep.1.trans hcache
    dsimp only
    refine ⟨hkeep.2.trans hbirth, ?_⟩
    rw [hrecord]
    exact herror

section Checks

private def testNet (j : Fin 2) : LayerWeights 1 where
  headCount := 1
  heads _ :=
    ⟨1, 1, 0, fun _ _ => if j.val = 0 then 1 else 0, fun _ _ => if j.val = 0 then -1 else 0, 0,
      fun _ => if j.val = 0 then 0 else 1/3, fun _ => if j.val = 0 then 0 else 2/3⟩
  ffnDim := 0
  WO := 0
  W1 := 0
  W2 := 0

private def testRaw : Nat → ℚ
  | 0 => 1/3
  | 1 => -1/3
  | _ + 2 => 2/3

private def testHeadIndex (j : Fin 2) : Fin (testNet j).headCount :=
  ⟨0, by change 0 < 1; decide⟩

private def testCoord : Fin 1 := 0

-- Count from the empty cache, keeping the first two records through the
-- newest write. All three rows actually round on different grids.
#guard
  match runOnline testNet (fun _ _ => 1) (fun j => LayerBiases.zero (testNet j))
      16 true 1 1 1 1 (fun i => .raw (fun _ => testRaw i)) 3 with
  | none => false
  | some out =>
    let records := List.ofFn fun j : Fin 2 => List.ofFn fun i : Fin 3 =>
      let record := out.cache j (testHeadIndex j) i
      (out.birth j (testHeadIndex j) i, record.key testCoord, record.value testCoord)
    let errors := List.ofFn fun j : Fin 2 => List.ofFn fun i : Fin 3 =>
      let record := out.cache j (testHeadIndex j) i
      let k := if j.val = 0 then testRaw i.val else 1/3
      let v := if j.val = 0 then -testRaw i.val else 2/3
      let budget := rowUnit (rowPrecision 1 1 1 (i.val+1)) / 2
      decide (|record.key testCoord - k| ≤ budget ∧ |record.value testCoord - v| ≤ budget)
    records == ([[(9, 85/256, -171/512), (10, -171/512, 341/1024), (11, 1365/2048, -683/1024)],
      [(9, 85/256, 341/512), (10, 341/1024, 341/512), (11, 341/1024, 1365/2048)]]) &&
      errors == [[true, true, true], [true, true, true]]

end Checks

#print axioms runOnline_cache_persists
#print axioms runOnline_birth_input_exists
#print axioms runOnline_savedKV_error

end CoconutDecember.PEJ5KVSavedError

