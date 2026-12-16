import PEJ5KVRow

/-! Online execution of J.5, with the position input prepared at the
boundary described in §2.1 and J.6. -/

namespace CoconutDecember.PEJ5KVOnline

open I4 I10 J5 PEJ5KVRow

/-- A prompt input already includes its position term. A feedback input
supplies the signed position term for this position, shared by all coordinates. -/
inductive Input (d : Nat) where
  | raw (prepared : Fin d → ℚ)
  | feedback (offset : ℚ)

def Input.prepare {d : Nat} (input : Input d) (last : Option (Fin d → ℚ)) :
    Option (Fin d → ℚ) :=
  match input with
  | .raw x => some x
  | .feedback offset => last.map (fun hidden i => hidden i + offset)

/-- Saved records and their birth precisions, indexed by their original
position. The hidden is empty before the first row. -/
structure State {d L : Nat} (net : Fin L → LayerWeights d) (n : Nat) where
  cache : RowCache net n
  birth : Births net n
  hidden : Option (Fin d → ℚ)

def empty {d L : Nat} (net : Fin L → LayerWeights d) : State net 0 where
  cache _ _ i := Fin.elim0 i
  birth _ _ i := Fin.elim0 i
  hidden := none

def OnBirthGrid {d L n : Nat} {net : Fin L → LayerWeights d} (state : State net n) : Prop :=
  ∀ j h i, PEJ3ScoreBits.OnKVGrid (state.birth j h i) (state.cache j h i)

section Execution

variable {d L n : Nat} {net : Fin L → LayerWeights d}
  (R : Fin L → ℚ) (bias : (j : Fin L) → LayerBiases (net j))
  (eps : ℚ) (pe : Bool) (a k0 len dmax : Nat)

/-- The birth grid at position `n+1`, using the same plan as the actual row. -/
def currentBirth (n : Nat) (j : Fin L) : Nat :=
  (headWritePlan pe (rowPrecision a k0 len (n+1)) dmax
    (modelEvalConstant net eps R) (modelFactors net eps R) j).1

private def save (prev : State net n) (out : Prefix net n L le_rfl) : State net (n+1) where
  cache j := out.cache j
  birth j h := PEJ3BornWords.writeBirths (currentBirth (net := net) R eps pe a k0 len dmax n j)
    (prev.birth j h)
  hidden := some out.hidden

/-- Use the sole row execution's entire output for the next position. -/
def step (prev : State net n) (input : Input d) : Option (State net (n+1)) := do
  let x ← input.prepare prev.hidden
  let out ← runRow net R bias eps pe a k0 len dmax prev.cache prev.birth x
  return save R eps pe a k0 len dmax prev out

/-- Reference step using layer-by-layer rational evaluation at this position. -/
def referenceStep (prev : State net n) (input : Input d) : Option (State net (n+1)) := do
  let x ← input.prepare prev.hidden
  let out := referencePrefix net R bias eps pe a k0 len dmax prev.cache x L le_rfl
  return save R eps pe a k0 len dmax prev out

theorem step_eq_reference (prev : State net n) (input : Input d) (hold : OnBirthGrid prev) :
    step R bias eps pe a k0 len dmax prev input =
      referenceStep R bias eps pe a k0 len dmax prev input := by
  unfold step referenceStep
  cases input.prepare prev.hidden with
  | none => rfl
  | some x =>
    simp only [bind, Option.bind_some,
      runRow_eq_reference net R bias eps pe a k0 len dmax prev.cache prev.birth x hold]

/-- Freeze every old record and its grid. The new records use this position's
own write plan, and the entire resulting cache satisfies the next row's grid invariant. -/
theorem step_cache_spec {prev : State net n} {next : State net (n+1)} {input : Input d}
    (hold : OnBirthGrid prev) (hrun : step R bias eps pe a k0 len dmax prev input = some next) :
    (∀ j h (i : Fin n),
      next.cache j h i.castSucc = prev.cache j h i ∧ next.birth j h i.castSucc = prev.birth j h i) ∧
    (∀ j h, next.birth j h (Fin.last n) = currentBirth (net := net) R eps pe a k0 len dmax n j) ∧
    OnBirthGrid next := by
  rw [step_eq_reference R bias eps pe a k0 len dmax prev input hold] at hrun
  unfold referenceStep at hrun
  cases hx : input.prepare prev.hidden with
  | none => simp [hx, bind, Option.bind_none] at hrun
  | some x =>
    simp only [hx, bind, Option.bind_some, pure, Option.some.injEq] at hrun
    subst next
    have hrow := runRow_eq_reference net R bias eps pe a k0 len dmax prev.cache prev.birth x hold
    have hgrid := runRow_cache_grid net R bias eps pe a k0 len dmax prev.cache prev.birth x hold hrow
    refine ⟨fun j h i => ⟨(hgrid j h).1 i, ?_⟩, ?_, fun j h i => (hgrid j h).2 i⟩
    · exact PEJ3BornWords.writeBirths_old _ _ _
    · intro j h
      exact PEJ3BornWords.writeBirths_current _ _

end Execution

section Online

variable {d L : Nat} (net : Fin L → LayerWeights d) (radii : Nat → Fin L → ℚ)
  (bias : (j : Fin L) → LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : Nat)
  (inputs : Nat → Input d)

/-- Run a prefix of the stream. `inputs 0` is the first position; the
row plan inside `step` uses one-based paper positions. -/
def runOnline : (n : Nat) → Option (State net n)
  | 0 => some (empty net)
  | n+1 => do
    let prev ← runOnline n
    step (radii n) bias eps pe a k0 len dmax prev (inputs n)

def referenceOnline : (n : Nat) → Option (State net n)
  | 0 => some (empty net)
  | n+1 => do
    let prev ← referenceOnline n
    referenceStep (radii n) bias eps pe a k0 len dmax prev (inputs n)

theorem runOnline_onGrid (n : Nat) {out : State net n}
    (hrun : runOnline net radii bias eps pe a k0 len dmax inputs n = some out) :
    OnBirthGrid out := by
  induction n with
  | zero =>
    have hout : empty net = out := Option.some.inj hrun
    subst out
    exact fun _ _ i => Fin.elim0 i
  | succ n ih =>
    simp only [runOnline] at hrun
    cases hprev : runOnline net radii bias eps pe a k0 len dmax inputs n with
    | none => simp [hprev, bind, Option.bind_none] at hrun
    | some prev =>
      simp only [hprev, bind, Option.bind_some] at hrun
      exact (step_cache_spec (radii n) bias eps pe a k0 len dmax (ih hprev) hrun).2.2

/-- The reference and actual executions return the same full cache,
birth grids, and stored hidden for every prefix. -/
theorem runOnline_eq_reference (n : Nat) :
    runOnline net radii bias eps pe a k0 len dmax inputs n =
      referenceOnline net radii bias eps pe a k0 len dmax inputs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runOnline, referenceOnline, ← ih]
    cases hprev : runOnline net radii bias eps pe a k0 len dmax inputs n with
    | none => rfl
    | some prev =>
      exact step_eq_reference (radii n) bias eps pe a k0 len dmax prev (inputs n)
        (runOnline_onGrid net radii bias eps pe a k0 len dmax inputs n hprev)

/-- A stream that starts with an already prepared raw row produces a
stored hidden at every nonempty prefix, including feedback positions. -/
theorem runOnline_has_hidden {x : Fin d → ℚ} (hfirst : inputs 0 = .raw x) (n : Nat) :
    ∃ (out : State net (n+1)) (hidden : Fin d → ℚ),
      runOnline net radii bias eps pe a k0 len dmax inputs (n+1) = some out ∧
        out.hidden = some hidden := by
  induction n with
  | zero =>
    simp only [runOnline, bind, Option.bind_some, hfirst]
    rw [step_eq_reference _ _ _ _ _ _ _ _ _ _ (fun _ _ i => Fin.elim0 i)]
    exact ⟨_, _, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨prev, hidden, hprev, hhidden⟩ := ih
    change ∃ out hidden, (runOnline net radii bias eps pe a k0 len dmax inputs (n+1)).bind
      (fun state => step (radii (n+1)) bias eps pe a k0 len dmax state (inputs (n+1))) =
        some out ∧ out.hidden = some hidden
    rw [hprev, Option.bind_some, step_eq_reference _ _ _ _ _ _ _ _ _ _
      (runOnline_onGrid net radii bias eps pe a k0 len dmax inputs _ hprev)]
    unfold referenceStep
    cases hinput : inputs (n+1) with
    | raw y => exact ⟨_, _, rfl, rfl⟩
    | feedback offset =>
      simp only [hhidden, Input.prepare, Option.map_some, bind, Option.bind_some]
      exact ⟨_, _, rfl, rfl⟩

end Online

section Checks

private def testHead {m : Nat} (wide : Bool) (h : Fin m) : HeadWeights 2 :=
  let width := if wide then 2 else 1
  ⟨4, width, 0, fun _ i => if i.val = h.val then 1/4 else 0,
    fun l i => if (h.val + l.val) % 2 = i.val then 1/2 else 0, 0, 0, 0⟩

private def testNet (j : Fin 2) : LayerWeights 2 where
  headCount := if j.val = 0 then 1 else 2
  heads h := testHead (j.val == 0) h
  ffnDim := 1
  WO := fun r c => if r.val = c.val then 1/2 else 0
  W1 := 0
  W2 := 0

private def testR (_ : Nat) (_ : Fin 2) : ℚ := 1
private def testBias (j : Fin 2) := LayerBiases.zero (testNet j)
private def testH : Fin (testNet 0).headCount := ⟨0, by decide⟩
private def testRaw : Fin 2 → ℚ := ![1/2, -1/2]
private def testInputs : Nat → Input 2
  | 0 => .raw testRaw
  | _ + 1 => .feedback (-1/4)

private def testRun (inputs : Nat → Input 2) (n : Nat) :=
  runOnline testNet testR testBias 16 true 1 1 1 4 inputs n

private def cacheSnapshot {n : Nat} (cache : RowCache testNet n) :=
  List.ofFn fun j => List.ofFn fun h => List.ofFn fun i =>
    (List.ofFn (cache j h i).key, List.ofFn (cache j h i).value)

-- Different positions use different birth grids. Keep both layers' old
-- records and use both coordinates of the first stored output for feedback.
#guard
  match testRun testInputs 1, testRun testInputs 2 with
  | some first, some second =>
    match first.hidden with
    | none => false
    | some hidden =>
      let past : RowCache testNet 1 := fun j h i => second.cache j h i.castSucc
      let head := (testNet 0).heads testH
      let x := fun i => hidden i - 1/4
      let born :=
        writeCache (second.birth 0 testH (Fin.last 1)) (first.cache 0 testH) (projectKV head x)
      cacheSnapshot past == cacheSnapshot first.cache &&
        (List.ofFn fun j => List.ofFn fun h =>
          second.birth j h 0 == first.birth j h 0 &&
          first.birth j h 0 != second.birth j h (Fin.last 1)) == [[true], [true, true]] &&
        List.ofFn (second.cache 0 testH (Fin.last 1)).value == List.ofFn (born (Fin.last 1)).value
  | _, _ => false

-- The first raw row has no older KV. Its attention readout still includes
-- its own projected value, with both signs exactly represented.
#guard
  let R := testR 0
  let head := (testNet 0).heads testH
  let plan := headWritePlan true (rowPrecision 1 1 1 1) 4
    (modelEvalConstant testNet 16 R) (modelFactors testNet 16 R) 0
  (PEJ3KVAttention.headStep plan.1 plan.2 (head.bounds (R 0)).V
    (projectQuery head testRaw) ((empty testNet).cache 0 testH)
    (projectKV head testRaw) ((empty testNet).birth 0 testH)).map
    (fun (_, out) => List.ofFn out.readout) == some [1/4, -1/4]

#guard (testRun (fun _ => .feedback 0) 1).isNone

end Checks

#print axioms step_eq_reference
#print axioms step_cache_spec
#print axioms runOnline_onGrid
#print axioms runOnline_eq_reference
#print axioms runOnline_has_hidden

end CoconutDecember.PEJ5KVOnline

