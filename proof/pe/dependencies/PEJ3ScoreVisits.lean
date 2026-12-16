import PEJ3ScoreInput

/-! Materialize the inclusive row scores once and then scan the stored
list for the maximum and signed differences. The counters measure
source-level generator calls, comparisons and subtractions. A bit-time
bound also needs the costs of computing an emitted value, forming the
indices, and operating on its signed words. -/
namespace CoconutDecember.PEJ3ScoreVisits

open I10 PEJ3ScoreInput PEJ3BornWords

/-- Emit one score per index, in the order of the given list. -/
def emit {n : ℕ} (A : Fin n → ℤ) : List (Fin n) → List ℤ × ℕ
  | [] => ([], 0)
  | j :: js =>
    let value := A j
    let rest := emit A js
    (value :: rest.1, rest.2 + 1)

theorem emit_spec {n : ℕ} (A : Fin n → ℤ) (js : List (Fin n)) :
    emit A js = (js.map A, js.length) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [emit, ih, List.map_cons, List.length_cons]

/-- One integer comparison at each remaining cell, starting from an
already emitted anchor. -/
def compareValues : ℤ → List ℤ → ℤ × ℕ
  | best, [] => (best, 0)
  | best, x :: xs =>
    let next := if best ≤ x then x else best
    let rest := compareValues next xs
    (rest.1, rest.2 + 1)

theorem compareValues_eq_scanMax {n : ℕ} (A : Fin n → ℤ) (best : ℤ) (js : List (Fin n)) :
    compareValues best (js.map A) = PEJ3IntegerShift.scanMax A best js := by
  induction js generalizing best with
  | nil => rfl
  | cons j js ih =>
      simp only [List.map_cons, compareValues, PEJ3IntegerShift.scanMax, max_def, ih]

/-- Emit a signed difference for each stored score. -/
def subtractAll (best : ℤ) : List ℤ → List ℤ × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let shifted := x - best
    let rest := subtractAll best xs
    (shifted :: rest.1, rest.2 + 1)

theorem subtractAll_spec (best : ℤ) (xs : List ℤ) :
    subtractAll best xs = (xs.map (fun x => x-best), xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [subtractAll, ih, List.map_cons, List.length_cons]

structure Result where
  raw : List ℤ
  best : ℤ
  shifted : List ℤ
  emissions : ℕ
  comparisons : ℕ
  subtractions : ℕ

/-- The generator is applied only during materialization. The other two
passes consume that materialized list. -/
def materialize {n : ℕ} (A : Fin (n+1) → ℤ) : Result :=
  let anchor := A 0
  let emitted := emit (fun j : Fin n => A j.succ) (List.finRange n)
  let raw := anchor :: emitted.1
  let maximum := compareValues anchor emitted.1
  let shifted := subtractAll maximum.1 raw
  ⟨raw, maximum.1, shifted.1, emitted.2 + 1, maximum.2, shifted.2⟩

/-- All three output fields match the established score ordering and
inclusive maximum/subtraction operation. -/
theorem materialize_fields {n : ℕ} (A : Fin (n+1) → ℤ) :
    let out := materialize A
    out.raw = List.ofFn A ∧ out.best = PEJ3IntegerShift.maxScore A ∧
      out.shifted = List.ofFn (PEJ3IntegerShift.shift A) := by
  have hraw : A 0 :: (List.finRange n).map (fun j => A j.succ) = List.ofFn A := by
    rw [List.ofFn_succ, List.finRange, List.map_ofFn]
    rfl
  simp only [materialize, emit_spec, compareValues_eq_scanMax, subtractAll_spec]
  refine ⟨hraw, rfl, ?_⟩
  rw [hraw, List.map_ofFn]
  rfl

/-- Charge each inclusive source for one generated raw score and one
signed subtraction. The anchor requires no comparison against itself. -/
theorem materialize_counts {n : ℕ} (A : Fin (n+1) → ℤ) :
    let out := materialize A
    out.emissions = n+1 ∧ out.comparisons = n ∧ out.subtractions = n+1 := by
  have hmax := PEJ3IntegerShift.maximum_count A
  simp only [materialize, emit_spec, compareValues_eq_scanMax, subtractAll_spec,
    List.length_cons, List.length_map, List.length_finRange]
  exact ⟨trivial, hmax, trivial⟩

/-- Emit the raw scores and maintain the inclusive maximum in the same
traversal. Only the list of signed differences needs a later traversal. -/
def emitMax {n : ℕ} (A : Fin n → ℤ) : ℤ → List (Fin n) → List ℤ × (ℤ × ℕ)
  | best, [] => ([], best, 0)
  | best, j :: js =>
    let value := A j
    let next := if best ≤ value then value else best
    let rest := emitMax A next js
    (value :: rest.1, rest.2.1, rest.2.2 + 1)

private theorem emitMax_eq {n : ℕ} (A : Fin n → ℤ) (best : ℤ) (js : List (Fin n)) :
    emitMax A best js = ((emit A js).1, compareValues best (emit A js).1) := by
  induction js generalizing best with
  | nil => rfl
  | cons j js ih => simp only [emitMax, emit, compareValues, ih]

private theorem compare_emitted_count {n : ℕ} (A : Fin n → ℤ) (best : ℤ) (js : List (Fin n)) :
    (compareValues best (emit A js).1).2 = (emit A js).2 := by
  rw [emit_spec, compareValues_eq_scanMax, PEJ3IntegerShift.scanMax_count]

def materializeTwoPass {n : ℕ} (A : Fin (n+1) → ℤ) : Result :=
  let anchor := A 0
  let emitted := emitMax (fun j : Fin n => A j.succ) anchor (List.finRange n)
  let raw := anchor :: emitted.1
  let shifted := subtractAll emitted.2.1 raw
  ⟨raw, emitted.2.1, shifted.1, emitted.2.2 + 1, emitted.2.2, shifted.2⟩

/-- Both implementations return the same lists, maximum and counts. -/
theorem materializeTwoPass_eq {n : ℕ} (A : Fin (n+1) → ℤ) :
    materializeTwoPass A = materialize A := by
  simp only [materializeTwoPass, materialize, emitMax_eq, compare_emitted_count]

/-- The query numerators and common birth grid are prepared once and
captured by the actual PE13 raw-score generator. -/
private def rawGenerator {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) : Fin (n+1) → ℤ :=
  let S := commonGrid birth
  let u := Vector.ofFn (PEJ3QueryGrid.numerator q)
  fun j => scale.num * alignedDot (fun l => u[l.val]) (keyNum birth stored j) S (birth j)

def fromKV {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) : Result :=
  materialize (rawGenerator q scale stored birth)

def fromKVTwoPass {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) : Result :=
  materializeTwoPass (rawGenerator q scale stored birth)

theorem fromKVTwoPass_eq {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) :
    fromKVTwoPass q scale stored birth = fromKV q scale stored birth :=
  materializeTwoPass_eq (rawGenerator q scale stored birth)

theorem fromKV_eq {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) :
    fromKV q scale stored birth = materialize (scoreGrid q scale stored birth).raw := by
  unfold fromKV
  apply congrArg materialize
  funext j
  simp only [rawGenerator, scoreGrid, Vector.getElem_ofFn]

theorem fromKV_fields {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) :
    let grid := scoreGrid q scale stored birth
    let out := fromKV q scale stored birth
    out.raw = List.ofFn grid.raw ∧ out.best = PEJ3IntegerShift.maxScore grid.raw ∧
      out.shifted = List.ofFn grid.shifted := by
  dsimp only
  rw [fromKV_eq]
  exact materialize_fields (scoreGrid q scale stored birth).raw

theorem fromKV_counts {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) :
    let out := fromKV q scale stored birth
    out.emissions = n+1 ∧ out.comparisons = n ∧ out.subtractions = n+1 := by
  dsimp only
  rw [fromKV_eq]
  exact materialize_counts (scoreGrid q scale stored birth).raw

private def tied := materialize (![(-7 : ℤ), -3, -11, -3] : Fin 4 → ℤ)
#guard tied.raw = [-7, -3, -11, -3] && tied.best = -3 && tied.shifted = [-4, 0, -8, 0]
#guard tied.emissions = 4 && tied.comparisons = 3 && tied.subtractions = 4

private def sampleCache : Fin 3 → KV 1 1 :=
  fun j => ⟨fun _ => if j = 0 then -1/2 else -1/4, fun _ => 0⟩

private def sampleRow := fromKVTwoPass (fun _ : Fin 1 => (1/2 : ℚ)) (3/4)
  sampleCache ![1,2,2]

#guard sampleRow.raw = [-6, -3, -3] && sampleRow.shifted = [-3, 0, 0] &&
  sampleRow.emissions = 3 && sampleRow.comparisons = 2 && sampleRow.subtractions = 3

#print axioms emit_spec
#print axioms compareValues_eq_scanMax
#print axioms subtractAll_spec
#print axioms materialize_fields
#print axioms materialize_counts
#print axioms materializeTwoPass_eq
#print axioms fromKVTwoPass_eq
#print axioms fromKV_eq
#print axioms fromKV_fields
#print axioms fromKV_counts

end CoconutDecember.PEJ3ScoreVisits
