import PEJ3QueryGrid
import PEJ3BornWords
import PEJ3IntegerShift

/-! Form the exact common-denominator inputs of the J.3 weight generator
from the rational query, the single rational scale, and the inclusive KV.
Birth-grid lifting is temporary and does not alter any stored record. -/
namespace CoconutDecember.PEJ3ScoreInput

open scoped BigOperators
open I10 J3 PEJ3ScoreBits PEJ3BornWords

def commonGrid {N : ℕ} (birth : Fin N → ℕ) : ℕ := Finset.univ.sup birth

theorem birth_le_common {N : ℕ} (birth : Fin N → ℕ) (j : Fin N) :
    birth j ≤ commonGrid birth := Finset.le_sup (Finset.mem_univ j)

theorem common_le_of_birth_le {N S : ℕ} (birth : Fin N → ℕ)
    (h : ∀ j, birth j ≤ S) : commonGrid birth ≤ S :=
  Finset.sup_le (fun j _ => h j)

/-- Dot product numerator on the original key grid, lifted once after
summing. This multiplies every term by the same exact dyadic factor. -/
def alignedDot {k : ℕ} (u key : Fin k → ℤ) (S s : ℕ) : ℤ :=
  liftKey S s (∑ l, u l * key l)

theorem alignedDot_div {N k d : ℕ} (q : Fin k → ℚ) (stored : Fin N → KV k d)
    (birth : Fin N → ℕ) (hgrid : ∀ j, OnKVGrid (birth j) (stored j))
    (S : ℕ) (hS : ∀ j, birth j ≤ S) (j : Fin N) :
    (alignedDot (PEJ3QueryGrid.numerator q) (keyNum birth stored j) S (birth j) : ℚ) /
      ((PEJ3QueryGrid.denominator q : ℚ) * (2 : ℚ)^S) =
      rationalDot q (stored j).key := by
  rw [alignedDot, mul_comm, ← div_div, liftKey_eq _ _ _ (hS j), div_div, mul_comm]
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div, rationalDot]
  apply Finset.sum_congr rfl
  intro l _
  rw [← div_mul_div_comm, PEJ3QueryGrid.numerator_div, keyNum_spec birth stored hgrid j l]

structure ScoreGrid (n : ℕ) where
  commonBirth : ℕ
  denominator : ℕ
  raw : Fin (n+1) → ℤ
  shifted : Fin (n+1) → ℤ

/-- The unreduced common denominator includes the exact query and scale
denominators, and the largest visible birth grid. -/
def scoreGrid {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) : ScoreGrid n :=
  let S := commonGrid birth
  let Q := PEJ3QueryGrid.denominator q
  let D := scale.den * (Q * 2^S)
  let u := Vector.ofFn (PEJ3QueryGrid.numerator q)
  let rawValues := Vector.ofFn fun j =>
    scale.num * alignedDot (fun l => u[l.val]) (keyNum birth stored j) S (birth j)
  let raw := fun (j : Fin (n+1)) => rawValues[j.val]
  ⟨S, D, raw, PEJ3IntegerShift.shift raw⟩

theorem scoreGrid_den_pos {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) :
    0 < (scoreGrid q scale stored birth).denominator :=
  Nat.mul_pos scale.den_pos (Nat.mul_pos (PEJ3QueryGrid.denominator_pos q) (by positivity))

theorem scoreGrid_raw_div {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, OnKVGrid (birth j) (stored j)) (j : Fin (n+1)) :
    let grid := scoreGrid q scale stored birth
    (grid.raw j : ℚ)/(grid.denominator : ℚ) = scale * rationalDot q (stored j).key := by
  simp only [scoreGrid, Vector.getElem_ofFn]
  push_cast
  rw [← div_mul_div_comm, Rat.num_div_den, alignedDot_div q stored birth hgrid _
    (birth_le_common birth) j]

theorem scoreGrid_shifted_div {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, OnKVGrid (birth j) (stored j)) (j : Fin (n+1)) :
    let grid := scoreGrid q scale stored birth
    (grid.shifted j : ℚ)/(grid.denominator : ℚ) =
      shiftScores (fun i => scale * rationalDot q (stored i).key) j := by
  let grid := scoreGrid q scale stored birth
  change ((PEJ3IntegerShift.shift grid.raw j : ℤ) : ℚ)/(grid.denominator : ℚ) = _
  rw [PEJ3IntegerShift.shift_eq_shiftScores grid.raw grid.denominator
    (scoreGrid_den_pos q scale stored birth) j]
  have hrow : (fun i => (grid.raw i : ℚ)/(grid.denominator : ℚ)) =
      fun i => scale * rationalDot q (stored i).key :=
    funext (scoreGrid_raw_div q scale stored birth hgrid)
  rw [hrow]

/-- Every maximum, including a zero-value tie, supplies one full unit of
softmax mass. The common numerator of that unit enters the denominator. -/
theorem maximum_zero_value_adds_mass {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ)
    (j : Fin (n+1)) (lane : Fin d) (b M : ℕ) (rows : List PEJ3BitLift.FactorRow)
    (hmax : ∀ i, (scoreGrid q scale stored birth).raw i ≤ (scoreGrid q scale stored birth).raw j)
    (hzero : (stored j).value lane = 0) :
    let grid := scoreGrid q scale stored birth
    let weight := PEJ3WeightWords.word b (grid.shifted j) grid.denominator M
    let row := (valueWord grid.commonBirth birth stored lane j).withWeight weight
    PEJ3BitSubtract.value (PEJ3BitAccumulation.summed (row::rows)).mass =
        PEJ3TaylorBits.commonDen grid.denominator M +
          PEJ3BitSubtract.value (PEJ3BitAccumulation.summed rows).mass ∧
      (PEJ3BitAccumulation.summed (row::rows)).code = (PEJ3BitAccumulation.summed rows).code := by
  let grid := scoreGrid q scale stored birth
  let weight := PEJ3WeightWords.word b (grid.shifted j) grid.denominator M
  let row := (valueWord grid.commonBirth birth stored lane j).withWeight weight
  have hz : grid.shifted j = 0 :=
    (PEJ3IntegerShift.shift_eq_zero_iff_all_le grid.raw j).mpr hmax
  have hw : row.weightValue = PEJ3TaylorBits.commonDen grid.denominator M := by
    change PEJ3BitSubtract.value (PEJ3WeightWords.word b (grid.shifted j) grid.denominator M) = _
    rw [hz, PEJ3WeightWords.word_zero, PEJ3WeightEncode.encode_value]
  have hv : row.valueCode = 0 := by
    apply (PEJ3BitLift.FactorRow.valueCode_eq_zero_iff row).mpr
    change PEJ3BitSubtract.value (valueWord grid.commonBirth birth stored lane j).magnitude = 0
    simp [valueWord, wordOf, birthNum, hzero, PEJ3BitSubtract.value]
  have hh := PEJ3BitAccumulation.zero_value_preserves_numerator row rows hv
  simpa only [hw] using hh

theorem actualScale_pos (k : ℕ) (tol D₀ : ℚ) : 0 < headScale k tol D₀ := by
  obtain ⟨g, hg, _, he⟩ := PEJ3ScaleBits.headScale_rep k tol D₀
  rw [he]
  have h : 0 < (g : ℚ) := by exact_mod_cast hg
  exact div_pos (by positivity) h

private theorem zipWith_ofFn {α β γ : Type} (f : α → β → γ) {N : ℕ}
    (x : Fin N → α) (y : Fin N → β) :
    List.zipWith f (List.ofFn x) (List.ofFn y) = List.ofFn (fun i => f (x i) (y i)) := by
  induction N with
  | zero => simp
  | succ N ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

/-- Read on the cache already written under the original rule. The
generated list of weights is reused by every output coordinate. -/
def replayStored {n k d : ℕ} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) : Fin d → ℚ :=
  let grid := scoreGrid q scale stored birth
  let b := exponentialBits (n+1) τ V
  let weights := PEJ3WeightWords.weightList b grid.denominator (6*b+2) grid.shifted
  let gx := List.replicate (J5.vectorBits d τ) ()
  let sx := List.replicate grid.commonBirth ()
  fun lane => PEJ3BitAccumulation.readRows
    (PEJ3WeightWords.factorRows weights (valueWord grid.commonBirth birth stored lane)) gx sx

theorem replayStored_eq {n k d : ℕ} (τ V : ℚ) (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, OnKVGrid (birth j) (stored j)) :
    replayStored τ V q scale stored birth =
      rationalHead J2.rationalExp τ V (fun i => scale * rationalDot q (stored i).key)
        (fun i => (stored i).value) := by
  let grid := scoreGrid q scale stored birth
  let b := exponentialBits (n+1) τ V
  let M := 6*b+2
  let scores := fun j => scale * rationalDot q (stored j).key
  let weights := fun j => PEJ3WeightWords.word b (grid.shifted j) grid.denominator M
  let W := PEJ3TaylorBits.commonDen grid.denominator M
  let gx := List.replicate (J5.vectorBits d τ) ()
  let sx := List.replicate grid.commonBirth ()
  let factors := fun lane j => (valueWord grid.commonBirth birth stored lane j).withWeight (weights j)
  have hden : 0 < grid.denominator := scoreGrid_den_pos q scale stored birth
  have hw (j : Fin (n+1)) : expWeights (J2.rationalExp b) scores j =
      (PEJ3BitSubtract.value (weights j) : ℚ)/(W : ℚ) :=
    PEJ3WeightWords.word_weight b scores _ hden le_rfl j
      (scoreGrid_shifted_div q scale stored birth hgrid j).symm
  have hv (j : Fin (n+1)) (lane : Fin d) :
      (stored j).value lane = (factors lane j).valueAt sx.length := by
    simpa only [sx, List.length_replicate, factors, grid, scoreGrid, PEJ3WeightWords.ValueWord.valueAt,
      PEJ3WeightWords.ValueWord.withWeight, PEJ3BitLift.FactorRow.valueAt,
      PEJ3BitLift.FactorRow.valueCode] using
      valueWord_spec (commonGrid birth) birth stored hgrid (birth_le_common birth) lane j
  funext lane
  have hread := PEJ3BitAccumulation.readRows_matches_head τ V scores (fun j => (stored j).value)
    W (PEJ3TaylorBits.commonDen_pos hden M) weights factors gx sx hw (fun _ _ => rfl) hv
    (List.length_replicate ..) lane
  change PEJ3BitAccumulation.readRows
    (PEJ3WeightWords.factorRows (PEJ3WeightWords.weightList b grid.denominator M grid.shifted)
      (valueWord grid.commonBirth birth stored lane)) gx sx = _
  rw [PEJ3WeightWords.weightList_eq, PEJ3WeightWords.factorRows, zipWith_ofFn]
  exact hread

/-- Round and append the current row before forming the rational scale
and all integer score/value inputs. The appended grid is recorded once. -/
def replayHeadStep {n k d : ℕ} (bits : ℕ) (τ V : ℚ) (q : Fin k → ℚ)
    (past : Fin n → KV k d) (fresh : KV k d) (oldBirth : Fin n → ℕ) :
    (Fin (n+1) → KV k d) × (Fin d → ℚ) :=
  let stored := writeCache bits past fresh
  let scale := headScale k (scoreTolerance τ V) (dotBound q stored)
  (stored, replayStored τ V q scale stored (writeBirths bits oldBirth))

theorem replayHeadStep_eq {n k d : ℕ} (bits : ℕ) (τ V : ℚ) (q : Fin k → ℚ)
    (past : Fin n → KV k d) (fresh : KV k d) (oldBirth : Fin n → ℕ)
    (hold : ∀ j, OnKVGrid (oldBirth j) (past j)) :
    replayHeadStep bits τ V q past fresh oldBirth = certifiedHeadStep bits τ V q past fresh := by
  unfold replayHeadStep certifiedHeadStep certifiedHead headRationalScores
  dsimp only
  rw [replayStored_eq _ _ _ _ _ _ (writeCache_onGrid bits oldBirth past fresh hold)]

/-- Apply the generated-input read at the actual projected geometric head. -/
def replayFirstHead {p n L : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ) (y : Fin (p+p) → ℚ)
    (c : ℚ) (a len dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (layer : Fin L)
    (past : Fin n → KV p p) (oldBirth : Fin n → ℕ) :
    (Fin (n+1) → KV p p) × (Fin p → ℚ) :=
  let W := PEGeometricNumeric.weights hp r
  let x := PEGeometricNumeric.shifted y c
  let plan := headWritePlan true (J5.rowPrecision a 2 len (n+1)) dmax (C (n+1)) (M (n+1)) layer
  replayHeadStep plan.1 plan.2 (W.bounds R).V (projectQuery W x) past (projectKV W x) oldBirth

theorem replayFirstHead_eq {p n L : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ) (y : Fin (p+p) → ℚ)
    (c : ℚ) (a len dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (layer : Fin L)
    (past : Fin n → KV p p) (oldBirth : Fin n → ℕ)
    (hold : ∀ j, OnKVGrid (oldBirth j) (past j)) :
    replayFirstHead hp r R y c a len dmax C M layer past oldBirth =
      PEGeometricNumeric.firstHead hp r R y c a len dmax C M layer past := by
  unfold replayFirstHead PEGeometricNumeric.firstHead certifiedProjectedOnline
  dsimp only
  exact replayHeadStep_eq _ _ _ _ _ _ _ hold

#print axioms birth_le_common
#print axioms common_le_of_birth_le
#print axioms alignedDot_div
#print axioms scoreGrid_den_pos
#print axioms scoreGrid_raw_div
#print axioms scoreGrid_shifted_div
#print axioms maximum_zero_value_adds_mass
#print axioms actualScale_pos
#print axioms replayStored_eq
#print axioms replayHeadStep_eq
#print axioms replayFirstHead_eq

end CoconutDecember.PEJ3ScoreInput
