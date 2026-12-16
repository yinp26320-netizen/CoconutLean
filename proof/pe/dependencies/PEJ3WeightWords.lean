import PEJ3BitAccumulation
import PEJ3WeightEncode
import PEJ3WeightHornerMeter

/-! Generate the common-denominator numerator words consumed by the
Boolean accumulation replay. The input score numerators already
represent the maximum-shifted J.3 scores. -/
namespace CoconutDecember.PEJ3WeightWords

open I10 J2 J3 J5 PEJ3TaylorBits PEJ3BitSubtract PEJ3BitLift PEJ3BitAccumulation
open PEJ3WeightEncode
open scoped BigOperators

/-- Clamp a signed numerator into the closed integer interval [0,W]. -/
def clipNumerator (W : ℕ) (z : ℤ) : ℕ := min W z.toNat

theorem clipNumerator_le (W : ℕ) (z : ℤ) : clipNumerator W z ≤ W := min_le_left _ _

theorem clipNumerator_div (W : ℕ) (z : ℤ) (hW : 0 < W) :
    (clipNumerator W z : ℚ)/(W : ℚ) = max 0 (min 1 ((z : ℚ)/(W : ℚ))) := by
  have hWQ : 0 < (W : ℚ) := by exact_mod_cast hW
  have hclip : max 0 (min (W : ℚ) (z : ℚ))/(W : ℚ) =
      max 0 (min 1 ((z : ℚ)/(W : ℚ))) := by
    rw [← max_div_div_right hWQ.le, ← min_div_div_right hWQ.le, zero_div, div_self hWQ.ne']
  rw [← hclip]
  congr 1
  by_cases hz : 0 ≤ z
  · have hcast : (z.toNat : ℚ) = (z : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hz
    have hmin : 0 ≤ min (W : ℚ) (z : ℚ) :=
      le_min hWQ.le (by exact_mod_cast hz)
    simp [clipNumerator, Nat.cast_min, hcast, max_eq_right hmin]
  · have hz' : z ≤ 0 := le_of_lt (lt_of_not_ge hz)
    have hmin : min (W : ℚ) (z : ℚ) ≤ 0 := (min_le_right _ _).trans (by exact_mod_cast hz')
    simp [clipNumerator, Int.toNat_of_nonpos hz', max_eq_left hmin]

def selectNumerator (b : ℕ) (a : ℤ) (D W : ℕ) (taylorNumerator : Unit → ℤ) : ℕ :=
  if a = 0 then W
  else if a < -(b : ℤ)*(D : ℤ) then 0
  else clipNumerator W (taylorNumerator ())

def numeratorFromTable (b : ℕ) (a : ℤ) (D M W : ℕ) (coefficients : List ℤ) : ℕ :=
  selectNumerator b a D W (fun () =>
    (PEJ3WeightHornerMeter.fromTable a (M-(6*b+2)) coefficients).1)

def tableDenominator (coefficients : List ℤ) : ℕ :=
  (coefficients.getLast?.getD 0).toNat

theorem tableDenominator_eq (D M : ℕ) :
    tableDenominator (PEJ3WeightHornerMeter.table D M) = commonDen D M := by
  simp [tableDenominator, PEJ3WeightHornerMeter.table_last]

/-- Evaluate the Horner arm only after both integer branch tests. -/
def numerator (b : ℕ) (a : ℤ) (D M : ℕ) : ℕ :=
  let coefficients := PEJ3WeightHornerMeter.table D M
  numeratorFromTable b a D M (tableDenominator coefficients) coefficients

theorem selectNumerator_le (b : ℕ) (a : ℤ) (D W : ℕ) (t : Unit → ℤ) :
    selectNumerator b a D W t ≤ W := by
  unfold selectNumerator
  split
  · exact le_rfl
  split
  · exact Nat.zero_le _
  exact clipNumerator_le _ _

theorem numerator_le (b : ℕ) (a : ℤ) (D M : ℕ) :
    numerator b a D M ≤ commonDen D M := by
  unfold numerator numeratorFromTable
  dsimp only
  rw [tableDenominator_eq]
  exact selectNumerator_le ..

theorem selectNumerator_div (b : ℕ) (a : ℤ) {D M : ℕ} (hD : 0 < D)
    (t : Unit → ℤ) (ht : (t () : ℚ)/(commonDen D M : ℚ) =
      taylor (6*b+3) ((a : ℚ)/(D : ℚ))) :
    (selectNumerator b a D (commonDen D M) t : ℚ)/(commonDen D M : ℚ) =
      rationalExp b ((a : ℚ)/(D : ℚ)) := by
  have hW := commonDen_pos hD M
  have hWQ : 0 < (commonDen D M : ℚ) := by exact_mod_cast hW
  have hDQ : 0 < (D : ℚ) := by exact_mod_cast hD
  have hzero : (a : ℚ)/(D : ℚ) = 0 ↔ a = 0 := by
    rw [div_eq_zero_iff, or_iff_left hDQ.ne']
    exact Int.cast_eq_zero
  have hcut : (a : ℚ)/(D : ℚ) < -(b : ℚ) ↔ a < -(b : ℤ)*(D : ℤ) := by
    rw [div_lt_iff₀ hDQ]
    constructor <;> intro h <;> exact_mod_cast h
  unfold selectNumerator rationalExp
  simp only [hzero, hcut]
  split
  · exact div_self hWQ.ne'
  split
  · simp
  rw [clipNumerator_div _ _ hW, ht]
  rfl

theorem numerator_div (b : ℕ) (a : ℤ) {D M : ℕ} (hD : 0 < D) (hM : 6*b+2 ≤ M) :
    (numerator b a D M : ℚ)/(commonDen D M : ℚ) = rationalExp b ((a : ℚ)/(D : ℚ)) := by
  unfold numerator numeratorFromTable
  dsimp only
  rw [tableDenominator_eq]
  apply selectNumerator_div b a hD
  rw [PEJ3WeightHornerMeter.fromTable_eq a D M (6*b+2) hM]
  simpa only [show 6*b+2+1 = 6*b+3 by omega] using
    PEJ3Horner.numerator_div_eq_taylor a hD hM

def word (b : ℕ) (a : ℤ) (D M : ℕ) : List Bool := encode (numerator b a D M)

theorem word_zero (b D M : ℕ) : word b 0 D M = encode (commonDen D M) := by
  simp [word, numerator, numeratorFromTable, selectNumerator, tableDenominator_eq]

theorem word_cutoff (b : ℕ) (a : ℤ) (D M : ℕ) (ha : a < -(b : ℤ)*(D : ℤ)) :
    word b a D M = encode 0 := by
  have hn : a ≠ 0 := by
    intro hz
    have hh : -(b : ℤ)*(D : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (by omega) (Int.natCast_nonneg D)
    omega
  simp only [word, numerator, numeratorFromTable, selectNumerator, if_neg hn, if_pos ha]

theorem word_spec (b : ℕ) (a : ℤ) {D M : ℕ} (hD : 0 < D) (hM : 6*b+2 ≤ M) :
    PEJ3BinaryWidths.Canonical (word b a D M) ∧
      value (word b a D M) ≤ commonDen D M ∧
      (value (word b a D M) : ℚ)/(commonDen D M : ℚ) =
        rationalExp b ((a : ℚ)/(D : ℚ)) := by
  unfold word
  rw [encode_value]
  exact ⟨encode_canonical _, numerator_le b a D M, numerator_div b a hD hM⟩

/-- The emission pass allocates a cell for each bit it produces. The
packed-Nat parity and halving behind each emission are a separate cost. -/
theorem word_emission_bound (b : ℕ) (a : ℤ) {D M L : ℕ} (hDL : D ≤ 2^L) :
    encodeScans (numerator b a D M) = (word b a D M).length ∧
      encodeScans (numerator b a D M) ≤ denominatorBits L M + 1 := by
  exact ⟨encode_scans _, encode_scans_le ((numerator_le b a D M).trans
    (commonDen_width hDL M))⟩

/-- No coefficient cells are read by the zero and strict cutoff arms.
The Taylor arm visits the skipped coefficients, its seed, and then the
retained tail. Host integer comparisons and arithmetic are separate. -/
def coefficientReads (b : ℕ) (a : ℤ) (D M : ℕ) (coefficients : List ℤ) : ℕ :=
  if a = 0 then 0
  else if a < -(b : ℤ)*(D : ℤ) then 0
  else
    let counts := (PEJ3WeightHornerMeter.fromTable a (M-(6*b+2)) coefficients).2
    counts.1 + (counts.2+1)

theorem coefficientReads_eq (b : ℕ) (a : ℤ) {D M : ℕ} (hM : 6*b+2 ≤ M) :
    coefficientReads b a D M (PEJ3WeightHornerMeter.table D M) =
      if a = 0 then 0 else if a < -(b : ℤ)*(D : ℤ) then 0 else M+1 := by
  unfold coefficientReads
  split
  · rfl
  split
  · rfl
  rw [PEJ3WeightHornerMeter.fromTable_counts a D M (6*b+2) hM]
  dsimp only
  omega

/-- Count one shared table's coefficient writes and denominator lookup,
all taken-arm coefficient visits, and all emitted words. Other record
handling and the arithmetic performed at each visit are separate. -/
def weightTableAndWordCells (b D M : ℕ) (scoreNum : Fin n → ℤ) : ℕ :=
  let coefficients := PEJ3WeightHornerMeter.table D M
  let W := tableDenominator coefficients
  2 * coefficients.length + ∑ j,
    (coefficientReads b (scoreNum j) D M coefficients +
      encodeScans (numeratorFromTable b (scoreNum j) D M W coefficients))

theorem weightTableAndWordCells_le (b : ℕ) (scoreNum : Fin n → ℤ) {D M L : ℕ}
    (hM : 6*b+2 ≤ M) (hDL : D ≤ 2^L) :
    weightTableAndWordCells b D M scoreNum ≤
      2 * (M+1) + n * ((M+1) + (denominatorBits L M+1)) := by
  unfold weightTableAndWordCells
  dsimp only
  rw [PEJ3WeightHornerMeter.table_length]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _j : Fin n, ((M+1) + (denominatorBits L M+1)) := by
      apply Finset.sum_le_sum
      intro j _
      apply Nat.add_le_add _ (word_emission_bound b (scoreNum j) hDL).2
      rw [coefficientReads_eq b (scoreNum j) hM]
      split <;> try omega
      split <;> omega
    _ = _ := by simp

theorem word_weight (b : ℕ) (scores : Fin (n+1) → ℚ) (a : ℤ) {D M : ℕ}
    (hD : 0 < D) (hM : 6*b+2 ≤ M) (j : Fin (n+1))
    (hshift : shiftScores scores j = (a : ℚ)/(D : ℚ)) :
    expWeights (rationalExp b) scores j =
      (value (word b a D M) : ℚ)/(commonDen D M : ℚ) := by
  rw [(word_spec b a hD hM).2.2, ← hshift]
  unfold expWeights
  dsimp only
  split
  · rename_i hz
    rw [hz, rationalExp_zero]
  · exact max_eq_right (rationalExp_nonneg _ _)

structure ValueWord where
  negative : Bool
  magnitude : List Bool
  liftZeros : List Unit

def ValueWord.withWeight (word : ValueWord) (weight : List Bool) : FactorRow :=
  ⟨weight, word.negative, word.magnitude, word.liftZeros⟩

def ValueWord.valueAt (word : ValueWord) (S : ℕ) : ℚ := (word.withWeight []).valueAt S

theorem ValueWord.valueAt_eq_birth (word : ValueWord) {birth S : ℕ}
    (hbirth : birth ≤ S) (hmarkers : word.liftZeros.length = S-birth) :
    word.valueAt S = (PEJ3BitDivision.signedWord word.negative word.magnitude : ℚ) /
      (2 : ℚ)^birth :=
  (word.withWeight []).valueAt_eq_birth hbirth hmarkers

private theorem zipWith_ofFn {α β γ : Type} (f : α → β → γ) {n : ℕ}
    (x : Fin n → α) (y : Fin n → β) :
    List.zipWith f (List.ofFn x) (List.ofFn y) = List.ofFn (fun i => f (x i) (y i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

/-- The generated word list is formed before replay and can be reused
by each coordinate. Values retain their respective input lift markers. -/
def weightList (b D M : ℕ) (scoreNum : Fin n → ℤ) : List (List Bool) :=
  let coefficients := PEJ3WeightHornerMeter.table D M
  let W := tableDenominator coefficients
  List.ofFn fun j => encode (numeratorFromTable b (scoreNum j) D M W coefficients)

theorem weightList_eq (b D M : ℕ) (scoreNum : Fin n → ℤ) :
    weightList b D M scoreNum = List.ofFn (fun j => word b (scoreNum j) D M) := rfl

def factorRows (weights : List (List Bool)) (values : Fin n → ValueWord) : List FactorRow :=
  List.zipWith (fun w v => ValueWord.withWeight v w) weights (List.ofFn values)

/-- The previous Boolean accumulation budget applies to the actual
generated words. A zero shifted score forces a strictly positive mass
even when that row's lifted value is zero. -/
theorem generatedRows_scans_le (b : ℕ) (scores : Fin (n+1) → ℚ)
    (a : Fin (n+1) → ℤ) (values : Fin (n+1) → ValueWord)
    (g S : List Unit) {D M L U : ℕ} (hD : 0 < D) (hDL : D ≤ 2^L)
    (hs : ∀ j, shiftScores scores j = (a j : ℚ)/(D : ℚ))
    (hU : ∀ j, (values j).magnitude.length + (values j).liftZeros.length ≤ U) :
    rowScans (factorRows (weightList b D M a) values) g S ≤
      rowScanBound (n+1) (denominatorBits L M+1) U g.length S.length := by
  simp only [factorRows, weightList_eq, zipWith_ofFn]
  let factor := fun j => (values j).withWeight (word b (a j) D M)
  change rowScans (List.ofFn factor) g S ≤ _
  have hMass : 0 < massOf (List.ofFn factor) := by
    obtain ⟨i, hi⟩ := shiftScores_exists_zero scores
    have hDQ : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have haiQ : (a i : ℚ) = 0 := (div_eq_zero_iff.mp ((hs i).symm.trans hi)).resolve_right hDQ
    have hai : a i = 0 := by exact_mod_cast haiQ
    have hp : 0 < (factor i).weightValue := by
      change 0 < value (word b (a i) D M)
      rw [hai, word_zero, encode_value]
      exact commonDen_pos hD M
    apply hp.trans_le
    unfold massOf
    rw [List.map_ofFn]
    exact List.le_sum_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hw (row : FactorRow) (hr : row ∈ List.ofFn factor) :
      row.weight.length ≤ denominatorBits L M+1 ∧
        row.valueMagnitude.length + row.liftZeros.length ≤ U := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨?_, hU j⟩
    change (word b (a j) D M).length ≤ _
    rw [← (word_emission_bound b (a j) hDL).1]
    exact (word_emission_bound b (a j) hDL).2
  simpa only [List.length_ofFn] using
    rowScans_le (List.ofFn factor) g S (denominatorBits L M+1) U hMass hw

def replayHeadStep {n k d : ℕ} (bits : ℕ) (τ V : ℚ) (D M : ℕ)
    (scoreNum : Fin (n+1) → ℤ) (past : Fin n → KV k d) (fresh : KV k d)
    (valueWord : Fin d → Fin (n+1) → ValueWord) (S : ℕ) :
    (Fin (n+1) → KV k d) × (Fin d → ℚ) :=
  let ws := weightList (exponentialBits (n+1) τ V) D M scoreNum
  let gx := List.replicate (vectorBits d τ) ()
  let sx := List.replicate S ()
  (writeCache bits past fresh, fun lane => readRows (factorRows ws (valueWord lane)) gx sx)

theorem replayHeadStep_eq {n k d : ℕ} (bits : ℕ) (τ V : ℚ) (D M : ℕ)
    (scoreNum : Fin (n+1) → ℤ) (q : Fin k → ℚ) (past : Fin n → KV k d) (fresh : KV k d)
    (valueWord : Fin d → Fin (n+1) → ValueWord) (S : ℕ)
    (hD : 0 < D) (hM : 6*exponentialBits (n+1) τ V+2 ≤ M)
    (hs : ∀ j, shiftScores (headRationalScores τ V q (writeCache bits past fresh)) j =
      (scoreNum j : ℚ)/(D : ℚ))
    (hv : ∀ j lane, (writeCache bits past fresh j).value lane = (valueWord lane j).valueAt S) :
    replayHeadStep bits τ V D M scoreNum past fresh valueWord S =
      certifiedHeadStep bits τ V q past fresh := by
  unfold replayHeadStep
  dsimp only
  simp only [factorRows, weightList_eq, zipWith_ofFn]
  let b := exponentialBits (n+1) τ V
  let ws := fun j => word b (scoreNum j) D M
  let factor := fun lane j => (valueWord lane j).withWeight (ws j)
  exact certifiedHeadStep_bit_accum_eq bits τ V q past fresh (commonDen D M)
    (commonDen_pos hD M) ws factor (List.replicate (vectorBits d τ) ()) (List.replicate S ())
    (fun j => word_weight b _ _ hD hM j (hs j)) (fun _ _ => rfl)
    (by simpa only [List.length_replicate, factor, ValueWord.valueAt, ValueWord.withWeight,
      FactorRow.valueAt, FactorRow.valueCode] using hv) (List.length_replicate ..)

#print axioms clipNumerator_div
#print axioms tableDenominator_eq
#print axioms selectNumerator_div
#print axioms numerator_div
#print axioms word_zero
#print axioms word_cutoff
#print axioms word_spec
#print axioms word_emission_bound
#print axioms coefficientReads_eq
#print axioms weightTableAndWordCells_le
#print axioms word_weight
#print axioms ValueWord.valueAt_eq_birth
#print axioms weightList_eq
#print axioms generatedRows_scans_le
#print axioms replayHeadStep_eq

end CoconutDecember.PEJ3WeightWords
