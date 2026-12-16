import PEJ3BinaryWidths
import PEJ3GridOperands
import PEJ3SignedFloor
import PEJ3ReadBits

/-! Bit-level replay of just the final J.3 division. The charged input
consists of the signed weighted integer, the positive mass integer, and
two unary shift streams. Rational interpretation and the scan counter
are separate from the Boolean data path. -/
namespace CoconutDecember.PEJ3BitDivision

open scoped BigOperators
open PEJ3BitSubtract PEJ3GridOperands PEJ3SignedFloor PEJ3LongDivision
open I10 J2 J3 J5

def divideGridBits (negative : Bool) (num den : List Bool)
    (gridZeros massZeros : List Unit) : Bool × List Bool :=
  let words := prepare num den gridZeros massZeros
  floorBits negative words.1 words.2

def divideGrid (negative : Bool) (num den : List Bool)
    (gridZeros massZeros : List Unit) : FloorRun :=
  let words := prepare num den gridZeros massZeros
  floorDivide negative words.1 words.2

def signedWord (negative : Bool) (bits : List Bool) : ℤ :=
  if negative then -(value bits : ℤ) else (value bits : ℤ)

theorem divideGridBits_eq (negative : Bool) (num den : List Bool)
    (g S : List Unit) :
    divideGridBits negative num den g S =
      ((divideGrid negative num den g S).negative, (divideGrid negative num den g S).magnitude) :=
  floorBits_eq negative (prepare num den g S).1 (prepare num den g S).2

/-- Semantic readout of the signed grid word. The output grid is the
same supplied grid marker stream; it need not be re-encoded to interpret
the returned numerator. -/
def readGrid (negative : Bool) (num den : List Bool)
    (g S : List Unit) : ℚ :=
  let out := divideGridBits negative num den g S
  (signedWord out.1 out.2 : ℚ) / (2:ℚ)^g.length

/-- Count setup and all passes of the restoring division and the signed
floor adjustment. This is a count of fixed Boolean/cell events. -/
def gridScans (negative : Bool) (num den : List Bool) (g S : List Unit) : ℕ :=
  prepareVisits num den g S + (divideGrid negative num den g S).scans

def scanBound (P D : ℕ) : ℕ :=
  (P+D) + (2*D+1 + P*(2*(D+1)+5)) + (D+P+2)

theorem scanBound_mono {P D P' D' : ℕ} (hp : P ≤ P') (hd : D ≤ D') :
    scanBound P D ≤ scanBound P' D' := by
  unfold scanBound
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp hd)
    (Nat.add_le_add (by omega) (Nat.mul_le_mul hp (by omega)))) (by omega)

theorem divideGrid_value (negative : Bool) (num den : List Bool)
    (g S : List Unit) (hden : 0 < value den) :
    (divideGrid negative num den g S).value =
    ⌊((2:ℚ)^g.length * (signedWord negative num : ℚ)) / ((value den : ℚ)*(2:ℚ)^S.length)⌋ := by
  obtain ⟨hNum, hDen, _, _, _⟩ := prepare_spec num den g S
  have hPos : 0 < value (prepare num den g S).2 := by rw [hDen]; positivity
  unfold divideGrid
  rw [floorDivide_value _ _ _ hPos, valueMSB, hNum, hDen]
  cases negative <;> simp [signedWord, Nat.cast_mul, Nat.cast_pow, mul_comm, mul_neg]

theorem gridScans_spec (negative : Bool) (num den : List Bool)
    (g S : List Unit) (hden : 0 < value den) :
    let P := num.length+g.length
    let D := den.length+S.length
    let out := divideGrid negative num den g S
    gridScans negative num den g S =
      (P+D) + (2*D+1 + P*(2*(D+1)+5)) + (D+out.magnitude.length+1) ∧
    gridScans negative num den g S ≤ scanBound P D := by
  obtain ⟨_, hDen, hP, hD, hSetup⟩ := prepare_spec num den g S
  have hPos : 0 < value (prepare num den g S).2 := by rw [hDen]; positivity
  have h := floorDivide_scan_spec negative (prepare num den g S).1 (prepare num den g S).2 hPos
  rw [hP, hD] at h
  unfold gridScans divideGrid scanBound
  rw [hSetup]
  let setup := num.length+g.length+(den.length+S.length)
  constructor
  · simpa only [setup, Nat.add_assoc] using congrArg (fun steps => setup+steps) h.1
  · simpa only [setup, Nat.add_assoc] using Nat.add_le_add_left h.2 setup

theorem gridScans_le (negative : Bool) (num den : List Bool)
    (g S : List Unit) (hden : 0 < value den) :
    gridScans negative num den g S ≤ scanBound (num.length+g.length) (den.length+S.length) :=
  (gridScans_spec negative num den g S hden).2

/-- Convert magnitude bounds for the two operands into a scan bound.
Canonical input words exclude leading zero padding; the two intentional
shifts are materialized and counted separately. -/
theorem gridScans_of_widths (negative : Bool) (num den : List Bool)
    (g S : List Unit) (u v : ℕ) (hpos : 0 < value den)
    (hNum : PEJ3BinaryWidths.Canonical num) (hDen : PEJ3BinaryWidths.Canonical den)
    (hu : value num ≤ 2^u) (hv : value den ≤ 2^v) :
    gridScans negative num den g S ≤ scanBound (u+1+g.length) (v+1+S.length) :=
  (gridScans_le negative num den g S hpos).trans <|
    scanBound_mono
      (Nat.add_le_add_right (PEJ3BinaryWidths.length_le_of_value_le_pow hNum hu) _)
      (Nat.add_le_add_right (PEJ3BinaryWidths.length_le_of_value_le_pow hDen hv) _)

variable {n d : ℕ}

/-- The actual clipped weights produce positive total integer mass;
the result is independent of which rows have zero value. -/
theorem actual_mass_positive (τ V : ℚ) (scores : Fin (n+1) → ℚ)
    (W : ℕ) (hW : 0 < W) (a : Fin (n+1) → ℤ)
    (hw : ∀ j, expWeights (rationalExp (exponentialBits (n+1) τ V)) scores j =
      (a j:ℚ)/(W:ℚ)) :
    0 < PEJ3ReadBits.mass a Finset.univ := by
  obtain ⟨hn, _, hm⟩ := PEJ3ReadBits.clippedWeights_bounds _ scores W hW a hw
  exact (show (0:ℤ) < W by exact_mod_cast hW).trans_le
    (PEJ3ReadBits.mass_ge_common W a hn hm)

/-- Refine the final coordinate of the current rational evaluator. The
incoming two bit words encode its actual common-grid integer sums. -/
theorem rationalHead_coordinate_eq (τ V : ℚ) (scores : Fin (n+1) → ℚ)
    (values : Fin (n+1) → Fin d → ℚ) (W : ℕ) (hW : 0 < W)
    (a : Fin (n+1) → ℤ) (v : Fin (n+1) → Fin d → ℤ)
    (negative : Bool) (num den : List Bool) (g S : List Unit) (k : Fin d)
    (hw : ∀ j, expWeights (rationalExp (exponentialBits (n+1) τ V)) scores j =
      (a j:ℚ)/(W:ℚ))
    (hv : ∀ j lane, values j lane = (v j lane:ℚ)/(2:ℚ)^S.length)
    (hNum : signedWord negative num = PEJ3ReadBits.weightedSum a (fun j => v j k) Finset.univ)
    (hDen : value den = (PEJ3ReadBits.mass a Finset.univ).natAbs)
    (hGrid : g.length = vectorBits d τ) :
    readGrid negative num den g S = rationalHead rationalExp τ V scores values k := by
  let w := expWeights (rationalExp (exponentialBits (n+1) τ V)) scores
  have hMass := actual_mass_positive τ V scores W hW a hw
  have hPos : 0 < value den := by
    rw [hDen]
    exact Int.natAbs_pos.mpr hMass.ne'
  have hCast : (value den : ℚ) = (PEJ3ReadBits.mass a Finset.univ : ℚ) := by
    rw [hDen]
    change (((PEJ3ReadBits.mass a Finset.univ).natAbs : ℤ) : ℚ) = _
    rw [Int.natAbs_of_nonneg hMass.le]
  have hRatio := PEJ3ReadBits.ratioRead_repr W S.length hW a v w values hw hv k hMass
  unfold readGrid
  rw [divideGridBits_eq]
  change ((divideGrid negative num den g S).value : ℚ)/(2:ℚ)^g.length = _
  rw [divideGrid_value negative num den g S hPos, hNum, hCast, hGrid]
  unfold rationalHead J1.roundDown
  change (_:ℚ)/_ = ((⌊(2:ℚ)^vectorBits d τ * ratioRead w values k⌋ : ℤ):ℚ) / _
  rw [hRatio, ← mul_div_assoc]

/-- Use the actual individual birth grids, including rows born at a
smaller grid. Lifting to the shared grid changes neither K/V nor logits. -/
theorem mixed_rationalHead_coordinate_eq (τ V : ℚ) (scores : Fin (n+1) → ℚ)
    (values : Fin (n+1) → Fin d → ℚ) (W : ℕ) (hW : 0 < W)
    (a : Fin (n+1) → ℤ) (birth : Fin (n+1) → ℕ)
    (bits : Fin (n+1) → Fin d → ℤ) (negative : Bool) (num den : List Bool)
    (g S : List Unit) (k : Fin d)
    (hw : ∀ j, expWeights (rationalExp (exponentialBits (n+1) τ V)) scores j =
      (a j:ℚ)/(W:ℚ))
    (hv : ∀ j lane, values j lane = (bits j lane:ℚ)/(2:ℚ)^(birth j))
    (hb : ∀ j, birth j ≤ S.length)
    (hNum : signedWord negative num =
      PEJ3ReadBits.weightedSum a (fun j => PEJ3ReadBits.liftValue (birth j) S.length (bits j k))
        Finset.univ)
    (hDen : value den = (PEJ3ReadBits.mass a Finset.univ).natAbs)
    (hGrid : g.length = vectorBits d τ) :
    readGrid negative num den g S = rationalHead rationalExp τ V scores values k :=
  rationalHead_coordinate_eq τ V scores values W hW a
    (fun j lane => PEJ3ReadBits.liftValue (birth j) S.length (bits j lane))
    negative num den g S k hw (fun j lane =>
      (hv j lane).trans (PEJ3ReadBits.liftValue_repr (birth j) S.length (bits j lane) (hb j)))
    hNum hDen hGrid

/-- Feed the actual J.3 accumulator magnitude bounds into the scan
count, starting from already materialized canonical binary operands. -/
theorem rationalHead_coordinate_scans (τ V : ℚ) (scores : Fin (n+1) → ℚ)
    (W B ρ : ℕ) (hW : 0 < W) (hWBits : W ≤ 2^B)
    (a v : Fin (n+1) → ℤ) (negative : Bool) (num den : List Bool) (g S : List Unit)
    (hw : ∀ j, expWeights (rationalExp (exponentialBits (n+1) τ V)) scores j =
      (a j:ℚ)/(W:ℚ))
    (hVal : ∀ j, |v j| ≤ ((2^(S.length+ρ):ℕ):ℤ))
    (hNum : signedWord negative num = PEJ3ReadBits.weightedSum a v Finset.univ)
    (hDen : value den = (PEJ3ReadBits.mass a Finset.univ).natAbs)
    (hNumCanonical : PEJ3BinaryWidths.Canonical num)
    (hDenCanonical : PEJ3BinaryWidths.Canonical den) :
    let L := Nat.clog 2 (n+1)
    gridScans negative num den g S ≤
      scanBound (L+B+S.length+ρ+1+g.length) (L+B+1+S.length) := by
  let L := Nat.clog 2 (n+1)
  obtain ⟨hn, hle, _⟩ := PEJ3ReadBits.clippedWeights_bounds _ scores W hW a hw
  obtain ⟨hZ, hN⟩ := PEJ3ReadBits.accumulators_natAbs_le W (2^(S.length+ρ)) a v hn hle hVal
    Finset.univ
  have hzpos : 0 < value den := by
    rw [hDen]
    exact Int.natAbs_pos.mpr (actual_mass_positive τ V scores W hW a hw).ne'
  have hNumAbs : (signedWord negative num).natAbs = value num := by
    cases negative <;> simp [signedWord]
  have hSmall : n+1 ≤ 2^L := Nat.le_pow_clog (by decide) _
  have hCard : (Finset.univ : Finset (Fin (n+1))).card * W ≤ 2^L*2^B := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Nat.mul_le_mul hSmall hWBits
  refine gridScans_of_widths negative num den g S (L+B+S.length+ρ) (L+B) hzpos
    hNumCanonical hDenCanonical ?_ ?_
  · rw [← hNumAbs, hNum]
    exact hN.trans (by simpa only [pow_add, Nat.mul_assoc] using
      Nat.mul_le_mul_right (2^(S.length+ρ)) hCard)
  · rw [hDen]
    exact hZ.trans (by simpa only [pow_add] using hCard)

/-- Replacing the final coordinate division keeps the actual inclusive
cache and the complete rounded read of the existing J.3 head step. -/
theorem certifiedHeadStep_final_eq {key : ℕ} (bits : ℕ) (τ V : ℚ) (q : Fin key → ℚ)
    (past : Fin n → KV key d) (fresh : KV key d) (W : ℕ) (hW : 0 < W)
    (a : Fin (n+1) → ℤ) (v : Fin (n+1) → Fin d → ℤ)
    (negative : Fin d → Bool) (num : Fin d → List Bool) (den : List Bool)
    (g S : List Unit) :
    let stored := writeCache bits past fresh
    let scores := headRationalScores τ V q stored
    (∀ j, expWeights (rationalExp (exponentialBits (n+1) τ V)) scores j =
      (a j:ℚ)/(W:ℚ)) →
    (∀ j k, (stored j).value k = (v j k:ℚ)/(2:ℚ)^S.length) →
    (∀ k, signedWord (negative k) (num k) =
      PEJ3ReadBits.weightedSum a (fun j => v j k) Finset.univ) →
    value den = (PEJ3ReadBits.mass a Finset.univ).natAbs → g.length = vectorBits d τ →
    (stored, fun k => readGrid (negative k) (num k) den g S) =
      certifiedHeadStep bits τ V q past fresh := by
  dsimp only
  intro hw hv hNum hDen hGrid
  let stored := writeCache bits past fresh
  exact congrArg (fun coords => (stored, coords)) (funext fun k =>
    rationalHead_coordinate_eq τ V (headRationalScores τ V q stored) (fun j => (stored j).value)
      W hW a v (negative k) (num k) den g S k hw hv (hNum k) hDen hGrid)

theorem exists_signedWord (x : ℤ) :
    ∃ negative bits, PEJ3BinaryWidths.Canonical bits ∧ signedWord negative bits = x := by
  obtain ⟨bits, hc, hv⟩ := PEJ3BinaryWidths.exists_canonical x.natAbs
  refine ⟨decide (x < 0), bits, hc, ?_⟩
  unfold signedWord
  rw [hv, Int.natCast_natAbs]
  by_cases h : x < 0
  · simp only [h, decide_true, if_true, abs_of_neg h, neg_neg]
  · simp only [h, decide_false, Bool.false_eq_true, if_false, abs_of_nonneg (le_of_not_gt h)]

/-- Invoke the counted operation on canonical encodings of the actual
J.3 sums. The representations in this theorem are witnesses, and the
scan count starts with their binary words and the unary shift streams. -/
theorem rationalHead_has_counted_final (τ V : ℚ) (scores : Fin (n+1) → ℚ)
    (values : Fin (n+1) → Fin d → ℚ) (k : Fin d)
    (D scoreWidth S ρ : ℕ) (hD : 0 < D) (hDWidth : D ≤ 2^scoreWidth)
    (scoreCode : Fin (n+1) → ℤ) (valueCode : Fin (n+1) → Fin d → ℤ)
    (hScores : ∀ j, shiftScores scores j = (scoreCode j:ℚ)/(D:ℚ))
    (hValues : ∀ j k, values j k = (valueCode j k:ℚ)/(2:ℚ)^S)
    (hRadius : ∀ j, |values j k| ≤ (2:ℚ)^ρ) :
    let b := exponentialBits (n+1) τ V
    let B := PEJ3TaylorBits.denominatorBits scoreWidth (6*b+2)
    let L := Nat.clog 2 (n+1)
    let g := vectorBits d τ
    let gridZeros := List.replicate g ()
    let valueZeros := List.replicate S ()
    ∃ negative num den, PEJ3BinaryWidths.Canonical num ∧ PEJ3BinaryWidths.Canonical den ∧
      readGrid negative num den gridZeros valueZeros = rationalHead rationalExp τ V scores values k ∧
      gridScans negative num den gridZeros valueZeros ≤
        scanBound (L+B+S+ρ+1+g) (L+B+1+S) := by
  dsimp only
  let b := exponentialBits (n+1) τ V
  let M := 6*b+2
  let W := PEJ3TaylorBits.commonDen D M
  let g := vectorBits d τ
  let gx := List.replicate g ()
  let sx := List.replicate S ()
  have hW : 0 < W := PEJ3TaylorBits.commonDen_pos hD M
  have hWBits := PEJ3TaylorBits.commonDen_width hDWidth M
  obtain ⟨a, ha⟩ := PEJ3ReadBits.expWeights_grid b scores D M hD le_rfl scoreCode hScores
  obtain ⟨negative, num, hn, hNum⟩ :=
    exists_signedWord (PEJ3ReadBits.weightedSum a (fun j => valueCode j k) Finset.univ)
  obtain ⟨den, hd, hDen⟩ :=
    PEJ3BinaryWidths.exists_canonical (PEJ3ReadBits.mass a Finset.univ).natAbs
  have hv (j : Fin (n+1)) : |valueCode j k| ≤ ((2^(sx.length+ρ):ℕ):ℤ) := by
    rw [List.length_replicate]
    apply PEJ3ReadBits.lifted_int_abs_le
    rw [← hValues j k]
    exact hRadius j
  refine ⟨negative, num, den, hn, hd, ?_, ?_⟩
  · exact rationalHead_coordinate_eq τ V scores values W hW a valueCode negative num den gx sx k ha
      (by simpa only [sx, List.length_replicate] using hValues) hNum hDen (List.length_replicate ..)
  · simpa only [gx, sx, List.length_replicate] using
    rationalHead_coordinate_scans τ V scores W _ ρ hW hWBits a (fun j => valueCode j k)
      negative num den gx sx ha hv hNum hDen hn hd

#print axioms divideGridBits_eq
#print axioms scanBound_mono
#print axioms divideGrid_value
#print axioms gridScans_spec
#print axioms gridScans_le
#print axioms gridScans_of_widths
#print axioms actual_mass_positive
#print axioms rationalHead_coordinate_eq
#print axioms mixed_rationalHead_coordinate_eq
#print axioms rationalHead_coordinate_scans
#print axioms certifiedHeadStep_final_eq
#print axioms exists_signedWord
#print axioms rationalHead_has_counted_final

end CoconutDecember.PEJ3BitDivision
