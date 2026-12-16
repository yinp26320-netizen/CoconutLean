import PEJ3SignedSubtract
import PEJ3ScoreBitInput

/-! Replace the subtraction pass of the two-pass J.3 score replay
by Boolean signed subtraction. The first pass still produces host
integers, which the input adapter encodes as signed magnitude words. -/
namespace CoconutDecember.PEJ3ScoreBitShift

open PEJ3ScoreBitInput PEJ3ScoreInput PEJ3ScoreBits PEJ3ScoreWidth I10

def subRows (rows : List (Bool × List Bool)) (best : Bool × List Bool) :
    List (Bool × List Bool) :=
  rows.map fun row => PEJ3SignedSubtract.sub row.1 row.2 best.1 best.2

/-- This monitor sums visits inside the signed subtraction calls.
Row iteration, encoding and the physical access to the reusable best
word are handled outside this counter. -/
def subRowsScans (rows : List (Bool × List Bool)) (best : Bool × List Bool) : ℕ :=
  (rows.map fun row => PEJ3SignedSubtract.scans row.1 row.2 best.1 best.2).sum

theorem subRows_values (rows : List (Bool × List Bool)) (best : Bool × List Bool) :
    (subRows rows best).map decodeSigned =
      rows.map (fun row => decodeSigned row - decodeSigned best) := by
  rw [subRows, List.map_map]
  apply List.map_congr_left
  intro row _
  exact (PEJ3SignedSubtract.sub_spec row.1 row.2 best.1 best.2).1

theorem subRowsScans_le (rows : List (Bool × List Bool)) (best : Bool × List Bool) (W : ℕ)
    (hb : best.2.length ≤ W) (hr : ∀ row ∈ rows, row.2.length ≤ W) :
    subRowsScans rows best ≤ rows.length * (3*W+2) := by
  unfold subRowsScans
  calc
    _ ≤ (rows.map (fun _ => 3*W+2)).sum := by
      apply List.sum_le_sum
      intro row hrow
      exact (PEJ3SignedSubtract.sub_spec row.1 row.2 best.1 best.2).2.2.trans
        (by have h := max_le (hr row hrow) hb; omega)
    _ = _ := by simp

theorem subRows_width (rows : List (Bool × List Bool)) (best : Bool × List Bool) (W : ℕ)
    (hb : best.2.length ≤ W) (hr : ∀ row ∈ rows, row.2.length ≤ W) :
    ∀ w ∈ subRows rows best, w.2.length ≤ W+1 := by
  intro w hw
  unfold subRows at hw
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hw
  exact (PEJ3SignedSubtract.sub_spec row.1 row.2 best.1 best.2).2.1.trans
    (Nat.add_le_add_right (max_le (hr row hrow) hb) 1)

/-- The first pass is fromKVInputs, so the data path need not evaluate a
packed signed subtraction for the shifts before invoking the bit pass. -/
def fromKV {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) : List (Bool × List Bool) :=
  let words := fromKVInputs q scale stored birth
  subRows words.1 words.2

def fromKVScans {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) : ℕ :=
  let words := fromKVInputs q scale stored birth
  subRowsScans words.1 words.2

theorem fromKV_values {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) :
    (fromKV q scale stored birth).map decodeSigned =
      List.ofFn (scoreGrid q scale stored birth).shifted := by
  unfold fromKV
  dsimp only
  rw [fromKVInputs_eq, inputWords_eq]
  dsimp only
  rw [subRows_values, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  let raw := (scoreGrid q scale stored birth).raw
  let best := PEJ3IntegerShift.maxScore raw
  change decodeSigned (encodeSigned (raw j)) - decodeSigned (encodeSigned best) = raw j - best
  simp only [encodeSigned_value]

/-- Every real J.3 shifted numerator supplied by the bit replay exactly
represents the corresponding shifted rational score at its common D. -/
theorem fromKV_shifted_ratios {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, OnKVGrid (birth j) (stored j)) :
    let D := (scoreGrid q scale stored birth).denominator
    (fromKV q scale stored birth).map (fun w => (decodeSigned w : ℚ)/(D : ℚ)) =
      List.ofFn (shiftScores (fun j => scale * J3.rationalDot q (stored j).key)) := by
  dsimp only
  rw [show (fun w => (decodeSigned w : ℚ)/((scoreGrid q scale stored birth).denominator : ℚ)) =
    (fun z : ℤ => (z : ℚ)/((scoreGrid q scale stored birth).denominator : ℚ)) ∘ decodeSigned
    from rfl, ← List.map_map, fromKV_values, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  exact scoreGrid_shifted_div q scale stored birth hgrid j

/-- The previous raw-score exponent bounds both magnitudes entering
each bit subtraction. The width counts magnitude bits only. -/
theorem fromKV_budget {n k d qNum qDen sNum sDen K : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, OnKVGrid (birth j) (stored j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (hg : scale.num.natAbs ≤ 2^sNum) (he : scale.den ≤ 2^sDen)
    (hkey : ∀ j l, |(stored j).key l| ≤ (2 : ℚ)^K) :
    let B := rawExp k qNum qDen sNum K (commonGrid birth)
    fromKVScans q scale stored birth ≤ (n+1)*(3*(B+1)+2) ∧
      ∀ w ∈ fromKV q scale stored birth, w.2.length ≤ B+2 := by
  let grid := scoreGrid q scale stored birth
  let words := inputWords grid.raw
  let B := rawExp k qNum qDen sNum K (commonGrid birth)
  have hlen : words.1.length = n+1 := by
    simp only [words, inputWords_eq, List.length_ofFn]
  obtain ⟨hr, hb⟩ := scoreGrid_inputLengths q scale stored birth hgrid hn hd hg he hkey
  have hscan := subRowsScans_le words.1 words.2 (B+1) hb hr
  have hw := subRows_width words.1 words.2 (B+1) hb hr
  rw [hlen] at hscan
  unfold fromKVScans fromKV
  dsimp only
  rw [fromKVInputs_eq]
  exact ⟨hscan, hw⟩

#print axioms subRows_values
#print axioms subRowsScans_le
#print axioms subRows_width
#print axioms fromKV_values
#print axioms fromKV_shifted_ratios
#print axioms fromKV_budget

end CoconutDecember.PEJ3ScoreBitShift
