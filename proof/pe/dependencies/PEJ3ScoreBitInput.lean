import PEJ3ScoreWidth
import PEJ3ScoreVisits

/-! Materialize the existing J.3 raw score and inclusive maximum as
signed little-endian words. The word length bound applies to the emitted
cells. The host integer generation, maximum comparisons, sign decision,
and host operations inside the Nat encoder are outside that bound. -/
namespace CoconutDecember.PEJ3ScoreBitInput

open I10 PEJ3ScoreInput PEJ3ScoreBits PEJ3ScoreWidth

abbrev SignedWord := Bool × List Bool

def encodeSigned (z : ℤ) : SignedWord :=
  (decide (z < 0), PEJ3WeightEncode.encode z.natAbs)

abbrev decodeSigned (w : SignedWord) : ℤ :=
  PEJ3BitDivision.signedWord w.1 w.2

@[simp] theorem encodeSigned_value (z : ℤ) : decodeSigned (encodeSigned z) = z := by
  change PEJ3BitDivision.signedWord (decide (z < 0)) (PEJ3WeightEncode.encode z.natAbs) = z
  unfold PEJ3BitDivision.signedWord
  rw [PEJ3WeightEncode.encode_value, Int.natCast_natAbs]
  by_cases h : z < 0
  · simp only [h, decide_true, if_true, abs_of_neg h, neg_neg]
  · simp only [h, decide_false, Bool.false_eq_true, if_false, abs_of_nonneg (le_of_not_gt h)]

theorem encodeSigned_canonical (z : ℤ) : PEJ3BinaryWidths.Canonical (encodeSigned z).2 :=
  PEJ3WeightEncode.encode_canonical _

theorem encodeSigned_length_le (z : ℤ) (B : ℕ) (hz : z.natAbs ≤ 2^B) :
    (encodeSigned z).2.length ≤ B+1 := by
  simpa only [encodeSigned, PEJ3WeightEncode.encode_scans] using PEJ3WeightEncode.encode_scans_le hz

def rawWord {n : ℕ} (grid : ScoreGrid n) (j : Fin (n+1)) : SignedWord :=
  encodeSigned (grid.raw j)

def maximumWord {n : ℕ} (grid : ScoreGrid n) : SignedWord :=
  encodeSigned (PEJ3IntegerShift.maxScore grid.raw)

/-- Reuse the first pass of the materialized integer scan. Encode its
saved raw scores and shared maximum, with no signed subtraction here. -/
def inputWords {n : ℕ} (A : Fin (n+1) → ℤ) : List SignedWord × SignedWord :=
  let anchor := A 0
  let emitted := PEJ3ScoreVisits.emitMax
    (fun j : Fin n => A j.succ) anchor (List.finRange n)
  ((anchor :: emitted.1).map encodeSigned, encodeSigned emitted.2.1)

theorem inputWords_eq {n : ℕ} (A : Fin (n+1) → ℤ) :
    inputWords A =
      (List.ofFn (fun j => encodeSigned (A j)), encodeSigned (PEJ3IntegerShift.maxScore A)) := by
  change (((PEJ3ScoreVisits.materializeTwoPass A).raw.map encodeSigned),
    encodeSigned (PEJ3ScoreVisits.materializeTwoPass A).best) = _
  rw [PEJ3ScoreVisits.materializeTwoPass_eq]
  obtain ⟨hraw, hmax, _⟩ := PEJ3ScoreVisits.materialize_fields A
  rw [hraw, hmax, List.map_ofFn]
  rfl

theorem inputWords_decode {n : ℕ} (A : Fin (n+1) → ℤ) :
    (inputWords A).1.map decodeSigned = List.ofFn A ∧
      decodeSigned (inputWords A).2 = PEJ3IntegerShift.maxScore A := by
  rw [inputWords_eq]
  constructor
  · change (List.ofFn (fun j => encodeSigned (A j))).map decodeSigned = List.ofFn A
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => encodeSigned_value (A j))
  · exact encodeSigned_value _

theorem inputWords_canonical {n : ℕ} (A : Fin (n+1) → ℤ) :
    (∀ w ∈ (inputWords A).1, PEJ3BinaryWidths.Canonical w.2) ∧
      PEJ3BinaryWidths.Canonical (inputWords A).2.2 := by
  rw [inputWords_eq]
  refine ⟨fun w hw => ?_, encodeSigned_canonical _⟩
  simp only [List.mem_ofFn] at hw
  obtain ⟨i, rfl⟩ := hw
  exact encodeSigned_canonical (A i)

/-- Prepare the same query vector and dyadic grid as the score evaluator,
then give the first pass its unmaterialized per-source score generator. -/
def fromKVInputs {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) : List SignedWord × SignedWord :=
  let S := commonGrid birth
  let u := Vector.ofFn (PEJ3QueryGrid.numerator q)
  inputWords fun j =>
    scale.num * alignedDot (fun l => u[l.val]) (PEJ3BornWords.keyNum birth stored j) S (birth j)

theorem fromKVInputs_eq {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) :
    fromKVInputs q scale stored birth = inputWords (scoreGrid q scale stored birth).raw := by
  unfold fromKVInputs
  apply congrArg inputWords
  funext j
  simp only [scoreGrid, Vector.getElem_ofFn]

/-- Transfer the existing bound for raw scores and the attained maximum
to their encoded magnitude lengths on the actual common grid. -/
theorem scoreGrid_wordLengths {n k d qNum qDen sNum sDen K : ℕ}
    (q : Fin k → ℚ) (scale : ℚ) (stored : Fin (n+1) → KV k d)
    (birth : Fin (n+1) → ℕ) (hgrid : ∀ j, OnKVGrid (birth j) (stored j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (hg : scale.num.natAbs ≤ 2^sNum) (he : scale.den ≤ 2^sDen)
    (hkey : ∀ j l, |(stored j).key l| ≤ (2 : ℚ)^K) :
    let grid := scoreGrid q scale stored birth
    let B := rawExp k qNum qDen sNum K grid.commonBirth
    (∀ j, (rawWord grid j).2.length ≤ B+1) ∧ (maximumWord grid).2.length ≤ B+1 := by
  obtain ⟨_, hraw, hmax, _⟩ := scoreGrid_widths q scale stored birth hgrid hn hd hg he hkey
  exact ⟨fun j => encodeSigned_length_le _ _ (hraw j), encodeSigned_length_le _ _ hmax⟩

theorem scoreGrid_inputLengths {n k d qNum qDen sNum sDen K : ℕ}
    (q : Fin k → ℚ) (scale : ℚ) (stored : Fin (n+1) → KV k d)
    (birth : Fin (n+1) → ℕ) (hgrid : ∀ j, OnKVGrid (birth j) (stored j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (hg : scale.num.natAbs ≤ 2^sNum) (he : scale.den ≤ 2^sDen)
    (hkey : ∀ j l, |(stored j).key l| ≤ (2 : ℚ)^K) :
    let grid := scoreGrid q scale stored birth
    let B := rawExp k qNum qDen sNum K grid.commonBirth
    let words := inputWords grid.raw
    (∀ w ∈ words.1, w.2.length ≤ B+1) ∧ words.2.2.length ≤ B+1 := by
  obtain ⟨hraw, hmax⟩ := scoreGrid_wordLengths q scale stored birth hgrid hn hd hg he hkey
  dsimp only
  rw [inputWords_eq]
  refine ⟨fun w hw => ?_, hmax⟩
  simp only [List.mem_ofFn] at hw
  obtain ⟨i, rfl⟩ := hw
  exact hraw i

#print axioms encodeSigned_value
#print axioms encodeSigned_canonical
#print axioms encodeSigned_length_le
#print axioms inputWords_eq
#print axioms inputWords_decode
#print axioms inputWords_canonical
#print axioms fromKVInputs_eq
#print axioms scoreGrid_wordLengths
#print axioms scoreGrid_inputLengths

end CoconutDecember.PEJ3ScoreBitInput
