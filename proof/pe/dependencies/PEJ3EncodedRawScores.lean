import PEJ3ScoreBitInput

/-! Prepare the exact raw score words for the inclusive maximum pass.
The common birth grid and query numerator vector are shared by each
invocation of the prepared generator. Each invocation generates and
encodes one score. The input arithmetic and the integer encoder retain
their previous cost boundaries. -/
namespace CoconutDecember.PEJ3EncodedRawScores

open I10 PEJ3ScoreInput PEJ3ScoreBits PEJ3ScoreWidth PEJ3ScoreBitInput

structure PreparedRawScores (n : ℕ) where
  word : Fin (n+1) → SignedWord

/-- Return a record holding the prepared closure. A traversal projects
the closure once and generates one signed magnitude per requested source. -/
@[noinline] def prepareKVRaw {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) : PreparedRawScores n :=
  let S := commonGrid birth
  let u := Vector.ofFn (PEJ3QueryGrid.numerator q)
  let scalar := scale.num
  ⟨fun j => encodeSigned
    (scalar * alignedDot (fun l => u[l.val]) (PEJ3BornWords.keyNum birth stored j) S (birth j))⟩

abbrev fromKVRawWord {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) : Fin (n+1) → SignedWord :=
  (prepareKVRaw q scale stored birth).word

theorem fromKVRawWord_eq {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) (j : Fin (n+1)) :
    fromKVRawWord q scale stored birth j = encodeSigned ((scoreGrid q scale stored birth).raw j) := by
  simp only [fromKVRawWord, prepareKVRaw, scoreGrid, Vector.getElem_ofFn]

theorem fromKVRawWord_value {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) (j : Fin (n+1)) :
    decodeSigned (fromKVRawWord q scale stored birth j) = (scoreGrid q scale stored birth).raw j := by
  rw [fromKVRawWord_eq, encodeSigned_value]

/-- Enumerate the inclusive source prefix in index order. This uses one
word generator call per list element. -/
def fromKVRawWords {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) : List SignedWord :=
  let prepared := prepareKVRaw q scale stored birth
  List.ofFn prepared.word

theorem fromKVRawWords_eq {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) :
    fromKVRawWords q scale stored birth =
      List.ofFn (fun j => encodeSigned ((scoreGrid q scale stored birth).raw j)) := by
  change List.ofFn (fromKVRawWord q scale stored birth) = _
  exact congrArg List.ofFn (funext fun j => fromKVRawWord_eq q scale stored birth j)

theorem fromKVRawWords_decode {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) :
    (fromKVRawWords q scale stored birth).map decodeSigned =
      List.ofFn (scoreGrid q scale stored birth).raw := by
  rw [fromKVRawWords, List.map_ofFn]
  exact congrArg List.ofFn (funext fun j => fromKVRawWord_value q scale stored birth j)

/-- The earlier bound on a raw score transfers to its signed-word
magnitude width at the same common grid. -/
theorem fromKVRawWord_length_le {n k d qNum qDen sNum sDen K : ℕ}
    (q : Fin k → ℚ) (scale : ℚ) (stored : Fin (n+1) → KV k d)
    (birth : Fin (n+1) → ℕ) (hgrid : ∀ j, OnKVGrid (birth j) (stored j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (hg : scale.num.natAbs ≤ 2^sNum) (he : scale.den ≤ 2^sDen)
    (hkey : ∀ j l, |(stored j).key l| ≤ (2 : ℚ)^K) (j : Fin (n+1)) :
    (fromKVRawWord q scale stored birth j).2.length ≤
      rawExp k qNum qDen sNum K (commonGrid birth) + 1 := by
  rw [fromKVRawWord_eq]
  exact (scoreGrid_wordLengths q scale stored birth hgrid hn hd hg he hkey).1 j

theorem fromKVRawWords_width {n k d qNum qDen sNum sDen K : ℕ}
    (q : Fin k → ℚ) (scale : ℚ) (stored : Fin (n+1) → KV k d)
    (birth : Fin (n+1) → ℕ) (hgrid : ∀ j, OnKVGrid (birth j) (stored j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (hg : scale.num.natAbs ≤ 2^sNum) (he : scale.den ≤ 2^sDen)
    (hkey : ∀ j l, |(stored j).key l| ≤ (2 : ℚ)^K) :
    ∀ w ∈ fromKVRawWords q scale stored birth,
      w.2.length ≤ rawExp k qNum qDen sNum K (commonGrid birth) + 1 := by
  intro w hw
  change w ∈ List.ofFn (fromKVRawWord q scale stored birth) at hw
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
  exact fromKVRawWord_length_le q scale stored birth hgrid hn hd hg he hkey j

#print axioms fromKVRawWord_eq
#print axioms fromKVRawWord_value
#print axioms fromKVRawWords_eq
#print axioms fromKVRawWords_decode
#print axioms fromKVRawWord_length_le
#print axioms fromKVRawWords_width

end CoconutDecember.PEJ3EncodedRawScores
