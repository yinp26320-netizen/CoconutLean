import PEJ3ScoreBits
import PEJ3WeightWords

/-! Read the signed dyadic numerators of the actual frozen J.3 cache.
Each coordinate uses its record's own birth precision. The Boolean
accumulator receives the magnitude and the unary grid lift separately. -/
namespace CoconutDecember.PEJ3BornWords

open I10 PEJ3ScoreBits PEJ3WeightWords

variable {N k v : ℕ}

/-- This computes the signed numerator directly from a stored rational.
At its certified birth precision the input to floor is an integer. -/
def birthNum (birth : ℕ) (x : ℚ) : ℤ :=
  ⌊(2 : ℚ)^birth * x⌋

theorem birthNum_of_rep {birth : ℕ} {x : ℚ} {a : ℤ}
    (hx : x = (a : ℚ)/(2 : ℚ)^birth) : birthNum birth x = a := by
  unfold birthNum
  rw [hx, show (2 : ℚ)^birth * ((a : ℚ)/(2 : ℚ)^birth) = (a : ℚ) by field_simp,
    Int.floor_intCast]

theorem birthNum_spec {birth : ℕ} {x : ℚ}
    (hx : ∃ a : ℤ, x = (a : ℚ)/(2 : ℚ)^birth) :
    x = (birthNum birth x : ℚ)/(2 : ℚ)^birth := by
  obtain ⟨a, ha⟩ := hx
  rwa [birthNum_of_rep ha]

theorem birthNum_roundDown (birth : ℕ) (x : ℚ) :
    birthNum birth (J1.roundDown birth x) = birthNum birth x :=
  birthNum_of_rep rfl

def keyNum (birth : Fin N → ℕ) (cache : Fin N → KV k v) (j : Fin N) (l : Fin k) : ℤ :=
  birthNum (birth j) ((cache j).key l)

theorem keyNum_spec (birth : Fin N → ℕ) (cache : Fin N → KV k v)
    (hgrid : ∀ j, OnKVGrid (birth j) (cache j)) (j : Fin N) (l : Fin k) :
    (cache j).key l = (keyNum birth cache j l : ℚ)/(2 : ℚ)^(birth j) :=
  birthNum_spec ((hgrid j).1 l)

/-- The sign is explicit, the magnitude is canonical little-endian, and
the lift describes the difference between grids without touching the record. -/
def wordOf (birth common : ℕ) (x : ℚ) : ValueWord :=
  let a := birthNum birth x
  ⟨decide (a < 0), PEJ3WeightEncode.encode a.natAbs, List.replicate (common-birth) ()⟩

theorem wordOf_signed (birth common : ℕ) (x : ℚ) :
    PEJ3BitDivision.signedWord (wordOf birth common x).negative
      (wordOf birth common x).magnitude = birthNum birth x := by
  let a := birthNum birth x
  change PEJ3BitDivision.signedWord (decide (a < 0)) (PEJ3WeightEncode.encode a.natAbs) = a
  unfold PEJ3BitDivision.signedWord
  rw [PEJ3WeightEncode.encode_value, Int.natCast_natAbs]
  by_cases h : a < 0
  · simp only [h, decide_true, if_true, abs_of_neg h, neg_neg]
  · simp only [h, decide_false, Bool.false_eq_true, if_false, abs_of_nonneg (le_of_not_gt h)]

theorem wordOf_canonical (birth common : ℕ) (x : ℚ) :
    PEJ3BinaryWidths.Canonical (wordOf birth common x).magnitude :=
  PEJ3WeightEncode.encode_canonical _

@[simp] theorem wordOf_markers (birth common : ℕ) (x : ℚ) :
    (wordOf birth common x).liftZeros.length = common-birth :=
  List.length_replicate

theorem wordOf_valueAt {birth common : ℕ} {x : ℚ} (hb : birth ≤ common)
    (hx : ∃ a : ℤ, x = (a : ℚ)/(2 : ℚ)^birth) :
    (wordOf birth common x).valueAt common = x := by
  rw [(wordOf birth common x).valueAt_eq_birth hb (wordOf_markers birth common x),
    wordOf_signed, ← birthNum_spec hx]

/-- Index in the order consumed by the weighted-coordinate accumulator. -/
def valueWord (common : ℕ) (birth : Fin N → ℕ) (cache : Fin N → KV k v)
    (lane : Fin v) (j : Fin N) : ValueWord :=
  wordOf (birth j) common ((cache j).value lane)

theorem valueWord_spec (common : ℕ) (birth : Fin N → ℕ) (cache : Fin N → KV k v)
    (hgrid : ∀ j, OnKVGrid (birth j) (cache j)) (hbirth : ∀ j, birth j ≤ common)
    (lane : Fin v) (j : Fin N) :
    (cache j).value lane = (valueWord common birth cache lane j).valueAt common :=
  (wordOf_valueAt (hbirth j) ((hgrid j).2 lane)).symm

/-- The actual inclusive append adds the current grid to the remembered
older birth precisions in exactly the same position as its KV record. -/
def writeBirths (bits : ℕ) (birth : Fin N → ℕ) : Fin (N+1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) birth bits

@[simp] theorem writeBirths_old (bits : ℕ) (birth : Fin N → ℕ) (j : Fin N) :
    writeBirths bits birth j.castSucc = birth j :=
  Fin.snoc_castSucc _ _ _

@[simp] theorem writeBirths_current (bits : ℕ) (birth : Fin N → ℕ) :
    writeBirths bits birth (Fin.last N) = bits :=
  Fin.snoc_last _ _

theorem writeCache_onGrid (bits : ℕ) (birth : Fin N → ℕ) (past : Fin N → KV k v)
    (fresh : KV k v) (hold : ∀ j, OnKVGrid (birth j) (past j)) :
    ∀ j, OnKVGrid (writeBirths bits birth j) (writeCache bits past fresh j) := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [writeBirths_current, writeCache_current]
    exact roundKV_onGrid _ _
  · rw [writeBirths_old, writeCache_old]
    exact hold i

theorem keyNum_writeCache_old (bits : ℕ) (birth : Fin N → ℕ) (past : Fin N → KV k v)
    (fresh : KV k v) (j : Fin N) (l : Fin k) :
    keyNum (writeBirths bits birth) (writeCache bits past fresh) j.castSucc l =
      keyNum birth past j l := by
  simp only [keyNum, writeBirths_old, writeCache_old]

theorem keyNum_writeCache_current (bits : ℕ) (birth : Fin N → ℕ) (past : Fin N → KV k v)
    (fresh : KV k v) (l : Fin k) :
    keyNum (writeBirths bits birth) (writeCache bits past fresh) (Fin.last N) l =
      birthNum bits (fresh.key l) := by
  rw [keyNum, writeBirths_current, writeCache_current]
  exact birthNum_roundDown _ _

private def testCache : Fin 2 → KV 1 1 :=
  writeCache 1 (fun _ : Fin 1 => ⟨![-3/8], ![5/8]⟩) ⟨![-3/8], ![-3/8]⟩

private def testBirths := writeBirths 1 (fun _ : Fin 1 => 3)

-- The same projected key has different stored codes on the two grids.
-- Both signed value words use the supplied common grid for interpretation.
#guard keyNum testBirths testCache 0 0 = -3 ∧ keyNum testBirths testCache 1 0 = -1 ∧
  (valueWord 4 testBirths testCache 0 0).liftZeros.length = 1 ∧
  (valueWord 4 testBirths testCache 0 1).liftZeros.length = 3 ∧
  (valueWord 4 testBirths testCache 0 0).valueAt 4 = 5/8 ∧
  (valueWord 4 testBirths testCache 0 1).valueAt 4 = -1/2

#print axioms birthNum_of_rep
#print axioms birthNum_spec
#print axioms birthNum_roundDown
#print axioms keyNum_spec
#print axioms wordOf_signed
#print axioms wordOf_canonical
#print axioms wordOf_markers
#print axioms wordOf_valueAt
#print axioms valueWord_spec
#print axioms writeBirths_old
#print axioms writeBirths_current
#print axioms writeCache_onGrid
#print axioms keyNum_writeCache_old
#print axioms keyNum_writeCache_current

end CoconutDecember.PEJ3BornWords
