import PEJ3CacheValueProjection

/-! J.3/J.5: append one birth-grid record at the parked end of the cache
tape. The appended record is also the last record seen by inclusive replay. -/
namespace CoconutDecember.PEJ3CacheBirthWrite

open PEJ3ScoreTape PEJ3TapeWrite
open PEJ3BirthValueTape (SignedWord BirthWord birthCells valueCells decodeSigned)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells laneWords Projection
  projectValueLane projectValueLane_framed)
open PEJ3SourceLayoutCost (rewindToFront rewindToFront_spec)

structure AppendResult where
  tape : Cursor
  writes : ℕ
  deriving DecidableEq, Repr

/-- Inspect the old terminal cell once, then move with each write.
One final move left parks the head at the new terminal cell. -/
def AppendResult.cellReads (_ : AppendResult) : ℕ := 1

def AppendResult.headMoves (out : AppendResult) : ℕ := out.writes + 1

/-- The head is supplied at the live end. Write the new row on that
tape, write its terminal marker, and move back one cell. -/
def appendAtEnd {keyDim valueDim : ℕ} (row : CacheRow keyDim valueDim) (cache : Cursor) :
    Option AppendResult :=
  match cache.right with
  | .endRows :: _ =>
    let (after, writes) := writeCells (encodeRecord row) cache
    let finished := writeRight .endRows after
    match finished.left with
    | cell :: past => some ⟨⟨past, cell :: finished.right⟩, writes + 1⟩
    | [] => none
  | _ => none

theorem appendAtEnd_framed {keyDim valueDim : ℕ} (fresh : CacheRow keyDim valueDim)
    (past tail : List Cell) :
    let body := encodeRecord fresh
    appendAtEnd fresh ⟨past, Cell.endRows :: tail⟩ =
      some ⟨⟨body.reverse ++ past, Cell.endRows :: tail.drop body.length⟩, body.length + 1⟩ := by
  simp [appendAtEnd, writeCells_spec, writeRight, ← List.drop_one, List.drop_drop, Nat.add_comm]
  simp only [Nat.add_comm 1, List.drop_succ_cons]

theorem cacheCells_append_row {keyDim valueDim : ℕ}
    (older : List (CacheRow keyDim valueDim)) (fresh : CacheRow keyDim valueDim) :
    cacheCells (older ++ [fresh]) = cacheCells older ++ encodeRecord fresh := by
  simp [cacheCells]

structure ReplayResult where
  appended : AppendResult
  cacheRewindMoves : ℕ
  projected : Projection
  deriving DecidableEq, Repr

/-- Use this write's own resulting cursor for replay. The retained
append cursor can also start a subsequent append at the new marker. -/
def appendAndProject {keyDim valueDim : ℕ} (fresh : CacheRow keyDim valueDim)
    (lane : Fin valueDim) (olderCount : ℕ) (cache : Cursor) (birthTail valueTail : List Cell) :
    Option ReplayResult := do
  let appended ← appendAtEnd fresh cache
  let (front, moves) := rewindToFront appended.tape
  let projected ← projectValueLane keyDim lane olderCount front birthTail valueTail
  return ⟨appended, moves, projected⟩

theorem appendAndProject_framed {keyDim valueDim : ℕ}
    (older : List (CacheRow keyDim valueDim)) (fresh : CacheRow keyDim valueDim)
    (lane : Fin valueDim) (tail birthTail valueTail : List Cell) :
    let input : Cursor := ⟨(cacheCells older).reverse, Cell.endRows :: tail⟩
    let rows := older ++ [fresh]
    let birthFrame := birthCells (laneWords lane rows) ++ [Cell.endRows]
    let valueFrame := valueCells (laneWords lane rows) ++ [Cell.endRows]
    ∃ out, appendAndProject fresh lane older.length input birthTail valueTail = some out ∧
      out.appended.tape = ⟨(cacheCells rows).reverse, Cell.endRows :: tail.drop (encodeRecord fresh).length⟩ ∧
      out.appended.writes = (encodeRecord fresh).length + 1 ∧
      out.cacheRewindMoves = (cacheCells rows).length ∧
      out.projected.birthInput = ⟨[], birthFrame ++ birthTail.drop birthFrame.length⟩ ∧
      out.projected.valueInput = ⟨[], valueFrame ++ valueTail.drop valueFrame.length⟩ := by
  dsimp only
  have ha := appendAtEnd_framed fresh (cacheCells older).reverse tail
  simp only [← List.reverse_append, ← cacheCells_append_row] at ha
  obtain ⟨out, hp, _, hb, hv, _⟩ :=
    projectValueLane_framed lane older fresh [] (tail.drop (encodeRecord fresh).length) birthTail valueTail
  simp only [appendAndProject, ha, bind, Option.bind, rewindToFront_spec, List.reverse_reverse,
    List.length_reverse, hp]
  exact ⟨_, rfl, rfl, rfl, rfl, hb, hv⟩

def decodeAt (birth : ℕ) (word : SignedWord) : ℚ :=
  (decodeSigned word : ℚ) / (2 : ℚ) ^ birth

/-- The explicit representation contract on raw input words. In
particular either sign is permitted for a word whose magnitude is zero. -/
def Represents {keyDim valueDim : ℕ} (row : CacheRow keyDim valueDim) (birth : ℕ)
    (stored : I10.KV keyDim valueDim) : Prop :=
  row.birth = birth ∧
    (∀ i, decodeAt birth (row.keys i) = stored.key i) ∧
    (∀ i, decodeAt birth (row.values i) = stored.value i)

theorem represents_writeCache {n keyDim valueDim : ℕ}
    (older : Fin n → CacheRow keyDim valueDim) (current : CacheRow keyDim valueDim)
    (birth : Fin n → ℕ) (bits : ℕ) (past : Fin n → I10.KV keyDim valueDim)
    (fresh : I10.KV keyDim valueDim)
    (hold : ∀ j, Represents (older j) (birth j) (past j))
    (hnew : Represents current bits (I10.roundKV bits fresh)) (j : Fin (n+1)) :
    Represents (Fin.snoc (α := fun _ => CacheRow keyDim valueDim) older current j)
      (PEJ3BornWords.writeBirths bits birth j)
      (I10.writeCache bits past fresh j) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [Fin.snoc_last, PEJ3BornWords.writeBirths_current, I10.writeCache_current] using hnew
  · simpa only [Fin.snoc_castSucc, PEJ3BornWords.writeBirths_old, I10.writeCache_old] using hold i

/-- The projected words come from the actual tape produced by this append.
The new word is supplied at the current rounding grid; previously written
words retain their own grid and represent the same frozen cache values. -/
theorem appendAndProject_writeCache {n keyDim valueDim : ℕ}
    (older : Fin n → CacheRow keyDim valueDim) (current : CacheRow keyDim valueDim)
    (lane : Fin valueDim) (birth : Fin n → ℕ) (bits : ℕ) (past : Fin n → I10.KV keyDim valueDim)
    (fresh : I10.KV keyDim valueDim)
    (hold : ∀ j, Represents (older j) (birth j) (past j))
    (hnew : Represents current bits (I10.roundKV bits fresh))
    (tail birthTail valueTail : List Cell) :
    let written := Fin.snoc (α := fun _ => CacheRow keyDim valueDim) older current
    let born := PEJ3BornWords.writeBirths bits birth
    let stored := I10.writeCache bits past fresh
    let projected := List.ofFn fun j => (born j, (written j).values lane)
    let birthFrame := birthCells projected ++ [Cell.endRows]
    let valueFrame := valueCells projected ++ [Cell.endRows]
    ∃ out, appendAndProject current lane n
        ⟨(cacheCells (List.ofFn older)).reverse, Cell.endRows :: tail⟩ birthTail valueTail = some out ∧
      out.projected.birthInput = ⟨[], birthFrame ++ birthTail.drop birthFrame.length⟩ ∧
      out.projected.valueInput = ⟨[], valueFrame ++ valueTail.drop valueFrame.length⟩ ∧
      (∀ j i, decodeAt (born j) ((written j).keys i) = (stored j).key i) ∧
      ∀ j, decodeAt (born j) ((written j).values lane) = (stored j).value lane := by
  dsimp only
  have hrep := represents_writeCache older current birth bits past fresh hold hnew
  let written := Fin.snoc (α := fun _ => CacheRow keyDim valueDim) older current
  have hsnoc : List.ofFn written = List.ofFn older ++ [current] := by
    rw [List.ofFn_succ_last]
    simp [written]
  have hwords : laneWords lane (List.ofFn older ++ [current]) =
      List.ofFn (fun j => (PEJ3BornWords.writeBirths bits birth j,
        (written j).values lane)) := by
    rw [← hsnoc, laneWords, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    exact Prod.ext (hrep j).1 rfl
  obtain ⟨out, hr, _, _, _, hb, hv⟩ :=
    appendAndProject_framed (List.ofFn older) current lane tail birthTail valueTail
  simp only [List.length_ofFn] at hr
  rw [hwords] at hb hv
  exact ⟨out, hr, hb, hv, fun j => (hrep j).2.1, fun j => (hrep j).2.2 lane⟩


/-- A producer can establish the raw-word contract by supplying the
signed birth integers of the external rational projections. -/
theorem represents_roundKV_of_codes {keyDim valueDim : ℕ}
    (row : CacheRow keyDim valueDim) (bits : ℕ) (fresh : I10.KV keyDim valueDim)
    (hb : row.birth = bits)
    (hk : ∀ i, decodeSigned (row.keys i) = PEJ3BornWords.birthNum bits (fresh.key i))
    (hv : ∀ i, decodeSigned (row.values i) = PEJ3BornWords.birthNum bits (fresh.value i)) :
    Represents row bits (I10.roundKV bits fresh) := by
  refine ⟨hb, fun i => ?_, fun i => ?_⟩
  · rw [decodeAt, hk]
    rfl
  · rw [decodeAt, hv]
    rfl

private def firstRecord : CacheRow 1 2 :=
  ⟨1, ![(true, [true])], ![(true, [false, false]), (true, [true, true])]⟩

private def secondRecord : CacheRow 1 2 :=
  ⟨3, ![(false, [true, true])], ![(true, [false, true]), (false, [true, false, true])]⟩

private def firstFresh : I10.KV 1 2 := ⟨![-1/4], ![0, -5/4]⟩
private def secondFresh : I10.KV 1 2 := ⟨![7/16], ![-3/16, 11/16]⟩

private def referenceCache : Fin 2 → I10.KV 1 2 :=
  I10.writeCache 3 (I10.writeCache 1 (Fin.elim0 : Fin 0 → I10.KV 1 2) firstFresh) secondFresh

private def emptyCache : Cursor :=
  ⟨[], .endRows :: (List.replicate 30 Cell.origin ++ [Cell.sign false])⟩

private def replayTwo (lane : Fin 2) : Option ReplayResult := do
  let first ← appendAtEnd firstRecord emptyCache
  appendAndProject secondRecord lane 1 first.tape [] []

private def valuesTwo (lane : Fin 2) : Option (List ℚ) := do
  let result ← replayTwo lane
  let normalized ← PEJ3BirthValueTape.normalizeAndRead 3 [[true], [true, true]]
    result.projected.birthInput result.projected.valueInput []
  return normalized.rows.map fun row => row.valueAt 3

-- Start with no frozen records and write only the new first record.
#guard ((appendAtEnd firstRecord emptyCache).map fun out =>
  out.writes == 14 && out.cellReads == 1 && out.headMoves == 15 &&
  decide (out.tape.left.reverse = encodeRecord firstRecord) &&
  decide (out.tape.right = Cell.endRows :: (List.replicate 17 Cell.origin ++ [Cell.sign false]))) =
  some true

-- The next append starts from the previous real head, retaining its
-- complete record and the unwritten far end of the destination tape.
#guard ((replayTwo (1 : Fin 2)).map fun out =>
  out.appended.writes == 18 && out.appended.headMoves == 19 && out.cacheRewindMoves == 30 &&
  decide (out.appended.tape.left.reverse = cacheCells [firstRecord, secondRecord]) &&
  decide (out.appended.tape.right = [Cell.endRows, Cell.sign false])) = some true

-- The two positions keep their respective grids in both selected lanes.
#guard valuesTwo (0 : Fin 2) = some (List.ofFn fun j => (referenceCache j).value 0)
#guard valuesTwo (1 : Fin 2) = some (List.ofFn fun j => (referenceCache j).value 1)

-- The first original word comes back as padded negative zero.
#guard ((replayTwo (0 : Fin 2)).bind fun out =>
  (readWord out.projected.valueInput).map Prod.fst) = some (true, [false, false])

#guard (appendAtEnd firstRecord ⟨[], [.stop, .endRows]⟩).isNone
#guard (appendAtEnd firstRecord ⟨[], []⟩).isNone

#print axioms appendAtEnd_framed
#print axioms cacheCells_append_row
#print axioms appendAndProject_framed
#print axioms represents_writeCache
#print axioms appendAndProject_writeCache
#print axioms represents_roundKV_of_codes

end CoconutDecember.PEJ3CacheBirthWrite
