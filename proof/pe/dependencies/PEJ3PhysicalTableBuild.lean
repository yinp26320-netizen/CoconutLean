import PEJ3PhysicalCoeffSeek

/-! Build the shared J.2 coefficient tape from the Boolean recurrence.
The short product `D*k` supplies the multiplier in the second pass.
Trimming visits all cells of the second pass output. The generated words
are then written to the same tape read by the Horner coefficient lookup. -/
namespace CoconutDecember.PEJ3PhysicalTableBuild

open PEJ3BinaryWidths (Canonical value_append)
open PEJ3BitSubtract (digit value)
open PEJ3WeightEncode (encode encode_value encode_canonical)
open PEJ3WeightBitCost (tableStepBits tableStepBitScans tableStepBits_spec trimBits
  trimBitsScans trimBits_spec)

/-- Encoding the denotation of a canonical little-endian word returns
the original word, including the empty representation of zero. -/
theorem encode_value_canonical (bits : List Bool) (h : Canonical bits) :
    encode (value bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    rcases h with h | ⟨low, h⟩
    · contradiction
    cases low with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      decide
    | cons a low =>
      have ht : bits = low ++ [true] := (List.cons.inj h).2
      have hvalue : value bits = value low + 2^low.length := by
        rw [ht, value_append]
        simp [value, digit]
      have hpositive : 0 < (2 : Nat)^low.length := Nat.two_pow_pos _
      have hn : value bits = 0 → b = true := by omega
      have hstep : value (b :: bits) = Nat.bit b (value bits) := by
        cases b <;> simp [value, digit, Nat.bit, Nat.add_comm]
      have hencode : encode (Nat.bit b (value bits)) = b :: encode (value bits) :=
        Nat.binaryRec_eq b (value bits) (Or.inr hn)
      rw [hstep, hencode, ih (Or.inr ⟨low, ht⟩)]

theorem trimBits_eq_encode (bits : List Bool) : trimBits bits = encode (value bits) := by
  obtain ⟨hv, hc, _, _⟩ := trimBits_spec bits
  rw [← hv, encode_value_canonical _ hc]

/-- Generate the next coefficient using two shift-and-add passes and a
single canonical trim. -/
def advance (d k c : List Bool) : List Bool := trimBits (tableStepBits d k c).2

/-- The two multiplication scans and the complete trim of their result. -/
def advanceScans (d k c : List Bool) : Nat :=
  tableStepBitScans d k c + trimBitsScans (tableStepBits d k c).2

theorem advance_eq_encode (d k c : List Bool) :
    advance d k c = encode (value d * value k * value c) := by
  rw [advance, trimBits_eq_encode, (tableStepBits_spec d k c).2.1]

theorem advance_value (d k c : List Bool) :
    value (advance d k c) = value d * value k * value c := by
  rw [advance_eq_encode, encode_value]

theorem advance_canonical (d k c : List Bool) : Canonical (advance d k c) := by
  rw [advance_eq_encode]
  exact encode_canonical _

theorem advance_scans_le (d k c : List Bool) :
    let shortWidth := d.length + 2*k.length
    advanceScans d k c ≤ k.length*(shortWidth+4) +
      shortWidth*(c.length+2*shortWidth+4) + (c.length+2*shortWidth) := by
  obtain ⟨_, _, _, hlength, hscans⟩ := tableStepBits_spec d k c
  unfold advanceScans
  rw [(trimBits_spec (tableStepBits d k c).2).2.2.2]
  exact Nat.add_le_add hscans hlength


open PEJ3ScoreBitInput (SignedWord encodeSigned decodeSigned)

/-- Emit c_M,...,c_0. Each computed magnitude is used directly as the
input of the next step and as one output word. The loop encodes only k. -/
def generateWords (d : List Bool) : Nat → List Bool → List SignedWord
  | 0, c => [(false, c)]
  | k+1, c => (false, c) :: generateWords d k (advance d (encode (k+1)) c)

private theorem encodeSigned_coefficient (c : Nat) :
    PEJ3ScoreBitInput.encodeSigned (c : Int) = (false, PEJ3WeightEncode.encode c) := by
  simp [PEJ3ScoreBitInput.encodeSigned]

/-- The Boolean recurrence emits the exact positive encoding of each
coefficient in the existing descending integer recurrence. Any
representation of the denominator, including high-zero padding, is valid. -/
theorem generateWords_eq (d : List Bool) (c k : Nat) :
    generateWords d k (PEJ3WeightEncode.encode c) =
      ((c : Int) :: (PEJ3WeightHornerMeter.generateBelow (PEJ3BitSubtract.value d) (c : Int) k).1).map
        PEJ3ScoreBitInput.encodeSigned := by
  induction k generalizing c with
  | zero =>
    simp [generateWords, PEJ3WeightHornerMeter.generateBelow, encodeSigned_coefficient]
  | succ k ih =>
    simp only [generateWords, advance_eq_encode, PEJ3WeightEncode.encode_value]
    rw [ih]
    simp only [PEJ3WeightHornerMeter.generateBelow, List.map_cons, encodeSigned_coefficient,
      Nat.cast_mul]

theorem generateWords_value_framed (d : List Bool) (M : Nat) :
    generateWords d M [true] = PEJ3PhysicalCoeffSeek.coefficientWords (PEJ3BitSubtract.value d) M := by
  have hOne : PEJ3WeightEncode.encode 1 = [true] := by decide
  rw [← hOne, generateWords_eq]
  rfl

theorem generateWords_framed (D M : Nat) :
    generateWords (PEJ3WeightEncode.encode D) M [true] =
      PEJ3PhysicalCoeffSeek.coefficientWords D M := by
  rw [generateWords_value_framed, PEJ3WeightEncode.encode_value]

theorem generateWords_canonical (d : List Bool) (k : Nat) (c : List Bool)
    (hc : PEJ3BinaryWidths.Canonical c) :
    ∀ w ∈ generateWords d k c, w.1 = false ∧ PEJ3BinaryWidths.Canonical w.2 := by
  induction k generalizing c with
  | zero =>
    intro w hw
    have h : w = (false, c) := by simpa [generateWords] using hw
    subst w
    exact ⟨rfl, hc⟩
  | succ k ih =>
    intro w hw
    simp only [generateWords] at hw
    rcases List.mem_cons.mp hw with rfl | ht
    · exact ⟨rfl, hc⟩
    · exact ih _ (advance_canonical _ _ _) w ht

open PEJ3PhysicalCoeffSeek (Initialization Result initializeWords initializeTable
  coefficientWords tableCursor seekRead framedResult)
open PEJ3ScoreTape (encodeRows)

/-- Write the generated words into the one shared tape, then return its
origin cursor. Every later lookup can reuse this tape. -/
def build (d : List Bool) (M : Nat) : Initialization :=
  initializeWords (generateWords d M [true])

theorem generateWords_decode (d : List Bool) (M : Nat) :
    (generateWords d M [true]).map decodeSigned = PEJ3WeightHornerMeter.table (value d) M := by
  rw [generateWords_value_framed, PEJ3PhysicalCoeffSeek.coefficientWords_decode]

/-- The complete generated tape and movement counters agree with the
reference initialization, even for padded denominator inputs. -/
theorem build_framed (d : List Bool) (M : Nat) :
    build d M = initializeTable (value d) M := by
  rw [build, generateWords_value_framed, initializeTable]

theorem build_layout (d : List Bool) (M : Nat) :
    let words := generateWords d M [true]
    let S := (encodeRows words).length
    build d M = ⟨tableCursor words [] [], S+2, S+2, S+2⟩ :=
  PEJ3PhysicalCoeffSeek.initializeWords_framed _

theorem build_seekRead (d : List Bool) (M m : Nat) (hm : m ≤ M) :
    seekRead M m (build d M).tape = some (framedResult (value d) M m [] []) := by
  rw [build_framed, PEJ3PhysicalCoeffSeek.seekRead_initialized _ _ _ hm]

theorem build_seekRead_matches (d : List Bool) (M m : Nat) (hm : m ≤ M) {r : Result}
    (hr : seekRead M m (build d M).tape = some r) :
    r.tape = (build d M).tape ∧
      (r.seed, r.coefficients) = PEJ3WeightBitCost.retainedBits (value d) M m ∧
      (r.seed :: r.coefficients).map decodeSigned =
        (PEJ3WeightHornerMeter.seek (M-m) (PEJ3WeightHornerMeter.table (value d) M)).1 ∧
      r.coefficients.length = m := by
  rw [build_framed] at hr ⊢
  exact PEJ3PhysicalCoeffSeek.seekRead_matches _ _ _ hm hr

theorem build_seekRead_horner (d : List Bool) (M m : Nat) (hm : m ≤ M) (score : SignedWord)
    {r : Result} (hr : seekRead M m (build d M).tape = some r) :
    decodeSigned (PEJ3WeightBitCost.scanBits score r.seed r.coefficients) =
      (PEJ3WeightHornerMeter.fromTable (decodeSigned score) (M-m)
        (PEJ3WeightHornerMeter.table (value d) M)).1 := by
  rw [build_framed] at hr
  exact (PEJ3PhysicalCoeffSeek.seekRead_horner _ _ _ hm score hr).2

private theorem frameSeed (D M m : Nat) :
    (framedResult D M m [] []).seed = encodeSigned (PEJ3Horner.seed D M (M-m)) := by
  change ((coefficientWords D M).drop (M-m)).headD (encodeSigned 0) = _
  rw [List.headD_eq_head?_getD, List.head?_drop,
    PEJ3PhysicalCoeffSeek.coefficientWords_entry D M (M-m) (Nat.sub_le _ _)]
  rfl

theorem build_seed (d : List Bool) (M m : Nat) (hm : m ≤ M) :
    (seekRead M m (build d M).tape).map Result.seed =
      some (encodeSigned (PEJ3Horner.seed (value d) M (M-m))) := by
  rw [build_seekRead d M m hm]
  simp only [Option.map_some, frameSeed]

/-- Lookup at degree zero reads the full common denominator c_0, using
the same tape and cursor as the Horner lookups. -/
theorem build_denominator (d : List Bool) (M : Nat) :
    (seekRead M 0 (build d M).tape).map Result.seed =
      some (encodeSigned (PEJ3TaylorBits.commonDen (value d) M : Int)) := by
  rw [build_seed d M 0 (Nat.zero_le _), Nat.sub_zero]
  have hLast := PEJ3WeightHornerMeter.table_last (value d) M
  rw [List.getLast?_eq_getElem?, PEJ3WeightHornerMeter.table_length, Nat.add_sub_cancel,
    PEJ3WeightHornerMeter.table_entry (value d) M M le_rfl] at hLast
  rw [Option.some.inj hLast]

theorem build_denominator_value (d : List Bool) (M : Nat) :
    (seekRead M 0 (build d M).tape).map (fun r => decodeSigned r.seed) =
      some (PEJ3TaylorBits.commonDen (value d) M : Int) := by
  change ((seekRead M 0 (build d M).tape).map (decodeSigned ∘ Result.seed)) = _
  rw [← Option.map_map, build_denominator d M]
  exact congrArg some (PEJ3ScoreBitInput.encodeSigned_value _)

/-- Per-step intermediate width and modeled circuit visits. The two
widths are measured on the raw shift-and-add outputs before trimming. -/
structure StepCost where
  shortWidth : Nat
  rawWidth : Nat
  multiplyScans : Nat
  trimScans : Nat
  deriving DecidableEq, Repr

def StepCost.scans (cost : StepCost) : Nat := cost.multiplyScans + cost.trimScans

/-- Meter the same chain of actual words used by `generateWords`. The
denominator word is supplied. Host index control and index encoding are
outside this arithmetic meter. -/
def generateCosts (d : List Bool) : Nat → List Bool → List StepCost
  | 0, _ => []
  | k+1, c =>
    let index := encode (k+1)
    let raw := tableStepBits d index c
    ⟨raw.1.length, raw.2.length, tableStepBitScans d index c, trimBitsScans raw.2⟩ ::
      generateCosts d k (advance d index c)

def generateScans (d : List Bool) (M : Nat) (c : List Bool) : Nat :=
  ((generateCosts d M c).map StepCost.scans).sum

theorem generateCosts_length (d : List Bool) (M : Nat) (c : List Bool) :
    (generateCosts d M c).length = M := by
  induction M generalizing c with
  | zero => rfl
  | succ k ih => rw [generateCosts, List.length_cons, ih]

open PEJ3TaylorBits (denominatorBits)
open PEJ3WeightBitCost (tableBudget tableStepBits_width)

/-- Every emitted magnitude fits the canonical table width, including the
last coefficient used as the shared denominator. -/
theorem generateWords_width {d : List Bool} {M L : Nat}
    (hD : 0 < value d) (hd : value d ≤ 2^L) :
    ∀ w ∈ generateWords d M [true], w.2.length ≤ denominatorBits L M+1 := by
  rw [generateWords_value_framed]
  intro w hw
  exact PEJ3PhysicalCoeffSeek.coefficientWords_word_width hD hd hw

private theorem coefficientValue_le {D M L : Nat} {c : List Bool}
    (hD : 0 < D) (hd : D ≤ 2^L) (hmem : (false, c) ∈ coefficientWords D M) :
    value c ≤ 2^denominatorBits L M := by
  rw [coefficientWords, List.mem_map] at hmem
  obtain ⟨z, hz, hword⟩ := hmem
  have hdec : z = (value c : Int) := by
    rw [← PEJ3ScoreBitInput.encodeSigned_value z, hword]
    rfl
  have hwidth := PEJ3WeightHornerMeter.table_word_width hD hd hz
  simpa only [hdec, Int.natAbs_natCast] using hwidth

/-- Each loop step multiplies two short words first, then uses the actual
short product on the long coefficient. Trimming visits every bit of the
raw second product once. -/
theorem stepCost_bounds (d k c : List Bool) (L M : Nat)
    (hdCan : Canonical d) (hkCan : Canonical k) (hcCan : Canonical c)
    (hd : value d ≤ 2^L) (hk : value k ≤ M+1) (hc : value c ≤ 2^denominatorBits L M) :
    let raw := tableStepBits d k c
    let S := L+1+2*(Nat.clog 2 (M+1)+1)
    let B := denominatorBits L M+1
    raw.1.length ≤ S ∧ raw.2.length ≤ B+2*S ∧
      tableStepBitScans d k c ≤ tableBudget L M ∧ trimBitsScans raw.2 = raw.2.length := by
  obtain ⟨hshort, hraw, hmul⟩ := tableStepBits_width d k c L M hdCan hkCan hcCan hd hk hc
  exact ⟨hshort, hraw, hmul, (trimBits_spec (tableStepBits d k c).2).2.2.2⟩

private theorem generateCosts_bounds_from {d : List Bool} {M L : Nat}
    (hdCan : Canonical d) (hD : 0 < value d) (hd : value d ≤ 2^L)
    (k : Nat) (c : List Bool) (hk : k ≤ M) (hc : Canonical c)
    (hwords : ∀ w ∈ generateWords d k c, w ∈ coefficientWords (value d) M) :
    let S := L+1+2*(Nat.clog 2 (M+1)+1)
    let B := denominatorBits L M+1
    ∀ cost ∈ generateCosts d k c, cost.shortWidth ≤ S ∧ cost.rawWidth ≤ B+2*S ∧
      cost.multiplyScans ≤ tableBudget L M ∧ cost.trimScans = cost.rawWidth := by
  dsimp only
  induction k generalizing c with
  | zero => simp [generateCosts]
  | succ k ih =>
    intro cost hcost
    simp only [generateCosts, List.mem_cons] at hcost
    rcases hcost with rfl | htail
    · have hmem : (false, c) ∈ coefficientWords (value d) M :=
        hwords _ (List.mem_cons_self ..)
      exact stepCost_bounds d (encode (k+1)) c L M hdCan (encode_canonical _) hc
        hd (by rw [encode_value]; omega) (coefficientValue_le hD hd hmem)
    · apply ih (advance d (encode (k+1)) c) (by omega) (advance_canonical _ _ _) _ _ htail
      intro w hw
      exact hwords w (List.mem_cons_of_mem _ hw)

theorem generateCosts_bounds {d : List Bool} {M L : Nat}
    (hdCan : Canonical d) (hD : 0 < value d) (hd : value d ≤ 2^L) :
    let S := L+1+2*(Nat.clog 2 (M+1)+1)
    let B := denominatorBits L M+1
    ∀ cost ∈ generateCosts d M [true], cost.shortWidth ≤ S ∧ cost.rawWidth ≤ B+2*S ∧
      cost.multiplyScans ≤ tableBudget L M ∧ cost.trimScans = cost.rawWidth := by
  have hOne : Canonical [true] := Or.inr ⟨[], rfl⟩
  apply generateCosts_bounds_from hdCan hD hd M [true] le_rfl hOne
  rw [generateWords_value_framed]
  intro _ hw
  exact hw

private theorem sumScans_le (costs : List StepCost) (budget : Nat)
    (h : ∀ cost ∈ costs, cost.scans ≤ budget) :
    (costs.map StepCost.scans).sum ≤ costs.length * budget := by
  induction costs with
  | nil => simp
  | cons cost tail ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (tail.length * budget) budget]
    exact Nat.add_le_add (h _ (List.mem_cons_self ..))
      (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

theorem generateScans_le {d : List Bool} {M L : Nat}
    (hdCan : Canonical d) (hD : 0 < value d) (hd : value d ≤ 2^L) :
    let S := L+1+2*(Nat.clog 2 (M+1)+1)
    let B := denominatorBits L M+1
    generateScans d M [true] ≤ M * (tableBudget L M+B+2*S) := by
  let costs := generateCosts d M [true]
  let budget := tableBudget L M + (denominatorBits L M+1) +
    2*(L+1+2*(Nat.clog 2 (M+1)+1))
  have hEach (cost : StepCost) (hcost : cost ∈ costs) : cost.scans ≤ budget := by
    obtain ⟨_, hraw, hmul, htrim⟩ := generateCosts_bounds hdCan hD hd cost hcost
    dsimp only [StepCost.scans, budget]
    omega
  have h := sumScans_le costs budget hEach
  rw [show costs.length = M from generateCosts_length d M [true]] at h
  exact h

/-- The arithmetic meter is separate from the writer, whose three
counts record actual frame writes and adjacent head moves. -/
theorem build_cost {d : List Bool} {M L : Nat}
    (hdCan : Canonical d) (hD : 0 < value d) (hd : value d ≤ 2^L) :
    let S := L+1+2*(Nat.clog 2 (M+1)+1)
    let B := denominatorBits L M+1
    let frameBudget := (M+1)*(B+2)+2
    generateScans d M [true] ≤ M*(tableBudget L M+B+2*S) ∧
      (build d M).writes ≤ frameBudget ∧ (build d M).writeMoves ≤ frameBudget ∧
      (build d M).rewindMoves ≤ frameBudget := by
  refine ⟨generateScans_le hdCan hD hd, ?_⟩
  rw [build_framed]
  have h := PEJ3PhysicalCoeffSeek.table_frame_bound (M := M) hD hd
  dsimp only at h ⊢
  have hB : denominatorBits L M+1+2 = denominatorBits L M+3 := by omega
  rw [hB]
  exact h

#print axioms encode_value_canonical
#print axioms trimBits_eq_encode
#print axioms advance_eq_encode
#print axioms advance_value
#print axioms advance_canonical
#print axioms advance_scans_le
#print axioms generateWords_eq
#print axioms generateWords_value_framed
#print axioms generateWords_framed
#print axioms generateWords_canonical
#print axioms generateWords_decode
#print axioms build_framed
#print axioms build_layout
#print axioms build_seekRead
#print axioms build_seekRead_matches
#print axioms build_seekRead_horner
#print axioms build_seed
#print axioms build_denominator
#print axioms build_denominator_value
#print axioms generateCosts_length
#print axioms generateWords_width
#print axioms stepCost_bounds
#print axioms generateCosts_bounds
#print axioms generateScans_le
#print axioms build_cost

section Checks

#guard generateWords (encode 3) 0 [true] = [(false, [true])]
#guard (build (encode 3) 0).writes = 5
#guard (seekRead 1 0 (build (encode 3) 1).tape).map (fun r => decodeSigned r.seed) = some 3
#guard (generateWords (encode 1) 3 [true]).map decodeSigned = [1, 3, 6, 6]
#guard generateWords [false, false] 2 [true] = [(false, [true]), (false, []), (false, [])]
#guard (seekRead 2 0 (build [] 2).tape).map Result.seed = some (false, [])
#guard (generateWords [true, true, false, false] 3 [true]).map decodeSigned = [1, 9, 54, 162]
#guard (seekRead 3 2 (build (encode 3) 3).tape).map (fun r =>
    (decodeSigned (PEJ3WeightBitCost.scanBits (encodeSigned (-2)) r.seed r.coefficients),
      r.moves.forward, r.moves.rewind)) = some (90, 28, 28)
#guard (generateCosts (encode 3) 3 [true]).all (fun cost => cost.trimScans == cost.rawWidth)

end Checks

end CoconutDecember.PEJ3PhysicalTableBuild
