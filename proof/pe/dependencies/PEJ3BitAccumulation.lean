import PEJ3BitLift
import PEJ3BitMultiply
import PEJ3BitReduce
import PEJ3BitDivision

/-! Bit-stream replay from pre-encoded J.3 weight and value factors to
the final signed grid word, using the already verified divider. -/
namespace CoconutDecember.PEJ3BitAccumulation

open scoped BigOperators
open PEJ3BitSubtract PEJ3BitLift PEJ3BitMultiply PEJ3BitReduce PEJ3BitDivision
open I10 J2 J3 J5

def prepareRow (row : FactorRow) : Entry :=
  ⟨row.weight, row.negative, mul row.weight (lift row.liftZeros row.valueMagnitude)⟩

def prepareRows (rows : List FactorRow) : List Entry := rows.map prepareRow

def summed (rows : List FactorRow) : Result := reduce (prepareRows rows)

/-- Form both sums and consume the resulting binary words directly in
the existing Boolean divider. The two shift inputs are unary streams. -/
def runRowsBits (rows : List FactorRow) (gridZeros valueZeros : List Unit) :
    Bool × List Bool :=
  let out := summed rows
  divideGridBits out.negative out.magnitude out.mass gridZeros valueZeros

def readRows (rows : List FactorRow) (gridZeros valueZeros : List Unit) : ℚ :=
  let out := runRowsBits rows gridZeros valueZeros
  (signedWord out.1 out.2 : ℚ)/(2:ℚ)^gridZeros.length

/-- One row setup event reads the fixed factor record, followed by the
visits for writing the lifted word and the shift-add product. -/
def factorScans (row : FactorRow) : ℕ :=
  1 + liftScans row.liftZeros row.valueMagnitude +
    mulScans row.weight (lift row.liftZeros row.valueMagnitude)

def accumulationScans (rows : List FactorRow) : ℕ :=
  (rows.map factorScans).sum + reduceScans (prepareRows rows)

/-- The monitor's integer arithmetic is separate from the Boolean
data path. Its units agree with the preceding divider checkpoint. -/
def rowScans (rows : List FactorRow) (gridZeros valueZeros : List Unit) : ℕ :=
  let out := summed rows
  accumulationScans rows +
    gridScans out.negative out.magnitude out.mass gridZeros valueZeros

def massOf (rows : List FactorRow) : ℕ := (rows.map FactorRow.weightValue).sum

def numeratorOf (rows : List FactorRow) : ℤ :=
  (rows.map fun row => (row.weightValue:ℤ)*row.valueCode).sum

theorem prepareRow_signed (row : FactorRow) :
    (prepareRow row).signedProduct = (row.weightValue : ℤ)*row.valueCode := by
  unfold prepareRow Entry.signedProduct FactorRow.weightValue FactorRow.valueCode signedWord
  dsimp only
  rw [mul_value, Nat.cast_mul]
  cases row.negative <;> simp [mul_neg]

theorem summed_spec (rows : List FactorRow) :
    value (summed rows).mass = massOf rows ∧ (summed rows).code = numeratorOf rows := by
  have h := reduce_spec (prepareRows rows)
  have hm : massTotal (prepareRows rows) = massOf rows := by
    unfold massTotal prepareRows massOf
    rw [List.map_map]
    rfl
  have hn : signedTotal (prepareRows rows) = numeratorOf rows := by
    simp only [prepareRows, signedTotal, numeratorOf, List.map_map, Function.comp_def, prepareRow_signed]
  exact ⟨h.1.trans hm, h.2.trans hn⟩

theorem readRows_spec (rows : List FactorRow) (g S : List Unit) (hMass : 0 < massOf rows) :
    readRows rows g S =
      ((⌊((2:ℚ)^g.length * (numeratorOf rows : ℚ)) /
        ((massOf rows:ℚ)*(2:ℚ)^S.length)⌋:ℤ):ℚ)/(2:ℚ)^g.length := by
  let out := summed rows
  obtain ⟨hm, hn⟩ := summed_spec rows
  have hp : 0 < value out.mass := hm ▸ hMass
  unfold readRows runRowsBits
  rw [divideGridBits_eq]
  change ((divideGrid out.negative out.magnitude out.mass g S).value:ℚ) / (2:ℚ)^g.length = _
  rw [divideGrid_value _ _ _ _ _ hp]
  change ((⌊(2:ℚ)^g.length * (out.code:ℚ) /
    ((value (summed rows).mass:ℚ)*(2:ℚ)^S.length)⌋:ℤ):ℚ) / (2:ℚ)^g.length = _
  rw [hn, hm]


private theorem sum_ofFn_eq {α : Type*} [AddCommMonoid α] {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).sum = ∑ j, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

theorem summed_finite {n : ℕ} (factor : Fin n → FactorRow) :
    value (summed (List.ofFn factor)).mass = ∑ j, (factor j).weightValue ∧
      (summed (List.ofFn factor)).code = ∑ j, ((factor j).weightValue:ℤ)*(factor j).valueCode := by
  simpa only [massOf, numeratorOf, List.map_ofFn, Function.comp_def, sum_ofFn_eq] using
    summed_spec (List.ofFn factor)

/-- A zero value changes only the positive mass. In particular, a
maximum-score zero value with the common numerator W adds W itself. -/
theorem zero_value_preserves_numerator (row : FactorRow) (rows : List FactorRow)
    (hzero : row.valueCode = 0) :
    value (summed (row::rows)).mass = row.weightValue + value (summed rows).mass ∧
      (summed (row::rows)).code = (summed rows).code := by
  simp [(summed_spec (row::rows)).1, (summed_spec (row::rows)).2,
    (summed_spec rows).1, (summed_spec rows).2, massOf, numeratorOf, hzero]

variable {n d : ℕ}

/-- Bit factors carry the actual clipped weights at one common
denominator. Each lane uses the same weights and its own signed values. -/
theorem readRows_matches_head (τ V : ℚ) (scores : Fin (n+1) → ℚ)
    (values : Fin (n+1) → Fin d → ℚ) (W : ℕ) (hW : 0 < W)
    (weight : Fin (n+1) → List Bool) (factor : Fin d → Fin (n+1) → FactorRow)
    (g S : List Unit)
    (hw : ∀ j, expWeights (rationalExp (exponentialBits (n+1) τ V)) scores j =
      (value (weight j):ℚ)/(W:ℚ))
    (hf : ∀ k j, (factor k j).weight = weight j)
    (hv : ∀ j k, values j k = (factor k j).valueAt S.length)
    (hg : g.length = vectorBits d τ) (k : Fin d) :
    readRows (List.ofFn (factor k)) g S = rationalHead rationalExp τ V scores values k := by
  let rows := List.ofFn (factor k)
  let out := summed rows
  let a : Fin (n+1) → ℤ := fun j => value (weight j)
  let v : Fin (n+1) → Fin d → ℤ := fun j k => (factor k j).valueCode
  obtain ⟨hm, hn⟩ := summed_finite (factor k)
  have hweights (j : Fin (n+1)) : (factor k j).weightValue = value (weight j) := by
    rw [FactorRow.weightValue, hf]
  have hMassZ : (value out.mass : ℤ) = PEJ3ReadBits.mass a Finset.univ := by
    change (value out.mass : ℤ) = ∑ j, a j
    rw [show value out.mass = ∑ j, (factor k j).weightValue from hm, Nat.cast_sum]
    simp only [hweights, a]
  have hMass : value out.mass = (PEJ3ReadBits.mass a Finset.univ).natAbs := by
    simpa only [Int.natAbs_natCast] using congrArg Int.natAbs hMassZ
  have hNum : signedWord out.negative out.magnitude =
      PEJ3ReadBits.weightedSum a (fun j => v j k) Finset.univ := by
    change out.code = _
    rw [show out.code = ∑ j, ((factor k j).weightValue:ℤ)*(factor k j).valueCode from hn]
    simp only [PEJ3ReadBits.weightedSum, hweights, a, v]
  change readGrid out.negative out.magnitude out.mass g S = _
  exact rationalHead_coordinate_eq τ V scores values W hW a v out.negative out.magnitude out.mass
    g S k (by simpa only [a, Int.cast_natCast] using hw) hv hNum hMass hg

/-- The inclusive cache written by the current head is also the cache
returned by replay. Bit products, signed sums and floor substitute for
the rational tail, once the supplied factors represent the actual values. -/
theorem certifiedHeadStep_bit_accum_eq {keys : ℕ} (bits : ℕ) (τ V : ℚ) (q : Fin keys → ℚ)
    (past : Fin n → KV keys d) (fresh : KV keys d) (W : ℕ) (hW : 0 < W)
    (weight : Fin (n+1) → List Bool) (factor : Fin d → Fin (n+1) → FactorRow)
    (g S : List Unit) :
    let stored := writeCache bits past fresh
    let scores := headRationalScores τ V q stored
    (∀ j, expWeights (rationalExp (exponentialBits (n+1) τ V)) scores j =
      (value (weight j):ℚ)/(W:ℚ)) →
    (∀ k j, (factor k j).weight = weight j) →
    (∀ j k, (stored j).value k = (factor k j).valueAt S.length) →
    g.length = vectorBits d τ →
    (stored, fun k => readRows (List.ofFn (factor k)) g S) =
      certifiedHeadStep bits τ V q past fresh := by
  dsimp only
  intro hw hf hv hg
  let stored := writeCache bits past fresh
  exact congrArg (fun coords => (stored, coords)) (funext fun k =>
    readRows_matches_head τ V (headRationalScores τ V q stored) (fun j => (stored j).value)
      W hW weight factor g S hw hf hv hg k)

/-- The per-row bound covers factor-field setup, the full value-grid
promotion, and all conditional shift-add visits. -/
theorem factorScans_le (row : FactorRow) (W V : ℕ)
    (hw : row.weight.length ≤ W) (hv : row.valueMagnitude.length+row.liftZeros.length ≤ V) :
    factorScans row ≤ 1+V+V*(W+2*V+4) := by
  obtain ⟨_, hl, hs⟩ := lift_spec row.liftZeros row.valueMagnitude
  have hlen := hl.le.trans hv
  have hc := mul_scans_le row.weight (lift row.liftZeros row.valueMagnitude)
  unfold factorScans
  rw [hs]
  exact Nat.add_le_add (Nat.add_le_add_left hv 1)
    (hc.trans (Nat.mul_le_mul hlen (by omega)))

private theorem map_sum_le {α : Type*} (xs : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (xs.length*B) B]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

def rowScanBound (N W V g S : ℕ) : ℕ :=
  let A := W+2*V+N
  N*(1+V+V*(W+2*V+4)) + (N*(2*A+1)+3*A+1) + scanBound (A+g) (A+S)

/-- Complete local count from the supplied factor stream to a rounded
coordinate. The reducer and divider bounds use the actual bit lengths,
including all zero writes introduced by the two specified grids. -/
theorem rowScans_le (rows : List FactorRow) (g S : List Unit) (W V : ℕ)
    (hMass : 0 < massOf rows)
    (hWidths : ∀ row ∈ rows, row.weight.length ≤ W ∧
      row.valueMagnitude.length+row.liftZeros.length ≤ V) :
    rowScans rows g S ≤ rowScanBound rows.length W V g.length S.length := by
  let entries := prepareRows rows
  let out := summed rows
  have hEntries : ∀ e ∈ entries, e.weight.length ≤ W+2*V ∧ e.product.length ≤ W+2*V := by
    intro e he
    change e ∈ rows.map prepareRow at he
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp he
    obtain ⟨hw, hv⟩ := hWidths row hrow
    have hl := (lift_spec row.liftZeros row.valueMagnitude).2.1.le.trans hv
    refine ⟨hw.trans (by omega), ?_⟩
    exact (mul_length_le row.weight (lift row.liftZeros row.valueMagnitude)).trans (by omega)
  obtain ⟨hD, hP, hReduce⟩ := reduce_width_scans entries (W+2*V) hEntries
  have hLen : entries.length = rows.length := List.length_map prepareRow
  rw [hLen] at hD hP hReduce
  have hp : 0 < value out.mass := (summed_spec rows).1 ▸ hMass
  have hDiv := (gridScans_le out.negative out.magnitude out.mass g S hp).trans <|
    scanBound_mono (Nat.add_le_add_right hP _) (Nat.add_le_add_right hD _)
  have hMap := map_sum_le rows factorScans (1+V+V*(W+2*V+4)) (fun row hr =>
    factorScans_le row W V (hWidths row hr).1 (hWidths row hr).2)
  exact Nat.add_le_add (Nat.add_le_add hMap hReduce) hDiv

/-- The actual clipped Taylor weights and mixed birth values admit
factors with the checked width budgets. This proves existence of the
factor words and the downstream count, with input-word production
outside that count. -/
theorem rationalHead_has_counted_accumulation (τ V : ℚ) (scores : Fin (n+1) → ℚ)
    (values : Fin (n+1) → Fin d → ℚ) (birth : Fin (n+1) → ℕ)
    (D scoreWidth S ρ : ℕ) (hD : 0 < D) (hDwidth : D ≤ 2^scoreWidth)
    (scoresInt : Fin (n+1) → ℤ)
    (hs : ∀ j, shiftScores scores j = (scoresInt j:ℚ)/(D:ℚ))
    (hbits : ∀ j k, ∃ z : ℤ, values j k = (z:ℚ)/(2:ℚ)^(birth j))
    (hb : ∀ j, birth j ≤ S)
    (hr : ∀ j k, |values j k| ≤ (2:ℚ)^ρ) :
    let b := exponentialBits (n+1) τ V
    let B := PEJ3TaylorBits.denominatorBits scoreWidth (6*b+2)
    let g := vectorBits d τ
    let gx := List.replicate g ()
    let sx := List.replicate S ()
    ∃ factor : Fin d → Fin (n+1) → FactorRow, ∀ k,
      readRows (List.ofFn (factor k)) gx sx = rationalHead rationalExp τ V scores values k ∧
      rowScans (List.ofFn (factor k)) gx sx ≤ rowScanBound (n+1) (B+1) (S+ρ+1) g S := by
  dsimp only
  let b := exponentialBits (n+1) τ V
  let M := 6*b+2
  let W := PEJ3TaylorBits.commonDen D M
  let B := PEJ3TaylorBits.denominatorBits scoreWidth M
  let g := vectorBits d τ
  let gx := List.replicate g ()
  let sx := List.replicate S ()
  have hW : 0 < W := PEJ3TaylorBits.commonDen_pos hD M
  have hWsize : W ≤ 2^B := PEJ3TaylorBits.commonDen_width hDwidth M
  obtain ⟨weight, hweight, hmax⟩ := exists_exp_weight_words b scores D M hD le_rfl scoresInt hs
  obtain ⟨factor, hfactor⟩ := exists_birth_factor_rows weight values birth S ρ hbits hb hr
  refine ⟨factor, fun k => ⟨?_, ?_⟩⟩
  · exact readRows_matches_head τ V scores values W hW weight factor gx sx
      (fun j => (hweight j).2.2) (fun lane j => (hfactor lane j).1)
      (by simpa only [sx, List.length_replicate] using fun j lane => (hfactor lane j).2.1)
      (List.length_replicate ..) k
  · have hMassEq : massOf (List.ofFn (factor k)) =
        ∑ j, (factor k j).weightValue := by
      simp only [massOf, List.map_ofFn, Function.comp_def, sum_ofFn_eq]
    obtain ⟨j, hj⟩ := shiftScores_exists_zero scores
    have hp : 0 < (factor k j).weightValue := by
      rw [FactorRow.weightValue, (hfactor k j).1, hmax j hj]
      exact hW
    have hMass : 0 < massOf (List.ofFn (factor k)) := by
      rw [hMassEq]
      exact hp.trans_le (Finset.single_le_sum (f := fun i => (factor k i).weightValue)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    have hwidth (row : FactorRow) (hrow : row ∈ List.ofFn (factor k)) :
        row.weight.length ≤ B+1 ∧ row.valueMagnitude.length+row.liftZeros.length ≤ S+ρ+1 := by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
      refine ⟨?_, ?_⟩
      · rw [(hfactor k j).1]
        exact PEJ3BinaryWidths.length_le_of_value_le_pow (hweight j).1
          ((hweight j).2.1.trans hWsize)
      · rw [← (lift_spec (factor k j).liftZeros (factor k j).valueMagnitude).2.1]
        exact (hfactor k j).2.2
    simpa only [gx, sx, List.length_replicate, List.length_ofFn] using
      rowScans_le (List.ofFn (factor k)) gx sx (B+1) (S+ρ+1) hMass hwidth

#print axioms prepareRow_signed
#print axioms summed_spec
#print axioms readRows_spec
#print axioms summed_finite
#print axioms zero_value_preserves_numerator
#print axioms readRows_matches_head
#print axioms certifiedHeadStep_bit_accum_eq
#print axioms factorScans_le
#print axioms rowScans_le
#print axioms rationalHead_has_counted_accumulation

end CoconutDecember.PEJ3BitAccumulation
