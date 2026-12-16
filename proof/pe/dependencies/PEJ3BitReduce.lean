import PEJ3BitAdd

/-! Reduction of nonnegative weight coefficients and signed product coefficients.
The two sign buckets keep the streaming loop to one product add per entry.
The data path uses only Boolean cell passes. -/

namespace CoconutDecember.PEJ3BitReduce

open PEJ3BitSubtract (digit value subtractBits subtract subtractCellCount
  subtract_spec subtract_underflow subtract_success)
open PEJ3BitAdd (add addScans add_value add_length_le add_scans)

structure Entry where
  weight : List Bool
  negative : Bool
  product : List Bool

def Entry.signedProduct (entry : Entry) : ℤ :=
  if entry.negative then -(value entry.product : ℤ) else (value entry.product : ℤ)

def massTotal (entries : List Entry) : ℕ :=
  (entries.map (fun e => value e.weight)).sum

def signedTotal (entries : List Entry) : ℤ :=
  (entries.map Entry.signedProduct).sum

structure Result where
  mass : List Bool
  negative : Bool
  magnitude : List Bool

def Result.code (r : Result) : ℤ :=
  if r.negative then -(value r.magnitude : ℤ) else (value r.magnitude : ℤ)

private structure Registers where
  mass : List Bool
  positive : List Bool
  negative : List Bool

private def Registers.code (r : Registers) : ℤ :=
  (value r.positive : ℤ) - (value r.negative : ℤ)

private def Registers.width (r : Registers) : ℕ :=
  max r.mass.length (max r.positive.length r.negative.length)

private def advance (r : Registers) (e : Entry) : Registers :=
  let mass := add r.mass e.weight
  if e.negative then ⟨mass, r.positive, add r.negative e.product⟩
  else ⟨mass, add r.positive e.product, r.negative⟩

private def loop (r : Registers) : List Entry → Registers
  | [] => r
  | e :: tail => loop (advance r e) tail

/-- Charge one entry visit, the mass pass, and the selected sign bucket pass.
A visit reads a constant number of cells and writes one result cell. -/
private def advanceScans (r : Registers) (e : Entry) : ℕ :=
  1 + addScans r.mass e.weight +
    addScans (if e.negative then r.negative else r.positive) e.product

private def loopScans (r : Registers) : List Entry → ℕ
  | [] => 0
  | e :: tail => advanceScans r e + loopScans (advance r e) tail

private theorem advance_value (r : Registers) (e : Entry) :
    value (advance r e).mass = value r.mass + value e.weight ∧
      (advance r e).code = r.code + e.signedProduct := by
  constructor
  · cases h : e.negative <;> simp [advance, h, add_value]
  · cases h : e.negative <;>
      simp [advance, Registers.code, Entry.signedProduct, h, add_value, Int.natCast_add] <;>
      omega

private theorem loop_value (r : Registers) (es : List Entry) :
    value (loop r es).mass = value r.mass + massTotal es ∧
      (loop r es).code = r.code + signedTotal es := by
  induction es generalizing r with
  | nil => simp [loop, massTotal, signedTotal]
  | cons e es ih =>
    obtain ⟨hm, hs⟩ := ih (advance r e)
    obtain ⟨hsm, hss⟩ := advance_value r e
    simp only [loop, massTotal, signedTotal, List.map_cons, List.sum_cons, hm, hs, hsm, hss,
      Nat.add_assoc, Int.add_assoc, and_self]

private def zeros : List Bool → List Bool
  | [] => []
  | _ :: bits => false :: zeros bits

private def align : List Bool → List Bool → List Bool × List Bool
  | [], ys => (zeros ys, ys)
  | x :: xs, [] => (x :: xs, zeros (x :: xs))
  | x :: xs, y :: ys =>
    let p := align xs ys
    (x :: p.1, y :: p.2)

private def alignScans : List Bool → List Bool → ℕ
  | [], ys => ys.length
  | x :: xs, [] => (x :: xs).length
  | _ :: xs, _ :: ys => alignScans xs ys + 1

private theorem zeros_spec (xs : List Bool) :
    (zeros xs).length = xs.length ∧ value (zeros xs) = 0 := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [zeros, List.length_cons, ih.1, value, digit, ih.2, Nat.mul_zero,
      Nat.add_zero, and_self]

private theorem align_spec (xs ys : List Bool) :
    let p := align xs ys
    p.1.length = max xs.length ys.length ∧ p.2.length = max xs.length ys.length ∧
      value p.1 = value xs ∧ value p.2 = value ys ∧
      alignScans xs ys = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil =>
    simp [align, alignScans, (zeros_spec ys).1, (zeros_spec ys).2, value]
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hz := zeros_spec (x :: xs)
      simp [align, alignScans, hz.1, hz.2, value]
    | cons y ys =>
      obtain ⟨hxl, hyl, hxv, hyv, hc⟩ := ih ys
      have hm : max (xs.length+1) (ys.length+1) = max xs.length ys.length+1 :=
        Nat.succ_max_succ _ _
      simp [align, alignScans, List.length_cons, value, hxl, hyl, hxv, hyv, hc, hm]

private def difference (xs ys : List Bool) : Bool × List Bool :=
  let p := align xs ys
  let test := subtractBits p.1 p.2 false
  if test.2 then (true, (subtractBits p.2 p.1 false).1) else (false, test.1)

/-- Charge the joint alignment pass, the first subtract pass, the reverse
pass when the first one borrows, and the sign-selection event. -/
private def differenceScans (xs ys : List Bool) : ℕ :=
  let p := align xs ys
  let test := subtractBits p.1 p.2 false
  alignScans xs ys + subtractCellCount p.1 p.2 +
    (if test.2 then subtractCellCount p.2 p.1 else 0) + 1

private theorem difference_spec (xs ys : List Bool) :
    let out := difference xs ys
    (if out.1 then -(value out.2 : ℤ) else (value out.2 : ℤ)) =
        (value xs : ℤ) - (value ys : ℤ) ∧
      out.2.length = max xs.length ys.length ∧
      differenceScans xs ys =
        2 * max xs.length ys.length + (if out.1 then max xs.length ys.length else 0) + 1 ∧
      differenceScans xs ys ≤ 3 * max xs.length ys.length + 1 := by
  let p := align xs ys
  obtain ⟨hxl, hyl, hxv, hyv, ha⟩ := align_spec xs ys
  have hl : p.1.length = p.2.length := hxl.trans hyl.symm
  have hf := subtract_spec p.1 p.2 false hl
  have hr := subtract_spec p.2 p.1 false hl.symm
  have hfv : (subtractBits p.1 p.2 false).1.length = max xs.length ys.length :=
    hf.1.trans hxl
  have hrv : (subtractBits p.2 p.1 false).1.length = max xs.length ys.length :=
    hr.1.trans hyl
  have hfc : subtractCellCount p.1 p.2 = max xs.length ys.length := hf.2.1.trans hxl
  have hrc : subtractCellCount p.2 p.1 = max xs.length ys.length := hr.2.1.trans hyl
  dsimp only
  change
    (if (difference xs ys).1 then -(value (difference xs ys).2 : ℤ)
      else (value (difference xs ys).2 : ℤ)) = _ ∧
      (difference xs ys).2.length = _ ∧ _ ∧ _
  by_cases h : (subtractBits p.1 p.2 false).2 = true
  · have hlt := (subtract_underflow p.1 p.2 false hl).mp h
    simp only [digit, Nat.add_zero] at hlt
    have hb : (subtractBits p.2 p.1 false).2 = false := by
      cases e : (subtractBits p.2 p.1 false).2
      · rfl
      · have he := (subtract_underflow p.2 p.1 false hl.symm).mp e
        simp only [digit, Nat.add_zero] at he
        omega
    have hv := subtract_success p.2 p.1 false hl.symm hb
    change value (subtractBits p.2 p.1 false).1 = value p.2 - (value p.1 + 0) at hv
    have hInt : -(value (subtractBits p.2 p.1 false).1 : ℤ) =
        (value xs : ℤ) - (value ys : ℤ) := by
      rw [hv, Nat.add_zero, Int.ofNat_sub (by omega : value p.1 ≤ value p.2), hxv, hyv]
      omega
    have he : difference xs ys = (true, (subtractBits p.2 p.1 false).1) := by
      change (if (subtractBits p.1 p.2 false).2 then
        (true, (subtractBits p.2 p.1 false).1) else
        (false, (subtractBits p.1 p.2 false).1)) = _
      rw [h]
      rfl
    have hc : differenceScans xs ys = 2 * max xs.length ys.length + max xs.length ys.length + 1 := by
      change alignScans xs ys + subtractCellCount p.1 p.2 +
        (if (subtractBits p.1 p.2 false).2 then subtractCellCount p.2 p.1 else 0) + 1 = _
      rw [ha, hfc, h, if_pos (rfl : true = true), hrc]
      omega
    rw [he, hc]
    simp only [if_true]
    exact ⟨hInt, hrv, True.intro, by omega⟩
  · have hb : (subtractBits p.1 p.2 false).2 = false := by
      cases e : (subtractBits p.1 p.2 false).2 <;> simp_all
    have hle : value p.2 ≤ value p.1 := by
      by_contra! hlt
      have he := (subtract_underflow p.1 p.2 false hl).mpr (by simpa [digit] using hlt)
      contradiction
    have hv := subtract_success p.1 p.2 false hl hb
    change value (subtractBits p.1 p.2 false).1 = value p.1 - (value p.2 + 0) at hv
    have hInt : (value (subtractBits p.1 p.2 false).1 : ℤ) =
        (value xs : ℤ) - (value ys : ℤ) := by
      rw [hv, Nat.add_zero, Int.ofNat_sub hle, hxv, hyv]
    have he : difference xs ys = (false, (subtractBits p.1 p.2 false).1) := by
      change (if (subtractBits p.1 p.2 false).2 then
        (true, (subtractBits p.2 p.1 false).1) else
        (false, (subtractBits p.1 p.2 false).1)) = _
      rw [hb]
      rfl
    have hc : differenceScans xs ys = 2 * max xs.length ys.length + 0 + 1 := by
      change alignScans xs ys + subtractCellCount p.1 p.2 +
        (if (subtractBits p.1 p.2 false).2 then subtractCellCount p.2 p.1 else 0) + 1 = _
      rw [ha, hfc, hb]
      simp
      omega
    rw [he, hc]
    simp only [Bool.false_eq_true, if_false]
    exact ⟨hInt, hfv, True.intro, by omega⟩

/-- Produce the integer words for the final signed division. Every
entry contributes its weight, including entries with a zero product. -/
def reduce (entries : List Entry) : Result :=
  let r := loop ⟨[], [], []⟩ entries
  let out := difference r.positive r.negative
  ⟨r.mass, out.1, out.2⟩

def reduceScans (entries : List Entry) : ℕ :=
  let empty : Registers := ⟨[], [], []⟩
  let r := loop empty entries
  loopScans empty entries + differenceScans r.positive r.negative

theorem reduce_spec (entries : List Entry) :
    value (reduce entries).mass = massTotal entries ∧
      (reduce entries).code = signedTotal entries := by
  let empty : Registers := ⟨[], [], []⟩
  let r := loop empty entries
  have h := loop_value empty entries
  have hsum : r.code = signedTotal entries := by simpa [r, empty, Registers.code, value] using h.2
  have hmass : value r.mass = massTotal entries := by simpa [r, empty, value] using h.1
  exact ⟨hmass, (difference_spec r.positive r.negative).1.trans hsum⟩

private theorem advance_width_scans (r : Registers) (e : Entry) (B : ℕ)
    (hr : r.width ≤ B) (hw : e.weight.length ≤ B) (hp : e.product.length ≤ B) :
    (advance r e).width ≤ B+1 ∧ advanceScans r e ≤ 2*(B+1)+1 := by
  have ⟨hm, hn⟩ := Nat.max_le.mp hr
  have ⟨hpos, hneg⟩ := Nat.max_le.mp hn
  have hadd (x y : List Bool) (hx : x.length ≤ B) (hy : y.length ≤ B) :
      (add x y).length ≤ B+1 :=
    Nat.le_trans (add_length_le _ _) (Nat.add_le_add_right (Nat.max_le.mpr ⟨hx, hy⟩) 1)
  have hMass := hadd r.mass e.weight hm hw
  have hPos := hadd r.positive e.product hpos hp
  have hNeg := hadd r.negative e.product hneg hp
  cases h : e.negative
  · constructor
    · simp only [advance, Registers.width, h, Bool.false_eq_true, if_false]
      exact Nat.max_le.mpr ⟨hMass, Nat.max_le.mpr ⟨hPos, by omega⟩⟩
    · simp only [advanceScans, h, Bool.false_eq_true, if_false, add_scans]
      omega
  · constructor
    · simp only [advance, Registers.width, h, if_true]
      exact Nat.max_le.mpr ⟨hMass, Nat.max_le.mpr ⟨by omega, hNeg⟩⟩
    · simp only [advanceScans, h, if_true, add_scans]
      omega

private theorem loop_width_scans (r : Registers) (es : List Entry) (B : ℕ)
    (hr : r.width ≤ B)
    (he : ∀ e ∈ es, e.weight.length ≤ B ∧ e.product.length ≤ B) :
    (loop r es).width ≤ B+es.length ∧
      loopScans r es ≤ es.length*(2*(B+es.length)+1) := by
  induction es generalizing r B with
  | nil => simpa [loop, loopScans] using hr
  | cons e es ih =>
    obtain ⟨hw, hp⟩ := he e (by simp)
    obtain ⟨hr', hc⟩ := advance_width_scans r e B hr hw hp
    have het : ∀ t ∈ es, t.weight.length ≤ B+1 ∧ t.product.length ≤ B+1 := by
      intro t ht
      obtain ⟨htw, htp⟩ := he t (by simp [ht])
      exact ⟨by omega, by omega⟩
    obtain ⟨hW, hC⟩ := ih (advance r e) (B+1) hr' het
    have hi : B+1+es.length = B+(e::es).length := by simp only [List.length_cons]; omega
    rw [hi] at hW hC
    constructor
    · exact hW
    · change advanceScans r e + loopScans (advance r e) es ≤ _
      have hC' : advanceScans r e ≤ 2*(B+(e::es).length)+1 := by
        simp only [List.length_cons]
        omega
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans (Nat.add_le_add hC' hC) (Nat.le_of_eq (Nat.add_comm _ _))

/-- At most two addition passes per entry, one joint alignment pass and
two subtract passes. Width permits the possible carry cell on each add. -/
theorem reduce_width_scans (entries : List Entry) (W : ℕ)
    (h : ∀ e ∈ entries, e.weight.length ≤ W ∧ e.product.length ≤ W) :
    (reduce entries).mass.length ≤ W+entries.length ∧
      (reduce entries).magnitude.length ≤ W+entries.length ∧
      reduceScans entries ≤ entries.length*(2*(W+entries.length)+1) + 3*(W+entries.length)+1 := by
  let empty : Registers := ⟨[], [], []⟩
  let r := loop empty entries
  obtain ⟨hW, hC⟩ := loop_width_scans empty entries W
    (show 0 ≤ W from Nat.zero_le _) h
  have hr : r.width ≤ W+entries.length := hW
  obtain ⟨hm, hn⟩ := Nat.max_le.mp hr
  have hMag := (difference_spec r.positive r.negative).2.1
  have hDiff := (difference_spec r.positive r.negative).2.2.2
  refine ⟨hm, ?_, ?_⟩
  · change (difference r.positive r.negative).2.length ≤ _
    rw [hMag]
    exact hn
  · change loopScans empty entries + differenceScans r.positive r.negative ≤ _
    have hh : differenceScans r.positive r.negative ≤ 3*(W+entries.length)+1 := by omega
    simpa only [Nat.add_assoc] using Nat.add_le_add hC hh

#print axioms reduce_spec
#print axioms reduce_width_scans

end CoconutDecember.PEJ3BitReduce
