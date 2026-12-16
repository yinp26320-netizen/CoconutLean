import PEJ3QueryWidth
import PEJ3KeyWidth
import PEJ3ScoreInput

/-! Operand exponents for the existing J.3 score generator. A bound
`x ≤ 2^L` allows `L+1` bits of magnitude, including the endpoint.
These widths do not charge the host integer or rational operations. -/
namespace CoconutDecember.PEJ3ScoreWidth

open scoped BigOperators
open I10 PEJ3BornWords PEJ3ScoreBits PEJ3ScoreInput

def queryNumExp (k qNum qDen : ℕ) : ℕ := qNum + (k-1)*qDen

def denExp (k qDen sDen S : ℕ) : ℕ := sDen + (k*qDen + S)

def dotExp (k qNum qDen keyExp S : ℕ) : ℕ :=
  queryNumExp k qNum qDen + (S+keyExp) + Nat.clog 2 k

def rawExp (k qNum qDen sNum keyExp S : ℕ) : ℕ :=
  sNum + dotExp k qNum qDen keyExp S

def hornerExp (k qNum qDen sNum sDen keyExp S : ℕ) : ℕ :=
  max (denExp k qDen sDen S) (rawExp k qNum qDen sNum keyExp S + 1)

/-- The score denominator's actual inner product, before multiplication
by the supplied scale denominator. -/
theorem query_dyadic_den_le {k qDen : ℕ} (q : Fin k → ℚ) (S : ℕ)
    (hq : ∀ l, (q l).den ≤ 2^qDen) :
    PEJ3QueryGrid.denominator q * 2^S ≤ 2^(k*qDen+S) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (PEJ3QueryWidth.denominator_le q hq)

theorem denominator_le {n k d qDen sDen : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ)
    (hq : ∀ l, (q l).den ≤ 2^qDen) (he : scale.den ≤ 2^sDen) :
    (scoreGrid q scale stored birth).denominator ≤ 2^(denExp k qDen sDen (commonGrid birth)) := by
  change scale.den * (PEJ3QueryGrid.denominator q * 2^(commonGrid birth)) ≤ _
  rw [denExp, pow_add]
  exact Nat.mul_le_mul he (query_dyadic_den_le q _ hq)

/-- The multiplication of the query factor by the signed key
numerator on that record's original birth grid. -/
theorem born_term_le {N k d qNum qDen K : ℕ} (q : Fin k → ℚ)
    (stored : Fin N → KV k d) (birth : Fin N → ℕ)
    (hgrid : ∀ j, OnKVGrid (birth j) (stored j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (j : Fin N) (l : Fin k) (hkey : |(stored j).key l| ≤ (2 : ℚ)^K) :
    (PEJ3QueryGrid.numerator q l * keyNum birth stored j l).natAbs ≤
      2^(queryNumExp k qNum qDen+(birth j+K)) := by
  rw [Int.natAbs_mul, pow_add]
  exact Nat.mul_le_mul (PEJ3QueryWidth.numerator_natAbs_le q hn hd l)
    (PEJ3KeyWidth.keyNum_natAbs_le birth stored hgrid j l K hkey)

/-- All exact partial dot sums in any enumeration of the head lanes.
The inequality uses magnitudes even when terms cancel. -/
theorem born_dot_subset_le {N k d qNum qDen K : ℕ} (q : Fin k → ℚ)
    (stored : Fin N → KV k d) (birth : Fin N → ℕ)
    (hgrid : ∀ j, OnKVGrid (birth j) (stored j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (j : Fin N) (hkey : ∀ l, |(stored j).key l| ≤ (2 : ℚ)^K) (lanes : Finset (Fin k)) :
    (∑ l ∈ lanes, PEJ3QueryGrid.numerator q l * keyNum birth stored j l).natAbs ≤
      2^(dotExp k qNum qDen K (birth j)) := by
  let E := queryNumExp k qNum qDen+(birth j+K)
  have hc : lanes.card ≤ k := by
    calc
      lanes.card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp
  have hp : k ≤ 2^(Nat.clog 2 k) := Nat.le_pow_clog (by decide) _
  calc
    _ ≤ ∑ l ∈ lanes, (PEJ3QueryGrid.numerator q l * keyNum birth stored j l).natAbs :=
      Int.natAbs_sum_le _ _
    _ ≤ ∑ _l ∈ lanes, 2^E :=
      Finset.sum_le_sum fun l _ => born_term_le q stored birth hgrid hn hd j l (hkey l)
    _ = lanes.card * 2^E := by simp
    _ ≤ 2^(Nat.clog 2 k) * 2^E := Nat.mul_le_mul_right _ (hc.trans hp)
    _ = _ := by simp only [dotExp, ← pow_add, E]; congr 1; ac_rfl

/-- The actual evaluator aligns the completed dot product just once.
The temporary shift has exponent `S - birth j`. -/
theorem aligned_dot_le {N k d qNum qDen K : ℕ} (q : Fin k → ℚ)
    (stored : Fin N → KV k d) (birth : Fin N → ℕ)
    (hgrid : ∀ j, OnKVGrid (birth j) (stored j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (j : Fin N) (hkey : ∀ l, |(stored j).key l| ≤ (2 : ℚ)^K)
    (S : ℕ) (hb : birth j ≤ S) :
    (alignedDot (PEJ3QueryGrid.numerator q) (keyNum birth stored j) S (birth j)).natAbs ≤
      2^(dotExp k qNum qDen K S) := by
  simp only [alignedDot, liftKey, Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl]
  calc
    _ ≤ 2^(dotExp k qNum qDen K (birth j)) * 2^(S-birth j) :=
      Nat.mul_le_mul_right _ (born_dot_subset_le q stored birth hgrid hn hd j hkey Finset.univ)
    _ = _ := by
      rw [← pow_add]
      congr 1
      unfold dotExp
      omega

theorem raw_le {n k d qNum qDen sNum K : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, OnKVGrid (birth j) (stored j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (hg : scale.num.natAbs ≤ 2^sNum) (j : Fin (n+1))
    (hkey : ∀ l, |(stored j).key l| ≤ (2 : ℚ)^K) :
    ((scoreGrid q scale stored birth).raw j).natAbs ≤
      2^(rawExp k qNum qDen sNum K (commonGrid birth)) := by
  simp only [scoreGrid, Vector.getElem_ofFn, rawExp, Int.natAbs_mul, pow_add]
  exact Nat.mul_le_mul hg (aligned_dot_le q stored birth hgrid hn hd j hkey _
    (birth_le_common birth j))

/-- A uniform exponent for the original signed scores and their
inclusive maximum, and one extra bit of exponent for the shifts. -/
theorem scoreGrid_widths {n k d qNum qDen sNum sDen K : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, OnKVGrid (birth j) (stored j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (hg : scale.num.natAbs ≤ 2^sNum) (he : scale.den ≤ 2^sDen)
    (hkey : ∀ j l, |(stored j).key l| ≤ (2 : ℚ)^K) :
    let grid := scoreGrid q scale stored birth
    let A := rawExp k qNum qDen sNum K grid.commonBirth
    grid.denominator ≤ 2^(denExp k qDen sDen grid.commonBirth) ∧
      (∀ j, (grid.raw j).natAbs ≤ 2^A) ∧
      (PEJ3IntegerShift.maxScore grid.raw).natAbs ≤ 2^A ∧
      (∀ j, (grid.shifted j).natAbs ≤ 2^(A+1)) := by
  let grid := scoreGrid q scale stored birth
  let A := rawExp k qNum qDen sNum K grid.commonBirth
  have hr : ∀ j, (grid.raw j).natAbs ≤ 2^A := fun j =>
    raw_le q scale stored birth hgrid hn hd hg j (hkey j)
  refine ⟨denominator_le q scale stored birth hd he, hr, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := PEJ3IntegerShift.maxScore_attained grid.raw
    change (PEJ3IntegerShift.maxScore grid.raw).natAbs ≤ 2^A
    rw [← hj]
    exact hr j
  · intro j
    exact PEJ3IntegerShift.shift_width grid.raw A hr j

/-- Transfer the actual generated denominator and shifted score to the
existing common-denominator Horner implementation. The statement
includes the packed accumulator returned by its sequential table read. -/
theorem scoreGrid_horner_width {n k d qNum qDen sNum sDen K : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, OnKVGrid (birth j) (stored j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (hg : scale.num.natAbs ≤ 2^sNum) (he : scale.den ≤ 2^sDen)
    (hkey : ∀ j l, |(stored j).key l| ≤ (2 : ℚ)^K)
    (j : Fin (n+1)) (M m : ℕ) (hm : m ≤ M) :
    let grid := scoreGrid q scale stored birth
    let L := hornerExp k qNum qDen sNum sDen K grid.commonBirth
    grid.denominator ≤ 2^L ∧ (grid.shifted j).natAbs ≤ 2^L ∧
      PEJ3TaylorBits.commonDen grid.denominator M ≤ 2^(PEJ3TaylorBits.denominatorBits L M) ∧
      (PEJ3WeightHornerMeter.fromTable (grid.shifted j) (M-m)
        (PEJ3WeightHornerMeter.table grid.denominator M)).1.natAbs ≤
          2^(PEJ3TaylorBits.prefixBits L M) := by
  let grid := scoreGrid q scale stored birth
  let L := hornerExp k qNum qDen sNum sDen K grid.commonBirth
  obtain ⟨hD, _, _, ha⟩ := scoreGrid_widths q scale stored birth hgrid hn hd hg he hkey
  have hD' : grid.denominator ≤ 2^L :=
    hD.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have ha' : (grid.shifted j).natAbs ≤ 2^L :=
    (ha j).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  refine ⟨hD', ha', PEJ3TaylorBits.commonDen_width hD' M, ?_⟩
  change (PEJ3WeightHornerMeter.fromTable (grid.shifted j) (M-m)
    (PEJ3WeightHornerMeter.table grid.denominator M)).1.natAbs ≤ _
  rw [PEJ3WeightHornerMeter.fromTable_eq _ _ _ _ hm, PEJ3Horner.numerator_eq_prefix _ _ _ _ hm]
  exact PEJ3TaylorBits.prefixNumerator_width _ ha' hD' (by omega)

/-- Instantiate the input-width certificate at the same inclusive write
and birth-grid append used by the proved-equivalent head entry. The
scale's numerator and denominator bounds are explicit inputs. -/
theorem written_horner_operands {n k d qNum qDen sNum sDen K : ℕ} (bits : ℕ)
    (q : Fin k → ℚ) (scale : ℚ) (past : Fin n → KV k d) (fresh : KV k d)
    (oldBirth : Fin n → ℕ) (hold : ∀ j, OnKVGrid (oldBirth j) (past j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (hg : scale.num.natAbs ≤ 2^sNum) (he : scale.den ≤ 2^sDen)
    (hkey : ∀ j l, |(writeCache bits past fresh j).key l| ≤ (2 : ℚ)^K) :
    let grid := scoreGrid q scale (writeCache bits past fresh) (writeBirths bits oldBirth)
    let L := hornerExp k qNum qDen sNum sDen K grid.commonBirth
    0 < grid.denominator ∧ grid.denominator ≤ 2^L ∧
      ∀ j, (grid.shifted j).natAbs ≤ 2^L := by
  let stored := writeCache bits past fresh
  let birth := writeBirths bits oldBirth
  have hgrid := writeCache_onGrid bits oldBirth past fresh hold
  obtain ⟨hD, _, _, hs⟩ := scoreGrid_widths q scale stored birth hgrid hn hd hg he hkey
  exact ⟨scoreGrid_den_pos q scale stored birth,
    hD.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)),
    fun j => (hs j).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))⟩

#print axioms query_dyadic_den_le
#print axioms denominator_le
#print axioms born_term_le
#print axioms born_dot_subset_le
#print axioms aligned_dot_le
#print axioms raw_le
#print axioms scoreGrid_widths
#print axioms scoreGrid_horner_width
#print axioms written_horner_operands

end CoconutDecember.PEJ3ScoreWidth
