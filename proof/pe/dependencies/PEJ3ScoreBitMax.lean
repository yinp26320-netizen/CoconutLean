import PEJ3SignedCompare
import PEJ3EncodedRawScores
import PEJ3ScoreBitShift

/-! Fuse raw-score encoding and a Boolean running maximum, then replay
the signed subtraction over the saved words. Counts are bundled
logical visits for the two Boolean primitives. -/
namespace CoconutDecember.PEJ3ScoreBitMax

open I10 PEJ3ScoreInput PEJ3ScoreBits PEJ3ScoreWidth
open PEJ3ScoreBitInput PEJ3EncodedRawScores

def choose (x y : SignedWord) : SignedWord :=
  if PEJ3SignedCompare.le x y then y else x

theorem choose_value (x y : SignedWord) :
    decodeSigned (choose x y) = max (decodeSigned x) (decodeSigned y) := by
  have hc : PEJ3SignedCompare.le x y = true ↔ decodeSigned x ≤ decodeSigned y :=
    PEJ3SignedCompare.le_iff x y
  by_cases h : PEJ3SignedCompare.le x y = true
  · rw [choose, if_pos h, max_eq_right (hc.mp h)]
  · rw [choose, if_neg h, max_eq_left (le_of_not_ge (fun hle => h (hc.mpr hle)))]

private theorem choose_length_le (x y : SignedWord) (W : ℕ)
    (hx : x.2.length ≤ W) (hy : y.2.length ≤ W) :
    (choose x y).2.length ≤ W := by
  unfold choose
  split
  · exact hy
  · exact hx

structure FirstPass where
  raw : List SignedWord
  best : SignedWord
  compareScans : ℕ

/-- Keep the selected word as the anchor of the next comparison. The
monitor's natural count is separate from the Boolean decision. -/
def emitMax {N : ℕ} (A : Fin N → SignedWord) : SignedWord → List (Fin N) → FirstPass
  | best, [] => ⟨[], best, 0⟩
  | best, j :: js =>
    let row := A j
    let rest := emitMax A (choose best row) js
    ⟨row :: rest.raw, rest.best, PEJ3SignedCompare.scans best row + rest.compareScans⟩

theorem emitMax_values {N : ℕ} (A : Fin N → SignedWord)
    (best : SignedWord) (js : List (Fin N)) :
    let out := emitMax A best js
    out.raw = js.map A ∧
      decodeSigned out.best =
        (PEJ3IntegerShift.scanMax (fun j => decodeSigned (A j)) (decodeSigned best) js).1 := by
  induction js generalizing best with
  | nil => exact ⟨rfl, rfl⟩
  | cons j js ih =>
    obtain ⟨hraw, hbest⟩ := ih (choose best (A j))
    simp only [emitMax, List.map_cons, hraw, PEJ3IntegerShift.scanMax]
    rw [hbest, choose_value]
    exact ⟨True.intro, rfl⟩

theorem emitMax_budget {N : ℕ} (A : Fin N → SignedWord)
    (best : SignedWord) (js : List (Fin N)) (W : ℕ)
    (hb : best.2.length ≤ W) (hA : ∀ j ∈ js, (A j).2.length ≤ W) :
    let out := emitMax A best js
    out.best.2.length ≤ W ∧ out.compareScans ≤ js.length*(W+1) := by
  induction js generalizing best with
  | nil => exact ⟨hb, by simp [emitMax]⟩
  | cons j js ih =>
    have hj := hA j (List.mem_cons_self)
    obtain ⟨hlen, htail⟩ := ih (choose best (A j)) (choose_length_le _ _ W hb hj)
      (fun l hl => hA l (List.mem_cons_of_mem _ hl))
    have hscan := (PEJ3SignedCompare.scans_le best (A j)).trans
      (Nat.add_le_add_right (max_le hb hj) 1)
    refine ⟨hlen, ?_⟩
    change PEJ3SignedCompare.scans best (A j) + (emitMax A (choose best (A j)) js).compareScans ≤
      (js.length+1)*(W+1)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (js.length*(W+1)) (W+1)]
    exact Nat.add_le_add hscan htail

def first {n : ℕ} (A : Fin (n+1) → SignedWord) : FirstPass :=
  let anchor := A 0
  let rest := emitMax (fun j : Fin n => A j.succ) anchor (List.finRange n)
  ⟨anchor :: rest.raw, rest.best, rest.compareScans⟩

theorem first_values {n : ℕ} (A : Fin (n+1) → SignedWord) :
    let out := first A
    out.raw = List.ofFn A ∧
      decodeSigned out.best = PEJ3IntegerShift.maxScore (fun j => decodeSigned (A j)) := by
  obtain ⟨hr, hb⟩ := emitMax_values (fun j : Fin n => A j.succ) (A 0) (List.finRange n)
  refine ⟨?_, hb⟩
  change A 0 :: (emitMax (fun j : Fin n => A j.succ) (A 0) (List.finRange n)).raw = _
  rw [hr, List.ofFn_succ, List.finRange, List.map_ofFn]
  rfl

structure Result where
  raw : List SignedWord
  best : SignedWord
  shifted : List SignedWord
  compareScans : ℕ
  subtractScans : ℕ

def run {n : ℕ} (A : Fin (n+1) → SignedWord) : Result :=
  let p := first A
  ⟨p.raw, p.best, PEJ3ScoreBitShift.subRows p.raw p.best, p.compareScans,
    PEJ3ScoreBitShift.subRowsScans p.raw p.best⟩

theorem run_values {n : ℕ} (A : Fin (n+1) → SignedWord) :
    let out := run A
    let z := fun j => decodeSigned (A j)
    out.raw.map decodeSigned = List.ofFn z ∧
      decodeSigned out.best = PEJ3IntegerShift.maxScore z ∧
      out.shifted.map decodeSigned = List.ofFn (PEJ3IntegerShift.shift z) := by
  obtain ⟨hr, hb⟩ := first_values A
  change (first A).raw.map decodeSigned = _ ∧ decodeSigned (first A).best = _ ∧
    (PEJ3ScoreBitShift.subRows (first A).raw (first A).best).map decodeSigned = _
  rw [PEJ3ScoreBitShift.subRows_values, hr, hb, List.map_ofFn, List.map_ofFn]
  exact ⟨rfl, rfl, rfl⟩

theorem run_budget {n : ℕ} (A : Fin (n+1) → SignedWord) (W : ℕ)
    (hA : ∀ j, (A j).2.length ≤ W) :
    let out := run A
    out.compareScans ≤ n*(W+1) ∧ out.subtractScans ≤ (n+1)*(3*W+2) ∧
      ∀ w ∈ out.shifted, w.2.length ≤ W+1 := by
  let p := first A
  have hr : p.raw = List.ofFn A := (first_values A).1
  obtain ⟨hb, hc⟩ := emitMax_budget (fun j : Fin n => A j.succ) (A 0) (List.finRange n) W
    (hA 0) (fun j _ => hA j.succ)
  have hbc : p.best.2.length ≤ W := hb
  have hcmp : p.compareScans ≤ n*(W+1) := by
    simpa only [p, first, List.length_finRange] using hc
  have hl : p.raw.length = n+1 := by rw [hr, List.length_ofFn]
  have hw (row : SignedWord) (hrow : row ∈ p.raw) : row.2.length ≤ W := by
    rw [hr] at hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    exact hA j
  have hs := PEJ3ScoreBitShift.subRowsScans_le p.raw p.best W hbc hw
  rw [hl] at hs
  exact ⟨hcmp, hs, PEJ3ScoreBitShift.subRows_width p.raw p.best W hbc hw⟩

/-- Prepare a raw generator once. The first traversal encodes and
selects the maximum word, and the second traverses the saved words. -/
def fromKV {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) : Result :=
  let prepared := prepareKVRaw q scale stored birth
  run prepared.word

theorem fromKV_values {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ) :
    let out := fromKV q scale stored birth
    let grid := scoreGrid q scale stored birth
    out.raw.map decodeSigned = List.ofFn grid.raw ∧
      decodeSigned out.best = PEJ3IntegerShift.maxScore grid.raw ∧
      out.shifted.map decodeSigned = List.ofFn grid.shifted := by
  have h : (fun j => decodeSigned (fromKVRawWord q scale stored birth j)) =
      (scoreGrid q scale stored birth).raw :=
    funext (fromKVRawWord_value q scale stored birth)
  change let out := run (fromKVRawWord q scale stored birth)
         let raw := (scoreGrid q scale stored birth).raw
         out.raw.map decodeSigned = List.ofFn raw ∧
           decodeSigned out.best = PEJ3IntegerShift.maxScore raw ∧
           out.shifted.map decodeSigned = List.ofFn (PEJ3IntegerShift.shift raw)
  simpa only [h] using run_values (fromKVRawWord q scale stored birth)

theorem fromKV_shifted_ratios {n k d : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, OnKVGrid (birth j) (stored j)) :
    let D := (scoreGrid q scale stored birth).denominator
    (fromKV q scale stored birth).shifted.map (fun w => (decodeSigned w : ℚ)/(D : ℚ)) =
      List.ofFn (shiftScores (fun j => scale * J3.rationalDot q (stored j).key)) := by
  dsimp only
  rw [show (fun w => (decodeSigned w : ℚ)/((scoreGrid q scale stored birth).denominator : ℚ)) =
    (fun z : ℤ => (z : ℚ)/((scoreGrid q scale stored birth).denominator : ℚ)) ∘ decodeSigned
    from rfl, ← List.map_map, (fromKV_values q scale stored birth).2.2, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  exact scoreGrid_shifted_div q scale stored birth hgrid j

/-- `B` bounds the original score magnitudes. These are scan bounds
after encoding, with a separate sign field. -/
theorem fromKV_budget {n k d qNum qDen sNum sDen K : ℕ} (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k d) (birth : Fin (n+1) → ℕ)
    (hgrid : ∀ j, OnKVGrid (birth j) (stored j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (hg : scale.num.natAbs ≤ 2^sNum) (he : scale.den ≤ 2^sDen)
    (hkey : ∀ j l, |(stored j).key l| ≤ (2 : ℚ)^K) :
    let B := rawExp k qNum qDen sNum K (commonGrid birth)
    let out := fromKV q scale stored birth
    out.compareScans ≤ n*(B+2) ∧ out.subtractScans ≤ (n+1)*(3*(B+1)+2) ∧
      ∀ w ∈ out.shifted, w.2.length ≤ B+2 := by
  exact run_budget (fromKVRawWord q scale stored birth) _
    (fromKVRawWord_length_le q scale stored birth hgrid hn hd hg he hkey)

#print axioms choose_value
#print axioms emitMax_values
#print axioms emitMax_budget
#print axioms first_values
#print axioms run_values
#print axioms run_budget
#print axioms fromKV_values
#print axioms fromKV_shifted_ratios
#print axioms fromKV_budget

end CoconutDecember.PEJ3ScoreBitMax
