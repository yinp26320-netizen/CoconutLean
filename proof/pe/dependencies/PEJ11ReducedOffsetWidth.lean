import PEJ11PositionMachineTime
import PEJ11Denominator
import Mathlib.Data.Nat.Choose.Sum

/-!
J.6, equations (J.11)–(J.13), pp. 138–139 of the 145-page manuscript.
The reduced offset is encoded by the same two fields as the layer input.
We account separately for the truncation order and the reduced rational.
-/
namespace CoconutDecember.PEJ11ReducedOffsetWidth

open PEJ11Denominator
open private dvd_lcmThrough lcmThrough_pos from PEJ11Denominator

private theorem common {m : ℕ} (n : ℕ) (h : ∀ d, 0 < d → d ≤ n → d ∣ m) :
    lcmThrough n ∣ m := by
  induction n with
  | zero => exact one_dvd _
  | succ n ih =>
    exact Nat.lcm_dvd (ih fun d p l => h d p (by omega)) (h _ (by omega) le_rfl)

/-- Pascal's recursion gives the part of the binomial expansion that is
needed for the large divisors. At n=d, r times the binomial coefficient
is divisible by d. At n>d both smaller coefficients suffice. -/
private theorem large {k d n r : ℕ} (hd : 0 < d) (dn : d ≤ n) (left : n-d < r)
    (right : r ≤ k) : d ∣ lcmThrough k * n.choose r := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      by_cases e : d = n+1
      · subst d
        have f := dvd_lcmThrough (Nat.succ_pos r) right
        have h : n+1 ∣ (r+1)*(n+1).choose (r+1) := by
          rw [Nat.mul_comm,← Nat.add_one_mul_choose_eq]
          exact dvd_mul_right _ _
        exact h.trans (Nat.mul_dvd_mul_right f _)
      · rw [Nat.choose_succ_succ,Nat.mul_add]
        exact dvd_add (ih (by omega) (by omega) (by omega))
          (ih (by omega) (by omega) right)

theorem lcm_split (n : ℕ) :
    lcmThrough n ∣ lcmThrough (n-n/2) * n.choose (n/2) := by
  apply common
  intro d hd dn
  by_cases small : d ≤ n-n/2
  · exact Nat.dvd_mul_right_of_dvd (dvd_lcmThrough hd small) _
  · exact large hd dn (by omega) (by omega)

/-- The elementary exponential bound in J.6, including the empty lcm. -/
theorem lcm_bound (n : ℕ) : lcmThrough n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2
    · interval_cases n <;> decide
    let r := n/2
    let k := n-r
    have lt : k < n := by unfold k r; omega
    have eq : k+r = n := Nat.sub_add_cancel (Nat.div_le_self _ _)
    have choose : n.choose r ≤ 4^r := (Nat.choose_le_choose r
      (show n ≤ 2*r+1 by unfold r; omega)).trans (Nat.choose_middle_le_pow r)
    have pos : 0 < lcmThrough k * n.choose r :=
      Nat.mul_pos (lcmThrough_pos k) (Nat.choose_pos (Nat.div_le_self _ _))
    exact (Nat.le_of_dvd pos (lcm_split n)).trans
      ((Nat.mul_le_mul (ih k lt) choose).trans_eq (by rw [← pow_add,eq]))

end CoconutDecember.PEJ11ReducedOffsetWidth

namespace CoconutDecember.PEJ11ReducedOffsetWidth

open PEJ11Denominator PELogSeries PEJ11SeriesBridge

private theorem magnitude (n : ℕ) : n ≤ 2^n.size :=
  (Nat.size_le.mp (le_refl n.size)).le

def denRate (v : ℕ) := (v.size+2)*2

/-- The reduced denominator of the very same partial sum. This estimate
also works when the truncation has zero terms. -/
theorem denominator (z : ℚ) (R : ℕ) :
    (partialSum z R).den ≤ 2^(denRate z.den * R) := by
  let n := 2*R-1
  have h : z.den * 4 ≤ 2^(z.den.size+2) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right 4 (magnitude _)
  calc
    _ ≤ commonDen z.den R := Nat.le_of_dvd (by
      unfold commonDen
      exact Nat.mul_pos (pow_pos z.den_pos _) (by
        induction 2*R-1 with
        | zero => exact Nat.one_pos
        | succ k ih => exact Nat.lcm_pos ih (Nat.succ_pos k))) (partialSum_den_dvd z R)
    _ ≤ z.den^n * 4^n := Nat.mul_le_mul_left _ (lcm_bound _)
    _ = (z.den * 4)^n := (Nat.mul_pow ..).symm
    _ ≤ (2^(z.den.size+2))^n := Nat.pow_le_pow_left h _
    _ ≤ 2^(denRate z.den * R) := by
      rw [← pow_mul,denRate,Nat.mul_assoc (z.den.size+2) 2 R]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- It suffices to bound the magnitude by twice the term count. The
bound avoids using a real logarithm to choose the width constant. -/
theorem series_range (B : ℚ) (hB : 1 < B) (R : ℕ) :
    0 ≤ partialSum (argument B) R ∧ partialSum (argument B) R ≤ 2*(R:ℚ) := by
  obtain ⟨pos,small⟩ := argument_bounds B hB
  rw [partialSum_eq_logSeries,logSeries]
  constructor
  · positivity
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc
      _ ≤ ∑ _ ∈ Finset.range R, (1:ℚ) := by
        apply Finset.sum_le_sum
        intro i _
        exact (div_le_self (pow_nonneg pos.le _) (by linarith [Nat.cast_nonneg (α := ℚ) i])).trans
          (pow_le_one₀ pos.le small.le)
      _ = (R:ℚ) := by simp

theorem numerator (B : ℚ) (hB : 1 < B) (R : ℕ) :
    let z := argument B
    (partialSum z R).num.natAbs ≤ 2^((2 + denRate z.den)*R) := by
  let x := partialSum (argument B) R
  have range : 0 ≤ x ∧ x ≤ 2*(R:ℚ) := series_range B hB R
  have eq : (x.num.natAbs : ℚ)/x.den = x := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (Rat.num_nonneg.mpr range.1)]
    exact Rat.num_div_den x
  have hd : 0 < (x.den:ℚ) := by exact_mod_cast x.den_pos
  have bound : x.num.natAbs ≤ 2*R*x.den := by
    exact_mod_cast (div_le_iff₀ hd).mp (eq.le.trans range.2)
  dsimp only
  rw [Nat.add_mul,pow_add]
  exact bound.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le (denominator _ _))

private theorem reduced (i : ℕ) (x : ℚ) :
    (-(i*x)).num.natAbs ≤ i*x.num.natAbs ∧ (-(i*x)).den ≤ x.den := by
  have e : Rat.divInt (-((i:ℤ)*x.num)) x.den = -(i*x) := by
    rw [Rat.divInt_eq_div,Int.cast_neg,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      neg_div,mul_div_assoc,Rat.num_div_den]
  obtain ⟨m,hm,hn,hd⟩ := Rat.divInt_num_den (Int.natCast_ne_zero.mpr x.den_nz) e
  have hp : 1 ≤ m.natAbs := by omega
  have a := congrArg Int.natAbs hn
  have b := congrArg Int.natAbs hd
  simp only [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at a b
  change (-(i*x).num).natAbs ≤ _ ∧ _
  rw [Int.natAbs_neg]
  exact ⟨(Nat.le_mul_of_pos_right _ hp).trans a.ge,(Nat.le_mul_of_pos_right _ hp).trans b.ge⟩

open PEJ5WindowMachineTime.LayerOutputResidual (Fits)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ3WeightEncode (encode encode_value encode_canonical)
open PEJ3BinaryWidths (length_le_of_value_le_pow)

/-- Reducing again after multiplication by the signed position cannot
enlarge either of the two fields. The sign cell is not a magnitude bit. -/
theorem offset_fits (B : ℚ) (hB : 1 < B) (i R : ℕ) :
    let z := argument B
    Fits (fractionOf (-(i*partialSum z R)))
      (i.size + (2+denRate z.den)*R + 1) := by
  let z := argument B
  let x := partialSum z R
  obtain ⟨n,d⟩ := reduced i x
  have hn : (-(i*x)).num.natAbs ≤ 2^(i.size+(2+denRate z.den)*R) := by
    rw [pow_add]
    exact n.trans (Nat.mul_le_mul (magnitude i) (numerator B hB R))
  have hd : (-(i*x)).den ≤ 2^(i.size+(2+denRate z.den)*R) := by
    refine (d.trans (denominator z R)).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [Nat.add_mul]
    omega
  constructor
  · apply length_le_of_value_le_pow (encode_canonical (-(i*x)).num.natAbs)
    rw [encode_value]; exact hn
  · apply length_le_of_value_le_pow (encode_canonical (-(i*x)).den)
    rw [encode_value]; exact hd

end CoconutDecember.PEJ11ReducedOffsetWidth

namespace CoconutDecember.PEJ11ReducedOffsetWidth

open PEJ11Denominator PELogSeries PEJ11SeriesBridge PEJ11PositionBudget
open PEJ5WindowMachineTime Schedule145 GeometricClock
open PEJ5FramedOnlineEvaluator (Position PositionResult)
open PEJ5FramedRowAndCache (fractionOf)
open LayerOutputResidual (Fits)
open J5 (rowPrecision peLogBits)
open PEJ11PositionMachineTime.J5Adapter.Native.Row (fixedC fixedC_pos fixed_position)

def rate (B C : ℚ) :=
  1 + (2 + denRate (argument B).den) * linearCoefficient B C

/-- Recover the actual accepted order, not an arbitrary truncation
satisfying the tail test. The list sum here is already reduced in ℚ. -/
theorem evaluated (B C : ℚ) (hB : 1 < B) (hC : 0 < C)
    (a len i : ℕ) (r : PositionResult)
    (ev : (Position.geometric B C).evaluate a 1 len i = some r) :
    let q := rowPrecision a 1 len (i+1)
    ∃ R, PEJ11FirstStop.firstStop B (peLogBits q (i+1) C) = some R ∧
      R ≤ linearCoefficient B C * inputUnits i q ∧
      r.work.seriesTerms = R ∧ r.offset = -((i:ℚ) * partialSum (argument B) R) := by
  intro q
  obtain ⟨R,stop,le,_⟩ := firstStop_registers B C hB hC i q
  dsimp only [q] at stop
  let z := argument B
  let p := PEJ11ProductSum.productSum z.num.toNat z.den R
  have call : (Position.geometric B C).evaluate a 1 len i =
      some ⟨-((i:ℚ) * ((p.1:ℚ)/(p.2:ℚ))),⟨R+1,R⟩⟩ := by
    simp only [Position.evaluate, stop, Option.map_some]
    change some (⟨-((↑(i+1-1):ℚ) * ((p.1:ℚ)/(p.2:ℚ))),⟨R+1,R⟩⟩ : PositionResult) = _
    rw [Nat.add_sub_cancel]
  obtain rfl := Option.some.inj (ev.symm.trans call)
  refine ⟨R,stop,le,rfl,?_⟩
  change -((i:ℚ) * ((p.1:ℚ)/(p.2:ℚ))) = _
  have log : (p.1:ℚ)/(p.2:ℚ) = logSeries B R := productSum_eq_logSeries B hB R
  rw [log,partialSum_eq_logSeries]

theorem input_le (mode : PositionalEncoding) (w : List Bool) (a H i : ℕ)
    (hi : i < windowLength w H) :
    inputUnits i (rowPrecision a 1 (lengthArg mode w) (i+1)) ≤
      bits (windowLength w H) (peak mode w a H) := by
  rw [base_precision]
  have hq : precision mode w a (i+1) ≤ peak mode w a H :=
    Nat.mul_le_mul_left a (Nat.add_le_add_left hi _)
  have hi' : i.size ≤ Nat.clog 2 (windowLength w H+1) :=
    Nat.size_le.mpr (lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by decide : 1 < 2) _))
  unfold inputUnits bits
  omega

theorem geometric (B C : ℚ) (hB : 1 < B) (hC : 0 < C)
    (mode : PositionalEncoding) (w : List Bool) (a H i : ℕ)
    (hi : i < windowLength w H) (r : PositionResult)
    (ev : (Position.geometric B C).evaluate a 1 (lengthArg mode w) i = some r) :
    Fits (fractionOf r.offset)
      (rate B C * bits (windowLength w H) (peak mode w a H)) := by
  let b := bits (windowLength w H) (peak mode w a H)
  obtain ⟨R,_,le,_,eq⟩ := evaluated B C hB hC a _ i r ev
  have bound := input_le mode w a H i hi
  have h : i.size+1 ≤ b := by unfold b; unfold inputUnits at bound; omega
  have order : R ≤ linearCoefficient B C * b :=
    le.trans (Nat.mul_le_mul_left _ bound)
  have fit := offset_fits B hB i R
  have width : i.size + (2+denRate (argument B).den)*R + 1 ≤ rate B C * b := by
    rw [rate,Nat.add_mul 1 _ b,one_mul,Nat.mul_assoc (2+denRate (argument B).den) (linearCoefficient B C) b]
    have := Nat.mul_le_mul_left (2+denRate (argument B).den) order
    omega
  rw [eq]
  exact ⟨fit.1.trans width,fit.2.trans width⟩

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}

def coefficient (cfg : Recognizer net) : ℕ :=
  match cfg.encoding with
  | .none => 1
  | .geometric B => rate B (fixedC cfg B)

/-- With exponent one in the call, no lower bound on a is needed
for this width estimate. In the NoPE case the fraction is 0/1. -/
theorem live (cfg : Recognizer net) (valid : cfg.Valid)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H) (r : PositionResult)
    (ev : (position cfg w).evaluate cfg.a 1 (lengthArg cfg.encoding w) i = some r) :
    Fits (fractionOf r.offset)
      (coefficient cfg * bits (windowLength w H) (peak cfg.encoding w cfg.a H)) := by
  cases mode : cfg.encoding with
  | none =>
    have pos : position cfg w = .none := by simp [position,mode]
    rw [pos] at ev
    simp only [Position.evaluate,Option.some.injEq] at ev
    subst r
    have c : coefficient cfg = 1 := by simp [coefficient,mode]
    rw [c,one_mul]
    have zero : Fits (fractionOf 0) 1 := by unfold Fits; decide
    have one : 1 ≤ bits (windowLength w H) (peak .none w cfg.a H) := by unfold bits; omega
    exact ⟨zero.1.trans one,zero.2.trans one⟩
  | geometric B =>
    have hB : 1 < B := by simpa [Recognizer.Valid,mode] using valid
    rw [fixed_position cfg B mode w] at ev
    have c : coefficient cfg = rate B (fixedC cfg B) := by simp [coefficient,mode]
    rw [c,← mode]
    exact geometric B _ hB (fixedC_pos cfg B) cfg.encoding w cfg.a H i hi r ev

/-- The scheduler-facing statement, with the uniform constant chosen
before the input, horizon, row, and actual evaluate result. -/
theorem offset_width (cfg : Recognizer net) (valid : cfg.Valid)
    (_hk : cfg.k0 = 1) (_ha : 1 ≤ cfg.a) :
    ∃ C, ∀ (w : List Bool) (H i : ℕ), i < windowLength w H → ∀ r,
      (position cfg w).evaluate cfg.a 1 (lengthArg cfg.encoding w) i = some r →
      Fits (fractionOf r.offset) (C * bits (windowLength w H) (peak cfg.encoding w cfg.a H)) :=
  ⟨coefficient cfg,live cfg valid⟩

end CoconutDecember.PEJ11ReducedOffsetWidth
