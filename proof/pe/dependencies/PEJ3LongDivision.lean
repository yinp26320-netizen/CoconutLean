import PEJ3BitSubtract
import Mathlib.Tactic.Ring

/-! Restoring binary division. The dividend is consumed from high bit to
low. The quotient and scratch words are little endian. All execution
control depends on list constructors and Booleans. -/
namespace CoconutDecember.PEJ3LongDivision

open PEJ3BitSubtract

def valueMSB (bits : List Bool) : ℕ := value bits.reverse

@[simp] theorem valueMSB_reverse (bits : List Bool) : valueMSB bits.reverse = value bits := by
  simp [valueMSB]

private theorem digit_le_one (b : Bool) : digit b ≤ 1 := by
  cases b <;> decide

theorem value_append (xs ys : List Bool) :
    value (xs ++ ys) = value xs + 2^xs.length * value ys := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    simp only [List.cons_append, value, ih, List.length_cons, pow_succ]
    ring

theorem valueMSB_cons (b : Bool) (xs : List Bool) :
    valueMSB (b::xs) = digit b * 2^xs.length + valueMSB xs := by
  simp only [valueMSB, List.reverse_cons, value_append, List.length_reverse, value]
  ring

private def extendDen : List Bool → List Bool
  | [] => [false]
  | b :: bs => b :: extendDen bs

private theorem extendDen_length (xs : List Bool) : (extendDen xs).length = xs.length+1 := by
  induction xs <;> simp [extendDen, *, Nat.add_assoc]

private theorem extendDen_value (xs : List Bool) : value (extendDen xs) = value xs := by
  induction xs <;> simp [extendDen, value, digit, *]

private def zeroLike : List Bool → List Bool
  | [] => []
  | _ :: bs => false :: zeroLike bs

private theorem zeroLike_length (xs : List Bool) : (zeroLike xs).length = xs.length := by
  induction xs <;> simp [zeroLike, *]

private theorem zeroLike_value (xs : List Bool) : value (zeroLike xs) = 0 := by
  induction xs <;> simp [zeroLike, value, digit, *]

/-- Copy all cells except the highest guard cell. -/
private def trim : List Bool → List Bool
  | [] => []
  | [_] => []
  | b :: a :: bs => b :: trim (a :: bs)

private def trimCellCount : List Bool → ℕ
  | [] => 0
  | [_] => 1
  | _ :: a :: bs => trimCellCount (a :: bs) + 1

private theorem trimCellCount_eq (xs : List Bool) : trimCellCount xs = xs.length := by
  induction xs using trimCellCount.induct with
  | case1 => rfl
  | case2 _ => rfl
  | case3 _ _ _ ih => simp only [trimCellCount, List.length_cons, ih]

private theorem trim_length (xs : List Bool) : (trim xs).length = xs.length-1 := by
  induction xs using trim.induct with
  | case1 => rfl
  | case2 b => rfl
  | case3 b a bs ih => simp only [trim, List.length_cons, ih]; omega

private theorem trim_value (xs : List Bool) (h : value xs < 2^(xs.length-1)) :
    value (trim xs) = value xs := by
  induction xs using trim.induct with
  | case1 => rfl
  | case2 b =>
    have hb : digit b = 0 := by
      simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceSub, pow_zero,
        value, Nat.mul_zero, Nat.add_zero, Nat.lt_one_iff] using h
    simp only [trim, value, hb, Nat.mul_zero, Nat.add_zero]
  | case3 b a bs ih =>
    have hh : value (a::bs) < 2^bs.length := by
      change digit b + 2 * value (a::bs) < 2^(bs.length+1) at h
      rw [pow_succ] at h
      omega
    change digit b + 2*value (trim (a::bs)) = digit b + 2*value (a::bs)
    rw [ih (by simpa only [List.length_cons, Nat.add_sub_cancel] using hh)]

private def selection (den : List Bool) (b : Bool) (rem : List Bool) : Bool × List Bool :=
  let wide := b :: rem
  let r := subtractBits wide den false
  (!r.2, if r.2 then wide else r.1)

private def step (den : List Bool) (b : Bool) (rem : List Bool) : Bool × List Bool :=
  let s := selection den b rem
  (s.1, trim s.2)

private theorem selection_length (den : List Bool) (b : Bool) (rem : List Bool)
    (hl : den.length = rem.length+1) :
    (selection den b rem).2.length = rem.length+1 := by
  have hh : (b::rem).length = den.length := hl.symm
  have hlen := (subtract_spec (b::rem) den false hh).1
  unfold selection
  dsimp only
  split
  · rfl
  · exact hlen

private theorem step_spec (den : List Bool) (b : Bool) (rem : List Bool)
    (hl : den.length = rem.length+1) (hr : value rem < value den)
    (hd : value den ≤ 2^rem.length) :
    let res := step den b rem
    res.2.length = rem.length ∧ value res.2 < value den ∧
      digit b + 2*value rem = digit res.1 * value den + value res.2 := by
  dsimp only
  let wide := b::rem
  let sub := subtract wide den false
  have hsub : wide.length = den.length := hl.symm
  have hbound := digit_le_one b
  have hv : value wide < 2*value den := by
    change digit b + 2*value rem < 2*value den
    omega
  let chosen := (selection den b rem).2
  have hlen : chosen.length = rem.length+1 := selection_length den b rem hl
  have hchoose : value chosen < value den ∧
      value wide = digit (selection den b rem).1 * value den + value chosen := by
    cases hb : sub.2.1 with
    | false =>
      have hs := (subtract_spec wide den false hsub).2.2
      rw [show (subtract wide den false).2.1 = false from hb] at hs
      simp only [digit, Nat.mul_zero, Nat.add_zero] at hs
      have hc : selection den b rem = (true, sub.1) := by
        change (!sub.2.1, if sub.2.1 then wide else sub.1) = _
        simp [hb]
      have hchosen : chosen = sub.1 := congrArg Prod.snd hc
      rw [hchosen, hc]
      simp only [digit, Nat.one_mul]
      exact ⟨by change value wide = value den + value sub.1 at hs; omega, hs⟩
    | true =>
      have hs := (subtract_underflow wide den false hsub).mp hb
      simp only [digit, Nat.add_zero] at hs
      have hc : selection den b rem = (false, wide) := by
        change (!sub.2.1, if sub.2.1 then wide else sub.1) = _
        simp [hb]
      have hchosen : chosen = wide := congrArg Prod.snd hc
      rw [hchosen, hc]
      exact ⟨hs, by simp [digit]⟩
  have hpres := trim_value chosen (by rw [hlen, Nat.add_sub_cancel]; exact hchoose.1.trans_le hd)
  change (trim chosen).length = rem.length ∧ value (trim chosen) < value den ∧
    value wide = digit (selection den b rem).1 * value den + value (trim chosen)
  rw [trim_length, hlen, Nat.add_sub_cancel, hpres]
  exact ⟨rfl, hchoose⟩

/-- A subtract pass over two words, a selected scratch-copy pass that
drops the guard, and five individual actions. The individual actions
are reading the next input bit, writing the new shift head, inspecting
the borrow, choosing the scratch source, and writing the quotient bit.
One pass visit performs a fixed number of Boolean/tape-cell actions. -/
private def stepScans (den : List Bool) (b : Bool) (rem : List Bool) : ℕ :=
  subtractCellCount (b :: rem) den + trimCellCount (selection den b rem).2 + 5

private theorem stepScans_eq (den : List Bool) (b : Bool) (rem : List Bool)
    (hl : den.length = rem.length+1) :
    stepScans den b rem = 2*(rem.length+1)+5 := by
  have hh : (b::rem).length = den.length := hl.symm
  have hs := (subtract_spec (b::rem) den false hh).2.1
  change subtractCellCount (b::rem) den = rem.length+1 at hs
  rw [stepScans, hs, trimCellCount_eq, selection_length den b rem hl]
  omega

private def loop (den : List Bool) : List Bool → List Bool → List Bool → List Bool × List Bool
  | [], q, r => (q, r)
  | b::bs, q, r =>
    let s := step den b r
    loop den bs (s.1 :: q) s.2

private def loopScans (den : List Bool) : List Bool → List Bool → ℕ
  | [], _ => 0
  | b::bs, r => stepScans den b r + loopScans den bs (step den b r).2

private theorem loop_spec (den num q r : List Bool)
    (hl : den.length = r.length+1) (hr : value r < value den)
    (hd : value den ≤ 2^r.length) :
    let out := loop den num q r
    out.1.length = q.length+num.length ∧ out.2.length = r.length ∧
      value out.2 < value den ∧
      2^num.length*(value q * value den + value r) + valueMSB num =
        value out.1 * value den + value out.2 ∧
      loopScans den num r = num.length*(2*(r.length+1)+5) := by
  induction num generalizing q r with
  | nil => simpa [loop, loopScans, valueMSB, value] using hr
  | cons b bs ih =>
    let st := step den b r
    obtain ⟨hsLen, hsRem, hsVal⟩ := step_spec den b r hl hr hd
    have hsLen' : st.2.length = r.length := hsLen
    obtain ⟨hqLen, hrLen, hOutRem, hval, hCount⟩ :=
      ih (st.1::q) st.2 (by simpa only [hsLen'] using hl) hsRem
        (by simpa only [hsLen'] using hd)
    simp only [loop, loopScans, List.length_cons]
    refine ⟨?_, (show (loop den bs (st.1::q) st.2).2.length = st.2.length from hrLen).trans
      hsLen', hOutRem, ?_, ?_⟩
    · have hq : (loop den bs (st.1::q) st.2).1.length = (st.1::q).length+bs.length := hqLen
      simp only [List.length_cons] at hq
      change (loop den bs (st.1::q) st.2).1.length = q.length+(bs.length+1)
      omega
    · calc
        2^(bs.length+1)*(value q * value den + value r) + valueMSB (b::bs) =
          2^bs.length*(2*(value q * value den) + (digit b + 2*value r)) + valueMSB bs := by
            rw [pow_succ, valueMSB_cons]
            ring
        _ = 2^bs.length*(value (st.1::q) * value den + value st.2) + valueMSB bs := by
            have hstep : digit b + 2*value r = digit st.1 * value den + value st.2 := hsVal
            rw [hstep, value]
            ring
        _ = _ := hval
    · have hc : loopScans den bs st.2 = bs.length*(2*(st.2.length+1)+5) := hCount
      change stepScans den b r + loopScans den bs st.2 = _
      rw [stepScans_eq den b r hl, hc, hsLen', Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Unmetered bit executor. Neither the numerator nor the denominator is
converted into a machine integer along the data path. -/
def unsignedBits (numMSB denLE : List Bool) : List Bool × List Bool :=
  loop (extendDen denLE) numMSB [] (zeroLike denLE)

structure DivRun where
  quotient : List Bool
  remainder : List Bool
  scans : ℕ

/-- Meter for the same executor. It includes a complete denominator
padding pass and a pass to initialize the zero remainder. -/
def unsigned (numMSB denLE : List Bool) : DivRun :=
  let out := unsignedBits numMSB denLE
  ⟨out.1, out.2, (extendDen denLE).length + (zeroLike denLE).length +
    loopScans (extendDen denLE) numMSB (zeroLike denLE)⟩

theorem unsigned_spec (num den : List Bool) (hpos : 0 < value den) :
    let r := unsigned num den
    value r.quotient = valueMSB num / value den ∧
      value r.remainder = valueMSB num % value den ∧
      r.quotient.length = num.length ∧ r.remainder.length = den.length ∧
      r.scans = 2*den.length+1 + num.length*(2*(den.length+1)+5) := by
  dsimp only
  let out := unsigned num den
  obtain ⟨hqLen, hrLen, hrem, hEq, hCount⟩ :=
    loop_spec (extendDen den) num [] (zeroLike den)
      (by rw [extendDen_length, zeroLike_length])
      (by rw [extendDen_value, zeroLike_value]; exact hpos)
      (by rw [extendDen_value, zeroLike_length]; exact (value_lt_pow den).le)
  change out.quotient.length = 0 + num.length at hqLen
  change out.remainder.length = (zeroLike den).length at hrLen
  change value out.remainder < value (extendDen den) at hrem
  change 2^num.length*(value [] * value (extendDen den) + value (zeroLike den)) + valueMSB num =
    value out.quotient * value (extendDen den) + value out.remainder at hEq
  rw [extendDen_value] at hrem
  simp [value, extendDen_value, zeroLike_value] at hEq
  have hDiv : valueMSB num / value den = value out.quotient :=
    Nat.div_eq_of_lt_le (by rw [hEq]; exact Nat.le_add_right _ _) (by
      rw [hEq, Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left hrem _)
  have hMod : valueMSB num % value den = value out.remainder := by
    rw [hEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
  refine ⟨hDiv.symm, hMod.symm, by simpa only [Nat.zero_add] using hqLen,
    hrLen.trans (zeroLike_length den), ?_⟩
  unfold unsigned
  simp only [extendDen_length, zeroLike_length, hCount]
  omega

theorem unsigned_scans (num den : List Bool) (hpos : 0 < value den) :
    (unsigned num den).scans = 2*den.length+1 + num.length*(2*(den.length+1)+5) :=
  (unsigned_spec num den hpos).2.2.2.2

#print axioms value_append
#print axioms valueMSB_cons
#print axioms step_spec
#print axioms loop_spec
#print axioms unsigned_spec
#print axioms unsigned_scans

end CoconutDecember.PEJ3LongDivision
