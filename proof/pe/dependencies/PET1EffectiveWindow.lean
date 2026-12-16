import PET1NoDeadlineRE
import PET1StandardRun

/-! Computable finite-window observation of a fixed rational decoder with geometric
positional encoding, using the standard online trajectory of Section 4 and Appendix J.
All natural numbers used as horizons range independently of the fixed parameters.
The snapshots store the complete hidden vector and each new key and value at its
birth row. The numerical reference step preserves the earlier cache entries.
The public recognition theorem uses the finite-window equivalence at EOS.
-/

namespace CoconutDecember.PET1EffectiveWindow.Arithmetic

open CoconutDecember.PET1NoDeadlineRE.Effective

private def unsignedPos (x : RatWire) : ℕ := if x.1 then 0 else x.2.1
private def unsignedNeg (x : RatWire) : ℕ := if x.1 then x.2.1 else 0
private def denominator (x : RatWire) : ℕ := x.2.2+1

private theorem unsignedPos_primrec : Primrec unsignedPos := by
  unfold unsignedPos
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.const 0) (Primrec.fst.comp Primrec.snd)

private theorem unsignedNeg_primrec : Primrec unsignedNeg := by
  unfold unsignedNeg
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.fst.comp Primrec.snd) (Primrec.const 0)

private theorem denominator_primrec : Primrec denominator :=
  Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)


/-- Euclidean reduction over natural pairs, keeping terminal pairs fixed. -/
private def gcdStep (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.2 = 0 then x else (x.2, x.1 % x.2)

private theorem gcdStep_primrec : Primrec gcdStep := by
  unfold gcdStep
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.id
    (Primrec.snd.pair (Primrec.nat_mod.comp Primrec.fst Primrec.snd))

private def gcdLoop (x : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  i.rec x (fun _ a => gcdStep a)

private theorem gcdLoop_primrec : Primrec₂ gcdLoop := by
  have hstep : Primrec₂ (fun (_ : ℕ × ℕ) (a : ℕ × ℕ × ℕ) => gcdStep a.2) :=
    gcdStep_primrec.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec Primrec.id hstep

private theorem gcdStep_spec (x : ℕ × ℕ) :
    (gcdStep x).1.gcd (gcdStep x).2 = x.1.gcd x.2 := by
  unfold gcdStep
  split
  · rfl
  · rw [Nat.gcd_comm x.1 x.2, Nat.gcd_rec x.2 x.1, Nat.gcd_comm (x.1 % x.2) x.2]

private theorem gcdLoop_spec (x : ℕ × ℕ) (i : ℕ) :
    (gcdLoop x i).1.gcd (gcdLoop x i).2 = x.1.gcd x.2 ∧
      (gcdLoop x i).2 ≤ x.2 - i := by
  induction i with
  | zero => simp [gcdLoop]
  | succ i ih =>
    change (gcdStep (gcdLoop x i)).1.gcd (gcdStep (gcdLoop x i)).2 = x.1.gcd x.2 ∧
      (gcdStep (gcdLoop x i)).2 ≤ x.2 - (i+1)
    refine ⟨(gcdStep_spec _).trans ih.1, ?_⟩
    unfold gcdStep
    split
    · rename_i h
      rw [h]
      exact Nat.zero_le _
    · rename_i h
      have hd := Nat.mod_lt (gcdLoop x i).1 (Nat.pos_of_ne_zero h)
      have hi := ih.2
      change (gcdLoop x i).1 % (gcdLoop x i).2 ≤ x.2-(i+1)
      omega

theorem natGcd_primrec : Primrec₂ Nat.gcd := by
  have h : Primrec (fun x : ℕ × ℕ => (gcdLoop x x.2).1) :=
    Primrec.fst.comp (gcdLoop_primrec.comp Primrec.id Primrec.snd)
  refine h.of_eq (fun x => ?_)
  have ⟨hg, hd⟩ := gcdLoop_spec x x.2
  have hz : (gcdLoop x x.2).2 = 0 := by omega
  simpa [hz] using hg

/-- Normalize both signs of zero to the nonnegative representation and
remove the common factor using the total natural gcd algorithm. -/
def reduceRatWire (x : RatWire) : RatWire :=
  let g := (denominator x).gcd x.2.1
  let n := x.2.1/g
  ((if x.1 then decide (0 < n) else false), n, (denominator x)/g-1)

theorem reduceRatWire_primrec : Primrec reduceRatWire := by
  change Primrec (fun x : RatWire => (_,_ ,_))
  have hm : Primrec (fun x : RatWire => x.2.1) := Primrec.fst.comp Primrec.snd
  have hg := natGcd_primrec.comp denominator_primrec hm
  have hn := Primrec.nat_div.comp hm hg
  exact (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    ((Primrec.nat_lt.comp (Primrec.const 0) hn).decide) (Primrec.const false)).pair
    (hn.pair (Primrec.nat_sub.comp (Primrec.nat_div.comp denominator_primrec hg) (Primrec.const 1)))

theorem reduceRatWire_spec (x : RatWire) :
    reduceRatWire x = ratWire (wireRat x) := by
  rcases x with ⟨b,n,d⟩
  let g := (d+1).gcd n
  have hn : g ∣ n := Nat.gcd_dvd_right .. 
  have hn' : (↑g : ℤ) ∣ (↑n : ℤ) := by exact_mod_cast hn
  have hDq : ((d : ℚ)+1) = ((d+1 : ℕ) : ℚ) := by push_cast; rfl
  have hr : wireRat (b,n,d) = mkRat (if b then -(n : ℤ) else (n : ℤ)) (d+1) := by
    rw [Rat.mkRat_eq_div]
    simp only [wireRat, hDq]
    cases b <;> simp
  rw [hr]
  cases b <;>
    simp [reduceRatWire, ratWire, denominator, Rat.num_mkRat, Rat.den_mkRat,
      Int.neg_ediv_of_dvd hn', Int.ofNat_ediv_ofNat, - Int.natCast_ediv, g]

/-- The canonical rational wire encoding is closed under the normalization program. -/
abbrev NormalRatWire := {x : RatWire // reduceRatWire x = x}

theorem normalRatWire_primrec : PrimrecPred (fun x : RatWire => reduceRatWire x = x) :=
  Primrec.eq.comp reduceRatWire_primrec Primrec.id

local instance : Primcodable NormalRatWire := Primcodable.subtype normalRatWire_primrec

def ratWireEquiv : ℚ ≃ NormalRatWire where
  toFun q := ⟨ratWire q, by rw [reduceRatWire_spec, wireRat_ratWire]⟩
  invFun x := wireRat x.val
  left_inv := wireRat_ratWire
  right_inv x := Subtype.ext ((reduceRatWire_spec x.val).symm.trans x.property)

@[instance_reducible]
def rationalPrimcodable : Primcodable ℚ :=
  Primcodable.ofEquiv NormalRatWire ratWireEquiv

local instance : Primcodable ℚ := rationalPrimcodable

theorem ratWire_primrec : Primrec ratWire := by
  exact (Primrec.subtype_val (hp := normalRatWire_primrec)).comp Primrec.of_equiv

theorem wireRat_primrec : Primrec wireRat := by
  let norm (x : RatWire) : NormalRatWire :=
    ⟨reduceRatWire x, by rw [reduceRatWire_spec (reduceRatWire x), reduceRatWire_spec x,
      wireRat_ratWire]⟩
  have hnorm : Primrec norm := Primrec.subtype_mk (hp := normalRatWire_primrec) reduceRatWire_primrec
  exact (Primrec.of_equiv_symm.comp hnorm).of_eq fun x => by
    change wireRat (reduceRatWire x) = wireRat x
    rw [reduceRatWire_spec, wireRat_ratWire]

private theorem wireRat_sub_pos_neg (x : RatWire) :
    wireRat x = ((unsignedPos x : ℚ) - unsignedNeg x) / denominator x := by
  rcases x with ⟨b,n,d⟩
  cases b <;> simp [wireRat, unsignedPos, unsignedNeg, denominator]

private def wireDifference (p m den : ℕ) : RatWire :=
  (decide (p < m), (p-m)+(m-p), den-1)

private theorem wireDifference_primrec {α : Type} [Primcodable α] {p m den : α → ℕ}
    (hp : Primrec p) (hm : Primrec m) (hd : Primrec den) :
    Primrec (fun x => wireDifference (p x) (m x) (den x)) := by
  exact ((Primrec.nat_lt.comp hp hm).decide).pair
    ((Primrec.nat_add.comp (Primrec.nat_sub.comp hp hm) (Primrec.nat_sub.comp hm hp)).pair
      (Primrec.nat_sub.comp hd (Primrec.const 1)))

private theorem wireDifference_value (p m den : ℕ) (hd : 0 < den) :
    wireRat (wireDifference p m den) = ((p : ℚ) - m) / den := by
  have hd' : (((den-1 : ℕ) : ℚ)+1) = (den : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel hd
  unfold wireRat wireDifference
  simp only [decide_eq_true_eq, hd']
  split
  · rename_i h
    rw [Nat.sub_eq_zero_of_le h.le, zero_add, Nat.cast_sub h.le]
    ring
  · rename_i h
    have hh := le_of_not_gt h
    rw [Nat.sub_eq_zero_of_le hh, add_zero, Nat.cast_sub hh]

private def addMasses (x y : RatWire) : ℕ × ℕ :=
  (unsignedPos x * denominator y + unsignedPos y * denominator x,
   unsignedNeg x * denominator y + unsignedNeg y * denominator x)

private def wireAdd (x y : RatWire) : RatWire :=
  wireDifference (addMasses x y).1 (addMasses x y).2 (denominator x * denominator y)

private theorem wireAdd_primrec : Primrec₂ wireAdd := by
  have dx := denominator_primrec.comp (Primrec.fst : Primrec (Prod.fst : RatWire × RatWire → RatWire))
  have dy := denominator_primrec.comp (Primrec.snd : Primrec (Prod.snd : RatWire × RatWire → RatWire))
  exact wireDifference_primrec
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (unsignedPos_primrec.comp Primrec.fst) dy)
      (Primrec.nat_mul.comp (unsignedPos_primrec.comp Primrec.snd) dx))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (unsignedNeg_primrec.comp Primrec.fst) dy)
      (Primrec.nat_mul.comp (unsignedNeg_primrec.comp Primrec.snd) dx))
    (Primrec.nat_mul.comp dx dy)

private theorem denominator_pos (x : RatWire) : 0 < denominator x := by
  dsimp [denominator]
  omega

private theorem wireAdd_value (x y : RatWire) : wireRat (wireAdd x y) = wireRat x + wireRat y := by
  unfold wireAdd
  rw [wireDifference_value _ _ _ (Nat.mul_pos (denominator_pos x) (denominator_pos y)),
    wireRat_sub_pos_neg x, wireRat_sub_pos_neg y]
  simp only [addMasses, Nat.cast_add, Nat.cast_mul]
  have hx : (denominator x : ℚ) ≠ 0 := by exact_mod_cast (denominator_pos x).ne'
  have hy : (denominator y : ℚ) ≠ 0 := by exact_mod_cast (denominator_pos y).ne'
  field_simp [hx,hy]
  ring

theorem rationalAdd_primrec : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ) :=
  (wireRat_primrec.comp (wireAdd_primrec.comp (ratWire_primrec.comp Primrec.fst)
    (ratWire_primrec.comp Primrec.snd))).of_eq fun x => by
      rw [wireAdd_value, wireRat_ratWire, wireRat_ratWire]

private def wireNeg (x : RatWire) : RatWire := (!x.1, x.2)

private theorem wireNeg_primrec : Primrec wireNeg := by
  have hs : Primrec (fun x : RatWire => decide (x.1 = false)) :=
    (Primrec.eq.comp Primrec.fst (Primrec.const false)).decide
  exact (hs.of_eq (fun ⟨b,_,_⟩ => by cases b <;> rfl)).pair Primrec.snd

private theorem wireNeg_value (x : RatWire) : wireRat (wireNeg x) = -wireRat x := by
  rcases x with ⟨b,n,d⟩
  cases b <;> simp [wireNeg, wireRat, neg_div]

theorem rationalNeg_primrec : Primrec ((-·) : ℚ → ℚ) :=
  (wireRat_primrec.comp (wireNeg_primrec.comp ratWire_primrec)).of_eq fun x => by
    rw [wireNeg_value, wireRat_ratWire]

theorem rationalSub_primrec : Primrec₂ ((· - ·) : ℚ → ℚ → ℚ) :=
  (rationalAdd_primrec.comp Primrec.fst (rationalNeg_primrec.comp Primrec.snd)).of_eq fun x =>
    (sub_eq_add_neg x.1 x.2).symm

private def wireMul (x y : RatWire) : RatWire :=
  (decide (x.1 ≠ y.1), x.2.1 * y.2.1, denominator x * denominator y - 1)

private theorem wireMul_primrec : Primrec₂ wireMul := by
  have h : Primrec (fun x : RatWire × RatWire => decide (x.1.1 ≠ x.2.1)) :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).not.decide
  exact h.pair
    ((Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
      (Primrec.nat_sub.comp (Primrec.nat_mul.comp (denominator_primrec.comp Primrec.fst)
        (denominator_primrec.comp Primrec.snd)) (Primrec.const 1)))

private theorem wireMul_value (x y : RatWire) : wireRat (wireMul x y) = wireRat x * wireRat y := by
  have hd := Nat.sub_add_cancel (Nat.mul_pos (denominator_pos x) (denominator_pos y))
  have hd' : (((denominator x * denominator y - 1 : ℕ) : ℚ)+1) =
      (denominator x : ℚ)*(denominator y : ℚ) := by
    exact_mod_cast hd
  simp only [wireMul, wireRat, hd']
  rcases x with ⟨b,n,d⟩
  rcases y with ⟨c,m,e⟩
  cases b <;> cases c <;> simp [denominator, div_mul_div_comm, neg_div]

theorem rationalMul_primrec : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ) :=
  (wireRat_primrec.comp (wireMul_primrec.comp (ratWire_primrec.comp Primrec.fst)
    (ratWire_primrec.comp Primrec.snd))).of_eq fun x => by
      rw [wireMul_value, wireRat_ratWire, wireRat_ratWire]


theorem rationalLE_primrec : PrimrecRel ((· ≤ ·) : ℚ → ℚ → Prop) := by
  have h := (thresholdTest_primrec.comp (ratWire_primrec.comp Primrec.fst)
    (ratWire_primrec.comp Primrec.snd)).primrecPred
  apply h.primrecRel.of_eq
  exact fun a b => by
    simpa only [wireRat_ratWire, thresholdTest, decide_eq_true_eq] using thresholdTest_iff (ratWire a) (ratWire b)


private def wireInv (x : RatWire) : RatWire :=
  if x.2.1 = 0 then (false,0,0) else (x.1, denominator x, x.2.1-1)

private theorem wireInv_primrec : Primrec wireInv := by
  have hn : Primrec (fun x : RatWire => x.2.1) := Primrec.fst.comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) (Primrec.const (false,0,0))
    (Primrec.fst.pair (denominator_primrec.pair (Primrec.nat_sub.comp hn (Primrec.const 1))))

private theorem wireInv_value (x : RatWire) : wireRat (wireInv x) = (wireRat x)⁻¹ := by
  rcases x with ⟨b,n,d⟩
  cases n with
  | zero => cases b <;> simp [wireInv,wireRat]
  | succ n =>
    cases b <;> simp [wireInv,wireRat,denominator]
    have hp : 0 ≤ (n : ℚ) := Nat.cast_nonneg n
    have hn : (n : ℚ) + 1 ≠ 0 := by linarith
    have hn' : -1 + -(n : ℚ) ≠ 0 := by linarith
    field_simp [hn,hn']
    ring

theorem rationalInv_primrec : Primrec ((·⁻¹) : ℚ → ℚ) :=
  (wireRat_primrec.comp (wireInv_primrec.comp ratWire_primrec)).of_eq fun x => by
    rw [wireInv_value, wireRat_ratWire]

theorem rationalDiv_primrec : Primrec₂ ((· / ·) : ℚ → ℚ → ℚ) :=
  (rationalMul_primrec.comp Primrec.fst (rationalInv_primrec.comp Primrec.snd)).of_eq fun x =>
    (div_eq_mul_inv x.1 x.2).symm

private def bracketStep (Aδ LU : ℚ × ℚ) : ℚ × ℚ :=
  if LU.2 - LU.1 ≤ Aδ.2 then LU else
  let m := (LU.1+LU.2)/2
  if m*m = Aδ.1 then (m,m) else
  if m*m < Aδ.1 then (m,LU.2) else (LU.1,m)

private theorem bracketStep_primrec : Primrec₂ bracketStep := by
  let S := (ℚ × ℚ) × (ℚ × ℚ)
  have hA : Primrec (fun x : S => x.1.1) := Primrec.fst.comp Primrec.fst
  have hd : Primrec (fun x : S => x.1.2) := Primrec.snd.comp Primrec.fst
  have hL : Primrec (fun x : S => x.2.1) := Primrec.fst.comp Primrec.snd
  have hU : Primrec (fun x : S => x.2.2) := Primrec.snd.comp Primrec.snd
  have hm := rationalDiv_primrec.comp (rationalAdd_primrec.comp hL hU) (Primrec.const 2)
  have hsq := rationalMul_primrec.comp hm hm
  have hlt : PrimrecPred (fun x : S => ((x.2.1+x.2.2)/2)*((x.2.1+x.2.2)/2) < x.1.1) :=
    ((rationalLE_primrec.comp hA hsq).not).of_eq (fun _ => not_le)
  exact Primrec.ite (rationalLE_primrec.comp (rationalSub_primrec.comp hU hL) hd) Primrec.snd
    (Primrec.ite (Primrec.eq.comp hsq hA) (hm.pair hm)
      (Primrec.ite hlt (hm.pair hU) (hL.pair hm)))

private def bracketLoop (Aδ LU : ℚ × ℚ) (steps : ℕ) : ℚ × ℚ :=
  steps.rec LU (fun _ prev => bracketStep Aδ prev)

private theorem bracketLoop_comm (Aδ LU : ℚ × ℚ) (steps : ℕ) :
    bracketLoop Aδ LU (steps+1) = bracketLoop Aδ (bracketStep Aδ LU) steps := by
  induction steps with
  | zero => rfl
  | succ steps ih => exact congrArg (bracketStep Aδ) ih

private theorem bracketLoop_fixed (Aδ LU : ℚ × ℚ) (h : bracketStep Aδ LU = LU) (steps : ℕ) :
    bracketLoop Aδ LU steps = LU := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    change bracketStep Aδ (bracketLoop Aδ LU steps) = LU
    rw [ih, h]

private theorem bracketLoop_eq (Aδ LU : ℚ × ℚ) (steps : ℕ) :
    bracketLoop Aδ LU steps = J4.sqrtBracket Aδ.1 Aδ.2 LU.1 LU.2 steps := by
  induction steps generalizing LU with
  | zero => rfl
  | succ steps ih =>
    rw [bracketLoop_comm]
    unfold J4.sqrtBracket
    by_cases hw : LU.2 - LU.1 ≤ Aδ.2
    · rw [if_pos hw, show bracketStep Aδ LU = LU by simp [bracketStep,hw]]
      exact bracketLoop_fixed Aδ LU (by simp [bracketStep,hw]) steps
    · rw [if_neg hw]
      let m := (LU.1+LU.2)/2
      have h2 : m^2 = m*m := pow_two m
      change bracketLoop Aδ (bracketStep Aδ LU) steps =
        if m^2 = Aδ.1 then (m,m) else
          if m^2 < Aδ.1 then J4.sqrtBracket Aδ.1 Aδ.2 m LU.2 steps else
            J4.sqrtBracket Aδ.1 Aδ.2 LU.1 m steps
      rw [h2]
      by_cases he : m*m = Aδ.1
      · rw [if_pos he, show bracketStep Aδ LU = (m,m) by simp [bracketStep,hw,← he,m]]
        exact bracketLoop_fixed Aδ (m,m) (by
          have hm : (m+m)/2 = m := by ring
          simp [bracketStep,hm,he]) steps
      · rw [if_neg he]
        by_cases hl : m*m < Aδ.1
        · rw [if_pos hl, show bracketStep Aδ LU = (m,LU.2) by
            simp [bracketStep, hw, m, show (LU.1+LU.2)/2*((LU.1+LU.2)/2) ≠ Aδ.1 from he,
              show (LU.1+LU.2)/2*((LU.1+LU.2)/2) < Aδ.1 from hl]]
          exact ih _
        · rw [if_neg hl, show bracketStep Aδ LU = (LU.1,m) by
            simp [bracketStep, hw, m, show (LU.1+LU.2)/2*((LU.1+LU.2)/2) ≠ Aδ.1 from he,
              show ¬ (LU.1+LU.2)/2*((LU.1+LU.2)/2) < Aδ.1 from hl]]
          exact ih _

/-- The fuelled J.4 midpoint search is primitive recursive on the
coded rational inputs, including cases that return before using the fuel. -/
theorem sqrtBracket_primrec :
    Primrec (fun x : (ℚ × ℚ) × (ℚ × ℚ) × ℕ =>
      J4.sqrtBracket x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2) := by
  let T := (ℚ × ℚ) × (ℚ × ℚ) × ℕ
  have hstep : Primrec₂ (fun (x : T) (y : ℕ × ℚ × ℚ) => bracketStep x.1 y.2) :=
    bracketStep_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_rec' (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd) hstep).of_eq
    (fun x => bracketLoop_eq x.1 x.2.1 x.2.2)

end CoconutDecember.PET1EffectiveWindow.Arithmetic

namespace CoconutDecember.PET1EffectiveWindow.Arithmetic

local instance : Primcodable ℚ := rationalPrimcodable

theorem rationalNatCast_primrec : Primrec (fun n : ℕ => (n : ℚ)) := by
  have hc : Primrec (fun n : ℕ => (false,n,0) : ℕ → CoconutDecember.PET1NoDeadlineRE.Effective.RatWire) :=
    (Primrec.const false).pair (Primrec.id.pair (Primrec.const 0))
  exact (wireRat_primrec.comp hc).of_eq fun n => by simp [CoconutDecember.PET1NoDeadlineRE.Effective.wireRat]

theorem rationalPow_primrec : Primrec₂ (fun (q : ℚ) (n : ℕ) => q^n) := by
  have hs : Primrec₂ (fun (q : ℚ) (r : ℕ × ℚ) => r.2 * q) :=
    rationalMul_primrec.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  apply (Primrec.nat_rec (Primrec.const (1:ℚ)) hs).of_eq
  intro q n
  change Nat.rec (1:ℚ) (fun _ v => v*q) n = q^n
  induction n with
  | zero => simp
  | succ n ih => simp [ih,pow_succ]

theorem rationalAbs_primrec : Primrec (fun q : ℚ => |q|) :=
  (Primrec.ite (rationalLE_primrec.comp (Primrec.const 0) Primrec.id) Primrec.id rationalNeg_primrec).of_eq
    fun q => by split <;> rename_i h; exact (abs_of_nonneg h).symm; exact (abs_of_neg (lt_of_not_ge h)).symm

theorem rationalMax_primrec : Primrec₂ (max : ℚ → ℚ → ℚ) :=
  (Primrec.ite (rationalLE_primrec.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq
    fun p => by simp [max_def]

theorem rationalMin_primrec : Primrec₂ (min : ℚ → ℚ → ℚ) :=
  (Primrec.ite (rationalLE_primrec.comp Primrec.fst Primrec.snd) Primrec.fst Primrec.snd).of_eq
    fun p => by simp [min_def]

theorem finComputable {α β : Type} [Primcodable α] [Primcodable β] {n : ℕ}
    {f : α → Fin n → β} (hf : ∀ i, Computable (fun a => f a i)) : Computable f :=
  (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn hf)).of_eq fun _ => by
    funext i
    simp

theorem finSum_primrec {α : Type} [Primcodable α] {n : ℕ} {f : α → Fin n → ℚ}
    (hf : ∀ i, Primrec fun x => f x i) : Primrec (fun x => ∑ i, f x i) := by
  induction n with
  | zero => simpa using (Primrec.const (0 : ℚ) : Primrec (fun _ : α => (0 : ℚ)))
  | succ n ih =>
    simpa only [Fin.sum_univ_succ] using rationalAdd_primrec.comp (hf 0) (ih fun i => hf i.succ)

theorem finSum_computable {α : Type} [Primcodable α] {n : ℕ} {f : α → Fin n → ℚ}
    (hf : ∀ i, Computable fun x => f x i) : Computable (fun x => ∑ i, f x i) := by
  induction n with
  | zero => simpa using (Computable.const (0 : ℚ) : Computable (fun _ : α => (0 : ℚ)))
  | succ n ih =>
    simpa only [Fin.sum_univ_succ] using rationalAdd_primrec.to_comp.comp (hf 0) (ih fun i => hf i.succ)

end CoconutDecember.PET1EffectiveWindow.Arithmetic

namespace CoconutDecember.PET1EffectiveWindow.Tail

open Arithmetic I4 I10 J4 J5

local instance : Primcodable ℚ := rationalPrimcodable

variable {α : Type} [Primcodable α]

private theorem least_computable (target : α → ℕ) (test : α → ℕ → Prop) [DecidableRel test]
    (h : ComputablePred (fun x : α × ℕ => test x.1 x.2))
    (spec : ∀ x n, target x ≤ n ↔ test x n) : Computable target := by
  have ex (x : α) : ∃ n, test x n := ⟨target x, (spec x _).mp le_rfl⟩
  exact (Computable.find h ex).of_eq fun x =>
    le_antisymm (Nat.find_min' (ex x) ((spec x _).mp le_rfl)) ((spec x _).mpr (Nat.find_spec (ex x)))

theorem ceilNat_computable : Computable (fun x : ℚ => ⌈x⌉₊) :=
  least_computable _ (fun x n => x ≤ (n : ℚ))
    (rationalLE_primrec.comp Primrec.fst (rationalNatCast_primrec.comp Primrec.snd)).computablePred
    (fun _ _ => Nat.ceil_le)

private theorem floorNat_computable : Computable (fun x : ℚ => ⌊x⌋₊) := by
  apply least_computable _ (fun x n => x < ((n+1 : ℕ) : ℚ))
  · have h := rationalLE_primrec.comp (rationalNatCast_primrec.comp
      (Primrec.nat_add.comp (Primrec.snd (α := ℚ) (β := ℕ)) (Primrec.const 1))) Primrec.fst
    exact h.not.computablePred.of_eq fun _ => not_le
  · intro x n
    rw [← Nat.floor_lt' (Nat.succ_ne_zero n)]
    omega

theorem floorRat_computable : Computable (fun x : ℚ => (⌊x⌋ : ℚ)) := by
  have hpos := rationalNatCast_primrec.to_comp.comp floorNat_computable
  have hneg := rationalNeg_primrec.to_comp.comp
    (rationalNatCast_primrec.to_comp.comp (ceilNat_computable.comp rationalNeg_primrec.to_comp))
  have htest := (rationalLE_primrec.comp (Primrec.const 0) Primrec.id).decide.to_comp
  apply (Computable.cond htest hpos hneg).of_eq
  intro q
  by_cases hq : 0 ≤ q
  · simpa only [id_eq, hq, decide_true, cond_true] using natCast_floor_eq_intCast_floor hq
  · simp only [id_eq, hq, decide_false, cond_false]
    rw [natCast_ceil_eq_intCast_ceil (by linarith : 0 ≤ -q), Int.ceil_neg, Int.cast_neg, neg_neg]

theorem powTwo_computable : Computable (fun n : ℕ => (2 : ℚ)^n) :=
  rationalPow_primrec.to_comp.comp (Computable.const 2) Computable.id

theorem guardBits_computable : Computable J5.guardBits :=
  least_computable _ (fun x n => x ≤ (2 : ℚ)^n)
    (rationalLE_primrec.comp Primrec.fst
      (rationalPow_primrec.comp (Primrec.const 2) Primrec.snd)).computablePred J5.guardBits_le_iff

theorem dyadicBits_computable : Computable J5.dyadicBits :=
  guardBits_computable.comp (rationalDiv_primrec.to_comp.comp (Computable.const 1) Computable.id)

theorem rowUnit_computable : Computable J5.rowUnit :=
  rationalDiv_primrec.to_comp.comp (Computable.const 1) powTwo_computable

theorem roundDown_computable : Computable₂ (J1.roundDown (R := ℚ)) := by
  have hpow := powTwo_computable.comp (Computable.fst (α := ℕ) (β := ℚ))
  exact rationalDiv_primrec.to_comp.comp (floorRat_computable.comp
    (rationalMul_primrec.to_comp.comp hpow Computable.snd)) hpow

theorem vectorBits_comp {f : α → ℕ} {g : α → ℚ} (hf : Computable f) (hg : Computable g) :
    Computable (fun z => J5.vectorBits (f z) (g z)) := by
  have h := guardBits_computable.comp (rationalDiv_primrec.to_comp.comp
    (rationalMul_primrec.to_comp.comp (Computable.const 4) (rationalNatCast_primrec.to_comp.comp hf))
    (rationalPow_primrec.to_comp.comp hg (Computable.const 2)))
  exact Primrec.nat_div.to_comp.comp (Primrec.nat_add.to_comp.comp h (Computable.const 1)) (Computable.const 2)

theorem bisectionFuel_comp {δ l u : α → ℚ} (hδ : Computable δ) (hl : Computable l)
    (hu : Computable u) : Computable (fun z => J4.bisectionFuel (δ z) (l z) (u z)) :=
  guardBits_computable.comp (rationalDiv_primrec.to_comp.comp (rationalSub_primrec.to_comp.comp hu hl) hδ)

theorem rationalAffine_comp {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {r : α → Fin n → ℚ} (hr : ∀ j, Computable (fun z => r z j)) (i : Fin m) :
    Computable (fun z => I10.rationalAffine W b (r z) i) :=
  rationalAdd_primrec.to_comp.comp
    (finSum_computable (fun j => rationalMul_primrec.to_comp.comp (Computable.const (W i j)) (hr j)))
    (Computable.const (b i))

private theorem centered_comp {d : ℕ} {r : α → Fin d → ℚ}
    (hr : ∀ j, Computable (fun z => r z j)) (i : Fin d) :
    Computable (fun z => J4.centered (r z) i) :=
  rationalSub_primrec.to_comp.comp (hr i)
    (rationalDiv_primrec.to_comp.comp (finSum_computable hr) (Computable.const (d : ℚ)))

theorem normalizeWithPlan_comp {d : ℕ} (eps : ℚ) (last : Bool) {r : α → Fin d → ℚ}
    {plan : α → ℕ × ℚ} (hp : Computable plan) (hr : ∀ j, Computable (fun z => r z j)) (i : Fin d) :
    Computable (fun z => I4.normalizeWithPlan (plan z) last eps (r z) i) := by
  let B := fun z => I4.centeredBound (r z)
  have hB : Computable B :=
    finSum_computable fun j => rationalAbs_primrec.to_comp.comp (centered_comp hr j)
  let U := fun z => J5.upperRoot eps (B z)
  let L := J5.lowerRoot eps
  let τ := fun z => (plan z).2
  let δ := fun z => J5.rootTolerance eps (B z) (τ z)
  have ht : Computable τ := Computable.snd.comp hp
  have hU : Computable U := powTwo_computable.comp (guardBits_computable.comp
    (rationalMax_primrec.to_comp.comp (Computable.const 2) (rationalAdd_primrec.to_comp.comp
      (Computable.const eps) (rationalPow_primrec.to_comp.comp hB (Computable.const 2)))))
  have hδ : Computable δ := rowUnit_computable.comp (dyadicBits_computable.comp
    (rationalDiv_primrec.to_comp.comp (rationalMul_primrec.to_comp.comp ht (Computable.const (L^2)))
      (rationalMul_primrec.to_comp.comp (Computable.const 2)
        (rationalMax_primrec.to_comp.comp (Computable.const 1) hB))))
  have hA : Computable (fun z => J4.radicand eps (r z)) := rationalAdd_primrec.to_comp.comp
    (rationalDiv_primrec.to_comp.comp (finSum_computable
      (fun j => rationalPow_primrec.to_comp.comp (centered_comp hr j) (Computable.const 2)))
      (Computable.const (d : ℚ))) (Computable.const eps)
  have hden := Computable.snd.comp (sqrtBracket_primrec.to_comp.comp
    ((hA.pair hδ).pair (((Computable.const L).pair hU).pair (bisectionFuel_comp hδ (Computable.const L) hU))))
  have hg : Computable (fun z => J5.layerGrid last d (τ z) (plan z).1) := by
    cases last
    · exact vectorBits_comp (Computable.const d) ht
    · exact Computable.fst.comp hp
  exact roundDown_computable.comp hg (rationalDiv_primrec.to_comp.comp (centered_comp hr i) hden)

/-- The two actual J.4 denominator searches and their floor writes compose
with the fixed affine/ReLU/affine residual, for all row inputs and plans. -/
theorem rationalLayerTail_comp {d : ℕ} (W : I4.LayerWeights d) (b : I4.LayerBiases W)
    (eps : ℚ) (last : Bool) {plan : α → ℕ × ℚ} {r : α → Fin d → ℚ}
    (hp : Computable plan) (hr : ∀ j, Computable (fun z => r z j)) (i : Fin d) :
    Computable (fun z => I4.rationalLayerTail W b eps (plan z) last (r z) i) := by
  let t := fun z => I4.normalizeWithPlan (plan z) false eps (r z)
  have ht (j : Fin d) : Computable (fun z => t z j) := normalizeWithPlan_comp eps false hp hr j
  have hz (j : Fin W.ffnDim) : Computable (fun z =>
      I4.reluRow (I10.rationalAffine W.W1 b.b1 (t z)) j) :=
    rationalMax_primrec.to_comp.comp (rationalAffine_comp W.W1 b.b1 ht j) (Computable.const 0)
  have ha (j : Fin d) : Computable (fun z => I4.ffnResidual W b (t z) j) :=
    rationalAdd_primrec.to_comp.comp (ht j) (rationalAffine_comp W.W2 b.b2 hz j)
  exact normalizeWithPlan_comp eps last hp ha i

end CoconutDecember.PET1EffectiveWindow.Tail

namespace CoconutDecember.PET1EffectiveWindow.Head

open I4 I10 J2 J3 J4 J5 Arithmetic
open scoped BigOperators
local instance : Primcodable ℚ := rationalPrimcodable

variable {α : Type} [Primcodable α]

/-- Bounded summation with a variable number of sources, over a uniformly
computable total extension of the per-source coordinate. -/
theorem sumRange_comp {N : α → ℕ} {f : α → ℕ → ℚ}
    (hN : Computable N) (hf : Computable₂ f) :
    Computable (fun a => ∑ j ∈ Finset.range (N a), f a j) := by
  have hs : Computable₂ (fun (a : α) (p : ℕ × ℚ) => p.2 + f a p.1) :=
    rationalAdd_primrec.to_comp.comp₂ (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec hN (Computable.const 0) hs).of_eq ?_
  intro a
  induction N a with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, ih]

private def maxLoop (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | n+1 => max (maxLoop f n) (f (n+1))

private theorem maxLoop_spec (f : ℕ → ℚ) (n : ℕ) :
    (∀ i, i ≤ n → f i ≤ maxLoop f n) ∧ ∃ i ≤ n, maxLoop f n = f i := by
  induction n with
  | zero =>
    simp [maxLoop]
  | succ n ih =>
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hi with h | rfl
      · exact (ih.1 i (Nat.le_of_lt_succ h)).trans (le_max_left _ _)
      · exact le_max_right _ _
    · rcases le_total (maxLoop f n) (f (n+1)) with h | h
      · exact ⟨n+1, le_rfl, max_eq_right h⟩
      · obtain ⟨i, hi, he⟩ := ih.2
        exact ⟨i, hi.trans (Nat.le_succ _), (max_eq_left h).trans he⟩

private theorem maxScore_eq_maxLoop (f : ℕ → ℚ) (n : ℕ) :
    maxScore (fun i : Fin (n+1) => f i.val) = maxLoop f n := by
  apply le_antisymm
  · apply Finset.max'_le
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (maxLoop_spec f n).1 _ (Nat.le_of_lt_succ i.isLt)
  · obtain ⟨i, hi, h⟩ := (maxLoop_spec f n).2
    rw [h]
    exact sub_nonpos.mp (shiftScores_nonpos (fun j : Fin (n+1) => f j.val) ⟨i, Nat.lt_succ_of_le hi⟩)

private theorem if_comp {p : α → Prop} [DecidablePred p] {f g : α → ℚ}
    (hp : Computable (fun a => decide (p a))) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if p a then f a else g a) :=
  (Computable.cond hp hf hg).of_eq (by intro a; by_cases h : p a <;> simp [h])

theorem maxScore_comp {N : α → ℕ} {f : α → ℕ → ℚ} (hN : Computable N)
    (hf : Computable₂ f) :
    Computable (fun a => maxScore (fun i : Fin (N a+1) => f a i.val)) := by
  have hs : Computable₂ (fun (a : α) (p : ℕ × ℚ) => max p.2 (f a (p.1+1))) :=
    rationalMax_primrec.to_comp.comp₂ (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.succ.comp (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec hN (hf.comp Computable.id (Computable.const 0)) hs).of_eq ?_
  intro a
  rw [maxScore_eq_maxLoop]
  induction N a with
  | zero => rfl
  | succ n ih => exact congrArg (fun z => max z (f a (n+1))) ih

private theorem factorial_comp : Computable Nat.factorial := by
  have hs : Primrec₂ (fun (n r : ℕ) => (n+1)*r) :=
    Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd
  refine (Primrec.nat_rec₁ 1 hs).to_comp.of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Nat.factorial_succ] using congrArg (fun z => (n+1)*z) ih


theorem rationalExp_computable : Computable₂ J2.rationalExp := by
  let X := ℕ × ℚ
  have hr : Computable (fun p : X => termCount p.1) :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 6) Computable.fst)
      (Computable.const 3)
  have ht : Computable (fun p : X => taylor (termCount p.1) p.2) :=
    sumRange_comp hr (rationalDiv_primrec.to_comp.comp₂
      (rationalPow_primrec.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
      ((rationalNatCast_primrec.to_comp.comp factorial_comp).comp Computable.snd))
  have hge : PrimrecPred (fun p : X => -(p.1 : ℚ) ≤ p.2) :=
    rationalLE_primrec.comp (rationalNeg_primrec.comp (rationalNatCast_primrec.comp Primrec.fst))
      Primrec.snd
  have hlt : PrimrecPred (fun p : X => p.2 < -(p.1 : ℚ)) :=
    hge.not.of_eq (fun _ => not_le)
  have hz : PrimrecPred (fun p : X => p.2 = 0) :=
    Primrec.eq.comp Primrec.snd (Primrec.const 0)
  exact if_comp hz.decide.to_comp (Computable.const 1)
    (if_comp hlt.decide.to_comp (Computable.const 0)
      (rationalMax_primrec.to_comp.comp (Computable.const 0)
        (rationalMin_primrec.to_comp.comp (Computable.const 1) ht)))


private def oneWeight (p : ℕ × ℚ) : ℚ :=
  if p.2 = 0 then 1 else max 0 (rationalExp p.1 p.2)

private theorem oneWeight_comp : Computable oneWeight :=
  if_comp (p := fun p : ℕ × ℚ => p.2 = 0)
    ((Primrec.eq (α := ℚ)).decide.to_comp.comp Computable.snd (Computable.const (0:ℚ)))
    (Computable.const 1) (rationalMax_primrec.to_comp.comp (Computable.const 0)
      rationalExp_computable)

theorem sumFin_comp {N : α → ℕ} {f : α → ℕ → ℚ}
    (hN : Computable N) (hf : Computable₂ f) :
    Computable (fun a => ∑ j : Fin (N a), f a j.val) :=
  (sumRange_comp hN hf).of_eq (fun a => (Fin.sum_univ_eq_sum_range (f a) _).symm)

set_option maxHeartbeats 350000 in
/-- Every source is taken from the current row's complete cache. Only
indices in [0,N] are read, so any computable extension agrees on output. -/
theorem certifiedHead_comp_of_ops {k d : ℕ} {N : α → ℕ} {tol radius : α → ℚ}
    {q : α → Fin k → ℚ} {key : α → ℕ → Fin k → ℚ} {val : α → ℕ → Fin d → ℚ}
    (hN : Computable N) (ht : Computable tol) (hr : Computable radius)
    (hq : ∀ c, Computable (fun a => q a c))
    (hk : ∀ c, Computable₂ (fun a j => key a j c))
    (hv : ∀ c, Computable₂ (fun a j => val a j c))
    (hscale : Computable₂ (headScale k))
    (hexpBits : Computable (fun x : ℕ × ℚ × ℚ => exponentialBits x.1 x.2.1 x.2.2))
    (hvec : Computable (vectorBits d))
    (hround : Computable₂ (J1.roundDown (R := ℚ))) (lane : Fin d) :
    Computable (fun a => certifiedHead (tol a) (radius a) (q a)
      (fun j : Fin (N a + 1) => ⟨key a j.val, val a j.val⟩) lane) := by
  let size := fun a => N a + 1
  have hsize : Computable size := Computable.succ.comp hN
  let bits := fun a => exponentialBits (size a) (tol a) (radius a)
  have hbits : Computable bits := Computable.comp (f := fun x : ℕ × ℚ × ℚ => exponentialBits x.1 x.2.1 x.2.2) (g := fun a : α => (size a, tol a, radius a)) hexpBits (hsize.pair (ht.pair hr))
  let dot := fun a j => rationalDot (q a) (key a j)
  have hdot : Computable₂ dot := finSum_computable (f := fun (p : α × ℕ) c => q p.1 c * key p.1 p.2 c) (fun c =>
    rationalMul_primrec.to_comp.comp ((hq c).comp Computable.fst) (hk c))
  let bound := fun a => ∑ j : Fin (size a), |dot a j.val|
  have hb : Computable bound := sumFin_comp (N := size) (f := fun a j => |dot a j|) hsize (rationalAbs_primrec.to_comp.comp₂ hdot)
  have htol : Computable (fun a => scoreTolerance (tol a) (radius a)) :=
    rationalDiv_primrec.to_comp.comp ht (rationalMul_primrec.to_comp.comp (Computable.const 8)
      (rationalMax_primrec.to_comp.comp (Computable.const 1) hr))
  let score := fun a j => headScale k (scoreTolerance (tol a) (radius a)) (bound a) * dot a j
  have hs : Computable₂ score := rationalMul_primrec.to_comp.comp₂
    ((hscale.comp htol hb).comp Computable.fst) hdot
  let shift := fun a j => score a j - maxScore (fun i : Fin (N a+1) => score a i.val)
  have hshift : Computable₂ shift := rationalSub_primrec.to_comp.comp₂ hs
    ((maxScore_comp (N := N) (f := score) hN hs).comp Computable.fst)
  let weight := fun a j => oneWeight (bits a, shift a j)
  have hw : Computable₂ weight := oneWeight_comp.comp ((hbits.comp Computable.fst).pair hshift)
  have hn := sumFin_comp (N := size) (f := fun a j => weight a j * val a j lane) hsize (rationalMul_primrec.to_comp.comp₂ hw (hv lane))
  have hd := sumFin_comp (N := size) (f := weight) hsize hw
  change Computable (fun a => J1.roundDown (vectorBits d (tol a))
    ((∑ j : Fin (size a), weight a j.val * val a j.val lane) / ∑ j : Fin (size a), weight a j.val))
  exact hround.comp (hvec.comp ht) (rationalDiv_primrec.to_comp.comp hn hd)


theorem headScale_comp (k : ℕ) : Computable₂ (headScale k) := by
  let U := (k : ℚ) + 1
  have hw : Computable₂ scaleWidth := Tail.rowUnit_computable.comp₂
    (Tail.dyadicBits_computable.comp₂ (rationalDiv_primrec.to_comp.comp₂ Computable.fst
      (rationalMax_primrec.to_comp.comp (Computable.const 1) Computable.snd)))
  have hU : Computable (fun _ : ℚ × ℚ => U) := Computable.const _
  have hδ : Computable (fun p : ℚ × ℚ => scaleWidth p.1 p.2) := hw
  have hf := Tail.bisectionFuel_comp hδ (Computable.const (1 : ℚ)) hU
  have hroot := sqrtBracket_primrec.to_comp.comp
    (((Computable.const (k : ℚ)).pair hδ).pair (((Computable.const (1 : ℚ)).pair hU).pair hf))
  exact rationalDiv_primrec.to_comp.comp (Computable.const 1) (Computable.snd.comp hroot)

theorem exponentialBits_computable :
    Computable (fun x : ℕ × ℚ × ℚ => exponentialBits x.1 x.2.1 x.2.2) :=
  Tail.dyadicBits_computable.comp (rationalDiv_primrec.to_comp.comp
    (Computable.fst.comp Computable.snd)
    (rationalMul_primrec.to_comp.comp (rationalMul_primrec.to_comp.comp (Computable.const 8)
      (rationalNatCast_primrec.to_comp.comp Computable.fst))
      (rationalMax_primrec.to_comp.comp (Computable.const 1) (Computable.snd.comp Computable.snd))))

/-- Uniform effectiveness of the standard numerical J.3 head for a growing
cache, for all fixed query-key and value dimensions. -/
theorem certifiedHead_comp {k d : ℕ} {N : α → ℕ} {tol radius : α → ℚ}
    {q : α → Fin k → ℚ} {key : α → ℕ → Fin k → ℚ} {val : α → ℕ → Fin d → ℚ}
    (hN : Computable N) (ht : Computable tol) (hr : Computable radius)
    (hq : ∀ c, Computable (fun a => q a c))
    (hk : ∀ c, Computable₂ (fun a j => key a j c))
    (hv : ∀ c, Computable₂ (fun a j => val a j c)) (lane : Fin d) :
    Computable (fun a => certifiedHead (tol a) (radius a) (q a)
      (fun j : Fin (N a + 1) => ⟨key a j.val, val a j.val⟩) lane) :=
  certifiedHead_comp_of_ops (N := N) (q := q) (key := key) (val := val) hN ht hr hq hk hv (headScale_comp k) exponentialBits_computable
    (Tail.vectorBits_comp (Computable.const d) Computable.id) Tail.roundDown_computable lane


end CoconutDecember.PET1EffectiveWindow.Head

namespace CoconutDecember.PET1EffectiveWindow

open PET1NoDeadlineRE I4 PEJ5WindowMachineTime PEJ6StandardOnlineTrajectory
open PEJ6QuadraticWindowGain

local instance : Primcodable ℚ := Arithmetic.rationalPrimcodable

/-- Every successful standard row has one stored vector, also at EOS. -/
def stored {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)
    (w : Word) (k : ℕ) : Fin d → ℚ :=
  ((D.run w (k+1)).bind (fun s => s.hidden)).getD (fun _ => 0)

theorem stored_eq {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)
    {w k s x} (hs : D.run w (k+1) = some s) (hx : s.hidden = some x) :
    stored D w k = x := by simp [stored, hs, hx]

private theorem seen_iff {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)
    (w : Word) (t : ℕ) :
    D.Seen w t ↔ D.high ≤ stored D w (w.length + 1 + t) D.accept := by
  have he : Decoder.eos w + t = w.length + 1 + t + 1 := by unfold Decoder.eos; omega
  unfold Decoder.Seen
  rw [he]
  obtain ⟨s, x, hs, hx⟩ := D.run_has_hidden w (w.length + 1 + t)
  rw [stored_eq D hs hx]
  simp [hs, hx]

/-- Closed scan, including the first and last observations. -/
def closedScan (test : Word → ℕ → Bool) (w : Word) (H : ℕ) : Bool :=
  Nat.rec (test w 0) (fun j found => found || test w (j+1)) H

theorem closedScan_iff (test : Word → ℕ → Bool) (w : Word) (H : ℕ) :
    closedScan test w H = true ↔ ∃ t ≤ H, test w t = true := by
  induction H with
  | zero => simp [closedScan]
  | succ k ih =>
    change (closedScan test w k || test w (k+1)) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨t, ht, hh⟩ | hh)
      · exact ⟨t, by omega, hh⟩
      · exact ⟨k+1, le_rfl, hh⟩
    · rintro ⟨t, ht, hh⟩
      by_cases h : t ≤ k
      · exact Or.inl ⟨t, h, hh⟩
      · have : t = k+1 := by omega
        exact Or.inr (this ▸ hh)

theorem closedScan_computable (test : Word → ℕ → Bool) (h : Computable₂ test) :
    Computable₂ (closedScan test) := by
  apply Computable.nat_rec (h := fun (a : Word × ℕ) (s : ℕ × Bool) => s.2 || test a.1 (s.1+1)) Computable.snd (h.comp Computable.fst (Computable.const 0))
  exact Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
    (h.comp (Computable.fst.comp Computable.fst)
      (Computable.succ.comp (Computable.fst.comp Computable.snd)))

theorem window_of_stored {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)
    (h : Computable₂ fun w k => stored D w k D.accept) :
    Computable₂ (finiteWindowHit D.windowConfig) := by
  let test (w : Word) (t : ℕ) := decide (D.high ≤ stored D w (w.length+1+t) D.accept)
  have hi : Computable (fun x : Word × ℕ => x.1.length + 1 + x.2) :=
    Primrec.nat_add.to_comp.comp (Computable.succ.comp (Computable.list_length.comp Computable.fst))
      Computable.snd
  have ht : Computable₂ test :=
    Arithmetic.rationalLE_primrec.decide.to_comp.comp (Computable.const D.high)
      (h.comp Computable.fst hi)
  apply (closedScan_computable test ht).of_eq
  rintro ⟨w,H⟩
  apply Bool.eq_iff_iff.mpr
  rw [closedScan_iff, D.finiteWindowHit_iff_seen]
  simp [test, seen_iff]

end CoconutDecember.PET1EffectiveWindow

namespace CoconutDecember.PET1EffectiveWindow
open PET1NoDeadlineRE Arithmetic I4 I10 J5 PEJ6StandardOnlineTrajectory PEJ6QuadraticWindowGain
open scoped BigOperators

local instance : Primcodable ℚ := rationalPrimcodable

private theorem layerMax_nonneg {n : ℕ} (f : Fin n → ℚ) : 0 ≤ layerMax f :=
  Finset.le_max' _ _ (Finset.mem_insert_self ..)

theorem layerMax_computable {α : Type} [Primcodable α] {n : ℕ}
    (f : α → Fin n → ℚ) (hf : ∀ j, Computable fun a => f a j) :
    Computable (fun a => layerMax (f a)) := by
  induction n with
  | zero =>
    apply (Computable.const (0 : ℚ)).of_eq
    intro a
    exact le_antisymm (layerMax_nonneg _) (layerMax_le _ le_rfl (fun i => i.elim0))
  | succ n ih =>
    apply (rationalMax_primrec.to_comp.comp (hf 0)
      (ih (fun a i => f a i.succ) (fun i => hf i.succ))).of_eq
    intro a
    apply le_antisymm
    · exact max_le (layer_le_max _ _) (layerMax_le _ (layerMax_nonneg _) (fun i => layer_le_max _ _))
    · apply layerMax_le _ ((layerMax_nonneg _).trans (le_max_right _ _))
      exact Fin.cases (le_max_left _ _) (fun i => (layer_le_max (fun j => f a j.succ) i).trans (le_max_right _ _))

variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)

def radius (k : ℕ) (j : Fin L) : ℚ := standardRadius (D.model []) D.base k j

theorem radius_model (w : Word) (k : ℕ) : standardRadius (D.model w) D.base k = radius D k := rfl

theorem radius_computable (j : Fin L) : Computable (fun k => radius D k j) := by
  by_cases hj : j.val = 0
  · simp only [radius, standardRadius, windowRadius, if_pos hj]
    exact rationalMul_primrec.to_comp.comp (Computable.const _)
      (rationalNatCast_primrec.to_comp.comp (Computable.succ.comp Computable.succ))
  · simp only [radius, standardRadius, windowRadius, if_neg hj]
    exact Computable.const _

theorem evalConstant_fixed (k : ℕ) :
    modelEvalConstant net D.eps (radius D k) =
      modelEvalConstant net D.eps (standardBaseline (D.model []) D.base) := by
  apply modelEvalConstant_eq_of_after_first
  intro j hj
  simp [radius, standardRadius, windowRadius, Nat.ne_of_gt hj]

private theorem affineRadius_computable {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℚ)
    (bias : Fin m → ℚ) (margin : ℚ) (j : Fin L) :
    Computable (fun k => affineRadius W bias (radius D k j) margin) :=
  rationalAdd_primrec.to_comp.comp
    (rationalAdd_primrec.to_comp.comp
      (rationalMul_primrec.to_comp.comp (Computable.const _) (radius_computable D j))
      (Computable.const _)) (Computable.const _)

theorem factors_computable (j : Fin L) : Computable (fun k => modelFactors net D.eps (radius D k) j) := by
  have hg (h : Fin (net j).headCount) :
      Computable (fun k => (((net j).heads h).bounds (radius D k j)).G) :=
    rationalAdd_primrec.to_comp.comp (Computable.const 1)
      (rationalMul_primrec.to_comp.comp
        (rationalMul_primrec.to_comp.comp (Computable.const 2)
          (affineRadius_computable D _ _ 1 j))
        (affineRadius_computable D _ _ 0 j))
  unfold modelFactors LayerWeights.factorM upperM
  exact rationalAdd_primrec.to_comp.comp
    (rationalAdd_primrec.to_comp.comp (Computable.const 3)
      (rationalMul_primrec.to_comp.comp (Computable.const _)
        (rationalAdd_primrec.to_comp.comp (finSum_computable hg) (Computable.const _))))
    (Computable.const _)

def rowPlan (w : Word) (k : ℕ) (j : Fin L) : ℕ × ℚ :=
  headWritePlan true (rowPrecision D.coefficient 2 w.length (k+1)) D.dmax
    (modelEvalConstant net D.eps (radius D k)) (modelFactors net D.eps (radius D k)) j

theorem rowPlan_computable (j : Fin L) : Computable₂ (fun w k => rowPlan D w k j) := by
  let C := modelEvalConstant net D.eps (standardBaseline (D.model []) D.base)
  have hQ : Computable (fun z : Word × ℕ => rowPrecision D.coefficient 2 z.1.length (z.2+1)) :=
    (Effective.rowPrecision_primrec D.coefficient 2).to_comp.comp
      (Computable.list_length.comp Computable.fst) (Computable.succ.comp Computable.snd)
  have hm := layerMax_computable (fun k => modelFactors net D.eps (radius D k)) (factors_computable D)
  have hg : Computable (fun k => peGuard D.dmax C (modelFactors net D.eps (radius D k))) :=
    Tail.guardBits_computable.comp (rationalMul_primrec.to_comp.comp (Computable.const _) hm)
  have hu : Computable (fun z : Word × ℕ => rowUnit (rowPrecision D.coefficient 2 z.1.length (z.2+1))) :=
    rationalDiv_primrec.to_comp.comp (Computable.const 1)
      (rationalPow_primrec.to_comp.comp (Computable.const 2) hQ)
  have hbits := Primrec.nat_add.to_comp.comp hQ (hg.comp Computable.snd)
  have ht := rationalDiv_primrec.to_comp.comp
    (rationalDiv_primrec.to_comp.comp
      (rationalDiv_primrec.to_comp.comp hu (Computable.const 2)) (Computable.const C))
    ((factors_computable D j).comp Computable.snd)
  apply (hbits.pair ht).of_eq
  rintro ⟨w,k⟩
  simp only [rowPlan, evalConstant_fixed, headWritePlan, if_true, peStorageBits, peBudget]
  rfl

end CoconutDecember.PET1EffectiveWindow

namespace CoconutDecember.PET1EffectiveWindow
open PET1NoDeadlineRE Arithmetic I4 I10 J5 PEJ5KVOnline PEJ5KVRow PEJ6StandardOnlineTrajectory

local instance : Primcodable ℚ := rationalPrimcodable

/-- A row records the full hidden and the keys/values born at that row.
The outer function indexes fixed layers. Inner lists retain the native
head count and widths of each individual layer/head. -/
abbrev Snapshot (d L : ℕ) := (Fin d → ℚ) × (Fin L → List (List ℚ × List ℚ))

def blank (d L : ℕ) : Snapshot d L := (fun _ => 0, fun _ => [])

def pack {q v : ℕ} (x : KV q v) : List ℚ × List ℚ :=
  (List.ofFn x.key, List.ofFn x.value)

def unpack {q v : ℕ} (x : List ℚ × List ℚ) : KV q v :=
  ⟨fun i => x.1.getD i.val 0, fun i => x.2.getD i.val 0⟩

private theorem unpack_pack {q v : ℕ} (x : KV q v) : unpack (pack x) = x := by
  cases x with
  | mk key value =>
    unfold unpack pack
    congr 1 <;> funext i <;> simp

variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)

def record {k : ℕ} (s : State net (k+1)) : Snapshot d L :=
  (s.hidden.getD (fun _ => 0), fun j => List.ofFn (fun h => pack (s.cache j h (Fin.last k))))

def sample (w : Word) (k : ℕ) : Snapshot d L :=
  ((D.run w (k+1)).map record).getD (blank d L)

private theorem sample_record {w : Word} {k : ℕ} {s : State net (k+1)}
    (hr : D.run w (k+1) = some s) : sample D w k = record s := by simp [sample, hr]

def history (w : Word) (k : ℕ) : List (Snapshot d L) := (List.range k).map (sample D w)

private theorem history_get (w : Word) {k i : ℕ} (hi : i < k) :
    (history D w k).getD i (blank d L) = sample D w i := by
  simp [history, hi]

def cacheAt (k : ℕ) (hist : List (Snapshot d L)) : RowCache net k :=
  fun j h i => unpack (((hist.getD i.val (blank d L)).2 j).getD h.val ([],[]))

private theorem cacheAt_history (w : Word) {k : ℕ} {s : State net k}
    (hr : D.run w k = some s) : cacheAt k (history D w k) = s.cache := by
  funext j h i
  obtain ⟨old, _, ho, _⟩ := D.run_has_hidden w i.val
  have hp := standard_cache_persists (D.model w) D.base D.base_gt_one
    (Nat.succ_le_of_lt i.isLt) ho hr j h (Fin.last i.val)
  change unpack (((history D w k).getD i.val (blank d L)).2 j |>.getD h.val ([],[])) = _
  rw [history_get D w i.isLt, sample_record D ho]
  simp only [record]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos h.isLt, Fin.eta, Option.getD_some, unpack_pack]
  exact hp.1.symm

def prepared (w : Word) (k : ℕ) (hist : List (Snapshot d L)) : Fin d → ℚ :=
  let base := match tokenAt w k with
    | some t => D.embedding t
    | none => (hist.getD (k-1) (blank d L)).1
  fun i => base i + standardOffset (D.model w) D.base D.base_gt_one k

private theorem prepare_history (w : Word) (k : ℕ) {s : State net k}
    (hr : D.run w k = some s) :
    (D.input w k).prepare s.hidden = some (prepared D w k (history D w k)) := by
  cases ht : tokenAt w k with
  | some tok =>
    simp [Decoder.input, standardMode, Decoder.model, ht, prepared, PEJ6OnlineTrajectoryError.numericInput,
      Input.prepare]
  | none =>
    cases k with
    | zero => simp at ht
    | succ k =>
      obtain ⟨s', x, hs, hx⟩ := D.run_has_hidden w k
      rw [hr] at hs
      cases hs
      have hh := history_get D w (Nat.lt_succ_self k)
      rw [sample_record D hr] at hh
      unfold prepared
      simp only [ht, Nat.add_sub_cancel, hh, record, hx, Option.getD_some]
      simp [Decoder.input, standardMode, Decoder.model, ht, PEJ6OnlineTrajectoryError.numericInput, Input.prepare]

def layerPrefix (w : Word) (k : ℕ) (hist : List (Snapshot d L)) (t : ℕ) (ht : t ≤ L) :=
  referencePrefix net (standardRadius (D.model w) D.base k) D.bias D.eps true D.coefficient 2
    w.length D.dmax (cacheAt k hist) (prepared D w k hist) t ht

def nextAt (w : Word) (hist : List (Snapshot d L)) (k : ℕ) : Snapshot d L :=
  let out := layerPrefix D w k hist L le_rfl
  (out.hidden, fun j => List.ofFn (fun h => pack (out.cache j h (Fin.last k))))

def nextSample (w : Word) (hist : List (Snapshot d L)) : Snapshot d L :=
  nextAt D w hist hist.length

theorem nextSample_history (w : Word) (k : ℕ) : nextSample D w (history D w k) = sample D w k := by
  have hlen : (history D w k).length = k := by simp [history]
  unfold nextSample
  rw [hlen]
  unfold nextAt
  have hprev : ∃ s, D.run w k = some s := by
    cases k with
    | zero => exact ⟨PEJ5KVOnline.empty net, rfl⟩
    | succ k => exact (D.run_has_hidden w k).imp fun s h => h.choose_spec.1
  obtain ⟨s, hs⟩ := hprev
  have hgrid := PEJ5KVOnline.runOnline_onGrid net (standardRadius (D.model w) D.base)
    D.bias D.eps true D.coefficient 2 w.length D.dmax (D.input w) k hs
  unfold sample
  rw [D.run_succ, hs]
  simp only [Option.bind_some]
  unfold Decoder.advance
  rw [step_eq_reference _ _ _ _ _ _ _ _ _ _ hgrid]
  unfold referenceStep layerPrefix
  rw [prepare_history D w k hs, cacheAt_history D w hs]
  rfl

theorem sample_computable_of_next (hn : Computable₂ (nextSample D)) :
    Computable₂ (sample D) :=
  Computable.nat_strong_rec _ (Computable.option_some.comp₂ hn)
    (fun w k => congrArg some (nextSample_history D w k))

theorem stored_computable_of_next (hn : Computable₂ (nextSample D)) (j : Fin d) :
    Computable₂ (fun w k => stored D w k j) := by
  have h := Computable.fin_app.comp
    (Computable.fst.comp (sample_computable_of_next D hn)) (Computable.const j)
  apply h.of_eq
  rintro ⟨w,k⟩
  obtain ⟨s,x,hs,hx⟩ := D.run_has_hidden w k
  simp [sample_record D hs, record, hx, stored_eq D hs hx]

end CoconutDecember.PET1EffectiveWindow

namespace CoconutDecember.PET1EffectiveWindow
open PET1NoDeadlineRE Arithmetic I4 I10 J3 J5 PEJ6StandardOnlineTrajectory
local instance : Primcodable ℚ := rationalPrimcodable

variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)
abbrev RowInput (d L : ℕ) := Word × List (Snapshot d L)

def rowIndex (z : RowInput d L) := z.2.length
theorem rowIndex_comp : Computable (@rowIndex d L) := Computable.list_length.comp Computable.snd

theorem tokenAt_computable : Computable₂ tokenAt := by
  have hm : Primrec (fun w : Word => w.map (fun b => if b then (2 : Fin 4) else 1)) :=
    Primrec.list_map Primrec.id (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true)) (Primrec.const 2) (Primrec.const 1))
  have h := Primrec.list_cons.comp (Primrec.const 0) (Primrec.list_append.comp hm (Primrec.const [3]))
  apply (Computable.list_getElem?.comp (h.to_comp.comp Computable.fst) Computable.snd).of_eq
  rintro ⟨w,i⟩
  exact congrFun (rawAt_eq_tokenAt w) i

theorem offset_computable : Computable₂
    (fun w k => standardOffset (D.model w) D.base D.base_gt_one k) := by
  obtain ⟨code,hc,hs⟩ := D.framedPosition_encoded_computable
  apply (rationalNeg_primrec.to_comp.comp
    (rationalDiv_primrec.to_comp.comp
      (rationalNatCast_primrec.to_comp.comp (Computable.fst.comp hc))
      (rationalNatCast_primrec.to_comp.comp (Computable.snd.comp hc)))).of_eq
  rintro ⟨w,k⟩
  have hr := (hs w k).2
  rw [D.position_returns] at hr
  exact (Option.some.inj hr).symm

private def previousCoordinate (i : Fin d) (z : RowInput d L) : ℚ :=
  (z.2.getD (rowIndex z-1) (blank d L)).1 i

private theorem previous_comp (i : Fin d) : Computable (@previousCoordinate d L i) := by
  have hn : Computable (fun z : RowInput d L => rowIndex z - 1) :=
    Primrec.nat_sub.to_comp.comp rowIndex_comp (Computable.const 1)
  have hs : Computable (fun z : RowInput d L => z.2.getD (rowIndex z-1) (blank d L)) :=
    (Primrec.list_getD (blank d L)).to_comp.comp Computable.snd hn
  exact (Computable.fin_app (n := d) (σ := ℚ)).comp (Computable.fst.comp hs) (Computable.const i)

private def baseCoordinate (i : Fin d) (z : RowInput d L) : ℚ :=
  Option.casesOn (tokenAt z.1 (rowIndex z)) (previousCoordinate i z) (fun t => D.embedding t i)

private theorem embedding_comp (i : Fin d) : Computable (fun t => D.embedding t i) := by
  let tbl : Fin 4 → ℚ := fun t => D.embedding t i
  exact (Computable.fin_app (n := 4) (σ := ℚ)).comp (g := fun _ : Fin 4 => tbl)
    (h := id) (Computable.const tbl) Computable.id

private theorem base_comp (i : Fin d) : Computable (baseCoordinate D i) :=
  Computable.option_casesOn (g := fun (_ : RowInput d L) t => D.embedding t i)
    (tokenAt_computable.comp Computable.fst rowIndex_comp) (previous_comp i)
    ((embedding_comp D i).comp Computable.snd).to₂

private theorem prepared_coordinate_eq (i : Fin d) (z : RowInput d L) :
    prepared D z.1 (rowIndex z) z.2 i =
    baseCoordinate D i z + standardOffset (D.model z.1) D.base D.base_gt_one (rowIndex z) := by
  unfold prepared baseCoordinate
  cases tokenAt z.1 (rowIndex z) <;> rfl

theorem prepared_comp (i : Fin d) :
    Computable (fun z : RowInput d L => prepared D z.1 (rowIndex z) z.2 i) := by
  simp_rw [prepared_coordinate_eq]
  exact rationalAdd_primrec.to_comp.comp (base_comp D i)
    ((offset_computable D).comp Computable.fst rowIndex_comp)

def pastKV (j : Fin L) (h : Fin (net j).headCount) (z : RowInput d L) (i : ℕ) :
    KV ((net j).heads h).qkDim ((net j).heads h).valueDim :=
  unpack (((z.2.getD i (blank d L)).2 j).getD h.val ([],[]))

private theorem past_pair_comp (j : Fin L) (h : Fin (net j).headCount) :
    Computable₂ (fun (z : RowInput d L) i => ((z.2.getD i (blank d L)).2 j).getD h.val ([],[])) :=
  (Primrec.list_getD ([],[])).to_comp.comp
    (Computable.fin_app.comp (Computable.snd.comp
      ((Primrec.list_getD (blank d L)).to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd))
      (Computable.const j)) (Computable.const h.val)

theorem past_key_comp (j : Fin L) (h : Fin (net j).headCount) (c : Fin ((net j).heads h).qkDim) :
    Computable₂ (fun z i => (pastKV j h z i).key c) :=
  (Primrec.list_getD (0 : ℚ)).to_comp.comp (Computable.fst.comp (past_pair_comp j h)) (Computable.const c.val)

theorem past_value_comp (j : Fin L) (h : Fin (net j).headCount) (c : Fin ((net j).heads h).valueDim) :
    Computable₂ (fun z i => (pastKV j h z i).value c) :=
  (Primrec.list_getD (0 : ℚ)).to_comp.comp (Computable.snd.comp (past_pair_comp j h)) (Computable.const c.val)

def planAt (j : Fin L) (z : RowInput d L) := rowPlan D z.1 (rowIndex z) j

theorem planAt_comp (j : Fin L) : Computable (planAt D j) :=
  (rowPlan_computable D j).comp Computable.fst rowIndex_comp

def liveKV (j : Fin L) (h : Fin (net j).headCount) (x : RowInput d L → Fin d → ℚ)
    (z : RowInput d L) (i : ℕ) : KV ((net j).heads h).qkDim ((net j).heads h).valueDim :=
  if i = rowIndex z then roundKV (planAt D j z).1 (projectKV ((net j).heads h) (x z)) else pastKV j h z i

theorem live_eq_write (j : Fin L) (h : Fin (net j).headCount) (x : RowInput d L → Fin d → ℚ)
    (z : RowInput d L) (i : Fin (rowIndex z+1)) :
    liveKV D j h x z i.val = writeCache (planAt D j z).1
      (cacheAt (rowIndex z) z.2 j h) (projectKV ((net j).heads h) (x z)) i := by
  refine Fin.lastCases ?_ (fun ix => ?_) i
  · simp [liveKV]
  · simp [liveKV, Nat.ne_of_lt ix.isLt, pastKV, cacheAt]

theorem live_key_comp (j : Fin L) (h : Fin (net j).headCount) {x : RowInput d L → Fin d → ℚ}
    (hx : ∀ c, Computable fun z => x z c) (c : Fin ((net j).heads h).qkDim) :
    Computable₂ (fun z i => (liveKV D j h x z i).key c) := by
  let W := (net j).heads h
  have test : Computable (fun p : RowInput d L × ℕ => decide (p.2 = rowIndex p.1)) := Primrec.eq.decide.to_comp.comp Computable.snd (rowIndex_comp.comp Computable.fst)
  have hf := Tail.roundDown_computable.comp (Computable.fst.comp (planAt_comp D j))
    (Tail.rationalAffine_comp W.WK W.bK hx c)
  apply (Computable.cond test (hf.comp Computable.fst) (past_key_comp j h c)).of_eq
  rintro ⟨z,i⟩
  by_cases he : i = rowIndex z <;> simp [liveKV, he, roundKV, projectKV, W]

theorem live_value_comp (j : Fin L) (h : Fin (net j).headCount) {x : RowInput d L → Fin d → ℚ}
    (hx : ∀ c, Computable fun z => x z c) (c : Fin ((net j).heads h).valueDim) :
    Computable₂ (fun z i => (liveKV D j h x z i).value c) := by
  let W := (net j).heads h
  have test : Computable (fun p : RowInput d L × ℕ => decide (p.2 = rowIndex p.1)) := Primrec.eq.decide.to_comp.comp Computable.snd (rowIndex_comp.comp Computable.fst)
  have hf := Tail.roundDown_computable.comp (Computable.fst.comp (planAt_comp D j))
    (Tail.rationalAffine_comp W.WV W.bV hx c)
  apply (Computable.cond test (hf.comp Computable.fst) (past_value_comp j h c)).of_eq
  rintro ⟨z,i⟩
  by_cases he : i = rowIndex z <;> simp [liveKV, he, roundKV, projectKV, W]

end CoconutDecember.PET1EffectiveWindow

namespace CoconutDecember.PET1EffectiveWindow.Forward

open PET1NoDeadlineRE PET1StandardRun.RationalRun PEB4CompactRuleWiring PEB4StandardEOSHandoff
open PEFixedMachine PEJ6StandardOnlineTrajectory I4

private def birthIndex : PEBirthRange.Birth → Fin 4
  | .bos => 0
  | .zero => 1
  | .one => 2
  | .eos => 3
  | .generated => 0

theorem tokenAt_compiled (w : Word) (i : Fin (w.length+2)) :
    tokenAt w i.val = some (birthIndex (PEGeometricReference.prompt w.get i)) := by
  unfold PEGeometricReference.prompt
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [Fin.cases_succ]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.lastCases_last, Fin.val_succ, Fin.val_last, birthIndex] using tokenAt_eos w
    · simp only [Fin.lastCases_castSucc, Fin.val_succ, Fin.val_castSucc]
      rw [tokenAt_word]
      change some (if w.get k then (2 : Fin 4) else 1) = some (birthIndex (if w.get k then .one else .zero))
      cases w.get k <;> rfl

variable {q m k : ℕ}

theorem standard_rows (P : Program q m) (eps : ℚ) (a : ℕ) (w : Word) :
    tokenAt w = (PET1RationalEps.standardModel P eps a w.get).rows := by
  funext i
  change tokenAt w i = if h : i < w.length+2 then
    some (birthIndex (PEGeometricReference.prompt w.get ⟨i,h⟩)) else none
  split
  · rename_i h
    exact tokenAt_compiled w ⟨i,h⟩
  · rename_i h
    exact tokenAt_feedback w (by omega)

def decoder (P : Program q m) (eps : ℚ) (hε : 0 < eps) : Decoder (PET1RationalEps.weights P eps) where
  embedding := (PET1RationalEps.standardModel P eps 0 (Fin.elim0 : Fin 0 → Bool)).embedding
  bias := fun j => I4.LayerBiases.zero _
  eps := eps
  eps_pos := hε
  base := compactBase m
  base_gt_one := PEFixedBudgets.base_gt_one m
  coefficient := rationalPrecisionCoefficient P eps
  coefficient_pos := by
    exact (PET1RationalEps.precisionFloor_pos P eps).trans_le
      ((le_max_left _ _).trans (le_max_left _ _))
  dmax := width q m + width q m
  dimension_le := le_rfl
  query_le := fun j h => by rw [(PET1RationalEps.head_dimensions P eps j h).1]; exact Nat.le_add_right _ _
  value_le := fun j h => by rw [(PET1RationalEps.head_dimensions P eps j h).2]; exact Nat.le_add_right _ _
  accept := Fin.castAdd _ (layout P).accept
  low := 0
  high := 1/4
  gap := by norm_num

theorem model_eq (P : Program q m) (eps : ℚ) (hε : 0 < eps) (w : Word) :
    (decoder P eps hε).model w =
      PET1RationalEps.standardModel P eps (rationalPrecisionCoefficient P eps) w.get := by
  unfold Decoder.model
  rw [standard_rows P eps (rationalPrecisionCoefficient P eps) w]
  rfl

theorem run_eq (P : Program q m) (eps : ℚ) (hε : 0 < eps) (w : Word) (k : ℕ) :
    (decoder P eps hε).run w k =
      PET1RationalEps.run P eps (rationalPrecisionCoefficient P eps) w.get k := by
  unfold Decoder.run PET1RationalEps.run
  rw [model_eq]
  rfl

/-- The five-layer rational construction recognizes the simulation language on
the same stored states, with EOS as the time-zero observation. -/
theorem recognizes_machine {Q Γ : Type*} [DecidableEq Γ] (M : Machine Q Γ)
    (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k) (eps : ℚ) (hε : 0 < eps) :
    (decoder (M.compileWith eQ eΓ) eps hε).Recognizes
      (fun w => ∃ t, (M.run (M.start w.get) t).state ∈ M.accepting) := by
  let P := M.compileWith eQ eΓ
  constructor
  · rintro w ⟨t, ht⟩
    have rows := (theorem1_standard_simulation M eQ eΓ eps hε w.length w.get).1
    obtain ⟨s,x,hs,hx,hstore,_⟩ := rows t
    refine ⟨t,s,x,(run_eq P eps hε w _).trans hs,hx,?_⟩
    apply (runStored_threshold P _ (by omega) w.get hstore (1/4) (by norm_num) le_rfl).2
    exact (PEB4CompactEOSDriver.reference_accepting_iff M eQ eΓ w.get t).2 ht
  · intro w hn t s x hs hx
    have h := (theorem1_standard_simulation M eQ eΓ eps hε w.length w.get).2.2 t
      (fun j _ hj => hn ⟨j,hj⟩)
    exact h.2 t le_rfl s x ((run_eq P eps hε w _).symm.trans hs) hx

end CoconutDecember.PET1EffectiveWindow.Forward

namespace CoconutDecember.PET1EffectiveWindow
open PET1NoDeadlineRE Arithmetic I4 I10 J3 J5 PEJ5KVRow PEJ5WindowMachineTime
open PEJ6StandardOnlineTrajectory

local instance : Primcodable ℚ := rationalPrimcodable

variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)

private def projected (j : Fin L) (h : Fin (net j).headCount)
    (x : RowInput d L → Fin d → ℚ) (z : RowInput d L) :=
  certifiedProjectedOnline ((net j).heads h) (radius D (rowIndex z) j) (x z)
    true D.coefficient 2 z.1.length D.dmax (modelEvalConstant net D.eps (radius D (rowIndex z)))
    (modelFactors net D.eps (radius D (rowIndex z))) j (cacheAt (rowIndex z) z.2 j h)

private theorem projected_comp (j : Fin L) (h : Fin (net j).headCount) {x : RowInput d L → Fin d → ℚ}
    (hx : ∀ c, Computable fun z => x z c) (lane : Fin ((net j).heads h).valueDim) :
    Computable (fun z => (projected D j h x z).2 lane) := by
  let W := (net j).heads h
  have hV : Computable (fun z : RowInput d L => (W.bounds (radius D (rowIndex z) j)).V) :=
    rationalAdd_primrec.to_comp.comp
      (rationalAdd_primrec.to_comp.comp
        (rationalMul_primrec.to_comp.comp (Computable.const _)
          ((radius_computable D j).comp rowIndex_comp)) (Computable.const _)) (Computable.const 1)
  have hc := Head.certifiedHead_comp rowIndex_comp (Computable.snd.comp (planAt_comp D j)) hV
    (Tail.rationalAffine_comp W.WQ W.bQ hx) (live_key_comp D j h hx) (live_value_comp D j h hx) lane
  apply hc.of_eq
  intro z
  change certifiedHead _ _ _ (fun i : Fin (rowIndex z+1) => liveKV D j h x z i.val) lane = _
  have eqc : (fun i : Fin (rowIndex z+1) => liveKV D j h x z i.val) = _ :=
    funext (live_eq_write D j h x z)
  rw [eqc]
  rfl

private def before (t : ℕ) (ht : t ≤ L) (z : RowInput d L) : Fin d → ℚ :=
  (layerPrefix D z.1 (rowIndex z) z.2 t ht).hidden

private theorem before_comp (t : ℕ) (ht : t ≤ L) (i : Fin d) :
    Computable (fun z => before D t ht z i) := by
  induction t generalizing i with
  | zero => exact prepared_comp D i
  | succ t ih =>
    let j : Fin L := ⟨t, ht⟩
    let x := before D t (Nat.le_of_succ_le ht)
    have hx : ∀ c, Computable fun z => x z c := ih _
    let W := net j
    let heads := fun z h => (projected D j h x z).2
    let cat := fun z => concatHeads W.valueDims (heads z)
    have hcat (c : Fin (∑ h, W.valueDims h)) : Computable (fun z => cat z c) := by
      let u := (finSigmaFinEquiv (n := W.valueDims)).symm c
      exact projected_comp D j u.1 hx u.2
    have hr (c : Fin d) := rationalAdd_primrec.to_comp.comp (hx c)
      (Tail.rationalAffine_comp W.WO (D.bias j).bO hcat c)
    exact Tail.rationalLayerTail_comp W (D.bias j) D.eps (decide (j.val+1=L))
      (planAt_comp D j) hr i

private theorem current_packed_comp (j : Fin L) (h : Fin (net j).headCount) :
    Computable (fun z : RowInput d L =>
      pack ((layerPrefix D z.1 (rowIndex z) z.2 L le_rfl).cache j h (Fin.last (rowIndex z)))) := by
  let x := before D j.val j.isLt.le
  have hx : ∀ c, Computable fun z => x z c := before_comp D j.val j.isLt.le
  have hk c := (live_key_comp D j h hx c).comp Computable.id rowIndex_comp
  have hv c := (live_value_comp D j h hx c).comp Computable.id rowIndex_comp
  apply ((Computable.list_ofFn hk).pair (Computable.list_ofFn hv)).of_eq
  intro z
  unfold layerPrefix
  rw [referencePrefix_cache]
  exact congrArg pack (live_eq_write D j h x z (Fin.last (rowIndex z)))

theorem nextSample_computable : Computable₂ (nextSample D) :=
  (finComputable (before_comp D L le_rfl)).pair
    (finComputable (fun j => Computable.list_ofFn (current_packed_comp D j)))

/-- One fixed standard decoder, all words and rows, and any chosen readout. -/
theorem storedCoordinate_computable (j : Fin d) : Computable₂ (fun w k => stored D w k j) :=
  stored_computable_of_next D (nextSample_computable D) j

/-- The numerator/sign/denominator-minus-one output is available in the
same wire format as the no-deadline threshold reader. -/
theorem storedWire_computable (j : Fin d) :
    Computable₂ (fun w k => Effective.ratWire (stored D w k j)) :=
  ratWire_primrec.to_comp.comp (storedCoordinate_computable D j)

theorem finiteWindowHit_computable : Computable₂ (finiteWindowHit D.windowConfig) :=
  window_of_stored D (storedCoordinate_computable D D.accept)

theorem language_re {language : Word → Prop} (hr : D.Recognizes language) : REPred language :=
  D.language_re_of_computable_window hr (finiteWindowHit_computable D)

theorem tm_accepts :
    ∃ c : Turing.ToPartrec.Code,
      @Turing.TM2.Supports _ _ _ _ ⟨Turing.PartrecToTM2.trNormal c .halt⟩
        Turing.PartrecToTM2.tr (Turing.PartrecToTM2.codeSupp c .halt) ∧
      ∀ w : Word, (StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
        (Turing.PartrecToTM2.init c [Encodable.encode w])).Dom ↔ D.Accepts w := by
  have he := finiteWindowHit_computable D
  obtain ⟨c, hs, hd⟩ := binaryEncodedMachine_dom (Partrec.rfind he.partrec.to₂)
  exact ⟨c, hs, fun w => (hd w).trans (D.window_search_dom_iff w)⟩

/-- Both directions with their native machine interfaces. The simulator is
chosen at the requested ε before quantifying over words. The upper inclusion
applies to every fixed geometric decoder recognizing with a gap. -/
theorem theorem1_standard_recognition {Q Γ : Type*} [DecidableEq Γ] {q k : ℕ}
    (M : PEFixedMachine.Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k)
    (eps : ℚ) (hε : 0 < eps) :
    (Forward.decoder (M.compileWith eQ eΓ) eps hε).Recognizes
        (fun w => ∃ t, (M.run (M.start w.get) t).state ∈ M.accepting) ∧
    (∀ {width depth : ℕ} {weights : Fin depth → LayerWeights width}
      (D' : Decoder weights) {language : Word → Prop}, D'.Recognizes language → REPred language) :=
  ⟨Forward.recognizes_machine M eQ eΓ eps hε, fun D' _ h => language_re D' h⟩

/-- Apply the general upper inclusion to the very decoder compiled in the
standard simulation, on the original list of binary input symbols. -/
theorem simulated_language_re {Q Γ : Type*} [DecidableEq Γ] {q k : ℕ}
    (M : PEFixedMachine.Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k)
    (eps : ℚ) (hε : 0 < eps) :
    REPred (fun w : Word => ∃ t, (M.run (M.start w.get) t).state ∈ M.accepting) :=
  language_re (Forward.decoder (M.compileWith eQ eΓ) eps hε)
    (Forward.recognizes_machine M eQ eΓ eps hε)

end CoconutDecember.PET1EffectiveWindow

namespace CoconutDecember.PET1EffectiveWindow.Boundary

open CoconutDecember I4 I10 PET1NoDeadlineRE PEJ6StandardOnlineTrajectory

private def swapLayer : LayerWeights 2 where
  headCount := 0
  heads := Fin.elim0
  ffnDim := 2
  WO := 0
  W1 i j := if i = j then 1 else -1
  W2 i j := if i = j then -1 else 1

private def swapNet : Fin 1 → LayerWeights 2 := fun _ => swapLayer

private def swap (hi : ℚ) : Decoder swapNet where
  embedding _ i := if i = 0 then 1 else -1
  bias _ := LayerBiases.zero _
  eps := 1
  eps_pos := by decide
  base := 1025/1024
  base_gt_one := by norm_num
  coefficient := 1
  coefficient_pos := by decide
  dmax := 2
  dimension_le := le_rfl
  query_le _ h := Fin.elim0 h
  value_le _ h := Fin.elim0 h
  accept := 0
  low := hi-1
  high := hi
  gap := by linarith

private def observed {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)
    (w : Word) (t : ℕ) : Option ℚ := do
  let state ← D.run w (Decoder.eos w+t)
  let x ← state.hidden
  return x D.accept


private def eosValue : ℚ := -4843165 / 8388608

#guard observed (swap eosValue) [] 0 == some eosValue
#guard PEJ5WindowMachineTime.finiteWindowHit (swap eosValue).windowConfig [] 0
#guard !PEJ5WindowMachineTime.finiteWindowHit (swap (eosValue + 1/8388608)).windowConfig [] 0
#guard !PEJ5WindowMachineTime.finiteWindowHit (swap 0).windowConfig [] 0
#guard PEJ5WindowMachineTime.finiteWindowHit (swap 0).windowConfig [] 1

end CoconutDecember.PET1EffectiveWindow.Boundary

namespace CoconutDecember.PET1EffectiveWindow.Boundary
open CoconutDecember I4 I10 PET1NoDeadlineRE PEJ6StandardOnlineTrajectory PEJ5KVOnline

private theorem one_normalizes (p : ℕ × ℚ) (last : Bool) (eps : ℚ) (x : Fin 1 → ℚ) :
    normalizeWithPlan p last eps x 0 = 0 := by
  have hc : J4.centered x 0 = 0 := by
    simp [J4.centered, J4.rationalMean]
  simp only [normalizeWithPlan, J5.normalizeOnGrid, J4.normalize, hc, zero_div, J1.roundDown_zero]

private theorem every_written_zero {net : Fin 1 → LayerWeights 1} (D : Decoder net)
    (w : Word) (k : ℕ) (s : State net (k+1)) (y : Fin 1 → ℚ)
    (hs : D.run w (k+1) = some s) (hy : s.hidden = some y) : y 0 = 0 := by
  unfold Decoder.run runStandardOnline at hs
  rw [runOnline_eq_reference] at hs
  simp only [referenceOnline] at hs
  obtain ⟨prev, _, hnext⟩ := Option.bind_eq_some_iff.mp hs
  unfold referenceStep at hnext
  obtain ⟨x, _, he⟩ := Option.bind_eq_some_iff.mp hnext
  have h := congrArg (fun t : State net (k+1) => t.hidden) (Option.some.inj he)
  rw [hy] at h
  have hv := congrFun (Option.some.inj h) 0
  exact hv.symm.trans (one_normalizes _ _ _ _)

/-- Every actual final layer in residual dimension 1 writes zero because
the centered vector vanishes, regardless of the attention data or FFN. -/
theorem never_for_positive_threshold {net : Fin 1 → LayerWeights 1} (D : Decoder net)
    (hpos : 0 < D.high) (w : Word) :
    (∀ H, PEJ5WindowMachineTime.finiteWindowHit D.windowConfig w H = false) ∧
    ¬ (Search.runUntilAcceptance (PEJ5WindowMachineTime.finiteWindowHit D.windowConfig) w).Dom := by
  have miss (t : ℕ) : ¬ D.Seen w t := by
    rintro ⟨s,y,hs,hy,hit⟩
    have he : Decoder.eos w + t = (w.length+1+t)+1 := by unfold Decoder.eos; omega
    generalize hlen : Decoder.eos w+t = n at s hs
    cases n with
    | zero => omega
    | succ k =>
      have hy' : s.hidden = some y := by assumption
      have hz := every_written_zero D w k s y hs hy'
      have hacc : D.accept = 0 := Subsingleton.elim _ _
      rw [hacc, hz] at hit
      exact (not_le_of_gt hpos) hit
  constructor
  · intro H
    apply Bool.eq_false_iff.mpr
    intro hhit
    obtain ⟨t,_,ht⟩ := (D.finiteWindowHit_iff_seen w H).mp hhit
    exact miss t ht
  · rw [D.window_search_dom_iff]
    rintro ⟨t,ht⟩
    exact miss t ht

end CoconutDecember.PET1EffectiveWindow.Boundary
