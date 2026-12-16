import Coconut.F4UniformMomentRun

/-! # A returned F.4 packet at the reciprocal entry
145-page manuscript e882d36c, pp.106–107.  The unit and start rows of
the caller are simultaneous. The intermediate carrier update below is
a projection identity and contributes no extra execution step.
-/

namespace Coconut.F4ReciprocalEntry

noncomputable section
open F4UniformMomentRun F4UniformMomentRun.Caller
open F4FixedFeedbackSchedule.CallerBank (Port BankWidth)
open F4ReciprocalTape (Cell Sources)
open F4ClippedRatio (workBits rounds)
open F4ReciprocalBitStream (frame)
open ConstantParserPrefixCost (binary)
open EncodedConstantParser (bitStack)
open ScaleBounds (Bounded)
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot)
open FiniteCircuit (basis dot)
open Bus.Wide (project)
open Reciprocal (addr wrap)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option quotPrecheck false

abbrev a := 156
abbrev width := a+2+2+2

theorem bank_width : BankWidth = 79 := by decide

/-- The first ten addresses are the interface, in physical source order
specified by the ten equations below. -/
def ten : Fin 10 ↪ Fin a := Fin.castLEEmb (by decide)

def portNum : Port → ℕ
  | .carrier => 0
  | .obsA => 1
  | .obsB => 2
  | .bits false => 4
  | .bits true => 5
  | .x => 10
  | .y => 11
  | .run => 12
  | .retire => 13
  | .pc i => 14+i.val
  | .bank i => 29+i.val

theorem port_bank (i : Fin BankWidth) : i.val < 79 := i.isLt.trans_eq bank_width

theorem port_range (j : Port) :
    portNum j < 3 ∨ portNum j = 4 ∨ portNum j = 5 ∨
      (10 ≤ portNum j ∧ portNum j ≤ 107) := by
  cases j with
  | bits b => cases b <;> decide
  | pc i => simp only [portNum]; omega
  | bank i => have := port_bank i; simp only [portNum]; omega
  | _ => decide

theorem port_inj : Function.Injective portNum := by
  intro i j h
  cases i <;> cases j
  all_goals try casesm* Bool
  all_goals simp [portNum] at h ⊢ <;> omega

def F : F4FixedFeedbackSchedule.CallerBank.Layout a where
  toFun j := ⟨portNum j, by have := port_range j; unfold a; omega⟩
  inj' _ _ h := port_inj (congrArg Fin.val h)

def aux : Bus.Aux F where
  reg := ⟨fun i => ⟨6+i.val, by unfold a; omega⟩, by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  apart i j h := by
    have eq : 6+i.val = portNum j := congrArg Fin.val h
    have := port_range j
    omega

def T := aux.termSlots
def Q := aux.reg 3
def g : Fin a := 108

theorem wiring : Bus.Wiring F T Q := aux.wiring

/-- Fix two shared pins independently of the enumeration of tape cells. -/
def orderH : Cell ≃ Fin 49 :=
  let h : Cell ≃ Fin 49 := Fintype.equivFinOfCardEq (by decide)
  h.trans (Equiv.swap (h .h) 0)

theorem orderH_unit : orderH .h = 0 := by simp [orderH]

def order : Cell ≃ Fin 49 :=
  orderH.trans (Equiv.swap (orderH (.data .out)) 1)

theorem order_unit : order .h = 0 := by
  have hn : (0 : Fin 49) ≠ orderH (.data .out) := by
    rw [← orderH_unit]
    exact orderH.injective.ne (by decide)
  rw [order, Equiv.trans_apply, orderH_unit]
  exact Equiv.swap_apply_of_ne_of_ne hn (by decide)

theorem order_out : order (.data .out) = 1 := by simp [order]

def pinNum (j : Fin 49) : ℕ :=
  if j.val = 0 then 0 else if j.val = 1 then 29 else 107+j.val

def e : F4ReciprocalTape.Layout a where
  toFun c := ⟨pinNum (order c), by unfold pinNum a; split_ifs <;> omega⟩
  inj' := by
    intro i j h
    have eq : pinNum (order i) = pinNum (order j) := congrArg Fin.val h
    apply order.injective
    apply Fin.ext
    unfold pinNum at eq
    split_ifs at eq <;> omega

theorem unit_pin : e .h = F .carrier := by
  apply Fin.ext
  change pinNum (order .h) = 0
  rw [order_unit]; rfl

theorem dest_pin : e (.data .out) = F (.bank 0) := by
  apply Fin.ext
  change pinNum (order (.data .out)) = 29
  rw [order_out]; rfl

theorem pin_range (c : Cell) :
    e c = F .carrier ∨ e c = F (.bank 0) ∨ 109 ≤ (e c).val := by
  by_cases h : (order c).val = 0
  · exact .inl (congrArg e (order.injective ((Fin.ext h : order c = 0).trans order_unit.symm)) |>.trans unit_pin)
  by_cases d : (order c).val = 1
  · exact .inr (.inl (congrArg e (order.injective ((Fin.ext d : order c = 1).trans order_out.symm)) |>.trans dest_pin))
  right; right
  change 109 ≤ pinNum (order c)
  rw [pinNum, if_neg h, if_neg d]
  omega

theorem external (i : Fin a) (lo : 0 < i.val) (hi : i.val < 109) (out : i.val ≠ 29) :
    i ∉ Set.range e := by
  rintro ⟨c, rfl⟩
  rcases pin_range c with h|h|h
  · rw [h] at lo; exact (lt_irrefl 0) lo
  · rw [h] at out; exact out rfl
  omega

def s : Sources e where
  len := ten 3
  prec := F (.bits false)
  len_ext := external _ (by decide) (by decide) (by decide)
  prec_ext := external _ (by decide) (by decide) (by decide)

theorem free_aux (i : Fin a) (h : ∀ j, i ≠ F j) (q : i ≠ Q)
    (st : i ≠ T .stack) (sg : i ≠ T .sign) (ac : i ≠ T .acc) :
    Bus.Protected F T Q i := by
  refine ⟨h, ?_, q⟩
  intro j
  cases j with
  | stack => exact st
  | sign => exact sg
  | acc => exact ac
  | carrier => rw [wiring.unit]; exact h _
  | mag => rw [wiring.mag]; exact h _
  | active => rw [wiring.active]; exact h _
  | digit => rw [wiring.digit]; exact h _
  | source => rw [wiring.source]; exact h _
  | run => rw [wiring.start]; exact h _
  | done => rw [wiring.stop]; exact h _

theorem protected_len : Bus.Protected F T Q s.len := by
  apply free_aux
  · intro j he
    have eq : 3 = portNum j := congrArg Fin.val he
    have := port_range j
    omega
  all_goals exact fun h => absurd (congrArg Fin.val h) (by decide)

theorem pins : Reciprocal.Pins s F T Q g := by
  refine ⟨rfl,unit_pin,dest_pin,?_,?_,?_,?_,?_,?_,?_,protected_len.1 _,?_⟩
  · intro j hu hd
    rintro ⟨c,h⟩
    rcases pin_range c with h₁|h₁|h₁
    · exact hu (F.injective (h.symm.trans h₁))
    · exact hd (F.injective (h.symm.trans h₁))
    rw [h] at h₁
    change 109 ≤ portNum j at h₁
    have := port_range j
    omega
  · exact external _ (by decide) (by decide) (by decide)
  · exact external _ (by decide) (by decide) (by decide)
  · exact external _ (by decide) (by decide) (by decide)
  · exact external _ (by decide) (by decide) (by decide)
  · exact external _ (by decide) (by decide) (by decide)
  · apply free_aux
    · intro j he
      have eq : 108 = portNum j := congrArg Fin.val he
      have := port_range j
      omega
    all_goals exact fun h => absurd (congrArg Fin.val h) (by decide)
  · exact fun h => absurd (congrArg Fin.val h) (by decide)

/-- Interpret the ten preserved coordinates before the three pairs of pads. -/
theorem ten_eq :
    ten 0 = F .carrier ∧ ten 1 = F .obsA ∧ ten 2 = F .obsB ∧ ten 3 = s.len ∧
    ten 4 = F (.bits false) ∧ ten 5 = F (.bits true) ∧ ten 6 = T .stack ∧
    ten 7 = T .sign ∧ ten 8 = T .acc ∧ ten 9 = Q :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {d m : ℕ} {P : Plan d m} (R : PulseSpace P)

def which : Fin 7 ↪ Fin 26 where
  toFun := ![20,22,23,24,25,6,21]
  inj' := by
    have all : ∀ i j : Fin 7, (![20,22,23,24,25,6,21] : Fin 7 → Fin 26) i =
        (![20,22,23,24,25,6,21] : Fin 7 → Fin 26) j → i = j := by decide
    exact fun i j => all i j

def src (P : Plan d m) : Fin 7 ↪ Fin (base d) :=
  (which.trans (Fin.castLEEmb (Nat.le_add_right 26 P.extra))).trans (Caller.source P)

theorem src_low (P : Plan d m) (i : Fin 7) : 34 ≤ (src P i).val :=
  (extent P ⟨(which i).val, (which i).isLt.trans_le (Nat.le_add_right 26 P.extra)⟩).1

def field (P : Plan d m) : Fin 9 ↪ Fin (base d) where
  toFun j := if j.val = 0 then fixedSlot d 19 else if j.val = 1 then fixedSlot d 20
    else src P ⟨j.val-2,by omega⟩
  inj' := by
    intro i j h
    have u : (fixedSlot d 19).val = 19 := rfl
    have v : (fixedSlot d 20).val = 20 := rfl
    have n (j : Fin 7) : fixedSlot d 19 ≠ src P j ∧ fixedSlot d 20 ≠ src P j := by
      have := src_low P j
      constructor <;> intro he <;> have := congrArg Fin.val he <;> omega
    dsimp only at h
    split_ifs at h
    all_goals first
      | omega
      | exact ((n _).1 h).elim
      | exact ((n _).2 h).elim
      | exact ((n _).1 h.symm).elim
      | exact ((n _).2 h.symm).elim
      | have eq := congrArg Fin.val ((src P).injective h)
        dsimp only at eq
        omega

theorem field_lt (i : Fin 9) : (field P i).val < R.E := by
  have top := R.start_above
  change (if i.val = 0 then fixedSlot d 19 else if i.val = 1 then fixedSlot d 20
    else src P ⟨i.val-2,by omega⟩).val < R.E
  split_ifs
  · change 19 < R.E; omega
  · change 20 < R.E; omega
  · exact R.source_lt _

def scratch (i : Fin width) : Fin 512 :=
  ⟨if i.val=0 then 359 else 350+i.val,by
    have : i.val < 162 := i.isLt
    split <;> omega⟩

theorem above (j : Fin 512) : R.E ≤ (R.cell j).val := by
  change R.E ≤ R.E+R.w+1+j.val
  omega

/-- Only the nine operands are below E. S+359 is supplied in parallel
with PC.start. All remaining local cells lie in S+360 through S+511. -/
def space : Fin width ↪ Fin (base d) where
  toFun i := if h : 1 ≤ i.val ∧ i.val ≤ 9 then field P ⟨i.val-1, by omega⟩
    else R.cell (scratch i)
  inj' := by
    intro i j h
    dsimp only at h
    split_ifs at h
    · have := (field P).injective h
      have eq := congrArg Fin.val this
      dsimp only at eq
      omega
    · have low := field_lt R (⟨i.val-1, by omega⟩ : Fin 9)
      rw [h] at low
      exact (not_lt_of_ge (above R _) low).elim
    · have low := field_lt R (⟨j.val-1, by omega⟩ : Fin 9)
      rw [← h] at low
      exact (not_lt_of_ge (above R _) low).elim
    · have eq := congrArg Fin.val (R.cell.injective h)
      simp only [scratch] at eq
      split_ifs at eq <;> omega

theorem space_unit : space R (addr (ten 0)) = R.cell 359 := rfl
theorem space_obsA : space R (addr (ten 1)) = fixedSlot d 19 := rfl
theorem space_obsB : space R (addr (ten 2)) = fixedSlot d 20 := rfl
theorem space_length : space R (addr (ten 3)) = Caller.source P ⟨20,by omega⟩ := rfl
theorem space_precision : space R (addr (ten 4)) = Caller.source P ⟨22,by omega⟩ := rfl
theorem space_rounds : space R (addr (ten 5)) = Caller.source P ⟨23,by omega⟩ := rfl
theorem space_stack : space R (addr (ten 6)) = Caller.source P ⟨24,by omega⟩ := rfl
theorem space_sign : space R (addr (ten 7)) = Caller.source P ⟨25,by omega⟩ := rfl
theorem space_sum : space R (addr (ten 8)) = Caller.source P ⟨6,by omega⟩ := rfl
theorem space_counter : space R (addr (ten 9)) = Caller.source P ⟨21,by omega⟩ := rfl

theorem scratch_at (l : Fin width) (h : 10 ≤ l.val) :
    space R l = R.cell ⟨350+l.val,by have : l.val < 162 := l.isLt; omega⟩ := by
  change (if h : 1 ≤ l.val ∧ l.val ≤ 9 then field P ⟨l.val-1, by omega⟩
    else R.cell (scratch l)) = _
  rw [dif_neg (by omega)]
  congr 1
  apply Fin.ext
  change (if l.val=0 then 359 else 350+l.val) = _
  rw [if_neg (by omega)]

theorem complement (l : Fin width)
    (h : l ∉ Set.range (fun i => addr (ten i))) :
    ∃ k : Fin 512, 360 ≤ k.val ∧ space R l = R.cell k := by
  have high : 10 ≤ l.val := by
    by_contra! lt
    exact h ⟨⟨l.val,lt⟩,Fin.ext rfl⟩
  exact ⟨_,by change 360 ≤ 350+l.val; omega,scratch_at R l high⟩

theorem project_ten (x : Vec (base d)) (i : Fin 10) :
    project (space R) x (addr (ten i)) = x (space R (addr (ten i))) := rfl

/-- The only modified row reads the local unit. -/
def start : Groups.Group width 0 where
  A i := if i = addr (e (.pc .start)) then basis (addr (F .carrier)) else basis i
  C _ := 0
  D _ := 0

theorem start_eval (z : Vec width) :
    Groups.eval start z = Function.update z (addr (e (.pc .start))) (z (addr (F .carrier))) := by
  funext j
  change dot (if j = addr (e (.pc .start)) then basis (addr (F .carrier)) else basis j) z +
    dot (0 : Fin 0 → ℚ) _ = _
  rw [FiniteCircuit.dot_zero,add_zero]
  by_cases h : j = addr (e (.pc .start))
  · subst j; simp
  simp [h]

theorem high_pin (c : Cell) (n : c ≠ .h) : 10 ≤ (e c).val := by
  rcases pin_range c with h|h|h
  · exact (n (e.injective (h.trans unit_pin.symm))).elim
  · rw [h]; change 10 ≤ 29; decide
  omega

theorem start_ten (z : Vec width) (i : Fin 10) :
    Groups.eval start z (addr (ten i)) = z (addr (ten i)) := by
  have ne : addr (ten i) ≠ addr (e (.pc .start)) := by
    intro h
    have eq : i.val = (e (.pc .start)).val := congrArg Fin.val h
    have := high_pin (.pc .start) (by decide)
    omega
  rw [start_eval, Function.update_of_ne ne]

theorem start_box {z : Vec width} (h : Bounded 1 z) : Bounded 1 (Groups.eval start z) := by
  intro j
  rw [start_eval]
  by_cases hj : j = addr (e (.pc .start))
  · rw [hj, Function.update_self]; exact h _
  rw [Function.update_of_ne hj]; exact h _

theorem peel {p : ℕ} (z : Vec (p+2)) (off : ∀ i : Fin (p+2), p ≤ i.val → z i = 0) :
    z = Bus.extend (fun i => z (Fin.castAdd 2 i)) := by
  funext i
  refine Fin.addCases (m:=p) (n:=2) ?_ ?_ i
  · intro j; simp [Bus.extend]
  · intro j
    rw [off _ (show p ≤ p+j.val from Nat.le_add_right _ _)]
    simp [Bus.extend]

theorem packed (z : Vec width) (off : ∀ i : Fin width, a ≤ i.val → z i = 0) :
    z = wrap (fun j => z (addr j)) := by
  let z₁ : Vec (a+2+2) := fun i => z (Fin.castAdd 2 i)
  let z₂ : Vec (a+2) := fun i => z₁ (Fin.castAdd 2 i)
  have o₁ : z = Bus.extend z₁ := peel z fun i hi => off i (by omega)
  have o₂ : z₁ = Bus.extend z₂ := peel z₁ fun i hi => off (Fin.castAdd 2 i)
    (show a ≤ i.val by omega)
  have o₃ : z₂ = Bus.extend (fun j => z (addr j)) :=
    peel z₂ fun i hi => off (Fin.castAdd 2 (Fin.castAdd 2 i)) hi
  exact o₁.trans (congrArg Bus.extend (o₂.trans (congrArg Bus.extend o₃)))

/-- An equality of projected rows, including both simultaneous writes.
No extra carrier-setting group is inserted into the caller. -/
theorem simultaneous (x : Vec (base d)) :
    let z := Function.update (project (space R) x) (addr (F .carrier)) 1
    Groups.eval start z =
      Function.update z (addr (e (.pc .start))) 1 := by
  intro z
  rw [start_eval]
  simp [z]

theorem projected (x : Vec (base d)) (i : Fin 10) (hi : i ≠ 0) :
    Function.update (project (space R) x) (addr (F .carrier)) (1 : ℝ) (addr (ten i)) =
      x (space R (addr (ten i))) := by
  have ne : addr (ten i) ≠ addr (F .carrier) := by
    intro h
    exact hi (Fin.ext (congrArg (@Fin.val width) h))
  rw [Function.update_of_ne ne]
  rfl

theorem projected_clear {x : Vec (base d)}
    (cold : ∀ l : Fin (base d), R.E ≤ l.val → x l = 0)
    (i : Fin width) (hi : 10 ≤ i.val) :
    Function.update (project (space R) x) (addr (F .carrier)) (1 : ℝ) i = 0 := by
  have ne : i ≠ addr (F .carrier) := by
    intro eq
    rw [eq] at hi
    exact (by decide : ¬10 ≤ 0) hi
  rw [Function.update_of_ne ne]
  apply cold
  rw [scratch_at R _ hi]
  exact above R _

theorem start_input {n b t r : ℕ} {bs : List Bool} {neg : Bool} {acc : ℝ}
    {x : Vec (base d)} (box : Bounded 1 x)
    (cold : ∀ l : Fin (base d), R.E ≤ l.val → x l = 0)
    (ha : x (fixedSlot d 19) ∈ Set.Icc 0 1) (hb : x (fixedSlot d 20) ∈ Set.Icc 0 1)
    (len : x (Caller.source P ⟨20,by omega⟩) = Stack.encode (frame n.bits.reverse))
    (prec : x (Caller.source P ⟨22,by omega⟩) = bitStack (binary (workBits n b t)))
    (count : x (Caller.source P ⟨23,by omega⟩) = bitStack (binary (rounds b t)))
    (bits : x (Caller.source P ⟨24,by omega⟩) = F4EncodedPopGate.encode bs)
    (sign : x (Caller.source P ⟨25,by omega⟩) = if neg then 1 else 0)
    (sum : x (Caller.source P ⟨6,by omega⟩) = acc)
    (round : x (Caller.source P ⟨21,by omega⟩) = Bus.tally r) :
    let z := Function.update (project (space R) x) (addr (F .carrier)) 1
    ∃ v : Vec a, Groups.eval start z = wrap v ∧
      Reciprocal.Input s F T Q g n b t r bs neg (x (fixedSlot d 19)) (x (fixedSlot d 20)) acc v ∧
      Bounded 1 (wrap v) := by
  intro z
  let v : Vec a := fun i => Groups.eval start z (addr i)
  have box₀ : Bounded 1 z := Reciprocal.mark_box (addr (F .carrier)) (v := project (space R) x) (fun i => box (space R i))
  have box₁ : Bounded 1 v := fun i => start_box box₀ (addr i)
  have keep (i : Fin width) (hi : 10 ≤ i.val) (ne : i ≠ addr (e (.pc .start))) :
      Groups.eval start z i = 0 := by
    rw [start_eval, Function.update_of_ne ne]
    exact projected_clear R cold i hi
  have pad : Groups.eval start z = wrap v := by
    apply packed
    intro i hi
    apply keep i (by unfold a at hi; omega)
    intro eq
    rw [eq] at hi
    exact (not_le_of_gt (e (.pc .start)).isLt) hi
  have atPin (i : Fin a) (hi : 10 ≤ i.val) (ne : i ≠ e (.pc .start)) : v i = 0 :=
    keep (addr i) hi (fun h => ne (Fin.ext (congrArg (@Fin.val width) h)))
  have atCell (c : Cell) (h : c ≠ .h) (ne : c ≠ .pc .start) : v (e c) = 0 :=
    atPin _ (high_pin c h) (e.injective.ne ne)
  have atF (j : F4FixedFeedbackSchedule.CallerBank.Port) (hi : 10 ≤ (F j).val)
      (hu : j ≠ .carrier) (hd : j ≠ .bank 0) : v (F j) = 0 :=
    atPin _ hi (fun h => pins.side j hu hd ⟨_,h.symm⟩)
  have atTen (i : Fin 10) (hi : i ≠ 0) : v (ten i) = x (space R (addr (ten i))) :=
    (start_ten z i).trans (projected R x i hi)
  have one : v (e .h) = 1 := by
    rw [unit_pin]
    exact (start_ten z 0).trans (Function.update_self _ _ _)
  have ctrl (q : F4ReciprocalTape.PC) :
      v (e (.pc q)) = if F4ReciprocalTape.PC.start = q then 1 else 0 := by
    split
    · subst q
      change Groups.eval start z _ = 1
      rw [show Groups.eval start z = _ from simultaneous R x, Function.update_self]
    · rename_i ne
      exact atCell _ (by simp) (fun h => ne (Cell.pc.inj h).symm)
  have fresh : F4ReciprocalTape.Fresh s n (workBits n b t) v :=
    ⟨box₁,one,ctrl,(atTen 3 (by decide)).trans len,(atTen 4 (by decide)).trans prec,
      fun i => atCell (.data i) (by simp) (by simp),
      fun i j => atCell (.tag i j) (by simp) (by simp)⟩
  refine ⟨v,pad,?_,Reciprocal.wrap_box box₁⟩
  exact ⟨fresh,atPin g (by decide) (fun h => pins.ext ⟨_,h.symm⟩),
    atTen 1 (by decide),atTen 2 (by decide),ha,hb,
    atF .y (by decide) (by decide) (by decide),
    atF .run (by decide) (by decide) (by decide),
    atF .retire (by decide) (by decide) (by decide),
    atF (.pc 14) (by decide) (by decide) (by decide),
    atF (.pc 13) (by decide) (by decide) (by decide),
    (atTen 5 (by decide)).trans count,(atTen 6 (by decide)).trans bits,
    (atTen 7 (by decide)).trans sign,(atTen 8 (by decide)).trans sum,
    (atTen 9 (by decide)).trans round⟩

/-- Execute the local entry specification with the operands of one
actual return. The seven stored records are required on the CALL row.
In particular no fresh reading, bound on a supplied pair, or equality
between two separately chosen resumption witnesses is needed. -/
theorem delivered_input
    {p n r₀ s₀ k₀ h₀ : ℕ} {L : ReadySlots.Layout p} {fit : C7DeployedLayout.Fits d L.base.base}
    {eps K : ℚ} {he : 0<eps} {fs : List (List Bool)} {ts : List (Groups.Group p h₀)}
    {M : C7R9Network.Program d r₀ s₀} {res : G2WaitCommit.Room d k₀ L.base.base}
    {seed : Phys p} {word : Fin n → Bool}
    {first reset wait r σ : ℕ} {y : Vec p} {ds : List (Fin 4)}
    {bs : List Bool} {neg : Bool} {acc : ℝ} {call : Vec (base d)}
    (receipt : Delivered P L fit eps K he fs ts M res seed word first reset wait r σ y call 3 ds)
    (len : call (Caller.source P ⟨20,by omega⟩) = Stack.encode (frame n.bits.reverse))
    (prec : call (Caller.source P ⟨22,by omega⟩) =
      bitStack (binary (workBits n (Bus.budget p σ n) (DecodePrecisionSchedule.queryBits p n))))
    (count : call (Caller.source P ⟨23,by omega⟩) =
      bitStack (binary (rounds (Bus.budget p σ n) (DecodePrecisionSchedule.queryBits p n))))
    (bits : call (Caller.source P ⟨24,by omega⟩) = F4EncodedPopGate.encode bs)
    (sign : call (Caller.source P ⟨25,by omega⟩) = if neg then 1 else 0)
    (sum : call (Caller.source P ⟨6,by omega⟩) = acc)
    (round : call (Caller.source P ⟨21,by omega⟩) = Bus.tally r) :
    let k := reset+(wait+1)
    let rows := G2WaitCommit.fullRows ts fit M res
    let q := Sample.readInput L.base.base eps K he fs rows seed word k
      (EosRead.pos L.base.base.base.reader 8)
    ∃ w : Vec (base d), Location L fit eps K he fs rows seed word (k+3) w ∧
      w (phase P 3) = 1 ∧
      Bus.Read p σ r (n+2+k) eps K word q (w (fixedSlot d 19)) (w (fixedSlot d 20)) ∧
      let z := Function.update (project (space R) w) (addr (F .carrier)) 1
      ∃ v : Vec a, Groups.eval start z = wrap v ∧
        Reciprocal.Input s F T Q g n (Bus.budget p σ n) (DecodePrecisionSchedule.queryBits p n)
          r bs neg (w (fixedSlot d 19)) (w (fixedSlot d 20)) acc v ∧ Bounded 1 (wrap v) := by
  intro k rows q
  obtain ⟨_,_,_,_,_,_,_,_,_,ha,hb,hb',read,_,_,_,_,_,loc,_,_,_,dark,_,
    _,_,_,_,held,on,_,live,low⟩ := receipt
  have ready := R.ready_after _ live low dark (on 7 (by decide))
  refine ⟨_,loc,(on 7 (by decide)).yes,read,?_⟩
  exact start_input R ready.route.box (R.cleared_work _)
    ⟨ha.1,ha.2.trans (by norm_num)⟩ ⟨hb.le,hb'.trans (by norm_num)⟩
    ((held ⟨20,by omega⟩ (by change (20:ℕ)≠1;decide)).trans len)
    ((held ⟨22,by omega⟩ (by change (22:ℕ)≠1;decide)).trans prec)
    ((held ⟨23,by omega⟩ (by change (23:ℕ)≠1;decide)).trans count)
    ((held ⟨24,by omega⟩ (by change (24:ℕ)≠1;decide)).trans bits)
    ((held ⟨25,by omega⟩ (by change (25:ℕ)≠1;decide)).trans sign)
    ((held ⟨6,by omega⟩ (by change (6:ℕ)≠1;decide)).trans sum)
    ((held ⟨21,by omega⟩ (by change (21:ℕ)≠1;decide)).trans round)

end
end Coconut.F4ReciprocalEntry
