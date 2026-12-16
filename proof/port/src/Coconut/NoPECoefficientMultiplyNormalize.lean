import Coconut.NoPECoefficientMultiplyOuter

/-! A physical output adapter for the fixed F.3 native multiplier.
The product is reversed onto a spare stack and zero padding is removed
there, without touching the preserved multiplicand. -/
namespace Coconut.NoPECoefficientMultiplyNormalize

open Turing
open NoPECoefficientMultiplyCarry (A Port Reg ports num_cons)
open NoPECoefficientDivisionSweep (bit)
open NoPECoefficientDivisionWriteback (num)
open NoPECoefficientMultiplyOuter (num_append num_nil)

abbrev MulLabel := NoPECoefficientMultiplyOuter.Label
abbrev MulInstr := NoPECoefficientMultiplyOuter.Instr
abbrev MulState := NoPECoefficientMultiplyOuter.State

set_option backward.isDefEq.respectTransparency.types false in
inductive Phase where | reverse | trim
deriving DecidableEq, Fintype

abbrev Label := Sum MulLabel Phase
abbrev State := TM2.Cfg A Label Reg
abbrev Instr := TM2.Stmt A Label Reg

def enter (u : MulState) : State :=
  ⟨some (u.l.elim (.inr .reverse) .inl),u.var,u.stk⟩

def lift : MulInstr → Instr
  | .push k f q => .push k f (lift q)
  | .pop k f q => .pop k f (lift q)
  | .peek k f q => .peek k f (lift q)
  | .load f q => .load f (lift q)
  | .branch f q r => .branch f (lift q) (lift r)
  | .goto f => .goto (Sum.inl ∘ f)
  | .halt => .goto (fun _ => .inr .reverse)

def clear (r : Reg) : Reg := {r with x := none}

def reverseStep : Instr :=
  .pop .x (fun r b => {r with x := b})
    (.branch (fun r => r.x.isSome)
      (.push .out (fun r => r.x.getD false)
        (.load clear (.goto (fun _ => .inr .reverse))))
      (.goto (fun _ => .inr .trim)))

def trimStep : Instr :=
  .peek .out (fun r b => {r with x := b})
    (.branch (fun r => r.x == some false)
      (.pop .out (fun r _ => r) (.load clear (.goto (fun _ => .inr .trim))))
      (.load clear .halt))

def table : Label → Instr
  | .inl j => lift (NoPECoefficientMultiplyOuter.table j)
  | .inr .reverse => reverseStep
  | .inr .trim => trimStep

def run : ℕ → State → Option State
  | 0,s => some s
  | k+1,s => (TM2.step table s).bind (run k)

theorem run_add (m n : ℕ) (u : State) :
    run (m+n) u = (run m u).bind (run n) := by
  induction m generalizing u with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add,run,run]
    cases TM2.step table u <;> simp [ih]

theorem lift_aux (q : MulInstr) (v : Reg) (s : ∀ k, List (A k)) :
    TM2.stepAux (lift q) v s = enter (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | branch f q r ih jh => cases hf : f v <;> simp [lift,ih,jh,hf]
  | push k f q ih | pop k f q ih | peek k f q ih | load f q ih => simp [lift,ih]
  | goto f | halt => rfl

theorem lift_run (k : ℕ) (s t : MulState)
    (h : NoPECoefficientMultiplyOuter.run k s = some t) :
    run k (enter s) = some (enter t) := by
  induction k generalizing s with
  | zero => cases Option.some.inj h; rfl
  | succ k ih =>
    rcases s with ⟨p,v,st⟩
    cases p with
    | none => simp [NoPECoefficientMultiplyOuter.run] at h
    | some p =>
      change NoPECoefficientMultiplyOuter.run k
        (TM2.stepAux (NoPECoefficientMultiplyOuter.table p) v st) = some t at h
      change run k (TM2.stepAux (lift (NoPECoefficientMultiplyOuter.table p)) v st) = _
      rw [lift_aux]
      exact ih _ h

def phase (p : Option Phase) (x y w : List Bool) : State :=
  ⟨p.map Sum.inr,⟨false,false,none,none⟩,ports x y [] w []⟩

theorem reverse_cons (b : Bool) (x y w : List Bool) :
    TM2.step table (phase (some .reverse) (b::x) y w) =
      some (phase (some .reverse) x y (b::w)) := by
  simp [phase,table,reverseStep,clear,TM2.stepAux,ports]
  funext k
  cases k <;> rfl

theorem reverse_nil (y w : List Bool) :
    TM2.step table (phase (some .reverse) [] y w) = some (phase (some .trim) [] y w) := by
  simp [phase,table,reverseStep,TM2.stepAux,ports]

theorem trim_zero (y w : List Bool) :
    TM2.step table (phase (some .trim) [] y (false::w)) =
      some (phase (some .trim) [] y w) := by
  simp [phase,table,trimStep,clear,TM2.stepAux,ports]
  funext k
  cases k <;> rfl

theorem trim_true (y w : List Bool) :
    TM2.step table (phase (some .trim) [] y (true::w)) = some (phase none [] y (true::w)) := by
  simp [phase,table,trimStep,clear,TM2.stepAux,ports]

theorem trim_nil (y : List Bool) :
    TM2.step table (phase (some .trim) [] y []) = some (phase none [] y []) := by
  simp [phase,table,trimStep,clear,TM2.stepAux,ports]

def canonical : List Bool → List Bool
  | false::w => canonical w
  | w => w

def discarded : List Bool → ℕ
  | false::w => 1+discarded w
  | _ => 0

theorem reverse_run (x y w : List Bool) :
    run (x.length+1) (phase (some .reverse) x y w) =
      some (phase (some .trim) [] y (x.reverse++w)) := by
  induction x generalizing w with
  | nil => simp [run,reverse_nil]
  | cons b x ih => simpa [run,reverse_cons,List.reverse_cons,List.append_assoc] using ih (b::w)

theorem trim_run (w y : List Bool) :
    run (discarded w+1) (phase (some .trim) [] y w) =
      some (phase none [] y (canonical w)) := by
  induction w with
  | nil => simp [discarded,run,trim_nil,canonical]
  | cons b w ih =>
    cases b with
    | false =>
      rw [discarded,Nat.add_comm 1, Nat.add_assoc]
      change (TM2.step table (phase (some .trim) [] y (false::w))).bind
        (run (discarded w+1)) = _
      rw [trim_zero,Option.bind_some,ih,canonical]
    | true => simp [discarded,run,trim_true,canonical]

theorem partition (w : List Bool) : discarded w+(canonical w).length=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp only [discarded,canonical,List.length_cons]; omega
    | true => simp [discarded,canonical]

theorem value_preserved (w : List Bool) : num (canonical w).reverse = num w.reverse := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | true => rfl
    | false => simp [canonical,ih,List.reverse_cons,num_append,bit]

theorem canonical_head (w : List Bool) :
    canonical w = [] ∨ ∃ tail, canonical w = true::tail := by
  induction w with
  | nil => exact Or.inl rfl
  | cons b w ih =>
    cases b with
    | false => exact ih
    | true => exact Or.inr ⟨w,rfl⟩

theorem canonical_zero (w : List Bool) : canonical w = [] ↔ num w.reverse = 0 := by
  rw [← value_preserved w]
  rcases canonical_head w with h|⟨v,h⟩
  · simp [h]
  · simp [h,List.reverse_cons,num_append,bit]

theorem normalize_run (q y : List Bool) :
    run (q.length+1+(discarded q.reverse+1)) (phase (some .reverse) q y []) =
      some (phase none [] y (canonical q.reverse)) := by
  rw [run_add]
  have h := reverse_run q y []
  rw [List.append_nil] at h
  rw [h,Option.bind_some,trim_run]

theorem live_before (s t : State) (k : ℕ) (ht : run k s = some t) :
    ∀ i<k, ∃ live, run i s = some live ∧ live.l ≠ none := by
  intro i hi
  have hk : k = i+((k-i-1)+1) := by omega
  rw [hk,run_add] at ht
  cases hr : run i s with
  | none => simp [hr] at ht
  | some live =>
    refine ⟨live,rfl,?_⟩
    rcases live with ⟨pc,v,p⟩
    intro hl
    change pc = none at hl
    subst pc
    simp [hr,run,TM2.step] at ht

def primitiveCount : Instr → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => 1+primitiveCount q
  | .branch _ l r => 1+max (primitiveCount l) (primitiveCount r)
  | .goto _ | .halt => 1

theorem lift_primitive (q : MulInstr) :
    primitiveCount (lift q) = NoPECoefficientMultiplyOuter.primitiveCount q := by
  induction q <;> simp [lift,primitiveCount,NoPECoefficientMultiplyOuter.primitiveCount, *]

theorem bounded_table (p : Label) : primitiveCount (table p) ≤ 8 := by
  cases p with
  | inl p => exact (lift_primitive _).trans_le (NoPECoefficientMultiplyOuter.bounded_table p)
  | inr p => cases p <;> decide

open NoPECoefficientMultiplyOuter (outer stopped finishWord clock)

def clockTotal (m x : List Bool) :=
  let q := finishWord x m []
  clock x m [] + (q.length+1+(discarded q.reverse+1))

/-- The untrimmed result passes directly into the adapter on the same
machine, with its halt replaced by a jump. The canonical result is on
out in MSB order. All but y and out are empty at the first halt. -/
theorem multiply_canonical (m x : List Bool) :
    let raw := finishWord x m []
    let w := canonical raw.reverse
    let t := clockTotal m x
    let u := enter (outer false false [] x m)
    run t u = some (phase none [] x w) ∧
    (∀ i<t, ∃ live, run i u = some live ∧ live.l ≠ none) ∧
    num w.reverse = num m.reverse*num x ∧
    (w=[] ∨ ∃ v, w=true::v) ∧
    (w=[] ↔ num m.reverse*num x=0) ∧
    w.length+discarded raw.reverse=raw.length ∧
    t ≤ m.length*(3*(x.length+2*m.length)+8)+1 + (2*(x.length+2*m.length)+2) := by
  dsimp only
  let q := finishWord x m []
  obtain ⟨h,_,hv,hw,hk⟩ := NoPECoefficientMultiplyOuter.multiply m x
  have h1 := lift_run _ _ _ h
  change run (clock x m []) (enter (outer false false [] x m)) =
    some (phase (some .reverse) q x []) at h1
  have h2 : run (clockTotal m x) (enter (outer false false [] x m)) =
      some (phase none [] x (canonical q.reverse)) := by
    unfold clockTotal
    rw [run_add,h1,Option.bind_some,normalize_run]
  have hl : discarded q.reverse+(canonical q.reverse).length=q.length := by
    simpa only [List.length_reverse] using partition q.reverse
  have hq : num q = num m.reverse*num x := hv
  have hqW : q.length ≤ x.length+2*m.length := hw
  refine ⟨h2,live_before _ _ _ h2,?_,canonical_head _,?_,?_,?_⟩
  · change num (canonical q.reverse).reverse = _
    simpa only [value_preserved,List.reverse_reverse] using hq
  · change canonical q.reverse = [] ↔ _
    simpa only [List.reverse_reverse,hq] using canonical_zero q.reverse
  · change (canonical q.reverse).length+discarded q.reverse=q.length
    rw [Nat.add_comm]
    exact hl
  · change clock x m [] + (q.length+1+(discarded q.reverse+1)) ≤ _
    omega

def check (m x : List Bool) (expected : ℕ) : Bool :=
  let k := clockTotal m x
  let s := enter (outer false false [] x m)
  match run k s,run (k-1) s,run (k+1) s with
  | some u,some v,none =>
    u.l.isNone && v.l.isSome && decide (num (u.stk .out).reverse = expected) &&
    decide ((u.stk .out).isEmpty = (expected == 0)) &&
    (u.stk .out).head?.getD true && decide (u.stk .y = x) &&
    (u.stk .x).isEmpty && (u.stk .keep).isEmpty && (u.stk .save).isEmpty
  | _,_,_ => false

#guard check [true,false,true,true] [true,true,false,true] 121
#guard check [false,false,true] [true,false,false,false] 1
#guard check [false,false] [true,true] 0
#guard check [true,false,true] [] 0
#guard check [] [true,true] 0

end Coconut.NoPECoefficientMultiplyNormalize
