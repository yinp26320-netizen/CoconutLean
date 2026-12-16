import Coconut.D3TreePort

/-! # A fixed Series subroutine for D.3

The physical controller supplies the actual first return of Series.call.
This file realizes precisely that run using a single finite ParallelStore
block and three return labels. No prior timing witness for Floor is needed.
The only parameter-dependent literal is the offset padding. All trial
digits, including high zeroes and packed symbols, are handled as words.
Layout.site instantiates the block on the D.3 / F.3 shared allocation.
-/

/- A first exit of the running arithmetic loop determines the charged cost.
   This specialization uses the actual division suffix, without a premise
   that the caller separately knows its sign, quotient, or prepClock. -/
namespace Coconut.D3MomentRecordTape.Configured.Floor.Physical
noncomputable section
open NoPECoefficientMultiplyOuter (outer)
open Turing
open NativeStackCompiler (Segment Installed Separate boolCodec symCodec encode store
   first_return follow_getD primitiveCount wire low store_at)
open C7R6StackTable (Program run Config run_add)
set_option maxHeartbeats 1200000
set_option maxRecDepth 9500
set_option autoImplicit false
variable {m x k : List Bool} {z : List Unit} {sm sx : Bool} {d : Div.Cfg} {u : ℕ}

/-- The fixed divider entry has a live PC. A stopped core could not
    reach that entry, as its stop is absorbing. -/
theorem live_entry_cut
    (actual : First tick done (beginOp m x sm sx k z) u (.div d)) :
    startDiv m x k z < u ∧
    First divNext (fun v => v.l.isNone) (divider (product m x) k z sm sx)
      (u - startDiv m x k z) d := by
  have lt : startDiv m x k z < u := by
    by_contra! late
    have fixed : tick (.div d) = .div d := by
      have e : d.l = none := Option.isNone_iff_eq_none.mp actual.2.1
      cases d with
      | mk l r w =>
        change l = none at e
        subst l
        rw [tick,divNext,refreshDiv_eq]
        rfl
    have h := actual.after fixed late
    rw [enter_div] at h
    have bad := (congrArg done h).trans actual.2.1
    exact Bool.noConfusion (show false = true from bad)
  refine ⟨lt,?_⟩
  let b := divider (product m x) k z sm sx
  let a := beginOp m x sm sx k z
  have cut (i : ℕ) : tick^[startDiv m x k z+i] a = .div (divNext^[i] b) := by
    induction i with
    | zero => exact enter_div m x k z sm sx
    | succ i ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      rfl
  refine ⟨Core.div.inj ?_,actual.2.1,?_⟩
  · rw [← cut, Nat.add_sub_of_le lt.le]
    exact actual.1
  · intro i hi
    have live := actual.2.2 (startDiv m x k z+i) (by omega)
    rw [show beginOp m x sm sx k z = a from rfl,cut] at live
    exact live

namespace Standalone

theorem observed_div
    (actual : First tick done (beginOp m x sm sx k z) u (.div d))
    (base : NativeStackCompiler.Bank 13) :
    let a := divider (product m x) k z sm sx
    let start := encode symCodec Div.code divPort divPC divRet base a
    ∃ v, v ≤ 12*(u - startDiv m x k z) ∧
      Segment program divPort divPC start ⟨divRet d.var,store symCodec divPort base d.stk⟩ v := by
  have first := (live_entry_cut actual).2
  have h : divNext = fun s => (TM2.step Div.code s).getD s := by
    funext s
    exact refreshDiv_eq _
  rw [h] at first
  have tr := follow_getD Div.code (divider (product m x) k z sm sx)
    (u - startDiv m x k z) (by
      intro i hi eq
      have bad := first.2.2 i hi
      dsimp only at bad
      rw [eq] at bad
      contradiction)
  rw [first.1] at tr
  obtain ⟨v,_,hv,seg,_⟩ := first_return symCodec divRet div_installed div_separate div_bound
    base tr (Option.isNone_iff_eq_none.mp first.2.1)
  exact ⟨v,hv,seg⟩

/-- Same thirteen-port table as from_stop. Every internal PC stays in
    the active subset. No constraint on external return instructions. -/
theorem observed
    (actual : First tick done (beginOp m x sm sx k z) u (.div d)) :
    let a := initial m x k z sm sx
    ∃ t, 0<t ∧ t ≤ 16*u ∧
      (∀ i < t, Active bus mulPC mulRet divPC (run program a i).pc) ∧
      (run program a t).pc = divRet d.var ∧
      (∀ j, (run program a t).stacks (divPort j) = wire symCodec (d.stk j)) := by
  let base := input k z (xor sm sx)
  let start := initial m x k z sm sx
  let mid := afterMul mulPort base x (product m x)
  let a : Config count 4 13 := ⟨mulRet ⟨false,false,none,none⟩,mid⟩
  let bank := fed bus divPort mid
  let b := encode symCodec Div.code divPort divPC divRet bank (divider (product m x) k z sm sx)
  let len := z.length+1+(k.length+1)
  obtain ⟨w,_,hw,first,_⟩ := product_return mul_installed mul_separate base m x
  have e₁ : run program start w = a := first.1
  obtain ⟨ha,prod⟩ := after_args (x := x) (w := product m x) layout (args k z (xor sm sx))
  have feed := feed_run load_installed layout.zc (layout.divAway .ql).1.symm
    (layout.divAway .ql).2.1.symm mid
  have len_eq : (mid bus.shift).length+1+((mid bus.coeff).length+1) = len := by
    unfold mid
    rw [ha.1,ha.2.1,wire_bits,List.length_replicate,List.length_map]
  dsimp only at feed
  rw [len_eq] at feed
  have e₂ : run program a len = b := feed.1.trans (fed_eq layout divPC divRet ha prod)
  obtain ⟨v,hv,last⟩ := observed_div actual bank
  have em (i : ℕ) : run program start (w+i) = run program a i := by rw [run_add,e₁]
  have ed (i : ℕ) : run program start (w+len+i) = run program b i := by rw [run_add,em,e₂]
  have final : run program start (w+len+v) = ⟨divRet d.var,store symCodec divPort bank d.stk⟩ :=
    (ed v).trans last.1
  refine ⟨w+len+v,by unfold len; omega,?_,?_,?_,?_⟩
  · have lt := (live_entry_cut actual).1
    simp only [startDiv,copyTicks] at lt hv
    unfold len
    omega
  · intro j hj
    change Active bus mulPC mulRet divPC (run program start j).pc
    by_cases jm : j < w
    · exact Or.inl (first.2.1 j jm).1
    by_cases jf : j < w+len
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt jm)
      rw [em]
      rcases feed.2.1 l (by omega) with e|e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt jf)
    rw [ed]
    exact Or.inr (Or.inr (Or.inr (last.2.1 l (by omega)).1))
  · exact congrArg Config.pc final
  · intro j
    change (run program start (w+len+v)).stacks (divPort j) = _
    rw [final]
    exact store_at _ _ _ _ j




end Standalone
end
end Coconut.D3MomentRecordTape.Configured.Floor.Physical

/- Extract the exact nested run from the running caller, without Valid,
   a numerical precision assertion or any hypothesis on the future path. -/
namespace Coconut.D3PhysicalControl.SeriesPart
noncomputable section
open D3MomentRecordTape D3MomentRecordTape.Configured
open D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Series
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500
set_option autoImplicit false

variable {t : ℕ} {a : Argument}

theorem follow_one {X : Type} {f : X → X} {halt : X → Bool} {x y : X}
    (run : First f halt x (t+1) y) : First f halt (f x) t y := by
  refine ⟨?_,run.2.1,?_⟩
  · simpa only [Function.iterate_succ_apply] using run.1
  · intro i hi
    simpa only [Function.iterate_succ_apply] using run.2.2 (i+1) (Nat.succ_lt_succ hi)

/-- A call which cannot terminate while its nested machine is running
    factors at the first observed halt of that machine. -/
theorem nested {X Y : Type} {f : X → X} {halt : X → Bool} {g : Y → Y} {endY : Y → Bool}
    (wrap : X → Y) (busy : ∀ u, endY (wrap u) = false)
    (move : ∀ u, halt u = false → g (wrap u) = wrap (f u))
    {s : X} {z : Y} (run : First g endY (wrap s) t z) :
    ∃ u v, u+1 ≤ t ∧ First f halt s u v ∧ First g endY (g (wrap v)) (t-(u+1)) z := by
  induction t generalizing s with
  | zero =>
    have h : endY (wrap s) = true := (congrArg endY run.1).trans run.2.1
    rw [busy] at h
    contradiction
  | succ t ih =>
    have tail := follow_one run
    by_cases live : halt s = false
    · rw [move _ live] at tail
      obtain ⟨u,v,ht,hv,r⟩ := ih tail
      exact ⟨u+1,v,by omega,First.next live hv,by rw [Nat.add_sub_add_right]; exact r⟩
    exact ⟨0,s,by omega,⟨rfl,by simpa using live,by simp⟩,by simpa using tail⟩

def body (w : Word) (s : List Unit) (l : Loop) := Series.Call.execute (.body w s l)
def mul (w : Word) (s : List Unit) (r : Word) (z : List Unit) (k : Word)
    (v : Floor.Core) := body w s (.mul r z k v)
def square (w : Word) (s : List Unit) (v : Floor.Core) := body w s (.square v)

theorem takeMul {w r k : Word} {s z : List Unit} {v : Floor.Core} {dst : Series.Call}
    (run : First (callStep a) callDone (mul w s r z k v) t dst) :
    ∃ u d, u+1 ≤ t ∧ First Floor.tick Floor.done v u (.div d) ∧
      First (callStep a) callDone (body w s (.plus r z k (.scan d.var.a false r (d.stk .qr) [])))
        (t-(u+1)) dst := by
  have step₀ (e : Floor.Core) (he : Floor.done e = false) :
      callStep a (mul w s r z k e) = mul w s r z k (Floor.tick e) := by
    simp [mul,body,callStep,expTick,Series.done,Series.step,he]
  obtain ⟨u,h,ht,first,last⟩ := nested (mul w s r z k) (fun _ => rfl) step₀ run
  have eq := first.2.1
  cases h <;> try contradiction
  case div d =>
    exact ⟨u,d,ht,first,by
      simpa [mul,body,callStep,expTick,Series.done,Series.step,eq] using last⟩

theorem takeSquare {w : Word} {s : List Unit} {v : Floor.Core} {dst : Series.Call}
    (run : First (callStep a) callDone (square w s v) t dst) :
    ∃ u d, u+1 ≤ t ∧ First Floor.tick Floor.done v u (.div d) ∧
      First (callStep a) callDone (.execute (.ends w (Series.finish d s))) (t-(u+1)) dst := by
  have step₀ (e : Floor.Core) (he : Floor.done e = false) :
      callStep a (square w s e) = square w s (Floor.tick e) := by
    simp [square,body,callStep,expTick,Series.done,Series.step,he]
  obtain ⟨u,h,ht,first,last⟩ := nested (square w s) (fun _ => rfl) step₀ run
  have eq := first.2.1
  cases h <;> try contradiction
  case div d =>
    exact ⟨u,d,ht,first,by
      simpa [square,body,callStep,expTick,Series.done,Series.finish,eq] using last⟩




end
end Coconut.D3PhysicalControl.SeriesPart

/- A physical local port order of twelve control and data stacks followed
   by the thirteen native ports. The other Series slots are unnecessary. -/
namespace Coconut.D3PhysicalControl.SeriesPart
noncomputable section
open D3MomentRecordTape D3MomentRecordTape.Configured
open D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Series
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500
set_option autoImplicit false
open ParallelStore.Tree (enc)
open NativeStackCompiler (low wire symCodec boolCodec)
open Floor.Physical
open Floor.Physical.Standalone
open C7R6StackTable (Act)
open NoPECoefficientDivisionTM2Writeback (Sym)
set_option quotPrecheck false


abbrev Digit := Fin 4
abbrev Tape4 := List Digit
abbrev Port := Fin 25
abbrev Ret := Fin 3

def unary (x : List Unit) : Tape4 := x.map fun _ => 0
def flag (b : Bool) : Tape4 := if b then [1] else []
def syms (s : List Sym) := wire symCodec s

set_option backward.isDefEq.respectTransparency false in
inductive Use
  | count | dec | plus | copy | lower | upper
  deriving DecidableEq, Fintype

inductive Cmd
  | beginAt (ret : Ret) (negative : Bool)
  | select
  | digits (seed : Bool) (c : Carry)
  | endFrame (seed : Bool)
  | sign (seed : Bool)
  | read (seed : Bool)
  | closed (seed : Bool)
  | error (seed : Bool)
  | setup
  | scan (e : Use) (n c : Bool)
  | second (e : Use) (n c : Bool)
  | back (e : Use) (c : Bool)
  | halt (e : Use) (c : Bool)
  | reverse
  | pad (neg : Bool)
  | leave
  deriving DecidableEq, Fintype

abbrev Private := Cmd ⊕ Bool × Fin Standalone.count
abbrev Target := Private ⊕ Ret
abbrev ins (c : Cmd) : Target := .inl (.inl c)
abbrev math (sq : Bool) (i : Fin Standalone.count) : Target := .inl (.inr (sq,i))
abbrev dest (i : Ret) : Target := .inr i

def ports (i : Fin 13) : Port := ⟨12+i.val,by omega⟩

structure Reg (α : Type) where
  ret : α
  neg : α
  m : α
  shift : α
  w : α
  z : α
  t : α
  k : α
  h : α
  x : α
  y : α
  r : α
  d : Fin 13 → α

variable {α β : Type}
def Reg.atPort (v : Reg α) (i : Port) : α :=
  match i.val with
  | 0 => v.ret
  | 1 => v.neg
  | 2 => v.m
  | 3 => v.shift
  | 4 => v.w
  | 5 => v.z
  | 6 => v.t
  | 7 => v.k
  | 8 => v.h
  | 9 => v.x
  | 10 => v.y
  | 11 => v.r
  | _ => v.d ⟨i.val-12,by omega⟩

def Reg.map (f : α → β) (v : Reg α) : Reg β :=
  ⟨f v.ret,f v.neg,f v.m,f v.shift,f v.w,f v.z,f v.t,f v.k,f v.h,f v.x,f v.y,f v.r,f ∘ v.d⟩

@[simp] theorem Reg.at_math (v : Reg α) (i : Fin 13) : v.atPort (ports i) = v.d i := by
  fin_cases i <;> rfl

theorem Reg.map_at (f : α → β) (v : Reg α) (i : Port) :
    (v.map f).atPort i = f (v.atPort i) := by fin_cases i <;> rfl

def Reg.blank (x : α) : Reg α := ⟨x,x,x,x,x,x,x,x,x,x,x,x,fun _ => x⟩

/-- Small constant words, one unary deployment constant and standard
    top edits are the only possible writes, even on malformed data. -/
inductive Op
  | lit (v : Tape4) (h : v.length ≤ 5)
  | pad
  | act (i : Port) (a : Act 4)

def lit (v : Tape4) (h : v.length ≤ 5 := by decide) := Op.lit v h
abbrev get (i : Port) := Op.act i .keep
abbrev pop (i : Port) := Op.act i .pop
abbrev push (i : Port) (e : Digit) := Op.act i (.push e)
abbrev noneOp := lit []
abbrev LiveRegs := Reg Tape4
abbrev Writes := Reg Op
abbrev Local := Target × LiveRegs
abbrev Row := Target × Writes
abbrev Heads := Port → Option Digit

def Op.eval (off : ℕ) (x : LiveRegs) : Op → Tape4
  | .lit l _ => l
  | .pad => List.replicate off 0
  | .act j a => a.apply (x.atPort j)

def runRow (off : ℕ) (v : LiveRegs) (r : Row) : Local := (r.1,r.2.map (Op.eval off v))
def look (v : LiveRegs) : Heads := fun j => (v.atPort j).head?
def inputReg (m z r : Tape4) : LiveRegs := { Reg.blank [] with x:=m, y:=z, r:=r }

/-- At most 4048 interpreter labels from the agreed allocation. -/
theorem total : Fintype.card Cmd = 120 := by decide
theorem cmd_count : Fintype.card Cmd ≤ 4048 := by decide
theorem room : Fintype.card Private ≤ 4048+2*Standalone.count := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  exact Nat.add_le_add_right cmd_count _

/-- Rigorous identification of the four nonempty source ports and sign. -/
def initialPort {α : Type} (blank m x z k s : α) (i : Fin 13) : α :=
  if i=1 then x else if i=4 then m else if i=10 then z else if i=11 then k
    else if i=12 then s else blank

def startPC := (initial [] [] [] [] false false).pc
theorem call_regs (m x k : Word) (z : List Unit) (s : Bool) :
    initial m x k z s false =
      ⟨startPC,initialPort [] (enc m) (enc x) (unary z) (enc k) (flag s)⟩ := by
  have word (w : Word) : wire boolCodec w = enc w := by
    induction w with
    | nil => rfl
    | cons a l ih => rw [NativeStackCompiler.wire_cons,ih];rfl
  have unit (u : List Unit) : List.replicate u.length (low false) = unary u := by
    induction u with
    | nil => rfl
    | cons t l ih => rw [List.length_cons,List.replicate_succ,ih];rfl
  have atMul (j : MP) :
      (initial m x k z s false).stacks (mulPort j) =
        initialPort [] (enc m) (enc x) (unary z) (enc k) (flag s) (mulPort j) := by
    unfold initial NativeStackCompiler.encode
    simp only [NativeStackCompiler.store_at]
    cases j <;> first | rfl | exact word _ 
  have other (i : Fin 13) (h : ∀ j, mulPort j ≠ i) :
      (initial m x k z s false).stacks i = input k z (xor s false) i :=
    NativeStackCompiler.store_away _ _ _ _ _ h
  unfold initial
  refine congrArg (fun b => C7R6StackTable.Config.mk startPC b) ?_
  funext i
  change (initial m x k z s false).stacks i = _
  by_cases hi : ∃ j, mulPort j = i
  · obtain ⟨j,rfl⟩ := hi
    exact atMul j
  rw [other i (not_exists.mp hi)]
  have h1 : i≠1 := fun e => hi ⟨.y,e.symm⟩
  have h4 : i≠4 := fun e => hi ⟨.keep,e.symm⟩
  simp only [initialPort,h1,h4,if_false,input,word,unit]
  cases s <;> simp [flag,low]



end
end Coconut.D3PhysicalControl.SeriesPart

/- The finite interpreter. No constant word other than the offset
   can have length exceeding five. Heads are its only observations. -/
namespace Coconut.D3PhysicalControl.SeriesPart
noncomputable section
open D3MomentRecordTape D3MomentRecordTape.Configured
open D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Series
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500
set_option autoImplicit false
open ParallelStore.Tree (enc)
open NativeStackCompiler (low wire symCodec boolCodec)
open Floor.Physical
open Floor.Physical.Standalone
open C7R6StackTable (Act)
open NoPECoefficientDivisionTM2Writeback (Sym)
set_option quotPrecheck false

open F4ReciprocalBitStream (recordBit)
def digit (h : Option Digit) : Bool := decide (h = some 1)
def wide (h : Option Digit) : Bool := h.any fun a => decide (2 ≤ a.val)
def code (u : Ret) : Digit := ⟨u.val,by omega⟩
def toRet (h : Option Digit) : Ret :=
  if h=some 0 then 0 else if h=some 1 then 1 else 2
theorem fromRet (r : Ret) : toRet (some (code r)) = r := by fin_cases r <;> rfl
def initialOffset (off : ℕ) (i : Ret) := if i=0 then off else if i=1 then 4 else 0
def offsetOp (i : Ret) : Op :=
  if i=0 then .pad else if i=1 then lit [0,0,0,0] else noneOp
def singleOp (x : Digit) := Op.lit [x] (show 1 ≤ 5 by decide)
def mflag (s : Bool) := if s then singleOp 1 else noneOp

def regs (w z t k h x y r : Op) : Writes :=
  ⟨get 0,get 1,get 2,get 3,w,z,t,k,h,x,y,r,fun _ => noneOp⟩

def temp (x y r : Op) := regs noneOp noneOp noneOp noneOp noneOp x y r
def work (x y r : Op) := regs (get 4) (get 5) (get 6) (get 7) (get 8) x y r
def unwind := work (get 9) (get 10) (get 11)
def newCall (sq : Bool) (u : Writes) (m x z k s : Op) : Row :=
  (math sq startPC,{u with d:=initialPort noneOp m x z k s})

def startScan (e : Use) (w z t k h x : Op) : Row :=
  (ins (.scan e true false),regs w z t k h x (singleOp 1) noneOp)

def after (c : Bool) : Use → Row
  | .count =>
    if c then (ins .setup,regs (get 4) (get 5) (get 6) noneOp noneOp noneOp noneOp noneOp)
    else startScan .count (get 4) (push 5 0) (push 6 0) noneOp noneOp (get 9)
  | .dec =>
    if c then (ins .reverse,regs (get 4) (get 5) noneOp noneOp (get 8) (get 8) noneOp noneOp)
    else newCall false (regs (get 4) (get 5) (get 6) (get 9) noneOp noneOp noneOp noneOp)
      (get 2) (get 8) (get 3) (get 7) (get 1)
  | .plus => startScan .dec (get 4) (get 5) (get 6) (get 7) (get 9) (get 7)
  | .copy => (ins (.scan .lower true false),
      regs (get 4) noneOp noneOp noneOp (get 9) (get 9) (lit [0,0,0,0,1]) noneOp)
  | .lower => (ins (.scan .upper false false),
      regs (get 4) noneOp noneOp noneOp (get 9) (get 8) (lit [0,0,0,0,1]) noneOp)
  | .upper => (ins .leave,regs (get 4) noneOp noneOp noneOp noneOp (get 8) (get 9) noneOp)

def plusRow (s : Bool) (c : Carry) (x : Option Digit) : Row :=
  if x=none ∧ c=0 then (ins (.endFrame s),temp noneOp (push 10 2) (get 11))
  else (ins (.digits s (carryOut c (digit x))),
    temp (pop 9) (push 10 (recordBit (bitOut c (digit x)))) (get 11))

def interpreter (h : Heads) : Cmd → Row
  | .beginAt i s => (ins .select,⟨singleOp (code i),mflag s,get 9,get 10,noneOp,noneOp,
      noneOp,noneOp,noneOp,get 11,noneOp,offsetOp i,fun _ => noneOp⟩)
  | .select => if h 11=none then (ins (.digits true 8),temp (get 9) (singleOp 3) noneOp)
    else (ins (.digits false 1),temp (get 9) (singleOp 3) (pop 11))
  | .digits s c => plusRow s c (h 9)
  | .endFrame s => (ins (.sign s),unwind)
  | .sign s => if h 10=some 2 then (ins (.read s),temp noneOp (pop 10) (get 11))
      else (ins (.error s),temp noneOp noneOp (get 11))
  | .read s => if h 10=none then (ins (.error s),temp noneOp noneOp (get 11))
      else if h 10=some 3 then (ins (.closed s),temp (get 9) noneOp (get 11))
      else (ins (.read s),temp (push 9 (low (digit (h 10)))) (pop 10) (get 11))
  | .closed false => (ins .select,unwind)
  | .closed true => startScan .count (get 9) noneOp (lit [1,0]) noneOp noneOp (get 9)
  | .error s => (ins (.error s),unwind)
  | .setup => startScan .dec (get 4) (get 5) (get 6) (get 4) (get 6) (get 4)
  | .scan e n c =>
    if h 9=none then (ins (.back e c),work (get 11) noneOp noneOp)
    else
      let x := digit (h 9)
      let y := digit (h 10)
      let carry₁ := Series.carry n x y c
      let op := if wide (h 10) then Cmd.second e n carry₁ else Cmd.scan e n carry₁
      (ins op,work (pop 9) (pop 10) (push 11 (low (Series.bit x y c))))
  | .second e n c => (ins (.scan e n c),work (get 9) (pop 10) (get 11))
  | .back e c => if h 9=none then (ins (.halt e c),work (get 10) noneOp noneOp)
      else (ins (.back e c),work (pop 9) (push 10 (low (digit (h 9)))) noneOp)
  | .halt e c => after c e
  | .reverse => if h 9=none then
      newCall true (regs (get 4) (get 5) noneOp noneOp noneOp noneOp noneOp noneOp)
        (get 10) (get 8) (get 5) (singleOp 1) noneOp
    else (ins .reverse,work (pop 9) (push 10 (low (digit (h 9)))) noneOp)
  | .pad n => if h 5=none then (ins (.scan .copy n false),unwind)
      else (ins (.pad n),regs (get 4) (pop 5) noneOp noneOp noneOp (push 9 0) (get 10) noneOp)
  | .leave => (dest (toRet (h 0)),{Reg.blank noneOp with x:=get 4,y:=get 9,r:=get 10})

def backSign (i : Fin Standalone.count) :=
  match number.symm i with
  | .inr (.inr (.inr v)) => v.a
  | _ => false

def resume (sq neg : Bool) : Row :=
  if sq then
    (ins (.pad neg),regs (get 4) (get 5) noneOp noneOp noneOp (lit [0,0,0]) (get (ports 9)) noneOp)
  else (ins (.scan .plus neg false),work (get 6) (get (ports 9)) noneOp)

def native (sq : Bool) (i : Fin Standalone.count) (h : Heads) : Row :=
  match Standalone.program.table i (fun j => h (ports j)) with
  | none => resume sq (backSign i)
  | some r => (math sq r.pc,{unwind with d := fun j => Op.act (ports j) (r.actions j)})

def table (c : Private) (h : Heads) : Row :=
  match c with
  | .inl i => interpreter h i
  | .inr (s,i) => native s i h

def next (off : ℕ) (x : Local) : Local :=
  match x.1 with
  | .inr _ => x
  | .inl i => runRow off x.2 (table i (look x.2))

/-- Positive-length interval of local instructions. Only the last state
    may have left the local PC interval. -/
inductive Path (off : ℕ) : Local → Local → ℕ → Prop
  | single {i : Private} {v : LiveRegs} {y : Local}
      (eq : runRow off v (table i (look v)) = y) : Path off (.inl i,v) y 1
  | cat {x y z : Local} {u v : ℕ} : Path off x y u → Path off y z v → Path off x z (u+v)

variable {x y z : Local} {off t u : ℕ}

theorem one {i : Cmd} {v : LiveRegs} {y : Local}
    (eq : runRow off v (interpreter (look v) i) = y) : Path off (ins i,v) y 1 :=
  .single eq

abbrev ShortPath (off : ℕ) (x y : Local) := ∃ v, 0<v ∧ v≤2 ∧ Path off x y v
theorem single {i : Cmd} {v : LiveRegs}
    (eq : runRow off v (interpreter (look v) i) = y) : ShortPath off (ins i,v) y :=
  ⟨1,by decide,by decide,one eq⟩
theorem twice {i : Cmd} {v : LiveRegs} {j : Cmd} {w : LiveRegs}
    (eq : runRow off v (interpreter (look v) i) = (ins j,w))
    (eq' : runRow off w (interpreter (look w) j) = y) : ShortPath off (ins i,v) y :=
  ⟨2,by decide,by decide,.cat (one eq) (one eq')⟩

end
end Coconut.D3PhysicalControl.SeriesPart

namespace Coconut.D3PhysicalControl.SeriesPart
noncomputable section
open D3MomentRecordTape D3MomentRecordTape.Configured
open D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Series
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500
set_option autoImplicit false
open ParallelStore.Tree (enc)
open NativeStackCompiler (low wire symCodec boolCodec)
open Floor.Physical
open Floor.Physical.Standalone
open C7R6StackTable (Act)
open NoPECoefficientDivisionTM2Writeback (Sym)
set_option quotPrecheck false

structure Env where
  dest : Ret
  arg : Argument

variable (e : Env)
def keep (w : Word) (z : List Unit) (t k h : Word) (x y r : Tape4) : LiveRegs :=
  ⟨[code e.dest],flag e.arg.neg,enc e.arg.m,unary e.arg.shifts,enc w,unary z,
    enc t,enc k,enc h,x,y,r,fun _ => []⟩

def simple (x y r : Tape4) := keep e [] [] [] [] [] x y r

def mark (seed : Bool) (u : List Unit) : Add → Local
  | .digit x c out => (ins (.digits seed c),simple e (enc x) out (unary u))
  | .endFrame out => (ins (.endFrame seed),simple e [] out (unary u))

def restore (seed : Bool) (u : List Unit) : Configured.Reader → Local
  | .sign x => (ins (.sign seed),simple e [] x (unary u))
  | .copy x y _ => (ins (.read seed),simple e (enc y) x (unary u))
  | .closed y _ => (ins (.closed seed),simple e (enc y) [] (unary u))
  | .invalid => (ins (.error seed),simple e [] [] (unary u))

def bump : Raise → Local
  | .select x u => (ins .select,simple e (enc x) [] (unary u))
  | .increase u a => mark e false u a
  | .restore u a => restore e false u a

def adj (s : Use) (w : Word) (z : List Unit) (t k h : Word) : Adjust → Local
  | .scan n c x y r => (ins (.scan s n c),keep e w z t k h (enc x) (syms y) (enc r))
  | .back c x y => (ins (.back s c),keep e w z t k h (enc x) (enc y) [])
  | .halt c x => (ins (.halt s c),keep e w z t k h (enc x) [] [])

def plant : Seed → Local
  | .plus a => mark e true [] a
  | .read r => restore e true [] r
  | .count w t z a => adj e .count w z t [] [] a
  | .halt w t z => (ins .setup,keep e w z t [] [] [] [] [])

def tail : Word → Ends → Local
  | w,.pad n q z x => (ins (.pad n),keep e w z [] [] [] (enc x) (syms q) [])
  | w,.copy a => adj e .copy w [] [] [] [] a
  | w,.lower x a => adj e .lower w [] [] [] x a
  | w,.upper x a => adj e .upper w [] [] [] x a
  | w,.halt x y => (ins .leave,keep e w [] [] [] [] (enc x) (enc y) [])

variable {off : ℕ}
theorem unary_count (j : ℕ) : unary (List.replicate j ()) = List.replicate j 0 := by
  simp [unary]

theorem launch (r : Word) (v : LiveRegs) (m : v.x = enc e.arg.m)
    (z : v.y = unary e.arg.shifts) (a : v.r = enc r) :
    Path off (ins (.beginAt e.dest e.arg.neg),v)
      (bump e (.select r (List.replicate (initialOffset off e.dest) ()))) 1 := by
  apply one
  simp only [bump,simple,keep]
  rw [unary_count,← m,← z,← a]
  rcases e with ⟨i,⟨w,b,l⟩⟩
  fin_cases i <;> cases b <;> rfl

theorem plus_step (b : Bool) (u : List Unit) (x : Word) (c : Carry) (t : Tape4) :
    ShortPath off (mark e b u (.digit x c t)) (mark e b u (addTick (.digit x c t))) := by
  cases x with
  | nil =>
    fin_cases c <;> exact single rfl
  | cons x xs => cases x <;> exact single rfl

theorem reader_step (b : Bool) (u : List Unit) (v : Configured.Reader)
    (notend : ∀ x s, v ≠ .closed x s) :
    ShortPath off (restore e b u v) (restore e b u (takeBit v)) := by
  cases v with
  | invalid => exact single rfl
  | closed x s => exact (notend x s rfl).elim
  | sign x =>
    cases x with
    | nil => exact single rfl
    | cons x xs => fin_cases x <;> exact single rfl
  | copy x y t =>
    cases x with
    | nil => exact single rfl
    | cons x xs => fin_cases x <;> exact single rfl

theorem adj_step (s : Use) (w : Word) (z : List Unit) (t k h : Word) (a : Adjust)
    (live : adjusted a = false) : ShortPath off (adj e s w z t k h a)
      (adj e s w z t k h (adjust a)) := by
  cases a with
  | halt => contradiction
  | back c x y =>
    cases x with
    | nil => exact single rfl
    | cons b x => cases b <;> exact single rfl
  | scan n c x y r =>
    cases x with
    | nil => exact single rfl
    | cons x xs =>
      cases y with
      | nil => cases x <;> exact single rfl
      | cons y ys =>
        cases y with
        | digit y => cases x <;> cases y <;> exact single rfl
        | packed a b d =>
          refine twice (j := .second s n (Series.carry n x false c))
            (w := keep e w z t k h (enc xs) (NativeStackCompiler.pair b d :: syms ys)
              (enc (Series.bit x false c :: r))) ?_ ?_
          · cases x <;> cases a <;> rfl
          · rfl

theorem release (w x y : Word) :
    Path off (tail e w (.halt x y)) (dest e.dest,inputReg (enc w) (enc x) (enc y)) 1 := by
  apply one
  rw [interpreter]
  have h : toRet (look (keep e w [] [] [] [] (enc x) (enc y) []) 0) = e.dest :=
    fromRet e.dest
  rw [h]
  rfl




end
end Coconut.D3PhysicalControl.SeriesPart

namespace Coconut.D3PhysicalControl.SeriesPart
noncomputable section
open D3MomentRecordTape D3MomentRecordTape.Configured
open D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Series
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500
set_option autoImplicit false
open ParallelStore.Tree (enc)
open NativeStackCompiler (low wire symCodec boolCodec)
open Floor.Physical
open Floor.Physical.Standalone
open C7R6StackTable (Act)
open NoPECoefficientDivisionTM2Writeback (Sym)
set_option quotPrecheck false

open C7R6StackTable (Config run run_succ)
abbrev Native := Config Standalone.count 4 13
def place (sq : Bool) (v : LiveRegs) (c : Native) : Local :=
  (math sq c.pc,{v with d:=c.stacks})

variable {off : ℕ}
theorem run_one (sq : Bool) (v : LiveRegs) (c : Native)
    (live : Active bus mulPC mulRet divPC c.pc) :
    Path off (place sq v c) (place sq v (C7R6StackTable.step program c)) 1 := by
  have a := active_not_halt c live
  apply Path.single
  have h : (fun j => look {v with d:=c.stacks} (ports j)) = tops c.stacks := by
    funext j
    rw [look,Reg.at_math]; rfl
  change runRow off _ (native sq c.pc _) = _
  rw [native,h]
  have b : program.table c.pc (tops c.stacks) ≠ none := a
  cases he : program.table c.pc (tops c.stacks) with
  | none => contradiction
  | some r =>
    have se : C7R6StackTable.step program c = ⟨r.pc,fun j => (r.actions j).apply (c.stacks j)⟩ := by
      unfold C7R6StackTable.step
      rw [show C7R6StackTable.instruction program c = some r from he]
    rw [se]
    have changeD : (fun j => Op.eval off {v with d:=c.stacks} (Op.act (ports j) (r.actions j))) =
        (fun j => (r.actions j).apply (c.stacks j)) := by
      funext j; rw [Op.eval,Reg.at_math]
    exact congrArg (fun b => (math sq r.pc,{v with d:=b})) changeD

theorem run_end (sq : Bool) (v : LiveRegs) (c : Native) (d : Floor.Div.Cfg)
    (pc : c.pc = divRet d.var) :
    Path off (place sq v c)
      (runRow off {v with d:=c.stacks} (resume sq d.var.a)) 1 := by
  apply Path.single
  change runRow off _ (native sq c.pc _) = _
  rw [native,pc]
  have h (f) : program.table (divRet d.var) f = none := by
    unfold program divRet
    simp only [Equiv.symm_apply_apply]
    rfl
  rw [h]
  have sign : backSign (divRet d.var) = d.var.a := by
    simp only [backSign,divRet,Equiv.symm_apply_apply]
  rw [sign]

theorem run_all (sq : Bool) (v : LiveRegs) (c : Native) (d : Floor.Div.Cfg)
    (n : ℕ) (live : ∀ i < n, Active bus mulPC mulRet divPC (run program c i).pc)
    (pc : (run program c n).pc = divRet d.var) :
    Path off (place sq v c)
      (runRow off {v with d:=(run program c n).stacks} (resume sq d.var.a)) (n+1) := by
  induction n generalizing c with
  | zero => exact run_end sq v c d pc
  | succ n ih =>
    have eq (i) : run program c (i+1) = run program (C7R6StackTable.step program c) i := by
      rw [Nat.add_comm,C7R6StackTable.run_add];rfl
    rw [eq] at pc ⊢
    rw [Nat.add_comm (n+1)]
    exact .cat (run_one sq v c (live 0 (by omega))) (ih _
      (fun i hi => by rw [← eq]; exact live _ (by omega)) pc)

variable (e : Env)

def prod (w : Word) (z : List Unit) (t k h b : Word) : Local :=
  place false (keep e w z t b [] [] [] [])
    (initial e.arg.m h k e.arg.shifts e.arg.neg false)
def sqr (w : Word) (z : List Unit) (h m : Word) : Local :=
  place true (keep e w z [] [] [] [] [] []) (initial m h [true] z false false)

theorem launchMul (w : Word) (z : List Unit) (t k h b : Word) :
    ShortPath off (adj e .dec w z t k h (.halt false b)) (prod e w z t k h b) := by
  apply single
  rw [prod,call_regs]
  have hd : (fun j => Op.eval off (keep e w z t k h (enc b) [] [])
      (initialPort noneOp (get 2) (get 8) (get 3) (get 7) (get 1) j)) =
      initialPort [] (enc e.arg.m) (enc h) (unary e.arg.shifts) (enc k) (flag e.arg.neg) := by
    funext j; fin_cases j <;> rfl
  exact congrArg (fun a => (math false startPC,{keep e w z t b [] [] [] [] with d:=a})) hd

theorem launchSqr (w : Word) (z : List Unit) (h m : Word) :
    ShortPath off (ins .reverse,keep e w z [] [] h [] (enc m) []) (sqr e w z h m) := by
  apply single
  rw [sqr,call_regs]
  have hd : (fun j => Op.eval off (keep e w z [] [] h [] (enc m) [])
      (initialPort noneOp (get 10) (get 8) (get 5) (singleOp 1) noneOp j)) =
      initialPort [] (enc m) (enc h) (unary z) (enc [true]) (flag false) := by
    funext j; fin_cases j <;> rfl
  exact congrArg (fun a => (math true startPC,{keep e w z [] [] [] [] [] [] with d:=a})) hd

variable {u : ℕ} {d : Floor.Div.Cfg}
theorem mulRun (w : Word) (z : List Unit) (t k h b : Word)
    (actual : First Floor.tick Floor.done
      (Floor.beginOp e.arg.m h e.arg.neg false k e.arg.shifts) u (.div d)) :
    ∃ i, 0 < i ∧ i ≤ 16*(u+1) ∧ Path off (prod e w z t k h b)
      (adj e .plus w z t b [] (.scan d.var.a false t (d.stk .qr) [])) i := by
  obtain ⟨v,_,cap,live,pc,ports₀⟩ := observed actual
  have ht := run_all (off:=off) false (keep e w z t b [] [] [] []) _ d v live pc
  refine ⟨v+1,by omega,by omega,?_⟩
  have hp := ports₀ .qr
  exact (congrArg (fun y => Path off (prod e w z t k h b)
    (ins (.scan .plus d.var.a false),keep e w z t b [] (enc t) y []) (v+1)) hp).mp ht

theorem squareRun (w : Word) (z : List Unit) (h m : Word)
    (actual : First Floor.tick Floor.done
      (Floor.beginOp m h false false [true] z) u (.div d)) :
    ∃ i, 0 < i ∧ i ≤ 16*(u+1) ∧ Path off (sqr e w z h m)
      (tail e w (Series.finish d z)) i := by
  obtain ⟨v,_,cap,live,pc,ports₀⟩ := observed actual
  have ht := run_all (off:=off) true (keep e w z [] [] [] [] [] []) _ d v live pc
  refine ⟨v+1,by omega,by omega,?_⟩
  have hp := ports₀ .qr
  exact (congrArg (fun y => Path off (sqr e w z h m)
    (ins (.pad d.var.a),keep e w z [] [] [] [0,0,0] y []) (v+1)) hp).mp ht




end
end Coconut.D3PhysicalControl.SeriesPart

namespace Coconut.D3PhysicalControl.SeriesPart
noncomputable section
open D3MomentRecordTape D3MomentRecordTape.Configured
open D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Series
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500
set_option autoImplicit false
open ParallelStore.Tree (enc)
open NativeStackCompiler (low wire symCodec boolCodec)
open Floor.Physical
open Floor.Physical.Standalone
open C7R6StackTable (Act)
open NoPECoefficientDivisionTM2Writeback (Sym)
set_option quotPrecheck false

/-- Ghost state only for proof. All loops execute on the finite interpreter. -/
inductive Cursor
  | up (u : Raise)
  | seed (s : Seed)
  | dec (w : Word) (z : List Unit) (t k h : Word) (v : Adjust)
  | times (w : Word) (z : List Unit) (t k h b : Word)
  | plus (w : Word) (z : List Unit) (t b : Word) (v : Adjust)
  | rev (w : Word) (z : List Unit) (h x m : Word)
  | sq (w : Word) (z : List Unit) (h m : Word)
  | close (w : Word) (u : Ends)

variable (e : Env)
def src : Cursor → Series.Call
  | .up a => .load a
  | .seed v => .execute (.setup v)
  | .dec w z t k h v => body w z (.dec t z k h v)
  | .times w z t k h b => mul w z t z b (Floor.beginOp e.arg.m h e.arg.neg false k e.arg.shifts)
  | .plus w z t b v => body w z (.plus t z b v)
  | .rev w z h x m => body w z (.rev z h x m)
  | .sq w z h m => square w z (Floor.beginOp m h false false [true] z)
  | .close w v => .execute (.ends w v)

def repr : Cursor → Local
  | .up a => bump e a
  | .seed v => plant e v
  | .dec w z t k h v => adj e .dec w z t k h v
  | .times w z t k h b => prod e w z t k h b
  | .plus w z t b v => adj e .plus w z t b [] v
  | .rev w z h x m => (ins .reverse,keep e w z [] [] h (enc x) (enc m) [])
  | .sq w z h m => sqr e w z h m
  | .close w v => tail e w v

def Ordinary (off : ℕ) (u : Cursor) :=
  ∃ v, callStep e.arg (src e u) = src e v ∧ ShortPath off (repr e u) (repr e v)
variable (off : ℕ)

theorem up_one (a : Raise) : Ordinary e off (.up a) := by
  cases a with
  | select x u =>
    cases u with
    | nil => exact ⟨.seed (seed x),rfl,single rfl⟩
    | cons _ z => exact ⟨.up (.increase z (.digit x 1 [3])),rfl,single rfl⟩
  | increase u a =>
    cases a with
    | digit x c t => exact ⟨.up (.increase u (addTick (.digit x c t))),rfl,plus_step e false u x c t⟩
    | endFrame x => exact ⟨.up (.restore u (.sign x)),rfl,single rfl⟩
  | restore u a =>
    cases a with
    | closed x _ => exact ⟨.up (.select x u),rfl,single rfl⟩
    | sign x => exact ⟨.up (.restore u (takeBit (.sign x))),rfl,reader_step e false u (.sign x) (by simp)⟩
    | copy x y b => exact ⟨.up (.restore u (takeBit (.copy x y b))),rfl,
        reader_step e false u (.copy x y b) (by simp)⟩
    | invalid => exact ⟨.up (.restore u .invalid),rfl,reader_step e false u .invalid (by simp)⟩

theorem plant_one (a : Seed) : Ordinary e off (.seed a) := by
  cases a with
  | plus a =>
    cases a with
    | digit x c t => exact ⟨.seed (.plus (addTick (.digit x c t))),rfl,plus_step e true [] x c t⟩
    | endFrame x => exact ⟨.seed (.read (.sign x)),rfl,single rfl⟩
  | read a =>
    cases a with
    | closed x _ => exact ⟨.seed (.count x [true,false] [] (subtractOne x)),rfl,single rfl⟩
    | sign x => exact ⟨.seed (.read (takeBit (.sign x))),rfl,reader_step e true [] (.sign x) (by simp)⟩
    | copy x y b => exact ⟨.seed (.read (takeBit (.copy x y b))),rfl,
        reader_step e true [] (.copy x y b) (by simp)⟩
    | invalid => exact ⟨.seed (.read .invalid),rfl,reader_step e true [] .invalid (by simp)⟩
  | count w t z d =>
    cases d with
    | halt c y =>
      cases c
      · exact ⟨.seed (.count w (false::t) (()::z) (subtractOne y)),rfl,single rfl⟩
      · exact ⟨.seed (.halt w t z),rfl,single rfl⟩
    | scan n c x q r => exact ⟨.seed (.count w t z (adjust (.scan n c x q r))),rfl,
        adj_step e .count w z t [] [] (.scan n c x q r) rfl⟩
    | back c x y => exact ⟨.seed (.count w t z (adjust (.back c x y))),rfl,
        adj_step e .count w z t [] [] (.back c x y) rfl⟩
  | halt w t z => exact ⟨.dec w z t w t (subtractOne w),rfl,single rfl⟩

theorem dec_one (w : Word) (z : List Unit) (t k h : Word) (a : Adjust) :
    Ordinary e off (.dec w z t k h a) := by
  cases a with
  | halt c b =>
    cases c
    · exact ⟨.times w z t k h b,rfl,launchMul e w z t k h b⟩
    · exact ⟨.rev w z h h [],rfl,single rfl⟩
  | scan n c x q r => exact ⟨.dec w z t k h (adjust (.scan n c x q r)),rfl,
      adj_step e .dec w z t k h (.scan n c x q r) rfl⟩
  | back c x y => exact ⟨.dec w z t k h (adjust (.back c x y)),rfl,
      adj_step e .dec w z t k h (.back c x y) rfl⟩

theorem add_one (w : Word) (z : List Unit) (t b : Word) (a : Adjust) :
    Ordinary e off (.plus w z t b a) := by
  cases a with
  | halt c y => exact ⟨.dec w z t b y (subtractOne b),rfl,single rfl⟩
  | scan n c x q r => exact ⟨.plus w z t b (adjust (.scan n c x q r)),rfl,
      adj_step e .plus w z t b [] (.scan n c x q r) rfl⟩
  | back c x y => exact ⟨.plus w z t b (adjust (.back c x y)),rfl,
      adj_step e .plus w z t b [] (.back c x y) rfl⟩

theorem rev_one (w : Word) (z : List Unit) (h x m : Word) :
    Ordinary e off (.rev w z h x m) := by
  cases x with
  | nil => exact ⟨.sq w z h m,rfl,launchSqr e w z h m⟩
  | cons b bs => exact ⟨.rev w z h bs (b::m),rfl,by cases b <;> exact single rfl⟩

theorem close_one (w : Word) (s : Ends) (live : endsDone s = false) :
    Ordinary e off (.close w s) := by
  cases s with
  | pad b q z x =>
    cases z with
    | nil => exact ⟨.close w (.copy (.scan b false x q [])),rfl,single rfl⟩
    | cons _ z => exact ⟨.close w (.pad b q z (false::x)),rfl,single rfl⟩
  | copy a =>
    cases a with
    | halt c x => exact ⟨.close w (.lower x (.scan true false x sixteen [])),rfl,single rfl⟩
    | scan n c x q r => exact ⟨.close w (.copy (adjust (.scan n c x q r))),rfl,
        adj_step e .copy w [] [] [] [] (.scan n c x q r) rfl⟩
    | back c x y => exact ⟨.close w (.copy (adjust (.back c x y))),rfl,
        adj_step e .copy w [] [] [] [] (.back c x y) rfl⟩
  | lower t a =>
    cases a with
    | halt c x => exact ⟨.close w (.upper x (.scan false false t sixteen [])),rfl,single rfl⟩
    | scan n c x q r => exact ⟨.close w (.lower t (adjust (.scan n c x q r))),rfl,
        adj_step e .lower w [] [] [] t (.scan n c x q r) rfl⟩
    | back c x y => exact ⟨.close w (.lower t (adjust (.back c x y))),rfl,
        adj_step e .lower w [] [] [] t (.back c x y) rfl⟩
  | upper t a =>
    cases a with
    | halt c x => exact ⟨.close w (.halt t x),rfl,single rfl⟩
    | scan n c x q r => exact ⟨.close w (.upper t (adjust (.scan n c x q r))),rfl,
        adj_step e .upper w [] [] [] t (.scan n c x q r) rfl⟩
    | back c x y => exact ⟨.close w (.upper t (adjust (.back c x y))),rfl,
        adj_step e .upper w [] [] [] t (.back c x y) rfl⟩
  | halt => contradiction


end
end Coconut.D3PhysicalControl.SeriesPart

namespace Coconut.D3PhysicalControl.SeriesPart
noncomputable section
open D3MomentRecordTape D3MomentRecordTape.Configured
open D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Series
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500
set_option autoImplicit false
open ParallelStore.Tree (enc)
open NativeStackCompiler (low wire symCodec boolCodec)
open Floor.Physical
open Floor.Physical.Standalone
open C7R6StackTable (Act)
open NoPECoefficientDivisionTM2Writeback (Sym)
set_option quotPrecheck false

variable (e : Env) (off : ℕ) {u : Cursor} {t : ℕ} {z : Series.Call}

/-- Recursing on the caller's actual remaining clock consumes one ordinary
    step or all of one nested call and its genuine exit step. -/
def Progress (u : Cursor) (t : ℕ) (z : Series.Call) :=
  ∃ (v : Cursor) (s d : ℕ), s<t ∧ 0<d ∧ d ≤ 16*(t-s) ∧
    Path off (repr e u) (repr e v) d ∧ First (callStep e.arg) callDone (src e v) s z

theorem regular (h : Ordinary e off u)
    (run : First (callStep e.arg) callDone (src e u) (t+1) z) :
    Progress e off u (t+1) z := by
  obtain ⟨v,hv,d,hd,lim,pass⟩ := h
  have rem := follow_one run
  rw [hv] at rem
  exact ⟨v,t,d,by omega,hd,by omega,pass,rem⟩

theorem progress (u : Cursor) (run : First (callStep e.arg) callDone (src e u) (t+1) z) :
    Progress e off u (t+1) z := by
  cases u with
  | up a => exact regular _ _ (up_one e off a) run
  | seed s => exact regular _ _ (plant_one e off s) run
  | dec w v r k h a => exact regular _ _ (dec_one e off w v r k h a) run
  | plus w v r b a => exact regular _ _ (add_one e off w v r b a) run
  | rev w v h x m => exact regular _ _ (rev_one e off w v h x m) run
  | close w a => exact regular _ _ (close_one e off w a (run.2.2 0 (by omega))) run
  | times w v r k h b =>
    obtain ⟨i,d,cap,first,last⟩ := takeMul (w:=w) (s:=v) (r:=r) (z:=v) (k:=b)
      (v:=Floor.beginOp e.arg.m h e.arg.neg false k e.arg.shifts) run
    obtain ⟨j,hj,price,path⟩ := mulRun (off:=off) e w v r k h b first
    exact ⟨.plus w v r b (.scan d.var.a false r (d.stk .qr) []),t+1-(i+1),j,
      by omega,hj,by omega,path,last⟩
  | sq w v h m =>
    obtain ⟨i,d,cap,first,last⟩ := takeSquare (w:=w) (s:=v)
      (v:=Floor.beginOp m h false false [true] v) run
    obtain ⟨j,hj,price,path⟩ := squareRun (off:=off) e w v h m first
    exact ⟨.close w (Series.finish d v),t+1-(i+1),j,by omega,hj,by omega,path,last⟩

def returnedTo (w x y : Word) := (dest e.dest,inputReg (enc w) (enc x) (enc y))

theorem flow {w x y : Word} (u : Cursor)
    (run : First (callStep e.arg) callDone (src e u) t (.execute (Series.exit w x y))) :
    ∃ d, 0<d ∧ d ≤ 16*t+1 ∧ Path off (repr e u) (returnedTo e w x y) d := by
  induction t using Nat.strong_induction_on generalizing u with
  | h t ih =>
    cases t with
    | zero =>
      have h : src e u = .execute (Series.exit w x y) := run.1
      have done : callDone (src e u) = true := (congrArg callDone h).trans run.2.1
      cases u <;> try exact Bool.noConfusion (show false = true from done)
      case close w' v =>
        have eq := Series.Call.execute.inj h
        change Exp.ends w' v = Exp.ends w (.halt x y) at eq
        cases eq
        exact ⟨1,by decide,by decide,release e w x y⟩
    | succ t =>
      obtain ⟨v,s,d,lt,hd,cost,path,rem⟩ := progress e off u run
      obtain ⟨d',hd',fee,rest⟩ := ih s lt v rem
      exact ⟨d+d',by omega,by omega,.cat path rest⟩

theorem local_run {r w x y : Word} (v : LiveRegs) (m : v.x = enc e.arg.m)
    (shift : v.y = unary e.arg.shifts) (arg : v.r = enc r)
    (run : First (callStep e.arg) callDone (Series.call r (initialOffset off e.dest)) t
      (.execute (Series.exit w x y))) :
    ∃ d, 0<d ∧ d ≤ 16*t+2 ∧ Path off (ins (.beginAt e.dest e.arg.neg),v)
      (returnedTo e w x y) d := by
  obtain ⟨d,_,cost,path⟩ := flow e off (.up (.select r (List.replicate (initialOffset off e.dest) ()))) run
  exact ⟨1+d,by omega,by omega,.cat (launch e r v m shift arg) path⟩



end
end Coconut.D3PhysicalControl.SeriesPart


namespace Coconut.D3PhysicalControl.SeriesPart
noncomputable section
open D3MomentRecordTape D3MomentRecordTape.Configured
open D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Series
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500
set_option autoImplicit false
open ParallelStore.Tree (enc)
open NativeStackCompiler (low wire symCodec boolCodec)
open Floor.Physical
open Floor.Physical.Standalone
open C7R6StackTable (Act)
open NoPECoefficientDivisionTM2Writeback (Sym)
set_option quotPrecheck false

open ParallelStore (Edit Block Short RuleX eyes)
open ParallelStore.Tree (Trace Bits Code)
variable {q k H : ℕ}

def labels := 120 + 2*Standalone.count

def order : Private ≃ Fin labels :=
  (Fintype.equivFin Private).trans (finCongr (by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,total];rfl))

/-- The caller may choose any physical stack and label embeddings.
    No return label is written by this code. -/
structure Site (q k : ℕ) where
  slot : Port ↪ Fin k
  pc : Fin labels ↪ Fin q
  ret : Ret → Fin q

def Op.compile (off : ℕ) (s : Port ↪ Fin k) : Op → Edit 4 k
  | .lit l _ => ⟨l,.empty⟩
  | .pad => ⟨List.replicate off 0,.empty⟩
  | .act j a => Edit.old (s j) a

theorem Op.small (off : ℕ) (s : Port ↪ Fin k) (a : Op) :
    (a.compile off s).front.length ≤ max 5 off := by
  cases a with
  | lit l h => exact h.trans (le_max_left _ _)
  | pad => simp only [compile,List.length_replicate]; exact le_max_right _ _
  | act j a => cases a <;> simp only [compile,Edit.old,List.length_cons,List.length_nil] <;> omega

namespace Site
variable (s : Site q k)

def away (i : Fin k) := ∀ j, s.slot j ≠ i
def inside (i : Fin q) := i ∈ Set.range s.pc
def exits := ∀ i j, s.pc i ≠ s.ret j
def loc : Target → Fin q := Sum.elim (fun i => s.pc (order i)) s.ret
def entry (r : Ret) (neg : Bool) : Fin q := s.pc (order (.inl (.beginAt r neg)))

def read (a : Bits k) : LiveRegs :=
  ⟨a (s.slot 0),a (s.slot 1),a (s.slot 2),a (s.slot 3),a (s.slot 4),a (s.slot 5),
    a (s.slot 6),a (s.slot 7),a (s.slot 8),a (s.slot 9),a (s.slot 10),a (s.slot 11),
    fun j => a (s.slot (ports j))⟩

@[simp] theorem read_at (a : Bits k) (i : Port) :
    (s.read a).atPort i = a (s.slot i) := by fin_cases i <;> rfl

theorem read_ext (v : LiveRegs) (a : Bits k) (eq : ∀ i, a (s.slot i) = v.atPort i) :
    s.read a = v := by
  have h (i : Fin 13) : a (s.slot (ports i)) = v.d i := (eq (ports i)).trans (Reg.at_math _ _)
  unfold read
  rw [funext h,eq,eq,eq,eq,eq,eq,eq,eq,eq,eq,eq,eq]
  rfl

variable (off : ℕ)
def edits (a : Writes) : Fin k → Edit 4 k :=
  Function.extend s.slot (fun i => (a.atPort i).compile off s.slot) (fun j => ⟨[],.copy j⟩)

theorem edit_at (a : Writes) (i : Port) :
    s.edits off a (s.slot i) = (a.atPort i).compile off s.slot :=
  s.slot.injective.extend_apply _ _ _

theorem edit_away (a : Writes) (j : Fin k) (hj : s.away j) :
    s.edits off a j = ⟨[],.copy j⟩ :=
  Function.extend_apply' _ _ _ (not_exists.mpr hj)

theorem op_read (a : Bits k) (x : Op) :
    (x.compile off s.slot).read a = x.eval off (s.read a) := by
  cases x with
  | lit => simp [Op.compile,Edit.read,ParallelStore.Origin.read,Op.eval]
  | pad => simp [Op.compile,Edit.read,ParallelStore.Origin.read,Op.eval]
  | act j m => simpa only [Op.compile,Op.eval,read_at] using ParallelStore.old_read a (s.slot j) m

def block : Block q 4 k labels where
  pc := s.pc
  row i h :=
    let r := table (order.symm i) (fun j => h (s.slot j))
    ⟨s.loc r.1,s.edits off r.2⟩

theorem bound (i : Fin labels) (h : ParallelStore.Heads 4 k) (j : Fin k) :
    (((s.block off).row i h).write j).front.length ≤ max 5 off := by
  let r := table (order.symm i) (fun j => h (s.slot j))
  change (s.edits off r.2 j).front.length ≤ max 5 off
  by_cases e : ∃ a, s.slot a = j
  · obtain ⟨a,rfl⟩ := e
    rw [edit_at]
    exact Op.small _ _ _
  rw [edit_away _ _ _ _ (not_exists.mp e)]
  exact Nat.zero_le _

theorem installed {P : Code q k} (base : Short P H) (size : max 5 off ≤ H) :
    let T := (s.block off).add P
    Short T H ∧ (s.block off).Installed T ∧ ∀ j, ¬s.inside j → T.code j = P.code j := by
  refine ⟨(s.block off).short_add base (fun i h j => (s.bound off i h j).trans size),
    (s.block off).installed P,?_⟩
  intro j hj
  exact (s.block off).outside P _ (fun i h => hj ⟨i,h⟩)

variable {P : Code q k}
theorem one_step (inst : (s.block off).Installed P) (a : Bits k) (i : Private) (y : Local)
    (eq : runRow off (s.read a) (table i (look (s.read a))) = y) :
    ∃ b : Bits k, s.read b = y.2 ∧ Trace P s.inside s.away
      ⟨s.pc (order i),a⟩ ⟨s.loc y.1,b⟩ 1 := by
  subst y
  let r := table i (look (s.read a))
  have look_eq : (fun j => eyes a (s.slot j)) = look (s.read a) := by
    funext j
    rw [look,read_at]
    rfl
  have row : (s.block off).row (order i) (eyes a) = ⟨s.loc r.1,s.edits off r.2⟩ := by
    simp only [block,Equiv.symm_apply_apply,look_eq,r]
  obtain ⟨eq,active⟩ := (s.block off).execute inst (order i) a
  rw [row] at eq
  refine ⟨_,?_,Trace.one eq active ⟨order i,rfl⟩ ?_⟩
  · apply s.read_ext
    intro j
    change (s.edits off r.2 (s.slot j)).read a = (r.2.map (Op.eval off (s.read a))).atPort j
    rw [edit_at,op_read,Reg.map_at]
  · intro j hj
    change (s.edits off r.2 j).read a = _
    rw [edit_away _ _ _ _ hj]
    rfl

theorem follow (inst : (s.block off).Installed P) {x y : Local} {t : ℕ}
    (path : Path off x y t) (a : Bits k) (init : s.read a = x.2) :
    ∃ b : Bits k, s.read b = y.2 ∧ Trace P s.inside s.away
      ⟨s.loc x.1,a⟩ ⟨s.loc y.1,b⟩ t := by
  induction path generalizing a with
  | @single i v y eq =>
    change s.read a = v at init
    subst v
    exact s.one_step off inst a i y eq
  | cat _ _ ih jh =>
    obtain ⟨b,hb,left⟩ := ih a init
    obtain ⟨c,hc,right⟩ := jh b hb
    exact ⟨c,hc,left.cat right⟩

/-- Main 8, 9, 10 are local 9, 10, 11. Arbitrary initial private stacks.
    They all return empty, even if the input or a result has high zeroes. -/
theorem execute (inst : (s.block off).Installed P) (ret : s.exits)
    (i : Ret) (a : Argument) (r : Word) (v : Bits k) {t : ℕ} {w x y : Word}
    (m : v (s.slot 9) = enc a.m) (z : v (s.slot 10) = unary a.shifts)
    (start : v (s.slot 11) = enc r)
    (run : First (callStep a) callDone (Series.call r (initialOffset off i)) t
      (.execute (Series.exit w x y))) :
    ∃ (u : ℕ) (b : Bits k), 0<u ∧ u ≤ 16*t+2 ∧ u ≤ 16*(t+1) ∧
      b (s.slot 9)=enc w ∧ b (s.slot 10)=enc x ∧ b (s.slot 11)=enc y ∧
      (∀ j, j≠9 → j≠10 → j≠11 → b (s.slot j)=[]) ∧
      Trace P s.inside s.away ⟨s.entry i a.neg,v⟩ ⟨s.ret i,b⟩ u ∧
      ∀ l < u, ∀ j, ((ParallelStore.next P)^[l] ⟨s.entry i a.neg,v⟩).pc ≠ s.ret j := by
  obtain ⟨u,hu,fee,path⟩ := local_run ⟨i,a⟩ off (s.read v) m z start run
  obtain ⟨b,hb,tr⟩ := s.follow off inst path v rfl
  have h (j : Port) : b (s.slot j)=(inputReg (enc w) (enc x) (enc y)).atPort j := by
    rw [← s.read_at b j, hb];rfl
  refine ⟨u,b,hu,fee,by omega,h 9,h 10,h 11,?_,tr,?_⟩
  · intro j hj hk hl
    rw [h]
    fin_cases j <;> first | rfl | contradiction
  · intro l hl j
    obtain ⟨k₀,hk⟩ := (tr.mid l hl).1
    exact fun he => ret _ j (hk.trans he)
end Site

end
end Coconut.D3PhysicalControl.SeriesPart

namespace Coconut.D3PhysicalControl.SeriesPart
noncomputable section
open D3MomentRecordTape.Configured.Floor.Physical
set_option autoImplicit false
set_option maxRecDepth 8192
variable {q k : ℕ}

/- A concrete placement under the physical controller's existing budget. -/
namespace Layout
def limit : ℕ := 16 + 4096 + 2 * Standalone.count

theorem room : 64 + labels ≤ limit := by
  unfold labels limit
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_right (by decide : 64+120 ≤ 16+4096) _

def index (i : Port) : ℕ :=
  if i.val < 9 then 15+i.val else if i.val < 12 then 3+i.val else 35+i.val

def slot (hk : 60 ≤ k) : Port ↪ Fin k where
  toFun i := ⟨index i,by unfold index; split_ifs <;> omega⟩
  inj' := by
    intro i j eq
    have he : index i = index j := congrArg Fin.val eq
    apply Fin.ext
    unfold index at he
    split_ifs at he <;> omega

def pc (hq : limit ≤ q) : Fin labels ↪ Fin q where
  toFun i := ⟨64+i.val,lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (room.trans hq)⟩
  inj' := by
    intro i j e
    apply Fin.ext
    exact Nat.add_left_cancel (show 64+i.val=64+j.val from congrArg Fin.val e)

def site (hk : 60 ≤ k) (hq : limit ≤ q) (ret : Ret → Fin q) : Site q k :=
  ⟨slot hk,pc hq,ret⟩

variable (hk : 60 ≤ k) (hq : limit ≤ q) (ret : Ret → Fin q)
theorem limits (i : Fin labels) :
    64 ≤ ((site hk hq ret).pc i).val ∧ ((site hk hq ret).pc i).val < limit :=
  ⟨Nat.le_add_right _ _,lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) room⟩

theorem exits (h : ∀ j, (ret j).val < 64 ∨ limit ≤ (ret j).val) : (site hk hq ret).exits := by
  intro i j e
  have hh := limits hk hq ret i
  rw [e] at hh
  exact (h j).elim (fun v => (not_lt.mpr hh.1) v) (fun v => (not_lt.mpr v) hh.2)

theorem main :
    ((site hk hq ret).slot 9).val = 12 ∧
    ((site hk hq ret).slot 10).val = 13 ∧
    ((site hk hq ret).slot 11).val = 14 := ⟨rfl,rfl,rfl⟩

theorem away (j : Fin k) (h : j.val < 12 ∨ (24 ≤ j.val ∧ j.val < 47) ∨ 60 ≤ j.val) :
    (site hk hq ret).away j := by
  intro i eq
  have he : index i = j.val := congrArg Fin.val eq
  unfold index at he
  split_ifs at he <;> omega

end Layout
end
end Coconut.D3PhysicalControl.SeriesPart
