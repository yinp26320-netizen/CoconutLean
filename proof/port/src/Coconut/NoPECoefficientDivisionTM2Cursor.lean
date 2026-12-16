import Coconut.NoPECoefficientDivisionTM2Writeback

/-! Fixed native magnitude row for the prepared F.3 records. The actual
stack tops and the finite control determine every instruction. No clock,
record length, or whole-tape map is consulted by the native program. -/
namespace Coconut.NoPECoefficientDivisionTM2Cursor
open NoPECoefficientDivisionSweep (Cell Flags advance writeCell)
open NoPECoefficientDivisionBank (Ready bank tickBank nextPolarity rem divisor row)
open NoPECoefficientDivisionCursor (Machine Phase tickRow ticksRow halted)
open NoPECoefficientDivisionTM2Writeback (Sym pack)
open Turing

set_option backward.isDefEq.respectTransparency.types false in
inductive Port where | rl | rr | il | ir | ql | qr
deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency.types false in
inductive PC where | ready | forward | rewind | publish
deriving DecidableEq, Fintype, Repr

structure Reg where
  polarity : Bool
  opposite : Bool
  a : Bool
  b : Bool
  cell : Option Sym
deriving DecidableEq, Fintype, Repr

abbrev A : Port → Type := fun _ => Sym
abbrev Cfg := TM2.Cfg A PC Reg
abbrev Stmt := TM2.Stmt A PC Reg

def popInto (k : Port) (q : Stmt) : Stmt :=
  .pop k (fun s v => {s with cell := v}) q

def putBack (k : Port) (q : Stmt) : Stmt :=
  .push k (fun s => s.cell.getD (.digit false)) q

def clearGoto (pc : PC) : Stmt :=
  .load (fun s => {s with cell := none}) (.goto (fun _ => pc))

def cellBit (s : Reg) : Bool :=
  match s.cell with | some (.digit a) => a | _ => false

def activeCell (s : Reg) : Cell :=
  match s.cell with
  | some (.packed a b c) => bank s.polarity ⟨a,b,c⟩
  | _ => ⟨false,false,false⟩

def forwardCell (s : Reg) : Sym :=
  pack (bank s.polarity (writeCell (s.a,s.b) (activeCell s)))

def updateFlags (s : Reg) : Reg :=
  let f := advance (s.a,s.b) (activeCell s)
  { s with a := f.1, b := f.2, cell := none }

def code : PC → Stmt
  | .ready => popInto .ir (.branch (fun s => s.cell.isSome)
      (putBack .il (.load (fun s => {s with a := cellBit s, cell := none})
        (.goto (fun _ => .forward))))
      .halt)
  | .forward => popInto .rr (.branch (fun s => s.cell.isSome)
      (.push .rl forwardCell (.load updateFlags (.goto (fun _ => .forward))))
      (.load (fun s => {s with a := false}) (.goto (fun _ => .rewind))))
  | .rewind => popInto .rl (.branch (fun s => s.cell.isSome)
      (putBack .rr (clearGoto .rewind))
      (.goto (fun _ => .publish)))
  | .publish => .push .qr (fun s => .digit (!s.b))
      (.load (fun s => {s with polarity := nextPolarity s.polarity s.b, b := false})
        (.goto (fun _ => .ready)))

def label : Phase → Option PC
  | .ready _ => some .ready
  | .inside _ f => match f.mode with
    | .forward _ => some .forward
    | .rewind _ => some .rewind
    | .done _ => some .publish
  | .halted _ => none

def rowReg (o : Bool) : Phase → Reg
  | .ready d | .halted d => ⟨d.polarity,o,false,false,none⟩
  | .inside p f => match f.mode with
    | .forward v => ⟨p,o,v.1,v.2,none⟩
    | .rewind b | .done b => ⟨p,o,false,b,none⟩

def encode (o : Bool) (s : Machine) : Cfg :=
  ⟨label s.phase,rowReg o s.phase,fun k => match k with
    | .rl => match s.phase with | .inside _ f => f.left.map pack | _ => []
    | .rr => match s.phase with
      | .ready d | .halted d => d.tape.map pack
      | .inside _ f => f.right.map pack
    | .il => s.inputLeft.map Sym.digit
    | .ir => s.inputRight.map Sym.digit
    | .ql => []
    | .qr => s.outputLeft.map Sym.digit⟩

/-- Valid cursor states have rewound the frame when publishing, so an
arbitrary (unreachable) .done with a nonempty left stack is excluded. -/
def aligned (s : Machine) : Prop :=
  match s.phase with
  | .inside _ f => match f.mode with | .done _ => f.left = [] | _ => True
  | _ => True

theorem aligned_tick (s : Machine) (h : aligned s) : aligned (tickRow s) := by
  rcases s with ⟨phase,r,l,q⟩
  cases phase with
  | ready d => cases r <;> simp [aligned,tickRow]
  | halted d => trivial
  | inside p f =>
    rcases f with ⟨md,x,y⟩
    cases md with
    | forward v => cases y <;> simp [aligned,tickRow,tickBank]
    | rewind b => cases x <;> simp [aligned,tickRow,tickBank]
    | done b => trivial

theorem step_refines (o : Bool) (s : Machine) (h : aligned s) :
    TM2.step code (encode o s) =
      match label s.phase with
      | none => none
      | some _ => some (encode o (tickRow s)) := by
  rcases s with ⟨phase,r,l,q⟩
  cases phase with
  | ready d =>
    cases r <;> simp [encode,label,rowReg,code,tickRow,popInto,putBack,cellBit]
    all_goals funext k; cases k <;> rfl
  | halted d => rfl
  | inside p f =>
    rcases f with ⟨md,x,y⟩
    cases md with
    | forward v =>
      cases y with
      | nil => simp [encode,label,rowReg,code,tickRow,tickBank,popInto]
      | cons c cs =>
        cases c
        simp [encode,label,rowReg,code,tickRow,tickBank,popInto,pack,forwardCell,
          updateFlags,activeCell]
        all_goals funext k; cases k <;> rfl
    | rewind b =>
      cases x <;> simp [encode,label,rowReg,code,tickRow,tickBank,popInto,putBack,clearGoto]
      all_goals funext k; cases k <;> rfl
    | done b =>
      have hx : x = [] := h
      subst x
      simp [encode,label,rowReg,code,tickRow]
      all_goals funext k; cases k <;> rfl

def runs : ℕ → Cfg → Option Cfg
  | 0, s => some s
  | i+1, s => (TM2.step code s).bind (runs i)

theorem halted_iff (s : Machine) : label s.phase = none ↔ halted s = true := by
  rcases s with ⟨phase,r,l,q⟩
  cases phase with
  | ready d => simp [label,halted]
  | halted d => simp [label,halted]
  | inside p f => cases hm : f.mode <;> simp [label,halted,hm]

theorem runs_refines (o : Bool) (s : Machine) (i : ℕ)
    (ha : aligned s) (hl : ∀ j < i, halted (ticksRow j s) = false) :
    runs i (encode o s) = some (encode o (ticksRow i s)) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    have hf := hl 0 (Nat.zero_lt_succ _)
    have hn : label s.phase ≠ none := by
      intro he
      have ht := (halted_iff s).mp he
      simp [ticksRow, ht] at hf
    have ht : ∀ j < i, halted (ticksRow j (tickRow s)) = false := by
      intro j hj
      exact hl (j+1) (Nat.succ_lt_succ hj)
    cases he : label s.phase with
    | none => exact False.elim (hn he)
    | some pc =>
      simp [runs,step_refines o s ha,he,ticksRow,ih _ (aligned_tick s ha) ht]

theorem native_row (s : Ready) (msb : List Bool) (w : ℕ) (o : Bool)
    (hz : rem s = 0) (hp : 0 < divisor s)
    (hw : s.tape.length = w+1) (hd : divisor s < 2^w) :
    let t := msb.length*(2*s.tape.length+4)+1
    let input : Machine := ⟨.ready s,msb,[],[]⟩
    let r := row s msb.reverse
    let output : Machine := ⟨.halted r.ready,[],msb.reverse,r.quotientBits⟩
    runs t (encode o input) = some (encode o output) ∧
      (encode o output).l = none ∧
      (∀ i < t, ∃ c, runs i (encode o input) = some c ∧ c.l ≠ none) := by
  dsimp only
  have hl := fun j hj => NoPECoefficientDivisionCursor.row_first_halt s msb w j hz hp hw hd hj
  have he := (NoPECoefficientDivisionCursor.row_endpoint s msb w hz hp hw hd).1
  refine ⟨?_,rfl,?_⟩
  · rw [runs_refines o ⟨.ready s,msb,[],[]⟩ _ (by trivial) hl,he]
  · intro i hi
    refine ⟨_,runs_refines o ⟨.ready s,msb,[],[]⟩ _ (by trivial) (fun j hj => hl j (Nat.lt_trans hj hi)),?_⟩
    intro hh
    have hh' := (halted_iff _).mp hh
    rw [hl i hi] at hh'
    contradiction

/-- Mathlib TM2 stops with the exact quotient and remainder of the
prepared unsigned record. The quotient's LSB is on top of port qr. -/
theorem native_divmod (s : Ready) (msb : List Bool) (w : ℕ) (o : Bool)
    (hz : rem s = 0) (hp : 0 < divisor s)
    (hw : s.tape.length = w+1) (hd : divisor s < 2^w) :
    let t := msb.length*(2*s.tape.length+4)+1
    let n := NoPECoefficientDivisionWriteback.num msb.reverse
    ∃ (d : Ready) (q : List Bool) (last : Cfg),
      runs t (encode o ⟨.ready s,msb,[],[]⟩) = some last ∧
      last.l = none ∧ last.var.polarity = d.polarity ∧ last.var.opposite = o ∧
      last.stk .rr = d.tape.map pack ∧ last.stk .rl = [] ∧
      last.stk .qr = q.map Sym.digit ∧ last.stk .ql = [] ∧
      last.stk .il = msb.reverse.map Sym.digit ∧ last.stk .ir = [] ∧
      NoPECoefficientDivisionWriteback.num q = n / divisor s ∧
      rem d = n % divisor s ∧ divisor d = divisor s := by
  dsimp only
  let r := row s msb.reverse
  have hdv := NoPECoefficientDivisionBank.row_divmod s msb.reverse w hz hp hw hd
  have hr := NoPECoefficientDivisionBank.row_refines s msb.reverse w hz hp hw hd
  refine ⟨r.ready,r.quotientBits,encode o ⟨.halted r.ready,[],msb.reverse,r.quotientBits⟩,
    (native_row s msb w o hz hp hw hd).1,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · exact hdv.1
  · exact hdv.2
  · exact hr.2.1

def primitiveBound : Stmt → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => 1+primitiveBound q
  | .branch _ a b => 1+max (primitiveBound a) (primitiveBound b)
  | .goto _ | .halt => 1

theorem bounded_code (pc : PC) : primitiveBound (code pc) ≤ 5 := by
  cases pc <;> decide

private def three (polarity : Bool) : Ready :=
  ⟨polarity,[⟨false,true,false⟩,⟨false,true,false⟩,⟨false,false,false⟩]⟩

private def sample (p o : Bool) (xs q : List Bool) : Bool :=
  let t := xs.length*10+1
  match runs t (encode o ⟨.ready (three p),xs,[],[]⟩) with
  | none => false
  | some c => c.l.isNone && c.var.opposite == o &&
    c.stk .qr == q.map Sym.digit && c.stk .il == xs.reverse.map Sym.digit &&
    (c.stk .rl).isEmpty && (c.stk .ir).isEmpty && (c.stk .ql).isEmpty

#guard sample false false [true,true,false,true] [false,false,true,false]
#guard sample true true [true,true,false,true] [false,false,true,false]
#guard sample true false [false,false] [false,false]
#guard sample false true [] []
#guard ((runs 40 (encode false ⟨.ready (three true),[true,true,false,true],[],[]⟩)).map
  (fun c => c.l.isSome)) == some true
#guard (runs 42 (encode false ⟨.ready (three true),[true,true,false,true],[],[]⟩)).isNone

end Coconut.NoPECoefficientDivisionTM2Cursor
