import Coconut.NoPECoefficientDivisionWriteback
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Tactic.DeriveFintype

/-! Native Mathlib TM2 implementation of the F.3 signed postpass.
Each label executes a bounded straight-line statement over four stacks,
the two sides of each working head. An empty stack is the boundary;
there is no list length, host arithmetic or supplied clock in the program. -/
namespace Coconut.NoPECoefficientDivisionTM2Writeback
open NoPECoefficientDivisionSweep (Cell bit)
open NoPECoefficientDivisionBank (Ready bank rem divisor)
open NoPECoefficientDivisionWriteback (Frame Mode start num decode correction endpoint)
open Turing

set_option backward.isDefEq.respectTransparency.types false in
inductive Port where | rl | rr | ql | qr
deriving DecidableEq, Fintype, Repr

inductive Sym where
  | packed (active divisor spare : Bool)
  | digit (b : Bool)
deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency.types false in
inductive PC where | scanR | backR | scanQ | backQ
deriving DecidableEq, Fintype, Repr

structure Reg where
  polarity : Bool
  opposite : Bool
  seen : Bool
  carry : Bool
  cell : Option Sym
deriving DecidableEq, Fintype, Repr

abbrev A : Port → Type := fun _ => Sym
abbrev Cfg := TM2.Cfg A PC Reg
abbrev Stmt := TM2.Stmt A PC Reg

def pack (x : Cell) : Sym := .packed x.active x.divisor x.spare

def interesting (s : Reg) : Bool :=
  match s.cell with
  | some (.packed a _ b) => if s.polarity then b else a
  | _ => false

def inputBit (s : Reg) : Bool :=
  match s.cell with
  | some (.digit b) => b
  | _ => false

def outBit (s : Reg) : Bool := xor (inputBit s) s.carry

def popInto (k : Port) (q : Stmt) : Stmt :=
  .pop k (fun s v => {s with cell := v}) q

def putBack (k : Port) (q : Stmt) : Stmt :=
  .push k (fun s => s.cell.getD (.digit false)) q

def clearGoto (pc : PC) : Stmt :=
  .load (fun s => {s with cell := none}) (.goto (fun _ => pc))

def code : PC → Stmt
  | .scanR => popInto .rr (.branch (fun s => s.cell.isSome)
      (putBack .rl (.load (fun s => {s with seen := s.seen || interesting s})
        (clearGoto .scanR)))
      (.goto (fun _ => .backR)))
  | .backR => popInto .rl (.branch (fun s => s.cell.isSome)
      (putBack .rr (clearGoto .backR))
      (.load (fun s => {s with carry := s.opposite && s.seen, seen := false})
        (.goto (fun _ => .scanQ))))
  | .scanQ => popInto .qr (.branch (fun s => s.cell.isSome)
      (.push .ql (fun s => .digit (outBit s))
        (.load (fun s => {s with carry := inputBit s && s.carry, seen := s.seen || outBit s})
          (clearGoto .scanQ)))
      (.goto (fun _ => .backQ)))
  | .backQ => popInto .ql (.branch (fun s => s.cell.isSome)
      (putBack .qr (clearGoto .backQ))
      (.load (fun s => {s with seen := s.opposite && s.seen}) .halt))

def location : Mode → Option PC
  | .scanR _ => some .scanR
  | .backR _ => some .backR
  | .scanQ .. => some .scanQ
  | .backQ .. => some .backQ
  | .done .. => none

def flags : Mode → Bool × Bool
  | .scanR x | .backR x => (x,false)
  | .scanQ c x | .backQ c x => (x,c)
  | .done x c => (x,c)

def encode (f : Frame) : Cfg :=
  ⟨location f.mode,⟨f.polarity,f.opposite,(flags f.mode).1,(flags f.mode).2,none⟩,
    fun k => match k with
      | .rl => f.rLeft.map pack
      | .rr => f.rRight.map pack
      | .ql => f.qLeft.map Sym.digit
      | .qr => f.qRight.map Sym.digit⟩

/-- One compiled statement matches the exact logical cell move or phase
change. Each native statement contains at most one pop and one push. -/
theorem step_refines (f : Frame) :
    TM2.step code (encode f) =
      match location f.mode with
      | none => none
      | some _ => some (encode (NoPECoefficientDivisionWriteback.tick f)) := by
  rcases f with ⟨mode,p,o,rl,rr,ql,qr⟩
  cases mode with
  | scanR x =>
    cases rr with
    | nil => simp [encode,location,flags,code,popInto,NoPECoefficientDivisionWriteback.tick]
    | cons a as =>
      cases a
      cases p <;> simp [encode,location,flags,code,popInto,putBack,clearGoto,pack,interesting,bank,
        NoPECoefficientDivisionWriteback.tick]
      all_goals funext k; cases k <;> rfl
  | backR x =>
    cases rl <;> simp [encode,location,flags,code,popInto,putBack,clearGoto,
      NoPECoefficientDivisionWriteback.tick]
    all_goals funext k; cases k <;> rfl
  | scanQ c x =>
    cases qr <;> simp [encode,location,flags,code,popInto,clearGoto,inputBit,outBit,
      NoPECoefficientDivisionWriteback.tick]
    all_goals funext k; cases k <;> rfl
  | backQ c x =>
    cases ql <;> simp [encode,location,flags,code,popInto,putBack,clearGoto,
      NoPECoefficientDivisionWriteback.tick]
    all_goals funext k; cases k <;> rfl
  | done n c => rfl

/-- Proof-only potential: no tape length is used by the machine. -/
def remaining (f : Frame) : ℕ :=
  let l := f.rLeft.length
  let r := f.rRight.length
  let k := f.qLeft.length
  let q := f.qRight.length
  match f.mode with
  | .scanR _ => l+2*r+k+2*q+4
  | .backR _ => l+k+2*q+3
  | .scanQ .. => k+2*q+2
  | .backQ .. => k+1
  | .done .. => 0

theorem halted_iff (f : Frame) : (encode f).l = none ↔ remaining f = 0 := by
  cases f with
  | mk m p o rl rr ql qr => cases m <;> simp [encode,location,remaining]

theorem remaining_tick (f : Frame) :
    remaining (NoPECoefficientDivisionWriteback.tick f) = remaining f - 1 := by
  rcases f with ⟨m,p,o,rl,rr,ql,qr⟩
  cases m with
  | scanR x =>
    cases rr <;> simp [remaining,NoPECoefficientDivisionWriteback.tick]
    all_goals omega
  | backR x =>
    cases rl <;> simp [remaining,NoPECoefficientDivisionWriteback.tick]
    all_goals omega
  | scanQ c x =>
    cases qr <;> simp [remaining,NoPECoefficientDivisionWriteback.tick]
    all_goals omega
  | backQ c x => cases ql <;> simp [remaining,NoPECoefficientDivisionWriteback.tick]
  | done n c => rfl

def runs : ℕ → Cfg → Option Cfg
  | 0, s => some s
  | i+1, s => (TM2.step code s).bind (runs i)

theorem runs_refines (f : Frame) (i : ℕ) (hi : i ≤ remaining f) :
    runs i (encode f) = some (encode (NoPECoefficientDivisionWriteback.ticks i f)) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    have hn : (encode f).l ≠ none := by
      intro h
      have hz := (halted_iff f).mp h
      omega
    have hrt := remaining_tick f
    have hc : i ≤ remaining (NoPECoefficientDivisionWriteback.tick f) := by omega
    cases he : location f.mode with
    | none => exact False.elim (hn he)
    | some pc =>
      simp [runs,step_refines,he,NoPECoefficientDivisionWriteback.ticks,ih _ hc]

theorem remaining_ticks (f : Frame) (i : ℕ) :
    remaining (NoPECoefficientDivisionWriteback.ticks i f) = remaining f - i := by
  induction i generalizing f with
  | zero => simp [NoPECoefficientDivisionWriteback.ticks]
  | succ i ih =>
    rw [NoPECoefficientDivisionWriteback.ticks,ih,remaining_tick]
    omega

theorem first_halt (f : Frame) :
    (∃ endCfg, runs (remaining f) (encode f) = some endCfg ∧ endCfg.l = none) ∧
    (∀ i < remaining f, ∃ live, runs i (encode f) = some live ∧ live.l ≠ none) := by
  constructor
  · refine ⟨_,runs_refines f _ (Nat.le_refl _),?_⟩
    apply (halted_iff _).mpr
    rw [remaining_ticks,Nat.sub_self]
  · intro i hi
    refine ⟨_,runs_refines f i (Nat.le_of_lt hi),?_⟩
    intro h
    have h' := (halted_iff _).mp h
    rw [remaining_ticks] at h'
    omega

theorem signed_postpass (d : Ready) (o : Bool) (q : List Bool) :
    let z := correction (o && decide (0 < rem d)) q
    runs (2*d.tape.length+2*q.length+4) (encode (start d o q)) = some
      (encode ⟨.done (o && decide (0 < num z.1)) z.2,d.polarity,o,[],d.tape,[],z.1⟩) := by
  dsimp only
  have h : remaining (start d o q) = 2*d.tape.length+2*q.length+4 := by
    simp [remaining,start]
  rw [runs_refines _ _ (by rw [h]),endpoint]

/-- Straight-line worst-path instruction count (including tests and goto). -/
def primitiveBound : Stmt → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => 1+primitiveBound q
  | .branch _ a b => 1+max (primitiveBound a) (primitiveBound b)
  | .goto _ | .halt => 1

theorem bounded_code (pc : PC) : primitiveBound (code pc) ≤ 6 := by
  cases pc <;> decide

open NoPECoefficientDivisionCursor (Machine ticksRow)
open NoPECoefficientDivisionWriteback (entered signed_from_cursor)

theorem cursor_to_native (s : Ready) (msb : List Bool) (w : ℕ) (a b : ℤ)
    (hz : rem s = 0) (hb : b ≠ 0) (hw : s.tape.length = w+1)
    (hd : divisor s < 2^w) (hbv : divisor s = b.natAbs)
    (hav : num msb.reverse = a.natAbs) :
    let o := decide ((if b < 0 then -a else a) < 0)
    let u := ticksRow (msb.length*(2*s.tape.length+4)+1)
      ⟨.ready s,msb,[],[]⟩
    let t := 2*s.tape.length+2*msb.length+4
    ∃ (d : Ready) (f : Frame) (q : List Bool) (neg : Bool),
      u.phase = .halted d ∧ entered o u = some f ∧
      runs t (encode f) =
        some (encode ⟨.done neg false,d.polarity,o,[],d.tape,[],q⟩) ∧
      (∀ i < t, ∃ live, runs i (encode f) = some live ∧ live.l ≠ none) ∧
      decode neg q = a.fdiv b := by
  dsimp only
  obtain ⟨d,f,q,neg,hu,he,hend,_,hval⟩ := signed_from_cursor s msb w a b hz hb hw hd hbv hav
  let t := 2*s.tape.length+2*msb.length+4
  change NoPECoefficientDivisionWriteback.ticks t f = _ at hend
  have ht : remaining f = t := by
    have hp : 0 < divisor s := hbv ▸ Int.natAbs_pos.mpr hb
    have ha := (NoPECoefficientDivisionCursor.row_endpoint s msb w hz hp hw hd).1
    rw [ha] at hu he
    have he' : f = start d (decide ((if b < 0 then -a else a) < 0))
        (NoPECoefficientDivisionBank.row s msb.reverse).quotientBits := by
      simp only [NoPECoefficientDivisionCursor.Phase.halted.injEq] at hu
      simp only [entered, hu, Option.some.injEq] at he
      exact he.symm
    have hm := (NoPECoefficientDivisionBank.row_refines s msb.reverse w hz hp hw hd).1
    simp only [NoPECoefficientDivisionCursor.Phase.halted.injEq] at hu
    rw [he', ← hu]
    simp [remaining,start,t,hm,NoPECoefficientDivisionWriteback.quotient_length]
  refine ⟨d,f,q,neg,hu,he,?_,?_,hval⟩
  · rw [runs_refines _ _ ht.ge,hend]
  · intro i hi
    exact (first_halt f).2 i (by rwa [ht])

private def sample : Ready :=
  ⟨true,[⟨true,true,true⟩,⟨true,true,false⟩,⟨true,false,false⟩]⟩

private def sampleCheck (d : Ready) (o : Bool) (q : List Bool)
    (expected : List Bool) (neg overflow : Bool) : Bool :=
  let f := start d o q
  match runs (remaining f) (encode f) with
  | none => false
  | some s => s.l.isNone && s.var.seen == neg && s.var.carry == overflow &&
    (s.stk .qr == expected.map Sym.digit) && (s.stk .rr == d.tape.map pack) &&
    (s.stk .ql).isEmpty && (s.stk .rl).isEmpty

#guard sampleCheck sample true [false,false,true,false] [true,false,true,false] true false
#guard sampleCheck sample false [false,false,true,false] [false,false,true,false] false false
#guard sampleCheck ⟨false,[]⟩ true [] [] false false
#guard sampleCheck sample true [true,true] [false,false] false true
#guard (runs 4 (encode (start ⟨false,[]⟩ true []))).isSome
#guard (runs 5 (encode (start ⟨false,[]⟩ true []))).isNone

end Coconut.NoPECoefficientDivisionTM2Writeback
