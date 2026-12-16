import Coconut.NoPECoefficientMultiplyCarry

/-! Scan an immutable most-significant-first factor into the opposite
orientation, then restore the live source. The other two ports are
not scratch. No list function drives the table. -/
namespace Coconut.NoPECoefficientFactorCopy
open Turing
open NoPECoefficientMultiplyCarry (A Port Reg ports)
open NoPECoefficientDivisionWriteback (num)

set_option backward.isDefEq.respectTransparency.types false in
inductive PC where | scan | restore
deriving DecidableEq, Fintype

abbrev State := TM2.Cfg A PC Reg
abbrev Instr := TM2.Stmt A PC Reg

def reg : Reg := ⟨false,false,none,none⟩
def saveBit (v : Reg) (b : Option Bool) : Reg := {v with x := b}
def digit (v : Reg) : Bool := v.x.getD false

def table : PC → Instr
  | .scan =>
    .pop .out saveBit
      (.branch (fun v => v.x.isSome)
        (.push .x digit (.push .y digit (.load (fun _ => reg) (.goto (fun _ => .scan)))))
        (.goto (fun _ => .restore)))
  | .restore =>
    .pop .x saveBit
      (.branch (fun v => v.x.isSome)
        (.push .out digit (.load (fun _ => reg) (.goto (fun _ => .restore))))
        .halt)

def atPC (p : Option PC) (x y a src b : List Bool) : State :=
  ⟨p,reg,ports x y a src b⟩

def run : ℕ → State → Option State
  | 0,s => some s
  | k+1,s => (TM2.step table s).bind (run k)

theorem run_add (m n : ℕ) (s : State) :
    run (m+n) s = (run m s).bind (run n) := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add,run,run]
    cases TM2.step table s <;> simp [ih]

theorem scan_cons (x y a src b : List Bool) (c : Bool) :
    TM2.step table (atPC (some .scan) x y a (c::src) b) =
      some (atPC (some .scan) (c::x) (c::y) a src b) := by
  simp [atPC, table, saveBit, digit, reg, TM2.stepAux, ports]
  funext p
  cases p <;> rfl

theorem scan_nil (x y a b : List Bool) :
    TM2.step table (atPC (some .scan) x y a [] b) =
      some (atPC (some .restore) x y a [] b) := by
  simp [atPC, table, saveBit, reg, TM2.stepAux, ports]

theorem restore_cons (x y a src b : List Bool) (c : Bool) :
    TM2.step table (atPC (some .restore) (c::x) y a src b) =
      some (atPC (some .restore) x y a (c::src) b) := by
  simp [atPC, table, saveBit, digit, reg, TM2.stepAux, ports]
  funext p
  cases p <;> rfl

theorem restore_nil (y a src b : List Bool) :
    TM2.step table (atPC (some .restore) [] y a src b) =
      some (atPC none [] y a src b) := by
  simp [atPC, table, saveBit, reg, TM2.stepAux, ports]

theorem scan_prefix (p q x y a b : List Bool) :
    run p.length (atPC (some .scan) x y a (p++q) b) =
      some (atPC (some .scan) (p.reverse++x) (p.reverse++y) a q b) := by
  induction p generalizing x y with
  | nil => simp [run]
  | cons c p ih =>
    simpa [run,scan_cons,List.reverse_cons,List.append_assoc] using ih (c::x) (c::y)

theorem restore_prefix (p q y a src b : List Bool) :
    run p.length (atPC (some .restore) (p++q) y a src b) =
      some (atPC (some .restore) q y a (p.reverse++src) b) := by
  induction p generalizing src with
  | nil => simp [run]
  | cons c p ih =>
    simpa [run,restore_cons,List.reverse_cons,List.append_assoc] using ih (c::src)

def start (src a b : List Bool) : State := atPC (some .scan) [] [] a src b
def finish (src a b : List Bool) : State := atPC none [] src.reverse a src b
def clock (src : List Bool) : ℕ := 2*src.length+2

theorem midpoint (src a b : List Bool) :
    run (src.length+1) (start src a b) =
      some (atPC (some .restore) src.reverse src.reverse a [] b) := by
  have h := scan_prefix src [] [] [] a b
  simp only [List.append_nil] at h
  rw [run_add]
  change (run src.length (atPC (some .scan) [] [] a src b)).bind _ = _
  rw [h,Option.bind_some,run,scan_nil,Option.bind_some,run]

theorem reaches (src a b : List Bool) :
    run (clock src) (start src a b) = some (finish src a b) := by
  have h := restore_prefix src.reverse [] src.reverse a [] b
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h
  rw [show clock src=(src.length+1)+src.length+1 by unfold clock; omega,
    run_add,run_add,midpoint,Option.bind_some,h,Option.bind_some,run,restore_nil,
    Option.bind_some,run]
  rfl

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

theorem first_halt (src a b : List Bool) :
    run (clock src) (start src a b) = some (finish src a b) ∧
    (finish src a b).l = none ∧
    (∀ i<clock src, ∃ s, run i (start src a b)=some s ∧ s.l≠none) :=
  ⟨reaches src a b,rfl,live_before _ _ _ (reaches src a b)⟩

def footprint (s : State) : ℕ :=
  (s.stk .x).length+(s.stk .y).length+(s.stk .out).length

theorem prefix_space (src a b : List Bool) (i : ℕ) (hi : i≤clock src) :
    ∃ s, run i (start src a b)=some s ∧
      s.stk .save=a ∧ s.stk .keep=b ∧ footprint s≤2*src.length := by
  by_cases hleft : i≤src.length
  · have h := scan_prefix (src.take i) (src.drop i) [] [] a b
    rw [List.take_append_drop] at h
    simp only [List.length_take,Nat.min_eq_left hleft,List.append_nil] at h
    refine ⟨_,h,rfl,rfl,?_⟩
    simp [footprint,atPC,ports,hleft]
    omega
  · by_cases hend : i=clock src
    · subst i
      exact ⟨_,reaches src a b,rfl,rfl,by simp [footprint,finish,atPC,ports]; omega⟩
    · let j := i-(src.length+1)
      have hj : j≤src.length := by unfold clock at hi hend; dsimp [j]; omega
      have ij : i=src.length+1+j := by dsimp [j]; omega
      have h := restore_prefix (src.reverse.take j) (src.reverse.drop j) src.reverse a [] b
      rw [List.take_append_drop] at h
      simp only [List.length_take,List.length_reverse,Nat.min_eq_left hj,List.append_nil] at h
      rw [ij,run_add,midpoint,Option.bind_some,h]
      refine ⟨_,rfl,rfl,rfl,?_⟩
      simp [footprint,atPC,ports,hj]
      omega

def primitiveCount : Instr → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => 1+primitiveCount q
  | .branch _ l r => 1+max (primitiveCount l) (primitiveCount r)
  | .goto _ | .halt => 1

theorem bounded_table (p : PC) : primitiveCount (table p)≤6 := by
  cases p <;> decide

theorem product_input (src a b : List Bool) :
    let t := finish src a b
    t.stk .out=src ∧ t.stk .y=src.reverse ∧
    num (t.stk .y)=num src.reverse ∧
    t.stk .x=[] ∧ t.stk .save=a ∧ t.stk .keep=b := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def check (src a b : List Bool) : Bool :=
  let k := clock src
  let u := start src a b
  match run k u,run (k-1) u,run (k+1) u with
  | some s,some t,none =>
    s.l.isNone && t.l.isSome && decide (s.stk .out=src) &&
    decide (s.stk .y=src.reverse) && decide (s.stk .save=a) &&
    decide (s.stk .keep=b) && (s.stk .x).isEmpty
  | _,_,_ => false

#guard check [] [true,false] [false,true,true]
#guard check [false] [true] []
#guard check [false,false,true,false,true] [false] [true,true]
#guard check [true,true,false,true] [false,true] [false,false,true]

end Coconut.NoPECoefficientFactorCopy
