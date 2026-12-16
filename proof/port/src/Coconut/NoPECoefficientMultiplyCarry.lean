import Coconut.NoPECoefficientDivisionTM2Writeback

/-! One native carry pass for the F.3 Horner multiplier. Read two
little-endian input stacks, park the multiplicand in opposite order,
and write the sum most-significant bit first. The enable flag is the
current multiplier digit. No supplied length or integer oracle is used. -/
namespace Coconut.NoPECoefficientMultiplyCarry
open Turing
open NoPECoefficientDivisionSweep (bit)
open NoPECoefficientDivisionWriteback (num)

set_option backward.isDefEq.respectTransparency.types false in
inductive Port where | x | y | save | out | keep
deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency.types false in
inductive PC where | scan
deriving DecidableEq, Fintype

structure Reg where
  useY : Bool
  carry : Bool
  x : Option Bool
  y : Option Bool
deriving DecidableEq, Fintype

abbrev A : Port → Type := fun _ => Bool
abbrev Cfg := TM2.Cfg A PC Reg
abbrev Stmt := TM2.Stmt A PC Reg

def digit (x y c : Bool) := xor (xor x y) c
def carry (x y c : Bool) := (x && y) || (x && c) || (y && c)
def lowX (s : Reg) := s.x.getD false
def lowY (s : Reg) := s.useY && s.y.getD false

def pushOut : Stmt := .push .out (fun s => digit (lowX s) (lowY s) s.carry)
  (.load (fun s => ⟨s.useY, carry (lowX s) (lowY s) s.carry,none,none⟩)
    (.goto (fun _ => .scan)))

def code : PC → Stmt
  | .scan => .pop .x (fun s x => {s with x := x})
    (.pop .y (fun s y => {s with y := y})
      (.branch (fun s => s.x.isSome || s.y.isSome)
        (.branch (fun s => s.y.isSome)
          (.push .save (fun s => s.y.getD false) pushOut)
          pushOut)
        (.branch (fun s => s.carry)
          (.push .out (fun _ => true) .halt) .halt)))

def ports (x y parked out keep : List Bool) (k : Port) : List (A k) :=
  match k with
  | .x => x
  | .y => y
  | .save => parked
  | .out => out
  | .keep => keep

def cfg (pc : Option PC) (e c : Bool) (x y parked out keep : List Bool) : Cfg :=
  ⟨pc,⟨e,c,none,none⟩,ports x y parked out keep⟩

theorem popX (x y p q k : List Bool) :
    Function.update (ports x y p q k) .x x.tail = ports x.tail y p q k := by
  funext a; cases a <;> rfl
theorem popY (x y p q k : List Bool) :
    Function.update (ports x y p q k) .y y.tail = ports x y.tail p q k := by
  funext a; cases a <;> rfl
theorem pushSave (x y p q k : List Bool) (b : Bool) :
    Function.update (ports x y p q k) .save (b::p) = ports x y (b::p) q k := by
  funext a; cases a <;> rfl
theorem pushDst (x y p q k : List Bool) (b : Bool) :
    Function.update (ports x y p q k) .out (b::q) = ports x y p (b::q) k := by
  funext a; cases a <;> rfl

def head (l : List Bool) := l.head?.getD false
def parked (y p : List Bool) := match y with | [] => p | b::_ => b::p

theorem column (x y p q k : List Bool) (e c : Bool) (h : x ≠ [] ∨ y ≠ []) :
    TM2.step code (cfg (some .scan) e c x y p q k) =
      some (cfg (some .scan) e (carry (head x) (e && head y) c) x.tail y.tail (parked y p)
        (digit (head x) (e && head y) c :: q) k) := by
  cases x <;> cases y <;>
    simp [cfg,code,TM2.stepAux,ports,head,lowX,lowY,parked,pushOut] at h ⊢
    <;> (funext t; cases t <;> rfl)

def padCarry (c : Bool) : List Bool := if c then [true] else []

theorem finish (p q k : List Bool) (e c : Bool) :
    TM2.step code (cfg (some .scan) e c [] [] p q k) =
      some (cfg none e c [] [] p (padCarry c ++ q) k) := by
  cases c <;> simp [cfg,code,TM2.stepAux,ports,padCarry] <;> (funext t; cases t <;> rfl)

def runs : ℕ → Cfg → Option Cfg
  | 0,s => some s
  | i+1,s => (TM2.step code s).bind (runs i)

theorem runs_add (a b : ℕ) (s : Cfg) :
    runs (a+b) s = (runs a s).bind (runs b) := by
  induction a generalizing s with
  | zero => simp [runs]
  | succ a ih =>
    rw [Nat.succ_add,runs,runs]
    cases TM2.step code s <;> simp [ih]

def bits (e : Bool) : ℕ → List Bool → List Bool → Bool → List Bool
  | 0,_,_,c => padCarry c
  | n+1,x,y,c =>
    digit (head x) (e && head y) c :: bits e n x.tail y.tail (carry (head x) (e && head y) c)

def finalCarry (e : Bool) : ℕ → List Bool → List Bool → Bool → Bool
  | 0,_,_,c => c
  | n+1,x,y,c => finalCarry e n x.tail y.tail (carry (head x) (e && head y) c)

theorem max_tails {n : ℕ} {x y : List Bool} (h : max x.length y.length = n+1) :
    max x.tail.length y.tail.length = n := by
  cases x <;> cases y <;> simp at h ⊢ <;> omega

theorem sweep (e c : Bool) (x y p q k : List Bool) (n : ℕ)
    (h : max x.length y.length = n) :
    runs (n+1) (cfg (some .scan) e c x y p q k) =
      some (cfg none e (finalCarry e n x y c) [] [] (y.reverse ++ p) ((bits e n x y c).reverse ++ q) k) := by
  induction n generalizing x y p q c with
  | zero =>
    have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : y = [] := List.length_eq_zero_iff.mp (by omega)
    subst x y
    cases c <;> simpa [runs,bits,finalCarry,padCarry] using! finish p q k e _
  | succ n ih =>
    have huw : x ≠ [] ∨ y ≠ [] := by
      by_cases hx : x = []
      · right
        intro hy
        simp [hx,hy] at h
      · exact Or.inl hx
    change (TM2.step code (cfg (some .scan) e c x y p q k)).bind (runs (n+1)) = _
    rw [column _ _ _ _ _ _ _ huw,Option.bind_some,ih _ _ _ _ _ (max_tails h)]
    simp only [bits,finalCarry,List.reverse_cons,List.append_assoc,List.singleton_append]
    have hk : y.tail.reverse ++ parked y p = y.reverse ++ p := by
      cases y <;> simp [parked,List.reverse_cons,List.append_assoc]
    rw [hk]

theorem digit_carry (x y c : Bool) :
    bit (digit x y c) + 2 * bit (carry x y c) = bit x + bit y + bit c := by
  cases x <;> cases y <;> cases c <;> decide

theorem num_cons (x : Bool) (l : List Bool) : num (x::l) = bit x + 2*num l := rfl

theorem splitNum (x : List Bool) : num x = bit (head x) + 2*num x.tail := by
  cases x <;> rfl

theorem num_bits (e c : Bool) (n : ℕ) (x y : List Bool)
    (hx : x.length ≤ n) (hy : y.length ≤ n) :
    num (bits e n x y c) = num x + (if e then num y else 0) + bit c := by
  induction n generalizing x y c with
  | zero =>
    have hx' : x = [] := List.length_eq_zero_iff.mp (by omega)
    have hy' : y = [] := List.length_eq_zero_iff.mp (by omega)
    subst x y
    cases c <;> cases e <;> rfl
  | succ n ih =>
    have tx : x.tail.length ≤ n := by cases x <;> simp_all
    have ty : y.tail.length ≤ n := by cases y <;> simp_all
    rw [bits,num_cons,ih _ _ _ tx ty]
    have hd := digit_carry (head x) (e && head y) c
    rw [splitNum x,splitNum y]
    cases e <;> simp [bit] at hd ⊢ <;> omega

theorem length_bits (e c : Bool) (n : ℕ) (x y : List Bool) :
    (bits e n x y c).length ≤ n+1 := by
  induction n generalizing x y c with
  | zero => cases c <;> simp [bits,padCarry]
  | succ n ih =>
    show (bits e n x.tail y.tail _).length+1 ≤ n+1+1
    exact Nat.succ_le_succ (ih _ _ _)

theorem live_of_endpoint (s t : Cfg) (k : ℕ) (ht : runs k s = some t) :
    ∀ i < k, ∃ live, runs i s = some live ∧ live.l ≠ none := by
  intro i hi
  have hk : k = i+((k-i-1)+1) := by omega
  rw [hk,runs_add] at ht
  cases hr : runs i s with
  | none => simp [hr] at ht
  | some live =>
    refine ⟨live,rfl,?_⟩
    rcases live with ⟨pc,v,p⟩
    intro hl
    change pc = none at hl
    subst pc
    simp [hr,runs,TM2.step] at ht

/-- One Horner multiplication row Z ← 2Z + eX, with Z,X starting
as LSB words. A fixed extra leading zero supplies the one-bit shift.
X is preserved in the parked MSB port; restoring it is a separate scan. -/
theorem horner_row (e : Bool) (z x outer : List Bool) :
    let n := max (z.length+1) x.length
    let start := cfg (some .scan) e false (false::z) x [] [] outer
    ∃ (out : Cfg) (q : List Bool), runs (n+1) start = some out ∧ out.l = none ∧
      (∀ i < n+1, ∃ live, runs i start = some live ∧ live.l ≠ none) ∧
      out.stk .out = q.reverse ∧ out.stk .save = x.reverse ∧ out.stk .keep = outer ∧
      num q = 2 * num z + (if e then num x else 0) ∧ q.length ≤ n+1 := by
  dsimp only
  let n := max (z.length+1) x.length
  let q := bits e n (false::z) x false
  have ht := sweep e false (false::z) x [] [] outer n rfl
  simp only [List.append_nil] at ht
  have hn := num_bits e false n (false::z) x (le_max_left _ _) (le_max_right _ _)
  rw [num_cons] at hn
  refine ⟨_,q,ht,rfl,live_of_endpoint _ _ _ ht,rfl,rfl,rfl,?_,length_bits _ _ _ _ _⟩
  simpa [q,bit] using hn

namespace Rewind

set_option backward.isDefEq.respectTransparency.types false in
inductive Phase where | out | y
deriving DecidableEq, Fintype

abbrev Label := Sum PC Phase
abbrev State := TM2.Cfg A Label Reg
abbrev Instr := TM2.Stmt A Label Reg

def pcMap : Option PC → Option Label
  | some p => some (.inl p)
  | none => some (.inr .out)

def enter (v : Cfg) : State := ⟨pcMap v.l,v.var,v.stk⟩

def lift : Stmt → Instr
  | .push k f q => .push k f (lift q)
  | .pop k f q => .pop k f (lift q)
  | .peek k f q => .peek k f (lift q)
  | .load f q => .load f (lift q)
  | .branch f q r => .branch f (lift q) (lift r)
  | .goto f => .goto (Sum.inl ∘ f)
  | .halt => .goto (fun _ => .inr .out)

theorem lift_aux (q : Stmt) (v : Reg) (s : ∀ k, List (A k)) :
    TM2.stepAux (lift q) v s = enter (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | branch f q r ih jh => cases hf : f v <;> simp [lift,ih,jh,hf]
  | push k f q ih | pop k f q ih | peek k f q ih | load f q ih => simp [lift,ih]
  | goto f | halt => rfl

def rewind (src dst : Port) (stay : Phase) (next : Instr) : Instr :=
  .pop src (fun s b => {s with x := b})
    (.branch (fun s => s.x.isSome)
      (.push dst (fun s => s.x.getD false)
        (.load (fun s => {s with x := none}) (.goto (fun _ => .inr stay))))
      next)

def table : Label → Instr
  | .inl p => lift (code p)
  | .inr .out => rewind .out .x .out (.goto (fun _ => .inr .y))
  | .inr .y => rewind .save .y .y .halt

def run : ℕ → State → Option State
  | 0,s => some s
  | i+1,s => (TM2.step table s).bind (run i)

theorem run_add (a b : ℕ) (s : State) :
    run (a+b) s = (run a s).bind (run b) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add,run,run]
    cases TM2.step table s <;> simp [ih]

theorem lift_runs (n : ℕ) (s t : Cfg) (h : runs n s = some t) :
    run n (enter s) = some (enter t) := by
  induction n generalizing s with
  | zero => cases Option.some.inj h; rfl
  | succ n ih =>
    rcases s with ⟨p,v,st⟩
    cases p with
    | none => simp [runs] at h
    | some p =>
      change runs n (TM2.stepAux (code p) v st) = some t at h
      change run n (TM2.stepAux (lift (code p)) v st) = _
      rw [lift_aux]
      exact ih _ h

def state (l : Option Label) (e c : Bool) (x y p q k : List Bool) : State :=
  ⟨l,⟨e,c,none,none⟩,ports x y p q k⟩

theorem step_out (e c : Bool) (x y p q k : List Bool) (b : Bool) :
    TM2.step table (state (some (.inr .out)) e c x y p (b::q) k) =
      some (state (some (.inr .out)) e c (b::x) y p q k) := by
  simp [table,rewind,state,TM2.stepAux,ports]
  funext k
  cases k <;> rfl

theorem step_y (e c : Bool) (x y p q k : List Bool) (b : Bool) :
    TM2.step table (state (some (.inr .y)) e c x y (b::p) q k) =
      some (state (some (.inr .y)) e c x (b::y) p q k) := by
  simp [table,rewind,state,TM2.stepAux,ports]
  funext k
  cases k <;> rfl

theorem empty_out (e c : Bool) (x y p k : List Bool) :
    TM2.step table (state (some (.inr .out)) e c x y p [] k) =
      some (state (some (.inr .y)) e c x y p [] k) := by
  simp [table,rewind,state,TM2.stepAux,ports]

theorem empty_y (e c : Bool) (x y q k : List Bool) :
    TM2.step table (state (some (.inr .y)) e c x y [] q k) =
      some (state none e c x y [] q k) := by
  simp [table,rewind,state,TM2.stepAux,ports]

theorem run_out (e c : Bool) (x y p q k : List Bool) :
    run (q.length+1) (state (some (.inr .out)) e c x y p q k) =
      some (state (some (.inr .y)) e c (q.reverse++x) y p [] k) := by
  induction q generalizing x with
  | nil => simp [run,empty_out]
  | cons d q ih => simpa [run,step_out,List.reverse_cons,List.append_assoc] using ih (d::x)

theorem run_y (e c : Bool) (x y p q k : List Bool) :
    run (p.length+1) (state (some (.inr .y)) e c x y p q k) =
      some (state none e c x (p.reverse++y) [] q k) := by
  induction p generalizing y with
  | nil => simp [run,empty_y]
  | cons d p ih => simpa [run,step_y,List.reverse_cons,List.append_assoc] using ih (d::y)

theorem state_entry (e c : Bool) (x y p q k : List Bool) :
    enter (cfg none e c x y p q k) = state (some (.inr .out)) e c x y p q k := rfl

/-- The same table returns the LSB result, restores the whole multiplicand,
and preserves the outer multiplier tail on a separate always-untouched port. -/
theorem horner_round (e : Bool) (z x outer : List Bool) :
    let n := max (z.length+1) x.length
    let start := enter (cfg (some .scan) e false (false::z) x [] [] outer)
    ∃ q c, run ((n+1)+(q.length+1)+(x.length+1)) start =
      some (state none e c q x [] [] outer) ∧
      num q = 2*num z + (if e then num x else 0) ∧
      (n+1)+(q.length+1)+(x.length+1) ≤ 3*n+4 := by
  dsimp only
  let n := max (z.length+1) x.length
  let q := bits e n (false::z) x false
  let c := finalCarry e n (false::z) x false
  have ht := sweep e false (false::z) x [] [] outer n rfl
  simp only [List.append_nil] at ht
  have hh := lift_runs _ _ _ ht
  rw [state_entry] at hh
  have ho := run_out e c [] [] x.reverse q.reverse outer
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at ho
  have hm := run_y e c q [] x.reverse [] outer
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at hm
  have hn := num_bits e false n (false::z) x (le_max_left _ _) (le_max_right _ _)
  rw [num_cons] at hn
  refine ⟨q,c,?_,by simpa [q,bit] using hn,?_⟩
  · rw [run_add,run_add,hh,Option.bind_some,ho,Option.bind_some,hm]
  · have hq : q.length ≤ n+1 := length_bits _ _ _ _ _
    have hx : x.length ≤ n := le_max_right _ _
    omega

theorem live_before (s t : State) (k : ℕ) (ht : run k s = some t) :
    ∀ i < k, ∃ live, run i s = some live ∧ live.l ≠ none := by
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
theorem bounded_table (p : Label) : primitiveCount (table p) ≤ 8 := by
  cases p with
  | inl p => cases p; decide
  | inr p => cases p <;> decide

def check (e : Bool) (z x rest : List Bool) (expected : ℕ) : Bool :=
  let n := max (z.length+1) x.length
  let q := bits e n (false::z) x false
  let t := (n+1)+(q.length+1)+(x.length+1)
  let s := enter (cfg (some .scan) e false (false::z) x [] [] rest)
  match run t s,run (t-1) s,run (t+1) s with
  | some u,some v,none =>
    u.l.isNone && v.l.isSome &&
    decide (num (u.stk .x) = expected) && decide (u.stk .y = x) &&
    decide (u.stk .keep = rest) && (u.stk .save).isEmpty && (u.stk .out).isEmpty
  | _,_,_ => false

#guard check true [true,true,true] [true] [false,true] 15
#guard check false [] [true,true,true] [true,false] 0
#guard check true [] [false,false,true] [] 4
#guard check true [true,true,true] [false,true] [true] 16
#guard check false [true] [] [] 2
#guard check true [] [] [true] 0

end Rewind

end Coconut.NoPECoefficientMultiplyCarry
