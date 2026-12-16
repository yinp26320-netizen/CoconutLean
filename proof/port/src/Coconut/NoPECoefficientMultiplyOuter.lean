import Coconut.NoPECoefficientMultiplyCarry

/-! One native unsigned multiplier for F.3. The outer stack contains
MSB-first multiplier digits; multiplicand and accumulator are LSB-first.
It neither trims padding nor installs sign or framed operand adapters. -/
namespace Coconut.NoPECoefficientMultiplyOuter

open Turing
open NoPECoefficientMultiplyCarry
open NoPECoefficientDivisionSweep (bit)
open NoPECoefficientDivisionWriteback (num)

abbrev Label := Option Rewind.Label
abbrev State := TM2.Cfg A Label Reg
abbrev Instr := TM2.Stmt A Label Reg

def lift : Rewind.Instr → Instr
  | .push k f q => .push k f (lift q)
  | .pop k f q => .pop k f (lift q)
  | .peek k f q => .peek k f (lift q)
  | .load f q => .load f (lift q)
  | .branch f q r => .branch f (lift q) (lift r)
  | .goto f => .goto (some ∘ f)
  | .halt => .goto (fun _ => none)

def enter (u : Rewind.State) : State := ⟨some u.l,u.var,u.stk⟩

def dispatch : Instr :=
  .pop .keep (fun _ b => ⟨b.getD false,false,b,none⟩)
    (.branch (fun r => r.x.isSome)
      (.push .x (fun _ => false)
        (.load (fun r => {r with x := none})
          (.goto (fun _ => some (.inl .scan)))))
      .halt)

def table : Label → Instr
  | none => dispatch
  | some i => lift (Rewind.table i)

def run : ℕ → State → Option State
  | 0,u => some u
  | k+1,u => (TM2.step table u).bind (run k)

theorem run_add (m n : ℕ) (u : State) :
    run (m+n) u = (run m u).bind (run n) := by
  induction m generalizing u with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add,run,run]
    cases TM2.step table u <;> simp [ih]

theorem lift_aux (q : Rewind.Instr) (v : Reg) (s : ∀ k, List (A k)) :
    TM2.stepAux (lift q) v s = enter (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | branch f q r ih jh => cases hf : f v <;> simp [lift,ih,jh,hf]
  | push k f q ih | pop k f q ih | peek k f q ih | load f q ih => simp [lift,ih]
  | goto f | halt => rfl

theorem lift_run (k : ℕ) (s t : Rewind.State) (h : Rewind.run k s = some t) :
    run k (enter s) = some (enter t) := by
  induction k generalizing s with
  | zero => cases Option.some.inj h; rfl
  | succ k ih =>
    rcases s with ⟨p,v,st⟩
    cases p with
    | none => simp [Rewind.run] at h
    | some p =>
      change Rewind.run k (TM2.stepAux (Rewind.table p) v st) = some t at h
      change run k (TM2.stepAux (lift (Rewind.table p)) v st) = _
      rw [lift_aux]
      exact ih _ h

def outer (e c : Bool) (z x m : List Bool) : State :=
  enter (Rewind.state none e c z x [] [] m)

def stopped (z x : List Bool) : State :=
  ⟨none,⟨false,false,none,none⟩,ports z x [] [] []⟩

theorem step_digit (e c d : Bool) (z x m : List Bool) :
    TM2.step table (outer e c z x (d::m)) =
      some (enter (Rewind.enter (cfg (some .scan) d false (false::z) x [] [] m))) := by
  simp [outer,enter,Rewind.enter,Rewind.state,Rewind.pcMap,cfg,table,dispatch,TM2.stepAux,ports]
  funext k
  cases k <;> rfl

theorem step_empty (e c : Bool) (z x : List Bool) :
    TM2.step table (outer e c z x []) = some (stopped z x) := by
  simp [outer,enter,Rewind.state,stopped,table,dispatch,TM2.stepAux,ports]

def span (z x : List Bool) := max (z.length+1) x.length
def word (e : Bool) (z x : List Bool) := bits e (span z x) (false::z) x false
def flag (e : Bool) (z x : List Bool) := finalCarry e (span z x) (false::z) x false
def oneClock (e : Bool) (z x : List Bool) := 1+((span z x+1)+((word e z x).length+1)+(x.length+1))

theorem word_length (e : Bool) (z x : List Bool) :
    (word e z x).length ≤ span z x+1 := length_bits _ _ _ _ _

theorem word_value (e : Bool) (z x : List Bool) :
    num (word e z x) = 2*num z + bit e*num x := by
  have h := num_bits e false (span z x) (false::z) x (le_max_left _ _) (le_max_right _ _)
  rw [num_cons] at h
  cases e <;> simpa [word,bit] using h

theorem round (e c d : Bool) (z x m : List Bool) :
    run (oneClock d z x) (outer e c z x (d::m)) =
      some (outer d (flag d z x) (word d z x) x m) := by
  have ht := sweep d false (false::z) x [] [] m (span z x) rfl
  simp only [List.append_nil] at ht
  have hh := Rewind.lift_runs _ _ _ ht
  rw [Rewind.state_entry] at hh
  let q := word d z x
  let f := flag d z x
  have ho := Rewind.run_out d f [] [] x.reverse q.reverse m
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at ho
  have hm := Rewind.run_y d f q [] x.reverse [] m
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at hm
  have all :
      Rewind.run ((span z x+1)+(q.length+1)+(x.length+1))
        (Rewind.enter (cfg (some .scan) d false (false::z) x [] [] m)) =
      some (Rewind.state none d f q x [] [] m) := by
    have hh' : Rewind.run (span z x+1)
        (Rewind.enter (cfg (some .scan) d false (false::z) x [] [] m)) =
        some (Rewind.state (some (.inr .out)) d f [] [] x.reverse q.reverse m) := hh
    rw [Rewind.run_add,Rewind.run_add,hh',Option.bind_some,ho,Option.bind_some,hm]
  unfold oneClock
  rw [Nat.add_comm 1]
  change (TM2.step table (outer e c z x (d::m))).bind
    (run ((span z x+1)+(q.length+1)+(x.length+1))) = _
  rw [step_digit,Option.bind_some]
  exact lift_run _ _ _ all

def finishWord (x : List Bool) : List Bool → List Bool → List Bool
  | [],z => z
  | b::m,z => finishWord x m (word b z x)

def clock (x : List Bool) : List Bool → List Bool → ℕ
  | [],_ => 1
  | b::m,z => oneClock b z x + clock x m (word b z x)

theorem run_all (e c : Bool) (m z x : List Bool) :
    run (clock x m z) (outer e c z x m) = some (stopped (finishWord x m z) x) := by
  induction m generalizing z e c with
  | nil => simp [clock,finishWord,run,step_empty]
  | cons b m ih =>
    rw [clock,run_add,round,Option.bind_some,ih,finishWord]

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

@[simp] theorem num_nil : num [] = 0 := rfl

theorem num_append (m n : List Bool) : num (m++n)=num m+2^m.length*num n := by
  induction m with
  | nil => simp
  | cons b m ih =>
    simp only [List.cons_append,num_cons,ih,List.length_cons,pow_succ]
    ring

theorem finish_value (m z x : List Bool) :
    num (finishWord x m z) = 2^m.length*num z + num m.reverse*num x := by
  induction m generalizing z with
  | nil => simp [finishWord]
  | cons b m ih =>
    simp only [finishWord,ih,word_value,List.reverse_cons,num_append,List.length_reverse,
      num_cons,List.length_cons,pow_succ]
    simp only [num_nil,mul_zero,add_zero]
    ring

theorem word_length_of (b : Bool) (z x : List Bool) (W : ℕ)
    (hz : z.length ≤ W) (hx : x.length ≤ W) :
    (word b z x).length ≤ W+2 := by
  have h := word_length b z x
  unfold span at h
  omega

theorem oneClock_le (b : Bool) (z x : List Bool) (W : ℕ)
    (hz : z.length ≤ W) (hx : x.length ≤ W) :
    oneClock b z x ≤ 3*W+8 := by
  have h := word_length b z x
  unfold oneClock span at *
  omega

theorem finish_length (m z x : List Bool) (W : ℕ)
    (hz : z.length ≤ W) (hx : x.length ≤ W) :
    (finishWord x m z).length ≤ W+2*m.length := by
  induction m generalizing z W with
  | nil => simpa [finishWord] using hz
  | cons b m ih =>
    have h := ih (word b z x) (W+2) (word_length_of b z x W hz hx) (by omega)
    simp only [finishWord,List.length_cons]
    omega

theorem clock_cap (m z x : List Bool) (W : ℕ)
    (hz : z.length ≤ W) (hx : x.length ≤ W) :
    clock x m z ≤ m.length*(3*(W+2*m.length)+8)+1 := by
  induction m generalizing z W with
  | nil => simp [clock]
  | cons b m ih =>
    have h := ih (word b z x) (W+2) (word_length_of b z x W hz hx) (by omega)
    have h₁ := oneClock_le b z x W hz hx
    have he : W+2+2*m.length = W+2*(m.length+1) := by omega
    rw [he] at h
    change oneClock b z x + clock x m (word b z x) ≤
      (m.length+1)*(3*(W+2*(m.length+1))+8)+1
    rw [Nat.add_mul,one_mul]
    omega

def primitiveCount : Instr → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => 1+primitiveCount q
  | .branch _ l r => 1+max (primitiveCount l) (primitiveCount r)
  | .goto _ | .halt => 1

theorem lift_primitive (q : Rewind.Instr) :
    primitiveCount (lift q) = Rewind.primitiveCount q := by
  induction q <;> simp [lift,primitiveCount,Rewind.primitiveCount, *]

theorem bounded_table (p : Label) : primitiveCount (table p) ≤ 8 := by
  cases p with
  | none => decide
  | some p => exact (lift_primitive _).trans_le (Rewind.bounded_table p)

/-- One fixed machine halts first at its physical clock and leaves the
LSB product on x and the original multiplicand on y. The multiplier
is drained, as are both scratch stacks. Padding is allowed. -/
theorem multiply (m x : List Bool) :
    let q := finishWord x m []
    let k := clock x m []
    let s := outer false false [] x m
    run k s = some (stopped q x) ∧
    (∀ i<k, ∃ u, run i s = some u ∧ u.l ≠ none) ∧
    num q = num m.reverse*num x ∧
    q.length ≤ x.length+2*m.length ∧
    k ≤ m.length*(3*(x.length+2*m.length)+8)+1 := by
  dsimp only
  have h := run_all false false m [] x
  refine ⟨h,live_before _ _ _ h,?_,finish_length m [] x x.length (Nat.zero_le _) le_rfl,
    clock_cap m [] x x.length (Nat.zero_le _) le_rfl⟩
  simpa only [num_nil,mul_zero,zero_add] using finish_value m [] x

def check (m x : List Bool) (expected : ℕ) : Bool :=
  let k := clock x m []
  let s := outer false false [] x m
  match run k s,run (k-1) s,run (k+1) s with
  | some u,some v,none =>
    u.l.isNone && v.l.isSome && decide (num (u.stk .x) = expected) &&
    decide (u.stk .y = x) && (u.stk .keep).isEmpty && (u.stk .save).isEmpty && (u.stk .out).isEmpty
  | _,_,_ => false

#guard check [true,false,true,true] [true,true,false,true] 121
#guard check [false,true,false,true] [false,false,true] 20
#guard check [true,true,true,true] [true,true,true,true] 225
#guard check [false,false] [true,true] 0
#guard check [true,false,true] [] 0
#guard check [] [true,true] 0

end Coconut.NoPECoefficientMultiplyOuter
