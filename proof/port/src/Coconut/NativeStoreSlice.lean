import Coconut.NativeParallelStore
import Batteries.Data.Fin.Lemmas

set_option backward.isDefEq.respectTransparency false

/-!
# Finite stack lookahead and suffix extraction (D.1, D.3, F.3)

Original proofs by the Coconut project's second mathematical lead
(第二数学负责人), reviewed by the mathematical lead (…7bed).
Package twelve, manifest SHA-256
d698cac6c9d60bedec37c284a42cd69c58d6e5d930f373385dde5d74717a4c56.
Integrated by Codex …1139 against NativeParallelStore at b03629ca.
The nine sources below follow the manifest order, with their local imports
replaced by the single project import above.

Each instruction executes three groups from the same table. A suffix
operation uses r + 1 instructions, including the final write and scratch
clear. Its return label is first selected at the end exactly when it lies
outside the internal address range.
-/

/- StoreBlock.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


abbrev Heads (m k : ℕ) := Fin k → Option (Fin m)
def eyes (b : Bank m k) : Heads m k := fun i => (b i).head?

structure Block (q m k n : ℕ) where
  pc : Fin n ↪ Fin q
  row : Fin n → Heads m k → RuleX q m k

namespace Block
variable {n r H : ℕ} (B : Block q m k n)

def Installed (P : Table q m k) := ∀ i h, P.code (B.pc i) h = some (B.row i h)

def add (P : Table q m k) : Table q m k where
  code a h := match Fin.find? (fun i => decide (B.pc i = a)) with
    | some i => some (B.row i h)
    | none => P.code a h

theorem installed (P : Table q m k) : B.Installed (B.add P) := by
  intro i h
  have eq : Fin.find? (fun j => decide (B.pc j = B.pc i)) = some i := by
    refine Fin.find?_eq_some_iff.mpr ⟨by simp,fun j hj => ?_⟩
    exact decide_eq_false (fun he => (ne_of_lt hj) (B.pc.injective he))
  simp only [add,eq]

theorem outside (P : Table q m k) (a : Fin q) (ha : ∀ i, B.pc i ≠ a) :
    (B.add P).code a = P.code a := by
  funext h
  unfold add
  simp only
  split
  · rename_i i e
    exact (ha i (of_decide_eq_true (Fin.find?_eq_some_iff.mp e).1)).elim
  · rfl

theorem preserves {P : Table q m k} {U : Block q m k r} (old : U.Installed P)
    (dis : ∀ i j, B.pc i ≠ U.pc j) : U.Installed (B.add P) := by
  intro j h
  rw [B.outside P _ (fun i => dis i j),old]

theorem preserves_on {P : Table q m k} {Q : Program q m k} {s : Fin q → Prop}
    (old : On P Q s) (dis : ∀ i, ¬ s (B.pc i)) : On (B.add P) Q s := by
  intro a ha h
  rw [B.outside P a (fun i he => dis i (he.symm ▸ ha)),old a ha]

theorem native {P : Table q m k} (old : B.Installed P)
    (Q : Program q m k) (s : Fin q → Prop) [DecidablePred s]
    (dis : ∀ i, ¬ s (B.pc i)) : B.Installed (install P Q s) := by
  intro i h
  simp only [install,if_neg (dis i),old i h]

theorem short_add {P : Table q m k} (shortP : Short P H)
    (small : ∀ i h j, ((B.row i h).write j).front.length ≤ H) : Short (B.add P) H := by
  intro b j
  unfold edit decode add
  simp only
  cases Fin.find? (fun i => decide (B.pc i = b.1)) with
  | none => exact shortP b j
  | some i => exact small i _ j

theorem execute {P : Table q m k} (h : B.Installed P) (i : Fin n) (b : Bank m k) :
    let u := B.row i (eyes b)
    next P ⟨B.pc i,b⟩ = ⟨u.pc,fun j => (u.write j).read b⟩ ∧
      ¬ halted P.control ⟨B.pc i,b⟩ := by
  rw [apply_next]
  simp only [halted,instruction,Table.control,h i (fun j => (b j).head?),Option.map_some,reduceCtorEq,not_false_eq_true,
    and_true]
  rfl

end Block

end Coconut.ParallelStore

/- StoreWindow.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


/-- A static lookahead of d+1 digits, reusing one reserved stack.
The caller supplies a finite address range and an ordinary final row.
No readable source but the scratch is touched before the final row. -/
structure Window (q m k d : ℕ) where
  addr : Fin (d+2) ↪ Fin q
  src : Fin k
  tmp : Fin k
  diff : src ≠ tmp
  finish : Heads m k → RuleX q m k

namespace Window
variable {d H : ℕ} (W : Window q m k d)

def shift (n : ℕ) (i : Fin k) : Edit m k :=
  if i = W.tmp then ⟨[],.tail (if n=0 then W.src else W.tmp)⟩ else ⟨[],.copy i⟩

def last (h : Heads m k) : RuleX q m k :=
  ⟨(W.finish h).pc,fun i => if i=W.tmp then ⟨[],.empty⟩ else (W.finish h).write i⟩

def block : Block q m k (d+2) where
  pc := W.addr
  row i h := if a : i.val < d+1 then ⟨W.addr ⟨i.val+1,by omega⟩, W.shift i.val⟩
    else W.last h

theorem size {P : Table q m k} (hP : Short P H)
    (small : ∀ h i, ((W.finish h).write i).front.length ≤ H) :
    Short (W.block.add P) H := by
  apply W.block.short_add hP
  intro i h j
  simp only [block,last]
  split <;> simp only [shift] <;> split
  all_goals first | exact Nat.zero_le _ | exact small h j

def tape (b : Bank m k) (n : ℕ) : Bank m k :=
  fun i => if n=0 ∨ i ≠ W.tmp then b i else (b W.src).drop n

@[simp] theorem entry (b : Bank m k) : W.tape b 0 = b := by funext i;simp [tape]
theorem off (b : Bank m k) (n : ℕ) {i : Fin k} (hi : i ≠ W.tmp) :
    W.tape b n i = b i := by simp [tape,hi]
@[simp] theorem at_tmp (b : Bank m k) (n : ℕ) :
    W.tape b (n+1) W.tmp = (b W.src).drop (n+1) := by simp [tape]

theorem advance (b : Bank m k) (n : ℕ) :
    (fun i => (W.shift n i).read (W.tape b n)) = W.tape b (n+1) := by
  funext i
  by_cases h : i=W.tmp
  · subst i
    rw [shift,if_pos rfl,at_tmp,← List.tail_drop]
    cases n with
    | zero => simp [Edit.read,Origin.read]
    | succ n => simp [Edit.read,Origin.read]
  · rw [shift,if_neg h,off W b (n+1) h]
    exact W.off b n h

def result (b : Bank m k) : Config q m k :=
  let v := W.tape b (d+1)
  let u := W.last (eyes v)
  ⟨u.pc, fun i => (u.write i).read v⟩

theorem scratch_empty (b : Bank m k) : (W.result b).stacks W.tmp = [] := by
  simp [result,last,Edit.read,Origin.read]

theorem reads (b : Bank m k) :
    let v := W.tape b (d+1)
    eyes v W.src = (b W.src).head? ∧ eyes v W.tmp = (b W.src)[d+1]? ∧
      v W.tmp = (b W.src).drop (d+1) ∧ (v W.tmp).tail = (b W.src).drop (d+2) := by
  simp only [eyes,off W b (d+1) W.diff,at_tmp,List.head?_drop,List.tail_drop,
    true_and]

theorem writes (b : Bank m k) {i : Fin k} (hi : i ≠ W.tmp) :
    let v := W.tape b (d+1)
    (W.result b).stacks i = ((W.finish (eyes v)).write i).read v := by
  simp only [result,last,if_neg hi]

end Window

end Coconut.ParallelStore

/- StoreWindowTrace.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


namespace Window
variable {d : ℕ} (W : Window q m k d)

def phase (b : Bank m k) (i : ℕ) : Config q m k :=
  if hi : i<d+2 then ⟨W.addr ⟨i,hi⟩,W.tape b i⟩ else W.result b

theorem start (b : Bank m k) : W.phase b 0 = ⟨W.addr 0,b⟩ := by
  simp only [phase,dif_pos (show 0<d+2 by omega),entry]
  rfl

theorem stop (b : Bank m k) : W.phase b (d+2) = W.result b := by simp [phase]

theorem walk {P : Table q m k} (inst : W.block.Installed P) (b : Bank m k) :
    Walk P (W.phase b) (d+2) := by
  intro i hi
  rw [phase,dif_pos hi]
  have s := W.block.execute inst ⟨i,hi⟩ (W.tape b i)
  refine ⟨s.1.trans ?_,s.2⟩
  by_cases h : i<d+1
  · simp only [block,dif_pos h,advance,phase,dif_pos (show i+1<d+2 by omega)]
  · obtain rfl : i=d+1 := by omega
    simp only [block,dif_neg h,stop]
    rfl

theorem path {P : Table q m k} (inst : W.block.Installed P) (b : Bank m k) :
    let x : Config q m k := ⟨W.addr 0,b⟩
    let t := d+2
    Groups.run (steps P t) (pack x 0) = pack (W.result b) 0 ∧
    (W.result b).stacks W.tmp = [] ∧
    ∀ j < 3*t, let z := Groups.run ((steps P t).take j) (pack x 0)
      (∀ i, |z i| ≤ 1) ∧ z (regIndex q m k carrier) = 1 ∧
      (∀ i, i ≠ W.tmp → z (regIndex q m k (data (stack i))) = Stack.encode (b i)) ∧
      ∃ i : Fin (d+2), i.val = j/3 ∧
        z (regIndex q m k (data (control (W.addr i)))) = 1 ∧
        z (regIndex q m k (data completion)) = 0 := by
  have e := physical (W.walk inst b)
  rw [start,stop] at e
  refine ⟨e.1,W.scratch_empty b,?_⟩
  intro j hj
  have f := e.2 j (Nat.le_of_lt hj)
  have hi : j/3 < d+2 := by omega
  rw [phase,dif_pos hi] at f
  dsimp only at f ⊢
  refine ⟨f.1,f.2.1,?_,⟨⟨_,hi⟩,rfl,?_,?_⟩⟩
  · intro i ho
    rw [f.2.2]
    exact congrArg Stack.encode (W.off b _ ho)
  · rw [f.2.2]
    simp [C7R6StackTable.control,values,Machine.oneHot]
  · exact f.2.2 completion

end Window

end Coconut.ParallelStore

/- StoreMarks.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


namespace Marks
variable {d L H : ℕ}

def restrict (pool : Fin (L+2) ↪ Fin q) (le : d ≤ L) : Fin (d+2) ↪ Fin q :=
  (Fin.castLEEmb (Nat.add_le_add_right le 2)).trans pool

theorem inside (pool : Fin (L+2) ↪ Fin q) (le : d ≤ L) (i : Fin (d+2)) :
    ∃ j, restrict pool le i = pool j := ⟨_,rfl⟩

/-- Three ports for source, destination and one scratch. The PC reserve
depends only on an upper bound on the fixed drop count minus one. -/
def shift (m : ℕ) (pool : Fin (L+2) ↪ Fin q) (le : d ≤ L)
    (p : Fin 3 ↪ Fin k) (ret : Fin q) : Window q m k d where
  addr := restrict pool le
  src := p 0
  tmp := p 2
  diff := p.injective.ne (by decide)
  finish _ := ⟨ret,fun j => ⟨[],.copy (if j=p 1 then p 2 else j)⟩⟩

theorem width (pool : Fin (L+2) ↪ Fin q) (le : d ≤ L)
    (p : Fin 3 ↪ Fin k) (ret : Fin q) {P : Table q m k} (h : Short P H) :
    Short ((shift m pool le p ret).block.add P) H :=
  (shift m pool le p ret).size h (fun _ _ => Nat.zero_le _)

theorem exact_shift (pool : Fin (L+2) ↪ Fin q) (le : d ≤ L)
    (p : Fin 3 ↪ Fin k) (ret : Fin q) (b : Bank m k) :
    let y := (shift m pool le p ret).result b
    y.pc = ret ∧ y.stacks (p 0) = b (p 0) ∧
      y.stacks (p 1) = (b (p 0)).drop (d+1) ∧ y.stacks (p 2) = [] ∧
      ∀ j, j ≠ p 1 → j ≠ p 2 → y.stacks j = b j := by
  have ab : p 0 ≠ p 1 := p.injective.ne (by decide)
  have ac : p 0 ≠ p 2 := p.injective.ne (by decide)
  have bc : p 1 ≠ p 2 := p.injective.ne (by decide)
  let W := shift m pool le p ret
  have bypass (j) (h : j ≠ p 1) (z : j ≠ p 2) : (W.result b).stacks j = b j := by
    rw [W.writes b z]
    simp only [W,shift,Edit.read,Origin.read,if_neg h,List.nil_append]
    exact W.off b _ z
  refine ⟨rfl,bypass _ ab ac,?_,W.scratch_empty b,bypass⟩
  rw [W.writes b bc]
  simp only [W,shift,Edit.read,Origin.read,List.nil_append]
  exact W.at_tmp b d

theorem raw_single (W : Window q m k 0) (b : Bank m k) (trueBit : Fin m) :
    let h := eyes (W.tape b 1)
    (h W.src = some trueBit ∧ h W.tmp = none) ↔ b W.src = [trueBit] := by
  obtain ⟨a,c,_⟩ := W.reads b
  dsimp only
  rw [a,c]
  cases b W.src with
  | nil => simp
  | cons x xs => cases xs <;> simp

end Marks

end Coconut.ParallelStore

/- StoreReturn.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


namespace NodeReturn
variable {H : ℕ} (pc : Fin 2 ↪ Fin q) (p : Fin 4 ↪ Fin k) (ret : Fin q)

/-- Ports 0,1,2,3 respectively hold x, marks, nodeStack and scratch.
Preserve x including all high zeroes and append the frame marker 3. -/
def node : Window q 4 k 0 where
  addr := pc
  src := p 0
  tmp := p 3
  diff := p.injective.ne (by decide)
  finish _ := ⟨ret,fun j =>
    if j=p 1 then ⟨[],.tail (p 3)⟩
    else if j=p 2 then ⟨[3],.copy j⟩
    else ⟨[],.copy j⟩⟩

theorem price {P : Table q 4 k} (h : Short P H) (pos : 1 ≤ H) :
    Short ((node pc p ret).block.add P) H := by
  apply (node pc p ret).size h
  intro u j
  simp only [node]
  split
  · exact Nat.zero_le _
  split
  · exact pos
  · exact Nat.zero_le _

theorem exact_return (b : Bank 4 k) :
    let y := (node pc p ret).result b
    y.pc = ret ∧ y.stacks (p 0) = b (p 0) ∧
      y.stacks (p 1) = (b (p 0)).tail.tail ∧
      y.stacks (p 2) = 3 :: b (p 2) ∧ y.stacks (p 3) = [] ∧
      ∀ j, j ≠ p 1 → j ≠ p 2 → j ≠ p 3 → y.stacks j = b j := by
  let W := node pc p ret
  have bypass (i) (h : i ≠ p 1) (g : i ≠ p 2) (z : i ≠ p 3) :
      (W.result b).stacks i = b i := by
    rw [W.writes b z]
    simp only [W,node,if_neg h,if_neg g,Edit.read,Origin.read,List.nil_append]
    exact W.off b _ z
  refine ⟨rfl,bypass _ (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)),?_,?_,W.scratch_empty b,bypass⟩
  · have z : p 1 ≠ p 3 := p.injective.ne (by decide)
    rw [W.writes b z]
    simp only [W,node,Edit.read,Origin.read]
    exact congrArg List.tail ((W.at_tmp b 0).trans (by simp [W,node]))
  · have z : p 2 ≠ p 3 := p.injective.ne (by decide)
    have h : p 2 ≠ p 1 := p.injective.ne (by decide)
    rw [W.writes b z]
    simp only [W,node,if_neg h,Edit.read,Origin.read]

    exact congrArg (List.cons 3) (W.off b _ z)

end NodeReturn

end Coconut.ParallelStore

/- StorePair.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


namespace Collect
def bit (v : Bool) : Fin 4 := if v then 1 else 0
def digit (w : Bool × Bool) : Fin 4 :=
  if w.2 then (if w.1 then 3 else 2) else bit w.1
def get (v : Option (Fin 4)) := decide (v = some 1)
theorem digit_inj : Function.Injective digit := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction
theorem digit_val (w : Bool × Bool) :
    (digit w).val = w.1.toNat + 2*w.2.toNat := by
  rcases w with ⟨a,b⟩
  cases a <;> cases b <;> rfl
@[simp] theorem gets (b : Bool) : get (some (bit b)) = b := by cases b <;> rfl

def item (a b : Option (Fin 4)) : List (Fin 4) :=
  match a with
  | none => []
  | some l => [digit (get (some l),get b)]

def put (w : List Bool) (s : List (Bool × Bool)) : List (Bool × Bool) :=
  match w with
  | l::h::_ => (l,h)::s
  | [l] => (l,false)::s
  | [] => s

theorem prepend (w : List Bool) (s : List (Bool × Bool)) :
    item (w.map bit).head? (w.map bit)[1]? ++ s.map digit = (put w s).map digit := by
  cases w with
  | nil => rfl
  | cons l w =>
    cases w with
    | nil => cases l <;> rfl
    | cons h w => simp [item,put]

variable {H : ℕ} (pc : Fin 2 ↪ Fin q) (p : Fin 3 ↪ Fin k) (ret : Fin q)

/-- In the empty case the source and scratch become the empty root and
remainder registers. An odd last bit receives a zero high bit. -/
def pair : Window q 4 k 0 where
  addr := pc
  src := p 0
  tmp := p 2
  diff := p.injective.ne (by decide)
  finish h := ⟨if h (p 0)=none then ret else pc 0,fun i =>
    if i=p 0 then ⟨[],.tail (p 2)⟩
    else if i=p 1 then ⟨item (h (p 0)) (h (p 2)),.copy i⟩
    else ⟨[],.copy i⟩⟩

theorem price {P : Table q 4 k} (h : Short P H) (pos : 1 ≤ H) :
    Short ((pair pc p ret).block.add P) H := by
  apply (pair pc p ret).size h
  intro u j
  simp only [pair]
  split
  · exact Nat.zero_le _
  split
  · cases u (p 0)
    · exact Nat.zero_le _
    · exact pos
  · exact Nat.zero_le _

theorem exact_pair (b : Bank 4 k) (w : List Bool) (s : List (Bool × Bool))
    (src : b (p 0) = w.map bit) (acc : b (p 1) = s.map digit) :
    let y := (pair pc p ret).result b
    y.pc = (if w=[] then ret else pc 0) ∧
      y.stacks (p 0) = (w.drop 2).map bit ∧
      y.stacks (p 1) = (put w s).map digit ∧ y.stacks (p 2) = [] ∧
      ∀ j, j ≠ p 0 → j ≠ p 1 → j ≠ p 2 → y.stacks j = b j := by
  let W := pair pc p ret
  let v := W.tape b 1
  have a : eyes v (p 0) = (w.map bit).head? :=
    (W.reads b).1.trans (congrArg List.head? src)
  have c : eyes v (p 2) = (w.map bit)[1]? :=
    (W.reads b).2.1.trans (congrArg (fun t => t[1]?) src)
  have ab : p 1 ≠ p 0 := p.injective.ne (by decide)
  have ac : p 0 ≠ p 2 := p.injective.ne (by decide)
  have bc : p 1 ≠ p 2 := p.injective.ne (by decide)
  refine ⟨?_,?_,?_,W.scratch_empty b,?_⟩
  · change (if eyes v (p 0)=none then ret else pc 0) = _
    rw [a]
    cases w <;> simp
  · rw [W.writes b ac]
    change (if p 0=p 0 then (⟨[],.tail (p 2)⟩ : Edit 4 k) else _).read v = _
    rw [if_pos rfl]
    change (v (p 2)).tail = _
    exact (W.reads b).2.2.2.trans (by simp [W,pair,src])
  · rw [W.writes b bc]
    simp only [W,pair,if_neg ab,Edit.read,Origin.read]
    change item (eyes v (p 0)) (eyes v (p 2)) ++ v (p 1) = _
    have e : v (p 1) = s.map digit := (W.off b _ bc).trans acc
    rw [a,c,e,prepend]
  · intro j h g z
    rw [W.writes b z]
    simp only [W,pair,if_neg h,if_neg g,Edit.read,Origin.read,List.nil_append]
    exact W.off b _ z

end Collect

end Coconut.ParallelStore

/- StoreDrop.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


/-- Drop on an arbitrary bank, permitting the source to be overwritten.
The only reservation is a distinct temporary port, cleared on return. -/
structure Slice (q k : ℕ) where
  src : Fin k
  dst : Fin k
  tmp : Fin k
  a : src ≠ tmp
  b : dst ≠ tmp
  ret : Fin q

namespace Slice
variable {r H : ℕ} (S : Slice q k)

def row (m : ℕ) (fromPort : Fin k) : RuleX q m k :=
  ⟨S.ret, fun i => if i=S.tmp then ⟨[],.empty⟩
    else ⟨[],.copy (if i=S.dst then fromPort else i)⟩⟩

def window (m : ℕ) (A : Fin (r+2) ↪ Fin q) : Window q m k r :=
  ⟨A,S.src,S.tmp,S.a,fun _ => S.row m S.tmp⟩

def code (m : ℕ) : (r : ℕ) → (Fin (r+1) ↪ Fin q) → Block q m k (r+1)
  | 0,A => ⟨A,fun _ _ => S.row m S.src⟩
  | r+1,A => (S.window (r:=r) m A).block

def out (b : Bank m k) (r : ℕ) : Bank m k :=
  fun i => if i=S.tmp then [] else if i=S.dst then (b S.src).drop r else b i

theorem details (b : Bank m k) (r : ℕ) :
    S.out b r S.tmp = [] ∧ S.out b r S.dst = (b S.src).drop r ∧
      (∀ i, i ≠ S.tmp → i ≠ S.dst → S.out b r i = b i) ∧
      (S.src = S.dst → S.out b r S.src = (b S.src).drop r) := by
  refine ⟨by simp [out],by simp [out,S.b],?_,?_⟩
  · intro i h g; simp [out,h,g]
  · intro e; simp [out,e,S.b]

theorem fee (A : Fin (r+1) ↪ Fin q) {P : Table q m k} (h : Short P H) :
    Short ((S.code m r A).add P) H := by
  have small (u i : Fin k) : ((S.row m u).write i).front.length ≤ H := by
    simp only [row]
    split <;> exact Nat.zero_le _
  cases r with
  | zero => exact (S.code m 0 A).short_add h (fun _ _ i => small S.src i)
  | succ r => exact (S.window m A).size h (fun _ i => small S.tmp i)

theorem window_out (A : Fin (r+2) ↪ Fin q) (b : Bank m k) :
    (S.window m A).result b = ⟨S.ret,S.out b (r+1)⟩ := by
  let W := S.window m A
  suffices e : (W.result b).stacks = S.out b (r+1) by
    exact congrArg (fun f => Config.mk S.ret f) e
  funext i
  by_cases hi : i = S.tmp
  · subst i
    exact (W.scratch_empty b).trans (S.details b _).1.symm
  rw [W.writes b hi]
  simp only [W,window,row,if_neg hi,Edit.read,Origin.read,List.nil_append,out]
  by_cases g : i = S.dst
  · rw [if_pos g,if_pos g];exact W.at_tmp b r
  · rw [if_neg g,if_neg g];exact W.off b _ hi

theorem zero_out (b : Bank m k) :
    (fun i => ((S.row m S.src).write i).read b) = S.out b 0 := by
  funext i
  by_cases hi : i=S.tmp
  · simp [out,row,hi,Edit.read,Origin.read]
  by_cases g : i=S.dst
  · simp only [row,out,if_neg hi,if_pos g,Edit.read,Origin.read,List.nil_append,List.drop_zero]
  · simp only [row,out,if_neg hi,if_neg g,Edit.read,Origin.read,List.nil_append]

end Slice

end Coconut.ParallelStore

/- StoreDropTrace.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


namespace Slice
variable {r : ℕ} (S : Slice q k)
theorem trace (A : Fin (r+1) ↪ Fin q) {P : Table q m k}
    (inst : (S.code m r A).Installed P) (b : Bank m k) :
    ∃ x, Walk P x (r+1) ∧ x 0 = ⟨A 0,b⟩ ∧ x (r+1) = ⟨S.ret,S.out b r⟩ ∧
      ∀ i (h : i<r+1), (x i).pc = A ⟨i,h⟩ ∧ ∀ j, j ≠ S.tmp → (x i).stacks j = b j := by
  cases r with
  | zero =>
    let x : ℕ → Config q m k := fun i => if i=0 then ⟨A 0,b⟩ else ⟨S.ret,S.out b 0⟩
    refine ⟨x,?_,rfl,rfl,?_⟩
    · intro i hi
      obtain rfl : i=0 := by omega
      have step := (S.code m 0 A).execute inst 0 b
      exact ⟨step.1.trans (congrArg (Config.mk S.ret) (S.zero_out b)),step.2⟩
    · intro i hi
      obtain rfl : i=0 := by omega
      exact ⟨rfl,fun _ _ => rfl⟩
  | succ r =>
    let W := S.window m A
    refine ⟨W.phase b,W.walk inst b,W.start b,(W.stop b).trans (S.window_out A b),?_⟩
    intro i hi
    rw [Window.phase,dif_pos hi]
    exact ⟨rfl,fun _ h => W.off b i h⟩

theorem run (A : Fin (r+1) ↪ Fin q) {P : Table q m k}
    (inst : (S.code m r A).Installed P) (b : Bank m k) :
    let u := steps P (r+1)
    let x : Config q m k := ⟨A 0,b⟩
    u.length = 3*(r+1) ∧
    Groups.run u (pack x 0) = pack ⟨S.ret,S.out b r⟩ 0 ∧
    (∀ j ≤ 3*(r+1), let z := Groups.run (u.take j) (pack x 0)
      (∀ i, |z i| ≤ 1) ∧ z (regIndex q m k carrier) = 1 ∧
      z (regIndex q m k (data completion)) = 0 ∧
      (∀ a, z (regIndex q m k (data (C7R6StackTable.control a))) =
        Machine.oneHot (if h : j/3<r+1 then A ⟨j/3,h⟩ else S.ret) a) ∧
      (j < 3*(r+1) → ∀ i, i ≠ S.tmp →
        z (regIndex q m k (data (stack i))) = Stack.encode (b i))) := by
  obtain ⟨x,w,boot,done,mid⟩ := S.trace A inst b
  have f := physical w
  rw [boot,done] at f
  refine ⟨length _ _,f.1,?_⟩
  intro j hj
  have g := f.2 j hj
  dsimp only at g ⊢
  refine ⟨g.1,g.2.1,g.2.2 completion,?_,?_⟩
  · intro a
    rw [g.2.2]
    change Machine.oneHot (x (j/3)).pc a = _
    split
    · rename_i h
      rw [(mid _ h).1]
    · rw [show j/3 = r+1 by omega,done]
  · intro pre i h
    rw [g.2.2]
    exact congrArg Stack.encode ((mid (j/3) (by omega)).2 i h)

/-- Without this exact separation a designated return PC may already
be active on a strict prefix. The read itself is still correct. -/
theorem earliest (A : Fin (r+1) ↪ Fin q) {P : Table q m k}
    (inst : (S.code m r A).Installed P) (b : Bank m k) :
    let u := steps P (r+1)
    let z := fun j => Groups.run (u.take j) (pack ⟨A 0,b⟩ 0)
      (regIndex q m k (data (C7R6StackTable.control S.ret)))
    z (3*(r+1)) = 1 ∧ ((∀ j < 3*(r+1), z j = 0) ↔ ∀ i, A i ≠ S.ret) := by
  obtain ⟨_,_,g⟩ := S.run A inst b
  dsimp only
  have pc (j) (h : j ≤ 3*(r+1)) := (g j h).2.2.2.1 S.ret
  rw [pc _ le_rfl]
  constructor
  · simp [Machine.oneHot]
  constructor
  · intro pre i e
    have a := pre (3*i.val) (by omega)
    rw [pc _ (by omega),show 3*i.val/3 = i.val by omega,dif_pos i.isLt] at a
    simp [Machine.oneHot,e] at a
  · intro free j pre
    rw [pc _ pre.le,dif_pos (show j/3 < r+1 by omega)]
    exact if_neg (Ne.symm (free _))

end Slice

end Coconut.ParallelStore

/- StoreSingle.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


namespace ProbeBit
variable (pc : Fin 2 ↪ Fin q) (p : Fin 2 ↪ Fin k) (yes no : Fin q)

/-- Equality with [true] is determined by the top and the very next
observation, distinguishing a present zero from no cell. -/
def test : Window q 4 k 0 where
  addr := pc
  src := p 0
  tmp := p 1
  diff := p.injective.ne (by decide)
  finish h := ⟨if h (p 0)=some (Collect.bit true) ∧ h (p 1)=none
    then yes else no,fun j => ⟨[],.copy j⟩⟩

theorem price {P : Table q 4 k} {H : ℕ} (h : Short P H) :
    Short ((test pc p yes no).block.add P) H :=
  (test pc p yes no).size h (fun _ _ => Nat.zero_le _)

theorem exact_single (b : Bank 4 k) (x : List Bool) (src : b (p 0) = x.map Collect.bit) :
    let y := (test pc p yes no).result b
    y.pc = (if decide (x=[true]) then yes else no) ∧ y.stacks (p 1) = [] ∧
      ∀ j, j ≠ p 1 → y.stacks j = b j := by
  let W := test pc p yes no
  refine ⟨?_,W.scratch_empty b,?_⟩
  · let h := eyes (W.tape b 1)
    change (if h W.src=some (Collect.bit true) ∧ h W.tmp=none then yes else no) = _
    have c : b W.src = x.map Collect.bit := src
    have s : x.map Collect.bit = [Collect.bit true] ↔ x = [true] := by
      cases x with
      | nil => simp
      | cons a x => cases a <;> cases x <;> simp [Collect.bit]
    have e : (h W.src=some (Collect.bit true) ∧ h W.tmp=none) ↔ x=[true] :=
      (Marks.raw_single W b _).trans (by rw [c];exact s)
    simp only [e,decide_eq_true_eq]
  · intro j g
    rw [W.writes b g]
    exact W.off b _ g

end ProbeBit

end Coconut.ParallelStore
