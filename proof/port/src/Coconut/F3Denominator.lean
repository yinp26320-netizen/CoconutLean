import Coconut.F3PhysicalClock
import Coconut.F3SignedCell

/-! # Denominator passes in the common 185-stack table

Original contribution by the Coconut math-second thread (…47c8).
Theorem 3, F.3 and G.4–5. The input consists of the two actual archives
and the current node. The program counter selects the next action.
The running time is derived from the same successful source walk.
-/

namespace Coconut.F3Denominator
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
variable {D : ℕ}

/-! Two passes through framed nodes. No transition inspects an unbounded word.
The two legs swap their source stacks exactly twice; the current row
is omitted by the locations of the two walks, not by comparing keys. -/

abbrev Cfg (D : ℕ) := Config (q D) 4 k
abbrev B := Bank 4 k
def bits (w : Word) := w.map glyph
def bit (b : Bool) : Tape := if b then [1] else []

inductive Lane where
  | src | other | node | acc | arch | temp | twin | side | sign
  | arg | old | out | col | kind | flags
  deriving DecidableEq

def port : Lane ↪ Fin k where
  toFun
    | .src => 136 | .other => 9 | .node => 110 | .acc => 111 | .arch => 112
    | .temp => 113 | .twin => 114 | .side => 115 | .sign => 116
    | .arg => 90 | .old => 92 | .out => 93 | .col => 102 | .kind => 103 | .flags => 104
  inj' := by intro i j e; cases i <;> cases j <;> first | rfl | contradiction

inductive Tag where
  | look | read | scan | restore | stop | column | erase | back | done
  | diff (s : Bool) | mul (s : Bool)
  deriving DecidableEq

def offset : Tag → ℕ
  | .look => 2^22     | .read => 2^22+1    | .scan => 2^22+2
  | .restore => 2^22+3 | .stop => 2^22+4 | .column => 2^22+5
  | .erase => 2^22+6 | .back => 2^22+7 | .done => 2^22+8
  | .diff s => 10004+s.toNat | .mul s => 10006+s.toNat

theorem limits (t : Tag) :
    (2^22 ≤ offset t ∧ offset t < 2^22+9) ∨ (10004 ≤ offset t ∧ offset t < 10008) := by
  cases t <;> first | decide | (rename_i b; cases b <;> decide)

def pc (D : ℕ) : Tag ↪ Fin (q D) where
  toFun t := ⟨D+offset t,by have := limits t; unfold q; omega⟩
  inj' := by
    intro i j e
    have h : offset i = offset j := Nat.add_left_cancel (congrArg Fin.val e)
    cases i <;> cases j <;> try rfl
    all_goals try contradiction
    all_goals casesm* Bool <;> first | rfl | contradiction

def enter (D : ℕ) := (prod D).pc (ProductBlock.first .ca)
def exit (D : ℕ) (s : Bool) : Fin (q D) :=
  ⟨D+10020+s.toNat,by unfold q; cases s <;> simp⟩

def localPC (D : ℕ) (i : Fin (q D)) :=
  (D+2^22 ≤ i.val ∧ i.val < D+2^22+9) ∨ (D+10004 ≤ i.val ∧ i.val < D+10008)
def internal (D : ℕ) (i : Fin (q D)) :=
  localPC D i ∨ (D+23 ≤ i.val ∧ i.val < D+9964) ∨ (D+2^16 ≤ i.val ∧ i.val < D+2^20)

theorem pc_bound (D : ℕ) (t : Tag) : localPC D (pc D t) := by
  unfold localPC
  have h : (pc D t).val = D+offset t := rfl
  have := limits t
  omega

/-- The unused portion 117..124 and the empty row port 125 are
protected as well as all other callers' stacks. -/
def outer (i : Fin k) :=
  i.val ≠ 9 ∧ i.val ≠ 136 ∧ (i.val < 89 ∨ 97 < i.val) ∧
    (i.val < 102 ∨ 116 < i.val)

theorem off {i : Fin k} (h : outer i) : ∀ l, port l ≠ i := by
  rintro l rfl
  unfold outer at h
  cases l <;> revert h <;> decide

inductive Op where
  | keep | clear | pop | copy (a : Lane) | push (g : Fin 4) | lit (g : Fin 4)

abbrev Ops := Lane → Op
abbrev Local := Lane → Tape
abbrev Heads := Lane → Option (Fin 4)

def act (l : Lane) : Op → Edit 4 k
  | .keep => ⟨[],.copy (port l)⟩
  | .clear => ⟨[],.empty⟩
  | .pop => ⟨[],.tail (port l)⟩
  | .copy j => ⟨[],.copy (port j)⟩
  | .push g => ⟨[g],.copy (port l)⟩
  | .lit g => ⟨[g],.empty⟩

def effect (v : Local) (l : Lane) : Op → Tape
  | .keep => v l
  | .clear => []
  | .pop => (v l).tail
  | .copy j => v j
  | .push g => g :: v l
  | .lit g => [g]

def command (D : ℕ) (h : Heads) : Tag → Fin (q D) × Ops
  | .look =>
    match h .src with
    | some g => (pc D .read,fun | .src => .pop | .arch => .push g | _ => .keep)
    | none => (pc D .back,fun _ => .keep)
  | .read =>
    let g := (h .src).getD 3
    if g.val < 2 then
      (pc D .read,fun | .src => .pop | .arch | .old => .push g | _ => .keep)
    else (pc D .scan,fun | .src => .pop | .arch => .push g | _ => .keep)
  | .scan =>
    match h .node with
    | some g => (pc D .scan,fun | .node => .pop | .temp | .twin => .push g | _ => .keep)
    | none => (pc D .restore,fun _ => .keep)
  | .restore =>
    match h .temp with
    | some g => (pc D .restore,fun | .temp => .pop | .node => .push g | _ => .keep)
    | none => (pc D .stop,fun _ => .keep)
  | .stop => (pc D .column,fun _ => .keep)
  | .column =>
    match h .twin with
    | some g => (pc D .column,fun | .twin => .pop | .col => .push g | _ => .keep)
    | none => (enter D,fun | .kind => .lit 2 | .arg | .flags => .lit 1 | _ => .keep)
  | .diff s =>
    (enter D,fun | .arg => .copy .out | .old => .copy .acc | .acc | .sign | .out => .clear
                 | .kind => .lit 3 | .flags => .lit (glyph (xor (h .sign).isSome s)) | _ => .keep)
  | .mul s =>
    (pc D .erase,fun | .acc => .copy .out | .out => .clear
                     | .sign => if s then .lit 1 else .clear | _ => .keep)
  | .erase =>
    if (h .arg).isSome then (pc D .erase,fun | .arg => .pop | _ => .keep)
    else (pc D .look,fun _ => .keep)
  | .back =>
    match h .arch with
    | some g => (pc D .back,fun | .src => .push g | .arch => .pop | _ => .keep)
    | none => (pc D .done,fun _ => .keep)
  | .done =>
    if (h .side).isSome then
      (exit D (h .sign).isSome,fun | .src => .copy .other | .other => .copy .src
                                   | .sign | .side => .clear | _ => .keep)
    else (pc D .look,fun | .src => .copy .other | .other => .copy .src
                          | .side => .lit 1 | _ => .keep)

def edits (o : Ops) : Fin k → Edit 4 k :=
  Function.extend port (fun l => act l (o l)) (fun i => ⟨[],.copy i⟩)

def rule (D : ℕ) (t : Tag) (h : Fin k → Option (Fin 4)) : RuleX (q D) 4 k :=
  let c := command D (h ∘ port) t
  ⟨c.1,edits c.2⟩

def attach (P : Host D) : Host D where
  code := Function.extend (pc D) (fun t h => some (rule D t h)) P.code

def Installed (P : Host D) := ∀ t h, P.code (pc D t) h = some (rule D t h)

theorem installed (P : Host D) : Installed (attach P) := by
  intro t h
  simp only [attach,(pc D).injective.extend_apply]

theorem outside (P : Host D) {i : Fin (q D)} (h : ¬localPC D i) :
    (attach P).code i = P.code i := by
  have han : ¬∃ t, pc D t = i := by rintro ⟨t,rfl⟩; exact h (pc_bound _ _)
  simp only [attach,Function.extend_apply' _ _ _ han]

theorem small (o : Ops) (i : Fin k) : ((edits o i).front).length ≤ 1 := by
  by_cases e : ∃ l, port l = i
  · obtain ⟨l,rfl⟩ := e
    simp only [edits,port.injective.extend_apply]
    cases o l <;> simp [act]
  simp only [edits,Function.extend_apply' _ _ _ e,List.length_nil,Nat.zero_le]

theorem short {P : Host D} {H : ℕ} (old : Short P H) (pos : 1 ≤ H) :
    Short (attach P) H := by
  intro b i
  by_cases e : ∃ t, pc D t = b.1
  · obtain ⟨t,ht⟩ := e
    simp only [ParallelStore.edit,ParallelStore.decode,← ht,attach,(pc D).injective.extend_apply,rule]
    exact (small _ i).trans pos
  simp only [ParallelStore.edit,ParallelStore.decode,attach,Function.extend_apply' _ _ _ e]
  exact old b i

end
end Coconut.F3Denominator

namespace Coconut.F3Denominator
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
variable {D : ℕ}

def file (b : B) (v : Local) : B := Function.extend port v b

theorem at_port (b : B) (v : Local) (l : Lane) :
    file b v (port l) = v l := port.injective.extend_apply _ _ _

theorem away (b : B) (v : Local) {i : Fin k} (no : ∀ l, port l ≠ i) :
    file b v i = b i := by
  simp only [file,Function.extend_apply' _ _ _ (not_exists.mpr no)]

def pos (b : B) (j : Fin (q D)) (v : Local) : Cfg D := ⟨j,file b v⟩
def heads (v : Local) : Heads := fun l => (v l).head?

theorem update (b : B) (v w : Local) (o : Ops) (eff : ∀ i, effect v i (o i) = w i) :
    (fun i => (edits o i).read (file b v)) = file b w := by
  funext i
  by_cases e : ∃ l, port l = i
  · obtain ⟨l,rfl⟩ := e
    rw [at_port,← eff]
    simp only [edits,port.injective.extend_apply]
    cases o l <;> simp [act,Edit.read,ParallelStore.Origin.read,at_port,effect]
  simp only [edits,Function.extend_apply' _ _ _ e,Edit.read,ParallelStore.Origin.read,
    List.nil_append,away _ _ (not_exists.mp e)]

/-- The index is a number of steps of DenominatorPass.step, not the
number of network groups. The clock includes every native substep. -/
structure Trace (P : Host D) (x y : Cfg D) (n : ℕ) (τ : ℕ → ℕ) : Prop where
  zero : τ 0 = 0
  inc : ∀ i < n, τ i < τ (i+1) ∧ τ (i+1) ≤ τ i+16
  last : (ParallelStore.next P)^[τ n] x = y
  live : ∀ i < τ n, internal D ((ParallelStore.next P)^[i] x).pc ∧
    ¬ halted P.control ((ParallelStore.next P)^[i] x)
  save : ∀ i ≤ τ n, ∀ j, outer j → ((ParallelStore.next P)^[i] x).stacks j = x.stacks j

def Run (P : Host D) (x y : Cfg D) (n : ℕ) := ∃ τ, Trace P x y n τ

variable {P : Host D} {b : B} {x y z : Cfg D} {m n : ℕ} {τ : ℕ → ℕ}

theorem Trace.bounds (g : Trace P x y n τ) (i : ℕ) (hi : i ≤ n) :
    i ≤ τ i ∧ τ i ≤ 16*i := by
  induction i with
  | zero => simp [g.zero]
  | succ i ih => have := ih (by omega); have := g.inc i hi; omega

theorem Run.join (g : Run P x y m) (h : Run P y z n) : Run P x z (m+n) := by
  obtain ⟨a,p⟩ := g
  obtain ⟨c,r⟩ := h
  let t i := if i ≤ m then a i else a m+c (i-m)
  have l {i} (hi : i ≤ m) : t i = a i := if_pos hi
  have u (i) : t (m+i) = a m+c i := by
    cases i with
    | zero => simp [t,r.zero]
    | succ i => simp [t]
  have jump (i) : (ParallelStore.next P)^[a m+i] x = (ParallelStore.next P)^[i] y := by
    rw [Nat.add_comm,Function.iterate_add_apply,p.last]
  refine ⟨t,(l (Nat.zero_le _)).trans p.zero,?_,by rw [u,jump,r.last],?_,?_⟩
  · intro i hi
    by_cases e : i < m
    · rw [l e.le,l e]
      exact p.inc _ e
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
    rw [u,Nat.add_assoc,u]
    have := r.inc j (by omega)
    omega
  · rw [u]
    intro i hi
    by_cases e : i < a m
    · exact p.live _ e
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
    rw [jump]
    exact r.live _ (by omega)
  rw [u]
  intro i hi j hj
  by_cases e : i ≤ a m
  · exact p.save _ e _ hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a m ≤ i by omega)
  rw [jump]
  have keep := p.save _ le_rfl j hj
  rw [p.last] at keep
  exact (r.save _ (by omega) _ hj).trans keep

theorem idle (P : Host D) (x : Cfg D) : Run P x x 0 := by
  refine ⟨id,rfl,by simp,rfl,by simp,?_⟩
  intro i hi j _
  have : i = 0 := by simpa using hi
  rw [this]; rfl

theorem issue (ins : Installed P) (t : Tag) (v : Local) (r : Fin (q D)) (w : Local)
    (cmd : (command D (heads v) t).1 = r)
    (eff : ∀ i, effect v i ((command D (heads v) t).2 i) = w i) :
    Run P (pos b (pc D t) v) (pos b r w) 1 := by
  have eye : ((fun i => (file b v i).head?) ∘ port) = heads v := by
    funext i
    exact congrArg List.head? (at_port b v i)
  obtain ⟨st,live,_⟩ := ParallelStore.write_at (b:=file b v)
    (ins t (fun i => (file b v i).head?))
  simp only [rule,eye,cmd] at st
  rw [update b v w _ eff] at st
  refine ⟨id,rfl,by simp,st,?_,?_⟩
  · intro j h
    obtain rfl : j=0 := by change j<1 at h; omega
    exact ⟨Or.inl (pc_bound _ _),live⟩
  · intro j h i h₁
    change j ≤ 1 at h
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · rfl
    rw [Function.iterate_one,show ParallelStore.next P (pos b (pc D t) v) = pos b r w from st]
    exact (away b w (off h₁)).trans (away b v (off h₁)).symm

theorem Trace.first (g : Trace P x y n τ) (i : ℕ) (hi : i < τ n) (s : Bool) :
    ((ParallelStore.next P)^[i] x).pc ≠ exit D s := by
  have h := (g.live i hi).1
  intro e
  rw [e] at h
  unfold internal localPC exit at h
  cases s <;> simp only [Bool.toNat_true,Bool.toNat_false] at h <;> omega

theorem Trace.physical (g : Trace P x y n τ) :
    let c := fun i => (ParallelStore.next P)^[i] x
    ParallelStore.Walk P c (τ n) ∧ (ParallelStore.steps P (τ n)).length = 3*τ n ∧
    Groups.run (ParallelStore.steps P (τ n)) (C7R6StackTable.pack x 0) =
      C7R6StackTable.pack y 0 ∧
    ∀ j ≤ 3*τ n,
      let v := Groups.run ((ParallelStore.steps P (τ n)).take j) (C7R6StackTable.pack x 0)
      (∀ i, |v i| ≤ 1) ∧ v (C7R6StackTable.regIndex (q D) 4 k C7R6StackTable.carrier) = 1 ∧
      ∀ a, v (C7R6StackTable.regIndex (q D) 4 k (C7R6StackTable.data a)) =
        C7R6StackTable.values (c (j/3)) 0 a := by
  intro c
  have go : ParallelStore.Walk P c (τ n) := fun i h =>
    ⟨(Function.iterate_succ_apply' _ _ _).symm,(g.live i h).2⟩
  exact ⟨go,ParallelStore.length _ _,(ParallelStore.physical go).1.trans
    (congrArg (fun u => C7R6StackTable.pack u 0) g.last),(ParallelStore.physical go).2⟩

end
end Coconut.F3Denominator

namespace Coconut.F3Denominator
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
variable {D : ℕ}

open F4ReciprocalBitStream (frame recordBit)
variable {P : Host D} {b : B}

def image (side : Bool) (other src arch : Tape) (x a : Word) (z : Bool)
    (temp twin arg old out col : Word) (kind flags : Tape) : Local
  | .src => src | .other => other | .node => bits x | .acc => bits a
  | .arch => arch | .temp => bits temp | .twin => bits twin
  | .side => bit side | .sign => bit z | .arg => bits arg | .old => bits old
  | .out => bits out | .col => bits col | .kind => kind | .flags => flags

def row (side : Bool) (other src arch : Tape) (x a : Word) (z : Bool) : Local :=
  image side other src arch x a z [] [] [] [] [] [] [] []

def copying (side : Bool) (other src arch : Tape) (x a : Word) (z : Bool)
    (y t u c : Word) : Local :=
  image side other src arch x a z t u [] y [] c [] []

def call (side : Bool) (other src arch : Tape) (x a : Word) (z : Bool)
    (arg old col : Word) (kind : Fin 4) (neg : Bool) : Local :=
  image side other src arch x a z [] [] arg old [] col [kind] [glyph neg]

def returned (side : Bool) (other src arch : Tape) (x a : Word) (z : Bool)
    (arg out : Word) : Local :=
  image side other src arch x a z [] [] arg [] out [] [] []

/-- Run the exact interface of the already installed SignedCell on this
same caller. Later discharged using signed_parallel, with no new answer. -/
def Calls (P : Host D) (b : B) :=
  ∀ (side : Bool) (other src arch : Tape) (x a : Word) (z : Bool)
    (arg old col : Word) (kind : Fin 4) (neg : Bool) (n : ℕ) (s : Bool) (w : Word),
    (kind = 2 ∨ kind = 3) →
    Walk SignedCell.fetch (SignedCell.start false neg false arg old (col.map Sym.digit)) n
      (.finish arg (.ready s w)) →
    Run P (pos b (enter D) (call side other src arch x a z arg old col kind neg))
      (pos b (pc D (if kind = 2 then .diff s else .mul s))
        (returned side other src arch x a z arg w)) n

variable (ins : Installed P) (side : Bool) (other src arch : Tape)
    (x a : Word) (z : Bool) (y : Word)
include ins

theorem intake :
    Run P (pos b (pc D .look) (row side other (frame y.reverse ++ src) arch x a z))
      (pos b (pc D .scan)
        (copying side other src ((frame y.reverse).reverse ++ arch) x a z y [] [] []))
      (y.length+2) := by
  have go (u t : Word) (r : Tape) :
      Run P (pos b (pc D .read)
        (copying side other (Inlet.stream u src) r x a z t [] [] []))
        (pos b (pc D .scan)
          (copying side other src (3::((u.map recordBit).reverse ++ r))
            x a z (u.reverse ++ t) [] [] [])) (u.length+1) := by
    induction u generalizing t r with
    | nil => exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
    | cons d u ih =>
      rw [List.map_cons,List.reverse_cons,List.reverse_cons,List.append_assoc,
        List.append_assoc,List.singleton_append,List.singleton_append,List.length_cons,
        show u.length+1+1 = 1+(u.length+1) by omega]
      apply Run.join _ (ih (d::t) (recordBit d::r))
      cases d <;> exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  have h := go y.reverse [] (2::arch)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  have e : frame y.reverse ++ src = 2::Inlet.stream y.reverse src := by simp [frame,Inlet.stream]
  rw [e,show y.length+2 = 1+(y.length+1) by omega]
  simp only [frame,List.reverse_cons,List.reverse_append,List.append_assoc,List.cons_append]
  apply Run.join _ h
  exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)

theorem scan (t : Word) :
    Run P (pos b (pc D .scan) (copying side other src arch x a z y t t []))
      (pos b (pc D .restore)
        (copying side other src arch [] a z y (x.reverse++t) (x.reverse++t) []))
      (x.length+1) := by
  induction x generalizing t with
  | nil => exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  | cons d u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show u.length+1+1 = 1+(u.length+1) by omega]
    apply Run.join _ (ih (d::t))
    exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)

theorem restore (r u : Word) :
    Run P (pos b (pc D .restore) (copying side other src arch x a z y r u []))
      (pos b (pc D .stop) (copying side other src arch (r.reverse++x) a z y [] u []))
      (r.length+1) := by
  induction r generalizing x with
  | nil => exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  | cons d r ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show r.length+1+1 = 1+(r.length+1) by omega]
    apply Run.join _ (ih (d::x))
    exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)

theorem column (u c : Word) :
    Run P (pos b (pc D .column) (copying side other src arch x a z y [] u c))
      (pos b (enter D) (call side other src arch x a z [true] y (u.reverse++c) 2 true))
      (u.length+1) := by
  induction u generalizing c with
  | nil => exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  | cons d u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show u.length+1+1 = 1+(u.length+1) by omega]
    apply Run.join _ (ih (d::c))
    exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)

theorem prepare :
    Run P (pos b (pc D .scan) (copying side other src arch x a z y [] [] []))
      (pos b (enter D) (call side other src arch x a z [true] y x 2 true))
      (3*x.length+4) := by
  have c := scan (b:=b) ins side other src arch x a z y []
  have h := restore (b:=b) ins side other src arch [] a z y x.reverse x.reverse
  have f := column (b:=b) ins side other src arch x a z y x.reverse []
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at c h f
  have j : Run P (pos b (pc D .stop) (copying side other src arch x a z y [] x.reverse []))
      (pos b (pc D .column) (copying side other src arch x a z y [] x.reverse [])) 1 :=
    issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  rw [show 3*x.length+4=(x.length+1)+(x.length+1)+1+(x.length+1) by omega]
  exact ((c.join h).join j).join f

theorem erase (d : Word) :
    Run P (pos b (pc D .erase) (returned side other src arch x a z d []))
      (pos b (pc D .look) (row side other src arch x a z)) (d.length+1) := by
  induction d with
  | nil => exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  | cons g d ih =>
    rw [List.length_cons,show d.length+1+1=1+(d.length+1) by omega]
    apply Run.join _ ih
    exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)

theorem back :
    Run P (pos b (pc D .look) (row side other [] arch x a z))
      (pos b (pc D .done) (row side other arch.reverse [] x a z)) (arch.length+2) := by
  have go (r t : Tape) :
      Run P (pos b (pc D .back) (row side other t r x a z))
        (pos b (pc D .done) (row side other (r.reverse++t) [] x a z)) (r.length+1) := by
    induction r generalizing t with
    | nil => exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
    | cons g r ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        show r.length+1+1=1+(r.length+1) by omega]
      apply Run.join _ (ih (g::t))
      exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  have h := go arch []
  rw [List.append_nil] at h
  rw [show arch.length+2=1+(arch.length+1) by omega]
  apply Run.join _ h
  exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)

end
end Coconut.F3Denominator

namespace Coconut.F3Denominator
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
variable {D : ℕ}

open DenominatorPass

/-- The final argument of the first call is the complete word x, including
any high zeros. The two source returns pay for precisely the two scatter
instructions. Neither entry point is selected from the size of a word. -/
theorem factor {P : Host D} {b : B} (ins : Installed P) (calls : Calls P b)
    (side : Bool) (other src arch : Tape) (x a : Word) (z : Bool) (y : Word)
    {i j : ℕ} {t s : Bool} {d w : Word}
    (first : Walk SignedCell.fetch (SignedCell.start false true false [true] y (x.map Sym.digit))
        i (.finish [true] (.ready t d)))
    (second : Walk SignedCell.fetch (SignedCell.start false (xor z t) false d a [])
        j (.finish d (.ready s w))) :
    Run P (pos b (pc D .scan) (copying side other src arch x a z y [] [] []))
      (pos b (pc D .look) (row side other src arch x w s))
      (3*x.length+4+i+1+j+1+(d.length+1)) := by
  have p := prepare (b:=b) ins side other src arch x a z y
  have f := calls side other src arch x a z [true] y x 2 true i t d (.inl rfl) first
  have g := calls side other src arch x [] false d a [] 3 (xor z t) j s w (.inr rfl) second
  have h : Run P (pos b (pc D (.diff t)) (returned side other src arch x a z [true] d))
      (pos b (enter D) (call side other src arch x [] false d a [] 3 (xor z t))) 1 := by
    cases z <;> exact issue ins _ _ _ _ rfl (by intro l; cases l <;> rfl)
  have k : Run P (pos b (pc D (.mul s)) (returned side other src arch x [] false d w))
      (pos b (pc D .erase) (returned side other src arch x w s d [])) 1 := by
    cases s <;> exact issue ins _ _ _ _ rfl (by intro l; cases l <;> rfl)
  exact ((((p.join f).join h).join g).join k).join (erase ins side other src arch x w s d)

def wrap (side : Bool) (other : Tape) : PC → Pair :=
  if side then Pair.after other else Pair.before other

theorem lifts (side : Bool) (other : Tape) :
    SignedCuts.Sub fetch step (wrap side other) := by
  cases side
  · exact SignedCuts.before other
  · exact SignedCuts.after other

def readPC (x a : Word) (z : Bool) (src arch : Tape) : Option Word → PC
  | none => .next x z a src arch
  | some y => .digits x z a src arch y

def current (D : ℕ) (b : B) (side : Bool) (other src arch : Tape)
    (x a : Word) (z : Bool) : Option Word → Cfg D
  | none => pos b (pc D .look) (row side other src arch x a z)
  | some y => pos b (pc D .read) (copying side other src arch x a z y [] [] [])

def finish (D : ℕ) (b : B) (x : Word) (z : Bool) (w : Word) (prior suffix : Tape) :=
  pos b (exit D z) (row false suffix prior [] x w false)

theorem stuck {side : Bool} {other : Tape} {n : ℕ} {u : Pair}
    (endp : SignedCuts.Ended step u) {v : PC} (bad : fetch v = .tick .fault)
    (all : Walk step (wrap side other v) n u) : False := by
  have g := lifts side other
  obtain ⟨r,_,tail⟩ := SignedCuts.cut (g.walk (show Walk fetch _ 1 _ from .next bad .refl))
    all endp
  exact SignedCuts.noLoop g endp (b:=.fault) rfl tail

theorem done_cut {u : Pair} {x : Word} {s : Bool} {w : Word} {p r : Tape}
    {n : ℕ} (all : Walk step (.done x s w p r) n u) :
    n = 0 ∧ u = .done x s w p r := by
  cases all with
  | refl => exact ⟨rfl,rfl⟩
  | next e _ => simp [DenominatorPass.step] at e

theorem switch {P : Host D} {b : B} (ins : Installed P)
    (x a : Word) (z : Bool) (p q : Tape) :
    Run P (pos b (pc D .done) (row false q p [] x a z))
      (current D b true p q [] x a z none) 1 ∧
    Run P (pos b (pc D .done) (row true p q [] x a z))
      (finish D b x z a p q) 1 := by
  constructor
  · exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  · cases z <;> exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)

def preserved (side : Bool) (other src arch : Tape) (x : Word) : Word × Tape × Tape :=
  if side then (x,other,arch.reverse ++ src) else (x,arch.reverse ++ src,other)

theorem shift (side : Bool) (other src arch : Tape) (x : Word) (g : Fin 4) :
    preserved side other (g::src) arch x = preserved side other src (g::arch) x := by
  simp [preserved,List.reverse_cons,List.append_assoc]

/-- Induct on the actual successful outer walk. No assumptions on the
frames, widths or the values of either list of nodes are needed. -/
theorem follow {P : Host D} {b : B} (ins : Installed P) (calls : Calls P b)
    {x' w : Word} {s : Bool} {prior suffix : Tape}
    (side : Bool) (other src arch : Tape) (x a : Word) (z : Bool) (rd : Option Word)
    {n : ℕ} (all : Walk step (wrap side other (readPC x a z src arch rd)) n
      (.done x' s w prior suffix)) :
    Run P (current D b side other src arch x a z rd) (finish D b x' s w prior suffix) n ∧
      preserved side other src arch x = (x',prior,suffix) := by
  have endp : SignedCuts.Ended step (.done x' s w prior suffix) :=
    SignedCuts.close_end (v:=.done x' s w prior suffix) rfl
  induction n using Nat.strong_induction_on generalizing side other src arch x a z rd with
  | h n ih =>
    have sub := lifts side other
    cases rd with
    | none =>
      cases src with
      | nil =>
        have a₀ := DenominatorPass.back x z a arch
        have a₁ := back (b:=b) ins side other arch x a z
        cases side
        · have cut : Walk step (wrap false other (.next x z a [] arch)) (arch.length+2+1)
              (wrap true arch.reverse (.next x z a other [])) :=
            Inlet.join (sub.walk a₀) (.next rfl .refl)
          obtain ⟨r,e,tail⟩ := SignedCuts.cut cut all endp
          have rest := ih r (by omega) true arch.reverse other [] x a z none tail
          rw [e]
          exact ⟨(a₁.join (switch ins x a z arch.reverse other).1).join rest.1,
            by simpa [preserved] using rest.2⟩
        · have cut : Walk step (wrap true other (.next x z a [] arch)) (arch.length+2+1)
              (.done x z a other arch.reverse) := Inlet.join (sub.walk a₀) (.next rfl .refl)
          obtain ⟨r,e,tail⟩ := SignedCuts.cut cut all endp
          obtain ⟨rfl,f⟩ := done_cut tail
          cases f
          rw [e]
          exact ⟨a₁.join (switch ins x' w s prior arch.reverse).2,by simp [preserved]⟩
      | cons g src =>
        by_cases good : g = 2
        · subst g
          have go : Walk fetch (.next x z a (2::src) arch) 1 (.digits x z a src (2::arch) []) :=
            .next rfl .refl
          obtain ⟨r,e,tail⟩ := SignedCuts.cut (sub.walk go) all endp
          have rest := ih r (by omega) side other src (2::arch) x a z (some []) tail
          rw [e]
          refine ⟨Run.join ?_ rest.1,(shift _ _ _ _ _ _).trans rest.2⟩
          exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
        · exact (stuck endp (by simp [readPC,fetch,good]) all).elim
    | some y =>
      cases src with
      | nil => exact (stuck endp rfl all).elim
      | cons g src =>
        by_cases digit : g.val < 2
        · let t := decide (g=1)
          have go : Walk fetch (.digits x z a (g::src) arch y) 1
              (.digits x z a src (g::arch) (t::y)) :=
            .next (by simp [fetch,digit,t]) .refl
          obtain ⟨r,e,tail⟩ := SignedCuts.cut (sub.walk go) all endp
          have rest := ih r (by omega) side other src (g::arch) x a z (some (t::y)) tail
          rw [e]
          refine ⟨Run.join ?_ rest.1,(shift _ _ _ _ _ _).trans rest.2⟩
          dsimp only [current,t]
          fin_cases g <;> first | contradiction | exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
        by_cases stop : g = 3
        · subst g
          have go : Walk fetch (.digits x z a (3::src) arch y) 1
              (.copy z src (3::arch) (NoPECoefficientFactorCopy.start x y a)) := .next rfl .refl
          obtain ⟨r,e,tail⟩ := SignedCuts.cut (sub.walk go) all endp
          obtain ⟨i,t,d,j,u,h,v,_,_,cost,f,g,rest⟩ := SignedCuts.denominator sub endp tail
          have done := ih v (by omega) side other src (3::arch) x h u none rest
          have fx := factor ins calls side other src (3::arch) x a z y f g
          rw [e,cost]
          refine ⟨Run.join ?_ (fx.join done.1),(shift _ _ _ _ _ _).trans done.2⟩
          exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
        · exact (stuck endp (by simp [readPC,fetch,digit,stop]) all).elim

theorem pair {P : Host D} {b : B} (ins : Installed P) (calls : Calls P b)
    {x w : Word} {s : Bool} {prior suffix : Tape} {n : ℕ}
    (all : Walk step (DenominatorPass.enter x prior suffix) n (.done x s w prior suffix)) :
    Run P (pos b (pc D .look) (row false suffix prior [] x [true] false))
      (finish D b x s w prior suffix) n :=
  (follow ins calls false suffix prior [] x [true] false none all).1

end
end Coconut.F3Denominator

namespace Coconut.F3Denominator
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
variable {D : ℕ}

/-! Use the real installed signed program. Its four exit rows are
exactly our diff and mul rows, and its result is read as a whole word. -/
def spare (i : Fin k) := i.val=89 ∨ i.val=91 ∨ (94 ≤ i.val ∧ i.val ≤ 97) ∨
    (105 ≤ i.val ∧ i.val ≤ 109) ∨ i.val=125

def Clean (b : B) := ∀ i, spare i → b i = []

theorem empty {b : B} (cl : Clean b) (v : Local) (i : Fin k) (h : spare i) :
    file b v i = [] := by
  refine (away _ _ ?_).trans (cl i h)
  rintro l rfl
  unfold spare at h
  cases l <;> revert h <;> decide

theorem cfg_eq {u v : Cfg D} (l : u.pc = v.pc) (r : ∀ i, u.stacks i = v.stacks i) :
    u = v := by
  cases u
  cases v
  congr 1
  exact funext r

section
variable {b : B} (cl : Clean b)
variable (side : Bool) (other src arch : Tape) (x a : Word) (z : Bool)
    (arg old col : Word) (kind : Fin 4) (neg : Bool)

include cl

theorem arguments (D : ℕ) :
    let y := pos b (enter D) (call side other src arch x a z arg old col kind neg)
    F3SignedCell.Ready y.stacks ⟨kind,neg,false⟩ col ∧
    F3SignedCell.input D y.stacks [] arg [] old = y := by
  let v := call side other src arch x a z arg old col kind neg
  intro y
  have zero := empty cl v
  constructor
  · refine ⟨?_,at_port b v .kind,?_,fun i lo hi =>
      zero _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨lo,hi⟩)))),zero 125 (by unfold spare; decide)⟩
    · rw [F3SignedCell.bits_eq]
      exact at_port b v .col
    · exact (at_port b v .flags).trans (by cases neg <;> rfl)
  apply F3SignedCell.input_eq _ _ _ _ _ rfl
  intro i
  rw [F3SignedCell.bits_eq]
  fin_cases i
  · exact zero 89 (by unfold spare; decide)
  · exact at_port b v .arg
  · exact zero 91 (by unfold spare; decide)
  · exact at_port b v .old
  · exact at_port b v .out
  · exact zero 94 (by unfold spare; decide)
  · exact zero 95 (by unfold spare; decide)
  · exact zero 96 (by unfold spare; decide)
  · exact zero 97 (by unfold spare; decide)

theorem result_eq (valid : kind=2 ∨ kind=3) {s : Bool} {w : Word} {u : Cfg D}
    (ret : F3SignedCell.Returned u (file b (call side other src arch x a z arg old col kind neg))
      ⟨kind,neg,false⟩ [] arg [] s w) :
    u = pos b (pc D (if kind = 2 then .diff s else .mul s))
      (returned side other src arch x a z arg w) := by
  let v := call side other src arch x a z arg old col kind neg
  let r := returned side other src arch x a z arg w
  apply cfg_eq
  · rw [ret.pc]
    rcases valid with rfl|rfl <;> cases s <;> rfl
  intro i
  change u.stacks i = file b r i
  by_cases hh : ∃ l, port l = i
  · obtain ⟨l,rfl⟩ := hh
    rw [at_port]
    have same (j : Lane) (h : F3SignedCell.outer (port j)) (e : v j = r j) : u.stacks (port j) = r j :=
      (ret.keep _ h).trans ((at_port b v j).trans e)
    cases l <;> first
      | exact ret.node.trans (F3SignedCell.bits_eq _)
      | exact ret.result.trans (F3SignedCell.bits_eq _)
      | exact ret.reset _ (by decide)
      | exact same _ (by unfold F3SignedCell.outer; decide) rfl
  have no := not_exists.mp hh
  by_cases outside : F3SignedCell.outer i
  · rw [ret.keep i outside,away _ _ no,away _ _ no]
  have small : i.val ≠ 90 ∧ i.val ≠ 92 ∧ i.val ≠ 93 ∧
      i.val ≠ 102 ∧ i.val ≠ 103 ∧ i.val ≠ 104 := by
    exact ⟨fun e => no .arg (Fin.ext e.symm),fun e => no .old (Fin.ext e.symm),
      fun e => no .out (Fin.ext e.symm),fun e => no .col (Fin.ext e.symm),
      fun e => no .kind (Fin.ext e.symm),fun e => no .flags (Fin.ext e.symm)⟩
  unfold F3SignedCell.outer at outside
  rw [empty cl r i (by unfold spare; omega)]
  by_cases e : i.val = 89
  · obtain rfl : i=89 := Fin.ext e
    exact ret.left
  by_cases e' : i.val = 91
  · obtain rfl : i=91 := Fin.ext e'
    exact ret.low
  exact ret.reset i (by omega)

theorem calls {P : Host D} {A : Aux D} (onP : F3SignedCell.OnProd P A)
    (put : F3SignedCell.Installed P) : Calls P b := by
  intro side other src arch x a z arg old col kind neg n s w valid walk
  let v := call side other src arch x a z arg old col kind neg
  let f : F3SignedCell.Flags := ⟨kind,neg,false⟩
  have nz : f.kind ≠ 0 := by change kind ≠ 0; rcases valid with rfl|rfl <;> decide
  have sh : F3SignedCell.shifted f = false := by
    unfold f
    rcases valid with rfl|rfl <;> rfl
  obtain ⟨ready,inp⟩ := arguments cl side other src arch x a z arg old col kind neg D
  obtain ⟨τ,t⟩ := F3SignedCell.signed_parallel onP put (file b v) f nz
    (x:=arg) (o:=old) (c:=col) (w:=w) (s:=s) (n:=n) ready (by rw [sh]; exact walk)
  have eq := result_eq cl side other src arch x a z arg old col kind neg valid t.result
  have run := t.run
  change F3SignedCell.input D (file b v) [] arg [] old = _ at inp
  rw [inp,eq] at run
  refine ⟨τ,t.zero,t.inc,run.last,?_,?_⟩
  · intro i hi
    exact ⟨Or.inr (run.live i hi).1,(run.live i hi).2⟩
  · intro i hi j hj
    apply run.save i hi
    unfold outer at hj
    unfold F3SignedCell.outer
    omega
end

end
end Coconut.F3Denominator

namespace Coconut.F3Denominator
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
variable {D : ℕ}

/-- Everything outside 9, 136, 110, 111 and these scratch lanes
is arbitrary at entry. In particular 117..124 are free for the caller. -/
def scratch (i : Fin k) := (89 ≤ i.val ∧ i.val ≤ 97) ∨ (102 ≤ i.val ∧ i.val ≤ 109) ∨
    (112 ≤ i.val ∧ i.val ≤ 116) ∨ i.val = 125

structure Start (c : Cfg D) (x : Word) (prior suffix : Tape) : Prop where
  pc : c.pc.val = D+2^22
  left : c.stacks 136 = prior
  right : c.stacks 9 = suffix
  node : c.stacks 110 = bits x
  seed : c.stacks 111 = [1]
  free : ∀ i, scratch i → c.stacks i = []

structure Result (c y : Cfg D) (x : Word) (prior suffix : Tape) (s : Bool) (w : Word) : Prop where
  pc : y.pc.val = D+10020+s.toNat
  left : y.stacks 136 = prior
  right : y.stacks 9 = suffix
  node : y.stacks 110 = bits x
  value : y.stacks 111 = bits w
  free : ∀ i, scratch i → y.stacks i = []
  restored : ∀ i, i ≠ 111 → y.stacks i = c.stacks i

variable {c : Cfg D} {x w : Word} {prior suffix : Tape}
    {P : Host D} {A : Aux D} {s : Bool} {n : ℕ}

theorem Start.initial (h : Start c x prior suffix) :
    pos c.stacks (Coconut.F3Denominator.pc D .look) (row false suffix prior [] x [true] false) = c := by
  refine cfg_eq ?_ ?_
  · exact Fin.ext h.pc.symm
  intro i
  change file c.stacks (row false suffix prior [] x [true] false) i = c.stacks i
  by_cases hit : ∃ l, port l = i
  · obtain ⟨l,rfl⟩ := hit
    rw [at_port]
    cases l <;> first
      | exact h.left.symm
      | exact h.right.symm
      | exact h.node.symm
      | exact h.seed.symm
      | exact (h.free _ (by unfold scratch; decide)).symm
  exact away _ _ (not_exists.mp hit)

theorem Start.clean (h : Start c x prior suffix) : Clean c.stacks := by
  intro i hi
  apply h.free
  unfold spare at hi
  unfold scratch
  omega

theorem Start.final (h : Start c x prior suffix) (s : Bool) (w : Word) :
    Result c (finish D c.stacks x s w prior suffix) x prior suffix s w := by
  let r := row false suffix prior [] x w false
  have rest (i : Fin k) (hi : i ≠ 111) : file c.stacks r i = c.stacks i := by
    have e := congrArg (fun y => y.stacks i) h.initial
    refine Eq.trans ?_ e
    change file c.stacks r i = file c.stacks (row false suffix prior [] x [true] false) i
    by_cases hit : ∃ l, port l = i
    · obtain ⟨l,rfl⟩ := hit
      rw [at_port,at_port]
      cases l <;> first | rfl | exact (hi rfl).elim
    rw [away _ _ (not_exists.mp hit),away _ _ (not_exists.mp hit)]
  refine ⟨rfl,at_port _ r .src,at_port _ r .other,at_port _ r .node,at_port _ r .acc,?_,rest⟩
  intro i hs
  apply Eq.trans _ (h.free i hs)
  apply rest
  rintro rfl
  unfold scratch at hs
  revert hs
  decide

theorem Installed.inherit_rows {Q : Host D} (ins : Installed P)
    (same : ∀ i, localPC D i → Q.code i = P.code i) : Installed Q := by
  intro t h
  rw [same _ (pc_bound _ _)]
  exact ins t h

theorem preserves_product (onP : F3SignedCell.OnProd P A) :
    F3SignedCell.OnProd (attach P) A := by
  intro i hi heads
  have := (FrontSpace.ranges i).2 hi
  rw [outside P (by unfold localPC; omega)]
  exact onP i hi heads

theorem preserves_signed (put : F3SignedCell.Installed P) :
    F3SignedCell.Installed (attach P) := by
  apply put.inherit_rows
  · intro h _
    have hv : ((prod D).pc .out).val = D+23+(FrontSpace.mulIndex .out).val := rfl
    have hl := (FrontSpace.mulIndex .out).isLt
    rw [outside P (i:=(prod D).pc .out) (by unfold localPC; omega)]
  · intro i a b
    exact outside P (by unfold localPC; omega)

theorem leave_exit (P : Host D) (z : Bool) :
    (attach P).code (exit D z) = P.code (exit D z) := by
  apply outside
  unfold localPC exit
  cases z <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem leave_pass (P : Host D) (j : Fin 4) (s : Bool) (small : j.val ≤ 1) :
    (attach P).code (F3SignedCell.ret D j s) = P.code (F3SignedCell.ret D j s) := by
  apply outside
  unfold localPC F3SignedCell.ret
  cases s <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

/-- End-to-end execution on the actual final host, without a framing
hypothesis. Both previously computed signed results are consumed in
the caller's table, which is never changed during this invocation. -/
theorem execute (onP : F3SignedCell.OnProd P A) (put : F3SignedCell.Installed P)
    (ins : Installed P) (start : Start c x prior suffix)
    (all : Walk DenominatorPass.step (DenominatorPass.enter x prior suffix) n
      (.done x s w prior suffix)) :
    ∃ τ, Trace P c (finish D c.stacks x s w prior suffix) n τ ∧
      Result c (finish D c.stacks x s w prior suffix) x prior suffix s w := by
  obtain ⟨τ,g⟩ := pair ins (calls start.clean onP put) all
  rw [start.initial] at g
  exact ⟨τ,g,start.final s w⟩

theorem mounted (onP : F3SignedCell.OnProd P A) (put : F3SignedCell.Installed P)
    (start : Start c x prior suffix)
    (all : Walk DenominatorPass.step (DenominatorPass.enter x prior suffix) n
      (.done x s w prior suffix)) :
    ∃ τ, Trace (attach P) c (finish D c.stacks x s w prior suffix) n τ ∧
      Result c (finish D c.stacks x s w prior suffix) x prior suffix s w :=
  execute (preserves_product onP) (preserves_signed put) (installed P) start all

theorem Trace.protected {y : Cfg D} {τ : ℕ → ℕ} (g : Trace P c y n τ)
    (i : ℕ) (hi : i ≤ τ n) :
    (∀ j : Fin k, j.val ≤ 7 → ((ParallelStore.next P)^[i] c).stacks j = c.stacks j) ∧
    ((ParallelStore.next P)^[i] c).stacks 125 = c.stacks 125 := by
  exact ⟨fun j hj => g.save i hi j (by unfold outer; omega),
     g.save i hi 125 (by unfold outer; decide)⟩

theorem Trace.no_exit {y : Cfg D} {τ : ℕ → ℕ} (g : Trace P c y n τ)
    (i : ℕ) (hi : i < τ n) :
    D+23 ≤ ((ParallelStore.next P)^[i] c).pc.val ∧
    ((ParallelStore.next P)^[i] c).pc.val < D+2^23 ∧
    (∀ s, ((ParallelStore.next P)^[i] c).pc ≠ exit D s) := by
  have h := (g.live i hi).1
  unfold internal localPC at h
  exact ⟨by omega,by omega,g.first i hi⟩

/-- A successful larger source walk contains the two passes, up to
but excluding the outer action on the returned value. -/
theorem progress (u : DenominatorPass.Pair) :
    (∃ v, DenominatorPass.step u = .tick v) ∨
    ∃ x s w p r, u = .done x s w p r := by
  cases u with
  | done => exact Or.inr ⟨_,_,_,_,_,rfl⟩
  | fault => exact .inl ⟨_,rfl⟩
  | before _ a | after _ a =>
    left
    cases h : DenominatorPass.fetch a with
    | tick | pair => simp [DenominatorPass.step,h]
    | close v => cases v <;> simp [DenominatorPass.step,h]

theorem extract {α : Type} {F : α → Request α} {f : DenominatorPass.Pair → α}
    (hf : SignedCuts.Sub DenominatorPass.step F f)
    {endpt : α} (h : SignedCuts.Ended F endpt)
    {u : DenominatorPass.Pair} (all : Walk F (f u) n endpt) :
    ∃ i x s w p r j, n=i+j ∧ Walk DenominatorPass.step u i (.done x s w p r) ∧
      Walk F (f (.done x s w p r)) j endpt := by
  induction n generalizing u with
  | zero =>
    rcases progress u with ⟨v,e⟩|⟨x,s,w,p,r,rfl⟩
    · cases all; exact (h _ (hf _ _ e)).elim
    · exact ⟨0,x,s,w,p,r,0,rfl,.refl,all⟩
  | succ n ih =>
    rcases progress u with ⟨v,e⟩|⟨x,s,w,p,r,rfl⟩
    · obtain ⟨j,eq,g⟩ := SignedCuts.cut (hf.walk (show Walk DenominatorPass.step u 1 v
        from .next e .refl)) all h
      obtain rfl : j = n := by omega
      obtain ⟨i,x,s,w,p,r,k,lim,a,b⟩ := ih g
      exact ⟨i+1,x,s,w,p,r,k,by omega,.next e a,b⟩
    · exact ⟨0,x,s,w,p,r,n+1,(Nat.zero_add _).symm,.refl,all⟩

theorem through {α : Type} {F : α → Request α} {f : DenominatorPass.Pair → α}
    (onP : F3SignedCell.OnProd P A) (put : F3SignedCell.Installed P) (ins : Installed P)
    (start : Start c x prior suffix)
    (hf : SignedCuts.Sub DenominatorPass.step F f)
    {endpt : α} (h : SignedCuts.Ended F endpt)
    (all : Walk F (f (DenominatorPass.enter x prior suffix)) n endpt) :
    ∃ i s w j τ, n = i+j ∧
      Walk DenominatorPass.step (DenominatorPass.enter x prior suffix) i
        (.done x s w prior suffix) ∧
      Walk F (f (.done x s w prior suffix)) j endpt ∧
      Trace P c (finish D c.stacks x s w prior suffix) i τ ∧
      Result c (finish D c.stacks x s w prior suffix) x prior suffix s w := by
  obtain ⟨i,x',s,w,p,r,j,e,g,t⟩ := extract hf h all
  obtain ⟨⟨τ,path⟩,eq⟩ :=
    follow ins (calls start.clean onP put) false suffix prior [] x [true] false none g
  change (x,prior,suffix) = (x',p,r) at eq
  obtain ⟨rfl,rfl,rfl⟩ : x=x' ∧ prior=p ∧ suffix=r := by simpa only [Prod.mk.injEq] using eq
  rw [current,start.initial] at path
  exact ⟨i,s,w,j,τ,e,g,t,path,start.final s w⟩

end
end Coconut.F3Denominator
