import Coconut.C7FixedTrialToRecords
import Coconut.NoPECoefficientDivisionTM2Writeback

/-!
# Fixed native stack instructions for the digital work tapes (D.1)

The outer option in a TM2 control is the only halt test. A register,
a finite statement address and at most one pending high bit are held
in the target control. The variable-length data stay on the injected
stacks. Each port owns its entire stack, including its empty bottom.
-/

namespace Coconut.NativeStackCompiler

open Turing Function C7R6StackTable
open NoPECoefficientDivisionTM2Writeback (Sym)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

abbrev Digit := Fin 4
abbrev Glyph := Bool ⊕ Bool × Digit
abbrev Tape := List Digit

def low (a : Bool) : Digit := if a then 1 else 0
def high (a : Bool) : Digit := if a then 3 else 2
def pair (a b : Bool) : Digit := if a then high b else low b

structure Codec (α : Type) where
  put : α → Glyph
  get : Glyph → Option α
  roundtrip : ∀ a, get (put a) = some a

def boolCodec : Codec Bool where
  put := Sum.inl
  get := Sum.elim some (fun _ => none)
  roundtrip _ := rfl

def symCodec : Codec Sym where
  put
    | .digit a => .inl a
    | .packed a b c => .inr (a,pair b c)
  get
    | .inl a => some (.digit a)
    | .inr (a,x) => some (.packed a (decide (2 ≤ x.val)) (decide (x.val % 2 = 1)))
  roundtrip := by
    intro x
    cases x with
    | packed a b c => cases a <;> cases b <;> cases c <;> rfl
    | digit _ => rfl

variable {ι α Λ σ : Type} {q k : ℕ}

def cells : Glyph → Tape
  | .inl a => [low a]
  | .inr (a,x) => [high a,x]

def wire (c : Codec α) (xs : List α) : Tape := xs.flatMap (fun x => cells (c.put x))

@[simp] theorem wire_cons (c : Codec α) (x : α) (xs : List α) :
    wire c (x::xs) = cells (c.put x) ++ wire c xs := rfl

theorem wire_length (c : Codec α) (xs : List α) :
    xs.length ≤ (wire c xs).length ∧ (wire c xs).length ≤ 2*xs.length := by
  induction xs with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons a xs ih =>
    rw [wire_cons,List.length_append,List.length_cons]
    rcases h : c.put a with x | ⟨x,y⟩ <;> simp only [cells,List.length_cons,List.length_nil] <;> omega

abbrev Instr (ι α Λ σ : Type) := TM2.Stmt (fun _ : ι => α) Λ σ
abbrev State (ι α Λ σ : Type) := TM2.Cfg (fun _ : ι => α) Λ σ
abbrev Table (ι α Λ σ : Type) := Λ → Instr ι α Λ σ

/-- Path cost as in the callers' bounded_table and bounded_code. -/
def primitiveCount : Instr ι α Λ σ → ℕ
  | .push _ _ s | .peek _ _ s | .pop _ _ s | .load _ s => 1 + primitiveCount s
  | .branch _ a b => 1 + max (primitiveCount a) (primitiveCount b)
  | .goto _ | .halt => 1

/-- Preorder addresses use space for both children, while only the
chosen child contributes to the path cost. -/
def span : Instr ι α Λ σ → ℕ
  | .push _ _ s | .peek _ _ s | .pop _ _ s | .load _ s => span s + 1
  | .branch _ a b => span a + span b + 1
  | .goto _ | .halt => 1

theorem span_pos (s : Instr ι α Λ σ) : 0 < span s := by
  cases s <;> simp [span]

def fetch : Instr ι α Λ σ → ℕ → Instr ι α Λ σ
  | s, 0 => s
  | .push _ _ s, n+1 | .peek _ _ s, n+1 | .pop _ _ s, n+1 | .load _ s, n+1 => fetch s n
  | .branch _ a b, n+1 => if n < span a then fetch a n else fetch b (n-span a)
  | .goto _, _+1 | .halt, _+1 => .halt

theorem fetch_zero (s : Instr ι α Λ σ) : fetch s 0 = s := by cases s <;> rfl

variable (M : Table ι α Λ σ)

abbrev PC := ((l : Λ) × Fin (span (M l))) × σ × Option Bool

def addr (l : Λ) (n : ℕ) (v : σ) (a : Option Bool) : PC M :=
  ⟨⟨l,if h : n < span (M l) then ⟨n,h⟩ else ⟨0,span_pos _⟩⟩,v,a⟩

def entry (l : Λ) (v : σ) : PC M := addr M l 0 v none

def Located (l : Λ) (n : ℕ) (s : Instr ι α Λ σ) : Prop :=
  n + span s ≤ span (M l) ∧ ∀ j < span s, fetch (M l) (n+j) = fetch s j

theorem root (l : Λ) : Located M l 0 (M l) := by simp [Located]

variable {M} {l : Λ} {n : ℕ} {s : Instr ι α Λ σ}

theorem Located.next (h : Located M l n s) (t : Instr ι α Λ σ) (r : ℕ)
    (size : r + span t ≤ span s) (atPos : ∀ j < span t, fetch s (r+j) = fetch t j) :
    Located M l (n+r) t := by
  obtain ⟨le,look⟩ := h
  refine ⟨by omega,fun j hj => ?_⟩
  rw [Nat.add_assoc,look _ (by omega),atPos j hj]

theorem Located.at_addr (h : Located M l n s) (v : σ) (a : Option Bool) :
    (addr M l n v a).1.2.val = n ∧ fetch (M l) n = s := by
  have pos := span_pos s
  have small := h.1
  have loc := h.2 0 pos
  rw [Nat.add_zero,fetch_zero] at loc
  exact ⟨by simp [addr,show n < span (M l) by omega],loc⟩

variable (c : Codec α) (M : Table ι α Λ σ) (port : ι ↪ Fin k)
    (pc : PC M ↪ Fin q) (ret : σ → Fin q)

abbrev Bank (k : ℕ) := Fin k → Tape
abbrev Heads (k : ℕ) := Fin k → Option Digit

/-- The ambient bank supplies *only* the ports outside this invocation. -/
noncomputable def store (base : Bank k) (S : ι → List α) : Bank k :=
  Function.extend port (fun i => wire c (S i)) base

@[simp] theorem store_at (base : Bank k) (S : ι → List α) (i : ι) :
    store c port base S (port i) = wire c (S i) :=
  port.injective.extend_apply _ _ _

theorem store_away (base : Bank k) (S : ι → List α) (j : Fin k)
    (h : ∀ i, port i ≠ j) : store c port base S j = base j :=
  Function.extend_apply' _ _ _ (by rintro ⟨i,e⟩; exact h i e)

theorem store_update [DecidableEq ι] (base : Bank k) (S : ι → List α)
    (i : ι) (xs : List α) :
    store c port base (update S i xs) = update (store c port base S) (port i) (wire c xs) := by
  funext j
  by_cases e : ∃ a, port a = j
  · obtain ⟨a,rfl⟩ := e
    by_cases h : a = i
    · subst a; simp
    · rw [store_at,update_of_ne h,update_of_ne (fun p => h (port.injective p)),store_at]
  · have away (a) : port a ≠ j := fun p => e ⟨a,p⟩
    rw [store_away _ _ _ _ _ away,update_of_ne (away i).symm,store_away _ _ _ _ _ away]

def label (l : Option Λ) (v : σ) : Fin q :=
  match l with
  | some a => pc (entry M a v)
  | none => ret v

noncomputable def encode (base : Bank k) (x : State ι α Λ σ) : Config q 4 k :=
  ⟨label M pc ret x.l x.var,store c port base x.stk⟩

inductive Move (ι : Type) (q : ℕ) where
  | jump (dest : Fin q)
  | edit (dest : Fin q) (i : ι) (a : Act 4)

def Move.compile (port : ι ↪ Fin k) : Move ι q → Rule q 4 k
  | .jump d => ⟨d,fun _ => .keep⟩
  | .edit d i a => ⟨d,update (fun _ => .keep) (port i) a⟩

def Move.target (port : ι ↪ Fin k) (b : Bank k) : Move ι q → Config q 4 k
  | .jump d => ⟨d,b⟩
  | .edit d i a => ⟨d,update b (port i) (a.apply (b (port i)))⟩

/-- A pending bit is an unfinished two-cell operation. Peek restores
the tag on its second transition. Pop consumes both cells. -/
def readMove (take : Bool) (i : ι) (v : σ) (a : Option Bool)
    (head : Option Digit) (f : σ → Option α → σ)
    (next : σ → Fin q) (pending : Bool → Fin q) : Move ι q :=
  match a with
  | some t =>
    .edit (next (f v (head.bind fun x => c.get (.inr (t,x))))) i
      (if take then .pop else .push (high t))
  | none =>
    match head with
    | none => .jump (next (f v none))
    | some x =>
      if x.val < 2 then
        .edit (next (f v (c.get (.inl (decide (x.val = 1)))))) i (if take then .pop else .keep)
      else .edit (pending (decide (x.val = 3))) i .pop

def dispatch (l : Λ) (n : ℕ) (v : σ) (a : Option Bool) (s : Instr ι α Λ σ)
    (h : Heads k) : Move ι q :=
  let next := fun u => pc (addr M l (n+1) u none)
  let pending := fun t => pc (addr M l n v (some t))
  match s with
  | .push i f _ =>
    match a with
    | some t => .edit (next v) i (.push (high t))
    | none =>
      match c.put (f v) with
      | .inl t => .edit (next v) i (.push (low t))
      | .inr (t,x) => .edit (pending t) i (.push x)
  | .peek i f _ => readMove c false i v a (h (port i)) f next pending
  | .pop i f _ => readMove c true i v a (h (port i)) f next pending
  | .load f _ => .jump (next (f v))
  | .branch f t _ =>
    .jump (if f v then next v else pc (addr M l (n+(span t+1)) v none))
  | .goto f => .jump (pc (entry M (f v) v))
  | .halt => .jump (ret v)

def rule (u : PC M) (h : Heads k) : Rule q 4 k :=
  Move.compile port (dispatch c M port pc ret u.1.1 u.1.2.val u.2.1 u.2.2
    (fetch (M u.1.1) u.1.2.val) h)

def Installed (P : Program q 4 k) : Prop :=
  ∀ i h, P.table (pc i) h = some (rule c M port pc ret i h)

def Separate : Prop := ∀ i v, pc i ≠ ret v

/-- An isolated call halts at the designated return labels. Larger
tables can supply continuations instead, since Installed only fixes
the image of pc. -/
noncomputable def program : Program q 4 k where
  table := Function.extend pc (fun i h => some (rule c M port pc ret i h)) (fun _ _ => none)

theorem program_installed : Installed c M port pc ret (program c M port pc ret) := by
  intro i h
  simp only [program,pc.injective.extend_apply]

theorem program_halts (disjoint : Separate M pc ret) (v : σ) (b : Bank k) :
    halted (program c M port pc ret) ⟨ret v,b⟩ := by
  change Function.extend pc (fun i h => some (rule c M port pc ret i h))
    (fun _ _ => none) (ret v) (fun i => (b i).head?) = none
  rw [show (Function.extend pc (fun i h => some (rule c M port pc ret i h))
    (fun _ _ => none)) (ret v) = (fun _ => none) from
    Function.extend_apply' _ _ _ (by rintro ⟨a,e⟩; exact disjoint a v e)]

variable {M} {port : ι ↪ Fin k} {pc : PC M ↪ Fin q} {P : Program q 4 k}
  {x y z : Config q 4 k} {t u : ℕ}

/-- A finite stretch of actual instructions on P. Only strict prefixes
must still be inside the caller's chosen label image. -/
def Segment (P : Program q 4 k) (port : ι ↪ Fin k) (pc : PC M ↪ Fin q)
    (x y : Config q 4 k) (t : ℕ) : Prop :=
  run P x t = y ∧
  (∀ j < t, (∃ i, (run P x j).pc = pc i) ∧ ¬ halted P (run P x j)) ∧
  ∀ j ≤ t, ∀ i, (∀ a, port a ≠ i) → (run P x j).stacks i = x.stacks i

theorem Segment.zero : Segment P port pc x x 0 := by
  refine ⟨rfl,fun j h => (Nat.not_lt_zero j h).elim,?_⟩
  intro j h i _
  have : j = 0 := by omega
  subst j; rfl

theorem Segment.trans (a : Segment P port pc x y t) (b : Segment P port pc y z u) :
    Segment P port pc x z (t+u) := by
  refine ⟨by rw [run_add,a.1,b.1],?_,?_⟩
  · intro j hj
    by_cases h : j < t
    · exact a.2.1 j h
    · rw [show j = t+(j-t) by omega,run_add,a.1]
      exact b.2.1 _ (by omega)
  · intro j hj i off
    by_cases h : j ≤ t
    · exact a.2.2 j h i off
    · rw [show j = t+(j-t) by omega,run_add,a.1,b.2.2 _ (by omega) i off,← a.1]
      exact a.2.2 t le_rfl i off

theorem Segment.tick (i : PC M) (b : Bank k) (a : Move ι q)
    (put : instruction P ⟨pc i,b⟩ = some (a.compile port)) :
    Segment P port pc ⟨pc i,b⟩ (a.target port b) 1 := by
  refine ⟨?_,?_,?_⟩
  · rw [run_succ,run_zero,step,put]
    cases a with
    | jump d => rfl
    | edit d j op =>
      simp only [Move.compile,Move.target]
      congr 1
      funext r
      by_cases h : r = port j
      · subst r; simp
      · rw [update_of_ne h,update_of_ne h]; rfl
  · intro j h
    have : j = 0 := by omega
    subst j; rw [run_zero]
    exact ⟨⟨i,rfl⟩,by unfold halted; rw [put]; simp⟩
  · intro j h r off
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl
    · rfl
    rw [run_succ,run_zero,step,put]
    cases a with
    | jump d => rfl
    | edit d j op =>
      simp only [Move.compile,update_of_ne (off j).symm]
      rfl

section Simulation

variable (inst : Installed c M port pc ret P)

include inst in
theorem atom (h : Located M l n s) (v : σ) (a : Option Bool) (b : Bank k)
    (m : Move ι q)
    (eq : dispatch c M port pc ret l n v a s (fun i => (b i).head?) = m) :
    Segment P port pc ⟨pc (addr M l n v a),b⟩ (m.target port b) 1 := by
  apply Segment.tick
  unfold instruction
  rw [inst]
  obtain ⟨pos,cmd⟩ := h.at_addr v a
  change some (Move.compile port (dispatch c M port pc ret l (addr M l n v a).1.2.val
    v a (fetch (M l) (addr M l n v a).1.2.val) (fun i => (b i).head?))) = _
  rw [pos,cmd,eq]

theorem read_ticks (take : Bool) (i : ι) (v : σ) (f : σ → Option α → σ)
    (start : Option Bool → Fin q) (next : σ → Fin q)
    (b : Bank k) (xs : List α) (onPort : b (port i) = wire c xs)
    (tick : ∀ (a : Option Bool) (b : Bank k) (m : Move ι q),
      readMove c take i v a (b (port i)).head? f next (fun t => start (some t)) = m →
      Segment P port pc ⟨start a,b⟩ (m.target port b) 1) :
    ∃ t, 0 < t ∧ t ≤ 2 ∧ Segment P port pc ⟨start none,b⟩
      ⟨next (f v xs.head?),update b (port i) (wire c (if take then xs.tail else xs))⟩ t := by
  cases xs with
  | nil =>
    have move := tick none b (.jump (next (f v none))) (by rw [onPort]; rfl)
    have empty : (if take = true then ([] : List α).tail else []) = [] := by simp
    rw [empty,← onPort,update_eq_self]
    exact ⟨1,by decide,by decide,move⟩
  | cons x xs =>
    have inverse := c.roundtrip x
    rw [wire_cons] at onPort
    rcases e : c.put x with a|⟨a,z⟩
    · rw [e] at inverse onPort
      have move := tick none b
        (.edit (next (f v (some x))) i (if take then .pop else .keep)) (by
          rw [onPort]
          cases a <;> simp [readMove,cells,low,inverse])
      refine ⟨1,by decide,by decide,?_⟩
      cases take <;> simp only [Move.target,Bool.false_eq_true,if_false,if_true,Act.apply,
        onPort,cells,List.singleton_append,List.tail_cons,List.head?_cons] at move ⊢
      · rw [wire_cons,e]; exact move
      · exact move
    · rw [e] at inverse onPort
      have first := tick none b (.edit (start (some a)) i .pop) (by
        rw [onPort]
        cases a <;> rfl)
      let tmp := update b (port i) (z :: wire c xs)
      have mid : Segment P port pc ⟨start none,b⟩ ⟨start (some a),tmp⟩ 1 := by
        simp only [Move.target,Act.apply,onPort,cells,List.cons_append,List.nil_append,
          List.tail_cons] at first
        exact first
      have second := tick (some a) tmp
        (.edit (next (f v (some x))) i (if take then .pop else .push (high a))) (by
          simp only [tmp,update_self,readMove,List.head?_cons,Option.bind,inverse])
      refine ⟨2,by decide,by decide,?_⟩
      have both := mid.trans second
      simp only [Move.target,tmp,update_self,update_idem] at both
      cases take
      · simp only [Bool.false_eq_true,if_false,wire_cons,e,List.head?_cons]
        exact both
      · exact both

variable [DecidableEq ι]

include inst in
theorem push_ticks {i : ι} {f : σ → α} (h : Located M l n (.push i f s)) (v : σ) (base : Bank k)
    (S : ι → List α) :
    ∃ t, 0 < t ∧ t ≤ 2 ∧ Segment P port pc
      ⟨pc (addr M l n v none),store c port base S⟩
      ⟨pc (addr M l (n+1) v none),store c port base (update S i (f v :: S i))⟩ t := by
  let b := store c port base S
  let dest := pc (addr M l (n+1) v none)
  rw [store_update,wire_cons]
  rcases e : c.put (f v) with a|⟨a,z⟩
  · have m := atom c ret inst h v none b (.edit dest i (.push (low a))) (by
      simp only [dispatch,e,dest])
    simp only [Move.target,Act.apply,b,store_at] at m
    exact ⟨1,by decide,by decide,m⟩
  · let tmp := update b (port i) (z :: b (port i))
    have first := atom c ret inst h v none b
      (.edit (pc (addr M l n v (some a))) i (.push z)) (by simp only [dispatch,e])
    have second := atom c ret inst h v (some a) tmp (.edit dest i (.push (high a))) rfl
    have both := first.trans second
    simp only [Move.target,Act.apply,tmp,update_self,update_idem,b,store_at] at both
    exact ⟨2,by decide,by decide,both⟩

end Simulation

section Run
variable [DecidableEq ι]
variable (inst : Installed c M port pc ret P)

include inst in
/-- All arms of a command are in the installed table. The run follows
only the arm selected by the actual register. -/
theorem stepAux_sim (base : Bank k) (v : σ) (S : ι → List α) (h : Located M l n s) :
    ∃ t, 0 < t ∧ t ≤ 2 * primitiveCount s ∧ Segment P port pc
      ⟨pc (addr M l n v none),store c port base S⟩
      (encode c M port pc ret base (TM2.stepAux s v S)) t := by
  induction s generalizing n v S with
  | halt =>
    have m := atom c ret inst h v none (store c port base S) (.jump (ret v)) rfl
    exact ⟨1,by decide,by simp [primitiveCount],m⟩
  | goto f =>
    have m := atom c ret inst h v none (store c port base S) (.jump (pc (entry M (f v) v))) rfl
    exact ⟨1,by decide,by simp [primitiveCount],m⟩
  | push i f s ih =>
    have atS := h.next s 1 (by simp only [span]; omega)
      (by intro j _; rw [Nat.add_comm]; rfl)
    obtain ⟨r,pos,fee,m⟩ := push_ticks c ret inst h v base S
    obtain ⟨t,_,cost,tail⟩ := ih v (update S i (f v :: S i)) atS
    exact ⟨r+t,by omega,by rw [primitiveCount]; omega,m.trans tail⟩
  | peek i f s ih =>
    have atS := h.next s 1 (by simp only [span]; omega)
      (by intro j _; rw [Nat.add_comm]; rfl)
    obtain ⟨r,pos,fee,m⟩ := read_ticks (pc := pc) (P := P) c false i v f
      (fun a => pc (addr M l n v a)) (fun w => pc (addr M l (n+1) w none))
      (store c port base S) (S i) (store_at c port base S i)
      (fun a b move e => atom c ret inst h v a b move e)
    rw [if_neg (by decide : ¬ false = true),← store_at c port base S i,update_eq_self] at m
    obtain ⟨t,_,cost,tail⟩ := ih (f v (S i).head?) S atS
    exact ⟨r+t,by omega,by rw [primitiveCount]; omega,m.trans tail⟩
  | pop i f s ih =>
    have atS := h.next s 1 (by simp only [span]; omega)
      (by intro j _; rw [Nat.add_comm]; rfl)
    obtain ⟨r,pos,fee,m⟩ := read_ticks (pc := pc) (P := P) c true i v f
      (fun a => pc (addr M l n v a)) (fun w => pc (addr M l (n+1) w none))
      (store c port base S) (S i) (store_at c port base S i)
      (fun a b move e => atom c ret inst h v a b move e)
    rw [if_pos rfl,← store_update] at m
    obtain ⟨t,_,cost,tail⟩ := ih (f v (S i).head?) (update S i (S i).tail) atS
    exact ⟨r+t,by omega,by rw [primitiveCount]; omega,m.trans tail⟩
  | load f s ih =>
    have atS := h.next s 1 (by simp only [span]; omega)
      (by intro j _; rw [Nat.add_comm]; rfl)
    have m := atom c ret inst h v none (store c port base S)
      (.jump (pc (addr M l (n+1) (f v) none))) rfl
    obtain ⟨t,_,cost,tail⟩ := ih (f v) S atS
    exact ⟨1+t,by omega,by rw [primitiveCount]; omega,m.trans tail⟩
  | branch f a b left right =>
    cases e : f v with
    | true =>
      have atA := h.next a 1 (by simp only [span]; omega)
        (by intro j hj; rw [Nat.add_comm,fetch,if_pos hj])
      have m := atom c ret inst h v none (store c port base S)
        (.jump (pc (addr M l (n+1) v none))) (by simp [dispatch,e])
      obtain ⟨t,_,cost,tail⟩ := left v S atA
      rw [TM2.stepAux,e]
      exact ⟨1+t,by omega,by rw [primitiveCount]; omega,m.trans tail⟩
    | false =>
      have atB := h.next b (span a+1) (by simp only [span]; omega) (by
        intro j _
        rw [show span a+1+j = span a+j+1 by omega,fetch,if_neg (by omega),
          Nat.add_sub_cancel_left])
      have m := atom c ret inst h v none (store c port base S)
        (.jump (pc (addr M l (n+(span a+1)) v none))) (by simp [dispatch,e])
      obtain ⟨t,_,cost,tail⟩ := right v S atB
      rw [TM2.stepAux,e]
      exact ⟨1+t,by omega,by rw [primitiveCount]; omega,m.trans tail⟩

variable {b : ℕ} (bound : ∀ l, primitiveCount (M l) ≤ b)
    (base : Bank k) {x y : State ι α Λ σ}

include inst bound in
theorem step_sim (step : TM2.step M x = some y) :
    ∃ t, 0 < t ∧ t ≤ 2*b ∧ Segment P port pc (encode c M port pc ret base x)
      (encode c M port pc ret base y) t := by
  rcases x with ⟨_|l,v,S⟩
  · cases step
  · cases Option.some.inj step
    obtain ⟨t,ht,le,seg⟩ := stepAux_sim c ret inst base v S (root M l)
    exact ⟨t,ht,le.trans (Nat.mul_le_mul_left _ (bound l)),seg⟩

/-- Keep the caller's exact trace, including a zero-step call. -/
def follow (M : Table ι α Λ σ) (x : State ι α Λ σ) (n : ℕ) :=
  (fun z : Option (State ι α Λ σ) => z.bind (TM2.step M))^[n] (some x)

theorem follow_succ (M : Table ι α Λ σ) (x : State ι α Λ σ) (n : ℕ) :
    follow M x (n+1) = (follow M x n).bind (TM2.step M) :=
  Function.iterate_succ_apply' _ _ _

include inst bound in
theorem run_sim (n : ℕ) (run : follow M x n = some y) :
    ∃ t, n ≤ t ∧ t ≤ 2*b*n ∧ Segment P port pc (encode c M port pc ret base x)
      (encode c M port pc ret base y) t := by
  induction n generalizing y with
  | zero =>
    change some x = some y at run
    cases Option.some.inj run
    exact ⟨0,le_rfl,Nat.zero_le _,Segment.zero⟩
  | succ n ih =>
    rw [follow_succ] at run
    obtain ⟨z,hz,hstep⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨t,le,tc,prior⟩ := ih hz
    obtain ⟨r,h,rc,m⟩ := step_sim c ret inst bound base hstep
    exact ⟨t+r,by omega,by rw [Nat.mul_succ]; omega,prior.trans m⟩

end Run

/-- The mounted return takes no implicit extra instruction. The callee
has not executed the caller's first command at this point. -/
theorem first_return [DecidableEq ι] {b n : ℕ}
    (inst : Installed c M port pc ret P) (disjoint : Separate M pc ret)
    (bound : ∀ l, primitiveCount (M l) ≤ b) (base : Bank k)
    {x y : State ι α Λ σ} (trace : follow M x n = some y) (stop : y.l = none) :
    ∃ t, n ≤ t ∧ t ≤ 2*b*n ∧ Segment P port pc (encode c M port pc ret base x)
      ⟨ret y.var,store c port base y.stk⟩ t ∧
      ∀ j < t, ∀ v, (run P (encode c M port pc ret base x) j).pc ≠ ret v := by
  obtain ⟨t,le,fee,seg⟩ := run_sim c ret inst bound base n trace
  have done : encode c M port pc ret base y = ⟨ret y.var,store c port base y.stk⟩ := by
    simp only [encode,stop,label]
  rw [done] at seg
  refine ⟨t,le,fee,seg,?_⟩
  intro j hj v
  obtain ⟨i,e⟩ := (seg.2.1 j hj).1
  rw [e]; exact disjoint i v

theorem first_halt [DecidableEq ι] {b n : ℕ}
    (disjoint : Separate M pc ret) (bound : ∀ l, primitiveCount (M l) ≤ b)
    (base : Bank k) {x y : State ι α Λ σ} (trace : follow M x n = some y) (stop : y.l = none) :
    let T := program c M port pc ret
    let z := encode c M port pc ret base x
    ∃ t, n ≤ t ∧ t ≤ 2*b*n ∧ run T z t = ⟨ret y.var,store c port base y.stk⟩ ∧
      halted T (run T z t) ∧ ∀ j < t, ¬ halted T (run T z j) := by
  intro T z
  obtain ⟨t,le,fee,seg,_⟩ := first_return c ret (program_installed c M port pc ret)
    disjoint bound base trace stop
  refine ⟨t,le,fee,seg.1,?_,fun j hj => (seg.2.1 j hj).2⟩
  unfold T z
  rw [seg.1]
  exact program_halts c M port pc ret disjoint _ _

/-- Prefix-style callers can keep their own step function (for example
a port refresh shown to be the identity on a native successor). -/
theorem follow_iter [DecidableEq ι] (M : Table ι α Λ σ)
    (f : State ι α Λ σ → State ι α Λ σ) (x : State ι α Λ σ) (n : ℕ)
    (next : ∀ j < n, TM2.step M (f^[j] x) = some (f (f^[j] x))) :
    follow M x n = some (f^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [follow_succ,ih (fun j h => next j (by omega)),Function.iterate_succ_apply']
    exact next n (Nat.lt_succ_self n)

theorem follow_getD [DecidableEq ι] (M : Table ι α Λ σ)
    (x : State ι α Λ σ) (n : ℕ)
    (live : ∀ j < n, ((fun s => (TM2.step M s).getD s)^[j] x).l ≠ none) :
    follow M x n = some ((fun s => (TM2.step M s).getD s)^[n] x) := by
  apply follow_iter
  intro j hj
  specialize live j hj
  generalize ((fun s => (TM2.step M s).getD s)^[j] x) = z at *
  rcases z with ⟨_|l,v,S⟩
  · exact (live rfl).elim
  · rfl

section Physical
set_option synthInstance.maxSize 1024
open FiniteCircuit (lower_run)

/-- The same three groups are reused at each target instruction. -/
def passes (P : Program q 4 k) : ℕ → List (Groups.Group (width q 4 k) (hidden q 4 k))
  | 0 => []
  | n+1 => groups P ++ passes P n

theorem passes_succ (P : Program q 4 k) (n : ℕ) :
    passes P (n+1) = groups P ++ passes P n := rfl

@[simp] theorem passes_length (P : Program q 4 k) (t : ℕ) : (passes P t).length = 3*t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [passes,List.length_append,groups_length,ih]; omega

theorem passes_add (P : Program q 4 k) (a b : ℕ) :
    passes P (a+b) = passes P a ++ passes P b := by
  induction a with
  | zero => simp [passes]
  | succ a ih => rw [Nat.succ_add,passes,ih,passes_succ P a,List.append_assoc]

/-- Thresholds and flags change inside an instruction. Every data
coordinate still holds its literal input until the third group. -/
theorem inside (P : Program q 4 k) (x : Config q 4 k) (r : ℕ) (hr : r < 3)
    (i : Data q k) :
    Groups.run ((groups P).take r) (pack x 0) (regIndex q 4 k (data i)) = values x 0 i := by
  unfold groups pack
  rw [← List.map_take,Circuit.compileLayers_eval,← List.map_take,lower_run]
  simp only [FiniteCircuit.encode,Equiv.symm_apply_apply]
  obtain rfl|rfl|rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  all_goals simp only [layers,List.take_succ_cons,List.take_zero,FiniteCircuit.run,
    thresholdLayer_eval,flagLayer_eval,frame_data]

theorem passes_run (P : Program q 4 k) (x : Config q 4 k) (t : ℕ)
    (active : ∀ j < t, ¬ halted P (run P x j)) :
    Groups.run (passes P t) (pack x 0) = pack (run P x t) 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [passes_add P t 1,passes_succ P 0,show passes P 0 = [] from rfl,List.append_nil,Groups.run_append]
    rw [ih (fun i hi => active i (by omega)),groups_run,run_succ,
      (haltValue_zero _ _).mpr (active t (by omega))]

theorem partial_groups (P : Program q 4 k) (x : Config q 4 k) (t j : ℕ)
    (active : ∀ i < t, ¬ halted P (run P x i)) (hj : j ≤ 3*t) :
    Groups.run ((passes P t).take j) (pack x 0) =
      Groups.run ((groups P).take (j%3)) (pack (run P x (j/3)) 0) := by
  by_cases eq : j = 3*t
  · rw [List.take_of_length_le (by rw [passes_length]; omega),passes_run P x t active,
      show j/3 = t by omega,show j%3 = 0 by omega]
    rfl
  have low : j/3 < t := by omega
  have cut : t = j/3 + ((t-j/3-1)+1) := by omega
  have split : passes P t = passes P (j/3) ++ (groups P ++ passes P (t-j/3-1)) := by
    conv => lhs; rw [cut,passes_add,passes_succ P (t-j/3-1)]
  rw [split,List.take_append,passes_length,List.take_of_length_le
    (show (passes P (j/3)).length ≤ j by rw [passes_length]; omega),
    show j-3*(j/3) = j%3 by omega,List.take_append_of_le_length
      (show j%3 ≤ (groups P).length by rw [groups_length]; omega),Groups.run_append]
  rw [passes_run P x _ (fun i hi => active i (by omega))]

/-- Complete and partial passes, including every bypassed stack, in
the embedding chosen by the caller. The stack on the right is the
actual list of target digits, before its real encoding. -/
theorem Segment.physical (seg : Segment P port pc x y t) :
    Groups.run (passes P t) (pack x 0) = pack y 0 ∧
    ∀ j ≤ 3*t,
      let z := Groups.run ((passes P t).take j) (pack x 0)
      (∀ i, |z i| ≤ 1) ∧ z (regIndex q 4 k carrier) = 1 ∧
      (∀ a, z (regIndex q 4 k (data a)) = values (run P x (j/3)) 0 a) ∧
      (∀ i, (∀ u, port u ≠ i) → z (regIndex q 4 k (data (stack i))) =
        Stack.encode (x.stacks i)) ∧
      (j < 3*t → ∃ a, (run P x (j/3)).pc = pc a) := by
  have active (i) (hi : i < t) := (seg.2.1 i hi).2
  refine ⟨by rw [passes_run P x t active,seg.1],?_⟩
  intro j hj
  rw [partial_groups P x t j active hj]
  intro z
  obtain ⟨size,carry⟩ := prefix_properties P (run P x (j/3)) 0 (by simp) (j%3)
  have data_eq := inside P (run P x (j/3)) (j%3) (by omega)
  refine ⟨size,carry,data_eq,?_,fun h => (seg.2.1 (j/3) (by omega)).1⟩
  intro i off
  rw [show z (regIndex q 4 k (data (stack i))) = _ from data_eq (stack i)]
  change Stack.encode ((run P x (j/3)).stacks i) = _
  rw [seg.2.2 _ (by omega) _ off]

theorem groups_sim [DecidableEq ι] {b n : ℕ} (inst : Installed c M port pc ret P)
    (bound : ∀ l, primitiveCount (M l) ≤ b) (base : Bank k)
    {a z : State ι α Λ σ} (trace : follow M a n = some z) :
    let x := encode c M port pc ret base a
    let y := encode c M port pc ret base z
    ∃ t, n ≤ t ∧ t ≤ 2*b*n ∧ Segment P port pc x y t ∧
      (passes P t).length = 3*t ∧ (passes P t).length ≤ 6*b*n ∧
      Groups.run (passes P t) (pack x 0) = pack y 0 ∧
      ∀ j ≤ 3*t,
        let r := Groups.run ((passes P t).take j) (pack x 0)
        (∀ i, |r i| ≤ 1) ∧ r (regIndex q 4 k carrier) = 1 ∧
        (∀ d, r (regIndex q 4 k (data d)) = values (run P x (j/3)) 0 d) ∧
        (∀ i, (∀ u, port u ≠ i) → r (regIndex q 4 k (data (stack i))) =
          Stack.encode (base i)) ∧
        (j < 3*t → ∃ l, (run P x (j/3)).pc = pc l) := by
  intro x y
  obtain ⟨t,le,fee,seg⟩ := run_sim c ret inst bound base n trace
  obtain ⟨finish,parts⟩ := seg.physical
  refine ⟨t,le,fee,seg,passes_length P t,?_,finish,?_⟩
  · rw [passes_length]
    rw [Nat.mul_assoc] at fee ⊢
    omega
  intro j hj
  obtain ⟨size,carry,data_eq,kept,inside_pc⟩ := parts j hj
  refine ⟨size,carry,data_eq,?_,inside_pc⟩
  intro i off
  exact (kept i off).trans (congrArg Stack.encode (store_away c port base a.stk i off))

end Physical

/- Canonical disjoint addresses require no extra stacks. The type of
the control does not depend on the numbers being processed. -/
section Canonical
variable [Fintype ι] [Fintype Λ] [Fintype σ] (M : Table ι α Λ σ)

abbrev states := Fintype.card (PC M ⊕ σ)

noncomputable def lanes (ι : Type) [Fintype ι] : ι ↪ Fin (Fintype.card ι) :=
  (Fintype.equivFin ι).toEmbedding

noncomputable def labels : PC M ↪ Fin (states M) :=
  Embedding.inl.trans (Fintype.equivFin (PC M ⊕ σ)).toEmbedding

noncomputable def returns : σ ↪ Fin (states M) :=
  Embedding.inr.trans (Fintype.equivFin (PC M ⊕ σ)).toEmbedding

omit [Fintype ι] in
theorem apart : Separate M (labels M) (returns M) := by
  intro i v h
  cases (Fintype.equivFin (PC M ⊕ σ)).injective
    (show Fintype.equivFin _ (Sum.inl i) = Fintype.equivFin _ (Sum.inr v) from h)

noncomputable def standalone : Program (states M) 4 (Fintype.card ι) :=
  program c M (lanes ι) (labels M) (returns M)

theorem standalone_installed :
    Installed c M (lanes ι) (labels M) (returns M) (standalone c M) :=
  program_installed c M (lanes ι) (labels M) (returns M)

/-- On the isolated table the final control determines the whole
register, including flags that are not part of the output word. -/
theorem standalone_first [DecidableEq ι] {n b : ℕ} (bound : ∀ l, primitiveCount (M l) ≤ b)
    {x y : State ι α Λ σ} (trace : follow M x n = some y) (stop : y.l = none) :
    let T := standalone c M
    let z := encode c M (lanes ι) (labels M) (returns M) (fun _ => []) x
    ∃ t, n ≤ t ∧ t ≤ 2*b*n ∧ halted T (run T z t) ∧
      (∀ j < t, ¬ halted T (run T z j)) ∧
      (∀ v, (run T z t).pc = returns M v ↔ y.var = v) ∧
      ∀ i, (run T z t).stacks (lanes ι i) = wire c (y.stk i) := by
  intro T z
  obtain ⟨t,lo,hi,last,halt,early⟩ :=
    first_halt c (returns M) (port := lanes ι) (apart M) bound (fun _ => []) trace stop
  refine ⟨t,lo,hi,halt,early,?_,?_⟩
  · intro v
    unfold T z standalone
    rw [last]
    exact (returns M).injective.eq_iff
  · intro i
    unfold T z standalone
    rw [last]
    exact store_at c (lanes ι) (fun _ => []) y.stk i

end Canonical

end Coconut.NativeStackCompiler
