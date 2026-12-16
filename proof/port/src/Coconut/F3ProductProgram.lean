import Coconut.F3PhysicalClock
import Coconut.F3SignedCell
import Coconut.F3Denominator
import Coconut.F3Stash
import Coconut.F3SupplyExit
import Coconut.F3RowChain
import Coconut.F3DualReturn

/-! Physical product-table construction for the 145-page draft, F.2–F.3.
The controller and its arithmetic cells run on one parallel table. The
separator write belongs to the caller, including for a zero-length limb.
All time indices here count table instructions unless scaled by three. -/

namespace Coconut.F3ProductProgram

open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod)
open ExecutedPrice.RealClock (Marks)
open ExecutedPrice.RealClock.Scan
open ProductCell (Word)
open ProductPass (PC control)
open Inlet (Tape)
open F3SignedCell (bits bits_eq)
open ParallelStore (next Short)
open C7R6StackTable (halted)

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
variable {D n m : ℕ} {P : Host D} {A : Aux D}
abbrev Bank := F3SignedCell.Bank

structure Mounted (P : Host D) (A : Aux D) : Prop where
  scan : Installed P
  cell : F3SignedCell.Installed P
  multiply : F3SignedCell.OnProd P A

theorem mounted (P : Host D) (A : Aux D) (ins : F3SignedCell.Installed P) :
    Mounted (table P A) A := by
  let U := ExecutedPrice.RealClock.Front.stage
    (ExecutedPrice.RealClock.Front.back (ExecutedPrice.RealClock.Load.attach
      (ExecutedPrice.RealClock.Dual.tagged (attach P))))
  exact ⟨installed P A,ins.inherit_rows (multiplier_out P A)
    (fun _ _ _ => internal P A (by omega) (by omega)),(FrontSpace.installed U A).2⟩

theorem ready (P : Host D) (A : Aux D) {H : ℕ} (old : Short P H) :
    Mounted (table (F3SignedCell.attach P) A) A ∧
    Short (table (F3SignedCell.attach P) A) (max 2 H) := by
  refine ⟨mounted _ A (F3SignedCell.installed P),?_⟩
  simpa only [show max 2 (max 2 H) = max 2 H by omega] using short (F3SignedCell.short old) A

variable {b : Bank} {src arch : Tape} {t dst : ProductSweep.Tape}
    {last : Bool} {a x low old w : Word}

def dispatch (D : ℕ) (b : Bank) (src arch : Tape) (t dst : ProductSweep.Tape)
    (last : Bool) (a x low old : Word) :=
  pos b (enter D) (call src arch t dst last a x low old)

theorem reserved (blank : free b) (v : Local) (i : Fin k)
    (h : (94 ≤ i.val ∧ i.val ≤ 97) ∨ i.val = 102 ∨
      (105 ≤ i.val ∧ i.val ≤ 109) ∨ i.val = 125) : file b v i = [] := by
  refine (away b v ?_).trans (blank i (by omega) (by omega))
  intro j e
  have eq := congrArg Fin.val e
  rw [← eq] at h
  cases j <;> revert h <;> decide

theorem arguments (D : ℕ) (blank : free b) (src arch : Tape) (t dst : ProductSweep.Tape)
    (last : Bool) (a x low old : Word) :
    let z := dispatch D b src arch t dst last a x low old
    F3SignedCell.Ready z.stacks F3SignedCell.plain [] ∧
    F3SignedCell.input D z.stacks a x low old = z := by
  intro z
  let v := call src arch t dst last a x low old
  refine ⟨⟨reserved blank v _ (by decide),at_port b v .kind,at_port b v .sign,
    fun i il ih => reserved blank v i (by omega),reserved blank v _ (by decide)⟩,
    F3SignedCell.input_eq z a x low old rfl ?_⟩
  intro i
  rw [bits_eq]
  fin_cases i
  · exact at_port b v .a
  · exact at_port b v .x
  · exact at_port b v .low
  · exact at_port b v .old
  · exact at_port b v .out
  · exact reserved blank v 94 (by decide)
  · exact reserved blank v 95 (by decide)
  · exact reserved blank v 96 (by decide)
  · exact reserved blank v 97 (by decide)

theorem returned {y : Cfg D} (blank : free b)
    (h : F3SignedCell.Returned y (dispatch D b src arch t dst last a x low old).stacks
      F3SignedCell.plain a x low false w) :
    y = pos b (pc D .write) (back src arch t dst last a x low w) := by
  let v := call src arch t dst last a x low old
  let u := back src arch t dst last a x low w
  suffices equal : y.stacks = file b u by
    have tag : y.pc = pc D .write := h.pc
    rw [← show (⟨y.pc,y.stacks⟩ : Cfg D) = y from rfl,tag,equal]
    rfl
  funext i
  by_cases hit : ∃ l, port l = i
  · obtain ⟨l,rfl⟩ := hit
    rw [at_port]
    cases l
    · exact (h.keep _ (by unfold F3SignedCell.outer; decide)).trans (at_port b v .src)
    · exact (h.keep _ (by unfold F3SignedCell.outer; decide)).trans (at_port b v .arch)
    · exact (h.keep _ (by unfold F3SignedCell.outer; decide)).trans (at_port b v .tab)
    · exact h.left.trans (bits_eq a)
    · exact h.node.trans (bits_eq x)
    · exact h.low.trans (bits_eq low)
    · exact h.reset _ (by decide)
    · exact h.result.trans (bits_eq w)
    · exact (h.keep _ (by unfold F3SignedCell.outer; decide)).trans (at_port b v .dst)
    · exact (h.keep _ (by unfold F3SignedCell.outer; decide)).trans (at_port b v .last)
    · exact h.reset _ (by decide)
    · exact h.reset _ (by decide)
  rw [away _ _ (not_exists.mp hit)]
  by_cases ext : F3SignedCell.outer i
  · exact (h.keep i ext).trans (away _ v (not_exists.mp hit))
  have miss (l : Lane) : (port l).val ≠ i.val := fun e => hit ⟨l,Fin.ext e⟩
  have h₁ : 89 ≠ i.val := miss .a
  have h₂ : 90 ≠ i.val := miss .x
  have h₃ : 91 ≠ i.val := miss .low
  have h₄ : 93 ≠ i.val := miss .out
  unfold F3SignedCell.outer at ext
  exact (h.reset i (by omega)).trans (blank i (by omega) (by omega)).symm

/-! Every issued instruction is active. The interval stops before the
D+10008 continuation. Outside the scanner and the arithmetic windows,
even an unfinished multiplication leaves the full bank unchanged. -/

def frozen (i : Fin k) : Prop := F3SignedCell.outer i ∧ ∀ l, port l ≠ i

def active (D : ℕ) (i : Fin (q D)) := i ∈ Set.range (pc D) ∨ F3SignedCell.internal D i

theorem active.range {i : Fin (q D)} (h : active D i) :
    D < i.val ∧ i.val ≠ D+2 ∧ i.val ≠ D+3 ∧ i ≠ exit D := by
  suffices D < i.val ∧ i.val ≠ D+2 ∧ i.val ≠ D+3 ∧ i.val ≠ D+10008 by
    exact ⟨this.1,this.2.1,this.2.2.1,fun e => this.2.2.2 (congrArg Fin.val e)⟩
  rcases h with ⟨t,rfl⟩|h
  · change D < D+offset t ∧ D+offset t ≠ D+2 ∧ D+offset t ≠ D+3 ∧ D+offset t ≠ D+10008
    have := limits t
    omega
  unfold F3SignedCell.internal at h
  omega

structure Interval (P : Host D) (u v : Cfg D) (n : ℕ) : Prop where
  last : (next P)^[n] u = v
  live : ∀ i<n, active D ((next P)^[i] u).pc ∧ ¬ halted P.control ((next P)^[i] u)
  save : ∀ i≤n, ∀ j, frozen j → ((next P)^[i] u).stacks j = u.stacks j

variable {u v z : Cfg D}

theorem of_scan (h : Run P u v n) : Interval P u v n :=
  ⟨h.last,fun i hi => ⟨.inl (h.live i hi).1,(h.live i hi).2⟩,
    fun i hi j off => h.save i hi j off.2⟩

theorem of_cell (h : F3SignedCell.Interval P u v n) : Interval P u v n :=
  ⟨h.last,fun i hi => ⟨.inr (h.live i hi).1,(h.live i hi).2⟩,
    fun i hi j off => h.save i hi j off.1⟩

theorem Interval.join (g : Interval P u v m) (f : Interval P v z n) :
    Interval P u z (m+n) := by
  have eq (i : ℕ) : (next P)^[m+i] u = (next P)^[i] v := by
    rw [Nat.add_comm,Function.iterate_add_apply,g.last]
  refine ⟨(eq _).trans f.last,?_,?_⟩
  · intro i hi
    by_cases h : i<m
    · exact g.live i h
    rw [← Nat.add_sub_of_le (le_of_not_gt h),eq]
    exact f.live _ (by omega)
  · intro i hi j off
    by_cases h : i<m
    · exact g.save i h.le j off
    rw [← Nat.add_sub_of_le (le_of_not_gt h),eq]
    have hold := g.save _ le_rfl j off
    rw [g.last] at hold
    exact (f.save _ (by omega) j off).trans hold

theorem Interval.physical (h : Interval P u v n) :
    ParallelStore.Walk P (fun i => (next P)^[i] u) n ∧
    (ParallelStore.steps P n).length = 3*n ∧
    Groups.run (ParallelStore.steps P n) (C7R6StackTable.pack u 0) = C7R6StackTable.pack v 0 ∧
    ∀ i<n, ((next P)^[i] u).pc ≠ exit D ∧
      ((next P)^[i] u).pc.val ≠ D+2 ∧ ((next P)^[i] u).pc.val ≠ D+3 := by
  have walk : ParallelStore.Walk P (fun i => (next P)^[i] u) n :=
    fun i hi => ⟨(Function.iterate_succ_apply' _ _ _).symm,(h.live i hi).2⟩
  refine ⟨walk,ParallelStore.length _ _,(ParallelStore.physical walk).1.trans
    (congrArg (fun y => C7R6StackTable.pack y 0) h.last),?_⟩
  intro i hi
  obtain ⟨_,h₂,h₃,he⟩ := (h.live i hi).1.range
  exact ⟨he,h₂,h₃⟩

def splice (σ τ : ℕ → ℕ) (n i : ℕ) :=
  if i < n then σ i else σ n + τ (i-n)

theorem splice.left {σ τ : ℕ → ℕ} (h : τ 0 = 0) {i : ℕ} (hi : i ≤ n) :
    splice σ τ n i = σ i := by
  rcases hi.eq_or_lt with rfl|lt
  · simp [splice,h]
  simp only [splice,if_pos lt]

theorem splice.right (σ τ : ℕ → ℕ) (n i : ℕ) :
    splice σ τ n (n+i) = σ n + τ i := by
  simp [splice]

theorem splice.marks {σ τ : ℕ → ℕ} (h : τ 0 = 0)
    (l : Marks σ m 16) (r : Marks τ n 16) : Marks (splice σ τ m) (m+n) 16 := by
  constructor
  intro i hi
  by_cases e : i<m
  · rw [splice.left h e.le,splice.left h e]
    exact l.step i e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
  rw [Nat.add_assoc,splice.right,splice.right]
  have := r.step j (by omega)
  omega

variable {p r s : PC} {σ τ : ℕ → ℕ}

/-- At every write observed by the original clock, the very same PC and
full stack data are present. The observed update takes one instruction. -/
structure Trace (P : Host D) (b : Bank) (p : PC) (n : ℕ) (r : PC) (τ : ℕ → ℕ) : Prop where
  source : Walk control p n r
  zero : τ 0 = 0
  marks : Marks τ n 16
  run : Interval P (state b D p) (state b D r) (τ n)
  written : ∀ i<n, ∀ v, Walk control p i v → WriteClock.commit v = true →
    (next P)^[τ i] (state b D p) = state b D v ∧ τ (i+1) = τ i+1

theorem rest {α : Type} {F : α → Request α} {p r s : α}
    (a : Walk F p m r) (all : Walk F p n s) (le : m ≤ n) : Walk F r (n-m) s := by
  induction a generalizing n with
  | refl => exact all
  | next e _ ih =>
    cases all with
    | refl => omega
    | next e' tail =>
      cases Request.tick.inj (e.symm.trans e')
      rw [Nat.add_sub_add_right]
      exact ih tail (by omega)

theorem Trace.join (l : Trace P b p m r σ) (h : Trace P b r n s τ) :
    Trace P b p (m+n) s (splice σ τ m) := by
  refine ⟨Inlet.join l.source h.source,(splice.left h.zero (Nat.zero_le m)).trans l.zero,
    splice.marks h.zero l.marks h.marks,?_,?_⟩
  · rw [splice.right]
    exact l.run.join h.run
  intro i hi v pre atWrite
  by_cases early : i < m
  · rw [splice.left h.zero early.le,splice.left h.zero early]
    exact l.written i early v pre atWrite
  have le : m ≤ i := le_of_not_gt early
  have a := rest l.source pre le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left] at a
  obtain ⟨atTime,len⟩ := h.written j (by omega) v a atWrite
  rw [Nat.add_assoc,splice.right,splice.right,Nat.add_comm (σ m) (τ j),
    Function.iterate_add_apply,l.run.last,atTime]
  exact ⟨rfl,by omega⟩

theorem Trace.one (step : control p = .tick r)
    (physical : Run P (state b D p) (state b D r) 1) : Trace P b p 1 r id := by
  refine ⟨.next step .refl,rfl,⟨fun i _ => ⟨Nat.lt_succ_self i,by simp⟩⟩,of_scan physical,?_⟩
  intro i hi v pre _
  obtain rfl : i=0 := by omega
  cases pre
  exact ⟨rfl,rfl⟩

theorem no_write {c d : ProductCell.State} {i : ℕ}
    (steps : Walk ProductCell.request c n d)
    (pre : Walk control (.sweep src arch (.cell last t dst c)) i p) (le : i ≤ n) :
    WriteClock.commit p = false := by
  induction steps generalizing i with
  | refl =>
    obtain rfl : i=0 := by omega
    cases pre
    rfl
  | @next c e d n step _ ih =>
    cases pre with
    | refl => rfl
    | next h tail =>
      have edge : ProductPass.control (.sweep src arch (.cell last t dst c)) =
          .tick (.sweep src arch (.cell last t dst e)) := by
        simp only [ProductPass.control,ProductSweep.step,step]
      cases Request.tick.inj (edge.symm.trans h)
      exact ih tail (by omega)

theorem arithmetic (host : Mounted P A) (blank : free b)
    (steps : Walk ProductCell.request (ProductCell.start a x low old) n
      (.add a x low (.done false w))) (src arch : Tape) (t dst : ProductSweep.Tape)
    (last : Bool) :
    let y := dispatch D b src arch t dst last a x low old
    ∃ τ, F3SignedCell.Receipt P A y.stacks F3SignedCell.plain a x low old n false w τ ∧
      Trace P b (.sweep src arch (.cell last t dst (ProductCell.start a x low old))) n
        (.sweep src arch (.cell last t dst (.add a x low (.done false w)))) τ := by
  intro y
  obtain ⟨h,eq⟩ := arguments D blank src arch t dst last a x low old
  obtain ⟨τ,g⟩ := F3SignedCell.product_parallel host.multiply host.cell y.stacks h steps
  refine ⟨τ,g,ProductPass.sweep src arch (ProductSweep.lift last t dst steps),
    g.zero,⟨g.inc⟩,?_,?_⟩
  · have out := returned blank g.result
    have path := of_cell g.run
    change F3SignedCell.input D y.stacks a x low old = y at eq
    rw [eq,out] at path
    exact path
  intro i hi v pre h
  rw [no_write steps pre hi.le] at h
  contradiction

/-! At the dispatch boundary the scanner can only have made a fresh
call. In particular no intermediate copy state may be entered externally. -/

def caller : PC → Prop
  | .sweep _ _ y => outer y
  | _ => True

inductive Boundary : PC → Prop where
  | regular {p : PC} (h : caller p) : Boundary p
  | start (src arch : Tape) (last : Bool) (t dst : ProductSweep.Tape) (a x low old : Word) :
      Boundary (.sweep src arch (.cell last t dst (ProductCell.start a x low old)))

theorem next_sweep {y z : ProductSweep.State} (st : ProductSweep.step y = .tick z)
    (regular : outer y) (src arch : Tape) : Boundary (.sweep src arch z) := by
  cases y with
  | read a x old t low dst =>
    cases t with
    | nil => cases st; exact .start ..
    | cons g t =>
      cases g <;> cases st
      · exact .start ..
      · exact .regular trivial
  | cell last t dst c =>
    cases c <;> try contradiction
    rename_i a x low u
    cases u <;> try contradiction
    rename_i z w
    cases z <;> try contradiction
    cases st
    exact .regular trivial
  | emit last a x low t dst w =>
    cases w <;> cases last <;> cases low <;> cases t <;> cases st <;> exact .regular trivial
  | rewind a x t y dst =>
    cases t with
    | nil => cases y <;> cases st <;> exact .regular trivial
    | cons g t => cases g <;> cases st <;> exact .regular trivial
  | send _ _ _ y _ => cases y <;> cases st <;> exact .regular trivial
  | ready => cases st
  | fault => cases st; exact .regular trivial

theorem step (b : Bank) (ins : Installed P) (reg : caller p) (st : control p = .tick r)
    (ok : ¬ WriteClock.dead r) :
    Run P (state b D p) (state b D r) 1 ∧ Boundary r := by
  cases p with
  | openRow src arch t =>
    cases src with
    | nil =>
      cases st
      exact ⟨issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl),.regular trivial⟩
    | cons g t =>
      rw [ProductPass.control] at st
      split at st <;> cases st
      · exact ⟨issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl),.regular trivial⟩
      exact (ok trivial).elim
  | take src arch t a x =>
    cases src with
    | nil => cases st; exact (ok trivial).elim
    | cons g t =>
      fin_cases g <;> cases st
      · cases x <;> exact ⟨issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl),.regular trivial⟩
      · cases x <;> exact ⟨issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl),.regular trivial⟩
      · exact (ok trivial).elim
      exact ⟨issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl),.regular trivial⟩
  | sweep src arch y =>
    rw [ProductPass.control] at st
    split at st
    · rename_i z e
      cases st
      have safe : z ≠ .fault := by rintro rfl; exact ok trivial
      exact ⟨sweep_step b ins src arch e safe reg,next_sweep e reg src arch⟩
    · rename_i a x t e
      cases st
      have same : y = .ready a x t := by
        cases y <;> simp [ProductSweep.step] at e
        all_goals try split at e
        all_goals simp_all
      subst y
      exact ⟨issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl),.regular trivial⟩
    · cases st
      exact (ok trivial).elim
  | release src arch t a x =>
    cases a <;> cases x <;> cases st <;> try exact (ok trivial).elim
    all_goals exact ⟨issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl),.regular trivial⟩
  | restore src arch t =>
    cases arch <;> cases st <;>
      exact ⟨issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl),.regular trivial⟩
  | done => cases st
  | fault => cases st; exact (ok trivial).elim

theorem cut {out : PC} (endp : SignedCuts.Ended control out)
    (all : Walk control
      (.sweep src arch (.cell last t dst (ProductCell.start a x low old))) n out) :
    ∃ i w j, 0 < i ∧ n = i + j ∧
      Walk ProductCell.request (ProductCell.start a x low old) i
        (.add a x low (.done false w)) ∧
      Walk control (.sweep src arch (.cell last t dst (.add a x low (.done false w)))) j out := by
  obtain ⟨i,w,h,_⟩ := ProductCell.run a x low old
    (f := a.length+x.length) (b := a.length+x.length+low.length+old.length)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have block := ProductPass.sweep src arch (ProductSweep.lift last t dst h)
  obtain ⟨j,hj,g⟩ := SignedCuts.cut block all endp
  refine ⟨i,w,j,?_,hj,h,g⟩
  cases i with
  | zero => unfold ProductCell.start at h; cases h
  | succ i => exact Nat.succ_pos i

/-- Execute the complete successful walk. The operand width used to
establish termination of the arithmetic subpath never enters the table. -/
theorem realize (host : Mounted P A) (blank : free b) {nodes : Tape}
    {tab : ProductSweep.Tape} (start : Boundary p)
    (all : Walk control p n (.done nodes tab)) :
    ∃ τ, Trace P b p n (.done nodes tab) τ := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    cases start with
    | regular reg =>
      cases all with
      | refl =>
        exact ⟨id,.refl,rfl,⟨by intro i hi; omega⟩,
          ⟨rfl,by intro i hi; change i < 0 at hi; omega,by
            intro i hi j _
            obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
            rfl⟩,by intro i hi; omega⟩
      | @next p r _ m e tail =>
        have ok := (WriteClock.traced tail (by simp [WriteClock.dead])).1
        obtain ⟨go,nextB⟩ := step b host.scan reg e ok
        obtain ⟨τ,done⟩ := ih m (by omega) nextB tail
        have full := (Trace.one e go).join done
        rw [Nat.add_comm 1] at full
        exact ⟨_,full⟩
    | start src arch last t dst a x low old =>
      obtain ⟨i,w,j,pos,rfl,h,tail⟩ := cut (fun _ => by simp [ProductPass.control]) all
      obtain ⟨τ,_,cell⟩ := arithmetic host blank h src arch t dst last
      obtain ⟨ρ,done⟩ := ih j (by omega) (p:=.sweep src arch (.cell last t dst (.add a x low (.done false w))))
        (.regular trivial) tail
      exact ⟨_,cell.join done⟩

/-! Peel the source run from the resident result. The initial row head
has no incoming tick from another row. A later pair can reach such a
head only by a request, outside the given tick walk. -/
variable {model : ℕ} {eps K : ℚ} {C : FactorLoop.Constants}
  {acc : Tape} {input : Inlet.Port} {tab : ProductSweep.Tape}

theorem no_head (y : FactorLoop.PC) (u : FactorLoop.Carry) :
    FactorLoop.fetch y ≠ .tick (.head C u) := by
  intro h
  rw [FactorLoop.fetch.eq_def] at h
  split at h <;> try split at h
  all_goals cases h

theorem row_root {y : Supply.PC} {u : FactorLoop.Carry}
    (h : Walk (Resident.fetch model eps K) (.rows y) n (.rows (.rows acc (.head C u)))) :
    n = 0 ∧ y = .rows acc (.head C u) := by
  induction n generalizing y with
  | zero =>
    cases h
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases h with
    | next edge tail =>
      rw [Resident.fetch] at edge
      split at edge <;> try contradiction
      rename_i f he
      cases edge
      obtain ⟨_,rfl⟩ := ih tail
      rw [Supply.fetch.eq_def] at he
      split at he <;> try split at he
      all_goals cases he
      rename_i eq
      exact (no_head _ _ eq).elim

theorem closed {p : PC} (h : ProductPass.control p = .close (.done src tab)) :
    p = .done src tab := by
  rw [ProductPass.control.eq_def] at h
  split at h <;> try contradiction
  all_goals try split at h
  all_goals first | contradiction | cases h; rfl

theorem peel {c : FactorLoop.Constants} {a scale weights : Tape}
    (all : Walk (Resident.fetch model eps K) (.table c a scale weights p) n
      (.rows (Supply.load C acc input tab))) :
    ∃ j, n = j+1 ∧ c=C ∧ a=acc ∧ scale=input.scale ∧ weights=input.weights ∧
      Walk ProductPass.control p j (.done input.nodes tab) := by
  induction n generalizing p with
  | zero => cases all
  | succ n ih =>
    cases all with
    | next e tail =>
      rw [Resident.fetch] at e
      split at e
      · rename_i v h
        cases e
        obtain ⟨j,eq,hc,ha,hs,hw,rest⟩ := ih tail
        exact ⟨j+1,by omega,hc,ha,hs,hw,.next h rest⟩
      · rename_i src t h
        cases e
        have done := closed h
        subst p
        cases input
        obtain ⟨rfl,same⟩ := row_root tail
        unfold Supply.load FactorLoop.load at same
        cases same
        exact ⟨0,rfl,rfl,rfl,rfl,rfl,.refl⟩
      · cases e
        obtain ⟨_,_,_,_,_,_,bad⟩ := ih tail
        exact ((WriteClock.traced bad (by simp [WriteClock.dead])).1 trivial).elim

open ExecutedPrice.RealClock.Front (headPC jump)
open ProductSweep (tape)

/-- One last instruction changes control from the restored table to
the first row. The accumulator and the round are already resident. -/
def route (P : Host D) : Host D where
  code i := if i = exit D then fun _ => some (jump D false) else P.code i

def Wired (P : Host D) := P.code (exit D) = fun _ => some (jump D false)

theorem route_keep (P : Host D) {i : Fin (q D)} (h : i ≠ exit D) :
    (route P).code i = P.code i := by simp only [route,if_neg h]

theorem route_short {H : ℕ} (h : Short P H) : Short (route P) H := by
  intro b j
  by_cases hit : b.1 = exit D
  · simp only [ParallelStore.edit,ParallelStore.decode,route,if_pos hit,jump]
    exact Nat.zero_le _
  simpa only [ParallelStore.edit,ParallelStore.decode,route_keep P hit] using h b j

theorem wired (P : Host D) (A : Aux D) (ins : Wired P) : Wired (table P A) := by
  unfold Wired
  rw [signed_return P A (i:=exit D) (by change D+10001 ≤ D+10008; omega)
    (by change D+10008 ≤ D+10009; omega)]
  exact ins

theorem routed (P : Host D) : Wired (F3SignedCell.attach (route P)) := by
  have keep : (F3SignedCell.attach (route P)).code (exit D) = (route P).code (exit D) := by
    apply F3SignedCell.untouched
    rintro t e
    have h := F3SignedCell.internal_label D t
    rw [e] at h
    have : (exit D).val = D+10008 := rfl
    unfold F3SignedCell.internal at h
    omega
  unfold Wired
  rw [keep]
  simp only [route,if_true]

theorem route_ready (P : Host D) (A : Aux D) {H : ℕ} (h : Short P H) :
    let T := table (F3SignedCell.attach (route P)) A
    Mounted T A ∧ Wired T ∧ Short T (max 2 H) ∧
    ∀ i : Fin (q D), i.val < D → T.code i = P.code i := by
  intro T
  obtain ⟨ins,price⟩ := ready _ A (route_short h)
  have keep (i : Fin (q D)) (off : ¬ F3SignedCell.internal D i) :
      (F3SignedCell.attach (route P)).code i = (route P).code i := by
    apply F3SignedCell.untouched
    rintro j rfl
    exact off (F3SignedCell.internal_label D j)
  refine ⟨ins,wired _ _ (routed P),price,?_⟩
  · intro i hi
    have ne : i ≠ exit D := by
      intro e
      have : i.val = D+10008 := congrArg Fin.val e
      omega
    exact (earlier _ A i hi).trans ((keep i (by unfold F3SignedCell.internal; omega)).trans
      (route_keep _ ne))

def updated (b : Bank) (tab : ProductSweep.Tape) : Bank :=
  Function.update b 169 (tab.map ProductInit.cell)

def head (D : ℕ) (b : Bank) (tab : ProductSweep.Tape) : Cfg D :=
  ⟨headPC D false,updated b tab⟩

theorem final_file (blank : free b) (nodes : b 9 = src) (tab : ProductSweep.Tape) :
    state b D (.done src tab) = (⟨exit D,updated b tab⟩ : Cfg D) := by
  unfold updated
  apply congrArg (C7R6StackTable.Config.mk (exit D))
  funext i
  change file b (plain src [] tab [] []) i = Function.update b (port .tab) _ i
  by_cases on : ∃ l, port l = i
  · obtain ⟨l,rfl⟩ := on
    rw [at_port]
    by_cases e : l=.tab
    · subst l
      symm
      exact Function.update_self _ _ _
    rw [Function.update_of_ne (port.injective.ne e)]
    symm
    cases l <;> first | exact nodes | contradiction | exact blank _ (by decide) (by decide)
  have off : ∀ l, port l ≠ i := fun l h => on ⟨l,h⟩
  rw [away _ _ off,Function.update_of_ne (Ne.symm (off .tab))]

theorem last_step (ins : Wired P) (blank : free b) (nodes : b 9 = src)
    (tab : ProductSweep.Tape) :
    next P (state b D (.done src tab)) = head D b tab ∧
      ¬ halted P.control (state b D (.done src tab)) := by
  rw [final_file blank nodes]
  obtain ⟨st,live,_⟩ := ParallelStore.write_at (b:=updated b tab)
    (congrFun ins (fun i => ((updated b tab) i).head?))
  exact ⟨st,live⟩

/-- The clock origin is the actual D.3 return. The initial table write
and the final jump to the row controller each occur exactly once. -/
def clock (j : ℕ) (τ : ℕ → ℕ) (n : ℕ) (i : ℕ) :=
  j + splice id (splice τ id n) 1 i

theorem clock_spec {τ : ℕ → ℕ} (zero : τ 0 = 0) (steps : Marks τ n 16) (j : ℕ) :
    clock j τ n 0 = j ∧ clock j τ n 1 = j+1 ∧
    (∀ i≤n, clock j τ n (1+i) = j + (1+τ i)) ∧
    clock j τ n (1+(n+1)) = j + (1+τ n+1) ∧
    Marks (clock j τ n) (1+(n+1)) 16 := by
  have one : Marks id 1 16 := ⟨by intro i _; simp⟩
  have z : splice τ id n 0 = 0 := (splice.left rfl (Nat.zero_le _)).trans zero
  have st := splice.marks z one (splice.marks rfl steps one)
  have atIndex (i : ℕ) (hi : i≤n) : clock j τ n (1+i) = j + (1+τ i) := by
    rw [clock,splice.right,splice.left rfl hi]
    rfl
  refine ⟨by simp [clock,splice],by simpa [zero] using atIndex 0 (Nat.zero_le _),
    atIndex,?_,?_⟩
  · rw [clock,splice.right,splice.right]
    simp only [id_eq,Nat.add_assoc]
  constructor
  intro i hi
  unfold clock
  have := st.step i hi
  omega

def firstPC (nodes : Tape) : PC := .openRow nodes [] (tape [[true]])

structure Product (P : Host D) (c : Cfg D) (input : Inlet.Port) (tab : ProductSweep.Tape)
    (n : ℕ) (τ : ℕ → ℕ) : Prop where
  trace : Trace P c.stacks (firstPC input.nodes) n (.done input.nodes tab) τ
  init : next P c = state c.stacks D (firstPC input.nodes)
  atExit : (next P)^[1+τ n] c = state c.stacks D (.done input.nodes tab)
  reached : (next P)^[1+τ n+1] c = head D c.stacks tab
  path : ParallelStore.Walk P (fun i => (next P)^[i] c) (1+τ n+1)
  first : ∀ i < 1+τ n+1, let l := ((next P)^[i] c).pc
    (∀ z, l ≠ headPC D z) ∧ l.val ≠ D+2 ∧ l.val ≠ D+3
  keep : ∀ i ≤ 1+τ n+1, ∀ r, frozen r → ((next P)^[i] c).stacks r = c.stacks r

theorem active.skip {i : Fin (q D)} (h : active D i) (z : Bool) : i ≠ headPC D z := by
  intro e
  have eq : i.val = D+9964+(if z then 1 else 0) := congrArg Fin.val e
  rcases h with ⟨t,rfl⟩|h
  · change D+offset t = _ at eq
    have := limits t
    split at eq <;> omega
  unfold F3SignedCell.internal at h
  split at eq <;> omega

theorem product (P : Host D) (A : Aux D) (cell : F3SignedCell.Installed P)
    (wire : Wired P) {c : Cfg D}
    (terminal : PackedEntry.terminal (FrontSpace.entry D) c input) (blank : free c.stacks)
    (all : Walk control (firstPC input.nodes) n (.done input.nodes tab)) :
    ∃ τ, Product (table P A) c input tab n τ := by
  let T := table P A
  let U := ExecutedPrice.RealClock.Front.stage
    (ExecutedPrice.RealClock.Front.back (ExecutedPrice.RealClock.Load.attach
      (ExecutedPrice.RealClock.Dual.tagged (attach P))))
  obtain ⟨τ,g⟩ := realize (mounted P A cell) blank (p:=firstPC input.nodes) (.regular trivial) all
  obtain ⟨init,live,_⟩ := FrontSpace.initial U A c terminal.1
  have first : next T c = state c.stacks D (firstPC input.nodes) :=
    init.trans (launch terminal blank)
  have beginAt (i : ℕ) : (next T)^[1+i] c =
      (next T)^[i] (state c.stacks D (firstPC input.nodes)) := by
    rw [Nat.add_comm,Function.iterate_succ_apply,first]
  have last := (beginAt (τ n)).trans g.run.last
  obtain ⟨jump,alive⟩ := last_step (wired P A wire) blank (src:=input.nodes) terminal.2.2.1 tab
  have done : (next T)^[1+τ n+1] c = head D c.stacks tab := by
    rw [Function.iterate_succ_apply',last]
    exact jump
  have trichotomy (i j : ℕ) (h : i ≤ 1+j) :
      i = 0 ∨ i = 1+j ∨ ∃ k < j, i = 1+k := by
    by_cases hi : i = 0
    · exact .inl hi
    by_cases hj : i = 1+j
    · exact .inr (.inl hj)
    exact .inr (.inr ⟨i-1,by omega,by omega⟩)
  refine ⟨τ,g,first,last,done,?_,?_,?_⟩
  · intro i hi
    refine ⟨(Function.iterate_succ_apply' _ _ _).symm,?_⟩
    change ¬ halted T.control ((next T)^[i] c)
    rcases trichotomy i (τ n) (by omega) with rfl|rfl|⟨j,hj,rfl⟩
    · exact live
    · rw [last]
      exact alive
    rw [beginAt]
    exact (g.run.live _ hj).2
  · intro i hi
    change (∀ z, ((next T)^[i] c).pc ≠ headPC D z) ∧
      ((next T)^[i] c).pc.val ≠ D+2 ∧ ((next T)^[i] c).pc.val ≠ D+3
    have ends (l : Fin (q D)) (e : l.val=D ∨ l.val=D+10008) :
        (∀ z, l ≠ headPC D z) ∧ l.val ≠ D+2 ∧ l.val ≠ D+3 := by
      refine ⟨?_,by omega,by omega⟩
      intro z h
      have : l.val = D+9964+(if z then 1 else 0) := congrArg Fin.val h
      split at this <;> omega
    rcases trichotomy i (τ n) (by omega) with rfl|rfl|⟨j,hj,rfl⟩
    · exact ends c.pc (.inl (congrArg Fin.val terminal.1))
    · rw [last]
      exact ends _ (.inr rfl)
    rw [beginAt]
    have pc := (g.run.live _ hj).1
    exact ⟨pc.skip,pc.range.2.1,pc.range.2.2.1⟩
  · intro i hi r off
    change ((next T)^[i] c).stacks r = c.stacks r
    rcases trichotomy i (τ n+1) (by omega) with rfl|rfl|⟨j,hj,rfl⟩
    · rfl
    · rw [← Nat.add_assoc,done]
      exact Function.update_of_ne (off.2 .tab).symm _ _
    rw [beginAt]
    exact (g.run.save _ (by omega) r off).trans (away _ _ off.2)

variable {c : Cfg D}

theorem Product.groups (f : Product P c input tab n τ) :
    let t := 1+τ n+1
    let v := C7R6StackTable.pack c 0
    (ParallelStore.steps P t).length = 3*t ∧
    Groups.run (ParallelStore.steps P t) v = C7R6StackTable.pack (head D c.stacks tab) 0 ∧
    ∀ j ≤ 3*t, let y := Groups.run ((ParallelStore.steps P t).take j) v
      ScaleBounds.Bounded 1 y ∧
      y (C7R6StackTable.regIndex (q D) 4 k C7R6StackTable.carrier) = 1 ∧
      (∀ i, y (C7R6StackTable.regIndex (q D) 4 k (C7R6StackTable.data i)) =
        C7R6StackTable.values ((next P)^[j/3] c) 0 i) ∧
      (∀ i, frozen i → y (C7R6StackTable.regIndex (q D) 4 k
        (C7R6StackTable.data (C7R6StackTable.stack i))) = Stack.encode (c.stacks i)) := by
  intro t v
  obtain ⟨run,info⟩ := ParallelStore.physical f.path
  refine ⟨ParallelStore.length _ _,run.trans (congrArg (fun s => C7R6StackTable.pack s 0)
    f.reached),?_⟩
  intro j hj
  obtain ⟨box,one,read⟩ := info j hj
  refine ⟨box,one,read,?_⟩
  intro i si
  apply (read (C7R6StackTable.stack i)).trans
  exact congrArg Stack.encode (f.keep (j/3) (by unfold t at hj; omega) i si)

theorem Product.observed (f : Product P c input tab n τ)
    {i : ℕ} (hi : i<n) (pre : Walk control (firstPC input.nodes) i p)
    (atWrite : WriteClock.commit p = true) (j : ℕ) :
    (next P)^[clock j τ n (1+i)-j] c = state c.stacks D p ∧
    clock j τ n (1+(i+1)) = clock j τ n (1+i) + 1 := by
  obtain ⟨_,_,atIndex,_⟩ := clock_spec f.trace.zero f.trace.marks j
  obtain ⟨atTime,dt⟩ := f.trace.written i hi p pre atWrite
  rw [atIndex i hi.le,atIndex (i+1) hi,Nat.add_sub_cancel_left,Nat.add_comm 1 (τ i),
    Function.iterate_succ_apply,f.init,atTime]
  exact ⟨rfl,by omega⟩

/-- Exact interface to the local table walk in Resident.Result.
The bound for the remaining row computation starts at the returned
head PC. No length or independent success of a cell is supplied. -/
theorem from_resident (P : Host D) (A : Aux D) (cell : F3SignedCell.Installed P)
    (wire : Wired P) (terminal : PackedEntry.terminal (FrontSpace.entry D) c input)
    (blank : free c.stacks) {init : FactorLoop.Constants} {reg : Tape}
    (all : Walk (Resident.fetch model eps K)
      (Resident.place init reg (ProductPass.boot input)) n
      (.rows (Supply.load C acc input tab))) (j : ℕ) :
    ∃ i τ, n=i+1 ∧ init=C ∧ reg=acc ∧
      Product (table P A) c input tab i τ ∧
      clock j τ i 0=j ∧ clock j τ i 1=j+1 ∧
      clock j τ i (1+n)=j+(1+τ i+1) ∧ Marks (clock j τ i) (1+n) 16 := by
  obtain ⟨i,rfl,ci,ai,_,_,walk⟩ := peel all
  obtain ⟨τ,run⟩ := product P A cell wire terminal blank walk
  obtain ⟨h₀,h₁,_,h₂,marks⟩ := clock_spec run.trace.zero run.trace.marks j
  exact ⟨i,τ,rfl,ci,ai,run,h₀,h₁,h₂,marks⟩

open ReferenceLoaderCost (elapsed tableWrites)
open ExecutedPrice.RealClock (record duration writes)

/-- The amount charged to the product writes, starting after the
single initialization, ends with the actual jump to the first row. -/
theorem Product.charged {m : ℕ} (g : Product P c input tab n τ)
    (R : ComputedMomentAccumulator.Records (m+1)) {out : List Word}
    (eq : tab = tape out) (size : out.length=m+1+1) (j : ℕ) :
    let w := WriteClock.charges input.nodes (n+1)
    elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w) = n+1 ∧
    elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) (record (clock j τ n) 1 w)) = τ n+1 := by
  subst tab
  intro w
  have measured := WriteClock.measured R g.trace.source size
  obtain ⟨_,one,_,endAt,marks⟩ := clock_spec g.trace.zero g.trace.marks j
  refine ⟨measured,?_⟩
  rw [writes marks 1 R w (le_refl _) measured,duration,one,endAt]
  omega

theorem restored (terminal : PackedEntry.terminal (FrontSpace.entry D) c input)
    (blank : free c.stacks) (tab : ProductSweep.Tape) :
    let y := head D c.stacks tab
    y.pc = headPC D false ∧ y.stacks 8=input.scale ∧ y.stacks 9=input.nodes ∧
    y.stacks 10=input.weights ∧ y.stacks 169=tab.map ProductInit.cell ∧
    free y.stacks ∧ ∀ i, i ≠ 169 → y.stacks i = c.stacks i := by
  intro y
  have hold (i : Fin k) (hi : i ≠ 169) : y.stacks i = c.stacks i :=
    Function.update_of_ne hi _ _
  refine ⟨rfl,(hold 8 (by decide)).trans terminal.2.1,(hold 9 (by decide)).trans terminal.2.2.1,
    (hold 10 (by decide)).trans terminal.2.2.2,?_,?_,hold⟩
  · change updated c.stacks tab 169 = _
    rw [updated,Function.update_self]
  intro i lo hi
  have ne : i ≠ 169 := by rintro rfl; revert hi; decide
  exact (hold i ne).trans (blank i lo hi)

open D3MomentRecordTape (terminal)
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open GeneratedLoaderMomentRecords (records)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (coefficientBits)
open F4ReciprocalBitStream (frame)
open ProductSweep (Mirrors Width)
open IntegerProductTable (execute)

/-- A genuine configured bank gives the table path, its integral polynomial,
the local delivery from the row continuation, and the original macro
budget. The hardware premise is the return of the preceding D.3 segment,
with precisely its three result words and the unused scanner slots. -/
theorem on_bank (P : Host D) (A : Aux D)
    (L : BosRead.Layout model) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    {bank : D3MomentRecordTape.Configured.Bank}
    (loaded : D3MomentRecordTape.Configured.Inputs bank model (m+1))
    (prec : bank.setup 11 = frame (binary (coefficientBits (m+1))))
    (ac : bank.setup 12 = Supply.accFrame model (m+1))
    (r : Fin (m+1)) (q₀ : Tape) (round : Stack.encode q₀ = Stack.encode (ReadDepth.tally r))
    (arrive : PackedEntry.terminal (FrontSpace.entry D) c
      ((RecordRun.pins model eps K).output (terminal model eps K (m+1) bank.c0)))
    (blank : free c.stacks) (j : ℕ) :
    let N := m+1
    let R := records model eps K m
    let f := R.nodeBits+1
    let z := coefficientInteger R r.val
    let port := (RecordRun.pins model eps K).output (terminal model eps K N bank.c0)
    let T := table (F3SignedCell.attach (route P)) A
    ∃ (ts : List ℕ) (i t : ℕ) (s : Bool) (raw : Word) (cells : List Word) (τ : ℕ → ℕ),
      let w := WriteClock.charges port.nodes (i+1)
      Resident.Segment model eps K N bank q₀ ts ∧
      Product T c port (tape cells) i τ ∧
      Mirrors cells (execute R.nodeBits (Array.ofFn R.nodes)).2.1 ∧
      cells.length=N+1 ∧ Width (ProductPass.span f N) cells ∧
      Delivered (Resident.fetch model eps K) (.rows (Supply.startRows N model q₀ port (tape cells)))
        (.rows (Supply.final model N q₀)) (List.replicate (slots model N) false) t
        (padTicks (slots model N) raw.length) s raw (magnitudeBits (slots model N) z.natAbs) ∧
      s = decide (z<0) ∧ readWord (ellOf N) s raw = ComputedMomentAccumulator.computedCoeff R r ∧
      elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w) = i+1 ∧
      elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) (record (clock j τ i) 1 w)) = τ i+1 ∧
      clock j τ i 0=j ∧ clock j τ i 1=j+1 ∧
      clock j τ i (1+(i+1))=j+(1+τ i+1) ∧ Marks (clock j τ i) (1+(i+1)) 16 ∧
      ∀ unit, 512*(Supply.envelope model N f+1)^2 ≤ unit →
        i+1+(t+padTicks (slots model N) raw.length) ≤
          (MomentCoefficientMacroCost.runCounted R.nodeBits (ellOf N) r.val
            R.nodes R.weightNumerators R.weightBits).2.macros*unit := by
  intro N R f z port T
  obtain ⟨ts,n,t,s,raw,seg,_,localRun,_,sign,value,_,_,_,_,cap⟩ :=
    Resident.on_bank L he hk loaded prec ac r q₀ round
  obtain ⟨cells,path,corr,count,wide,del⟩ := localRun
  obtain ⟨i,τ,rfl,_,_,run,h₀,h₁,stop,marks⟩ :=
    from_resident _ A (F3SignedCell.installed _) (routed P) arrive blank path j
  obtain ⟨sum,paid⟩ := run.charged R rfl count j
  exact ⟨ts,i,t,s,raw,cells,τ,seg,run,corr,count,wide,del,sign,value,sum,paid,
    h₀,h₁,stop,marks,cap⟩

end
end Coconut.F3ProductProgram

namespace Coconut.F3ProductProgram.Quotient

open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod)
open F3SignedCell (bits bits_eq)
open ParallelStore (Edit RuleX Short next)
open F4EncodedPopGate (glyph)
open Inlet (Tape)
open ProductCell (Word)
open ExecutedPrice.RealClock.Scan (Cfg)
open NoPECoefficientDivisionTM2Writeback (Sym)

noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {D : ℕ}

set_option backward.isDefEq.respectTransparency false in
inductive Lane where
  | scale | nodes | weights | x | y | shifts | mag | neg | round | tab
  | tmp | count | saved | carry | node | old | out | col | kind | sign
  deriving DecidableEq, Fintype

def port : Lane ↪ Fin k where
  toFun
    | .scale => 8 | .nodes => 9 | .weights => 10
    | .node => 90 | .old => 92 | .out => 93
    | .col => 102 | .kind => 103 | .sign => 104
    | .x => 110 | .tmp => 112 | .saved => 113 | .count => 114 | .carry => 115
    | .y => 117 | .shifts => 118 | .mag => 119 | .neg => 120
    | .round => 135 | .tab => 169
  inj' := by intro i j h; cases i <;> cases j <;> first | rfl | contradiction

inductive Tag where
  | boot | scale | node | weight | depth | count | rewind | launch
  | loop (s z : Bool) | scan (s z : Bool) | ret (z : Bool) | back (z : Bool) | done (z : Bool)
  deriving DecidableEq, Fintype

def base (D : ℕ) (t : Tag) : ℕ :=
  match t with
  | .ret z => D+10002+z.toNat
  | .boot => D+2^23
  | _ => D+2^23+1+(Fintype.equivFin Tag t).val

theorem base_cases (D : ℕ) (t : Tag) :
    (t=.boot ∧ base D t=D+2^23) ∨
    (∃ z, t=.ret z ∧ base D t=D+10002+z.toNat) ∨
    base D t=D+2^23+1+(Fintype.equivFin Tag t).val := by
  cases t <;> first
    | exact .inl ⟨rfl,rfl⟩
    | exact .inr (.inl ⟨_,rfl,rfl⟩)
    | exact .inr (.inr rfl)

theorem base_range (D : ℕ) (t : Tag) :
    (D+2^23 ≤ base D t ∧ base D t < D+2^23+64) ∨
      (D+10002 ≤ base D t ∧ base D t < D+10004) := by
  have h := (Fintype.equivFin Tag t).isLt
  have bound : Fintype.card Tag ≤ 63 := by decide
  rcases base_cases D t with ⟨_,e⟩|⟨z,_,e⟩|e
  · omega
  · cases z <;> simp only [Bool.toNat_true,Bool.toNat_false] at e <;> omega
  omega

def pc (D : ℕ) : Tag ↪ Fin (q D) where
  toFun t := ⟨base D t,by have := base_range D t; unfold q; omega⟩
  inj' := by
    intro t u e
    have eq : base D t = base D u := congrArg Fin.val e
    have h (z : Bool) : z.toNat ≤ 1 := by cases z <;> decide
    rcases base_cases D t with ⟨rfl,ht⟩|⟨a,rfl,ht⟩|ht <;>
      rcases base_cases D u with ⟨rfl,hu⟩|⟨b,rfl,hu⟩|hu
    · rfl
    · have hb := h b
      omega
    · omega
    · have ha := h a
      omega
    · rw [ht,hu] at eq
      have e' := Nat.add_left_cancel eq
      cases a <;> cases b <;> first | rfl | contradiction
    · have ha := h a
      omega
    · omega
    · have hb := h b
      omega
    · rw [ht,hu] at eq
      exact (Fintype.equivFin Tag).injective (Fin.ext (Nat.add_left_cancel eq))

def leave (D : ℕ) : Fin (q D) := ⟨D+10022,by unfold q; omega⟩

inductive Action where
  | stay | clear | copy (i : Lane) | tail | push (g : Fin 4) | lit (g : Fin 4)

abbrev Ops := Lane → Action
abbrev Heads := Lane → Option (Fin 4)

def edit (i : Lane) : Action → Edit 4 k
  | .stay => ⟨[],.copy (port i)⟩
  | .clear => ⟨[],.empty⟩
  | .copy j => ⟨[],.copy (port j)⟩
  | .tail => ⟨[],.tail (port i)⟩
  | .push g => ⟨[g],.copy (port i)⟩
  | .lit g => ⟨[g],.empty⟩

def serve (D : ℕ) (h : Heads) : Tag → Fin (q D) × Ops
  | .boot => (pc D .scale,fun | .scale => .tail | _ => .stay)
  | .scale =>
    let d := (h .scale).getD 3
    if d.val < 2 then (pc D .scale,fun | .scale => .tail | .tmp => .push d | _ => .stay)
    else (pc D .node,fun | .nodes => .tail | .tmp => .clear | .scale => .copy .tmp | _ => .stay)
  | .node =>
    let d := (h .nodes).getD 3
    if d.val < 2 then (pc D .node,fun | .nodes => .tail | .x => .push d | _ => .stay)
    else (pc D .weight,fun | .nodes | .weights => .tail | _ => .stay)
  | .weight =>
    let d := (h .weights).getD 3
    if d.val < 2 then (pc D .weight,fun | .weights => .tail | .y | .shifts => .push d | _ => .stay)
    else (pc D .depth,fun | .weights => .tail | _ => .stay)
  | .depth => (pc D .count,fun | .round => .push 0 | _ => .stay)
  | .count =>
    match h .tab with
    | none => (pc D .rewind,fun | .saved => .tail | _ => .stay)
    | some d =>
      if d = 2 then
        match h .round with
        | none => (pc D .count,fun | .tab => .tail | .tmp => .push 2 | .count => .push 0 | _ => .stay)
        | some g => (pc D .count,fun | .tab | .round => .tail | .tmp => .push 2
                                      | .saved => .push g | _ => .stay)
      else (pc D .count,fun | .tab => .tail | .tmp => .push d | _ => .stay)
  | .rewind =>
    match h .tmp with
    | none => (pc D .launch,fun | .round => .copy .saved | .saved => .clear | _ => .stay)
    | some d => (pc D .rewind,fun | .tmp => .tail | .tab => .push d | _ => .stay)
  | .launch => (pc D (.loop false false),fun _ => .stay)
  | .loop s z =>
    if (h .count).isSome then (pc D (.scan s z),fun | .count => .tail | _ => .stay)
    else (pc D (.back z),fun _ => .stay)
  | .scan s z =>
    let d := (h .tab).getD 2
    if d = 2 then
      (ExecutedPrice.RealClock.Scan.enter D,fun
       | .node => .copy .x | .old => .copy .mag
       | .x | .mag => .clear | .kind => .lit 1
       | .sign => .lit (F3SignedCell.flags ⟨1,z,s⟩)
       | .carry => .lit (glyph (!s)) | .tab => .tail | .tmp => .push 2 | _ => .stay)
    else (pc D (.scan s z),fun | .tab => .tail | .col | .tmp => .push d | _ => .stay)
  | .ret z =>
    (pc D (.loop (decide (h .carry = some 1)) z),fun
      | .x => .copy .node | .mag => .copy .out
      | .node | .out | .carry => .clear | _ => .stay)
  | .back z =>
    match h .tmp with
    | none => (pc D (.done z),fun _ => .stay)
    | some d => (pc D (.back z),fun | .tmp => .tail | .tab => .push d | _ => .stay)
  | .done z => (leave D,fun | .neg => .lit (glyph z) | _ => .stay)

def edits (a : Ops) : Fin k → Edit 4 k :=
  Function.extend port (fun l => edit l (a l)) (fun i => ⟨[],.copy i⟩)

def rule (D : ℕ) (t : Tag) (h : Fin k → Option (Fin 4)) : RuleX (q D) 4 k :=
  let act := serve D (h ∘ port) t
  ⟨act.1,edits act.2⟩

def attach (P : Host D) : Host D where
  code := Function.extend (pc D) (fun t h => some (rule D t h)) P.code

def Installed (P : Host D) := ∀ t h, P.code (pc D t) h = some (rule D t h)

def owns (D : ℕ) (i : Fin (q D)) :=
  (D+2^23 ≤ i.val ∧ i.val < D+2^23+64) ∨ (D+10002 ≤ i.val ∧ i.val < D+10004)

theorem installed (P : Host D) : Installed (attach P) := by
  intro t h
  simp only [attach,(pc D).injective.extend_apply]

theorem elsewhere (P : Host D) {i : Fin (q D)} (other : ¬ owns D i) :
    (attach P).code i = P.code i := by
  have ne : ¬ ∃ j, pc D j=i := by
    rintro ⟨j,rfl⟩
    exact other (base_range D j)
  simp only [attach,Function.extend_apply' _ _ _ ne]

theorem inherit_rows {P Q : Host D} (ins : Installed P)
    (kept : ∀ i, owns D i → Q.code i = P.code i) : Installed Q := by
  intro t h
  exact (congrFun (kept (pc D t) (base_range D t)) h).trans (ins t h)

theorem mounted {P : Host D} (A : Aux D) (ins : Installed P) :
    Installed (ExecutedPrice.RealClock.Scan.table P A) := by
  apply inherit_rows ins
  rintro i (h|h)
  · exact ExecutedPrice.RealClock.Scan.internal P A (by omega) (by omega)
  exact ExecutedPrice.RealClock.Scan.signed_return P A (by omega) (by omega)

theorem short {P : Host D} {H : ℕ} (old : Short P H) :
    Short (attach P) (max 1 H) := by
  intro b i
  by_cases hit : ∃ t, pc D t = b.1
  · obtain ⟨t,ht⟩ := hit
    simp only [ParallelStore.edit,ParallelStore.decode,← ht,attach,
      (pc D).injective.extend_apply,rule]
    apply le_trans _ (le_max_left _ _)
    suffices bound : ∀ o, ((edits o i).1).length ≤ 1 from bound _
    intro o
    by_cases on : ∃ l, port l = i
    · obtain ⟨l,rfl⟩ := on
      simp only [edits,port.injective.extend_apply]
      cases o l <;> simp [edit]
    simp only [edits,Function.extend_apply' _ _ _ on]
    exact Nat.zero_le _
  · have off : (attach P).code b.1 = P.code b.1 := by
      simp only [attach,Function.extend_apply' _ _ _ hit]
    simpa only [ParallelStore.edit,ParallelStore.decode,off] using
      (old b i).trans (le_max_right 1 H)

structure Fields where
  scale : Tape
  nodes : Tape
  weights : Tape
  round : Tape
  tab : ProductSweep.Tape
  x : Word := []
  y : Word := []
  shifts : Word := []
  mag : Word := []
  tmp : Tape := []
  count : Word := []
  saved : Tape := []
  carry : Word := []
  neg : Word := []
  node : Word := []
  old : Word := []
  out : Word := []
  col : Word := []
  kind : Tape := []
  sign : Tape := []

def read (u : Fields) : Lane → Tape
  | .scale => u.scale | .nodes => u.nodes | .weights => u.weights
  | .round => u.round | .tab => u.tab.map ProductInit.cell
  | .x => u.x.map glyph | .y => u.y.map glyph | .shifts => u.shifts.map glyph
  | .mag => u.mag.map glyph | .neg => u.neg.map glyph
  | .tmp => u.tmp | .count => u.count.map glyph | .saved => u.saved
  | .carry => u.carry.map glyph | .node => u.node.map glyph | .old => u.old.map glyph
  | .out => u.out.map glyph | .col => u.col.map glyph | .kind => u.kind | .sign => u.sign

def file (b : Bank) (v : Fields) : Bank := Function.extend port (read v) b

def atLabel (D : ℕ) (b : Bank) (i : Fin (q D)) (v : Fields) : Cfg D := ⟨i,file b v⟩

theorem take (b : Bank) (v : Fields) (l : Lane) :
    file b v (port l) = read v l := port.injective.extend_apply _ _ _

theorem untouched (b : Bank) (v : Fields) {i : Fin k} (h : ∀ l, port l ≠ i) :
    file b v i = b i := by
  simp only [file,Function.extend_apply' _ _ _ (not_exists.mpr h)]

def applyAt (v : Fields) (l : Lane) : Action → Tape
  | .stay => read v l
  | .copy j => read v j
  | .tail => (read v l).tail
  | .push g => g::read v l
  | .clear => []
  | .lit g => [g]

def heads (v : Fields) : Heads := fun l => (read v l).head?

theorem update (b : Bank) (v w : Fields) (o : Ops)
    (eff : ∀ i, applyAt v i (o i) = read w i) :
    (fun i => (edits o i).read (file b v)) = file b w := by
  funext i
  by_cases e : ∃ l, port l = i
  · obtain ⟨l,rfl⟩ := e
    rw [take,← eff]
    simp only [edits,port.injective.extend_apply]
    cases o l <;> simp [edit,Edit.read,ParallelStore.Origin.read,take,applyAt]
  have off : ∀ l, port l ≠ i := fun l h => e ⟨l,h⟩
  simp only [edits,Function.extend_apply' _ _ _ e,Edit.read,ParallelStore.Origin.read,
    List.nil_append,untouched _ _ off]

def privatePC (D : ℕ) (i : Fin (q D)) := owns D i ∨ F3SignedCell.internal D i

def ext (i : Fin k) := F3SignedCell.outer i ∧ ∀ l, port l ≠ i

structure Stage (P : Host D) (u v : Cfg D) (n : ℕ) : Prop where
  last : (next P)^[n] u = v
  live : ∀ i<n, privatePC D ((next P)^[i] u).pc ∧
    ¬ C7R6StackTable.halted P.control ((next P)^[i] u)
  keep : ∀ i≤n, ∀ j, ext j → ((next P)^[i] u).stacks j = u.stacks j

variable {b : Bank} {P : Host D} {M : Aux D} {l m n : ℕ} {u v z : Cfg D}

theorem Stage.join (a : Stage P u v m) (r : Stage P v z n) : Stage P u z (m+n) := by
  have eq (i : ℕ) : (next P)^[m+i] u = (next P)^[i] v := by
    rw [Nat.add_comm,Function.iterate_add_apply,a.last]
  refine ⟨(eq _).trans r.last,?_,?_⟩
  · intro i hi
    by_cases e : i < m
    · exact a.live i e
    rw [← Nat.add_sub_of_le (le_of_not_gt e),eq]
    exact r.live _ (by omega)
  · intro i hi j off
    by_cases e : i < m
    · exact a.keep i e.le j off
    rw [← Nat.add_sub_of_le (le_of_not_gt e),eq]
    have hold := a.keep _ le_rfl j off
    rw [a.last] at hold
    exact (r.keep _ (by omega) j off).trans hold

theorem issue (ins : Installed P) (b : Bank) (t : Tag) (v : Fields) (r : Fin (q D)) (w : Fields)
    (cmd : (serve D (heads v) t).1 = r)
    (eff : ∀ i, applyAt v i ((serve D (heads v) t).2 i) = read w i) :
    Stage P (atLabel D b (pc D t) v) (atLabel D b r w) 1 := by
  have eye : ((fun i => (file b v i).head?) ∘ port) = heads v := by
    funext i
    exact congrArg List.head? (take b v i)
  obtain ⟨st,live,_⟩ := ParallelStore.write_at (b:=file b v)
    (ins t (fun i => (file b v i).head?))
  simp only [rule,eye,cmd] at st
  rw [update b v w _ eff] at st
  refine ⟨st,?_,?_⟩
  · intro j h
    obtain rfl : j=0 := by omega
    exact ⟨.inl (base_range D t),live⟩
  · intro j h i off
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · rfl
    rw [Function.iterate_one,show next P (atLabel D b (pc D t) v) = atLabel D b r w from st]
    exact (untouched b w off.2).trans (untouched b v off.2).symm


variable {s x y mag stepCount col : Word} {ns ws q₀ prior : Tape}
  {tab rev : ProductSweep.Tape} {sq neg : Bool}
  {r : QuotientRow.Result}

def basis (q₀ : Tape) (src : ProductSweep.Tape) (s x y : Word) (ns ws : Tape) : Fields :=
  { scale := s.map glyph, nodes := ns, weights := ws, round := q₀,
    tab := src, x := x, y := y, shifts := y }

def depth (s x y : Word) (ns ws : Tape) : ReadDepth.PC → Fields
  | .count t r q a k =>
    { basis q t s x y ns ws with tmp := r.map ProductInit.cell, count := k, saved := a }
  | .back t r a k =>
    { basis [] t s x y ns ws with tmp := r.map ProductInit.cell, count := k, saved := a }
  | .done t q k => { basis q t s x y ns ws with count := k }
  | .fault => basis [] [] s x y ns ws

def depthTag : ReadDepth.PC → Tag
  | .count .. => .count
  | .back .. => .rewind
  | _ => .launch

def work (s y : Word) (ns ws q₀ : Tape) (x mag k : Word) (tab rev : ProductSweep.Tape) :
    Fields :=
  { basis q₀ tab s x y ns ws with mag := mag, count := k, tmp := rev.map ProductInit.cell }

def enter (s y : Word) (ns ws q₀ : Tape) (sign neg : Bool) (x mag k col : Word)
    (tab rev : ProductSweep.Tape) : Fields :=
  { work s y ns ws q₀ [] [] k tab rev with
    carry := [!sign], node := x, old := mag, col := col, kind := [1],
    sign := [F3SignedCell.flags ⟨1,neg,sign⟩] }

def returned (s y : Word) (ns ws q₀ : Tape) (sign : Bool) (x mag k : Word)
    (tab rev : ProductSweep.Tape) : Fields :=
  { work s y ns ws q₀ [] [] k tab rev with carry := [sign], node := x, out := mag }

def entryTag (D : ℕ) : QuotientPass.PC → Fin (q D)
  | .loop s z .. => pc D (.loop s z)
  | .scan s z .. => pc D (.scan s z)
  | .back z .. => pc D (.back z)
  | .done z .. => pc D (.done z)
  | .cell .. => ExecutedPrice.RealClock.Scan.enter D
  | .fault => leave D

def current (s y : Word) (ns ws q₀ : Tape) : QuotientPass.PC → Fields
  | .loop _ _ x w k t r => work s y ns ws q₀ x w k t r
  | .scan _ _ x w k t r c => { work s y ns ws q₀ x w k t r with col := F3SignedCell.column c }
  | .back _ x w t r => work s y ns ws q₀ x w [] t r
  | .done _ x w t => work s y ns ws q₀ x w [] t []
  | _ => basis q₀ [] s [] y ns ws

def result (r : QuotientRow.Result) : Fields :=
  { basis r.round r.cells r.scale r.node r.weight r.nodes r.weights with
       mag := r.magnitude, neg := [r.negative] }

abbrev row := QuotientRow.PC

def pos (D : ℕ) (b : Bank) : row → Cfg D
  | .readRow q t (.boot p) =>
      atLabel D b (pc D .boot)
        { scale := p.scale, nodes := p.nodes, weights := p.weights, round := q, tab := t }
  | .readRow q t (.scale src ns ws s) =>
      atLabel D b (pc D .scale)
        { scale := src, nodes := ns, weights := ws, round := q, tab := t, tmp := s.map glyph }
  | .readRow q t (.node s ns ws x) =>
      atLabel D b (pc D .node) (basis q t s x [] ns ws)
  | .readRow q t (.weight s ns ws x y _) =>
      atLabel D b (pc D .weight) (basis q t s x y ns ws)
  | .readRow q t (.row s x y _ ns ws) =>
      atLabel D b (pc D .depth) (basis q t s x y ns ws)
  | .depth s x y _ ns ws v => atLabel D b (pc D (depthTag v)) (depth s x y ns ws v)
  | .quotient s y _ ns ws q v => atLabel D b (entryTag D v) (current s y ns ws q v)
  | .done r => atLabel D b (leave D) (result r)
  | _ => ⟨leave D,b⟩

theorem depth_step (ins : Installed P) (b : Bank) (s x y : Word) (ns ws : Tape)
    {u v : ReadDepth.PC} (e : ReadDepth.fetch u = .tick v) (good : v ≠ .fault) :
    Stage P (atLabel D b (pc D (depthTag u)) (depth s x y ns ws u))
      (atLabel D b (pc D (depthTag v)) (depth s x y ns ws v)) 1 := by
  cases u with
  | count t r q a k =>
    cases t with
    | nil =>
      cases q <;> cases a <;> cases e <;> try contradiction
      exact issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)
    | cons g t =>
      cases g with
      | none =>
        cases q <;> cases e <;>
          exact issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)
      | some g =>
        cases e
        cases g <;> exact issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)
  | back t r a k =>
    cases r <;> cases e <;> exact issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)
  | done => cases e
  | fault => cases e; contradiction


/-- Scratch not mapped by the quotient controller itself. -/
def spare (b : Bank) := ∀ i : Fin k,
  i.val=89 ∨ i.val=91 ∨ 94 ≤ i.val ∧ i.val ≤ 97 ∨ 105 ≤ i.val ∧ i.val ≤ 109 ∨ i.val=125 → b i=[]

theorem unused (clean : spare b) (v : Fields) (i : Fin k)
    (h : i.val=89 ∨ i.val=91 ∨ 94 ≤ i.val ∧ i.val ≤ 97 ∨ 105 ≤ i.val ∧ i.val ≤ 109 ∨ i.val=125) :
    file b v i = [] := by
  refine (untouched b v ?_).trans (clean _ h)
  intro l e
  have eq := congrArg Fin.val e
  rw [← eq] at h
  cases l <;> revert h <;> decide

theorem load_cell (D : ℕ) (clean : spare b) (s y : Word) (ns ws q₀ : Tape)
    (sq neg : Bool) (x mag k col : Word) (tab rev : ProductSweep.Tape) :
    let h := atLabel D b (ExecutedPrice.RealClock.Scan.enter D)
      (enter s y ns ws q₀ sq neg x mag k col tab rev)
    F3SignedCell.Ready h.stacks ⟨1,neg,sq⟩ col ∧
    F3SignedCell.input D h.stacks [] x [] mag = h := by
  intro h
  let v := enter s y ns ws q₀ sq neg x mag k col tab rev
  refine ⟨⟨?_,take b v .kind,take b v .sign,
    fun i lo hi => unused clean v i (by omega),unused clean v _ (by decide)⟩,
    F3SignedCell.input_eq h [] x [] mag rfl ?_⟩
  · rw [bits_eq]
    exact take b v .col
  intro i
  rw [bits_eq]
  fin_cases i
  · exact unused clean v 89 (by decide)
  · exact take b v .node
  · exact unused clean v 91 (by decide)
  · exact take b v .old
  · exact take b v .out
  · exact unused clean v 94 (by decide)
  · exact unused clean v 95 (by decide)
  · exact unused clean v 96 (by decide)
  · exact unused clean v 97 (by decide)

theorem return_cell (clean : spare b) {resultWord : Word} {sign : Bool}
    (h : F3SignedCell.Returned z (file b (enter s y ns ws q₀ sq neg x mag stepCount col tab rev))
      ⟨1,neg,sq⟩ [] x [] sign resultWord) :
    z = atLabel D b (pc D (.ret sign))
      (returned s y ns ws q₀ (!sq) x resultWord stepCount tab rev) := by
  let old := enter s y ns ws q₀ sq neg x mag stepCount col tab rev
  let cur := returned s y ns ws q₀ (!sq) x resultWord stepCount tab rev
  suffices equal : z.stacks = file b cur by
    have p : z.pc = pc D (.ret sign) := h.pc
    rw [← show (⟨z.pc,z.stacks⟩ : Cfg D) = z from rfl,p,equal]
    rfl
  funext i
  by_cases hit : ∃ l, port l=i
  · obtain ⟨l,rfl⟩ := hit
    rw [take]
    cases l
    all_goals first
      | exact h.node.trans (bits_eq x)
      | exact h.result.trans (bits_eq resultWord)
      | exact h.reset _ (by decide)
      | exact (h.keep _ (by unfold F3SignedCell.outer; decide)).trans (take b old _)
  rw [untouched _ _ (not_exists.mp hit)]
  by_cases out : F3SignedCell.outer i
  · exact (h.keep i out).trans (untouched _ old (not_exists.mp hit))
  have miss (l : Lane) : (port l).val ≠ i.val := fun e => hit ⟨l,Fin.ext e⟩
  have h₁ : 90 ≠ i.val := miss .node
  have h₂ : 92 ≠ i.val := miss .old
  have h₃ : 93 ≠ i.val := miss .out
  have h₄ : 102 ≠ i.val := miss .col
  have h₅ : 103 ≠ i.val := miss .kind
  have h₆ : 104 ≠ i.val := miss .sign
  unfold F3SignedCell.outer at out
  rw [clean i (by omega)]
  by_cases left : i=89
  · subst i
    exact h.left
  by_cases low : i=91
  · subst i
    exact h.low
  exact h.reset _ (by
    simp only [Fin.ext_iff] at left low
    change i.val ≠ 89 at left
    change i.val ≠ 91 at low
    omega)


structure Trace (P : Host D) (a b : Cfg D) (n : ℕ) (τ : ℕ → ℕ) : Prop where
  zero : τ 0 = 0
  marks : ExecutedPrice.RealClock.Marks τ n 16
  run : Stage P a b (τ n)

def Run (P : Host D) (u v : Cfg D) (n : ℕ) := ∃ τ, Trace P u v n τ

theorem Run.join (a : Run P u v m) (b : Run P v z n) : Run P u z (m+n) := by
  obtain ⟨σ,g⟩ := a
  obtain ⟨τ,h⟩ := b
  refine ⟨splice σ τ m,(splice.left h.zero (Nat.zero_le m)).trans g.zero,
    splice.marks h.zero g.marks h.marks,?_⟩
  rw [splice.right]
  exact g.run.join h.run

theorem Run.zero (u : Cfg D) (P : Host D) : Run P u u 0 := by
  refine ⟨id,rfl,⟨by intro _ h; omega⟩,
    ⟨rfl,by intro i hi; change i<0 at hi; omega,?_⟩⟩
  intro i hi j _
  obtain rfl := Nat.eq_zero_of_le_zero hi
  rfl

theorem Stage.timed (h : Stage P u v n) : Run P u v n :=
  ⟨id,rfl,⟨by intro i _; simp⟩,h⟩

theorem Trace.physical {τ : ℕ → ℕ} (t : Trace P u v n τ) :
    ParallelStore.Walk P (fun i => (next P)^[i] u) (τ n) ∧
    (ParallelStore.steps P (τ n)).length = 3*τ n ∧
    Groups.run (ParallelStore.steps P (τ n)) (C7R6StackTable.pack u 0) =
      C7R6StackTable.pack v 0 ∧
    ∀ i<τ n, let j := ((next P)^[i] u).pc.val
      j ≠ D+10022 ∧ j ≠ D+2 ∧ j ≠ D+3 := by
  have walk : ParallelStore.Walk P (fun i => (next P)^[i] u) (τ n) :=
    fun i hi => ⟨(Function.iterate_succ_apply' _ _ _).symm,(t.run.live i hi).2⟩
  refine ⟨walk,ParallelStore.length _ _,(ParallelStore.physical walk).1.trans
    (congrArg (fun y => C7R6StackTable.pack y 0) t.run.last),?_⟩
  intro i hi j
  have h := (t.run.live i hi).1
  unfold privatePC owns F3SignedCell.internal at h
  unfold j
  omega

theorem signed (onP : F3SignedCell.OnProd P M) (put : F3SignedCell.Installed P)
    (ins : Installed P) (clean : spare b) {sign : Bool} {w : Word}
    (go : Walk SignedCell.fetch (SignedCell.start true neg sq x mag (col.map Sym.digit))
      n (.finish x (.ready sign w))) (s y : Word) (ns ws q₀ : Tape)
    (k : Word) (tab rev : ProductSweep.Tape) :
    Run P
      (atLabel D b (ExecutedPrice.RealClock.Scan.enter D)
        (enter s y ns ws q₀ sq neg x mag k col tab rev))
      (atLabel D b (pc D (.loop (!sq) sign)) (work s y ns ws q₀ x w k tab rev)) (n+1) := by
  let first := atLabel D b (ExecutedPrice.RealClock.Scan.enter D)
    (enter s y ns ws q₀ sq neg x mag k col tab rev)
  let cut := atLabel D b (pc D (.ret sign)) (returned s y ns ws q₀ (!sq) x w k tab rev)
  obtain ⟨read,eq⟩ := load_cell D clean s y ns ws q₀ sq neg x mag k col tab rev
  obtain ⟨τ,h⟩ := F3SignedCell.signed_parallel onP put first.stacks ⟨1,neg,sq⟩
    (by change (1 : Fin 4) ≠ 0; decide) read go
  have ret : Run P first cut n := by
    have path := h.run
    have out := return_cell (s:=s) (y:=y) (ns:=ns) (ws:=ws) (q₀:=q₀)
      (x:=x) (mag:=mag) (col:=col) (stepCount:=k) (tab:=tab) (rev:=rev)
      (sq:=sq) (neg:=neg) clean h.result
    change F3SignedCell.input D first.stacks [] x [] mag = first at eq
    rw [eq,out] at path
    exact ⟨τ,h.zero,⟨h.inc⟩,path.last,
      fun i hi => ⟨.inr (path.live i hi).1,(path.live i hi).2⟩,
      fun i hi j hj => path.save i hi j hj.1⟩
  refine ret.join (Stage.timed ?_)
  unfold cut
  cases sq <;> exact issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)

/-- Projection of a real quotient pass onto the finite control boundary.
The only opaque block starts with the multiplication operands loaded by
the last column digit. -/
def qpos (D : ℕ) (b : Bank) (s y : Word) (ns ws q₀ : Tape) (u : QuotientPass.PC) :=
  atLabel D b (entryTag D u) (current s y ns ws q₀ u)

def valid : QuotientPass.PC → Prop
  | .scan _ _ _ _ _ _ _ c => ∃ col : Word, c = col.map Sym.digit
  | .cell .. => False
  | _ => True

theorem loop (onP : F3SignedCell.OnProd P M) (put : F3SignedCell.Installed P)
    (ins : Installed P) (clean : spare b)
    (s y : Word) (ns ws q₀ : Tape) {u : QuotientPass.PC}
    (ok : valid u) (all : Walk QuotientPass.fetch u n (.done neg x mag tab)) :
    Run P (qpos D b s y ns ws q₀ u) (qpos D b s y ns ws q₀ (.done neg x mag tab)) n := by
  have endq : SignedCuts.Ended QuotientPass.fetch (.done neg x mag tab) :=
    fun _ => by simp [QuotientPass.fetch]
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
    cases all with
    | refl => exact .zero _ _
    | @next u v _ m e tail =>
      have safe : v ≠ .fault := by
        rintro rfl
        exact SignedCuts.noLoop (SignedCuts.identity QuotientPass.fetch)
          endq
          (b:=.fault) rfl tail
      have one (go : Stage P (qpos D b s y ns ws q₀ u) (qpos D b s y ns ws q₀ v) 1)
          (h : valid v) :
          Run P (qpos D b s y ns ws q₀ u) (qpos D b s y ns ws q₀ (.done neg x mag tab)) (m+1) := by
        rw [Nat.add_comm]
        exact go.timed.join (ih m (by omega) h tail)
      cases u with
      | loop sg z x w k t rev =>
        cases k <;> cases e
        · exact one (issue ins b _ _ _ _ rfl (by intro l; cases l <;> rfl)) trivial
        exact one (issue ins b _ _ _ _ rfl (by intro l; cases l <;> rfl)) ⟨[],rfl⟩
      | scan sg z x w k t rev c =>
        obtain ⟨col,rfl⟩ := ok
        cases t with
        | nil => cases e; contradiction
        | cons d t =>
          cases d with
          | some d =>
            cases e
            refine one ?_ ⟨d::col,rfl⟩
            cases d <;> exact issue ins b _ _ _ _ rfl (by intro l; cases l <;> rfl)
          | none =>
            cases e
            obtain ⟨i,z',w',j,_,eq,h,g⟩ :=
              SignedCuts.quotient (SignedCuts.identity QuotientPass.fetch)
                endq
                (s:=!sg) (neg:=z) (sign:=sg) (x:=x) (y:=w) (col:=col) (k:=k)
                (src:=t) (rev:=none::rev) tail
            have leading : Stage P
                (qpos D b s y ns ws q₀ (.scan sg z x w k (none::t) rev (col.map Sym.digit)))
                (atLabel D b (ExecutedPrice.RealClock.Scan.enter D)
                  (enter s y ns ws q₀ sg z x w k col t (none::rev))) 1 := by
              apply issue ins
              · rfl
              intro l
              cases l <;> first | rfl | exact congrArg (List.map glyph) (F3SignedCell.column_digits col)
            have cell := signed onP put ins clean h s y ns ws q₀ k t (none::rev)
            have finish := ih j (by omega) (u:=.loop (!sg) z' x w' k t (none::rev)) trivial g
            rw [show m+1 = 1+(i+1+j) by omega]
            exact leading.timed.join (cell.join finish)
      | back z x w t rev =>
        cases rev <;> cases e <;> exact one
          (issue ins b _ _ _ _ rfl (by intro l; cases l <;> rfl)) trivial
      | done => cases e
      | cell => exact ok.elim
      | fault => cases e; contradiction

open F4ReciprocalBitStream (frame recordBit)
open Inlet (stream)

theorem front (ins : Installed P) (b : Bank) (s x y : Word) (ns ws q₀ : Tape)
    (t : ProductSweep.Tape) :
    Stage P (pos D b (QuotientRow.load q₀
      ⟨frame s.reverse,frame x.reverse ++ ns,frame y.reverse ++ ws⟩ t))
      (pos D b (.readRow q₀ t (.row s x y (y.map Sym.digit) ns ws)))
      (s.length+x.length+y.length+4) := by
  let n := frame x.reverse ++ ns
  let w := frame y.reverse ++ ws
  have boot : Stage P (pos D b (QuotientRow.load q₀ ⟨frame s.reverse,n,w⟩ t))
      (pos D b (.readRow q₀ t (.scale (stream s.reverse []) n w []))) 1 := by
    rw [show frame s.reverse = 2::stream s.reverse [] by simp [frame,stream]]
    exact issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)
  have scale (u a : Word) :
      Stage P (pos D b (.readRow q₀ t (.scale (stream u []) n w a)))
        (pos D b (.readRow q₀ t (.node (u.reverse ++ a) n.tail w []))) (u.length+1) := by
    induction u generalizing a with
    | nil => exact issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)
    | cons d u ih =>
      have step : Stage P
          (pos D b (.readRow q₀ t (.scale (stream (d::u) []) n w a)))
          (pos D b (.readRow q₀ t (.scale (stream u []) n w (d::a)))) 1 := by
        cases d <;> exact issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      rw [← show 1+(u.length+1)=u.length+1+1 by omega]
      exact step.join (ih _)
  have node (u a : Word) :
      Stage P (pos D b (.readRow q₀ t (.node s (stream u ns) w a)))
        (pos D b (.readRow q₀ t (.weight s ns w.tail (u.reverse ++ a) [] [])))
          (u.length+1) := by
    induction u generalizing a with
    | nil => exact issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)
    | cons d u ih =>
      have step : Stage P (pos D b (.readRow q₀ t (.node s (stream (d::u) ns) w a)))
          (pos D b (.readRow q₀ t (.node s (stream u ns) w (d::a)))) 1 := by
        cases d <;> exact issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      rw [← show 1+(u.length+1)=u.length+1+1 by omega]
      exact step.join (ih _)
  have weight (u a : Word) :
      Stage P (pos D b (.readRow q₀ t (.weight s ns (stream u ws) x a (a.map Sym.digit))))
        (pos D b (.readRow q₀ t (.row s x (u.reverse ++ a)
          ((u.reverse ++ a).map Sym.digit) ns ws))) (u.length+1) := by
    induction u generalizing a with
    | nil => exact issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)
    | cons d u ih =>
      have step : Stage P
          (pos D b (.readRow q₀ t (.weight s ns (stream (d::u) ws) x a (a.map Sym.digit))))
          (pos D b (.readRow q₀ t (.weight s ns (stream u ws) x (d::a)
            ((d::a).map Sym.digit)))) 1 := by
        cases d <;> exact issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      rw [← show 1+(u.length+1)=u.length+1+1 by omega]
      exact step.join (ih _)
  have a := scale s.reverse []
  have d := node x.reverse []
  have e := weight y.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at a d e
  rw [show n.tail=stream x.reverse ns by simp [n,frame,stream]] at a
  rw [show w.tail=stream y.reverse ws by simp [w,frame,stream]] at d
  rw [show s.length+x.length+y.length+4=1+(s.length+1+(x.length+1+(y.length+1))) by omega]
  exact boot.join (a.join (d.join e))

theorem depth_run (ins : Installed P) (b : Bank) (s x y : Word) (ns ws : Tape)
    {a : ReadDepth.PC}
    (go : Walk ReadDepth.fetch a n (.done tab q₀ stepCount)) :
    Stage P (atLabel D b (pc D (depthTag a)) (depth s x y ns ws a))
      (atLabel D b (pc D .launch) (depth s x y ns ws (.done tab q₀ stepCount))) n := by
  have endd : SignedCuts.Ended ReadDepth.fetch (.done tab q₀ stepCount) :=
    fun _ => by simp [ReadDepth.fetch]
  induction n generalizing a with
  | zero =>
    cases go
    refine ⟨rfl,by intro i hi; omega,?_⟩
    intro i hi j _
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rfl
  | succ n ih =>
    cases go with
    | @next _ y₁ _ _ e tail =>
      have safe : y₁ ≠ .fault := by
        rintro rfl
        exact SignedCuts.noLoop (SignedCuts.identity ReadDepth.fetch) endd (b:=.fault) rfl tail
      rw [Nat.add_comm]
      exact (depth_step ins b s x y ns ws e safe).join (ih tail)

def input (s x y : Word) (ns ws : Tape) : Inlet.Port :=
  ⟨frame s.reverse,frame x.reverse ++ ns,frame y.reverse ++ ws⟩

def output (s x y : Word) (ns ws q₀ : Tape) (tab : ProductSweep.Tape)
    (z : Bool) (w : Word) : QuotientRow.Result :=
  ⟨s,x,y,y.map Sym.digit,ns,ws,q₀,tab,z,w⟩

def ticks (s x y : Word) (d n : ℕ) := s.length+x.length+y.length+4 + (d+2+(n+1))

theorem execute (onP : F3SignedCell.OnProd P M) (put : F3SignedCell.Installed P)
    (ins : Installed P) (clean : spare b)
    (s y : Word) (ns ws : Tape)
    (d : Walk ReadDepth.fetch (ReadDepth.enter tab q₀) l (.done tab q₀ stepCount))
    (g : Walk QuotientPass.fetch (QuotientPass.enter x stepCount tab) n
      (.done neg x mag tab)) :
    let a := QuotientRow.load q₀ (input s x y ns ws) tab
    let v := QuotientRow.PC.done (output s x y ns ws q₀ tab neg mag)
    Walk QuotientRow.fetch a (ticks s x y l n) v ∧
    Run P (pos D b a) (pos D b v) (ticks s x y l n) := by
  intro a v
  let read := QuotientRow.PC.readRow q₀ tab (.row s x y (y.map Sym.digit) ns ws)
  let inD := QuotientRow.PC.depth s x y (y.map Sym.digit) ns ws
  let inQ := QuotientRow.PC.quotient s y (y.map Sym.digit) ns ws q₀
  let depthIn := inD (ReadDepth.enter tab q₀)
  let depthOut := inD (.done tab q₀ stepCount)
  let qIn := inQ (QuotientPass.enter x stepCount tab)
  let qOut := inQ (.done neg x mag tab)
  have e₁ : Stage P (pos D b read) (pos D b depthIn) 1 :=
    issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)
  have e₂ : Stage P (pos D b depthOut) (pos D b qIn) 1 :=
    issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)
  have e₃ : Stage P (pos D b qOut) (pos D b v) 1 :=
    issue ins b _ _ _ _ rfl (by intro i; cases i <;> rfl)
  have measure : ticks s x y l n = s.length+x.length+y.length+4 + (1+(l+(1+(n+1)))) :=
    by unfold ticks; omega
  rw [measure]
  constructor
  · apply Inlet.join (QuotientRow.front q₀ tab s x y ns ws)
    apply Inlet.join (show Walk QuotientRow.fetch read 1 depthIn from .next rfl .refl)
    apply Inlet.join (QuotientRow.depth s x y (y.map Sym.digit) ns ws d)
    apply Inlet.join (show Walk QuotientRow.fetch depthOut 1 qIn from .next rfl .refl)
    apply Inlet.join (QuotientRow.quotient q₀ s y (y.map Sym.digit) ns ws g)
    exact .next rfl .refl
  · have dep := depth_run ins b s x y ns ws d
    have q : Run P (pos D b qIn) (pos D b qOut) n :=
      loop onP put ins clean s y ns ws q₀ (u:=QuotientPass.enter x stepCount tab) trivial g
    exact (front ins b s x y ns ws q₀ tab).timed.join
      (e₁.timed.join (dep.timed.join (e₂.timed.join (q.join e₃.timed))))

open ProductSweep (tape Mirrors Width)
open NoPECoefficientDivisionWriteback (num)
open MomentSyntheticQuotient (quotientCoeff)

theorem generated (onP : F3SignedCell.OnProd P M) (put : F3SignedCell.Installed P)
    (ins : Installed P) (clean : spare b)
    {ws' : List Word} {f width r : ℕ} {polynomial : Array ℤ}
    (len : x.length=f+1) (fits : f+1≤width) (nr : r≤n)
    (count : ws'.length=n+1) (wide : Width width ws') (corr : Mirrors ws' polynomial)
    (round : Stack.encode q₀=Stack.encode (ReadDepth.tally r)) (s y : Word) (ns ws : Tape) :
    let v := quotientCoeff (IntegerProductTable.read polynomial) f (num x) n r
    let tab := tape ws'
    let u := QuotientRow.load q₀ (input s x y ns ws) tab
    ∃ i mag, let w := QuotientRow.PC.done (output s x y ns ws q₀ tab (decide (v<0)) mag)
      Walk QuotientRow.fetch u i w ∧
      Run P (pos D b u) (pos D b w) i ∧
      num mag=v.natAbs ∧ (v=0 → mag=[]) ∧
      mag.length ≤ QuotientPass.span width (f+1) (n-r) ∧
      i ≤ s.length+x.length+y.length+4 + QuotientRow.work width (f+1) n r := by
  intro v tab u
  have actual := Stack.encode_injective round
  subst q₀
  obtain ⟨i,z,w,go,value,amount,empty,lim,time⟩ := QuotientPass.run len fits count wide corr r
  subst z
  obtain ⟨walk,path⟩ := execute onP put ins clean s y ns ws (ReadDepth.run ws' count nr) go
  refine ⟨_,w,walk,path,amount,empty,lim,?_⟩
  have bound := ProductSweep.tape_bound wide
  rw [count] at bound
  unfold ticks QuotientRow.work
  omega


/-- The same finite table carries the product scan and the quotient.
Neither the multiplication block nor the signed cell needs a clone. -/
theorem assembly (P : Host D) (M : Aux D) {H : ℕ} (h : Short P H) :
    let T := ExecutedPrice.RealClock.Scan.table (F3SignedCell.attach (route (attach P))) M
    Mounted T M ∧ Wired T ∧ Installed T ∧ Short T (max 2 H) ∧
      ∀ i : Fin (q D), i.val < D → T.code i = P.code i := by
  intro T
  obtain ⟨arith,wire,cost,low⟩ := route_ready (attach P) M (short h)
  refine ⟨arith,wire,mounted M (inherit_rows (installed P) ?_),?_,?_⟩
  · intro i hi
    have same : (F3SignedCell.attach (route (attach P))).code i = (route (attach P)).code i := by
      apply F3SignedCell.untouched
      rintro j rfl
      have hpc := F3SignedCell.internal_label D j
      unfold F3SignedCell.internal at hpc
      unfold owns at hi
      omega
    refine same.trans (route_keep _ ?_)
    intro he
    have e : i.val = D+10008 := congrArg Fin.val he
    unfold owns at hi
    omega
  · simpa only [show max 2 (max 1 H)=max 2 H by omega] using cost
  intro i hi
  exact (low i hi).trans (elsewhere P (by unfold owns; omega))

/-- Split the *given* execution at the returned sign and word.
The following .q → .d jump is still outstanding. -/
theorem through {α : Type} {F : α → Request α} {f : QuotientRow.PC → α} {endpt : α}
    (onP : F3SignedCell.OnProd P M) (put : F3SignedCell.Installed P)
    (ins : Installed P) (clean : spare b)
    {cells : List Word} {a width r : ℕ} {polynomial : Array ℤ}
    (len : x.length=a+1) (fits : a+1≤width) (nr : r≤n)
    (count : cells.length=n+1) (wide : Width width cells) (corr : Mirrors cells polynomial)
    (round : Stack.encode q₀=Stack.encode (ReadDepth.tally r)) (s y : Word) (ns ws : Tape)
    (hf : SignedCuts.Sub QuotientRow.fetch F f) (stop : SignedCuts.Ended F endpt)
    (all : Walk F (f (QuotientRow.load q₀ (input s x y ns ws) (tape cells))) m endpt) :
    let v := quotientCoeff (IntegerProductTable.read polynomial) a (num x) n r
    let u := QuotientRow.load q₀ (input s x y ns ws) (tape cells)
    ∃ i w j τ, let z := QuotientRow.PC.done (output s x y ns ws q₀ (tape cells) (decide (v<0)) w)
      m=i+j ∧ Walk QuotientRow.fetch u i z ∧ Walk F (f z) j endpt ∧
      Trace P (pos D b u) (pos D b z) i τ ∧
      num w=v.natAbs ∧ (v=0 → w=[]) ∧
      w.length ≤ QuotientPass.span width (a+1) (n-r) ∧
      i ≤ s.length+x.length+y.length+4 + QuotientRow.work width (a+1) n r := by
  intro v u
  obtain ⟨i,w,g,⟨τ,t⟩,value,empty,cap,bound⟩ :=
    generated onP put ins clean len fits nr count wide corr round s y ns ws
  obtain ⟨j,e,rest⟩ := SignedCuts.cut (hf.walk g) all stop
  exact ⟨i,w,j,τ,e,g,rest,t,value,empty,cap,bound⟩

/-- Values read on entry. Port 121 remains external to the quotient:
it is the saved sign of the preceding accumulator. -/
structure Start (c : Cfg D) (p : Inlet.Port) (q₀ : Tape) (t : ProductSweep.Tape) : Prop where
  label : c.pc.val = D+2^23
  scale : c.stacks 8 = p.scale
  nodes : c.stacks 9 = p.nodes
  weights : c.stacks 10 = p.weights
  round : c.stacks 135 = q₀
  table : c.stacks 169 = t.map ProductInit.cell
  clear : ∀ i : Fin k, (89 ≤ i.val ∧ i.val ≤ 120) ∨ i.val=125 → c.stacks i=[]

variable {c : Cfg D} {p : Inlet.Port}

theorem Start.initial (h : Start c p q₀ tab) :
    pos D c.stacks (QuotientRow.load q₀ p tab) = c := by
  let v : Fields := {scale:=p.scale,nodes:=p.nodes,weights:=p.weights,round:=q₀,tab:=tab}
  have eq : file c.stacks v = c.stacks := by
    funext i
    by_cases e : ∃ l, port l=i
    · obtain ⟨l,rfl⟩ := e
      rw [take]
      cases l <;> first
        | exact h.scale.symm
        | exact h.nodes.symm
        | exact h.weights.symm
        | exact h.round.symm
        | exact h.table.symm
        | exact (h.clear _ (by decide)).symm
    exact untouched _ _ (not_exists.mp e)
  have same : pc D .boot = c.pc := Fin.ext h.label.symm
  change (⟨pc D .boot,file c.stacks v⟩ : Cfg D) = c
  rw [same,eq]

theorem Start.spare (h : Start c p q₀ tab) : Quotient.spare c.stacks := by
  intro i hi
  exact h.clear i (by omega)

def terminal (D : ℕ) (b : Bank) (r : QuotientRow.Result) :=
  pos D b (.done r)

theorem ports (D : ℕ) (b : Bank) (r : QuotientRow.Result) :
    let z := terminal D b r
    z.pc.val = D+10022 ∧
    z.stacks 8 = bits r.scale ∧ z.stacks 9 = r.nodes ∧ z.stacks 10 = r.weights ∧
    z.stacks 110 = bits r.node ∧ z.stacks 117 = bits r.weight ∧
    z.stacks 118 = bits r.weight ∧ z.stacks 119 = bits r.magnitude ∧
    z.stacks 120 = bits [r.negative] ∧ z.stacks 135 = r.round ∧
    z.stacks 169 = r.cells.map ProductInit.cell ∧
    (∀ i : Fin k, (89 ≤ i.val ∧ i.val ≤ 109) ∨ (111 ≤ i.val ∧ i.val ≤ 116) →
      b i = [] → z.stacks i=[]) ∧
    ∀ i : Fin k, (i.val < 8 ∨ 10 < i.val ∧ i.val < 89 ∨ 120 < i.val) →
      i ≠ 135 → i ≠ 169 → z.stacks i = b i := by
  intro z
  let v := result r
  simp only [bits_eq]
  refine ⟨rfl,take b v .scale,take b v .nodes,take b v .weights,take b v .x,
    take b v .y,take b v .shifts,take b v .mag,take b v .neg,take b v .round,
    take b v .tab,?_,?_⟩
  · intro i hi old
    change file b v i = []
    by_cases e : ∃ l, port l=i
    · obtain ⟨l,rfl⟩ := e
      rw [take]
      cases l <;> first | rfl | exact (by exfalso; revert hi; decide)
    exact (untouched b v (not_exists.mp e)).trans old
  intro i hi hn ht
  apply untouched
  intro l e
  subst i
  cases l <;> first | exact hn rfl | exact ht rfl | exact (by revert hi; decide)

/-- The loop sign at 121 and all seven persistent row inputs are
untouched even during internal arithmetic, not just at return. -/
def protectedPort (j : Fin k) : Prop :=
  j.val ≤ 7 ∨ (121 ≤ j.val ∧ j.val ≤ 134) ∨ j.val = 136

theorem Trace.protected {τ : ℕ → ℕ} (g : Trace P u v n τ) (i : ℕ) (hi : i ≤ τ n)
    (j : Fin k) (off : protectedPort j) :
    ((next P)^[i] u).stacks j = u.stacks j := by
  apply g.run.keep i hi j
  refine ⟨by unfold F3SignedCell.outer; unfold protectedPort at off; omega,?_⟩
  rintro l rfl
  cases l <;> revert off <;> unfold protectedPort <;> decide

theorem Trace.safe {τ : ℕ → ℕ} (g : Trace P u v n τ) (i : ℕ) (hi : i < τ n) :
    let a := (next P)^[i] u
    ¬ C7R6StackTable.halted P.control a ∧ D+23 ≤ a.pc.val ∧
    (∀ z, a.pc ≠ ExecutedPrice.RealClock.Front.headPC D z) ∧ a.pc ≠ leave D := by
  intro a
  obtain ⟨h,live⟩ := g.run.live i hi
  change privatePC D a.pc at h
  unfold privatePC owns F3SignedCell.internal at h
  refine ⟨live,by omega,?_,?_⟩
  · intro z e
    have p : a.pc.val = D+9964+(if z then 1 else 0) := congrArg Fin.val e
    split at p <;> omega
  intro e
  have p : a.pc.val = D+10022 := congrArg Fin.val e
  omega

theorem Trace.cost {τ : ℕ → ℕ} (g : Trace P u v n τ) :
    n ≤ τ n ∧ τ n ≤ 16*n := by
  have inc := g.marks
  obtain ⟨steps⟩ := inc
  have aux (i : ℕ) (hi : i ≤ n) : i ≤ τ i ∧ τ i ≤ 16*i := by
    induction i with
    | zero => rw [g.zero]; omega
    | succ i ih =>
      have pre := ih (by omega)
      have h := steps i hi
      omega
  exact aux n le_rfl
end
end Coconut.F3ProductProgram.Quotient

namespace Coconut.F3ProductProgram.Rows

open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k)
open ExecutedPrice.RealClock
open ExecutedPrice.RealClock.Front (headPC)
open ExecutedPrice.RealClock.Scan (Cfg)
open ParallelStore (RuleX Edit Short next)
open F4EncodedPopGate (glyph)
open Inlet (Tape)
open ProductCell (Word)
open F3SignedCell (bits bits_eq)

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {D : ℕ} {P : Host D} {A : Aux D}

/-- Both returns in the denominator and both signs at a row boundary
are real states; the only test at a boundary is on the two tails. -/
inductive Branch where
  | test (s : Bool)
  | quotient
  | factor (s : Bool)
  deriving DecidableEq

def addr (D : ℕ) : Branch → Fin (q D)
  | .test s => headPC D s
  | .quotient => Quotient.leave D
  | .factor s => F3Denominator.exit D s

def bound (D : ℕ) (i : Fin (q D)) :=
  (D+9964 ≤ i.val ∧ i.val ≤ D+9965) ∨ (D+10020 ≤ i.val ∧ i.val ≤ D+10022)

theorem addr_bound (D : ℕ) (a : Branch) : bound D (addr D a) := by
  cases a with
  | test s =>
    left
    change _ ≤ D+9964+(if s then 1 else 0) ∧ D+9964+(if s then 1 else 0) ≤ _
    split <;> omega
  | quotient => right; change _ ≤ D+10022 ∧ D+10022 ≤ _; omega
  | factor s =>
    right
    change _ ≤ D+10020+s.toNat ∧ D+10020+s.toNat ≤ _
    cases s <;> simp

def branchIndex : Branch → ℕ
  | .test s => 9964+s.toNat
  | .quotient => 10022
  | .factor s => 10020+s.toNat

theorem addr_val (D : ℕ) (i : Branch) : (addr D i).val = D+branchIndex i := by
  cases i with
  | quotient => rfl
  | test s => cases s <;> rfl
  | factor s => cases s <;> rfl

theorem injective (D : ℕ) : Function.Injective (addr D) := by
  have inj : Function.Injective branchIndex := by
    intro i j
    cases i <;> cases j
    all_goals try (rename_i a b; cases a <;> cases b)
    all_goals try (rename_i a; cases a)
    all_goals decide
  intro i j eq
  have h := congrArg Fin.val eq
  rw [addr_val,addr_val] at h
  exact inj (Nat.add_left_cancel h)

abbrev Top := Fin k → Option (Fin 4)
abbrev Write := Fin k → Edit 4 k

def hold (i : Fin k) : Edit 4 k := ⟨[],.copy i⟩
def lit (j : Fin k) (d : Fin 4) : Write :=
  fun i => if i = j then ⟨[d],.empty⟩ else hold i

def pack (z : Bool) : Write := fun i =>
  if i=8 then ⟨[3],.empty⟩
  else if i=136 then ⟨[3],.copy 136⟩
  else if i=122 then ⟨[glyph z],.empty⟩
  else if i=123 then ⟨[],.copy 8⟩
  else hold i

def cmd (D : ℕ) (h : Top) : Branch → RuleX (q D) 4 k
  | .test s =>
    if h 9=none ∧ h 10=none then ⟨SupplyExit.pc D s .clear,hold⟩
    else ⟨Quotient.pc D .boot,lit 121 (glyph s)⟩
  | .quotient => ⟨F3Denominator.pc D .look,lit 111 1⟩
  | .factor z => ⟨F3Stash.entry D,pack z⟩

def wire (P : Host D) : Host D where
  code := Function.extend (addr D) (fun a h => some (cmd D h a)) P.code

def Connected (P : Host D) := ∀ a h, P.code (addr D a) h = some (cmd D h a)

theorem connected (P : Host D) : Connected (wire P) := by
  intro a h
  simp only [wire,(injective D).extend_apply]

theorem away (P : Host D) {i : Fin (q D)} (off : ¬ bound D i) :
    (wire P).code i = P.code i := by
  have h : ¬ ∃ a, addr D a = i := by
    rintro ⟨a,rfl⟩
    exact off (addr_bound _ _)
  simp only [wire,Function.extend_apply' _ _ _ h]

theorem wire_short {H : ℕ} (h : Short P H) : Short (wire P) (max 1 H) := by
  intro b i
  by_cases got : ∃ a, addr D a = b.1
  · obtain ⟨a,e⟩ := got
    simp only [ParallelStore.edit,ParallelStore.decode,← e,wire,(injective D).extend_apply]
    apply le_trans _ (le_max_left _ _)
    cases a with
    | test s =>
      simp only [cmd]
      split_ifs <;> simp [lit,hold]
      split_ifs <;> simp
    | quotient => simp only [cmd,lit]; split_ifs <;> simp [hold]
    | factor s => simp only [cmd,pack]; split_ifs <;> simp [hold]
  have off : (wire P).code b.1 = P.code b.1 := by
    simp only [wire,Function.extend_apply' _ _ _ got]
  simpa only [ParallelStore.edit,ParallelStore.decode,off] using (h b i).trans (le_max_right 1 H)

def attach (P : Host D) : Host D :=
  Quotient.attach (F3Denominator.attach (F3Stash.attach (SupplyExit.install (wire P))))

def host (P : Host D) := F3SignedCell.attach (route P)

def program (P : Host D) (A : Aux D) := Scan.table (host P) A

structure Installed (U : Host D) : Prop where
  wires : Connected U
  quotient : Quotient.Installed U
  denominator : F3Denominator.Installed U
  stash : F3Stash.Installed U
  exit : SupplyExit.Installed U

theorem short {H : ℕ} (h : Short P H) : Short (attach P) (max 2 H) := by
  have amount : Short (SupplyExit.install (wire P)) (max 2 H) := by
    simpa only [show max 2 (max 1 H) = max 2 H by omega] using SupplyExit.short (wire_short h)
  have step := F3Denominator.short (F3Stash.short amount (by omega)) (by omega)
  simpa only [attach,show max 1 (max 2 H) = max 2 H by omega] using Quotient.short step

theorem installed (P : Host D) : Installed (attach P) := by
  let a := wire P
  let b := SupplyExit.install a
  let c := F3Stash.attach b
  let d := F3Denominator.attach c
  refine ⟨?_,Quotient.installed d,?_,?_,?_⟩
  · intro t h
    have g := addr_bound D t
    unfold bound at g
    change (Quotient.attach d).code _ _ = _
    rw [Quotient.elsewhere d (by unfold Quotient.owns; omega),
      F3Denominator.outside c (by unfold F3Denominator.localPC; omega),
      F3Stash.outside b (by unfold F3Stash.internal; omega),
      SupplyExit.outside a (by unfold SupplyExit.Inside; omega)]
    exact connected P t h
  · apply (F3Denominator.installed c).inherit_rows
    intro i h
    exact Quotient.elsewhere d (by unfold F3Denominator.localPC at h; unfold Quotient.owns; omega)
  · apply (F3Stash.installed b).inherit_rows
    intro i h
    unfold F3Stash.internal at h
    exact (Quotient.elsewhere d (by unfold Quotient.owns; omega)).trans
      (F3Denominator.outside c (by unfold F3Denominator.localPC; omega))
  · intro z l h
    have g := SupplyExit.inside D z l
    unfold SupplyExit.Inside at g
    change (Quotient.attach d).code _ _ = _
    rw [Quotient.elsewhere d (by unfold Quotient.owns; omega),
      F3Denominator.outside c (by unfold F3Denominator.localPC; omega),
      F3Stash.outside b (by unfold F3Stash.internal; omega)]
    exact SupplyExit.installed a z l h

def used (D : ℕ) (i : Fin (q D)) := bound D i ∨ Quotient.owns D i ∨
  F3Denominator.localPC D i ∨ F3Stash.internal D i ∨ SupplyExit.Inside D i

theorem outside (P : Host D) {i : Fin (q D)} (off : ¬ used D i) :
    (attach P).code i = P.code i := by
  unfold attach
  simp only [used,not_or] at off
  rw [Quotient.elsewhere _ off.2.1,F3Denominator.outside _ off.2.2.1,
    F3Stash.outside _ off.2.2.2.1,SupplyExit.outside _ off.2.2.2.2,away P off.1]

theorem Installed.transfer {Q : Host D} (old : Installed P)
    (same : ∀ i, used D i → Q.code i = P.code i) : Installed Q := by
  refine ⟨?_,Quotient.inherit_rows old.quotient (fun i h => same i (.inr (.inl h))),
    old.denominator.inherit_rows (fun i h => same i (.inr (.inr (.inl h)))),
    old.stash.inherit_rows (fun i h => same i (.inr (.inr (.inr (.inl h))))),?_⟩
  · intro t h
    rw [same _ (.inl (addr_bound _ _))]
    exact old.wires _ _
  intro z l h
  rw [same _ (.inr (.inr (.inr (.inr (SupplyExit.inside _ _ _)))))]
  exact old.exit _ _ _

theorem retained (P : Host D) (A : Aux D) {i : Fin (q D)} (h : used D i) :
    (program P A).code i = P.code i := by
  have range : (i.val = D+9964 ∨ i.val = D+9965) ∨
      (D+10002 ≤ i.val ∧ i.val ≤ D+10007) ∨
      (D+10020 ≤ i.val ∧ i.val ≤ D+10022) ∨ (D+2^20 ≤ i.val ∧ i.val < D+2^24) := by
    unfold used bound Quotient.owns F3Denominator.localPC F3Stash.internal SupplyExit.Inside at h
    omega
  have mid : (host P).code i = P.code i := by
    refine (F3SignedCell.untouched (route P) i ?_).trans (route_keep P ?_)
    · rintro t rfl
      have e := F3SignedCell.internal_label D t
      unfold F3SignedCell.internal at e
      omega
    intro e
    have : i.val = D+10008 := congrArg Fin.val e
    omega
  refine Eq.trans ?_ mid
  rcases range with (a|a)|a|a|a
  · obtain rfl : i = headPC D false := Fin.ext a
    exact Scan.head _ _ _
  · obtain rfl : i = headPC D true := Fin.ext a
    exact Scan.head _ _ _
  · exact Scan.signed_return _ _ (by omega) (by omega)
  · exact Scan.internal _ _ (by omega) (by omega)
  exact Scan.internal _ _ (by omega) (by omega)

theorem deployed {P₀ : Host D} {H : ℕ}
    (high : ∀ i : Fin (q D), D ≤ i.val → P.code i = (attach P₀).code i)
    (cost : Short P H) (A : Aux D) :
    let T := host P
    let U := program P A
    F3SignedCell.Installed T ∧ Wired T ∧ Mounted U A ∧ Wired U ∧
      Installed U ∧ Short U (max 2 H) ∧
      ∀ i : Fin (q D), i.val < D → U.code i = P.code i := by
  intro T U
  obtain ⟨m,w,l,r⟩ := route_ready P A cost
  refine ⟨F3SignedCell.installed _,routed P,m,w,(installed P₀).transfer ?_,l,r⟩
  intro i h
  refine (retained P A h).trans (high i ?_)
  unfold used bound Quotient.owns F3Denominator.localPC F3Stash.internal SupplyExit.Inside at h
  omega

def head (c : Cfg D) := ∃ z, c.pc = headPC D z

def low (b : Bank) (c : Cfg D) := ∀ i : Fin k, i.val ≤ 7 → c.stacks i = b i

def safe (P : Host D) (b : Bank) (c : Cfg D) :=
  ¬ C7R6StackTable.halted P.control c ∧ c.pc.val ≠ D+2 ∧ c.pc.val ≠ D+3 ∧ low b c

/-- The last configuration is not run by this interval. Only an initial
test may be at a row boundary. -/
structure Path (P : Host D) (a c : Cfg D) (e : ℕ) : Prop where
  last : (next P)^[e] a = c
  live : ∀ i < e, safe P a.stacks ((next P)^[i] a)
  hold : low a.stacks c
  middle : ∀ i < e, 0 < i → ¬ head ((next P)^[i] a)

variable {a c d : Cfg D} {e f : ℕ}

theorem Path.join (h : Path P a c e) (g : Path P c d f) (nh : ¬ head c) :
    Path P a d (e+f) := by
  have eq (i : ℕ) : (next P)^[e+i] a = (next P)^[i] c := by
    rw [Nat.add_comm,Function.iterate_add_apply,h.last]
  refine ⟨(eq _).trans g.last,?_,fun i hi => (g.hold i hi).trans (h.hold i hi),?_⟩
  · intro i hi
    by_cases l : i < e
    · exact h.live _ l
    rw [← Nat.add_sub_of_le (le_of_not_gt l),eq]
    obtain ⟨run,left,right,keep⟩ := g.live (i-e) (by omega)
    exact ⟨run,left,right,fun j hj => (keep j hj).trans (h.hold j hj)⟩
  intro i hi pos
  by_cases l : i < e
  · exact h.middle i l pos
  rw [← Nat.add_sub_of_le (le_of_not_gt l),eq]
  by_cases w : i-e=0
  · rw [w,Function.iterate_zero_apply]; exact nh
  exact g.middle _ (by omega) (by omega)

theorem Path.prefix (h : Path P a c e) {b : Bank} (old : low b a) (i : ℕ) (hi : i < e) :
    safe P b ((next P)^[i] a) ∧ (0 < i → ¬ head ((next P)^[i] a)) := by
  obtain ⟨run,left,right,keep⟩ := h.live i hi
  exact ⟨⟨run,left,right,fun j hj => (keep j hj).trans (old j hj)⟩,h.middle i hi⟩

theorem not_head (h : c.pc.val < D+9964 ∨ D+9965 < c.pc.val) : ¬ head c := by
  rintro ⟨z,e⟩
  have v : c.pc.val = D+9964+(if z then 1 else 0) := congrArg Fin.val e
  split at v <;> omega

theorem issue (ins : Installed P) {l : Branch} (label : a.pc = addr D l)
    {t : Fin (q D)} {w : Write} (row : cmd D (fun i => (a.stacks i).head?) l = ⟨t,w⟩)
    (keep : ∀ i : Fin k, i.val ≤ 7 → w i = Rows.hold i) :
    Path P a ⟨t,fun i => (w i).read a.stacks⟩ 1 := by
  have h := ins.wires l (fun i => (a.stacks i).head?)
  rw [← label,row] at h
  obtain ⟨st,live,_⟩ := ParallelStore.write_at (b:=a.stacks) h
  have range := addr_bound D l
  rw [← label] at range
  unfold bound at range
  refine ⟨st,?_,?_,by intro i hi hp; omega⟩
  · intro i hi
    obtain rfl : i=0 := by omega
    change safe P a.stacks a
    exact ⟨live,by omega,by omega,fun _ _ => rfl⟩
  intro i hi
  change (w i).read a.stacks = a.stacks i
  rw [keep i hi]
  rfl

theorem quotient {τ : ℕ → ℕ} (g : Quotient.Trace P a c e τ) : Path P a c (τ e) := by
  refine ⟨g.run.last,?_,?_,?_⟩
  · intro i hi
    obtain ⟨h,lo,_⟩ := g.safe i hi
    exact ⟨h,by omega,by omega,fun j hj => g.protected i hi.le j (.inl hj)⟩
  · rw [← g.run.last]
    exact fun j hj => g.protected _ le_rfl j (.inl hj)
  · rintro i hi _ ⟨s,atHead⟩
    exact (g.safe i hi).2.2.1 s atHead

theorem denominator {τ : ℕ → ℕ} (g : F3Denominator.Trace P a c e τ) :
    Path P a c (τ e) := by
  refine ⟨g.last,?_,?_,?_⟩
  · intro i hi
    have lo := (g.no_exit i hi).1
    exact ⟨(g.live i hi).2,by omega,by omega,(g.protected i hi.le).1⟩
  · rw [← g.last]
    exact (g.protected _ le_rfl).1
  intro i hi _
  have loc := (g.live i hi).1
  unfold F3Denominator.internal F3Denominator.localPC at loc
  apply not_head
  omega

theorem stash (g : F3Stash.Run P a c e) : Path P a c e := by
  refine ⟨g.last,?_,?_,?_⟩
  · intro i hi
    have lo := (g.live i hi).1.1
    exact ⟨(g.live i hi).2,by omega,by omega,
      fun j hj => g.save i hi.le j (by unfold F3Stash.outer; omega)⟩
  · rw [← g.last]
    exact fun j hj => g.save _ le_rfl j (by unfold F3Stash.outer; omega)
  intro i hi _
  have lo := (g.live i hi).1.1
  apply not_head
  omega

/-- Resident fields at a row boundary. The accumulator uses ports
131/132 while both banks of temporary arithmetic ports are empty. -/
structure ResidentRow (c : Cfg D) (u : FactorLoop.Constants) (v : FactorLoop.Carry)
    (acc : Tape) (z : Bool) (x k₀ : Word) : Prop where
  label : c.pc = headPC D z
  len : c.stacks 0 = u.length
  precision : c.stacks 133 = u.precision
  round : c.stacks 135 = u.round
  scale : c.stacks 8 = v.cursor.scale
  nodes : c.stacks 9 = v.cursor.nodes
  weights : c.stacks 10 = v.cursor.weights
  prior : c.stacks 136 = v.prior
  cells : c.stacks 169 = v.table.map ProductInit.cell
  acc : c.stacks 134 = acc
  sum : c.stacks 131 = bits x
  marks : c.stacks 132 = bits k₀
  clean : ∀ i : Fin k, 89 ≤ i.val → i.val ≤ 130 → c.stacks i = []

def matchesRow (acc : Tape) (v : FactorLoop.PC) (s : Bool) (x m : Word) (c : Cfg D) :=
  match v with
  | .head u w => ResidentRow c u w acc s x m
  | _ => False

theorem observe {acc : Tape} {v : FactorLoop.PC} {z : Bool} {x m : Word}
    (h : matchesRow acc v z x m c) :
    head c ∧ (c.stacks 132).length=m.length := by
  cases v <;> try contradiction
  case head u w =>
    change ResidentRow c u w acc z x m at h
    exact ⟨⟨z,h.label⟩,by rw [h.marks,bits_eq,List.length_map]⟩

variable {u : FactorLoop.Constants} {v : FactorLoop.Carry} {acc sc pr : Tape}
  {sign : Bool} {x m : Word} {tab : ProductSweep.Tape}

theorem clear (ins : Installed P)
    (h : ResidentRow a u ⟨⟨sc,[],[]⟩,pr,tab⟩ acc sign x m) :
    Path P a ⟨SupplyExit.pc D sign .clear,a.stacks⟩ 1 ∧
    SupplyExit.Entry sign u acc sc pr tab m x ⟨SupplyExit.pc D sign .clear,a.stacks⟩ := by
  refine ⟨?_,rfl,h.len,h.precision,h.acc,h.round,h.scale,h.prior,h.cells,?_,?_⟩
  · have ns : a.stacks 9 = [] := h.nodes
    have ws : a.stacks 10 = [] := h.weights
    exact issue ins (l:=.test sign) h.label (w:=hold) (by simp [cmd,ns,ws]) (fun _ _ => rfl)
  · exact h.sum.trans (bits_eq x)
  exact h.marks.trans (bits_eq m)

def set (b : Bank) (i : Fin k) (g : Fin 4) := Function.update b i [g]

theorem lit_read (b : Bank) (i : Fin k) (g : Fin 4) :
    (fun j => (lit i g j).read b) = set b i g := by
  funext j
  by_cases e : j = i
  · subst j
    rw [set,Function.update_self,lit,if_pos rfl]
    rfl
  rw [set,Function.update_of_ne e,lit,if_neg e]
  rfl

def beginQ (a : Cfg D) (z : Bool) : Cfg D :=
  ⟨Quotient.pc D .boot,set a.stacks 121 (glyph z)⟩

theorem begin_row (ins : Installed P) (h : ResidentRow a u v acc sign x m)
    (ne : v.cursor.nodes ≠ []) :
    Path P a (beginQ a sign) 1 ∧
      Quotient.Start (beginQ a sign) v.cursor u.round v.table := by
  have move := issue ins (l:=.test sign) h.label
    (t:=Quotient.pc D .boot) (w:=lit 121 (glyph sign)) (by simp [cmd,h.nodes,ne]) (by
      intro i hi
      have g : i ≠ 121 := fun e => by subst i; revert hi; decide
      simp only [lit,if_neg g])
  rw [lit_read] at move
  refine ⟨move,rfl,?_,?_,?_,?_,?_,?_⟩
  · exact (Function.update_of_ne (show (8 : Fin k) ≠ 121 by decide) [glyph sign] a.stacks).trans h.scale
  · exact (Function.update_of_ne (show (9 : Fin k) ≠ 121 by decide) [glyph sign] a.stacks).trans h.nodes
  · exact (Function.update_of_ne (show (10 : Fin k) ≠ 121 by decide) [glyph sign] a.stacks).trans h.weights
  · exact (Function.update_of_ne (show (135 : Fin k) ≠ 121 by decide) [glyph sign] a.stacks).trans h.round
  · exact (Function.update_of_ne (show (169 : Fin k) ≠ 121 by decide) [glyph sign] a.stacks).trans h.cells
  intro i hi
  have e : i ≠ 121 := by rintro rfl; revert hi; decide
  exact (Function.update_of_ne e [glyph sign] a.stacks).trans (h.clean i (by omega) (by omega))

theorem initial {p : Inlet.Port}
    (h : PackedEntry.terminal (FrontSpace.entry D) a p)
    (len : a.stacks 0=u.length) (prec : a.stacks 133=u.precision)
    (round : a.stacks 135=u.round) (act : a.stacks 134=acc)
    (clear : ∀ i : Fin k, 89 ≤ i.val → i.val ≠ 133 → i.val ≠ 134 → i.val ≠ 135 →
      a.stacks i=[])
    (tab : ProductSweep.Tape) :
    ResidentRow (F3ProductProgram.head D a.stacks tab) u ⟨p,[],tab⟩ acc false [] [] := by
  have other (i : Fin k) (ne : i ≠ 169) :
      (F3ProductProgram.head D a.stacks tab).stacks i = a.stacks i :=
    Function.update_of_ne ne _ _
  refine ⟨rfl,(other _ (by decide)).trans len,(other _ (by decide)).trans prec,
    (other _ (by decide)).trans round,(other _ (by decide)).trans h.2.1,
    (other _ (by decide)).trans h.2.2.1,(other _ (by decide)).trans h.2.2.2,
    (other _ (by decide)).trans (clear _ (by decide) (by decide) (by decide) (by decide)),
    by simp only [F3ProductProgram.head,updated,Function.update_self],(other _ (by decide)).trans act,?_,?_,?_⟩
  · exact (other _ (by decide)).trans (clear _ (by decide) (by decide) (by decide) (by decide))
  · exact (other _ (by decide)).trans (clear _ (by decide) (by decide) (by decide) (by decide))
  intro i lo hi
  apply (other i ?_).trans (clear i lo (by omega) (by omega) (by omega))
  rintro rfl
  revert hi
  decide

def beginD (a : Cfg D) : Cfg D :=
  ⟨F3Denominator.pc D .look,set a.stacks 111 1⟩

def beginS (a : Cfg D) (z : Bool) : Cfg D :=
  ⟨F3Stash.entry D,fun i => (pack z i).read a.stacks⟩

theorem start_den (ins : Installed P) (h : a.pc.val=D+10022) :
    Path P a (beginD a) 1 := by
  have move := issue ins (l:=.quotient) (a:=a) (Fin.ext h)
    (t:=F3Denominator.pc D .look) (w:=lit 111 1) rfl (by
      intro i hi
      have g : i ≠ 111 := by rintro rfl; revert hi; decide
      simp only [lit,if_neg g])
  rw [lit_read] at move
  exact move

theorem start_stash (ins : Installed P) {z : Bool} (h : a.pc.val=D+10020+z.toNat) :
    Path P a (beginS a z) 1 := by
  apply issue ins (l:=.factor z) (a:=a) (Fin.ext h) (t:=F3Stash.entry D) (w:=pack z) rfl
  intro i hi
  have ne (j : Fin k) (hj : 7 < j.val) : i ≠ j := fun e => (not_lt_of_ge hi (e.symm ▸ hj))
  simp only [pack,if_neg (ne 8 (by decide)),if_neg (ne 136 (by decide)),
    if_neg (ne 122 (by decide)),if_neg (ne 123 (by decide))]

theorem readS (c : Cfg D) (z : Bool) {i : Fin k}
    (h : i.val ≠ 8 ∧ i.val ≠ 136 ∧ i.val ≠ 122 ∧ i.val ≠ 123) :
    (beginS c z).stacks i = c.stacks i := by
  have ne₁ : i≠8 := fun e => h.1 (congrArg Fin.val e)
  have ne₂ : i≠136 := fun e => h.2.1 (congrArg Fin.val e)
  have ne₃ : i≠122 := fun e => h.2.2.1 (congrArg Fin.val e)
  have ne₄ : i≠123 := fun e => h.2.2.2 (congrArg Fin.val e)
  simp only [beginS,pack,if_neg ne₁,if_neg ne₂,if_neg ne₃,if_neg ne₄]
  rfl
theorem set_ne (b : Bank) {i j : Fin k} (ne : i≠j) (g : Fin 4) :
    set b j g i = b i := by rw [set,Function.update_of_ne ne]


def endQ (a : Cfg D) (z : Bool) (r : QuotientRow.Result) :=
  Quotient.terminal D (beginQ a z).stacks r

theorem q_keep (a : Cfg D) (z : Bool) (r : QuotientRow.Result) (i : Fin k)
    (off : i.val < 8 ∨ 10 < i.val ∧ i.val < 89 ∨ 121 < i.val) (nr : i ≠ 135) (nt : i ≠ 169) :
    (endQ a z r).stacks i = a.stacks i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,keep⟩ := Quotient.ports D (beginQ a z).stacks r
  have e : i ≠ 121 := by rintro rfl; revert off; decide
  exact (keep i (by omega) nr nt).trans (set_ne a.stacks e (glyph z))

theorem q_reset (h : ResidentRow a u v acc sign x m) (r : QuotientRow.Result)
    (j : Fin k) (hj : F3Stash.initialEmpty j) :
    (endQ a sign r).stacks j = [] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,clean,_⟩ := Quotient.ports D (beginQ a sign).stacks r
  unfold F3Stash.initialEmpty at hj
  have old := h.clean j (by omega) (by omega)
  by_cases e : 124 ≤ j.val
  · exact (q_keep _ _ _ _ (by omega) (by rintro rfl; revert hj; decide)
      (by rintro rfl; revert hj; decide)).trans old
  have ne : j ≠ 121 := by rintro rfl; revert hj; decide
  exact clean _ (by omega) ((set_ne a.stacks ne (glyph sign)).trans old)

theorem to_den (ins : Installed P) (h : ResidentRow a u v acc sign x m)
    (r : QuotientRow.Result) :
    let q := endQ a sign r
    Path P q (beginD q) 1 ∧ F3Denominator.Start (beginD q) r.node v.prior r.nodes := by
  intro q
  obtain ⟨pc,_,right,_,node,_⟩ := Quotient.ports D (beginQ a sign).stacks r
  have preserve (i : Fin k) (ne : i ≠ 111) : (beginD q).stacks i = q.stacks i :=
    Function.update_of_ne ne _ _
  refine ⟨start_den ins pc,rfl,?_,(preserve _ (by decide)).trans right,
    (preserve _ (by decide)).trans (node.trans (bits_eq _)),by simp only [beginD,set,Function.update_self],?_⟩
  · exact (preserve _ (by decide)).trans
      ((q_keep a sign r _ (by decide) (by decide) (by decide)).trans h.prior)
  intro j hj
  unfold F3Denominator.scratch at hj
  exact (preserve j (by rintro rfl; revert hj; decide)).trans
    (q_reset h r j (by unfold F3Stash.initialEmpty; omega))

theorem changed {node : Word} {ns : Tape} {z : Bool} {w : Word}
    (g : F3Denominator.Result (beginD a) c node pr ns z w)
    (i : Fin k) (ne : i≠111) : c.stacks i = a.stacks i :=
  (g.restored i ne).trans (set_ne a.stacks ne 1)

theorem bit_match (v : Word) : bits v = F3ShiftRow.bits v := by
  rw [bits_eq,F3Stash.bits_eq]
  rfl

theorem to_stash {n : ℕ} {q₀ ns ws : Tape} {t : ProductSweep.Tape}
    {s node y mag w : Word} {sq sd : Bool}
    (ins : Installed P) (h : ResidentRow a (FactorLoop.constants n q₀) v acc sign x m)
    (g : F3Denominator.Result
      (beginD (endQ a sign (Quotient.output s node y ns ws q₀ t sq mag)))
      c node v.prior ns sd w) :
    Path P c (beginS c sd) 1 ∧
    F3Stash.Start (beginS c sd) ⟨sign,sq,sd,y⟩ n v.prior mag w s node x m ∧
    (beginS c sd).stacks 9 = ns ∧ (beginS c sd).stacks 10 = ws ∧
    (beginS c sd).stacks 134 = acc ∧ (beginS c sd).stacks 135 = q₀ ∧
    (beginS c sd).stacks 169 = t.map ProductInit.cell := by
  let r := Quotient.output s node y ns ws q₀ t sq mag
  let b := beginS c sd
  let q := endQ a sign r
  obtain ⟨_,scale,_,weights,_,weight,shifts,amount,neg,round,table,_,keep⟩ :=
    Quotient.ports D (beginQ a sign).stacks r
  have same (i : Fin k) (h₁ : i.val≠8 ∧ i.val≠136 ∧ i.val≠122 ∧ i.val≠123)
      (h₂ : i ≠ 111) : b.stacks i = q.stacks i :=
    (readS c sd h₁).trans (changed g i h₂)
  have last (i : Fin k) (h₁ : i.val=0 ∨ (131 ≤ i.val ∧ i.val ≤ 134)) :
      b.stacks i = a.stacks i := by
    have n₁ : i ≠ 111 := by rintro rfl; revert h₁; decide
    have n₂ : i ≠ 135 := by rintro rfl; revert h₁; decide
    have n₃ : i ≠ 169 := by rintro rfl; revert h₁; decide
    exact (same _ (by omega) n₁).trans (q_keep _ _ _ _ (by omega) n₂ n₃)
  refine ⟨start_stash ins g.pc,?_,(readS c sd (by decide)).trans g.right,
    (same _ (by decide) (by decide)).trans weights,(last _ (by decide)).trans h.acc,
    (same _ (by decide) (by decide)).trans round,(same _ (by decide) (by decide)).trans table⟩
  apply F3Stash.Start.of_ports
  · rfl
  · exact (last _ (by decide)).trans h.len
  · exact (last _ (by decide)).trans h.precision
  · rfl
  · exact congrArg (List.cons (3 : Fin 4)) g.left
  · exact (readS c sd (by decide)).trans (g.node.trans (F3Stash.bits_eq _).symm)
  · exact (readS c sd (by decide)).trans (g.value.trans (F3Stash.bits_eq _).symm)
  · exact (same _ (by decide) (by decide)).trans (weight.trans (bit_match _))
  · exact (same _ (by decide) (by decide)).trans (shifts.trans (bit_match _))
  · exact (same _ (by decide) (by decide)).trans (amount.trans (bit_match _))
  · exact (same _ (by decide) (by decide)).trans (neg.trans (bit_match _))
  · refine (same _ (by decide) (by decide)).trans ((keep _ (by decide) (by decide)
      (by decide)).trans ?_)
    change set a.stacks 121 (glyph sign) 121 = F3ShiftRow.bits [sign]
    rw [set,Function.update_self,F3Stash.bits_eq]
    rfl
  · rw [F3Stash.bits_eq]; rfl
  · exact (changed g 8 (by decide)).trans (scale.trans (bit_match _))
  · exact (last _ (by decide)).trans (h.sum.trans (bit_match _))
  · exact (last _ (by decide)).trans (h.marks.trans (bit_match _))
  intro i hi
  have hj := hi
  unfold F3Stash.initialEmpty at hj
  exact (same i (by omega) (by rintro rfl; revert hj; decide)).trans (q_reset h r i hi)

open F4ReciprocalBitStream (frame)
open ProductSweep (tape Mirrors Width)
open ComputedMomentAccumulator (Records)

/-- Restored registers observed outside the two multiplier operands
and the accumulator. No field stores the polynomial in finite control. -/
structure Stored (b : Bank) (u : FactorLoop.Constants) (v : FactorLoop.Carry)
    (acc : Tape) : Prop where
  len : b 0 = u.length
  precision : b 133 = u.precision
  round : b 135 = u.round
  scale : b 8 = v.cursor.scale
  nodes : b 9 = v.cursor.nodes
  weights : b 10 = v.cursor.weights
  prior : b 136 = v.prior
  cells : b 169 = v.table.map ProductInit.cell
  height : b 134 = acc
  clean : ∀ i : Fin k, 89 ≤ i.val → i.val ≤ 130 → b i = []

def readyAt (b : Bank) (u : FactorLoop.PC) (acc : Tape) : Prop :=
  match u with
  | .head c v => Stored b c v acc
  | _ => False

theorem stored {n : ℕ} {q₀ ns ws : Tape} {t : ProductSweep.Tape} {s node mag w : Word}
    {u : F3Stash.Data} {pr : Tape}
    (h : F3Stash.Start a u n pr mag w s node x m)
    (src : a.stacks 9 = ns) (rest : a.stacks 10 = ws)
    (height : a.stacks 134 = acc) (round : a.stacks 135 = q₀)
    (table : a.stacks 169 = t.map ProductInit.cell) :
    let b := F3Stash.base a.stacks (frame s.reverse) (frame node.reverse ++ pr)
    readyAt b (F3Stash.after n pr ns ws q₀ t s node) acc ∧
      ∀ i : Fin k, i.val ≤ 7 → b i = a.stacks i := by
  intro b
  obtain ⟨sc,p,l,cl⟩ := h.final
  refine ⟨⟨(l _ (by unfold F3Stash.outer; decide)).trans h.len,
    (l _ (by unfold F3Stash.outer; decide)).trans h.prec,
    (l _ (by unfold F3Stash.outer; decide)).trans round,sc,
    (l _ (by unfold F3Stash.outer; decide)).trans src,
    (l _ (by unfold F3Stash.outer; decide)).trans rest,p,
    (l _ (by unfold F3Stash.outer; decide)).trans table,
    (l _ (by unfold F3Stash.outer; decide)).trans height,cl⟩,?_⟩
  intro i hi
  exact l i (by unfold F3Stash.outer; omega)

def Prepared (P : Host D) (a : Cfg D) (n : ℕ) (acc : Tape)
    (sg : Bool) (sum marks : Word) (i : ℕ) (out : FactorLoop.PC) (f : Factors) :=
  ∃ (e : ℕ) (b : Bank) (u : F3Stash.Data) (num den : Word),
    0 < e ∧ e ≤ 16*(i+1) ∧ f = F3Stash.request u n num den ∧ readyAt b out acc ∧
    (∀ j : Fin k, j.val ≤ 7 → b j = a.stacks j) ∧
    Path P a (Dual.start D b sg u.sq u.sd (FactorLoop.more n u.y) sum marks
      num.reverse n.bits den.reverse u.y) e

theorem den_bound {σ : ℕ → ℕ} (tr : F3Denominator.Trace P c d e σ) : σ e ≤ 16*e := by
  have lim (i : ℕ) (hi : i ≤ e) : σ i ≤ 16*i := by
    induction i with
    | zero => rw [tr.zero]
    | succ i ih =>
      have pre := ih (by omega)
      have add := (tr.inc i hi).2
      omega
  exact lim _ le_rfl

theorem prepare (h : Installed P) (arith : Mounted P A)
    {i n r depth width : ℕ} {q₀ ns ws pr : Tape} {s node y : Word}
    {cells : List Word} {polynomial : Array ℤ}
    (len : node.length=depth+1) (fits : depth+1 ≤ width) (nr : r ≤ n)
    (count : cells.length=n+1) (wide : Width width cells) (corr : Mirrors cells polynomial)
    (round : Stack.encode q₀ = Stack.encode (ReadDepth.tally r))
    {last out : FactorLoop.PC} {f : Factors}
    (live : ResidentRow a (FactorLoop.constants n q₀)
      ⟨Quotient.input s node y ns ws,pr,tape cells⟩ acc sign x m)
    (go : Walk FactorLoop.fetch (.head (FactorLoop.constants n q₀)
      ⟨Quotient.input s node y ns ws,pr,tape cells⟩) i last)
    (send : FactorLoop.fetch last = .pair out f) :
    Prepared P a n acc sign x m i out f := by
  let C := FactorLoop.constants n q₀
  let t := tape cells
  let v : FactorLoop.Carry := ⟨Quotient.input s node y ns ws,pr,t⟩
  have ended := SignedCuts.pair_end send
  have start : Walk FactorLoop.fetch (.head C v) 1
      (.ratio C.length C.precision (.q pr (QuotientRow.load q₀ v.cursor t))) := .next rfl .refl
  obtain ⟨i₀,cut₀,tail₀⟩ := SignedCuts.cut start go ended
  obtain ⟨first,inQ⟩ := begin_row h live (by simp [Quotient.input,frame])
  have row := SignedCuts.row C.length C.precision
  obtain ⟨i₁,mag,i₂,τ,cut₁,_,tail₁,tr,_,_,_,_⟩ :=
    Quotient.through arith.multiply arith.cell h.quotient inQ.spare len fits nr count wide corr
      round s y ns ws ((SignedCuts.qrow pr).trans row) ended tail₀
  let sq := decide (MomentSyntheticQuotient.quotientCoeff
    (IntegerProductTable.read polynomial) depth (NoPECoefficientDivisionWriteback.num node) n r < 0)
  let res := Quotient.output s node y ns ws q₀ t sq mag
  let saved := RatioRow.save res
  let q := endQ a sign res
  change Quotient.Trace P
    (Quotient.pos D (beginQ a sign).stacks (QuotientRow.load q₀ v.cursor t)) q i₁ τ at tr
  have startQ : Quotient.pos D (beginQ a sign).stacks (QuotientRow.load q₀ v.cursor t) =
      beginQ a sign := inQ.initial
  rw [startQ] at tr
  have qstep : Walk FactorLoop.fetch
      (.ratio C.length C.precision (.q pr (.done res))) 1
      (.ratio C.length C.precision (.d saved (DenominatorPass.enter node pr ns))) := .next rfl .refl
  obtain ⟨i₃,cut₂,tail₂⟩ := SignedCuts.cut qstep tail₁ ended
  obtain ⟨callD,inD⟩ := to_den h live res
  obtain ⟨i₄,sd,w,i₅,σ,cut₃,_,tail₃,ds,df⟩ :=
    F3Denominator.through arith.multiply arith.cell h.denominator inD
      ((SignedCuts.den saved).trans row) ended tail₂
  let d := F3Denominator.finish D (beginD q).stacks node sd w pr ns
  have actual : F3Denominator.Result (beginD q) d node pr ns sd w := df
  obtain ⟨callS,inS,src,rest,height,back,tab⟩ :=
    to_stash (s:=s) (node:=node) (y:=y) (mag:=mag) (sq:=sq) (t:=t) (ns:=ns) (ws:=ws)
      h live actual
  let g : F3Stash.Data := ⟨sign,sq,sd,y⟩
  have seq : Walk FactorLoop.fetch (.ratio C.length C.precision
      (.d saved (.done node sd w pr ns))) i₅ last := tail₃
  obtain ⟨finish,eq,run⟩ := F3Stash.from_ratio h.stash inS (ns:=ns) (ws:=ws)
    (r:=q₀) (tab:=t) seq send
  obtain ⟨st,keep⟩ := stored inS src rest height back tab
  have g₁ := first.join (quotient tr) (not_head (by
    right; change D+9965 < D+2^23; omega))
  have g₂ := g₁.join callD (not_head (by right; change D+9965 < D+10022; omega))
  have g₃ := g₂.join (denominator ds) (not_head (by right; change D+9965 < D+2^22; omega))
  have g₄ := g₃.join callS (not_head (by
    right; change D+9965 < d.pc.val; rw [actual.pc]; omega))
  have g₅ := g₄.join (stash run) (not_head (by
    right; change D+9965 < D+2^20; omega))
  let b := F3Stash.base (beginS d sd).stacks (frame s.reverse) (frame node.reverse ++ pr)
  refine ⟨1+τ i₁+1+σ i₄+1+i₅,b,g,mag,w,by omega,?_,eq,?_,?_,g₅⟩
  · have cap₁ := tr.cost.2
    have cap₂ := den_bound ds
    omega
  · rw [finish]; exact st
  intro j hj
  exact (keep j hj).trans (g₄.hold j hj)

def site (P : Host D) (b : Bank) (acc : Tape) : F3RowChain.Site (Cfg D) where
  next := next P
  safe := safe P b
  head := head
  read c := (c.stacks 132).length
  matchesRow v s x m c := low b c ∧ matchesRow acc v s x m c
  observe h := observe h.2

theorem origin {p : Inlet.Port}
    (h : PackedEntry.terminal (FrontSpace.entry D) a p)
    (len : a.stacks 0=u.length) (prec : a.stacks 133=u.precision)
    (round : a.stacks 135=u.round) (act : a.stacks 134=acc)
    (empty : ∀ i : Fin k, 89 ≤ i.val → i.val ≠ 133 → i.val ≠ 134 → i.val ≠ 135 →
      a.stacks i=[])
    (P : Host D) (tab : ProductSweep.Tape) :
    let first := F3ProductProgram.head D a.stacks tab
    (site P first.stacks acc).matchesRow (FactorLoop.load u p tab) false [] [] first :=
  ⟨fun _ _ => rfl, initial h len prec round act empty tab⟩

variable {N : ℕ} {R : Records (N+1)} {b : Bank}

theorem jump (ins : Installed P) (S : FactorLoop.Spelling R) (q₀ : Tape)
    (cells : List Word) (z : Bool) (sum marks : Word) (c : Cfg D)
    (_count : marks.length = 2*(N+1))
    (match₀ : (site P b acc).matchesRow (F3RowChain.last S q₀ cells) z sum marks c) :
    let rest := FactorLoop.cursor S cells (List.ofFn (fun i : Fin (N+1) => i)) []
    safe P b c ∧ low b (next P c) ∧
    SupplyExit.Entry z (FactorLoop.constants (N+1) q₀) acc rest.cursor.scale rest.prior
      (tape cells) marks sum (next P c) := by
  intro rest
  obtain ⟨move,entry⟩ := clear (u:=FactorLoop.constants (N+1) q₀) (acc:=acc)
    (sc:=rest.cursor.scale) (pr:=rest.prior) (tab:=tape cells) (a:=c)
    (sign:=z) (m:=marks) (x:=sum) ins match₀.2
  have eq : next P c = ⟨SupplyExit.pc D z .clear,c.stacks⟩ := move.last
  rw [eq]
  exact ⟨(move.prefix match₀.1 0 (by decide)).1,match₀.1,entry⟩

theorem on_cursor (ins : Installed P) (arith : Mounted P A)
    {q₀ : Tape} {cells : List Word} (S : FactorLoop.Spelling R) (j r : Fin (N+1))
    (round : Stack.encode q₀ = Stack.encode (ReadDepth.tally r))
    (count : cells.length=N+1+1)
    (wide : Width (ProductPass.span (R.nodeBits+1) (N+1)) cells)
    (corr : Mirrors cells (IntegerProductTable.execute R.nodeBits (Array.ofFn R.nodes)).2.1)
    {i : ℕ} {start last out : FactorLoop.PC} {f : Factors}
    (inv : FactorLoop.Inv S q₀ cells j.val start)
    (go : Walk FactorLoop.fetch start i last) (send : FactorLoop.fetch last = .pair out f)
    (live : matchesRow acc start sign x m a) :
    Prepared P a (N+1) acc sign x m i out f := by
  obtain ⟨left,right,part,size,rfl⟩ := inv
  cases right with
  | nil =>
    have h := congrArg List.length part
    simp only [List.length_append,List.length_nil,List.length_ofFn] at h
    omega
  | cons i₀ right =>
    obtain rfl := FactorLoop.position left right i₀ j part size
    exact prepare ins arith (s:=R.nodeBits.bits) (y:=S.weight i₀)
      (ns:=ProductPass.source (right.map S.node)) (ws:=ProductPass.source (right.map S.weight))
      (pr:=ProductPass.source (left.reverse.map S.node)) (S.xlen i₀)
      (by unfold ProductPass.span; omega) r.isLt.le count wide corr round live go send

theorem cleared_off {i : Fin k} (off : i.val < 89 ∨ 97 < i.val) :
    Dual.cleared D b i = b i := by
  apply ProductBlock.file_off
  rintro j rfl
  have eq : ((FrontSpace.prod D).lane j).val = 89+(0+j.val) := rfl
  omega

theorem untouched {i : Fin k} (off : i.val < 125 ∨ 132 < i.val) :
    F3ShiftRow.external (Front.site D) i := by
  rintro j rfl
  have eq : ((Front.site D).p j).val = 89+(36+j.val) := rfl
  omega

theorem recover {g : Bank} {out : FactorLoop.PC}
    (old : readyAt b out acc)
    (copy : ∀ i : Fin k, i.val ≤ 7 → b i = g i)
    (atPC : c.pc = headPC D sign)
    (raw : c.stacks (FrontSpace.rowPort 6) = F3ShiftRow.bits x)
    (marks : c.stacks (FrontSpace.rowPort 7) = F3ShiftRow.bits m)
    (keep : ∀ i, F3ShiftRow.external (Front.site D) i → c.stacks i = Dual.cleared D b i)
    (clear : ∀ j : Fin k, 125 ≤ j.val → j.val ≤ 130 → c.stacks j = []) :
    low g c ∧ matchesRow acc out sign x m c := by
  have same (i : Fin k) (off : i.val < 89 ∨ 132 < i.val) : c.stacks i = b i :=
    (keep _ (untouched (by omega))).trans (cleared_off (by omega))
  refine ⟨fun i hi => (same i (by omega)).trans (copy i hi),?_⟩
  cases out <;> try contradiction
  case head u v =>
    change Stored b u v acc at old
    change ResidentRow c u v acc sign x m
    refine ⟨atPC,(same _ (by decide)).trans old.len,(same _ (by decide)).trans old.precision,
      (same _ (by decide)).trans old.round,(same _ (by decide)).trans old.scale,
      (same _ (by decide)).trans old.nodes,(same _ (by decide)).trans old.weights,
      (same _ (by decide)).trans old.prior,(same _ (by decide)).trans old.cells,
      (same _ (by decide)).trans old.height,raw.trans (bit_match _).symm,
      marks.trans (bit_match _).symm,?_⟩
    intro i lo hi
    by_cases late : 125 ≤ i.val
    · exact clear i late hi
    rw [keep i (untouched (by omega))]
    by_cases used : ∃ j, (FrontSpace.prod D).lane j=i
    · obtain ⟨j,rfl⟩ := used
      exact ProductBlock.file_read _ _ _ _
    unfold Dual.cleared
    exact (ProductBlock.file_off _ _ _ i (not_exists.mp used)).trans (old.clean i lo hi)

/-- A complete physical row, including dispatch and the unique return
to the next head. The walk and the requested factors are those selected
by the source machine for this row, with no independently supplied result. -/
theorem one {p B rate w : ℕ} {eps K : ℚ} {q₀ : Tape} {cells : List Word}
    (ins : Installed (program P A)) (arith : Mounted (program P A) A)
    (S : FactorLoop.Spelling R) (r : Fin (N+1))
    (round : Stack.encode q₀ = Stack.encode (ReadDepth.tally r))
    (count : cells.length=N+1+1)
    (wide : Width (ProductPass.span (R.nodeBits+1) (N+1)) cells)
    (corr : Mirrors cells (IntegerProductTable.execute R.nodeBits (Array.ofFn R.nodes)).2.1)
    (inj : Function.Injective R.nodes) (pos : ∀ j, 0 < R.weightNumerators j)
    (room : dividerSpan w ≤ B) (cost : 17 ≤ rate) :
    F3RowChain.One (site (program P A) b (Supply.accFrame p (N+1))) p eps K S q₀ cells B r w rate := by
  intro j u v out f n sign acc marks c inv _ walk send value num len start
  let height := Supply.accFrame p (N+1)
  let T := program P A
  have low₀ : low b c := start.1
  obtain ⟨e,bank,data,top,bottom,positive,price,fact,saved,low₁,path⟩ :=
    on_cursor (acc:=height) (a:=c) (sign:=sign) (x:=acc) (m:=marks)
      ins arith S j r round count wide corr inv walk send start.2
  have hit := F3RowChain.request (p:=p) (eps:=eps) (K:=K) send height
  obtain ⟨ar,lenWord,br,y,countWord,sn,sd,eq,receipt⟩ :=
    F3DualReturn.safe hit value inj (pos j) (Scan.attach (host P)) A bank sign acc marks
      num B room len
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := F3Stash.align (fact.symm.trans eq)
  obtain ⟨ticks,native,z,word,τ,_,_,_,_,_,_,logical,_,bound,_,upper,run,last,raw,ks,
    keep,early,_,_,_,guard,clear⟩ := receipt
  have budget : e ≤ rate*(n+1) := price.trans
    (Nat.mul_le_mul_right _ (by omega))
  have get : ∀ i : Fin k, i.val ≤ 7 → bank i = b i :=
    fun i hi => (low₁ i hi).trans (low₀ i hi)
  have back := recover saved get last raw ks keep clear
  refine F3RowChain.row_of_dual (d:=site T b height) (N:=N+1) (p:=p) (eps:=eps)
    (K:=K) (B:=B) (j:=j.val) (b:=c) (s:=sign) (x:=acc) (k:=marks)
    (u':=out) (z:=z) (y:=word) walk cost positive budget path.last
    (fun i hi => path.prefix low₀ i hi) logical bound upper back ?_
  intro i hi
  obtain ⟨left,right,frozen⟩ := guard i hi
  refine ⟨⟨(run i hi).2,left,right,fun a ha => (frozen a ha).trans (get a ha)⟩,?_⟩
  rintro ⟨s,e⟩
  exact early i hi s e

end
end Coconut.F3ProductProgram.Rows
