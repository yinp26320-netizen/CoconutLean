import Coconut.D3SeriesProgram
import Coconut.D3TreeSupply

/-!
D.1, Lemma D.3(2), F.2–3, G.4.2 of the 145-page text (e882d36c).

A row starts after the four input cursors have read the same Bank.
The two arithmetic calls in the driver below are exactly the boxes
selected by Executed.step. Their local Runs, including their original
cleanup times, are extracted from the first halt of that interpreter. See first_return and Driver.Runs for
the assembled controller and Driver.singleton for the one-row case.
-/

namespace Coconut.D3PhysicalControl
noncomputable section

open D3MomentRecordTape D3MomentRecordTape.Configured
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
open D3MomentRecordTape.Configured.Routed.Digital.Executed
open F4ReciprocalBitStream (valueLE frame recordBit)
open ParallelStore.Tree (enc)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 260000

variable {p n m t u : ℕ} {eps K : ℚ}

/-- A proper initial segment cannot already have reached the final result. -/
theorem cut {α : Type} {f : α → α} {endTest : α → Bool} {x y z : α}
    (endRun : First f endTest x t z) (eq : f^[u] x = y)
    (live : ∀ i < u, endTest (f^[i] x) = false) :
    u ≤ t ∧ First f endTest y (t-u) z := by
  have le : u ≤ t := by
    by_contra! h
    have h' := live t h
    rw [endRun.1,endRun.2.1] at h'
    contradiction
  subst y
  refine ⟨le,?_,endRun.2.1,?_⟩
  · rw [← Function.iterate_add_apply,Nat.sub_add_cancel le,endRun.1]
  · intro i hi
    rw [← Function.iterate_add_apply]
    exact endRun.2.2 _ (by omega)

theorem unique_stop {α : Type} {f : α → α} {endTest : α → Bool} {x y z : α}
    (a : First f endTest x t y) (b : First f endTest x u z) : t = u ∧ y = z := by
  have eq := le_antisymm (cut b a.1 a.2.2).1 (cut a b.1 b.2.2).1
  subst u
  exact ⟨rfl,a.1.symm.trans b.1⟩

/-- Inversion of one executed call. Even the fuel for the subroutine
is recovered from the outer run. A stuck internal state could never
reach the given halt. -/
theorem uncall {X Y α : Type} (f : Box X Y) (x : X)
    {g : α → α} {stop : α → Bool} {src dst : α}
    (wrap : f.St → α) (back : Y → α)
    (live : stop src = false) (start : g src = wrap (f.init x))
    (move : ∀ s, f.stop s = false → g (wrap s) = wrap (f.move s))
    (exit : ∀ s, f.stop s = true → g (wrap s) = back (f.out s))
    (busy : ∀ s, stop (wrap s) = false)
    (h : First g stop src t dst) :
    ∃ u y, u + 2 ≤ t ∧ f.Runs x u y ∧ First g stop (back y) (t-(u+2)) dst := by
  have seen (i : ℕ) (h₀ : ∀ j < i, f.stop (f.move^[j] (f.init x)) = false) :
      g^[i+1] src = wrap (f.move^[i] (f.init x)) := by
    induction i with
    | zero => exact start
    | succ i ih =>
      rw [Function.iterate_succ_apply' g,ih (fun j hj => h₀ j (by omega)),
        move _ (h₀ i (by omega)),Function.iterate_succ_apply']
  have hit : ∃ i, f.stop (f.move^[i] (f.init x)) = true := by
    by_contra! no
    have last := (congrArg stop h.1).trans h.2.1
    cases t with
    | zero => exact Bool.noConfusion (live.symm.trans last)
    | succ t =>
      rw [seen t (fun i _ => by simpa using no i),busy] at last
      contradiction
  let u := Nat.find hit
  have doneAt : f.stop (f.move^[u] (f.init x)) = true := Nat.find_spec hit
  have more (i) (hi : i < u) : f.stop (f.move^[i] (f.init x)) = false :=
    Bool.eq_false_iff.mpr (Nat.find_min hit hi)
  have finish : g^[u+2] src = back (f.out (f.move^[u] (f.init x))) := by
    rw [Function.iterate_succ_apply',seen u more,exit _ doneAt]
  have before (i) (hi : i < u+2) : stop (g^[i] src) = false := by
    cases i with
    | zero => exact live
    | succ i => rw [seen i (fun j hj => more j (by omega)),busy]
  obtain ⟨le,rest⟩ := cut h finish before
  exact ⟨u,_,le,⟨_,⟨rfl,doneAt,more⟩,rfl⟩,rest⟩

/-- Once the input cursors close, none of the row code re-enters
the front end, or changes any of the four decoded input words. -/
def Resident (b : Lanes) : Control → Prop
  | .front _ => False
  | .down a .. | .exp a .. | .key a .. | .weight a .. | .send a .. => a = b
  | .halt _ => True

theorem grid_pos (p n : ℕ) : 0 < valueLE (words p n).grid := by
  rw [show valueLE (words p n).grid = ExponentialMomentNodes.queryGrid n from payload_value _,
    ExponentialMomentNodes.queryGrid]
  positivity

theorem returned_resident (b : Lanes) (o : Output) (j : Word) (k : Kind) (w x y : Word) :
    Resident b (returned b o j k w x y) := by cases k <;> rfl

theorem tick_resident {b : Lanes} {c : Control} (h : Resident b c) :
    Resident b (Routed.tick p eps K c) := by
  cases c with
  | front => exact False.elim h
  | halt => trivial
  | down a o z =>
    change a = b at h
    subst a
    cases z with
    | halt f j =>
      cases f
      · change Resident b (beginRow p eps K b o j)
        unfold beginRow
        split <;> rfl
      · trivial
    | _ => rfl
  | exp a o j k arg z =>
    change a = b at h
    subst a
    cases z with
    | load => rfl
    | execute z =>
      cases z with
      | ends w q =>
        cases q with
        | halt x y => exact returned_resident _ _ _ _ _ _ _
        | _ => rfl
      | _ => rfl
  | send a o j node ms x =>
    change a = b at h
    subst a
    cases ms with
    | nil => cases node <;> rfl
    | cons => rfl
  | key => exact h
  | weight => exact h

/-- One control edge, counting the entry and exit of each arithmetic
box exactly once. Ordinary edges cannot be used at either endpoint. -/
inductive Edge (p : ℕ) (eps K : ℚ) (b : Lanes) : Control → ℕ → Control → Prop where
  | localStep (c : Control) (same : Resident b c) (live : done c = false)
      (ordinary : unpaid c = false) : Edge p eps K b c 1 (Routed.tick p eps K c)
  | key (o : Output) (j w x y : Word) (t : ℕ) (a : Series.Argument)
      (pos : 0 < valueLE b.grid)
      (run : (Endpoint.keyBox p eps K).Runs (.key b o j w x y) t a) :
      Edge p eps K b (.key b o j w x y) (t+2)
        (.exp b o j .node a (Series.call b.node 4))
  | weight (o : Output) (j w x y : Word) (t : ℕ) (u : Word)
      (run : (Endpoint.weightBox p eps K).Runs (.weight b o j w x y) t u) :
      Edge p eps K b (.weight b o j w x y) (t+2) (emit b o j false u u)

inductive Chain (p : ℕ) (eps K : ℚ) (b : Lanes) : Control → ℕ → Control → Prop where
  | nil (c) : Chain p eps K b c 0 c
  | cons {s t z i j} (e : Edge p eps K b s i t) (r : Chain p eps K b t j z) :
      Chain p eps K b s (i+j) z

abbrev RunsTo (p : ℕ) (eps K : ℚ) (s : Control) (t : ℕ) (o : Output) :=
  First (@Executed.step p eps K) Executed.finished (.go s) t (.go (.halt o))

theorem next_edge {b : Lanes} {s : Control} {o : Output}
    (hb : Resident b s) (hg : 0 < valueLE b.grid) (ht : 0 < t)
    (h : RunsTo p eps K s t o) :
    ∃ i z, 0 < i ∧ i ≤ t ∧ Edge p eps K b s i z ∧ Resident b z ∧
      RunsTo p eps K z (t-i) o := by
  have live : done s = false := h.2.2 0 ht
  by_cases clean : unpaid s = false
  · have go : (@Executed.step p eps K)^[1] (.go s) = .go (Routed.tick p eps K s) := by
      cases s <;> first | rfl | contradiction
    exact ⟨1,_,by decide,ht,.localStep s hb live clean,tick_resident hb,
      (cut h go (fun i hi => h.2.2 i (hi.trans_le ht))).2⟩
  cases s <;> try exact (clean rfl).elim
  · rename_i a o' j w x y
    change a = b at hb
    subst a
    obtain ⟨i,z,le,k,after⟩ := uncall (Endpoint.keyBox p eps K) (.key b o' j w x y)
      (g := @Executed.step p eps K) (stop := Executed.finished) (src := .go (.key b o' j w x y))
      (.key b o' j) (fun z => .go (.exp b o' j .node z (Series.call b.node 4)))
      rfl rfl (fun q hq => by simp only [Executed.step,hq,Bool.false_eq_true,if_false])
      (fun q hq => by simp only [Executed.step,hq,if_true]) (fun _ => rfl) h
    exact ⟨i+2,_,by omega,le,.key o' j w x y i z hg k,rfl,after⟩
  · rename_i a o' j w x y
    change a = b at hb
    subst a
    obtain ⟨i,z,le,k,after⟩ := uncall (Endpoint.weightBox p eps K) (.weight b o' j w x y)
      (g := @Executed.step p eps K) (stop := Executed.finished) (src := .go (.weight b o' j w x y))
      (.weight b o' j) (fun z => .go (emit b o' j false z z))
      rfl rfl (fun q hq => by simp only [Executed.step,hq,Bool.false_eq_true,if_false])
      (fun q hq => by simp only [Executed.step,hq,if_true]) (fun _ => rfl) h
    exact ⟨i+2,_,by omega,le,.weight o' j w x y i z k,rfl,after⟩

theorem chain_of_first {b : Lanes} {s : Control} {o : Output}
    (hb : Resident b s) (hg : 0 < valueLE b.grid) (h : RunsTo p eps K s t o) :
    Chain p eps K b s t (.halt o) := by
  induction t using Nat.strong_induction_on generalizing s with
  | h t ih =>
    by_cases ht : t = 0
    · subst t
      have eq : s = .halt o := CircuitStateCore.go.inj h.1
      subst s
      exact .nil _
    obtain ⟨i,z,lo,hi,e,hz,tail⟩ := next_edge hb hg (by omega) h
    have r := ih (t-i) (by omega) hz tail
    simpa only [Nat.add_sub_of_le hi] using Chain.cons e r

theorem underlying {a : Bank}
    (run : First Executed.advance Executed.stopped (Executed.openPins p eps K a.setup a.c0) t
      (a,.go (.halt (suffixOut p eps K n 0)))) :
    RunsTo p eps K (entry a) t (suffixOut p eps K n 0) := by
  obtain ⟨last,stop,mid⟩ := run
  rw [Executed.keeps] at last
  refine ⟨(congrArg Prod.snd last),stop,?_⟩
  intro i hi
  have ok := mid i hi
  rw [Executed.keeps] at ok
  exact ok

/-- Accept the *same* first run as the consumer, with no per-edge
assumptions on its internal computation. -/
theorem split_first {a : Bank} (h : Inputs a p n)
    (run : First Executed.advance Executed.stopped (Executed.openPins p eps K a.setup a.c0) t
      (a,.go (.halt (suffixOut p eps K n 0)))) :
    bitTicks p n + 1 ≤ t ∧
    Chain p eps K (words p n) (firstRow p eps K n)
      (t-(bitTicks p n+1)) (.halt (suffixOut p eps K n 0)) := by
  have whole := underlying run
  have front := Executed.of_path (start_pass (eps := eps) (K := K) h)
  obtain ⟨le,rest⟩ := cut whole front.1 front.2
  exact ⟨le,chain_of_first rfl (grid_pos p n) rest⟩

theorem standard_chain (L : BosRead.Layout p) (he : 0 < eps)
    (gain : BosBounds.GainBudget eps K) {a : Bank} (h : Inputs a p (m+1)) :
    let n := m+1
    let init := Executed.openPins p eps K a.setup a.c0
    ∃ ts : List ℕ, ts.length = n ∧
      (∀ t ∈ ts, t ≤ Executed.perRate p eps K * (n+2)^4 * Nat.clog 2 (n+2)) ∧
      First Executed.advance Executed.stopped init ts.sum (a,.go (.halt (suffixOut p eps K n 0))) ∧
      Executed.view (Executed.advance^[ts.sum] init) = terminal p eps K n a.c0 ∧
      bitTicks p n + 1 ≤ ts.sum ∧
      Chain p eps K (words p n) (firstRow p eps K n)
        (ts.sum-(bitTicks p n+1)) (.halt (suffixOut p eps K n 0)) := by
  obtain ⟨ts,length,cap,run,out,_⟩ := Executed.run_spec L he gain h
  exact ⟨ts,length,cap,run,out,split_first h run⟩

/-! Physical control on the parallel store. The slot map may be
nonconsecutive. An instruction can read the old contents of a slot it
also overwrites. The nontarget slots are kept even inside a segment. -/

open ParallelStore (Block RuleX Edit Origin Heads eyes)
open ParallelStore.Tree (Bits Code Trace Piece)
variable {q k r : ℕ}

def Away (e : Fin r ↪ Fin k) (j : Fin k) := ∀ i, e i ≠ j

def readAt (e : Fin r ↪ Fin k) (a : Bits k) : Bits r := fun i => a (e i)

def writes (e : Fin r ↪ Fin k) (f : Fin r → Edit 4 k) (j : Fin k) : Edit 4 k :=
  if h : ∃ i, e i = j then f h.choose else ⟨[],.copy j⟩

theorem writes_slot (e : Fin r ↪ Fin k) (f : Fin r → Edit 4 k) (i) :
    writes e f (e i) = f i := by
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  rw [writes,dif_pos h,e.injective h.choose_spec]

theorem writes_outside (e : Fin r ↪ Fin k) (f : Fin r → Edit 4 k) (j)
    (hj : Away e j) : writes e f j = ⟨[],.copy j⟩ :=
  dif_neg (not_exists.mpr hj)

theorem row_step {P : Code q k} {N : ℕ} {B : Block q 4 k N} (inst : B.Installed P)
    (e : Fin r ↪ Fin k) (i : Fin N) (a : Bits k) (out : Fin q)
    (f : Fin r → Edit 4 k) (v : Bits r)
    (eq : B.row i (eyes a) = ⟨out,writes e f⟩)
    (val : ∀ s, (f s).read a = v s) :
    ∃ y : Bits k, readAt e y = v ∧
      Trace P (Set.range B.pc) (Away e) ⟨B.pc i,a⟩ ⟨out,y⟩ 1 := by
  obtain ⟨run,active⟩ := B.execute inst i a
  rw [eq] at run
  refine ⟨_,?_,Trace.one run active ⟨i,rfl⟩ ?_⟩
  · funext s
    change (writes e f (e s)).read a = v s
    rw [writes_slot,val]
  · intro j hj
    change (writes e f j).read a = a j
    rw [writes_outside _ _ _ hj]
    rfl

/-- The sole mutable slots visible at a call boundary. The arguments
use 0..3 and 7..10, the three output tails use 4..6. -/
abbrev Main (k : ℕ) := Fin 11 ↪ Fin k


def vector {α : Type} (a b c d e f g h i j l : α) (u : Fin 11) : α :=
  match u.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | 7 => h
  | 8 => i
  | 9 => j
  | _ => l

def ports (b : Lanes) (o : Output) (j w x y : Word) : Bits 11 :=
  vector (enc b.len) (enc b.node) (enc b.weight) (enc b.grid)
    o.scaleStack o.nodeStack o.weightStack
    (enc j) (enc w) (enc x) (enc y)

namespace Front

abbrev FourSlots (k : ℕ) := Fin 4 → Fin k

def sources (b : Bank) : Bits 4 := ![b.c0,b.setup 13,b.setup 14,b.setup 15]

def todo : Reader → Tape
  | .sign t | .copy t .. => t
  | _ => []

def acc : Reader → Tape
  | .copy _ x _ | .closed x _ => enc x
  | _ => []

/-- The sign and stop symbols are consumed but do not enter the word. -/
def sound : Reader → Prop
  | .sign t => ∃ x : Word, t = frame x
  | .copy t _ _ => ∃ x : Word, t = x.map recordBit ++ [3]
  | .closed .. => True
  | .invalid => False

def pushDigit (a : Option (Fin 4)) : Tape :=
  if a = some 0 then [0] else if a = some 1 then [1] else []

theorem lane {s : Reader} (h : sound s) :
    sound (takeBit s) ∧ (todo s = [] ↔ closed s = true) ∧
      todo (takeBit s) = (todo s).tail ∧
      pushDigit (todo s).head? ++ acc s = acc (takeBit s) := by
  cases s with
  | invalid => exact False.elim h
  | closed x f => exact ⟨trivial,by simp [todo,closed],rfl,rfl⟩
  | sign t =>
    obtain ⟨x,rfl⟩ := h
    exact ⟨⟨x,rfl⟩,by simp [frame,todo,closed],rfl,rfl⟩
  | copy t x b =>
    obtain ⟨y,rfl⟩ := h
    cases y with
    | nil => exact ⟨trivial,by simp [todo,closed],rfl,rfl⟩
    | cons c z =>
      cases c <;> exact ⟨⟨z,rfl⟩,by simp [todo,closed],rfl,rfl⟩

def Clean (a : Four Reader) :=
  sound a.len ∧ sound a.node ∧ sound a.weight ∧ sound a.grid

theorem clean_cursors {a : Bank} (h : Inputs a p n) : Clean (cursors a) :=
  ⟨⟨_,h.1⟩,⟨_,h.2.1⟩,⟨_,h.2.2.1⟩,⟨_,h.2.2.2⟩⟩

def scan (a : Four Reader) : Bits 11 :=
  vector (acc a.len) (acc a.node) (acc a.weight) (acc a.grid)
    [] [] []
    (todo a.len) (todo a.node) (todo a.weight) (todo a.grid)

def probe (b : Lanes) : Bits 11 :=
  vector (enc b.len) (enc b.node) (enc b.weight) (enc b.grid)
    [] [] []
    ((enc b.len).tail) [] [] []

def adding (b : Lanes) (x : Word) (out : Tape) : Bits 11 :=
  vector (enc b.len) (enc b.node) (enc b.weight) (enc b.grid)
    out [] []
    (enc x) [] [] []

def idle : Edit 4 k := ⟨[],.empty⟩
def get (i : Fin k) : Edit 4 k := ⟨[],.copy i⟩
def dropTop (i : Fin k) : Edit 4 k := ⟨[],.tail i⟩
def load (a : FourSlots k) : Fin 11 → Edit 4 k :=
  vector idle idle idle idle
    idle idle idle
    (get (a 0)) (get (a 1)) (get (a 2)) (get (a 3))

def read (e : Main k) (h : Heads 4 k) : Fin 11 → Edit 4 k :=
  let push := fun i j => (⟨pushDigit (h (e j)),.copy (e i)⟩ : Edit 4 k)
  vector (push 0 7) (push 1 8) (push 2 9) (push 3 10)
    idle idle idle
    (dropTop (e 7)) (dropTop (e 8)) (dropTop (e 9)) (dropTop (e 10))

def look (e : Main k) : Fin 11 → Edit 4 k :=
  vector (get (e 0)) (get (e 1)) (get (e 2)) (get (e 3))
    idle idle idle
    (dropTop (e 0)) idle idle idle

def loadNode (e : Main k) (u : Edit 4 k) : Fin 11 → Edit 4 k :=
  vector (get (e 0)) (get (e 1)) (get (e 2)) (get (e 3))
    ⟨[3],.empty⟩ idle idle
    u idle idle idle

def init (e : Main k) (one : Bool) : Fin 11 → Edit 4 k :=
  loadNode e (if one then idle else get (e 1))

def add (e : Main k) (d : Fin 4) (last : Bool) : Fin 11 → Edit 4 k :=
  vector (get (e 0)) (get (e 1)) (get (e 2)) (get (e 3))
    (⟨[d],.copy (e 4)⟩) idle idle
    (if last then get (e 0) else dropTop (e 7)) idle idle idle

def empty (e : Main k) (h : Heads 4 k) :=
  (h (e 7)).isNone && (h (e 8)).isNone && (h (e 9)).isNone && (h (e 10)).isNone

def one (e : Main k) (h : Heads 4 k) :=
  decide (h (e 0) = some 1 ∧ h (e 7) = none)

def digit (c : Carry) : Fin 16 := ⟨c.val+3,by omega⟩
def carry (i : Fin 16) : Carry := ⟨i.val-3, by omega⟩

def adder (e : Main k) (pc : Fin 16 ↪ Fin q) (ret : Fin q) (h : Heads 4 k) (c : Carry) :
    RuleX q 4 k :=
  if h (e 7) = none ∧ c = 0 then ⟨ret,writes e (add e 2 true)⟩
  else
    let b := decide (h (e 7) = some 1)
    ⟨pc (digit (carryOut c b)),writes e (add e (recordBit (bitOut c b)) false)⟩

def code (e : Main k) (a : FourSlots k) : Piece q k where
  count := 16
  start := 0
  row pc ret i h :=
    if i = 0 then ⟨pc 1,writes e (load a)⟩
    else if i = 1 then
      if empty e h then ⟨pc 2,writes e (look e)⟩ else ⟨pc 1,writes e (read e h)⟩
    else if i = 2 then
      ⟨pc (digit (if one e h then 0 else 12)),writes e (init e (one e h))⟩
    else adder e pc ret h (carry i)

variable {e : Main k} {a : FourSlots k} {pc : Fin 16 ↪ Fin q} {ret : Fin q}
  {P : Code q k} {v : Bits k}

def block (e : Main k) (a : FourSlots k) (pc : Fin 16 ↪ Fin q) (ret : Fin q) :
    Block q 4 k 16 := ((code e a : Piece q k).block pc ret)

abbrev Run (P : Code q k) (e : Main k) (pc : Fin 16 ↪ Fin q) :=
  Trace P (Set.range pc) (Away e)

variable (inst : (block e a pc ret).Installed P)
include inst

theorem enter {b : Bank} (src : ∀ i, v (a i) = sources b i) :
    ∃ y, readAt e y = scan (cursors b) ∧ Run P e pc ⟨pc 0,v⟩ ⟨pc 1,y⟩ 1 := by
  apply row_step inst e 0 v (pc 1) (load a) _ rfl
  intro i
  fin_cases i <;> first | rfl | exact src 0 | exact src 1 | exact src 2 | exact src 3

omit inst in
theorem lane_step {s : Reader} (h : sound s) {i j : Fin 11}
    (left : v (e i) = acc s) (right : v (e j) = todo s) :
    (eyes v (e j)).isNone = closed s ∧
      pushDigit (eyes v (e j)) ++ v (e i) = acc (takeBit s) ∧
      (v (e j)).tail = todo (takeBit s) := by
  obtain ⟨_,done',tail,val⟩ := lane h
  unfold eyes
  rw [left,right]
  refine ⟨?_,val,tail.symm⟩
  apply Bool.eq_iff_iff.mpr
  rw [← done']
  cases todo s <;> simp

theorem reading {b : Four Reader} (ok : Clean b) (busy : allClosed b = false)
    (hv : readAt e v = scan b) :
    ∃ y, readAt e y = scan (readTick b) ∧ Run P e pc ⟨pc 1,v⟩ ⟨pc 1,y⟩ 1 := by
  obtain ⟨w0,m0,t0⟩ := lane_step (e := e) (v := v) (i := 0) (j := 7) ok.1
    (congrFun hv 0) (congrFun hv 7)
  obtain ⟨w1,m1,t1⟩ := lane_step (e := e) (v := v) (i := 1) (j := 8) ok.2.1
    (congrFun hv 1) (congrFun hv 8)
  obtain ⟨w2,m2,t2⟩ := lane_step (e := e) (v := v) (i := 2) (j := 9) ok.2.2.1
    (congrFun hv 2) (congrFun hv 9)
  obtain ⟨w3,m3,t3⟩ := lane_step (e := e) (v := v) (i := 3) (j := 10) ok.2.2.2
    (congrFun hv 3) (congrFun hv 10)
  have more : empty e (eyes v) = false := by rw [empty,w0,w1,w2,w3]; exact busy
  apply row_step inst e 1 v (pc 1) (read e (eyes v))
  · simp only [block,Piece.block,code,show (1:Fin 16) ≠ 0 by decide,
      more,Bool.false_eq_true,if_false,if_true]
  intro i
  fin_cases i
  · exact m0
  · exact m1
  · exact m2
  · exact m3
  · rfl
  · rfl
  · rfl
  · exact t0
  · exact t1
  · exact t2
  · exact t3

theorem readAll {b c : Four Reader} (first : First readTick allClosed b t c)
    (ok : Clean b) (hv : readAt e v = scan b) :
    ∃ y, readAt e y = scan c ∧ Run P e pc ⟨pc 1,v⟩ ⟨pc 1,y⟩ t := by
  induction t generalizing b v with
  | zero =>
    have same : b = c := first.1
    subst c
    exact ⟨v,hv,rfl,by simp,fun i hi _ _ => by rw [show i = 0 by omega]; rfl⟩
  | succ t ih =>
    have busy : allClosed b = false := first.2.2 0 (Nat.zero_lt_succ _)
    obtain ⟨w,hv',r⟩ := reading inst ok busy hv
    have f : First readTick allClosed (readTick b) t c :=
      ⟨by rw [← Function.iterate_succ_apply]; exact first.1,first.2.1,
        fun i hi => by rw [← Function.iterate_succ_apply]; exact first.2.2 _ (by omega)⟩
    obtain ⟨y,hy,u⟩ := ih f
      ⟨(lane ok.1).1,(lane ok.2.1).1,(lane ok.2.2.1).1,(lane ok.2.2.2).1⟩ hv'
    exact ⟨y,hy,by rw [Nat.add_comm t 1]; exact r.cat u⟩

theorem inspect {b : Lanes} (hv : readAt e v = scan (b.map ready)) :
    ∃ y, readAt e y = probe b ∧ Run P e pc ⟨pc 1,v⟩ ⟨pc 2,y⟩ 1 := by
  have yes : empty e (eyes v) = true := by
    have z₇ : v (e 7) = [] := congrFun hv 7
    have z₈ : v (e 8) = [] := congrFun hv 8
    have z₉ : v (e 9) = [] := congrFun hv 9
    have z₁₀ : v (e 10) = [] := congrFun hv 10
    simp [empty,eyes,z₇,z₈,z₉,z₁₀]
  apply row_step inst e 1 v (pc 2) (look e)
  · simp only [block,Piece.block,code,show (1:Fin 16) ≠ 0 by decide,
      yes,if_false,if_true]
  intro i
  fin_cases i
  · exact congrFun hv 0
  · exact congrFun hv 1
  · exact congrFun hv 2
  · exact congrFun hv 3
  · rfl
  · rfl
  · rfl
  · exact congrArg List.tail (congrFun hv 0)
  · rfl
  · rfl
  · rfl

omit inst in
theorem isOne {b : Lanes} (hv : readAt e v = probe b) :
    one e (eyes v) = single b.len := by
  have h : v (e 0) = enc b.len := congrFun hv 0
  have g : v (e 7) = (enc b.len).tail := congrFun hv 7
  unfold one eyes
  rw [h,g]
  cases b.len with
  | nil => rfl
  | cons x s => cases x <;> cases s <;> rfl

def loc (pc : Fin 16 ↪ Fin q) (ret : Fin q) : Add → Fin q
  | .digit _ c _ => pc (digit c)
  | .endFrame _ => ret

def bankOf (b : Lanes) : Add → Bits 11
  | .digit x _ out => adding b x out
  | .endFrame out => ports b ⟨out,[],[]⟩ b.len [] [] []

omit inst in
theorem dispatch_pc (b : Lanes) (u : Bool) :
    loc pc ret (addStart b.node u) = pc (digit (if u then 0 else 12)) := by
  cases u <;> rfl

omit inst in
theorem dispatch_code (e : Main k) (a : FourSlots k) (pc : Fin 16 ↪ Fin q) (ret : Fin q)
    (h : Heads 4 k) :
    (block e a pc ret).row 2 h =
      ⟨pc (digit (if one e h then 0 else 12)),writes e (init e (one e h))⟩ := rfl

omit inst in
theorem load_port {b : Lanes} (hv : readAt e v = probe b)
    (z : Edit 4 k) (x : Word) (eq : z.read v = enc x) (i : Fin 11) :
    (loadNode e z i).read v = adding b x [3] i := by
  fin_cases i
  · exact congrFun hv 0
  · exact congrFun hv 1
  · exact congrFun hv 2
  · exact congrFun hv 3
  · rfl
  · rfl
  · rfl
  · exact eq
  · rfl
  · rfl
  · rfl

omit inst in
theorem init_port {b : Lanes} (hv : readAt e v = probe b) (u : Bool) (i : Fin 11) :
    (init e u i).read v = bankOf b (addStart b.node u) i := by
  cases u
  · simp only [init,addStart,Bool.false_eq_true,if_false,bankOf]
    have u : v (e 1) = enc b.node := congrFun hv 1
    exact load_port hv (get (e 1)) b.node u i
  · simp only [init,addStart,if_true,bankOf]
    exact load_port hv idle [] rfl i

theorem dispatch {b : Lanes} (hv : readAt e v = probe b) :
    let s := addStart b.node (single b.len)
    ∃ y, readAt e y = bankOf b s ∧ Run P e pc ⟨pc 2,v⟩ ⟨loc pc ret s,y⟩ 1 := by
  dsimp only
  refine row_step inst e 2 v _ (init e (single b.len)) _ ?_ (init_port hv _)
  rw [dispatch_code,isOne hv,dispatch_pc]

omit inst in
theorem digit_row (e : Main k) (a : FourSlots k) (pc : Fin 16 ↪ Fin q) (ret : Fin q)
    (c : Carry) (h : Heads 4 k) :
    (block e a pc ret).row (digit c) h = adder e pc ret h c := by
  have x : (digit c).val = c.val+3 := rfl
  have g : carry (digit c) = c := by ext; simp [carry,digit]
  simp only [block,Piece.block,code,if_neg (show digit c ≠ 0 by omega),
    if_neg (show digit c ≠ 1 by omega),if_neg (show digit c ≠ 2 by omega),g]

theorem add_step (b : Lanes) (x : Word) (c : Carry) (out : Tape)
    (hv : readAt e v = adding b x out) :
    let s := addTick (.digit x c out)
    ∃ y, readAt e y = bankOf b s ∧ Run P e pc ⟨pc (digit c),v⟩ ⟨loc pc ret s,y⟩ 1 := by
  intro s
  have slot : v (e 7) = enc x := congrFun hv 7
  have test : eyes v (e 7) = none ↔ x = [] := by simp [eyes,slot,enc]
  have bit' : decide (eyes v (e 7) = some 1) = x.headD false := by
    unfold eyes
    rw [slot]
    cases x with
    | nil => rfl
    | cons i => cases i <;> rfl
  by_cases last : x = [] ∧ c = 0
  · obtain ⟨rfl,rfl⟩ := last
    apply row_step inst e (digit 0) v ret (add e 2 true)
    · rw [digit_row,adder,if_pos ⟨test.mpr rfl,rfl⟩]
    intro i
    fin_cases i
    · exact congrFun hv 0
    · exact congrFun hv 1
    · exact congrFun hv 2
    · exact congrFun hv 3
    · exact congrArg (List.cons (2:Fin 4)) (congrFun hv 4)
    · rfl
    · rfl
    · exact congrFun hv 0
    · rfl
    · rfl
    · rfl
  have move : s = Add.digit x.tail (carryOut c (x.headD false))
      (recordBit (bitOut c (x.headD false)) :: out) := by
    unfold s addTick
    split <;> rename_i eq <;> cases eq
    · exact (last ⟨rfl,rfl⟩).elim
    · rfl
  rw [move]
  let r := recordBit (bitOut c (x.headD false))
  apply row_step inst e (digit c) v (pc (digit (carryOut c (x.headD false)))) (add e r false)
  · rw [digit_row,adder,if_neg (fun h => last ⟨test.mp h.1,h.2⟩),bit']
  intro i
  fin_cases i
  · exact congrFun hv 0
  · exact congrFun hv 1
  · exact congrFun hv 2
  · exact congrFun hv 3
  · exact congrArg (List.cons r) (congrFun hv 4)
  · rfl
  · rfl
  · exact (congrArg List.tail slot).trans (by cases x <;> rfl)
  · rfl
  · rfl
  · rfl

theorem addition (b : Lanes) {s z : Add} (h : First addTick written s t z)
    (hv : readAt e v = bankOf b s) :
    ∃ y, readAt e y = bankOf b z ∧ Run P e pc ⟨loc pc ret s,v⟩ ⟨loc pc ret z,y⟩ t := by
  induction t generalizing s v with
  | zero =>
    have same : s = z := h.1
    subst z
    exact ⟨v,hv,rfl,by simp,fun i hi _ _ => by rw [show i = 0 by omega]; rfl⟩
  | succ t ih =>
    have busy : written s = false := h.2.2 0 (Nat.zero_lt_succ _)
    have f : First addTick written (addTick s) t z :=
      ⟨by rw [← Function.iterate_succ_apply]; exact h.1,h.2.1,
        fun i hi => by rw [← Function.iterate_succ_apply]; exact h.2.2 _ (by omega)⟩
    cases s with
    | endFrame => contradiction
    | digit x c o =>
      obtain ⟨w,hw,r⟩ := add_step inst b x c o hv
      obtain ⟨y,hy,u⟩ := ih f hw
      exact ⟨y,hy,by rw [Nat.add_comm t 1]; exact r.cat u⟩

theorem first_row {b : Bank} (h : Inputs b p n) (src : ∀ i, v (a i) = sources b i)
    (eps K : ℚ) :
    ∃ y, readAt e y = ports (words p n) (suffixOut p eps K n n) n.bits [] [] [] ∧
      Run P e pc ⟨pc 0,v⟩ ⟨ret,y⟩ (bitTicks p n+2) := by
  obtain ⟨v₁,h₁,r₁⟩ := enter inst src
  obtain ⟨v₂,h₂,r₂⟩ := readAll inst (read_four h) (clean_cursors h) h₁
  obtain ⟨v₃,h₃,r₃⟩ := inspect inst h₂
  obtain ⟨v₄,h₄,r₄⟩ := dispatch inst h₃
  obtain ⟨y,hy,g⟩ := addition inst (words p n) (scale_first p n) h₄
  have run := (((r₁.cat r₂).cat r₃).cat r₄).cat g
  refine ⟨y,?_,?_⟩
  · simp only [suffixOut,Nat.sub_self,table]
    exact hy
  · rw [show bitTicks p n + 2 =
      1 + readTicks p n + 1 + 1 + ((scaleBits p n).bits.length+1) by unfold bitTicks; omega]
    exact run

end Front

/-- No partial or complete weight record has yet been written.
The only possible first violation is a weight return. -/
def Unwritten : Control → Prop
  | .front _ | .send _ _ _ false _ _ => False
  | .down _ o _ | .exp _ o .. | .key _ o .. | .weight _ o ..
  | .send _ o _ true _ _ | .halt o => o.weightStack = []

theorem before_weight {s : Control} (clean : unpaid s = false) (h : Unwritten s) :
    Unwritten (Routed.tick p eps K s) := by
  cases s with
  | front => exact False.elim h
  | down a o z =>
    cases z with
    | halt f j =>
      cases f
      · change Unwritten (beginRow p eps K a o j)
        unfold beginRow
        split <;> exact h
      · exact h
    | _ => exact h
  | exp a o j k arg z =>
    cases z with
    | load => exact h
    | execute z =>
      cases z with
      | ends w q =>
        cases q with
        | halt x y => cases k <;> exact h
        | _ => exact h
      | _ => exact h
  | send a o j node ms x =>
    cases node with
    | false => exact False.elim h
    | true => cases ms <;> exact h
  | weight | key => contradiction
  | halt => exact h

theorem crosses_weight {b : Lanes} {s z : Control}
    (r : Chain p eps K b s t z) (empty : Unwritten s) (wrote : ¬ Unwritten z) :
    ∃ i a v o j w x y u, t = i + ((a + 2) + v) ∧
      Chain p eps K b s i (.weight b o j w x y) ∧
      (Endpoint.weightBox p eps K).Runs (.weight b o j w x y) a u ∧
      Chain p eps K b (emit b o j false u u) v z := by
  induction r with
  | nil => exact (wrote empty).elim
  | @cons s c z i j e r ih =>
    by_cases still : Unwritten c
    · obtain ⟨l,a,v,o,h,w,x,y,u,eq,before,box,after⟩ := ih still wrote
      exact ⟨i+l,a,v,o,h,w,x,y,u,by omega,.cons e before,box,after⟩
    cases e with
    | localStep _ _ _ clean => exact (still (before_weight clean empty)).elim
    | key => exact (still empty).elim
    | weight o row w x y a u g => exact ⟨0,a,j,o,row,w,x,y,u,by omega,.nil _,g,r⟩

/-- The one-node case bypasses the key but must actually perform a
weight call. Its witness is on the same chain and uses its budget. -/
theorem singleton_weight {s : Bank} (h : Inputs s p 1)
    (run : First Executed.advance Executed.stopped (Executed.openPins p eps K s.setup s.c0) t
      (s,.go (.halt (suffixOut p eps K 1 0)))) :
    let b := words p 1
    scaleBits p 1 = 0 ∧ beginRow p eps K b (suffixOut p eps K 1 1) [false] =
      emit b (suffixOut p eps K 1 1) [false] true [true] [true] ∧
    ∃ i a v o j w x y u, t = bitTicks p 1 + 1 + (i + ((a + 2) + v)) ∧
      Chain p eps K b (firstRow p eps K 1) i (.weight b o j w x y) ∧
      (Endpoint.weightBox p eps K).Runs (.weight b o j w x y) a u ∧
      Chain p eps K b (emit b o j false u u) v (.halt (suffixOut p eps K 1 0)) := by
  intro b
  have sg : single b.len = true := single_bits 1
  refine ⟨rfl,by rw [beginRow,if_pos sg],?_⟩
  obtain ⟨le,r⟩ := split_first h run
  have nonempty : ¬ Unwritten (.halt (suffixOut p eps K 1 0)) := by
    change (suffixOut p eps K 1 0).weightStack ≠ []
    simp [suffixOut,table,pack,frame]
  obtain ⟨i,a,v,o,j,w,x,y,u,eq,before,box,after⟩ := crosses_weight r (by
    change (suffixOut p eps K 1 1).weightStack = []
    simp [suffixOut,table]) nonempty
  exact ⟨i,a,v,o,j,w,x,y,u,by omega,before,box,after⟩

/-- The caller gets the first counting state in the same physical
table, the original frames and every non-main cell undisturbed. The
remaining chain is selected by the original interpreter's first halt. -/
theorem to_first_row {a : Bank} (h : Inputs a p n)
    (run : First Executed.advance Executed.stopped (Executed.openPins p eps K a.setup a.c0) t
      (a,.go (.halt (suffixOut p eps K n 0))))
    {e : Main k} {f : Front.FourSlots k} {pc : Fin 16 ↪ Fin q} {ret : Fin q}
    {P : Code q k} (inst : (Front.block e f pc ret).Installed P)
    (sep : ∀ i, pc i ≠ ret)
    {v : Bits k} (src : ∀ i, v (f i) = Front.sources a i) (safe : ∀ i, Away e (f i)) :
    ∃ y : Bits k, let d := bitTicks p n + 2
      readAt e y = ports (words p n) (suffixOut p eps K n n) n.bits [] [] [] ∧
      Trace P (Set.range pc) (Away e) ⟨pc 0,v⟩ ⟨ret,y⟩ d ∧
      (∀ i < d, ((ParallelStore.next P)^[i] ⟨pc 0,v⟩).pc ≠ ret) ∧
      (∀ i, y (f i) = Front.sources a i) ∧ d ≤ t + 1 ∧
      Chain p eps K (words p n) (firstRow p eps K n) (t-(bitTicks p n+1))
        (.halt (suffixOut p eps K n 0)) := by
  obtain ⟨le,path⟩ := split_first h run
  obtain ⟨y,hy,tr⟩ := Front.first_row inst h src eps K
  refine ⟨y,hy,tr,?_,fun i => (tr.keeps _ (safe i)).trans (src i),by omega,path⟩
  intro i hi
  obtain ⟨j,eq⟩ := (tr.mid i hi).1
  exact fun hit => sep j (eq.trans hit)

def stackCount : ℕ := 4 + 11 + 32 + 13 + 16 + 13
def labels (Q : ℕ) : ℕ :=
  16 + 4096 + 2*Floor.Physical.Standalone.count + (104*(Q+5)+31) + 2

/-- Reserve for the *whole* physical register file, including the branch
and threshold registers, once the caller's further stacks and labels
are fixed. No ambient reader width occurs in this calculation. -/
def registerSpace (Q qF kF : ℕ) : ℕ :=
  C7R6StackTable.width (labels Q + qF) 4 (stackCount + kF)

theorem registerSpace_eq (Q qF kF : ℕ) :
    let q := labels Q + qF
    let k := 89 + kF
    registerSpace Q qF kF = 1 + ((q + (k + 1)) + (k * 6 + q * 5^k)) := by
  rfl

/-! Subtract one without dropping high zeroes. In the scan state
the result word grows backwards in slot 8. The return pass moves
it to 7; a final borrow goes to the exit rather than the next row. -/

namespace Down

open Front (get idle dropTop)

def rd (h : Option (Fin 4)) := decide (h = some 1)
def put (x : Bool) (i : Fin k) : Edit 4 k := ⟨enc [x],.copy i⟩

def edit (e : Main k) (a b : Edit 4 k) : Fin 11 → Edit 4 k :=
  vector (get (e 0)) (get (e 1)) (get (e 2)) (get (e 3))
    (get (e 4)) (get (e 5)) (get (e 6))
    a b idle idle

def scan (c y : Bool) : Fin 6 := if c then if y then 1 else 0 else if y then 3 else 2
def back (c : Bool) : Fin 6 := if c then 4 else 5

def forward (e : Main k) (pc : Fin 6 ↪ Fin q) (h : Heads 4 k) (c y : Bool) :
    RuleX q 4 k :=
  if h (e 7) = none then
    ⟨pc (back c),writes e (edit e idle (get (e 8)))⟩
  else
    let x := rd (h (e 7))
    ⟨pc (scan (Series.carry true x y c) false),
      writes e (edit e (dropTop (e 7)) (put (Series.bit x y c) (e 8)))⟩

def reverseRow (e : Main k) (pc : Fin 6 ↪ Fin q) (ret : Bool → Fin q)
    (h : Heads 4 k) (c : Bool) : RuleX q 4 k :=
  if h (e 8) = none then
    ⟨ret c,writes e (edit e (get (e 7)) idle)⟩
  else
    ⟨pc (back c),writes e (edit e (put (rd (h (e 8))) (e 7)) (dropTop (e 8)))⟩

def block (e : Main k) (pc : Fin 6 ↪ Fin q) (ret : Bool → Fin q) : Block q 4 k 6 :=
  ⟨pc,fun i h => ![forward e pc h true false,forward e pc h true true,
    forward e pc h false false,forward e pc h false true,reverseRow e pc ret h true,
    reverseRow e pc ret h false] i⟩

def pcOf (pc : Fin 6 ↪ Fin q) (ret : Bool → Fin q) : Series.Adjust → Fin q
  | .scan _ c _ y _ => pc (scan c (Series.headBit y))
  | .back c .. => pc (back c)
  | .halt c _ => ret c

def bank (b : Lanes) (o : Output) : Series.Adjust → Bits 11
  | .scan _ _ x _ r | .back _ r x => ports b o x r [] []
  | .halt _ x => ports b o x [] [] []

def ok : Series.Adjust → Prop
  | .scan n _ _ y _ => n = true ∧ y.tail = []
  | _ => True

variable {P : Code q k} {b : Lanes} {o : Output} {e : Main k} {pc : Fin 6 ↪ Fin q}
  {ret : Bool → Fin q} {v : Bits k}
  (ins : (block e pc ret).Installed P)

theorem row_scan (h : Heads 4 k) (c u : Bool) :
    (block e pc ret).row (scan c u) h = forward e pc h c u := by
  cases c <;> cases u <;> rfl

theorem row_back (h : Heads 4 k) (c : Bool) :
    (block e pc ret).row (back c) h = reverseRow e pc ret h c := by cases c <;> rfl

theorem bit_enc (x : Bool) (xs : Word) : rd (enc (x::xs)).head? = x := by
  cases x <;> rfl

include ins
theorem step_aux {x r x' r' : Word} (hv : readAt e v = ports b o x r [] [])
    (i : Fin 6) (j : Fin q) (a d : Edit 4 k)
    (eq : (block e pc ret).row i (eyes v) = ⟨j,writes e (edit e a d)⟩)
    (l : a.read v = enc x') (m : d.read v = enc r') :
    ∃ w, readAt e w = ports b o x' r' [] [] ∧
      Trace P (Set.range pc) (Away e) ⟨pc i,v⟩ ⟨j,w⟩ 1 := by
  apply row_step ins e i v j _ _ eq
  intro s
  fin_cases s
  · exact congrFun hv 0
  · exact congrFun hv 1
  · exact congrFun hv 2
  · exact congrFun hv 3
  · exact congrFun hv 4
  · exact congrFun hv 5
  · exact congrFun hv 6
  · exact l
  · exact m
  · rfl
  · rfl

theorem step {s : Series.Adjust} (hs : ok s) (busy : Series.adjusted s = false)
    (hv : readAt e v = bank b o s) :
    ok (Series.adjust s) ∧ ∃ w, readAt e w = bank b o (Series.adjust s) ∧
      Trace P (Set.range pc) (Away e) ⟨pcOf pc ret s,v⟩
        ⟨pcOf pc ret (Series.adjust s),w⟩ 1 := by
  cases s with
  | halt => contradiction
  | scan n c x y r =>
    obtain ⟨rfl,tail⟩ := hs
    have l : v (e 7) = enc x := congrFun hv 7
    have m : v (e 8) = enc r := congrFun hv 8
    cases x with
    | nil =>
      refine ⟨trivial,step_aux ins hv (scan c (Series.headBit y)) (pc (back c))
        idle (get (e 8)) ?_ rfl m⟩
      rw [row_scan,forward,if_pos (show eyes v (e 7) = none by unfold eyes; rw [l]; rfl)]
    | cons a x =>
      let z := Series.headBit y
      rw [Series.adjust,tail]
      refine ⟨⟨rfl,rfl⟩,step_aux ins hv (scan c z)
        (pc (scan (Series.carry true a z c) false)) (dropTop (e 7))
        (put (Series.bit a z c) (e 8)) ?_ ?_ ?_⟩
      · rw [row_scan,forward]
        unfold eyes
        rw [l,if_neg (by simp [enc]),bit_enc]
      · exact congrArg List.tail l
      · exact congrArg (fun u => enc [Series.bit a z c] ++ u) m
  | back c r x =>
    have l : v (e 7) = enc x := congrFun hv 7
    have m : v (e 8) = enc r := congrFun hv 8
    cases r with
    | nil =>
      refine ⟨trivial,step_aux ins hv (back c) (ret c) (get (e 7)) idle ?_ l rfl⟩
      rw [row_back,reverseRow,if_pos (show eyes v (e 8) = none by unfold eyes; rw [m]; rfl)]
    | cons a r =>
      refine ⟨trivial,step_aux ins hv (back c) (pc (back c)) (put a (e 7))
        (dropTop (e 8)) ?_ ?_ ?_⟩
      · rw [row_back,reverseRow]
        unfold eyes
        rw [m,if_neg (by simp [enc]),bit_enc]
      · exact congrArg (fun u => enc [a] ++ u) l
      · exact congrArg List.tail m

theorem trace {s z : Series.Adjust} (first : First Series.adjust Series.adjusted s t z)
    (hs : ok s) (hv : readAt e v = bank b o s) :
    ∃ w, readAt e w = bank b o z ∧
      Trace P (Set.range pc) (Away e) ⟨pcOf pc ret s,v⟩ ⟨pcOf pc ret z,w⟩ t := by
  induction t generalizing s v with
  | zero =>
    have eq : s = z := first.1
    subst s
    exact ⟨v,hv,rfl,by simp,fun i hi _ _ => by rw [show i = 0 by omega]; rfl⟩
  | succ t ih =>
    have busy : Series.adjusted s = false := first.2.2 0 (Nat.zero_lt_succ _)
    obtain ⟨hs',w,hw,tr⟩ := step ins hs busy hv
    obtain ⟨y,hy,r⟩ := ih
      ⟨by rw [← Function.iterate_succ_apply]; exact first.1,first.2.1,
        fun i hi => by rw [← Function.iterate_succ_apply]; exact first.2.2 _ (by omega)⟩ hs' hw
    exact ⟨y,hy,by rw [Nat.add_comm t 1]; exact tr.cat r⟩

/-- The same six fixed labels suffice for every row including a padded
zero. Exactly the final borrow controls whether there is another row. -/
theorem decrement {x : Word} (hx : 0 < x.length)
    (hv : readAt e v = ports b o x [] [] []) :
    ∃ (y : Word) (w : Bits k), y.length = x.length ∧ (0 < valueLE x → valueLE y + 1 = valueLE x) ∧
      readAt e w = ports b o y [] [] [] ∧
      Trace P (Set.range pc) (Away e) ⟨pc 3,v⟩ ⟨ret (decide (valueLE x = 0)),w⟩
        (Series.addTime x) := by
  obtain ⟨y,h,hl,hv'⟩ := Series.dec_first x hx
  obtain ⟨w,hw,r⟩ := trace (b := b) (o := o) ins h ⟨rfl,rfl⟩ hv
  exact ⟨y,w,hl,hv',hw,r⟩

end Down

/-- The actual first countdown, before branch selection. It is the same
word as at the first completed subtraction of the resident interpreter.
This also explains why the return PC for false is a working label. -/
theorem first_count {a : Bank} (h : Inputs a p (m+1))
    (run : First Executed.advance Executed.stopped (Executed.openPins p eps K a.setup a.c0) t
      (a,.go (.halt (suffixOut p eps K (m+1) 0))))
    {e : Main k} {f : Front.FourSlots k} {pc : Fin 16 ↪ Fin q} {dc : Fin 6 ↪ Fin q}
    {ret : Bool → Fin q} {P : Code q k} (front : (Front.block e f pc (dc 3)).Installed P)
    (ins : (Down.block e dc ret).Installed P)
    (sep : ∀ i, pc i ≠ ret false) (sep' : ∀ i, dc i ≠ ret false)
    {v : Bits k} (src : ∀ i, v (f i) = Front.sources a i) (safe : ∀ i, Away e (f i)) :
    let n := m+1
    let b := words p n
    let o := suffixOut p eps K n n
    let d := bitTicks p n + 2 + Series.addTime n.bits
    ∃ (j : Word) (y : Bits k), valueLE j = m ∧ j.length = n.bits.length ∧
      readAt e y = ports b o j [] [] [] ∧
      Trace P (fun l => l ∈ Set.range pc ∨ l ∈ Set.range dc) (Away e) ⟨pc 0,v⟩ ⟨ret false,y⟩ d ∧
      (∀ i < d, ((ParallelStore.next P)^[i] ⟨pc 0,v⟩).pc ≠ ret false) ∧
      (∀ i, y (f i) = Front.sources a i) ∧ d ≤ t+1 ∧
      RunsTo p eps K (.down b o (.halt false j))
        (t-(bitTicks p n+1+Series.addTime n.bits)) (suffixOut p eps K n 0) := by
  intro n b o d
  have pos : 0 < n.bits.length := by
    by_contra! hn
    have hv := (bits_spec n).1
    rw [List.length_eq_zero_iff.mp (by omega : n.bits.length = 0),valueLE] at hv
    omega
  obtain ⟨j,hj,lj,hv⟩ := Series.dec_first n.bits pos
  rw [(bits_spec n).1,show decide (n=0) = false by simp [n]] at hj
  rw [(bits_spec n).1] at hv
  have he : valueLE j = m := Nat.succ.inj (hv (Nat.succ_pos _))
  have hd : Routed.Path p eps K (count b o n.bits) (.down b o (.halt false j))
      (Series.addTime n.bits) 0 :=
    Routed.of_first hj (Control.down b o)
      (fun u hu => by cases u <;> first | rfl | contradiction) (fun _ => rfl) (fun _ => rfl)
  have path := Executed.of_path ((start_pass (eps := eps) (K := K) h).join hd)
  obtain ⟨le,left⟩ := cut (underlying run) path.1 path.2
  obtain ⟨w,hw,tr⟩ := Front.first_row front h src eps K
  obtain ⟨y,hy,c⟩ := Down.trace (b := b) (o := o) ins hj ⟨rfl,rfl⟩ hw
  have g : Trace P (fun l => l ∈ Set.range pc ∨ l ∈ Set.range dc) (Away e)
      ⟨pc 0,v⟩ ⟨ret false,y⟩ d :=
    (tr.mono (V := fun l => l ∈ Set.range pc ∨ l ∈ Set.range dc) (K := Away e)
      (fun _ z => Or.inl z) (fun _ z => z)).cat (c.mono (fun _ z => Or.inr z) (fun _ z => z))
  refine ⟨j,y,he,lj,hy,g,?_,fun i => (g.keeps _ (safe i)).trans (src i),?_,left⟩
  · intro i hi hit
    rcases (g.mid i hi).1 with ⟨u,hu⟩|⟨u,hu⟩
    · exact sep u (hu.trans hit)
    · exact sep' u (hu.trans hit)
  · change bitTicks p n+1+Series.addTime n.bits ≤ t at le
    unfold d
    omega

theorem one_slot {e : Main k} {f : Fin 11 → Edit 4 k}
    (w : ∀ i, (f i).front.length ≤ 1) (j : Fin k) :
    (writes e f j).front.length ≤ 1 := by
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    rw [writes_slot]
    exact w _
  rw [writes_outside e f j (not_exists.mp h)]
  exact Nat.zero_le _

namespace Front

theorem small (e : Main k) (a : FourSlots k) : (code e a : Piece q k).Small 1 := by
  intro pc ret i h j
  have w (l : Option (Fin 4)) : (pushDigit l).length ≤ 1 := by
    unfold pushDigit
    split
    · exact le_rfl
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have ad (d : Fin 4) (last : Bool) : ∀ u, ((add e d last) u).front.length ≤ 1 := by
    intro u
    fin_cases u <;> first | exact Nat.zero_le _ | exact le_rfl | cases last <;> exact Nat.zero_le _
  simp only [code]
  split
  · apply one_slot
    intro u
    fin_cases u <;> exact Nat.zero_le _
  split
  · split
    · apply one_slot
      intro u
      fin_cases u <;> exact Nat.zero_le _
    · apply one_slot
      intro u
      fin_cases u
      · exact w (h (e 7))
      · exact w (h (e 8))
      · exact w (h (e 9))
      · exact w (h (e 10))
      all_goals exact Nat.zero_le _
  split
  · apply one_slot
    intro u
    fin_cases u <;> first | exact Nat.zero_le _ | exact le_rfl | cases one e h <;> exact Nat.zero_le _
  unfold adder
  split <;> exact one_slot (ad _ _) _

end Front

namespace Down

theorem small (e : Main k) (pc : Fin 6 ↪ Fin q) (ret : Bool → Fin q)
    (i : Fin 6) (h : Heads 4 k) (j : Fin k) :
    (((block e pc ret).row i h).write j).front.length ≤ 1 := by
  have ed {a b : Edit 4 k} (l : a.front.length ≤ 1) (m : b.front.length ≤ 1) :
      (writes e (edit e a b) j).front.length ≤ 1 := by
    apply one_slot
    intro u
    fin_cases u <;> first | exact l | exact m | exact Nat.zero_le _
  have f (c y) : ((forward e pc h c y).write j).front.length ≤ 1 := by
    unfold forward
    split
    · exact ed (Nat.zero_le _) (Nat.zero_le _)
    · exact ed (Nat.zero_le _) (le_refl 1)
  have g (c) : ((reverseRow e pc ret h c).write j).front.length ≤ 1 := by
    unfold reverseRow
    split
    · exact ed (Nat.zero_le _) (Nat.zero_le _)
    · exact ed (le_refl 1) (Nat.zero_le _)
  fin_cases i
  · exact f true false
  · exact f true true
  · exact f false false
  · exact f false true
  · exact g true
  · exact g false

end Down

def install (P : Code q k) (e : Main k) (f : Front.FourSlots k) (pc : Fin 16 ↪ Fin q)
    (dc : Fin 6 ↪ Fin q) (ret : Bool → Fin q) : Code q k :=
  (Down.block e dc ret).add ((Front.block e f pc (dc 3)).add P)

theorem installed {H : ℕ} {P : Code q k} (h : ParallelStore.Short P H) (pos : 1 ≤ H)
    (e : Main k) (f : Front.FourSlots k) (pc : Fin 16 ↪ Fin q)
    (dc : Fin 6 ↪ Fin q) (ret : Bool → Fin q) (sep : ∀ i j, dc i ≠ pc j) :
    let T := install P e f pc dc ret
    ParallelStore.Short T H ∧ (Front.block e f pc (dc 3)).Installed T ∧
      (Down.block e dc ret).Installed T ∧
      ∀ l, (∀ i, pc i ≠ l) → (∀ i, dc i ≠ l) → T.code l = P.code l := by
  let F := Front.block e f pc (dc 3)
  let D := Down.block e dc ret
  have g := F.short_add h (fun i s j =>
    (Front.small (q := q) e f pc (dc 3) i s j).trans pos)
  exact ⟨D.short_add g (fun i s j => (Down.small e dc ret i s j).trans pos),
    D.preserves (F.installed P) sep,D.installed _,
    fun l a b => (D.outside _ l b).trans (F.outside _ l a)⟩

/-- At the first nonempty count for a singleton the row is the one-bit
zero word. For a larger input all high zeroes from subtraction survive. -/
theorem first_word_singleton {j : Word} (low : valueLE j = 0)
    (len : j.length = (Nat.bits 1).length) : j = [false] := by
  have eq : (1 : ℕ).bits = [true] := by
    change (Nat.bit true 0).bits = _
    rw [Nat.bits_append_bit 0 true (Nat.bit_ne_zero_iff.mp (by decide))]
    simp
  rw [eq] at len
  cases j with
  | nil => contradiction
  | cons x xs =>
    have h : xs = [] := List.length_eq_zero_iff.mp (Nat.succ.inj len)
    subst xs
    cases x
    · rfl
    · simp [valueLE] at low

/-! Reuse the same two sending labels at every row, including the
single-node branch. The marker stack controls the exact frame length. -/

namespace Send
open Front (idle get dropTop)

def output (e : Main k) (node : Bool) (u : Fin 4) (a d : Edit 4 k) :
    Fin 11 → Edit 4 k :=
  vector (get (e 0)) (get (e 1)) (get (e 2)) (get (e 3))
    (get (e 4)) (⟨if node then [u] else [],.copy (e 5)⟩) (⟨if node then [] else [u],.copy (e 6)⟩)
    (get (e 7)) a d idle

def atNode (n : Bool) : Fin 2 := if n then 1 else 0

def action (e : Main k) (pc : Fin 2 ↪ Fin q) (ret : Bool → Fin q) (n : Bool)
    (h : Heads 4 k) : RuleX q 4 k :=
  if h (e 8) = none then
    ⟨ret n,writes e (output e n 2 idle idle)⟩
  else
    ⟨pc (atNode n),writes e (output e n (recordBit (Down.rd (h (e 9))))
      (dropTop (e 8)) (dropTop (e 9)))⟩

def block (e : Main k) (pc : Fin 2 ↪ Fin q) (ret : Bool → Fin q) : Block q 4 k 2 :=
  ⟨pc,fun i => action e pc ret (decide (i = 1))⟩

variable {P : Code q k} {e : Main k} {pc : Fin 2 ↪ Fin q} {ret : Bool → Fin q}
    {v : Bits k} {b : Lanes} {o : Output} {j ms x : Word}

theorem row (n : Bool) (h : Heads 4 k) :
    (block e pc ret).row (atNode n) h = action e pc ret n h := by cases n <;> rfl

theorem append_port (hv : readAt e v = ports b o j ms x []) (n : Bool)
    (u : Fin 4) (a d : Edit 4 k) {s t : Word} (ha : a.read v = enc s) (hd : d.read v = enc t)
    (i : Fin 11) : (output e n u a d i).read v =
      ports b (appendTo n o [u]) j s t [] i := by
  fin_cases i
  · exact congrFun hv 0
  · exact congrFun hv 1
  · exact congrFun hv 2
  · exact congrFun hv 3
  · cases n <;> exact congrFun hv 4
  · cases n
    · exact congrFun hv 5
    · exact congrArg (List.cons u) (congrFun hv 5)
  · cases n
    · exact congrArg (List.cons u) (congrFun hv 6)
    · exact congrFun hv 6
  · exact congrFun hv 7
  · exact ha
  · exact hd
  · rfl

theorem head (x : Word) : Down.rd (enc x).head? = x.headD false := by
  cases x with
  | nil => rfl
  | cons a x => exact Down.bit_enc a x

variable (ins : (block e pc ret).Installed P)
include ins
theorem send (n : Bool) (hv : readAt e v = ports b o j ms x []) :
    ∃ w, readAt e w =
        ports b (appendTo n o (2::(digits ms.length (valueLE x)).reverse.map recordBit))
          j [] [] [] ∧
      Trace P (Set.range pc) (Away e) ⟨pc (atNode n),v⟩ ⟨ret n,w⟩ (ms.length+1) := by
  induction ms generalizing v o x with
  | nil =>
    have z : v (e 8) = [] := congrFun hv 8
    have r := row_step ins e (atNode n) v (ret n) (output e n 2 idle idle)
      _ (by rw [row,action,if_pos (show eyes v (e 8) = none by unfold eyes; rw [z]; rfl)])
      (append_port hv n 2 idle idle (s := []) (t := []) rfl rfl)
    exact r
  | cons a ms ih =>
    have z : v (e 8) = enc (a::ms) := congrFun hv 8
    have g : v (e 9) = enc x := congrFun hv 9
    have d : (dropTop (e 9)).read v = enc x.tail :=
      (congrArg List.tail g).trans (by cases x <;> rfl)
    let u := recordBit (x.headD false)
    have go : (block e pc ret).row (atNode n) (eyes v) =
        ⟨pc (atNode n),writes e (output e n u (dropTop (e 8)) (dropTop (e 9)))⟩ := by
      rw [row,action]
      unfold eyes
      rw [z,if_neg (by simp [enc]),g,head]
    obtain ⟨y,hy,step⟩ := row_step ins e (atNode n) v _ _ _ go
      (append_port hv n u _ _ (s := ms) (t := x.tail) (congrArg List.tail z) d)
    obtain ⟨w,hw,run⟩ := ih hy
    have hx : decide (valueLE x % 2 = 1) = x.headD false ∧ valueLE x / 2 = valueLE x.tail := by
      cases x with
      | nil => exact ⟨rfl,rfl⟩
      | cons z t => cases z <;> simp [valueLE,List.headD]; omega
    rw [append_twice] at hw
    refine ⟨w,?_,?_⟩
    · rw [List.length_cons,digits,hx.1,hx.2,List.reverse_cons,List.map_append,List.map_singleton]
      exact hw
    · rw [List.length_cons,Nat.add_comm (ms.length+1) 1]
      exact step.cat run

theorem emitted (n : Bool) (hv : readAt e v = ports b (appendTo n o [3]) j ms x []) :
    ∃ w, readAt e w = ports b (appendTo n o (pack (digits ms.length (valueLE x)))) j [] [] [] ∧
      Trace P (Set.range pc) (Away e) ⟨pc (atNode n),v⟩ ⟨ret n,w⟩ (ms.length+1) := by
  have r := send ins n hv
  simp only [append_twice] at r
  exact r

end Send

namespace Close

open Front (idle get)

def onlyOutput (o : Output) : Bits 11 := ports ⟨[],[],[],[]⟩ o [] [] [] []

def clear (e : Main k) : Fin 11 → Edit 4 k :=
  vector idle idle idle idle
    (get (e 4)) (get (e 5)) (get (e 6))
    idle idle idle idle

def block (e : Main k) (pc : Fin 1 ↪ Fin q) (ret : Fin q) : Block q 4 k 1 :=
  ⟨pc,fun _ _ => ⟨ret,writes e (clear e)⟩⟩

theorem clean {P : Code q k} {e : Main k} {pc : Fin 1 ↪ Fin q} {ret : Fin q}
    {v : Bits k} {b : Lanes} {o : Output} {j : Word}
    (inst : (block e pc ret).Installed P) (hv : readAt e v = ports b o j [] [] []) :
    ∃ y, readAt e y = onlyOutput o ∧
      Trace P (Set.range pc) (Away e) ⟨pc 0,v⟩ ⟨ret,y⟩ 1 := by
  apply row_step inst e 0 v ret (clear e) _ rfl
  intro i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · exact congrFun hv 4
  · exact congrFun hv 5
  · exact congrFun hv 6
  all_goals rfl

/-- A padded all-zero row must take the high-borrow exit. The three
written outputs are kept literally, including internal signs and
padding. No internal PC, even the cleanup row, may equal the return. -/
theorem zero_exit {P : Code q k} {e : Main k} {dc : Fin 6 ↪ Fin q}
    {ret : Bool → Fin q} {pc : Fin 1 ↪ Fin q} {stop : Fin q}
    {v : Bits k} {b : Lanes} {o : Output} {j : Word}
    (dec : (Down.block e dc ret).Installed P) (inst : (block e pc stop).Installed P)
    (link : ret true = pc 0) (sep : ∀ i, dc i ≠ stop) (sep' : ∀ i, pc i ≠ stop)
    (hj : 0 < j.length) (zero : valueLE j = 0)
    (hv : readAt e v = ports b o j [] [] []) :
    ∃ y, readAt e y = onlyOutput o ∧
      Trace P (fun l => l ∈ Set.range dc ∨ l ∈ Set.range pc) (Away e)
        ⟨dc 3,v⟩ ⟨stop,y⟩ (Series.addTime j + 1) ∧
      ∀ i < Series.addTime j + 1, ((ParallelStore.next P)^[i] ⟨dc 3,v⟩).pc ≠ stop := by
  obtain ⟨x,w,_,_,hw,t⟩ := Down.decrement dec hj hv
  rw [show decide (valueLE j = 0) = true from decide_eq_true zero,link] at t
  obtain ⟨y,hy,u⟩ := clean inst hw
  have g := (t.mono (V := fun l => l ∈ Set.range dc ∨ l ∈ Set.range pc)
    (K := Away e) (fun _ z => Or.inl z) (fun _ z => z)).cat
      (u.mono (fun _ z => Or.inr z) (fun _ z => z))
  refine ⟨y,hy,g,?_⟩
  intro i hi hit
  rcases (g.mid i hi).1 with ⟨l,z⟩|⟨l,z⟩
  · exact sep l (z.trans hit)
  · exact sep' l (z.trans hit)

end Close

/-- From the original bank without assuming any execution, reach the
first branch point in the extended table. The residual interpreter
already has a chain with the literal endpoint Runs and positive grid.
These are table clocks; each one expands to three physical groups. -/
theorem installed_prefix (L : BosRead.Layout p) (he : 0 < eps)
    (gain : BosBounds.GainBudget eps K) {a : Bank} (h : Inputs a p (m+1))
    {P : Code q k} {H : ℕ} (short : ParallelStore.Short P H) (pos : 1 ≤ H)
    {e : Main k} {f : Front.FourSlots k} {pc : Fin 16 ↪ Fin q} {dc : Fin 6 ↪ Fin q}
    {ret : Bool → Fin q} (dis : ∀ i j, dc i ≠ pc j)
    (sep : ∀ i, pc i ≠ ret false) (sep' : ∀ i, dc i ≠ ret false)
    {v : Bits k} (src : ∀ i, v (f i) = Front.sources a i) (safe : ∀ i, Away e (f i)) :
    let n := m+1
    let b := words p n
    let o := suffixOut p eps K n n
    let d := bitTicks p n + 2 + Series.addTime n.bits
    let T := install P e f pc dc ret
    let x : ParallelStore.Tree.State q k := ⟨pc 0,v⟩
    ParallelStore.Short T H ∧ T.code (ret false) = P.code (ret false) ∧
    ∃ (ts : List ℕ) (j : Word) (y : Bits k), ts.length = n ∧
      (∀ t ∈ ts, t ≤ Executed.perRate p eps K * (n+2)^4 * Nat.clog 2 (n+2)) ∧
      First Executed.advance Executed.stopped (Executed.openPins p eps K a.setup a.c0)
        ts.sum (a,.go (.halt (suffixOut p eps K n 0))) ∧
      0 < d ∧ d ≤ ts.sum+1 ∧ valueLE j = m ∧ j.length = n.bits.length ∧
      (n = 1 → j = [false]) ∧ (∀ i, y (f i) = Front.sources a i) ∧
      readAt e y = ports b o j [] [] [] ∧
      Trace T (fun l => l ∈ Set.range pc ∨ l ∈ Set.range dc) (Away e) x ⟨ret false,y⟩ d ∧
      (∀ i < d, ((ParallelStore.next T)^[i] x).pc ≠ ret false) ∧
      Groups.run (ParallelStore.steps T d) (C7R6StackTable.pack x 0) =
        C7R6StackTable.pack ⟨ret false,y⟩ 0 ∧
      Chain p eps K b (.down b o (.halt false j))
        (ts.sum-(bitTicks p n+1+Series.addTime n.bits)) (.halt (suffixOut p eps K n 0)) := by
  intro n b o d T x
  obtain ⟨sm,g,u,out⟩ := installed short pos e f pc dc ret dis
  obtain ⟨ts,ln,cap,run,_⟩ := Executed.run_spec L he gain h
  obtain ⟨j,y,val,len,hy,tr,first,kept,le,rest⟩ := first_count h run g u sep sep' src safe
  have one (eq : n = 1) : j = [false] := by
    apply first_word_singleton
    · change m+1 = 1 at eq
      exact val.trans (Nat.succ.inj eq)
    · exact len.trans (congrArg (fun z : ℕ => z.bits.length) eq)
  exact ⟨sm,out _ sep sep',ts,j,y,ln,cap,run,by unfold d; omega,le,val,len,one,kept,hy,tr,
    first,tr.groups.1,chain_of_first rfl (grid_pos p _) rest⟩

/-! Enter each of the two Tree programs at the corresponding call in
the chain. The two return rows are installed in the same table, after
both tree blocks, and are charged to the outer driver. -/

namespace Receive

open ParallelStore.Tree (Site Library)
open Front (get idle)
variable {r A H Q base : ℕ} {S : Site k r} {e : Main k}

structure Mapping (S : Site k r) (e : Main k) : Prop where
  row : S.row = e 7
  low : S.lower = e 9
  high : S.upper = e 10
  grid : S.grid = e 3
  live : ∀ i, S.keep (e i)

def protect (S : Site k r) (e : Main k) (i : Fin k) := S.keep i ∧ Away e i

theorem loaded (f : Mapping S e) {v : Bits k} {b : Lanes} {o : Output} {j w x y : Word}
    (hv : readAt e v = ports b o j w x y) : S.input v j x y b.grid := by
  unfold Site.input
  rw [f.row,f.low,f.high,f.grid]
  exact ⟨congrFun hv 7,congrFun hv 9,congrFun hv 10,congrFun hv 3⟩

theorem main_kept (f : Mapping S e) {v z : Bits k} {a : Bits 11}
    (hv : readAt e v = a) (keep : ∀ i,S.keep i → z i = v i) : readAt e z = a := by
  funext i
  exact (keep _ (f.live i)).trans (congrFun hv i)

def take (S : Site k r) (e : Main k) (a : Fin 11 → Edit 4 k) (i : Fin k) : Edit 4 k :=
  letI := S.mask
  if S.keep i then writes e a i else idle

def onKey (S : Site k r) (e : Main k) : Fin 11 → Edit 4 k :=
  vector (get (e 0)) (get (e 1)) (get (e 2)) (get (e 3))
    (get (e 4)) (get (e 5)) (get (e 6))
    (get (e 7)) (get (S.addr 2)) (get (S.addr 3)) (get (e 1))

def onWeight (S : Site k r) (e : Main k) : Fin 11 → Edit 4 k :=
  Send.output e false 3 (get (S.addr 2)) (get (S.addr 2))

def row (S : Site k r) (e : Main k) (node : Bool → Fin q) (send : Fin q)
    (i : Fin 2) (h : Heads 4 k) : RuleX q 4 k :=
  if i = 0 then ⟨node (!(h (S.addr 2)).isNone),take S e (onKey S e)⟩
  else ⟨send,take S e (onWeight S e)⟩

def block (S : Site k r) (e : Main k) (node : Bool → Fin q) (send : Fin q)
    (pc : Fin 2 ↪ Fin q) : Block q 4 k 2 := ⟨pc,row S e node send⟩

def startNode (b : Lanes) (o : Output) (j : Word) (a : Series.Argument) : Bits 11 :=
  vector (enc b.len) (enc b.node) (enc b.weight) (enc b.grid)
    o.scaleStack o.nodeStack o.weightStack
    (enc j) (enc a.m) (ParallelStore.Tree.Counter.clock a.shifts) (enc b.node)

variable {node : Bool → Fin q} {send : Fin q} {pc : Fin 2 ↪ Fin q}
  {P : Code q k} {v : Bits k} {b : Lanes} {o : Output} {j w x y : Word}
  (map : Mapping S e) (ins : (block S e node send pc).Installed P)

include map ins in
theorem advance (i : Fin 2) (ret : Fin q) (a : Fin 11 → Edit 4 k) (u : Bits 11)
    (eq : row S e node send i (eyes v) = ⟨ret,take S e a⟩)
    (read : ∀ s, (a s).read v = u s) :
    ∃ z, readAt e z = u ∧ (∀ l, ¬ S.keep l → z l = []) ∧
      Trace P (Set.range pc) (protect S e) ⟨pc i,v⟩ ⟨ret,z⟩ 1 := by
  obtain ⟨step,active⟩ := (block S e node send pc).execute ins i v
  change ParallelStore.next P ⟨pc i,v⟩ = ⟨(row S e node send i (eyes v)).pc,
    fun j => ((row S e node send i (eyes v)).write j).read v⟩ at step
  rw [eq] at step
  refine ⟨_,?_,?_,Trace.one step active ⟨i,rfl⟩ ?_⟩
  · funext l
    change (take S e a (e l)).read v = u l
    simp only [take,if_pos (map.live l),writes_slot,read]
  · intro l h
    change (take S e a l).read v = []
    simp only [take,if_neg h]
    rfl
  · intro j h
    change (take S e a j).read v = v j
    simp only [take,if_pos h.1,writes_outside e a j h.2]
    rfl

include map ins in
theorem key_row {a : Series.Argument} (hv : readAt e v = ports b o j w x y)
    (ready : S.keyReady a v) :
    ∃ z, readAt e z = startNode b o j a ∧ (∀ l, ¬ S.keep l → z l = []) ∧
      Trace P (Set.range pc) (protect S e) ⟨pc 0,v⟩ ⟨node a.neg,z⟩ 1 := by
  obtain ⟨neg,u,g,_⟩ := ready
  have sign : (!(eyes v (S.addr 2)).isNone) = a.neg := by
    rw [neg]
    unfold eyes
    rw [u]
    cases a.m <;> rfl
  refine advance map ins 0 _ (onKey S e) _ ?_ ?_
  · rw [row,if_pos rfl,sign]
  intro i
  fin_cases i
  · exact congrFun hv 0
  · exact congrFun hv 1
  · exact congrFun hv 2
  · exact congrFun hv 3
  · exact congrFun hv 4
  · exact congrFun hv 5
  · exact congrFun hv 6
  · exact congrFun hv 7
  · exact u
  · exact g
  · exact congrFun hv 1

include map ins in
theorem weight_row {a : Word} (hv : readAt e v = ports b o j w x y)
    (ready : S.weightReady a v) :
    ∃ z, readAt e z = ports b (appendTo false o [3]) j a a [] ∧ (∀ l, ¬ S.keep l → z l = []) ∧
      Trace P (Set.range pc) (protect S e) ⟨pc 1,v⟩ ⟨send,z⟩ 1 := by
  refine advance map ins 1 _ (onWeight S e) _ rfl ?_
  intro i
  fin_cases i
  · exact congrFun hv 0
  · exact congrFun hv 1
  · exact congrFun hv 2
  · exact congrFun hv 3
  · exact congrFun hv 4
  · exact congrFun hv 5
  · exact congrArg (List.cons (3:Fin 4)) (congrFun hv 6)
  · exact congrFun hv 7
  · exact ready.1
  · exact ready.1
  · rfl

variable (L : Library S.pair.room A H Q) (M : Library S.endpoint.room A H Q)

abbrev Layout (L : Library S.pair.room A H Q) (M : Library S.endpoint.room A H Q)
    (P : Code q k) (p : ℕ) (eps K : ℚ) (base : ℕ) :=
  Piece.Together (Site.keyProgram L M q p eps K) (Site.weightProgram L M q p eps K) P H base

variable {L M} (T : Layout L M P p eps K base)

def returns {C E : Piece q k} (t : Piece.Together C E P H base) : Fin 2 ↪ Fin q where
  toFun i := if i = 0 then t.left else t.right
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact (t.distinct h).elim |
      exact (t.distinct h.symm).elim

theorem rows_free {C E : Piece q k} (t : Piece.Together C E P H base) (l : Fin q)
    (a : l ≠ t.left) (b : l ≠ t.right) (i : Fin 2) : returns t i ≠ l := by
  change (if i = 0 then t.left else t.right) ≠ l
  split
  · exact Ne.symm a
  · exact Ne.symm b

def installRows {C E : Piece q k} (t : Piece.Together C E P H base) (S : Site k r)
    (e : Main k) (node : Bool → Fin q) (send : Fin q) : Code q k :=
  (block S e node send (returns t)).add t.table

/-- Add only the two previously vacant continuation rows. -/
theorem both {C E : Piece q k} (t : Piece.Together C E P H base) (S : Site k r)
    (e : Main k) (node : Bool → Fin q) (send : Fin q) :
    let U := installRows t S e node send
    (C.block t.a t.left).Installed U ∧ (E.block t.b t.right).Installed U ∧
      (block S e node send (returns t)).Installed U := by
  let R := block S e node send (returns t)
  exact ⟨R.preserves t.first (fun i j => rows_free t _ (t.freeA j).1 (t.freeA j).2 i),
    R.preserves t.second (fun i j => rows_free t _ (t.freeB j).2 (t.freeB j).1 i),
    R.installed t.table⟩

def phase {C E : Piece q k} (t : Piece.Together C E P H base) (l : Fin q) : Prop :=
  l ∈ Set.range t.a ∨ l ∈ Set.range t.b ∨ l = t.left ∨ l = t.right

theorem return_phase {C E : Piece q k} (t : Piece.Together C E P H base) (l)
    (h : l ∈ Set.range (returns t)) : phase t l := by
  obtain ⟨i,rfl⟩ := h
  right; right
  fin_cases i
  · exact .inl rfl
  · exact .inr rfl

theorem allowance {d : ℕ} (u : d ≤ (A+3)*(t+1)) : d + 1 ≤ (A+3)*(t+2) := by
  rw [Nat.mul_succ (A+3) (t+1)]
  exact Nat.add_le_add u (by omega)

include map in
theorem key (hp : 0 < p) (he : 0 < eps) (dst : Bool → Fin q) (wt : Fin q)
    (hv : readAt e v = ports b o j w x y) (hg : 0 < valueLE b.grid)
    {a : Series.Argument}
    (run : (Endpoint.keyBox p eps K).Runs (.key b o j w x y) t a) :
    let U := installRows T S e dst wt
    let C := Site.keyProgram L M q p eps K
    ∃ d z, 0 < d ∧ d ≤ (A+3)*(t+2) ∧ readAt e z = startNode b o j a ∧
      (∀ l, ¬ S.keep l → z l = []) ∧
      Trace U (phase T) (protect S e) ⟨T.a C.start,v⟩ ⟨dst a.neg,z⟩ d := by
  obtain ⟨ik,_,ir⟩ := both T S e dst wt
  obtain ⟨d,z,_,le,r,kept,tr,_⟩ :=
    Site.keyFirst L M hp he (loaded map hv) hg run T.a (fun i => (T.freeA i).1) ik
  obtain ⟨u,hu,clear,exit⟩ := key_row map ir (main_kept map hv kept) r
  exact ⟨d+1,u,Nat.succ_pos _,allowance le,hu,clear,
    (tr.mono (V := phase T) (K := protect S e) (fun _ g => Or.inl g)
      (fun _ g => g.1)).cat (exit.mono (return_phase T) (fun _ g => g))⟩

include map in
theorem weight (dst : Bool → Fin q) (wt : Fin q)
    (hv : readAt e v = ports b o j w x y) {a : Word}
    (run : (Endpoint.weightBox p eps K).Runs (.weight b o j w x y) t a) :
    let U := installRows T S e dst wt
    let C := Site.weightProgram L M q p eps K
    ∃ d z, 0 < d ∧ d ≤ (A+3)*(t+2) ∧ readAt e z = ports b (appendTo false o [3]) j a a [] ∧
      (∀ l, ¬ S.keep l → z l = []) ∧
      Trace U (phase T) (protect S e) ⟨T.b C.start,v⟩ ⟨wt,z⟩ d := by
  obtain ⟨_,iw,ir⟩ := both T S e dst wt
  obtain ⟨d,z,_,le,r,kept,tr,_⟩ :=
    Site.weightFirst L M (loaded map hv) run T.b (fun i => (T.freeB i).1) iw
  obtain ⟨u,hu,clear,exit⟩ := weight_row map ir (main_kept map hv kept) r
  exact ⟨d+1,u,Nat.succ_pos _,allowance le,hu,clear,
    (tr.mono (V := phase T) (K := protect S e) (fun _ g => Or.inr (Or.inl g))
      (fun _ g => g.1)).cat (exit.mono (return_phase T) (fun _ g => g))⟩

theorem small (S : Site k r) (e : Main k) (node : Bool → Fin q) (send : Fin q)
    (i : Fin 2) (h : Heads 4 k) (l : Fin k) :
    ((row S e node send i h).write l).front.length ≤ 1 := by
  have w (f : Fin 11 → Edit 4 k) (u : ∀ i, (f i).front.length ≤ 1) :
      (take S e f l).front.length ≤ 1 := by
    simp only [take]
    split
    · exact one_slot u _
    · exact Nat.zero_le _
  unfold row
  split
  · apply w
    intro z
    fin_cases z <;> exact Nat.zero_le _
  apply w
  intro z
  fin_cases z <;> first | exact Nat.zero_le _ | exact le_rfl

theorem extend {C E : Piece q k} (t : Piece.Together C E P H base)
    (S : Site k r) (e : Main k) (node : Bool → Fin q) (send : Fin q) (pos : 1 ≤ H) :
    let U := installRows t S e node send
    ParallelStore.Short U H ∧
      (∀ l, ¬ phase t l → U.code l = P.code l) ∧
      (∀ l, phase t l → base ≤ l.val ∧ l.val ≤ base+C.count+1+E.count) := by
  let R := block S e node send (returns t)
  refine ⟨R.short_add t.fits (fun i h l => (small S e node send i h l).trans pos),?_,?_⟩
  · intro l off
    exact (R.outside _ l (fun i h => off (return_phase t _ ⟨i,h⟩))).trans
      (t.outside _ (fun i h => off (.inl ⟨i,h⟩)) (fun i h => off (.inr (.inl ⟨i,h⟩))))
  intro l live
  rcases live with ⟨i,rfl⟩ | ⟨i,rfl⟩ | rfl | rfl
  · rw [t.rangeA]; omega
  · rw [t.rangeB]; omega
  · rw [t.endA]; omega
  · rw [t.endB]; omega

def mainSlots (space : 89 ≤ k) : Main k :=
  ⟨fun i => ⟨4+i.val,by omega⟩,fun i j eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩

def fixedSite (space : 89 ≤ k) : Site k 12 :=
  Site.consecutive (d := 60) space 11 13 14 7

theorem wired (space : 89 ≤ k) : Mapping (fixedSite space) (mainSlots space) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i
  left
  change 4+i.val < 60
  omega

theorem outer (space : 89 ≤ k) (i : Fin k) (hi : i.val < 4 ∨ 89 ≤ i.val) :
    protect (fixedSite space) (mainSlots space) i := by
  constructor
  · change i.val < 60 ∨ 89 ≤ i.val
    omega
  intro j eq
  have z : 4+j.val = i.val := congrArg Fin.val eq
  omega

def basePC : ℕ := 16 + 4096 + 2*Floor.Physical.Standalone.count

end Receive

/-! At the end of a countdown, a single look at the length head would
confuse one with three. The second row checks the saved tail as well. -/

namespace Branch

open Front (idle get dropTop)
open Receive (startNode)

def eyesOne (e : Main k) (h : Heads 4 k) :=
  decide (h (e 0) = some 1 ∧ h (e 10) = none)

def probe (e : Main k) : Fin 11 → Edit 4 k :=
  vector (get (e 0)) (get (e 1)) (get (e 2)) (get (e 3))
    (get (e 4)) (get (e 5)) (get (e 6))
    (get (e 7)) idle idle (dropTop (e 0))

def peek (b : Lanes) (o : Output) (j : Word) : Bits 11 :=
  vector (enc b.len) (enc b.node) (enc b.weight) (enc b.grid)
    o.scaleStack o.nodeStack o.weightStack (enc j) [] [] (enc b.len).tail

def unitWord (e : Main k) (w : Bool) : Fin 11 → Edit 4 k :=
  vector (get (e 0)) (get (e 1)) (get (e 2)) (get (e 3))
    (get (e 4)) (get (e 5)) (get (e 6))
    (get (e 7)) ⟨[1],.empty⟩ ⟨[0],.empty⟩ (get (if w then e 2 else e 1))

def sendOne (e : Main k) : Fin 11 → Edit 4 k :=
  Send.output e true 3 ⟨[1],.empty⟩ ⟨[1],.empty⟩

def launch (b : Lanes) (o : Output) (j : Word) (w : Bool) : Bits 11 :=
  if w then ports b (appendTo true o [3]) j [true] [true] []
  else startNode b o j Series.one

def block (e : Main k) (pc : Fin 2 ↪ Fin q) (dest : Bool → Fin q) : Block q 4 k 2 :=
  ⟨pc,fun i h => if i = 0 then ⟨pc 1,writes e (probe e)⟩
    else ⟨dest (eyesOne e h),writes e (if eyesOne e h then sendOne e else unitWord e false)⟩⟩

variable {P : Code q k} {e : Main k} {pc : Fin 2 ↪ Fin q} {dest : Bool → Fin q}
  {v : Bits k} {b : Lanes} {o : Output} {j : Word}

theorem test (hv : readAt e v = peek b o j) : eyesOne e (eyes v) = single b.len := by
  have h : v (e 0) = enc b.len := congrFun hv 0
  have g : v (e 10) = (enc b.len).tail := congrFun hv 10
  unfold eyesOne eyes
  rw [h,g]
  cases b.len with
  | nil => rfl
  | cons x s => cases x <;> cases s <;> rfl

theorem start (hv : readAt e v = peek b o j) (singleRow : Bool) (i : Fin 11) :
    ((if singleRow then sendOne e else unitWord e false) i).read v =
      launch b o j singleRow i := by
  cases singleRow
  · fin_cases i
    · exact congrFun hv 0
    · exact congrFun hv 1
    · exact congrFun hv 2
    · exact congrFun hv 3
    · exact congrFun hv 4
    · exact congrFun hv 5
    · exact congrFun hv 6
    · exact congrFun hv 7
    · rfl
    · rfl
    · exact congrFun hv 1
  · fin_cases i
    · exact congrFun hv 0
    · exact congrFun hv 1
    · exact congrFun hv 2
    · exact congrFun hv 3
    · exact congrFun hv 4
    · exact congrArg (List.cons (3:Fin 4)) (congrFun hv 5)
    · exact congrFun hv 6
    · exact congrFun hv 7
    · rfl
    · rfl
    · rfl

theorem select (ins : (block e pc dest).Installed P)
    (hv : readAt e v = ports b o j [] [] []) :
    ∃ y, readAt e y = launch b o j (single b.len) ∧
      Trace P (Set.range pc) (Away e) ⟨pc 0,v⟩ ⟨dest (single b.len),y⟩ 2 := by
  have probeVal : ∀ i, (probe e i).read v = peek b o j i := by
    intro i
    fin_cases i
    · exact congrFun hv 0
    · exact congrFun hv 1
    · exact congrFun hv 2
    · exact congrFun hv 3
    · exact congrFun hv 4
    · exact congrFun hv 5
    · exact congrFun hv 6
    · exact congrFun hv 7
    · rfl
    · rfl
    · exact congrArg List.tail (congrFun hv 0)
  obtain ⟨w,hw,t⟩ := row_step ins e 0 v (pc 1) _ _ rfl probeVal
  have eq := test hw
  obtain ⟨y,hy,r⟩ := row_step ins e 1 w (dest (single b.len))
    (if single b.len then sendOne e else unitWord e false) _
    (by rw [← eq]; rfl) (start hw (single b.len))
  exact ⟨y,hy,t.cat r⟩

def weightBank (b : Lanes) (o : Output) (j : Word) : Bits 11 :=
  vector (enc b.len) (enc b.node) (enc b.weight) (enc b.grid)
    o.scaleStack o.nodeStack o.weightStack (enc j) [1] [0] (enc b.weight)

def nextWeight (e : Main k) (pc : Fin 1 ↪ Fin q) (ret : Fin q) : Block q 4 k 1 :=
  ⟨pc,fun _ _ => ⟨ret,writes e (unitWord e true)⟩⟩

theorem to_weight {st : Fin 1 ↪ Fin q} {ret : Fin q}
    (inst : (nextWeight e st ret).Installed P)
    (hv : readAt e v = ports b o j [] [] []) :
    ∃ y, readAt e y = weightBank b o j ∧
      Trace P (Set.range st) (Away e) ⟨st 0,v⟩ ⟨ret,y⟩ 1 := by
  apply row_step inst e 0 v ret (unitWord e true) _ rfl
  intro i
  fin_cases i
  · exact congrFun hv 0
  · exact congrFun hv 1
  · exact congrFun hv 2
  · exact congrFun hv 3
  · exact congrFun hv 4
  · exact congrFun hv 5
  · exact congrFun hv 6
  · exact congrFun hv 7
  · rfl
  · rfl
  · exact congrFun hv 2

def shift (e : Main k) : Fin 11 → Edit 4 k :=
  vector (get (e 0)) (get (e 1)) (get (e 2)) (get (e 3))
    (get (e 4)) (get (e 5)) (get (e 6)) (get (e 7))
    (dropTop (e 9)) (get (e 9)) idle

def openNode (e : Main k) (pc : Fin 2 ↪ Fin q) (ret : Fin q) : Block q 4 k 2 :=
  ⟨pc,fun i _ => if i=0 then ⟨pc 1,writes e (shift e)⟩
    else ⟨ret,writes e (Send.output e true 3 (dropTop (e 8)) (get (e 9)))⟩⟩

theorem node {w x y : Word} {ret : Fin q}
    (inst : (openNode e pc ret).Installed P)
    (hv : readAt e v = ports b o j w x y) :
    ∃ z, readAt e z = ports b (appendTo true o [3]) j x.tail.tail x [] ∧
      Trace P (Set.range pc) (Away e) ⟨pc 0,v⟩ ⟨ret,z⟩ 2 := by
  have u : v (e 9) = enc x := congrFun hv 9
  have d : (dropTop (e 9)).read v = enc x.tail :=
    (congrArg List.tail u).trans (by cases x <;> rfl)
  have val : ∀ i, (shift e i).read v = ports b o j x.tail x [] i := by
    intro i
    fin_cases i
    · exact congrFun hv 0
    · exact congrFun hv 1
    · exact congrFun hv 2
    · exact congrFun hv 3
    · exact congrFun hv 4
    · exact congrFun hv 5
    · exact congrFun hv 6
    · exact congrFun hv 7
    · exact d
    · exact u
    · rfl
  obtain ⟨z,hz,t⟩ := row_step inst e 0 v (pc 1) (shift e) _ rfl val
  have z₈ : z (e 8) = enc x.tail := congrFun hz 8
  have z₉ : z (e 9) = enc x := congrFun hz 9
  have d' : (dropTop (e 8)).read z = enc x.tail.tail :=
    (congrArg List.tail z₈).trans (by cases x.tail <;> rfl)
  obtain ⟨a,ha,r⟩ := row_step inst e 1 z ret _ _ rfl
    (Send.append_port hz true 3 (dropTop (e 8)) (get (e 9)) (s := x.tail.tail) (t := x) d' z₉)
  exact ⟨a,ha,t.cat r⟩

theorem singleton {sp : Fin 2 ↪ Fin q} {sr : Bool → Fin q} {st : Fin 1 ↪ Fin q} {ret : Fin q}
    (sel : (block e pc dest).Installed P) (emit : (Send.block e sp sr).Installed P)
    (go : (nextWeight e st ret).Installed P) (first : dest true = sp 1) (last : sr true = st 0)
    (hv : readAt e v = ports b o j [] [] []) (one : single b.len = true) :
    ∃ y, readAt e y = weightBank b (appendTo true o (pack [true])) j ∧
      Trace P (fun l => l ∈ Set.range pc ∨ l ∈ Set.range sp ∨ l ∈ Set.range st)
        (Away e) ⟨pc 0,v⟩ ⟨ret,y⟩ 5 := by
  obtain ⟨w,hw,t⟩ := select sel hv
  rw [one,first] at t
  rw [one] at hw
  change readAt e w = ports b (appendTo true o [3]) j [true] [true] [] at hw
  obtain ⟨z,hz,u⟩ := Send.emitted emit true hw
  rw [last] at u
  obtain ⟨y,hy,r⟩ := to_weight go hz
  let R := fun l => l ∈ Set.range pc ∨ l ∈ Set.range sp ∨ l ∈ Set.range st
  exact ⟨y,hy,((t.mono (V := R) (K := Away e) (fun _ g => Or.inl g) (fun _ g => g)).cat
    (u.mono (fun _ g => Or.inr (Or.inl g)) (fun _ g => g))).cat
      (r.mono (fun _ g => Or.inr (Or.inr g)) (fun _ g => g))⟩

end Branch

/-- The original stopping proof determines the time, words and exit of
each Series call. This extraction does not need numerical validity or a
separately supplied number of arithmetic iterations. -/
theorem first_inside {α β : Type} {f : α → α} {g : β → β}
    {doneA : α → Bool} {doneB : β → Bool} {src : α} {dst : β}
    (lift : α → β) (move : ∀ s, doneA s = false → g (lift s) = lift (f s))
    (busy : ∀ s, doneB (lift s) = false) (h : First g doneB (lift src) t dst) :
    ∃ u y, u+1 ≤ t ∧ First f doneA src u y ∧
      First g doneB (g (lift y)) (t-(u+1)) dst := by
  have seen (i : ℕ) (h₀ : ∀ j < i, doneA (f^[j] src) = false) :
      g^[i] (lift src) = lift (f^[i] src) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply' g,ih (fun j hj => h₀ j (by omega)),
        move _ (h₀ i (by omega)),Function.iterate_succ_apply']
  have hit : ∃ i, doneA (f^[i] src) = true := by
    by_contra! no
    have last := (congrArg doneB h.1).trans h.2.1
    rw [seen t (fun i _ => by simpa using no i),busy] at last
    contradiction
  let u := Nat.find hit
  have more (i) (hi : i < u) : doneA (f^[i] src) = false :=
    Bool.eq_false_iff.mpr (Nat.find_min hit hi)
  have finish : g^[u+1] (lift src) = g (lift (f^[u] src)) := by
    rw [Function.iterate_succ_apply',seen u more]
  have before (i) (hi : i < u+1) : doneB (g^[i] (lift src)) = false := by
    rw [seen i (fun j hj => more j (by omega)),busy]
  obtain ⟨le,rest⟩ := cut h finish before
  exact ⟨u,_,le,⟨rfl,Nat.find_spec hit,more⟩,rest⟩

theorem unexp {b : Lanes} {o z : Output} {j : Word} {kind : Kind}
    {a : Series.Argument} {s : Series.Call}
    (h : RunsTo p eps K (.exp b o j kind a s) t z) :
    ∃ u w x y, u+1 ≤ t ∧ First (Series.callStep a) Series.callDone s u
      (.execute (Series.exit w x y)) ∧
      RunsTo p eps K (returned b o j kind w x y) (t-(u+1)) z := by
  let lift : Series.Call → CircuitState p eps K := fun r => .go (.exp b o j kind a r)
  have step (r : Series.Call) (h : Series.callDone r = false) :
      Executed.step (lift r) = lift (Series.callStep a r) := by
    cases r with
    | load => rfl
    | execute r =>
      cases r with
      | ends w u => cases u <;> first | rfl | contradiction
      | _ => rfl
  obtain ⟨u,r,le,f,g⟩ := first_inside lift step (doneB := Executed.finished) (fun _ => rfl) h
  have last := f.2.1
  cases r with
  | load => contradiction
  | execute r =>
    cases r with
    | ends w c =>
      cases c with
      | halt x y => exact ⟨u,w,x,y,le,f,g⟩
      | _ => contradiction
    | _ => contradiction

/-! Packing the first thirty control rows without changing any host
row outside that interval. The endpoints and Series can be linked before
this installation because their own ranges lie strictly above it. -/
namespace Mount

open ParallelStore (Short)

def Small {s : ℕ} (B : Block q 4 k s) :=
  ∀ i h j, ((B.row i h).write j).front.length ≤ 1

theorem send_short (e : Main k) (pc : Fin 2 ↪ Fin q) (ret : Bool → Fin q) :
    Small (Send.block e pc ret) := by
  have w (u : Fin 4) (n : Bool) (a d : Edit 4 k) (l : a.front = []) (r : d.front = []) :
      ∀ i, ((Send.output e n u a d) i).front.length ≤ 1 := by
    intro i
    fin_cases i
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · cases n <;> first | exact Nat.zero_le _ | exact le_rfl
    · cases n <;> first | exact Nat.zero_le _ | exact le_rfl
    · exact Nat.zero_le _
    · change a.front.length ≤ 1
      rw [l]; decide
    · change d.front.length ≤ 1
      rw [r]; decide
    · exact Nat.zero_le _
  intro i h j
  simp only [Send.block,Send.action]
  split <;> exact one_slot (w _ _ _ _ rfl rfl) _

theorem unit_short (e : Main k) (b : Bool) :
    ∀ i, ((Branch.unitWord e b) i).front.length ≤ 1 := by
  intro i
  fin_cases i <;> first | exact Nat.zero_le _ | exact le_rfl

theorem select_short (e : Main k) (pc : Fin 2 ↪ Fin q) (ret : Bool → Fin q) :
    Small (Branch.block e pc ret) := by
  intro i h j
  simp only [Branch.block]
  split
  · apply one_slot
    intro z
    fin_cases z <;> exact Nat.zero_le _
  split
  · apply one_slot
    intro z
    fin_cases z <;> first | exact Nat.zero_le _ | exact le_rfl
  · exact one_slot (unit_short _ _) _

theorem node_short (e : Main k) (pc : Fin 2 ↪ Fin q) (ret : Fin q) :
    Small (Branch.openNode e pc ret) := by
  intro i h j
  simp only [Branch.openNode]
  split <;> apply one_slot <;> intro z <;> fin_cases z <;>
    first | exact Nat.zero_le _ | exact le_rfl

theorem close_short (e : Main k) (pc : Fin 1 ↪ Fin q) (ret : Fin q) :
    Small (Close.block e pc ret) := by
  intro i h j
  apply one_slot
  intro z
  fin_cases z <;> exact Nat.zero_le _

variable {H l m u : ℕ}

/-- A property local to a range of program counters. Its proof is
preserved in any future extension that agrees on the same range. -/
def Fits (P : Code q k) (H l u : ℕ) (A : Code q k → Prop) :=
  ∃ T : Code q k, Short T H ∧
    (∀ a : Fin q, a.val < l ∨ u ≤ a.val → T.code a = P.code a) ∧
    ∀ U : Code q k, (∀ a : Fin q, l ≤ a.val → a.val < u → U.code a = T.code a) → A U

theorem fits_height {P : Code q k} (short : Short P H) {m : ℕ} (pos : m ≤ H)
    {n : ℕ} (B : Block q 4 k n) (sm : ∀ i h j, ((B.row i h).write j).front.length ≤ m)
    (atPC : ∀ i, l ≤ (B.pc i).val ∧ (B.pc i).val < u) :
    Fits P H l u B.Installed := by
  refine ⟨B.add P,B.short_add short (fun i h j => (sm i h j).trans pos),?_,?_⟩
  · intro a out
    apply B.outside
    intro i eq
    subst a
    have := atPC i
    omega
  · intro U agree i h
    rw [agree _ (atPC i).1 (atPC i).2]
    exact B.installed P i h

theorem fits {P : Code q k} (short : Short P H) (pos : 1 ≤ H)
    {n : ℕ} (B : Block q 4 k n) (sm : Small B)
    (atPC : ∀ i, l ≤ (B.pc i).val ∧ (B.pc i).val < u) :
    Fits P H l u B.Installed := fits_height short pos B sm atPC

theorem Fits.join {P : Code q k} {A B : Code q k → Prop} (a : Fits P H l m A)
    (b : ∀ T, Short T H → Fits T H m u B) (left : l ≤ m) (right : m ≤ u) :
    Fits P H l u (fun t => A t ∧ B t) := by
  obtain ⟨T,st,ta,ia⟩ := a
  obtain ⟨R,sr,rb,ib⟩ := b T st
  refine ⟨R,sr,fun i z => (rb i (by omega)).trans (ta i (by omega)),?_⟩
  intro U g
  exact ⟨ia U (fun i x y => (g i x (y.trans_le right)).trans (rb i (.inl y))),
    ib U (fun i x y => g i (left.trans x) y)⟩

def slot (cap : 30 ≤ q) (a s : ℕ) (h : a+s ≤ 30) : Fin s ↪ Fin q :=
  ⟨fun i => ⟨a+i.val,by omega⟩,
    fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩

structure Route (q k : ℕ) where
  room : 30 ≤ q
  main : Main k
  src : Front.FourSlots k
  key : Fin q
  weight : Fin q
  stop : Fin q

namespace Route
variable (R : Route q k)

def fp := slot R.room 0 16 (by decide)
def dc := slot R.room 16 6 (by decide)
def sel := slot R.room 22 2 (by decide)
def wt := slot R.room 24 1 (by decide)
def node := slot R.room 25 2 (by decide)
def send := slot R.room 27 2 (by decide)
def clear := slot R.room 29 1 (by decide)
def afterDec (z : Bool) := if z then R.clear 0 else R.sel 0
def afterSelect (z : Bool) := if z then R.send 1 else R.key
def afterWrite (z : Bool) := if z then R.wt 0 else R.dc 3

def front := Front.block R.main R.src R.fp (R.dc 3)
def down := Down.block R.main R.dc R.afterDec
def branch := Branch.block R.main R.sel R.afterSelect
def next := Branch.nextWeight R.main R.wt R.weight
def openNode := Branch.openNode R.main R.node (R.send 1)
def emit := Send.block R.main R.send R.afterWrite
def finish := Close.block R.main R.clear R.stop

def Installed (T : Code q k) :=
  R.front.Installed T ∧ R.down.Installed T ∧ R.branch.Installed T ∧ R.next.Installed T ∧
    R.openNode.Installed T ∧ R.emit.Installed T ∧ R.finish.Installed T

theorem build {P : Code q k} (short : Short P H) (pos : 1 ≤ H) :
    Fits P H 0 30 R.Installed := by
  have f (T : Code q k) (h : Short T H) : Fits T H 0 16 R.front.Installed :=
    fits h pos R.front (Front.small R.main R.src R.fp (R.dc 3))
      (fun i => by change 0 ≤ 0+i.val ∧ 0+i.val < 16; omega)
  have d (T : Code q k) (h : Short T H) : Fits T H 16 22 R.down.Installed :=
    fits h pos R.down (Down.small _ _ _) (fun i => by change 16 ≤ 16+i.val ∧ 16+i.val < 22; omega)
  have s (T : Code q k) (h : Short T H) : Fits T H 22 24 R.branch.Installed :=
    fits h pos R.branch (select_short _ _ _) (fun i => by change 22 ≤ 22+i.val ∧ 22+i.val < 24; omega)
  have w (T : Code q k) (h : Short T H) : Fits T H 24 25 R.next.Installed :=
    fits h pos R.next (fun _ _ j => one_slot (e := R.main) (unit_short R.main true) j)
      (fun i => by change 24 ≤ 24+i.val ∧ 24+i.val < 25; omega)
  have n (T : Code q k) (h : Short T H) : Fits T H 25 27 R.openNode.Installed :=
    fits h pos R.openNode (node_short _ _ _) (fun i => by change 25 ≤ 25+i.val ∧ 25+i.val < 27; omega)
  have u (T : Code q k) (h : Short T H) : Fits T H 27 29 R.emit.Installed :=
    fits h pos R.emit (send_short _ _ _) (fun i => by change 27 ≤ 27+i.val ∧ 27+i.val < 29; omega)
  have c (T : Code q k) (h : Short T H) : Fits T H 29 30 R.finish.Installed :=
    fits h pos R.finish (close_short _ _ _) (fun i => by change 29 ≤ 29+i.val ∧ 29+i.val < 30; omega)
  exact (f P short).join (u := 30) (fun T h =>
    (d T h).join (u := 30) (fun T h =>
      (s T h).join (u := 30) (fun T h =>
        (w T h).join (u := 30) (fun T h =>
          (n T h).join (u := 30) (fun T h =>
            (u T h).join c (by decide) (by decide)) (by decide) (by decide))
          (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (by decide) (by decide)

end Route
end Mount

theorem after_key {b : Lanes} {o z : Output} {j w x y : Word}
    (r : RunsTo p eps K (.key b o j w x y) t z) :
    ∃ u a, u+2 ≤ t ∧ (Endpoint.keyBox p eps K).Runs (.key b o j w x y) u a ∧
      RunsTo p eps K (.exp b o j .node a (Series.call b.node 4)) (t-(u+2)) z :=
  uncall (Endpoint.keyBox p eps K) (.key b o j w x y)
    (g := @Executed.step p eps K) (stop := Executed.finished) (src := .go (.key b o j w x y))
    (.key b o j) (fun a => .go (.exp b o j .node a (Series.call b.node 4)))
    rfl rfl (fun q hq => by simp only [Executed.step,hq,Bool.false_eq_true,if_false])
    (fun q hq => by simp only [Executed.step,hq,if_true]) (fun _ => rfl) r

theorem after_weight {b : Lanes} {o z : Output} {j w x y : Word}
    (r : RunsTo p eps K (.weight b o j w x y) t z) :
    ∃ u v, u+2 ≤ t ∧ (Endpoint.weightBox p eps K).Runs (.weight b o j w x y) u v ∧
      RunsTo p eps K (emit b o j false v v) (t-(u+2)) z :=
  uncall (Endpoint.weightBox p eps K) (.weight b o j w x y)
    (g := @Executed.step p eps K) (stop := Executed.finished) (src := .go (.weight b o j w x y))
    (.weight b o j) (fun v => .go (emit b o j false v v))
    rfl rfl (fun q hq => by simp only [Executed.step,hq,Bool.false_eq_true,if_false])
    (fun q hq => by simp only [Executed.step,hq,if_true]) (fun _ => rfl) r

theorem after_path {x y : Control} {z : Output} (r : RunsTo p eps K x t z)
    (h : Routed.Path p eps K x y n 0) : n ≤ t ∧ RunsTo p eps K y (t-n) z :=
  cut r (Executed.of_path h).1 (Executed.of_path h).2

theorem after_count {b : Lanes} {o z : Output} {x : Word} (hx : 0 < x.length)
    (r : RunsTo p eps K (count b o x) t z) :
    ∃ (j : Word), j.length = x.length ∧
      First Series.adjust Series.adjusted (Series.subtractOne x) (Series.addTime x)
        (.halt (decide (valueLE x = 0)) j) ∧
      Series.addTime x + 1 ≤ t ∧
      RunsTo p eps K (if decide (valueLE x = 0) then .halt o else beginRow p eps K b o j)
        (t-(Series.addTime x + 1)) z := by
  obtain ⟨j,done,len,_⟩ := Series.dec_first x hx
  exact ⟨j,len,done,after_path r (count_pass _ done)⟩

namespace Mount

/-- Lifting a trace to an extended *parallel* table, including non-final
states and the exact time of each write. -/
theorem transport {P U : Code q k} {J : Fin k → Prop} {I : Fin q → Prop}
    {x y : ParallelStore.Tree.State q k} (h : Trace P I J x y t)
    (agree : ∀ l, I l → U.code l = P.code l) : Trace U I J x y t := by
  have same (i : ℕ) (ht : i ≤ t) :
      (ParallelStore.next U)^[i] x = (ParallelStore.next P)^[i] x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega),
        ParallelStore.apply_next,ParallelStore.apply_next,agree _ (h.mid i ht).1]
  refine ⟨(same _ le_rfl).trans h.last,?_,?_⟩
  · intro i hi
    rw [same _ hi.le]
    obtain ⟨a,b⟩ := h.mid i hi
    refine ⟨a,?_⟩
    simpa only [C7R6StackTable.halted,C7R6StackTable.instruction,ParallelStore.Table.control,
      agree _ a] using b
  · intro i hi l hl
    rw [same _ hi]
    exact h.save i hi l hl

namespace Route

variable {P : Code q k} {R : Route q k} (ins : R.Installed P)
include ins

theorem begin_count {a : Bank} (h : Inputs a p (n+1))
    (r : First Executed.advance Executed.stopped (Executed.openPins p eps K a.setup a.c0) t
      (a,.go (.halt (suffixOut p eps K (n+1) 0))))
    {v : Bits k} (src : ∀ i, v (R.src i) = Front.sources a i)
    (safe : ∀ i, Away R.main (R.src i)) :
    let N := n+1
    let b := words p N
    let o := suffixOut p eps K N N
    let d := bitTicks p N + 2 + Series.addTime N.bits
    ∃ (j : Word) (y : Bits k), valueLE j = n ∧ j.length = N.bits.length ∧
      readAt R.main y = ports b o j [] [] [] ∧
      Trace P (fun l => l.val < 22) (Away R.main) ⟨R.fp 0,v⟩ ⟨R.sel 0,y⟩ d ∧ d ≤ t+1 ∧
      RunsTo p eps K (.down b o (.halt false j))
        (t-(bitTicks p N+1+Series.addTime N.bits)) (suffixOut p eps K N 0) := by
  have f (i : Fin 16) : R.fp i ≠ R.afterDec false := by
    intro eq
    have : 0+i.val = 22+0 := congrArg Fin.val eq
    omega
  have g (i : Fin 6) : R.dc i ≠ R.afterDec false := by
    intro eq
    have : 16+i.val = 22+0 := congrArg Fin.val eq
    omega
  obtain ⟨j,y,hj,lj,hy,tr,_,_,le,last⟩ := first_count h r ins.1 ins.2.1 f g src safe
  refine ⟨j,y,hj,lj,hy,tr.mono ?_ (fun _ z => z),le,last⟩
  intro l hl
  rcases hl with ⟨i,rfl⟩|⟨i,rfl⟩
  · change 0+i.val < 22
    omega
  · change 16+i.val < 22
    omega

theorem node_to_weight {b : Lanes} {o : Output} {j w x y : Word} {v : Bits k}
    (hv : readAt R.main v = ports b o j w x y) :
    let a := x.tail.tail
    let out := appendTo true o (pack (digits a.length (valueLE x)))
    ∃ z, readAt R.main z = Branch.weightBank b out j ∧
      Trace P (fun l => l.val < 30) (Away R.main) ⟨R.node 0,v⟩ ⟨R.weight,z⟩
        (2+(a.length+1)+1) := by
  obtain ⟨_,_,_,h₁,h₂,h₃,_⟩ := ins
  obtain ⟨u,hu,s⟩ := Branch.node h₂ hv
  obtain ⟨a,ha,g⟩ := Send.emitted h₃ true hu
  obtain ⟨z,hz,r⟩ := Branch.to_weight h₁ ha
  refine ⟨z,hz,((s.mono (V := fun l => l.val < 30) (K := Away R.main)
    ?_ (fun _ h => h)).cat (g.mono ?_ (fun _ h => h))).cat (r.mono ?_ (fun _ h => h))⟩
  · rintro _ ⟨i,rfl⟩
    change 25+i.val < 30
    omega
  · rintro _ ⟨i,rfl⟩
    change 27+i.val < 30
    omega
  · rintro _ ⟨i,rfl⟩
    change 24+i.val < 30
    omega

end Route
end Mount

namespace Driver

open ParallelStore.Tree (Bits Code Trace)

/-- The three inputs and four continuations of the caller.
The node argument, unlike the two constant ones, has a sign. -/
structure Links (q k : ℕ) where
  low : Mount.Route q k
  node : Bool → Fin q
  keyBox : Fin q
  weightBox : Fin q

def Inside (D : Links q k) (i : Fin q) := i.val < D.low.stop.val

def Outside (i : Fin k) : Prop := i.val < 4 ∨ 89 ≤ i.val
def Clean (v : Bits k) := ∀ i : Fin k, 15 ≤ i.val → i.val < 89 → v i = []

variable {P : Code q k} {D : Links q k} {v : Bits k} {b : Lanes}
  {o z : Output} {j x : Word}

/-- The Handoff at a subroutine boundary contains actual stack words.
The only untouched ports required on each internal step are the
original frames and the caller area. -/
def Reaches (P : Code q k) (D : Links q k) (i : Fin q) (v : Bits k) (l : Fin q)
    (target : Bits 11) (budget : ℕ) :=
  ∃ (d : ℕ) (y : Bits k), 0 < d ∧ d ≤ budget ∧
    readAt D.low.main y = target ∧ Clean y ∧
    Trace P (Inside D) Outside ⟨i,v⟩ ⟨l,y⟩ d

def KeyTransfer (P : Code q k) (D : Links q k) (p : ℕ) (eps K : ℚ) :=
  ∀ {b : Lanes} {o : Output} {j w x y : Word} {v : Bits k} {t : ℕ} {a : Series.Argument},
    readAt D.low.main v = ports b o j w x y → Clean v → 0 < valueLE b.grid →
    (Endpoint.keyBox p eps K).Runs (.key b o j w x y) t a →
    Reaches P D D.keyBox v (D.node a.neg) (Receive.startNode b o j a) (35*(t+2))

def WeightTransfer (P : Code q k) (D : Links q k) (p : ℕ) (eps K : ℚ) :=
  ∀ {b : Lanes} {o : Output} {j w x y : Word} {v : Bits k} {t : ℕ} {a : Word},
    readAt D.low.main v = ports b o j w x y → Clean v →
    (Endpoint.weightBox p eps K).Runs (.weight b o j w x y) t a →
    Reaches P D D.weightBox v (D.low.send 0) (ports b (appendTo false o [3]) j a a []) (35*(t+2))

def ExpTransfer (P : Code q k) (D : Links q k) (input output : Fin q)
    (u : Bits 11) (b : Lanes) (o : Output) (j : Word) (a : Series.Argument) (r : Word)
    (off : ℕ) :=
  ∀ {v : Bits k} {t : ℕ} {w x y : Word}, readAt D.low.main v = u → Clean v →
    First (Series.callStep a) Series.callDone (Series.call r off) t
      (.execute (Series.exit w x y)) →
    Reaches P D input v output (ports b o j w x y) (16*(t+1))

/-- The remaining Series dependency is only the finite subroutine
on its own three words, not a trajectory of the outer driver. -/
def SeriesTransfers (P : Code q k) (D : Links q k) (p : ℕ) (eps K : ℚ) :=
  ∀ (b : Lanes) (o : Output) (j : Word),
    ExpTransfer P D D.low.key D.keyBox (Receive.startNode b o j Series.one)
      b o j Series.one b.node (offset p eps K) ∧
    (∀ a : Series.Argument, ExpTransfer P D (D.node a.neg) (D.low.node 0)
      (Receive.startNode b o j a) b o j a b.node 4) ∧
    ExpTransfer P D D.low.weight D.weightBox (Branch.weightBank b o j)
      b o j Series.one b.weight 0

theorem low {space : 89 ≤ k} (e : D.low.main = Receive.mainSlots space)
    (high : 30 ≤ D.low.stop.val) {f : Fin q → Prop} {i l : Fin q} {y : Bits k}
    (sub : ∀ r, f r → r.val < 30)
    (tr : Trace P f (Away D.low.main) ⟨i,v⟩ ⟨l,y⟩ t) (c : Clean v) :
    Clean y ∧ Trace P (Inside D) Outside ⟨i,v⟩ ⟨l,y⟩ t := by
  constructor
  · intro j lo hi
    refine (tr.keeps j ?_).trans (c j lo hi)
    rw [e]
    intro u eq
    have z : 4+u.val = j.val := congrArg Fin.val eq
    omega
  · apply tr.mono
    · exact fun r h => lt_of_lt_of_le (sub _ h) high
    intro j hj
    rw [e]
    exact (Receive.outer space j hj).2

theorem prepend {i m l : Fin q} {w : Bits k} {a : Bits 11} {s cost : ℕ}
    (tr : Trace P (Inside D) Outside ⟨i,v⟩ ⟨m,w⟩ t)
    (r : Reaches P D m w l a s) (le : t+s ≤ cost) : Reaches P D i v l a cost := by
  obtain ⟨d,y,pos,u,hy,c,temp⟩ := r
  exact ⟨t+d,y,by omega,by omega,hy,c,tr.cat temp⟩

open ParallelStore.Tree (Library Site)

variable {H Q base : ℕ} {space : 89 ≤ k}
  {L : Library (Receive.fixedSite space).pair.room 32 H Q}
  {M : Library (Receive.fixedSite space).endpoint.room 32 H Q}
  {host : Code q k}

theorem restored {y : Bits k} {i l : Fin q} {f : Fin q → Prop}
    (tr : Trace P f (Receive.protect (Receive.fixedSite space) (Receive.mainSlots space))
      ⟨i,v⟩ ⟨l,y⟩ t)
    (clear : ∀ r, ¬ (Receive.fixedSite space).keep r → y r = [])
    (c : Clean v) : Clean y := by
  intro j lo hi
  by_cases keep : (Receive.fixedSite space).keep j
  · refine (tr.keeps _ ⟨keep,?_⟩).trans (c _ lo hi)
    intro u eq
    have z : 4+u.val = j.val := congrArg Fin.val eq
    omega
  · exact clear _ keep

/-- Both local endpoint obligations are consequences of one installation.
The outside host may change on the lower rows, including the Series code. -/
theorem endpoints (T : Receive.Layout (S := Receive.fixedSite space) L M host p eps K base)
    (hp : 0 < p) (he : 0 < eps)
    (main : D.low.main = Receive.mainSlots space)
    (left : D.keyBox = T.a (Site.keyProgram L M q p eps K).start)
    (right : D.weightBox = T.b (Site.weightProgram L M q p eps K).start)
    (last : T.right.val < D.low.stop.val)
    (same : ∀ i : Fin q, base ≤ i.val → P.code i =
      (Receive.installRows T (Receive.fixedSite space) (Receive.mainSlots space)
        D.node (D.low.send 0)).code i) :
    KeyTransfer P D p eps K ∧ WeightTransfer P D p eps K := by
  have zone (l : Fin q) (h : Receive.phase T l) : base ≤ l.val ∧ Inside D l := by
    rw [T.endB] at last
    unfold Inside
    rcases h with ⟨i,rfl⟩ | ⟨i,rfl⟩ | rfl | rfl
    · rw [T.rangeA]; omega
    · rw [T.rangeB]; omega
    · rw [T.endA]; omega
    · rw [T.endB]; omega
  constructor
  · intro b o j w x y v t a hv c hg run
    rw [main] at hv
    obtain ⟨d,z,pos,cost,hz,cl,tr⟩ :=
      Receive.key (Receive.wired space) T hp he D.node (D.low.send 0) hv hg run
    have tr' := Mount.transport tr (U := P) (fun i h => same i (zone _ h).1)
    refine ⟨d,z,pos,cost,by rw [main]; exact hz,restored tr' cl c,?_⟩
    rw [left]
    exact tr'.mono (fun _ h => (zone _ h).2) (Receive.outer space)
  · intro b o j w x y v t a hv c run
    rw [main] at hv
    obtain ⟨d,z,pos,cost,hz,cl,tr⟩ :=
      Receive.weight (Receive.wired space) T D.node (D.low.send 0) hv run
    have tr' := Mount.transport tr (U := P) (fun i h => same i (zone _ h).1)
    refine ⟨d,z,pos,cost,by rw [main]; exact hz,restored tr' cl c,?_⟩
    rw [right]
    exact tr'.mono (fun _ h => (zone _ h).2) (Receive.outer space)

section

variable (main : D.low.main = Receive.mainSlots space) (high : 30 ≤ D.low.stop.val)
  (ins : D.low.Installed P) (sk : KeyTransfer P D p eps K)
  (sw : WeightTransfer P D p eps K) (se : SeriesTransfers P D p eps K)

def Remaining (P : Code q k) (D : Links q k) (p : ℕ) (eps K : ℚ)
    (b : Lanes) (o : Output) (v : Bits k) (i : Fin q) (j : Word) (t : ℕ) :=
  ∃ r a y, r < t ∧ RunsTo p eps K (count b a j) r o ∧ Clean y ∧
    readAt D.low.main y = ports b a j [] [] [] ∧
    ∃ d, 0 < d ∧ d ≤ 35*(t-r) ∧
      Trace P (Inside D) Outside ⟨i,v⟩ ⟨D.low.dc 3,y⟩ d

include main high ins sw se in
theorem weight_round
    (h : RunsTo p eps K (.exp b o j .weight Series.one (Series.call b.weight 0)) t z)
    (hv : readAt D.low.main v = Branch.weightBank b o j) (c : Clean v) :
    Remaining P D p eps K b z v D.low.weight j t := by
  obtain ⟨u,w,x,y,hu,first,t₁⟩ := unexp h
  obtain ⟨d₁,a,pos₁,cap₁,ha,ca,tr₁⟩ := (se b o j).2.2 hv c first
  obtain ⟨r,s,hr,run,t₂⟩ := after_weight (b := b) (o := o) (j := j)
    (w := w) (x := x) (y := y) t₁
  obtain ⟨d₂,l,pos₂,cap₂,hl,cl,tr₂⟩ := sw ha ca run
  have transfer := after_path t₂ (emit_pass b o j false s s)
  obtain ⟨a',ha',tr⟩ := Send.emitted ins.2.2.2.2.2.1 false hl
  obtain ⟨ca',tr₃⟩ := low main high (by
    rintro _ ⟨i,rfl⟩
    change 27+i.val < 30
    omega) tr cl
  let rem := t-(u+1)-(r+2)-(s.length+1)
  let updated := appendTo false o (pack (digits s.length (valueLE s)))
  have le := transfer.1
  refine ⟨rem,updated,a',?_,transfer.2,ca',ha',d₁+d₂+(s.length+1),?_,?_,(tr₁.cat tr₂).cat tr₃⟩
  · unfold rem
    omega
  · omega
  · unfold rem
    omega

include main high ins sk se in
theorem ordinary_node
    (h : RunsTo p eps K (.exp b o j .key Series.one
      (Series.call b.node (offset p eps K))) t z)
    (hv : readAt D.low.main v = Receive.startNode b o j Series.one)
    (c : Clean v) (pos : 0 < valueLE b.grid) :
    ∃ r a y, r < t ∧
      RunsTo p eps K (.exp b a j .weight Series.one (Series.call b.weight 0)) r z ∧
      Clean y ∧ readAt D.low.main y = Branch.weightBank b a j ∧
      ∃ d, 0 < d ∧ d ≤ 35*(t-r) ∧
        Trace P (Inside D) Outside ⟨D.low.key,v⟩ ⟨D.low.weight,y⟩ d := by
  obtain ⟨u,w,x,y,hu,first,t₁⟩ := unexp h
  obtain ⟨d₁,a,pos₁,cap₁,ha,ca,tr₁⟩ := (se b o j).1 hv c first
  obtain ⟨r,arg,hr,run,t₂⟩ := after_key (b := b) (o := o) (j := j)
    (w := w) (x := x) (y := y) t₁
  obtain ⟨d₂,l,pos₂,cap₂,hl,cl,tr₂⟩ := sk ha ca pos run
  obtain ⟨s,f,g,k,hs,second,t₃⟩ := unexp t₂
  obtain ⟨d₃,l',pos₃,cap₃,hl',cl',tr₃⟩ := (se b o j).2.1 arg hl cl second
  have transfer := after_path t₃ (emit_pass b o j true g.tail.tail g)
  obtain ⟨a',ha',tr⟩ := Mount.Route.node_to_weight ins hl'
  obtain ⟨ca',tr₄⟩ := low main high (fun _ h => h) tr cl'
  let rem := t-(u+1)-(r+2)-(s+1)-(g.tail.tail.length+1)
  let updated := appendTo true o (pack (digits g.tail.tail.length (valueLE g)))
  have le := transfer.1
  refine ⟨rem,updated,a',?_,transfer.2,ca',ha',
    d₁+d₂+d₃+(2+(g.tail.tail.length+1)+1),?_,?_,((tr₁.cat tr₂).cat tr₃).cat tr₄⟩
  · unfold rem
    omega
  · omega
  · unfold rem
    omega

/- The two selector instructions are charged to the transition out
of the final decrement state. A singleton takes the weight call too. -/
include main high ins sk sw se in
theorem node_round (h : RunsTo p eps K (beginRow p eps K b o j) t z)
    (hv : readAt D.low.main v = ports b o j [] [] []) (c : Clean v)
    (pos : 0 < valueLE b.grid) :
    Remaining P D p eps K b z v (D.low.sel 0) j (t+1) := by
  unfold beginRow at h
  by_cases one : single b.len = true
  · rw [if_pos one] at h
    obtain ⟨le,tail⟩ := after_path h (emit_pass b o j true [true] [true])
    change 2 ≤ t at le
    obtain ⟨a,ha,tr⟩ := Branch.singleton ins.2.2.1 ins.2.2.2.2.2.1 ins.2.2.2.1 rfl rfl hv one
    obtain ⟨ca,tr'⟩ := low main high (by
      rintro _ (⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩)
      · change 22+i.val < 30
        omega
      · change 27+i.val < 30
        omega
      · change 24+i.val < 30
        omega) tr c
    change RunsTo p eps K (.exp b (appendTo true o (pack [true])) j .weight
      Series.one (Series.call b.weight 0)) (t-2) z at tail
    obtain ⟨r,u,y,hr,run,cy,hy,d,hd,cap,res⟩ :=
      weight_round main high ins sw se tail ha ca
    exact ⟨r,u,y,by omega,run,cy,hy,5+d,by omega,by omega,tr'.cat res⟩
  · rw [if_neg one] at h
    obtain ⟨a,ha,tr⟩ := Branch.select ins.2.2.1 hv
    rw [Bool.eq_false_iff.mpr one] at ha tr
    obtain ⟨ca,tr'⟩ := low main high (by
      rintro _ ⟨i,rfl⟩
      change 22+i.val < 30
      omega) tr c
    obtain ⟨s,out,w,hs,tail,cw,hw,d₁,hd₁,cap₁,res₁⟩ :=
      ordinary_node main high ins sk se h ha ca pos
    obtain ⟨r,u,y,hr,run,cy,hy,d₂,hd₂,cap₂,res₂⟩ :=
      weight_round main high ins sw se tail hw cw
    exact ⟨r,u,y,by omega,run,cy,hy,2+d₁+d₂,by omega,by omega,(tr'.cat res₁).cat res₂⟩

include main high ins in
theorem zero_round (h : RunsTo p eps K (count b o x) t z)
    (hv : readAt D.low.main v = ports b o x [] [] []) (c : Clean v)
    (hx : 0 < x.length) (zero : valueLE x = 0) :
    Reaches P D (D.low.dc 3) v D.low.stop (Close.onlyOutput z) (35*t) := by
  obtain ⟨j,_,_,le,rest⟩ := after_count hx h
  rw [if_pos (decide_eq_true zero)] at rest
  have endNow : RunsTo p eps K (.halt o) 0 o := ⟨rfl,rfl,by simp⟩
  have eq := (unique_stop rest endNow).2
  cases eq
  have dc (i : Fin 6) : (D.low.dc i).val < 30 := by change 16+i.val < 30; omega
  have cc (i : Fin 1) : (D.low.clear i).val < 30 := by change 29+i.val < 30; omega
  obtain ⟨y,hy,tr,_⟩ := Close.zero_exit ins.2.1 ins.2.2.2.2.2.2 rfl
    (fun i => ne_of_lt (show D.low.dc i < D.low.stop from Nat.lt_of_lt_of_le (dc i) high))
    (fun i => ne_of_lt (show D.low.clear i < D.low.stop from Nat.lt_of_lt_of_le (cc i) high))
    hx zero hv
  obtain ⟨cy,tr'⟩ := low main high (by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact dc i
    · exact cc i) tr c
  exact ⟨_,y,Nat.succ_pos _,by omega,hy,cy,tr'⟩

/- Induction on the remaining interpreter time. Every positive row
returns to the same countdown instruction on the same stack bank. -/
include main high ins sk sw se in
theorem countdown (h : RunsTo p eps K (count b o x) t z)
    (hv : readAt D.low.main v = ports b o x [] [] []) (c : Clean v)
    (hx : 0 < x.length) (pos : 0 < valueLE b.grid) :
    Reaches P D (D.low.dc 3) v D.low.stop (Close.onlyOutput z) (35*t) := by
  induction t using Nat.strong_induction_on generalizing o x v with
  | h t ih =>
    by_cases zero : valueLE x = 0
    · exact zero_round main high ins h hv c hx zero
    obtain ⟨j,lj,first,le,rest⟩ := after_count hx h
    rw [if_neg (by simp [zero])] at rest
    rw [decide_eq_false zero] at first
    obtain ⟨a,ha,tr⟩ := Down.trace (b := b) (o := o) ins.2.1 first ⟨rfl,rfl⟩ hv
    obtain ⟨ca,tr'⟩ := low main high (by
      rintro _ ⟨i,rfl⟩
      change 16+i.val < 30
      omega) tr c
    obtain ⟨r,u,y,hr,run,cy,hy,d,_,cap,res⟩ :=
      node_round main high ins sk sw se rest ha ca pos
    have next := ih r (by omega) run hy cy (by omega)
    exact prepend (tr'.cat res) next (by omega)

def pcs (stop : Fin q) : Fin stop.val ↪ Fin q :=
  ⟨fun i => ⟨i.val,i.isLt.trans stop.isLt⟩,fun _ _ h => Fin.ext (congrArg (@Fin.val q) h)⟩

def Done (P : Code q k) (D : Links q k) (v : Bits k) (o : Output) (n : ℕ) :=
  let start : ParallelStore.Tree.State q k := ⟨D.low.fp 0,v⟩
  ∃ (d : ℕ) (y : Bits k), 0 < d ∧ d ≤ 35*(1+n) ∧
    readAt D.low.main y = Close.onlyOutput o ∧ Clean y ∧
    (∀ i, Outside i → y i = v i) ∧
    Trace P (Inside D) Outside start ⟨D.low.stop,y⟩ d ∧
    Groups.run (ParallelStore.steps P d) (C7R6StackTable.pack start 0) =
      C7R6StackTable.pack ⟨D.low.stop,y⟩ 0 ∧
    ParallelStore.Tree.During P (pcs D.low.stop) D.low.stop Outside start d ∧
    ∀ j < d, ((ParallelStore.next P)^[j] start).pc ≠ D.low.stop

/- Only the exact first run of the original interpreter is consumed.
The extra instruction here is the physical read of the four sources. -/
include main high ins sk sw se in
theorem finish {a : Bank} (h : Inputs a p (n+1))
    (run : First Executed.advance Executed.stopped (Executed.openPins p eps K a.setup a.c0) t
      (a,.go (.halt (suffixOut p eps K (n+1) 0))))
    (src : ∀ i, v (D.low.src i) = Front.sources a i) (c : Clean v) :
    Done P D v (suffixOut p eps K (n+1) 0) t := by
  obtain ⟨le,path⟩ := after_path (underlying run) (start_pass h)
  obtain ⟨w,hw,tr⟩ := Front.first_row ins.1 h src eps K
  obtain ⟨cw,tr'⟩ := low main high (by
    rintro _ ⟨i,rfl⟩
    change 0+i.val < 30
    omega) tr c
  have pos : 0 < (n+1).bits.length := by
    by_contra! hn
    have hv := (bits_spec (n+1)).1
    rw [List.length_eq_zero_iff.mp (by omega : (n+1).bits.length = 0),valueLE] at hv
    omega
  have post := countdown main high ins sk sw se path hw cw pos (grid_pos p (n+1))
  obtain ⟨d,y,hd,cap,hy,cy,r⟩ := prepend (cost := 35*(1+t)) tr' post (by omega)
  have sep (i : Fin D.low.stop.val) : pcs D.low.stop i ≠ D.low.stop :=
    fun e => i.isLt.ne (congrArg Fin.val e)
  exact ⟨d,y,hd,cap,hy,cy,r.keeps,r,
    ParallelStore.Tree.actual sep (r.mono (fun i hi => ⟨⟨i.val,hi⟩,rfl⟩) (fun _ a => a))⟩

def Verified (P : Code q k) (D : Links q k) (p : ℕ) (eps K : ℚ) :=
  ∀ {n : ℕ} {a : Bank} {v : Bits k}, Inputs a p (n+1) →
    (∀ i, v (D.low.src i) = Front.sources a i) → Clean v →
    let N := n+1
    ∃ ts : List ℕ, ts.length = N ∧
      (∀ t ∈ ts, t ≤ Executed.perRate p eps K * (N+2)^4 * Nat.clog 2 (N+2)) ∧
      First Executed.advance Executed.stopped (Executed.openPins p eps K a.setup a.c0)
        ts.sum (a,.go (.halt (suffixOut p eps K N 0))) ∧
      Done P D v (suffixOut p eps K N 0) ts.sum

include main high ins sk sw se in
theorem verified (L : BosRead.Layout p) (he : 0 < eps)
    (gain : BosBounds.GainBudget eps K) : Verified P D p eps K := by
  intro n a v h src c
  obtain ⟨ts,ln,cap,run,_⟩ := Executed.run_spec L he gain h
  exact ⟨ts,ln,cap,run,finish main high ins sk sw se h run src c⟩

end

open ParallelStore (Short)
open ParallelStore.Tree

/-- Install the endpoint returns, the Series portion below them, then
the thirty driver rows. Each interval preserves the previously occupied
ones, in both the execution and the literal-length estimates. -/
theorem assemble (T : Receive.Layout (S := Receive.fixedSite space) L M host p eps K base)
    (geom : BosRead.Layout p) (hp : 0 < p) (he : 0 < eps) (gain : BosBounds.GainBudget eps K)
    (main : D.low.main = Receive.mainSlots space)
    (left : D.keyBox = T.a (Site.keyProgram L M q p eps K).start)
    (right : D.weightBox = T.b (Site.weightProgram L M q p eps K).start)
    (lowPC : 64 ≤ base) (last : T.right.val < D.low.stop.val) (hH : 1 ≤ H)
    (series : ∀ U : Code q k, Short U H →
      Mount.Fits U H 64 base (fun W => SeriesTransfers W D p eps K)) :
    ∃ W : Code q k, Short W H ∧
      (∀ i : Fin q, D.low.stop.val ≤ i.val → W.code i = host.code i) ∧
      Verified W D p eps K := by
  let B := Receive.installRows T (Receive.fixedSite space) (Receive.mainSlots space)
      D.node (D.low.send 0)
  obtain ⟨shortB,unmodified,bounds⟩ :=
    Receive.extend T (Receive.fixedSite space) (Receive.mainSlots space)
      D.node (D.low.send 0) hH
  have lastPC : base ≤ T.right.val := by rw [T.endB]; omega
  have high : 30 ≤ D.low.stop.val := by omega
  obtain ⟨C,shortC,sameC,calls⟩ := series B shortB
  obtain ⟨W,shortW,sameW,rows⟩ := D.low.build shortC hH
  have same (i : Fin q) (gt : base ≤ i.val) : W.code i = B.code i :=
    (sameW i (.inr (by omega))).trans (sameC i (.inr gt))
  obtain ⟨key,weight⟩ := endpoints T hp he main left right last same
  have installed := rows W (fun _ _ _ => rfl)
  have exps := calls W (fun i g _ => sameW i (.inr (by omega)))
  refine ⟨W,shortW,?_,verified main high installed key weight exps geom he gain⟩
  intro i gt
  refine (same i (by omega)).trans (unmodified i ?_)
  intro inside
  have bound := (bounds i inside).2
  rw [← T.endB] at bound
  exact (not_lt.mpr gt) (bound.trans_lt last)

def sources (space : 89 ≤ k) : Front.FourSlots k :=
  fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_trans (by decide : 4 ≤ 89) space)⟩

def wire (room : 30 ≤ q) (space : 89 ≤ k) (stop : Fin q)
    (pc : Fin 3 → Bool → Fin q) (key weight : Fin q) : Links q k :=
  ⟨⟨room,Receive.mainSlots space,sources space,pc 0 false,pc 2 false,stop⟩,pc 1,key,weight⟩

theorem label_bound {a b d endPC : ℕ} (ca : a ≤ 62*(d+5)+16)
    (cb : b ≤ 42*(d+5)+15) (room : base+(104*(d+5)+33) ≤ endPC) :
    base+a+1+b < endPC := by omega

namespace Serial

open SeriesPart (Ret Port)
variable {s₀ : 60 ≤ k} {s₁ : SeriesPart.Layout.limit ≤ q} {ret : Ret → Fin q}
local notation "site₀" => SeriesPart.Layout.site s₀ s₁ ret

theorem away {i : Fin k} (l : i.val < 12 ∨ 60 ≤ i.val) :
    (site₀).away i :=
  SeriesPart.Layout.away _ _ _ _ (l.imp id Or.inr)

theorem cleaned {y : Bits k} (c : Clean v)
    (saved : ∀ i, (site₀).away i → y i = v i)
    (empty : ∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → y ((site₀).slot j) = []) :
    Clean y := by
  intro i lo hi
  by_cases used : ∃ j, (site₀).slot j = i
  · obtain ⟨j,rfl⟩ := used
    apply empty j
    · rintro rfl
      exact (by decide : ¬ 15 ≤ 12) lo
    · rintro rfl
      exact (by decide : ¬ 15 ≤ 13) lo
    · rintro rfl
      exact (by decide : ¬ 15 ≤ 14) lo
  exact (saved i (not_exists.mp used)).trans (c i lo hi)

def input (b : Lanes) (o : Output) (j : Word) (a : Series.Argument) (r : Word) : Bits 11 :=
  vector (enc b.len) (enc b.node) (enc b.weight) (enc b.grid)
    o.scaleStack o.nodeStack o.weightStack (enc j)
    (enc a.m) (SeriesPart.unary a.shifts) (enc r)

theorem recovered {a : Series.Argument} {r w x y : Word} {z : Bits k}
    (hv : readAt (Receive.mainSlots space) v = input b o j a r)
    (saved : ∀ i, (site₀).away i → z i = v i)
    (hw : z ((site₀).slot 9) = enc w) (hx : z ((site₀).slot 10) = enc x)
    (hy : z ((site₀).slot 11) = enc y) :
    readAt (Receive.mainSlots space) z = ports b o j w x y := by
  have left (i : Fin 11) (h : i.val < 8) :
      z (Receive.mainSlots space i) = input b o j a r i :=
    (saved _ (away (.inl (by change 4+i.val < 12; omega)))).trans (congrFun hv i)
  funext i
  fin_cases i
  · exact left 0 (by decide)
  · exact left 1 (by decide)
  · exact left 2 (by decide)
  · exact left 3 (by decide)
  · exact left 4 (by decide)
  · exact left 5 (by decide)
  · exact left 6 (by decide)
  · exact left 7 (by decide)
  · exact hw
  · exact hx
  · exact hy

theorem transfer (main : D.low.main = Receive.mainSlots space)
    (room : SeriesPart.Layout.limit ≤ D.low.stop.val)
    (off : ℕ) (inst : ((site₀).block off).Installed P) (sep : (site₀).exits)
    (i : Ret) (b : Lanes) (o : Output) (j : Word) (a : Series.Argument) (r : Word) :
    ExpTransfer P D ((site₀).entry i a.neg) (ret i) (input b o j a r)
      b o j a r (SeriesPart.initialOffset off i) := by
  intro v t w x y hv c run
  rw [main] at hv
  obtain ⟨u,z,hu,_,cap,hw,hx,hy,empty,tr,_⟩ := (site₀).execute off inst sep i a r v
    (congrFun hv 8) (congrFun hv 9) (congrFun hv 10) run
  refine ⟨u,z,hu,cap,?_,cleaned c tr.keeps empty,tr.mono ?_ ?_⟩
  · rw [main]
    exact recovered hv tr.keeps hw hx hy
  · rintro _ ⟨l,rfl⟩
    exact ((SeriesPart.Layout.limits s₀ s₁ ret l).2).trans_le room
  intro j h
  unfold Outside at h
  exact away (by omega)

theorem fit (main : D.low.main = Receive.mainSlots space)
    (room : SeriesPart.Layout.limit ≤ D.low.stop.val)
    (sep : (site₀).exits)
    (key : D.low.key = (site₀).entry 0 false)
    (node : D.node = (site₀).entry 1)
    (weight : D.low.weight = (site₀).entry 2 false)
    (f₀ : D.keyBox = ret 0) (f₁ : D.low.node 0 = ret 1) (f₂ : D.weightBox = ret 2)
    (size : max 5 (offset p eps K) ≤ H) (short : Short P H) :
    Mount.Fits P H 64 SeriesPart.Layout.limit (fun W => SeriesTransfers W D p eps K) := by
  let off := offset p eps K
  have includeBlock : Mount.Fits P H 64 SeriesPart.Layout.limit ((site₀).block off).Installed :=
    Mount.fits_height short size ((site₀).block off) ((site₀).bound off)
      (SeriesPart.Layout.limits s₀ s₁ ret)
  obtain ⟨T,hT,out,rows⟩ := includeBlock
  refine ⟨T,hT,out,?_⟩
  intro W same b o j
  have inst := rows W same
  rw [key,node,weight,f₀,f₁,f₂]
  exact ⟨transfer main room off inst sep 0 b o j Series.one b.node,
    fun a => transfer main room off inst sep 1 b o j a b.node,
    transfer main room off inst sep 2 b o j Series.one b.weight⟩

def exitsAt (room : 30 ≤ q) (key weight : Fin q) (i : Ret) : Fin q :=
  if i = 0 then key else if i = 1 then ⟨25,Nat.lt_of_lt_of_le (by decide : 25 < 30) room⟩ else weight

theorem exits_ok {room : 30 ≤ q} {key weight : Fin q}
    (u : SeriesPart.Layout.limit ≤ key.val) (v : SeriesPart.Layout.limit ≤ weight.val)
    (i : Ret) :
    (exitsAt room key weight i).val < 64 ∨
      SeriesPart.Layout.limit ≤ (exitsAt room key weight i).val := by
  fin_cases i
  · exact .inr u
  · exact .inl (show 25 < 64 from by decide)
  · exact .inr v

theorem linked {stop : Fin q} (room : 30 ≤ q)
    (last : SeriesPart.Layout.limit ≤ stop.val)
    {key weight : Fin q} (u : SeriesPart.Layout.limit ≤ key.val)
    (v : SeriesPart.Layout.limit ≤ weight.val)
    (size : max 5 (offset p eps K) ≤ H) (short : Short P H) :
    let a := SeriesPart.Layout.site (k := k) (Nat.le_trans (by decide : 60 ≤ 89) space)
      (last.trans stop.isLt.le) (exitsAt room key weight)
    Mount.Fits P H 64 SeriesPart.Layout.limit
      (fun W => SeriesTransfers W (wire room space stop a.entry key weight) p eps K) := by
  let next := exitsAt room key weight
  let a := SeriesPart.Layout.site (show 60 ≤ k from le_trans (by decide : 60 ≤ 89) space)
    (last.trans stop.isLt.le) next
  have sep : a.exits := SeriesPart.Layout.exits _ _ next (exits_ok u v)
  exact fit (D := wire room space stop a.entry key weight) (space := space)
    rfl last sep rfl rfl rfl rfl rfl rfl size short

end Serial

def Returned (W : Code q k) (space : 89 ≤ k) (stop : Fin q) (p : ℕ) (eps K : ℚ) :=
  ∃ D : Links q k, D.low.stop = stop ∧ (D.low.fp 0).val = 0 ∧
    D.low.main = Receive.mainSlots space ∧ D.low.src = sources space ∧
    Verified W D p eps K

theorem base_below (a b c : ℕ) : a ≤ a+b+1+c := by omega

theorem lower_right {C E : Piece q k} (T : Piece.Together C E host H base) :
    base ≤ T.right.val := by rw [T.endB]; exact base_below _ _ _

theorem lower_key {C E : Piece q k} (T : Piece.Together C E host H base) (i : Fin C.count) :
    base ≤ (T.a i).val := by rw [T.rangeA]; exact Nat.le_add_right _ _

theorem lower_weight {C E : Piece q k} (T : Piece.Together C E host H base) (i : Fin E.count) :
    base ≤ (T.b i).val := by rw [T.rangeB]; exact base_below _ _ _

theorem combine (geom : BosRead.Layout p) (hp : 0 < p) (he : 0 < eps)
    (gain : BosBounds.GainBudget eps K) (stop : Fin q)
    (T : Receive.Layout (S := Receive.fixedSite space) L M host p eps K SeriesPart.Layout.limit)
    (last : T.right.val < stop.val) (size : max 5 (offset p eps K) ≤ H) :
    ∃ W : Code q k, Short W H ∧
      (∀ i : Fin q, stop.val ≤ i.val → W.code i = host.code i) ∧
      Returned W space stop p eps K := by
  let key := T.a (Site.keyProgram L M q p eps K).start
  let weight := T.b (Site.weightProgram L M q p eps K).start
  have h₀ : 64 ≤ SeriesPart.Layout.limit :=
    (Nat.le_add_right _ _).trans SeriesPart.Layout.room
  have h₁ : SeriesPart.Layout.limit ≤ stop.val :=
    (lower_right T).trans last.le
  have room : 30 ≤ q :=
    (by decide : 30 ≤ 64).trans (h₀.trans (h₁.trans stop.isLt.le))
  have a : SeriesPart.Layout.limit ≤ key.val := lower_key T _
  have b : SeriesPart.Layout.limit ≤ weight.val := lower_weight T _
  let s := SeriesPart.Layout.site (Nat.le_trans (by decide : 60 ≤ 89) space)
    (h₁.trans stop.isLt.le) (Serial.exitsAt room key weight)
  let E := wire room space stop s.entry key weight
  have hH : 1 ≤ H := (by decide : 1 ≤ 5).trans ((le_max_left _ _).trans size)
  obtain ⟨W,ok,kept,work⟩ := assemble (D := E) T geom hp he gain rfl rfl rfl h₀ last hH
    (fun _ sh => Serial.linked (space := space) room h₁ a b size sh)
  exact ⟨W,ok,kept,E,rfl,rfl,rfl,rfl,work⟩

theorem size_bound (hp : 0 < p) (he : 0 < eps) (hk : 0 < K) :
    max 5 (offset p eps K) ≤ Physical.literalBound p eps K := by
  have h := ExecutedPrice.offset_le he hk hp
  unfold Physical.literalBound ExecutedPrice.sizeLimit
  omega

theorem end_bound {C E : Piece q k} (T : Piece.Together C E host H base)
    {d : ℕ} (a : C.count ≤ 62*(d+5)+16) (b : E.count ≤ 42*(d+5)+15)
    {stop : Fin q} (room : base+(104*(d+5)+33) ≤ stop.val) :
    T.right.val < stop.val := by
  rw [T.endB]
  exact label_bound a b room

theorem join_counts (u v : ℕ) : u + (104*(v+5)+31) + 2 = u + (104*(v+5)+33) := by omega

/-- All three Series entries and both tree entries are linked in a
single host, before quantifying over the input bank and its length. -/
theorem install (geom : BosRead.Layout p) (he : 0 < eps) (gain : BosBounds.GainBudget eps K)
    (space : 89 ≤ k) (stop : Fin q) (room : SeriesPart.Layout.limit + (104*(Physical.Q+5)+31) + 2 ≤ stop.val)
    (short : Short host H) (cap : Physical.literalBound p eps K ≤ H) :
    ∃ W : Code q k, Short W H ∧
      (∀ i : Fin q, stop.val ≤ i.val → W.code i = host.code i) ∧
      Returned W space stop p eps K := by
  have hp : 0 < p := by have := geom.room; omega
  have hh : 2 ≤ H := (Physical.enough p eps K).trans cap
  have size := (size_bound hp he gain.1).trans cap
  let S := Receive.fixedSite space
  have needed := (join_counts SeriesPart.Layout.limit Physical.Q).symm.le.trans room
  let T := Site.allocate (base := SeriesPart.Layout.limit) (S := S)
    (supply (Physical.gates hh) S.pair) (supply (Physical.gates hh) S.endpoint)
    hp he gain.1.le (ExecutedPrice.offset_le he gain.1 hp) cap short
    (Physical.room_add (base := SeriesPart.Layout.limit) (d := Physical.Q) (needed.trans stop.isLt.le))
  obtain ⟨ca,cb⟩ := Physical.counts (q := q) (p := p) (eps := eps) (K := K) S hh
  exact combine (L := supply (Physical.gates hh) S.pair)
    (M := supply (Physical.gates hh) S.endpoint) geom hp he gain stop T
    (end_bound (base := SeriesPart.Layout.limit) (stop := stop) (d := Physical.Q) T ca cb needed) size

/-- Three literal output words. The rest of the main bank and both
subroutines' private areas are empty at return. -/
def Delivery (U : Code q k) (space : 89 ≤ k) (pc stop : Fin q)
    (v : Bits k) (o : Output) (t : ℕ) :=
  let start : ParallelStore.Tree.State q k := ⟨pc,v⟩
  let e := Receive.mainSlots space
  ∃ (d : ℕ) (y : Bits k), 0 < d ∧ d ≤ 35*(1+t) ∧
    y (e 4) = o.scaleStack ∧ y (e 5) = o.nodeStack ∧ y (e 6) = o.weightStack ∧
    readAt e y = Close.onlyOutput o ∧ Clean y ∧
    (∀ i, Outside i → y i = v i) ∧
    Trace U (Set.range (pcs stop)) Outside start ⟨stop,y⟩ d ∧
    Groups.run (ParallelStore.steps U d) (C7R6StackTable.pack start 0) =
      C7R6StackTable.pack ⟨stop,y⟩ 0 ∧
    ParallelStore.Tree.During U (pcs stop) stop Outside start d ∧
    ∀ j < d, ((ParallelStore.next U)^[j] start).pc ≠ stop

/-- Stability under installation of the caller's continuation. -/
theorem deliver {U : Code q k} {pc stop : Fin q}
    (main : D.low.main = Receive.mainSlots space) (start : (D.low.fp 0).val = 0)
    (exitPC : D.low.stop = stop)
    (h : Done P D v o t) (entryPC : pc.val = 0)
    (same : ∀ i : Fin q, i.val < stop.val → U.code i = P.code i) :
    Delivery U space pc stop v o t := by
  subst stop
  have eq : D.low.fp 0 = pc := Fin.ext (start.trans entryPC.symm)
  obtain ⟨d,y,pos,cap,hy,cy,kept,tr,_⟩ := h
  rw [main] at hy
  rw [eq] at tr
  have next := Mount.transport tr (U := U) same
  have u := next.mono (V := Set.range (pcs D.low.stop)) (K := Outside)
    (fun i hi => ⟨⟨i.val,hi⟩,rfl⟩) (fun _ a => a)
  have sep (i : Fin D.low.stop.val) : pcs D.low.stop i ≠ D.low.stop :=
    fun e => i.isLt.ne (congrArg Fin.val e)
  exact ⟨d,y,pos,cap,congrFun hy 4,congrFun hy 5,congrFun hy 6,
    hy,cy,kept,u,ParallelStore.Tree.actual sep u⟩

def Runs (W : Code q k) (space : 89 ≤ k) (stop : Fin q) (p : ℕ) (eps K : ℚ) :=
  ∀ {U : Code q k}, (∀ i : Fin q, i.val < stop.val → U.code i = W.code i) →
    ∀ {pc : Fin q} {n : ℕ} {a : Bank} {v : Bits k}, pc.val = 0 →
    Inputs a p (n+1) → (∀ i, v (sources space i) = Front.sources a i) → Clean v →
    let N := n+1
    ∃ ts : List ℕ, ts.length = N ∧
      (∀ t ∈ ts, t ≤ Executed.perRate p eps K * (N+2)^4 * Nat.clog 2 (N+2)) ∧
      First Executed.advance Executed.stopped (Executed.openPins p eps K a.setup a.c0)
        ts.sum (a,.go (.halt (suffixOut p eps K N 0))) ∧
      Delivery U space pc stop v (suffixOut p eps K N 0) ts.sum

theorem run {stop : Fin q} (h : Returned P space stop p eps K) :
    Runs P space stop p eps K := by
  obtain ⟨D,ends,begins,main,inputs,all⟩ := h
  intro U same pc n a v entry hv src c
  rw [← inputs] at src
  obtain ⟨ts,ln,cap,first,done⟩ := all hv src c
  exact ⟨ts,ln,cap,first,deliver main begins ends done entry same⟩

theorem same_time {stop pc : Fin q} {a : Bank}
    (h : Runs P space stop p eps K) (entry : pc.val = 0)
    (hv : Inputs a p (n+1)) (src : ∀ i, v (sources space i) = Front.sources a i) (c : Clean v)
    (run : First Executed.advance Executed.stopped (Executed.openPins p eps K a.setup a.c0) t
      (a,.go (.halt (suffixOut p eps K (n+1) 0)))) :
    Delivery P space pc stop v (suffixOut p eps K (n+1) 0) t := by
  obtain ⟨_,_,_,first,done⟩ := h (U := P) (fun _ _ => rfl) entry hv src c
  rw [(unique_stop run first).1]
  exact done

/-- Specialization with a literal singleton node and its computed
weight record. The weight box is on the same first execution. -/
theorem singleton {stop pc : Fin q} {a : Bank}
    (h : Runs P space stop p eps K) (entry : pc.val = 0)
    (hv : Inputs a p 1) (src : ∀ i, v (sources space i) = Front.sources a i) (c : Clean v) :
    let b := words p 1
    ∃ ts : List ℕ, ts.length = 1 ∧
      First Executed.advance Executed.stopped (Executed.openPins p eps K a.setup a.c0)
        ts.sum (a,.go (.halt (suffixOut p eps K 1 0))) ∧
      Delivery P space pc stop v ⟨frame [],frame [true],frame (ys p eps K 1 0).reverse⟩ ts.sum ∧
      ∃ i a v o j w x y u, ts.sum = bitTicks p 1 + 1 + (i + ((a + 2) + v)) ∧
        Chain p eps K b (firstRow p eps K 1) i (.weight b o j w x y) ∧
        (Endpoint.weightBox p eps K).Runs (.weight b o j w x y) a u ∧
        Chain p eps K b (emit b o j false u u) v (.halt (suffixOut p eps K 1 0)) := by
  obtain ⟨ts,ln,_,first,done⟩ := h (U := P) (fun _ _ => rfl) (n := 0) entry hv src c
  refine ⟨ts,ln,first,?_,(singleton_weight hv first).2.2⟩
  have eq : suffixOut p eps K 1 0 =
      ⟨frame [],frame [true],frame (ys p eps K 1 0).reverse⟩ := by
    simp [suffixOut,table_next,show xs p eps K 1 0 = [true] by rfl,
      show (scaleBits p 1).bits = [] by simp [scaleBits],show ∀ f i, table f i 0 = [] from
        fun f i => by simp [table],pack]
  rw [← eq]
  exact done

/-- Rebase the local clock on any actual arrival at the input PC.
No position or duration for a later host action is assumed. -/
theorem interval {stop pc : Fin q} {d j₀ : ℕ} {y : Bits k}
    {x : ParallelStore.Tree.State q k}
    (tr : Trace P (Set.range (pcs stop)) Outside ⟨pc,v⟩ ⟨stop,y⟩ d)
    (atStart : (ParallelStore.next P)^[j₀] x = ⟨pc,v⟩) :
    (ParallelStore.next P)^[j₀+d] x = ⟨stop,y⟩ ∧
    (∀ i < d, let s := (ParallelStore.next P)^[j₀+i] x
      s.pc.val < stop.val ∧ s.pc ≠ stop ∧
      ¬ C7R6StackTable.halted P.control s) ∧
    ∀ i ≤ d, ∀ j, Outside j → ((ParallelStore.next P)^[j₀+i] x).stacks j = v j := by
  have shift (i : ℕ) :
      (ParallelStore.next P)^[j₀+i] x = (ParallelStore.next P)^[i] ⟨pc,v⟩ := by
    rw [Nat.add_comm,Function.iterate_add_apply,atStart]
  refine ⟨(shift d).trans tr.last,?_,?_⟩
  · intro i hi
    rw [shift]
    obtain ⟨⟨l,hl⟩,busy⟩ := tr.mid i hi
    have less : ((ParallelStore.next P)^[i] ⟨pc,v⟩).pc.val < stop.val := by
      rw [← hl]
      exact l.isLt
    exact ⟨less,fun h => less.ne (congrArg Fin.val h),busy⟩
  intro i hi j hj
  rw [shift]
  exact tr.save i hi j hj

/-- Exact number of physical groups and the allowance with one
additional host load. The host supplies that separate load operation. -/
theorem group_cost {d : ℕ} (P : Code q k) (pos : 0 < d) (bound : d ≤ 35*(1+t)) :
    (ParallelStore.steps P d).length = 3*d ∧
    0 < (ParallelStore.steps P d).length ∧
    1 + (ParallelStore.steps P d).length ≤ 106*(1+t) := by
  rw [ParallelStore.length]
  omega

end Driver

open ParallelStore (Short)
open ParallelStore.Tree

/-- One fixed program for every input length. It occupies only PCs
strictly below the host's return label, and the caller may install its
own continuation either before or after this construction. -/
theorem first_return (L : BosRead.Layout p) (he : 0 < eps) (gain : BosBounds.GainBudget eps K)
    (space : 89 ≤ k) (stop : Fin q) (room : SeriesPart.Layout.limit + (104*(Physical.Q+5)+31) + 2 ≤ stop.val)
    {host : Code q k} {H : ℕ} (short : Short host H) (cap : Physical.literalBound p eps K ≤ H) :
    ∃ W : Code q k, Short W H ∧
      (∀ i : Fin q, stop.val ≤ i.val → W.code i = host.code i) ∧
      Driver.Runs W space stop p eps K := by
  obtain ⟨W,ok,kept,work⟩ := Driver.install L he gain space stop room short cap
  exact ⟨W,ok,kept,Driver.run work⟩

theorem fresh (L : BosRead.Layout p) (he : 0 < eps) (gain : BosBounds.GainBudget eps K)
    (space : 89 ≤ k) (stop : Fin q) (room : SeriesPart.Layout.limit + (104*(Physical.Q+5)+31) + 2 ≤ stop.val) :
    ∃ W : Code q k, Short W (Physical.literalBound p eps K) ∧
      (∀ i : Fin q, stop.val ≤ i.val → ∀ h, W.code i h = none) ∧
      Driver.Runs W space stop p eps K := by
  let host : Code q k := ⟨fun _ _ => none⟩
  have short : Short host (Physical.literalBound p eps K) := fun _ _ => Nat.zero_le _
  obtain ⟨W,ok,kept,work⟩ := first_return L he gain space stop room short le_rfl
  exact ⟨W,ok,fun i hi h => congrFun (kept i hi) h,work⟩

end
end Coconut.D3PhysicalControl
