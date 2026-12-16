import PEJ3145R8Handoffs
import PEJ5WindowMachineTime
import PEJ5NativeLayerTail

/-!
# From the six host wire ports to a reusable J.3 head and its layer packet

145-page manuscript, pp. 9, 24 and 132–139. The three conversion commands
are parameters so that the window can supply its existing instructions.
Each command is required to work on every ambient bank of every table
which contains its lines. Only the composite proof sees the arithmetic
head. The native run ends at ret with its work cursors already cleared.
-/

namespace CoconutDecember.PEJ5HeadWireBridge

open Turing PEJ5WindowMachineTime
open EntryMachine RowPrecisionMachine MachineCost GeometricClock
open StoredFrames (storage wire)
open WindowAlphabet (score stack)
open PEJ3CacheRoundCodes (RationalWord encodeRational wordCells)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3BirthValueTape (encodeBirth SignedWord)
open PEJ3FramedHeadBitTime (FramedInput)
open PEJ3Installed (Key Sym)
open PEJ3Installed.Front (Fields)
open PEJ5NativeLayerTail.Incoming (Packet)
open Function (update)
open scoped PEJ3Installed PEJ3Installed.Multiply PEJ3Installed.Update
open scoped PEJ3Installed.Horner PEJ3Installed.Scan PEJ3Installed.Head
open scoped PEJ3Installed.Build PEJ3Installed.Shift PEJ3Installed.Front

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

variable {A L S U Y V : Type} {k d n B J C Q R : ℕ}

abbrev Host (A L S : Type) := Labels L → Stmt A L S
abbrev Mem (A : Type) := Ports A → List Symbol
abbrev Lines (A L S : Type) := List (Labels L × Stmt A L S)

def Contains (host : Host A L S) (lines : Lines A L S) : Prop :=
  ∀ x ∈ lines, host x.1 = x.2

def At (pc : Labels L) (v : S) (b : Mem A) : Config A L S := ⟨some pc,(none,v),b⟩

/-- The scalar case ends with the second word stop. Only the query
vector has an additional endRows marker. -/
def Legal (xs : List Cell) : Prop :=
  (∃ words : List RationalWord, xs = words.flatMap encodeRational ++ [.endRows]) ∨
  (∃ w : RationalWord, xs = encodeRational w)

variable [DecidableEq A]

/-- A single invocation of Boundary.right with two empty temporary ports.
The lines can be chosen independently at each call site. -/
structure Right (A L S : Type) [DecidableEq A] (p : Fin 3 ↪ Ports A) (dst : Ports A)
    (entry leave : Labels L) where
  lines : Lines A L S
  run : ∀ (host : Host A L S), Contains host lines →
    ∀ (v : S) (b : Mem A) (xs : List Cell), Legal xs →
    b dst = [] → (∀ j, dst ≠ p j) →
    let a := update (update (update b (p 0) (wire xs)) (p 1) []) (p 2) []
    Runs (TM2.step host) (At entry v a) (At leave v (update a dst (stack score xs)))
      (3*xs.length+3)

/-- Boundary.cache_left starts with the reversed cache at port 1. -/
structure Left (A L S : Type) [DecidableEq A] (k d : ℕ) (p : Fin 3 ↪ Ports A)
    (entry leave : Labels L) where
  lines : Lines A L S
  run : ∀ (host : Host A L S), Contains host lines →
    ∀ (v : S) (b : Mem A) (rows : List (CacheRow k d)),
    let xs := (cacheCells rows).reverse
    let bank := fun z => update (update (update b (p 0) []) (p 1) (wire xs)) (p 2) z
    Runs (TM2.step host) (At entry v (bank [])) (At leave v (bank (stack score xs)))
      (2*(cacheCells rows).length+2)

/-- Boundary.cache_end copies the occupied separator and leaves the
entire public right stack untouched. -/
structure EndCopy (A L S : Type) [DecidableEq A] (src dst : Ports A) (entry leave : Labels L) where
  lines : Lines A L S
  run : ∀ (host : Host A L S), Contains host lines →
    ∀ (v : S) (b : Mem A) (tail : List Symbol) (old : List Cell),
    src ≠ dst → b src = none :: tail → b dst = stack score old →
    Runs (TM2.step host) (At entry v b)
      (At leave v (update b dst (stack score (.endRows::old)))) 1

inductive Arg where
  | query | scale | tol | bound
  deriving DecidableEq

abbrev Axis (U : Type) := Key (PEJ3Installed.Front.Aux U)
abbrev MapTo (U A : Type) := Axis U ↪ Ports A

def axis : Arg → Axis U
  | .query => .inr (.inr (PEJ3Installed.Front.pin .query),true)
  | .scale => .inr (.inr (PEJ3Installed.Front.pin .scale),true)
  | .tol => .inr (.inr (PEJ3Installed.Front.pin .tol),true)
  | .bound => .inr (.inr (PEJ3Installed.Front.pin .bound),true)

def cacheKey (side : Bool) : Axis U := .inr (.inr PEJ3Installed.Front.cache,side)

def outputKey : Axis U := .inr (.inr (PEJ3Installed.Head.reg .output),true)

def Away (e : MapTo U A) (i : Ports A) : Prop := ∀ j, e j ≠ i

/-- Temporary ports may be reused. The disjointness checks concern only
the private native bank. -/
structure Layout (e : MapTo U A) where
  p : Arg → Fin 3 ↪ Ports A
  l : Fin 3 ↪ Ports A
  r : Ports A
  outside : ∀ i j, Away e (p i j)
  spare : Away e (l 0)
  past : Away e (l 1)
  toLeft : l 2 = e (cacheKey false)
  next : Away e r

structure Route (A L S U : Type) [DecidableEq A] (e : MapTo U A)
    (f : Layout e) (k d : ℕ) (target : Labels L) where
  beginAt : Arg → Labels L
  rewind : Labels L
  mark : Labels L
  query : Right A L S (f.p .query) (e (axis .query)) (beginAt .query) (beginAt .scale)
  scale : Right A L S (f.p .scale) (e (axis .scale)) (beginAt .scale) (beginAt .tol)
  tol : Right A L S (f.p .tol) (e (axis .tol)) (beginAt .tol) (beginAt .bound)
  bound : Right A L S (f.p .bound) (e (axis .bound)) (beginAt .bound) rewind
  past : Left A L S k d f.l rewind mark
  next : EndCopy A L S f.r (e (cacheKey true)) mark target

variable {e : MapTo U A} {f : FramedInput n k d} {t v : RationalWord} {z : Layout e}
    {host : Host A L S} {target : Labels L}

def Route.put (r : Route A L S U e z k d target) (m : Host A L S) : Prop :=
  Contains m r.query.lines ∧ Contains m r.scale.lines ∧ Contains m r.tol.lines ∧
  Contains m r.bound.lines ∧ Contains m r.past.lines ∧ Contains m r.next.lines

def cells (f : FramedInput n k d) (t v : RationalWord) : Arg → List Cell
  | .query => PEJ3Installed.Front.Query.query f ++ [.endRows]
  | .scale => encodeRational (PEJ3Installed.Front.Query.scale f)
  | .tol => encodeRational t
  | .bound => encodeRational v

theorem query_cells (f : FramedInput n k d) :
    wordCells (PEJ3Installed.Front.Query.words f) = PEJ3Installed.Front.Query.query f := by
  rw [wordCells,List.ofFn_eq_map,List.flatMap_map]
  rfl

theorem legal (f : FramedInput n k d) (t v : RationalWord) (i : Arg) :
    Legal (cells f t v i) := by
  cases i with
  | query => exact .inl ⟨(List.finRange k).map (PEJ3Installed.Front.Query.words f),by rw [List.flatMap_map]; rfl⟩
  | scale => exact .inr ⟨PEJ3Installed.Front.Query.scale f,rfl⟩
  | tol => exact .inr ⟨t,rfl⟩
  | bound => exact .inr ⟨v,rfl⟩

/-- In the empty-tail case every native stack starts empty. An existing
private cache suffix can also be retained below the copied marker. -/
structure Source (z : Layout e) (f : FramedInput n k d) (t v : RationalWord) (b : Mem A) : Prop where
  query : b (z.p .query 0) = storage (PEJ3Installed.Front.Query.words f)
  scale : b (z.p .scale 0) = wire (encodeRational (PEJ3Installed.Front.Query.scale f))
  tol : b (z.p .tol 0) = wire (encodeRational t)
  bound : b (z.p .bound 0) = wire (encodeRational v)
  work : ∀ i, b (z.p i 1) = [] ∧ b (z.p i 2) = []
  reverse : b (z.l 0) = []
  cache : b (z.l 1) = wire f.cells.reverse
  endRows : ∃ tail, b z.r = none :: tail
  empty : ∀ j, j ≠ cacheKey true → b (e j) = []
  suffix : b (e (cacheKey true)) = stack score f.cacheTail

/-! ## The actual wire passes -/

variable {b : Mem A}

omit [DecidableEq A] in
theorem Source.read (h : Source z f t v b) (i : Arg) :
    b (z.p i 0) = wire (cells f t v i) := by
  cases i with
  | query => rw [h.query,storage,query_cells]; rfl
  | scale => exact h.scale
  | tol => exact h.tol
  | bound => exact h.bound

/-- Public ports are observed in the initial bank even between copies. -/
def Kept (e : MapTo U A) (b a : Mem A) := ∀ i, Away e i → a i = b i

def write (e : MapTo U A) (a : Mem A) (j : Axis U) (xs : List Cell) : Mem A :=
  update a (e j) (stack score xs)

theorem Kept.more {a : Mem A} (h : Kept e b a) (j : Axis U) (xs : List Cell) :
    Kept e b (write e a j xs) := by
  intro i hi
  rw [write,Function.update_of_ne (hi j).symm,h i hi]

omit [DecidableEq A] in
theorem initKept (e : MapTo U A) (b : Mem A) : Kept e b b := fun _ _ => rfl

@[simp] theorem write_at [DecidableEq U] (e : MapTo U A) (a : Mem A) (j i : Axis U) (xs : List Cell) :
    write e a j xs (e i) = if i = j then stack score xs else a (e i) := by
  simp [write,Function.update_apply,e.injective.eq_iff]

def cost (xs : List Cell) := 3*xs.length+3

private theorem copy_arg (h : Source z f t v b) (s : S)
    {a : Mem A} (ha : Kept e b a) (i : Arg) {x y : Labels L}
    (cmd : Right A L S (z.p i) (e (axis i)) x y) (codes : Contains host cmd.lines)
    (free : a (e (axis i)) = []) :
    Runs (TM2.step host) (At x s a)
      (At y s (write e a (axis i) (cells f t v i))) (cost (cells f t v i)) := by
  have src := (ha _ (z.outside i 0)).trans (h.read i)
  have one := (ha _ (z.outside i 1)).trans (h.work i).1
  have two := (ha _ (z.outside i 2)).trans (h.work i).2
  have same : update (update (update a (z.p i 0) (wire (cells f t v i))) (z.p i 1) [])
      (z.p i 2) [] = a := by
    funext j
    simp only [Function.update_apply]
    split_ifs with h₂ h₁ h₀
    · exact h₂.symm ▸ two.symm
    · exact h₁.symm ▸ one.symm
    · exact h₀.symm ▸ src.symm
    · rfl
  have run := cmd.run host codes s a _ (legal f t v i) free (fun j => z.outside i j _)
  dsimp only at run
  rw [same] at run
  exact run

private theorem copy_cache (h : Source z f t v b) (s : S)
    {a : Mem A} (ha : Kept e b a) {x y : Labels L}
    (cmd : Left A L S k d z.l x y) (codes : Contains host cmd.lines)
    (free : a (e (cacheKey false)) = []) :
    Runs (TM2.step host) (At x s a)
      (At y s (write e a (cacheKey false) f.cells.reverse)) (2*f.cells.length+2) := by
  have src := (ha _ z.past).trans h.cache
  have spare := (ha _ z.spare).trans h.reverse
  have same : update (update a (z.l 0) []) (z.l 1) (wire f.cells.reverse) = a := by
    funext j
    simp only [Function.update_apply]
    split_ifs with h₁ h₀
    · exact h₁.symm ▸ src.symm
    · exact h₀.symm ▸ spare.symm
    · rfl
  have run := cmd.run host codes s a (List.ofFn f.rows)
  dsimp only at run
  rw [← FramedInput.cells,same,z.toLeft,← free,Function.update_eq_self] at run
  exact run

def convertTime (f : FramedInput n k d) (t v : RationalWord) :=
  cost (cells f t v .query) + cost (cells f t v .scale) +
  cost (cells f t v .tol) + cost (cells f t v .bound) + (2*f.cells.length+2) + 1

def filled (e : MapTo U A) (b : Mem A) (f : FramedInput n k d) (t v : RationalWord) :=
  let a := write e b (axis .query) (cells f t v .query)
  let a := write e a (axis .scale) (cells f t v .scale)
  let a := write e a (axis .tol) (cells f t v .tol)
  let a := write e a (axis .bound) (cells f t v .bound)
  let a := write e a (cacheKey false) f.cells.reverse
  write e a (cacheKey true) (.endRows :: f.cacheTail)

theorem filled_kept (e : MapTo U A) (b : Mem A) (f : FramedInput n k d) (t v : RationalWord) :
    Kept e b (filled e b f t v) :=
  ((((((initKept e b).more _ _).more _ _).more _ _).more _ _).more _ _).more _ _

theorem convert [DecidableEq U] (h : Source z f t v b) (s : S) (r : Route A L S U e z k d target)
    (put : r.put host) :
    Runs (TM2.step host) (At (r.beginAt .query) s b)
      (At target s (filled e b f t v)) (convertTime f t v) := by
  obtain ⟨q,g,tau,bd,past,last⟩ := put
  have h₀ := initKept e b
  have first := copy_arg h s h₀ .query r.query q (h.empty _ (by intro e₀; cases e₀))
  have h₁ := h₀.more (axis .query) (cells f t v .query)
  have second := copy_arg h s h₁ .scale r.scale g (by
    rw [write_at,if_neg (by intro a; cases a)]
    exact h.empty _ (by intro a; cases a))
  have h₂ := h₁.more (axis .scale) (cells f t v .scale)
  have third := copy_arg h s h₂ .tol r.tol tau (by
    repeat rw [write_at,if_neg (by intro a; cases a)]
    exact h.empty _ (by intro a; cases a))
  have h₃ := h₂.more (axis .tol) (cells f t v .tol)
  have fourth := copy_arg h s h₃ .bound r.bound bd (by
    repeat rw [write_at,if_neg (by intro a; cases a)]
    exact h.empty _ (by intro a; cases a))
  have h₄ := h₃.more (axis .bound) (cells f t v .bound)
  have fifth := copy_cache h s h₄ r.past past (by
    repeat rw [write_at,if_neg (by intro a; cases a)]
    exact h.empty _ (by intro a; cases a))
  have h₅ := h₄.more (cacheKey false) f.cells.reverse
  obtain ⟨tail,ht⟩ := h.endRows
  have sixth := r.next.run host last s _ tail f.cacheTail (z.next _).symm
    ((h₅ _ z.next).trans ht) (by
      repeat rw [write_at,if_neg (by intro a; cases a)]
      exact h.suffix)
  exact thenRun _ (thenRun _ (thenRun _ (thenRun _ (thenRun _ first second) third)
    fourth) fifth) sixth

/-! ## Cost of all six commands in terms of the original fields -/

private theorem flat_le {α : Type} (g : α → List Cell) (xs : List α) (m : ℕ)
    (h : ∀ x ∈ xs, (g x).length ≤ m) : (xs.flatMap g).length ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))) (h a (by simp))

private theorem list_le {α : Type} {m : ℕ} (xs : Fin m → α) (g : α → List Cell)
    (p : ℕ) (h : ∀ i, (g (xs i)).length ≤ p) :
    ((List.ofFn xs).flatMap g).length ≤ m*p := by
  have e := flat_le g (List.ofFn xs) p (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact h i)
  simpa only [List.length_ofFn] using e

private theorem fraction_le (x : RationalWord) {m : ℕ}
    (a : x.numerator.2.length+2 ≤ m) (b : x.denominator.length+2 ≤ m) :
    (encodeRational x).length ≤ 2*m := by
  simp only [encodeRational,List.length_append,PEJ3ScoreTape.encodeWord_length]
  omega

private theorem record_le (h : Fields f t v B J C) (i : Fin (n+1)) :
    (encodeRecord (f.rows i)).length ≤ (1+k+d)*((C+2)*B) := by
  have cap : C*B+2 ≤ (C+2)*B := by rw [Nat.add_mul]; have := h.pos; omega
  have b : (encodeBirth (f.rows i).birth).length ≤ (C+2)*B := by
    simp only [encodeBirth,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil,(f.represented i).1]
    have := h.birth i
    omega
  have a := list_le (f.rows i).keys encodeWord ((C+2)*B) (by
    intro j; rw [PEJ3ScoreTape.encodeWord_length]; have := h.key i j; omega)
  have c := list_le (f.rows i).values encodeWord ((C+2)*B) (by
    intro j; rw [PEJ3ScoreTape.encodeWord_length]; have := h.val i j; omega)
  rw [encodeRecord,List.length_append,List.length_append,Nat.add_mul (1+k),
    Nat.add_mul 1 k,one_mul]
  exact Nat.add_le_add (Nat.add_le_add b a) c

def transferFactor (k d C R : ℕ) := (6*k+36+2*(1+k+d)) * ((C+2)*R)

theorem convert_bound (h : Fields f t v B J C) (le : B ≤ R * bits J Q) :
    convertTime f t v ≤ transferFactor k d C R * localWork J Q := by
  let m := (C+2)*B
  have cap : C*B+2 ≤ m := by unfold m; rw [Nat.add_mul]; have := h.pos; omega
  have jpos : 1 ≤ J := by have := h.rows; omega
  have mpos : 1 ≤ m := by omega
  have jm : m ≤ J*m := Nat.le_mul_of_pos_left _ jpos
  have bound (x : RationalWord) (a : x.numerator.2.length ≤ C*B)
      (b : x.denominator.length ≤ C*B) : (encodeRational x).length ≤ 2*m :=
    fraction_le x (by omega) (by omega)
  have q : (PEJ3Installed.Front.Query.query f).length ≤ k*(2*m) := by
    rw [← query_cells]
    exact list_le _ _ _ (fun i => bound _ (h.num i) (h.den i))
  have sc := bound (PEJ3Installed.Front.Query.scale f) h.sn h.sd
  have tt := bound t h.tnSize h.tdSize
  have vv := bound v h.vnSize h.vdSize
  have cache : f.cells.length ≤ J*((1+k+d)*m) :=
    (list_le f.rows encodeRecord _ (record_le h)).trans (Nat.mul_le_mul_right _ h.rows)
  have all : convertTime f t v ≤ (6*k+36+2*(1+k+d))*(J*m) := by
    have qq : k*(2*m) ≤ 2*(k*(J*m)) := by
      rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ jm)
    rw [mul_left_comm J (1+k+d)] at cache
    rw [Nat.add_mul (6*k+36),Nat.add_mul (6*k),Nat.mul_assoc 6,
      Nat.mul_assoc 2 (1+k+d)]
    simp only [convertTime,cost,cells,List.length_append,List.length_cons,List.length_nil]
    omega
  refine all.trans ?_
  unfold transferFactor
  rw [Nat.mul_assoc (6*k+36+_)]
  apply Nat.mul_le_mul_left
  calc
    J*m ≤ J*((C+2)*(R*bits J Q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
    _ = ((C+2)*R)*(J*bits J Q) := by ring
    _ ≤ ((C+2)*R)*localWork J Q := by
      apply Nat.mul_le_mul_left
      exact (Nat.mul_le_mul_left J (Nat.le_self_pow (by decide : 5 ≠ 0) _)).trans
        (Nat.le_add_right _ _)

/-! ## Equality of the loaded tapes with the native input -/

open PEJ3Installed.Front.Whole (receive receive_reads work zero)
open PEJ3Installed (memory atPC)
open PEJ3Installed.Head (reg)

def input (U : Type) (f : FramedInput n k d) (t v : RationalWord) :=
  receive f t v [] [] [] [] [] (fun _ : U => zero)

variable [DecidableEq U]

private def wanted (f : FramedInput n k d) (t v : RationalWord) (j : Axis U) :=
  if j = cacheKey true then .endRows :: f.cacheTail else
  if j = cacheKey false then f.cells.reverse else
  if j = axis .bound then cells f t v .bound else
  if j = axis .tol then cells f t v .tol else
  if j = axis .scale then cells f t v .scale else
  if j = axis .query then cells f t v .query else []

private theorem load_at (h : Source z f t v b) (j : Axis U) :
    filled e b f t v (e j) = stack score (wanted f t v j) := by
  simp only [filled,write_at,wanted]
  split_ifs <;> first | rfl | exact h.empty _ (by assumption)

variable [Fintype U] [Fintype Y]

/-- Only the unused flag alphabet is a parameter. All addressable
cursor ports have the native score alphabet. -/
def alphabet (flags : WindowAlphabet.Alphabet (Option Bool)) :
    ∀ j : Axis U, WindowAlphabet.Alphabet (Sym j)
  | .inl _ => flags
  | .inr _ => score

abbrev Native (U Y : Type) := PEJ3Installed.Table (PEJ3Installed.Front.Aux U) Y

variable (flags : WindowAlphabet.Alphabet (Option Bool)) (tab : Native U Y)

private theorem shape (f : FramedInput n k d) (t v : RationalWord) (j : Axis U) :
    stack score (wanted f t v j) =
      stack (alphabet flags j) (memory tab ((input U f t v).bank false) (work false) j) := by
  rcases j with flag | ⟨q,side⟩
  · rfl
  rcases q with i | a | r | c | w | u | ext
  · cases i <;> cases side <;> rfl
  · cases a <;> cases side <;> rfl
  · cases r <;> cases side <;> rfl
  · cases c <;> cases side <;> rfl
  · cases w <;> cases side <;> rfl
  · have eq (xs : List Cell) : stack score xs = stack score (xs ++ []) := by simp
    cases u <;> cases side <;> first | rfl | exact eq _
  · cases side <;> rfl

theorem entry_stacks (h : Source z f t v b) :
    WindowAlphabet.Stacks (alphabet flags) e b
      (memory tab ((input U f t v).bank false) (work false)) (filled e b f t v) :=
  ⟨fun j => (load_at h j).trans (shape flags tab f t v j),filled_kept _ _ _ _ _⟩

/-! ## Installed run and the exact handoff -/

open PEJ3Installed.Front.Whole.Reuse (back coefficient)
open PEJ3Installed.Front.Threshold (gridBits)
open PEJ3Installed.Front (field)
open PEJ3Installed.Head.Prepared (prescribed)

/-- The label embedding includes the native return label. A compiled
halt, if used there, is one more jump to resume. -/
def Mounted (e : MapTo U A) (pc : Y ↪ Labels L) (resume : Labels L)
    (split : S ≃ V × PEJ3Installed.Register) (host : Host A L S) : Prop :=
  ∀ j, host (pc j) = WindowAlphabet.compile (alphabet flags) e pc resume split (tab.code j)

def factor (U : Type) [Fintype U] [DecidableEq U] (k d C R : ℕ) :=
  transferFactor k d C R + coefficient U k d C * (R^5+R^4)

/-- Exact private image plus pointwise preservation of every port
outside it, including the raw sources and both cache stacks. -/
def Restored (e : MapTo U A) (f : FramedInput n k d) (t v : RationalWord)
    (ws : List SignedWord) (b m : Mem A) : Prop :=
  WindowAlphabet.Stacks (alphabet flags) e b
    (memory tab (back (input U f t v) (gridBits d t) ws) (work false)) m

variable {pc : Y ↪ Labels L} {resume : Labels L}
    {split : S ≃ V × PEJ3Installed.Register}

/-- Translate only the actual Reuse trace. The arithmetic receipt,
budget and output are obtained inside this theorem. -/
theorem installed (h : Fields f t v B J C) (le : B ≤ R * bits J Q)
    (nativePC : (PEJ3Installed.Front.Whole.Reuse.program (A := U) k d).Label ↪ Y) (ret : Y)
    (put : (PEJ3Installed.Front.Whole.Reuse.program k d).Installed tab nativePC ret)
    (mounted : Mounted flags tab e pc resume split host)
    (route : Route A L S U e z k d (pc (nativePC (PEJ3Installed.Front.Whole.Reuse.program k d).entry)))
    (codes : route.put host) (source : Source z f t v b) (saved : V) :
    let s := split.symm (saved,none,none)
    ∃ (ws : List SignedWord) (packet : Packet d) (m : Mem A) (ticks : ℕ),
      ws.length = d ∧
      packet.input = back (input U f t v) (gridBits d t) ws (reg .output) ∧
      packet.readout = prescribed f t.getValue v.getValue ∧
      packet.Size (Packet.rawFactor h.window.c (field d C) R * (J+bits J Q^2))
        (Packet.fieldFactor (field d C) R * bits J Q) ∧
      m (e outputKey) = stack score packet.input.right ∧
      (∀ side, m (e (cacheKey side)) = stack score (PEJ3Installed.half f.cacheEnd side)) ∧
      Kept e b m ∧ Restored flags tab e f t v ws b m ∧
      ticks ≤ coefficient U k d C * (R^5+R^4) * localWork J Q ∧
      convertTime f t v + ticks ≤ factor U k d C R * localWork J Q ∧
      Runs (TM2.step host) (At (route.beginAt .query) s b) (At (pc ret) s m)
        (convertTime f t v + ticks) := by
  intro s
  let p := input U f t v
  have reads : PEJ3Installed.Front.Whole.Reads p f t v :=
    receive_reads f t v [] [] [] [] [] (fun _ : U => zero)
  obtain ⟨ws,ticks,len,loc,sz,read,grid,paid,run⟩ :=
    PEJ3Installed.Front.Whole.Reuse.installed h reads le tab nativePC ret put
  let g := gridBits d t
  let bank := back p g ws
  let packet := Packet.ofList g ws len []
  have pkt : packet.input = bank (reg .output) ∧
      packet.readout = prescribed f t.getValue v.getValue ∧
      packet.Size (Packet.rawFactor h.window.c (field d C) R * (J+bits J Q^2))
        (Packet.fieldFactor (field d C) R * bits J Q) :=
    Packet.prepared (g := g) (J := J) (Q := Q) (c := h.window.c)
      (field := field d C) (R := R) (u := B) f t.getValue v.getValue ws len []
      (bank (reg .output)) loc sz read h.rows grid h.widths.val le
  let entry := nativePC (PEJ3Installed.Front.Whole.Reuse.program k d).entry
  have link : WindowAlphabet.Linked (alphabet flags) e pc resume split saved b
      (atPC tab entry (p.bank false) (work false))
      (At (pc entry) s (filled e b f t v)) :=
    ⟨rfl,rfl,entry_stacks flags tab source⟩
  obtain ⟨⟨l,x,m⟩,native,hl,hx,on,off⟩ := WindowAlphabet.run (PEJ3Installed.machine tab)
    (alphabet flags) e pc resume split saved b host mounted link run
  change l = some (pc ret) at hl
  change x = (none,s) at hx
  subst l
  subst x
  have port (i : PEJ3Installed.Front.Aux U) (side : Bool) :
      m (e (.inr (.inr i,side))) = stack score (PEJ3Installed.half (bank i) side) :=
    on (.inr (.inr i,side))
  refine ⟨ws,packet,m,ticks,len,pkt.1,pkt.2.1,pkt.2.2,?_,?_,off,⟨on,off⟩,paid,?_,?_⟩
  · rw [pkt.1]
    exact port (reg .output) true
  · intro side
    have same : bank PEJ3Installed.Front.cache = f.cacheEnd := by
      rw [show bank = back p g ws by rfl,back,Function.update_of_ne (by intro a; cases a)]
      rfl
    rw [← same]
    exact port PEJ3Installed.Front.cache side
  · rw [factor,Nat.add_mul]
    exact Nat.add_le_add (convert_bound h le) paid
  · exact thenRun _ (convert source s route codes) native

/-- Charge the host jump only when the caller actually installs one. -/
theorem return_jump {a : Config A L S} {m : Mem A} {s : S} {ret next : Labels L} {i : ℕ}
    (run : Runs (TM2.step host) a (At ret s m) i)
    (jump : host ret = .goto (fun _ => next)) :
    Runs (TM2.step host) a (At next s m) (i+1) := by
  apply thenRun _ run
  change some (TM2.stepAux (host ret) (none,s) m) = some (At next s m)
  rw [jump]
  rfl

omit [DecidableEq U] [DecidableEq A] [Fintype U] in
/-- In particular no converted record or head output is needed in the
native bank when the public cache has no suffix. -/
theorem Source.of_empty (cacheTail : f.cacheTail = [])
    (query : b (z.p .query 0) = storage (PEJ3Installed.Front.Query.words f))
    (scale : b (z.p .scale 0) = wire (encodeRational (PEJ3Installed.Front.Query.scale f)))
    (tol : b (z.p .tol 0) = wire (encodeRational t))
    (bound : b (z.p .bound 0) = wire (encodeRational v))
    (scratch : ∀ i, b (z.p i 1) = [] ∧ b (z.p i 2) = [])
    (spare : b (z.l 0) = []) (past : b (z.l 1) = wire f.cells.reverse)
    (endRows : b z.r = [none]) (free : ∀ j, b (e j) = []) : Source z f t v b :=
  ⟨query,scale,tol,bound,scratch,spare,past,⟨[],endRows⟩,fun j _ => free j,
    by rw [cacheTail,free]; rfl⟩

omit [DecidableEq A] in
theorem Restored.clean {ws : List SignedWord} {m : Mem A}
    (h : Restored flags tab e f t v ws b m)
    (q : PEJ3Installed.Tape ⊕ PEJ3Installed.Front.Aux U) (side : Bool)
    (own : PEJ3Installed.Front.Whole.Reuse.owned q = true) :
    m (e (.inr (q,side))) = [] := by
  have clean := PEJ3Installed.Front.Whole.Reuse.clean_back (input U f t v)
    (gridBits d t) ws q side own
  rw [h.1]
  cases q with
  | inl i =>
    change stack score (PEJ3Installed.half (PEJ3Installed.onTape (work false) i) side) = []
    cases i <;> cases side <;> rfl
  | inr i =>
    change PEJ3Installed.half (back (input U f t v) (gridBits d t) ws i) side = [] at clean
    change stack score (PEJ3Installed.half (back (input U f t v) (gridBits d t) ws i) side) = []
    rw [clean]; rfl

/-- An explicit jump out of a compiled standalone table is charged once. -/
theorem jump_bound {ticks c : ℕ} (hj : 1 ≤ J) (paid : ticks ≤ c * localWork J Q) :
    ticks+1 ≤ (c+1)*localWork J Q := by
  have h : 1 ≤ bits J Q := by unfold bits; omega
  have unit : 1 ≤ J*bits J Q^5 := one_le_mul_of_one_le_of_one_le hj (one_le_pow₀ h)
  rw [Nat.succ_mul]
  exact Nat.add_le_add paid (unit.trans (Nat.le_add_right _ _))

end CoconutDecember.PEJ5HeadWireBridge
