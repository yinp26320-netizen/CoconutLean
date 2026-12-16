import PEJ11PositionMachineTime
import PEJ11ReducedOffsetWidth
import PEJ5StoredRowReturn
import PEJ5NativePlanHeader
import PEJ5NativeHeadPrepare
import PEJ5BirthCacheWidth
import PEJ5NativeScale
import PEJ5HeadWireBridge
import PEJ5ScaleFrontFields
import PEJ5ShiftFrameIO
import PEJ5LayerParameterWidth
import PEJ5NativeLayerTail
import PEJ4NativeRoot
import PEJ5NativeRound
import PEJ5WindowMachineTime

/-! The deployed window for the two schedules of (2.6). All addresses
and literal tables are chosen before reading the word or the deadline. -/

namespace CoconutDecember.PEJ5DeployedWindow

open Turing PEJ5WindowMachineTime
open EntryMachine RowPrecisionMachine MachineCost GeometricClock
open Schedule145 Schedule145.Driver Schedule145.Plan
open Function (update)
open PEJ11PositionMachineTime.J5Adapter.Native
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000


/- One persistent phase cell, empty only at boot. A false cell means
there are still prompt positions (possibly only EOS); true means that
the next input is the complete stored vector. -/
namespace Fetch
open EntryMachine.RawEvent
variable {A L S : Type} {d D : ℕ} {net : Fin D → I4.LayerWeights d}

inductive PC where
  | start | read | embed (watch : Bool) | save (watch : Bool)
  deriving DecidableEq, Fintype

inductive Kind where
  | raw (watch : Bool) | feedback
  deriving DecidableEq, Fintype

def channel (w : List Bool) (i : ℕ) : Kind :=
  if eosRow w ≤ i then .feedback else .raw (decide (eosRow w ≤ i+1))

def phase (w : List Bool) (i : ℕ) : List Symbol :=
  if i = 0 then [] else [some (decide (eosRow w ≤ i))]

def pending (event : A) (tag : Ports A) (w : List Bool) (i : ℕ)
    (b : Ports A → List Symbol) : Prop :=
  b tag = phase w i ∧ b (.inl .word) = (w.drop (i-1)).map some ∧
    (i = 0 → b (.inr event) = tokenCode 0)

def code (cfg : Recognizer net) (event : A) (tag dst : Ports A)
    (pc : PC → Labels L) (next : Kind → Labels L) (bad : Labels L) : PC → Stmt A L S
  | .start => .peek tag (fun v x => (x,v.2))
      (.branch (fun v => v.1.isNone)
        (.load (fun v => (none,v.2)) (.goto (fun _ => pc (.embed false))))
        (.branch (fun v => v.1.join.getD false)
          (.load (fun v => (none,v.2)) (.goto (fun _ => next .feedback)))
          (.load (fun v => (none,v.2)) (.goto (fun _ => pc .read)))))
  | .read => instruction event (pc (.embed false)) (pc (.embed true)) bad
  | .embed b => RawEmbedding.instruction (.inr event) dst (pc (.save b)) bad
      (RawEmbedding.table cfg.embedding)
  | .save b => .pop tag (fun v _ => v)
      (.push tag (fun _ => some b) (.goto (fun _ => next (.raw b))))

variable [DecidableEq A] (cfg : Recognizer net) (event : A) (tag dst : Ports A)
    (pc : PC → Labels L) (next : Kind → Labels L) (bad : Labels L)
    (table : Labels L → Stmt A L S)
    (installed : ∀ j, table (pc j) = code cfg event tag dst pc next bad j)
    (se : (Sum.inr event : Ports A) ≠ dst)
    (td : tag ≠ dst) (tw : tag ≠ .inl .word) (dw : dst ≠ .inl .word)
    (v : S)

def rawResult (tag dst : Ports A) (cfg : Recognizer net)
    (bank : Ports A → List Symbol) (tok : Fin 4) (watch : Bool) :=
  update (update bank dst (RawEmbedding.table cfg.embedding tok)) tag [some watch]

include installed se td in
theorem emit (b : Ports A → List Symbol) (tok : Fin 4) (watch : Bool)
    (tail : List Symbol) (h : b (.inr event) = tokenCode tok ++ tail)
    (empty : b dst = []) (small : (b tag).length ≤ 1) :
    Runs (TM2.step table) ⟨some (pc (.embed watch)),(none,v),b⟩
      ⟨some (next (.raw watch)),(none,v),rawResult tag dst cfg b tok watch⟩ 2 := by
  have first := RawEmbedding.raw_step cfg (.inr event) dst se (pc (.embed watch)) (pc (.save watch)) bad
    table (installed _) tok tail v b h empty
  have clear : (b tag).tail = [] := List.length_eq_zero_iff.mp (by rw [List.length_tail]; omega)
  refine thenRun _ (n := 1) (m := 1) first ?_
  simp [Runs,TM2.step,installed,code,TM2.stepAux,rawResult,td,clear]

end Fetch


/- The two alphabets are different. Only a typed parser can recover
signs and delimiters. Its state is part of the finite label, never an
unbounded counter in a register. -/
namespace Boundary
open PEJ3ScoreTape (Cell encodeWord encodeRows)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord)
open PEJ3BirthValueTape (encodeBirth)
open StoredFrames (wire)
open WindowAlphabet (score stack token put put_aux readLetter readLetter_aux)

def atom : Cell → Symbol
  | .sign b | .bit b => some b
  | _ => none

theorem wire_cons (c : Cell) (cs : List Cell) : wire (c::cs) = atom c :: wire cs := by
  cases c <;> rfl

theorem wire_reverse (xs : List Cell) : wire xs.reverse = (wire xs).reverse := by
  simp [wire]

theorem stack_cons (c : Cell) (cs : List Cell) :
    stack score (c::cs) = token (score.index c).val ++ stack score cs := rfl

variable {Q : Type} (parse : Q → Symbol → Cell × Q)

inductive Reads : Q → List Cell → Q → Prop
  | nil (q) : Reads q [] q
  | cons {q u t x xs} (step : parse q (atom x) = (x,u)) (rest : Reads u xs t) :
      Reads q (x::xs) t

variable {parse} in
theorem Reads.append {q u t : Q} {xs ys : List Cell} (a : Reads parse q xs u)
    (b : Reads parse u ys t) : Reads parse q (xs++ys) t := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

/-- At the beginning of a signed word, a delimiter is the end of the
vector. The very same delimiter in the body is the end of a word. -/
def signed : Bool → Symbol → Cell × Bool
  | true, some b => (.sign b,false)
  | false, some b => (.bit b,false)
  | true, none => (.endRows,true)
  | false, none => (.stop,true)

theorem signed_body (xs : List Bool) :
    Reads signed false (xs.map Cell.bit ++ [.stop]) true := by
  induction xs with
  | nil => exact .cons rfl (.nil _)
  | cons _ _ ih => exact .cons rfl ih

theorem signed_word (x : Bool × List Bool) :
    Reads signed true (encodeWord x) true :=
  .cons rfl (signed_body x.2)

theorem signed_rationals (xs : List RationalWord) :
    Reads signed true (xs.flatMap encodeRational ++ [.endRows]) true := by
  induction xs with
  | nil => exact .cons rfl (.nil _)
  | cons x xs ih =>
    rw [List.flatMap_cons,List.append_assoc]
    exact ((signed_word x.numerator).append (signed_word (false,x.denominator))).append ih

/-- Zero remaining fields denotes unary birth. Otherwise the second
component distinguishes a sign from a magnitude bit. A zero birth and
a signed word of empty magnitude both use real stop cells. -/
abbrev State (n : ℕ) := Fin (n+1) × Bool

def birth (n : ℕ) : State n := (0,false)
def startWord (n k : ℕ) (h : k ≤ n) : State n := (⟨k,by omega⟩,decide (0 < k))

def record (n : ℕ) (s : State n) (x : Symbol) : Cell × State n :=
  match x with
  | some b => (if s.2 then .sign b else .bit b, (s.1,false))
  | none =>
      let k := if s.1.val = 0 then n else s.1.val - 1
      (.stop, startWord n k (by have := s.1.isLt; unfold k; split <;> omega))

theorem record_birth (n b : ℕ) :
    Reads (record n) (birth n) (encodeBirth b) (startWord n n le_rfl) := by
  induction b with
  | zero => exact .cons (by simp [record,atom,birth]) (.nil _)
  | succ b ih =>
    rw [encodeBirth,List.replicate_succ,List.cons_append]
    exact .cons rfl ih

theorem record_body (n k : ℕ) (h : k+1 ≤ n) (xs : List Bool) :
    Reads (record n) (⟨k+1,by omega⟩,false) (xs.map Cell.bit ++ [.stop])
      (startWord n k (by omega)) := by
  induction xs with
  | nil => exact .cons (by simp [record,atom]) (.nil _)
  | cons _ _ ih => exact .cons rfl ih

theorem record_words (n : ℕ) (xs : List (Bool × List Bool)) (h : xs.length ≤ n) :
    Reads (record n) (startWord n xs.length h) (encodeRows xs) (birth n) := by
  induction xs with
  | nil => exact .nil _
  | cons x xs ih =>
    simp only [List.length_cons] at h
    rw [PEJ3ScoreTape.encodeRows_cons]
    have head : Reads (record n) (startWord n (xs.length+1) h)
        (encodeWord x) (startWord n xs.length (by omega)) :=
      .cons (by simp [record,atom,startWord]) (record_body n xs.length h x.2)
    exact head.append (ih (by omega))

theorem legal_cache {k v : ℕ} (xs : List (CacheRow k v)) :
    Reads (record (k+v)) (birth (k+v)) (cacheCells xs) (birth (k+v)) := by
  induction xs with
  | nil => exact .nil _
  | cons x xs ih =>
    have words := record_words (k+v) (List.ofFn x.keys ++ List.ofFn x.values) (by simp)
    simp only [List.length_append,List.length_ofFn,encodeRows,List.flatMap_append] at words
    rw [cacheCells,List.flatMap_cons,encodeRecord,List.append_assoc (encodeBirth _)]
    exact ((record_birth (k+v) x.birth).append words).append ih
end Boundary


namespace Boundary
open PEJ3ScoreTape (Cell)
open StoredFrames (wire)
open WindowAlphabet (score stack token put put_aux readLetter readLetter_aux)

variable {A L S Q : Type}
    (p : Fin 3 ↪ Ports A) (parse : Q → Symbol → Cell × Q) (pc : Q → Labels L)
    (done : Labels L)

def emit (s : Q) (x : Symbol) : Stmt A L S :=
  .load (fun v => (none,v.2))
    (.push (p 1) (fun _ => x)
      (put (p 2) score.size (fun _ => (score.index (parse s x).1).val)
        (.goto (fun _ => pc (parse s x).2))))

/-- One iteration reads one wire cell and pushes both the original
symbol and the complete, variable-length token. Physical empty stack
and the occupied separator cell are distinct branches. -/
def pack (s : Q) : Stmt A L S :=
  .pop (p 0) (fun v x => (x,v.2))
    (.branch (fun v => v.1.isNone)
      (.load (fun v => (none,v.2)) (.goto (fun _ => done)))
      (.branch (fun v => v.1.join.isNone)
        (emit p parse pc s none)
        (.branch (fun v => v.1.join.getD false)
          (emit p parse pc s (some true)) (emit p parse pc s (some false)))))

variable [DecidableEq A] (table : Labels L → Stmt A L S)

/-- Three private ports and an arbitrary ambient tape bank. -/
def frame (b : Ports A → List Symbol) (x y z : List Symbol) :=
  update (update (update b (p 0) x) (p 1) y) (p 2) z

theorem outside (b : Ports A → List Symbol) (x y z : List Symbol)
    (k : Ports A) (h : ∀ j, k ≠ p j) : frame p b x y z k = b k := by
  simp [frame,h]

theorem shift (b : Ports A → List Symbol) (x tail y z front : List Symbol) (a : Symbol) :
    update (update (update (frame p b x y z) (p 0) tail) (p 1) (a::y)) (p 2)
      (front++z) = frame p b tail (a::y) (front++z) := by
  funext k
  by_cases h : k = p 2
  · subst k; simp [frame]
  by_cases j : k = p 1
  · subst k; simp [frame]
  by_cases i : k = p 0
  · subst k; simp [frame]
  simp [frame,h,i,j]

variable (installed : ∀ s, table (pc s) = pack p parse pc done s) (v : S)
    (b : Ports A → List Symbol)

include installed in
theorem pack_step (s u : Q) (c : Cell) (h : parse s (atom c) = (c,u))
    (xs ys zs : List Symbol) :
    TM2.step table ⟨some (pc s),(none,v),frame p b (atom c::xs) ys zs⟩ =
      some ⟨some (pc u),(none,v),frame p b xs (atom c::ys)
        (token (score.index c).val ++ zs)⟩ := by
  have x (a : Symbol) : frame p b (a::xs) ys zs (p 0) = a::xs := by simp [frame]
  have y (a : Symbol) : update (frame p b (a::xs) ys zs) (p 0) xs (p 1) = ys := by simp [frame]
  have z (a : Symbol) :
      update (update (frame p b (a::xs) ys zs) (p 0) xs) (p 1) (a::ys) (p 2) = zs := by
    simp [frame]
  generalize atom c = a at h ⊢
  have small : (score.index c).val ≤ score.size := (score.index c).isLt.le
  cases a with
  | none =>
    simp only [TM2.step,installed,pack,TM2.stepAux,x,List.head?_cons,List.tail_cons,
      Option.isNone_some,Option.join_some,Option.isNone_none,Bool.cond_false,Bool.cond_true,
      emit,h,y,put_aux _ _ _ (fun _ => (score.index c).val) _ _ small,z,shift]
  | some val =>
    cases val <;>
      simp only [TM2.step,installed,pack,TM2.stepAux,x,List.head?_cons,List.tail_cons,
        Option.isNone_some,Option.join_some,Option.getD_some,Bool.cond_false,Bool.cond_true,
        emit,h,y,put_aux _ _ _ (fun _ => (score.index c).val) _ _ small,z,shift]

include installed in
theorem pack_run {q u : Q} {xs : List Cell} (h : Reads parse q xs u)
    (ys : List Symbol) (zs : List Cell) :
    Runs (TM2.step table) ⟨some (pc q),(none,v),frame p b (wire xs) ys (stack score zs)⟩
      ⟨some done,(none,v),frame p b [] ((wire xs).reverse ++ ys)
        (stack score (xs.reverse ++ zs))⟩ (xs.length+1) := by
  induction h generalizing ys zs with
  | nil q =>
    have x : frame p b [] ys (stack score zs) (p 0) = [] := by simp [frame]
    have same : update (frame p b [] ys (stack score zs)) (p 0) [] = frame p b [] ys (stack score zs) :=
      (congrArg (update (frame p b [] ys (stack score zs)) (p 0)) x.symm).trans (Function.update_eq_self ..)
    simp [Runs,TM2.step,installed,pack,TM2.stepAux,show wire [] = [] from rfl,x,same]
  | @cons q u t c xs hc rest ih =>
    simp only [wire_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [show xs.length+1+1 = 1+(xs.length+1) by omega]
    exact thenRun _ (n := 1) (pack_step p parse pc done table installed v b q u c hc _ _ _)
      (ih (atom c::ys) (c::zs))

end Boundary


noncomputable section
attribute [local instance] Row.lane_finite Row.label_finite
abbrev Lanes := Side Row.Lane
local instance laneEnum : Fintype Lanes := Fintype.ofFinite _
local instance positionEnum : Fintype Row.Address := Fintype.ofFinite _
local instance laneEq : DecidableEq Lanes := Classical.decEq _

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K Y C : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype C]

/-- The two dedicated ports are a phase bit and the current input.
Scratch space of all callees is disjoint from those and from the
persistent KV rights, one per actual head. -/
abbrev Tapes (net : Fin D → I4.LayerWeights d) (K : Type) :=
  Bank.Aux net Lanes (Fin 2 ⊕ K)
abbrev Body (D : ℕ) (Y : Type) := Stage D (Row.Address ⊕ (Fetch.PC ⊕ Y))
abbrev Loc (D : ℕ) (Y : Type) := Addr (Loop (Body D Y))
abbrev Op (net : Fin D → I4.LayerWeights d) (K Y C : Type) :=
  Driver.Code (Tapes net K) (Loop (Body D Y)) (CellStore C)

structure Program (net : Fin D → I4.LayerWeights d) (K Y C : Type) where
  init : CellStore C
  test : CellStore C → Bool
  beginLayer : Fetch.Kind → Y
  again : Option (Fin D) → Y
  commands : Y → Op net K Y C

local notation "A₀" => Tapes net K
local notation "P₀" => payloadPorts (Bank.scheduler : Fin 7 ↪ A₀)
local notation "E₀" => (Bank.operands : Fin 3 ↪ Ports A₀)
local notation "S₀" => (Bank.positions : Lanes ↪ Ports A₀)
local notation "U₀" => (Bank.work : (Fin 2 ⊕ K) ↪ Ports A₀)
local notation "a₀" => (Bank.location : Row.Address → Loc D Y)
local notation "a₁" => (Bank.layer : Fetch.PC ⊕ Y → Loc D Y)
local notation "b₀" => (Bank.event : A₀)
local notation "z₀" => (S₀ (Row.dst,true))

variable (cfg : Recognizer net) (p : Program net K Y C)

def firstPlan : Option (Fin D) :=
  match cfg.encoding with
  | .geometric _ => none
  | .none => if h : 0 < D then some ⟨0,h⟩ else none

def resumeAt (j : Option (Fin D)) : Fetch.PC ⊕ Y :=
  if j = firstPlan cfg then .inl .start else .inr (p.again j)

def positionProgram (pc : Row.Address) : Op net K Y C :=
  match cfg.encoding with
  | .geometric B => Row.instructions B (Row.fixedC cfg B) P₀ S₀ Bank.apartP a₀
      (Plan.label none 0) (FixedWindow.exitLabel false) pc
  | .none => Plan.noOffset z₀ (Plan.label (firstPlan cfg) 0)

def rowProgram : Fetch.PC ⊕ Y → Op net K Y C
  | .inl l => Fetch.code cfg b₀ (U₀ (.inl 0)) (U₀ (.inl 1)) (fun l => a₁ (.inl l))
      (fun k => a₁ (.inr (p.beginLayer k))) (FixedWindow.exitLabel false) l
  | .inr l => p.commands l

def bus := Bank.assemble Row.entry (resumeAt cfg p) p.init p.test
  (positionProgram cfg) (rowProgram cfg p)

def host := Plan.layout cfg (bus cfg p)
def deployed := Driver.machine cfg (host cfg p)

local notation "Z₀" => bus cfg p
local notation "R₀" => host cfg p
local notation "M₀" => deployed cfg p

omit [Fintype Y] [Fintype C] in
theorem free : (R₀).Free :=
  Bank.boot_free cfg Row.entry (resumeAt cfg p) p.init p.test _ _

theorem code_at (l : Y) : (M₀).m (a₁ (.inr l)) = p.commands l := rfl

theorem fetch_at (l : Fetch.PC) : (M₀).m (a₁ (.inl l)) =
    Fetch.code cfg b₀ (U₀ (.inl 0)) (U₀ (.inl 1)) (fun l => a₁ (.inl l))
      (fun k => a₁ (.inr (p.beginLayer k))) (FixedWindow.exitLabel false) l := rfl

theorem geometric_position (B : ℚ) (hB : 1 < B) (geo : cfg.encoding = .geometric B)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H)
    (v : CellStore C) (ambient : Ports A₀ → List Symbol) :
    positionTrace cfg P₀ S₀ (Row.dst,true) (a₀ Row.entry) (Plan.label none 0)
      (M₀).m (Row.coefficient B (Row.fixedC cfg B))
      (Row.quadraticCoefficient B (Row.fixedC cfg B) cfg.a) w H i v ambient := by
  refine Row.readyBank_runs cfg B hB geo P₀ S₀ Bank.apartP a₀ (Plan.label none 0)
    (FixedWindow.exitLabel false) (M₀).m ?_ w H i hi v ambient
  intro j
  change positionProgram cfg j = _
  unfold positionProgram
  rw [geo]

theorem first_entry (ha : 1 ≤ cfg.a) (w : List Bool) (H : ℕ) :
    let W := localWork (windowLength w H) (peak cfg.encoding w cfg.a H)
    let bank := masked w H 0 (R₀).counter (rawBank w (R₀).event (R₀).caches)
    ∃ t ≤ 130 * W, Runs (M₀).step (initList M₀ (windowInput w H))
      (readyBank P₀ (a₀ Row.entry) p.init bank (lengthArg cfg.encoding w+0+3)
        cfg.a 0 (precision cfg.encoding w cfg.a 1)) t := by
  intro W bank
  have fr := free cfg p
  let r := host cfg p
  obtain ⟨t,ht,run⟩ := first_ready cfg.encoding cfg.a r.slots r.event r.out r.initial
    r.caches r.order (.inl 0) r.loop fr.1 ha w H
  have e : base cfg.encoding w+1 = lengthArg cfg.encoding w+0+3 := by
    have := length_eq cfg.encoding w
    omega
  rw [e] at run
  let q := precision cfg.encoding w cfg.a 1
  obtain ⟨n,hn,go⟩ := dispatch_at r.slots r.event r.counter r.caches fr.2.1 fr.2.2.1
    (ctl 0) (jumpX r.first) (childPC (Body D Y)) (cellReg C) (M₀).m rfl (fun _ => rfl)
    w H cfg.a 0 q (lengthArg cfg.encoding w+0+3) p.init (rawBank w r.event r.caches)
    (fun _ => rfl) (cellSave p.init) (cellRegs p.init)
  refine ⟨t+n,?_,thenRun (M₀).step run go⟩
  have boot := start_bound w H cfg.encoding cfg.a ha
  have big : peak cfg.encoding w cfg.a H+2 ≤ W :=
    (Nat.le_pow (by decide : 0 < 2)).trans (work_floor w H cfg.encoding cfg.a).2
  have cost := overhead_le (windowLength w H) H 0 (peak cfg.encoding w cfg.a H)
    (by unfold windowLength eosRow; omega) (Nat.zero_le _)
  unfold overhead at cost
  unfold W at *
  omega


end

namespace Boundary
open PEJ3ScoreTape (Cell)
open PEJ3CacheValueProjection (CacheRow cacheCells)
open StoredFrames (wire)
open WindowAlphabet (score stack token put put_aux readLetter readLetter_aux)

variable {A L S : Type} [DecidableEq A] (p : Fin 3 ↪ Ports A)
    (table : Labels L → Stmt A L S) (v : S) (b : Ports A → List Symbol)

theorem reverse_pair (again done : Labels L)
    (inst : table again = reverseInstruction (p 1) (p 0) again done) (x y z : List Symbol) :
    Runs (TM2.step table) ⟨some again,(none,v),frame p b x y z⟩
      ⟨some done,(none,v),frame p b (y.reverse ++ x) [] z⟩ (y.length+1) := by
  have equal (l : Labels L) (u t : List Symbol) :
      transferConfig (p 1) (p 0) l v (update b (p 2) z) t u =
        (⟨some l,(none,v),frame p b u t z⟩ : Config A L S) := by
    unfold transferConfig
    congr 1
    funext k
    by_cases h : k = p 2
    · subst k; simp [frame,transferStacks]
    by_cases j : k = p 1
    · subst k; simp [frame,transferStacks]
    by_cases i : k = p 0
    · subst k; simp [frame,transferStacks]
    simp [frame,transferStacks,h,i,j]
  simpa only [equal] using reverseRuns table (p 1) (p 0) again done (by simp) inst v
    (update b (p 2) z) y x

/-- The left stack of CacheAt ends immediately before the end marker.
Its bottom is physical empty. Read backwards to a private scratch, then
rebuild the same left stack while writing one native token per cell.
Each record's own unary birth, including zero, is consumed on the tape. -/
theorem cache_left {k r : ℕ} (xs : List (CacheRow k r)) (tail : List Cell)
    (entry done : Labels L) (pc : State (k+r) → Labels L)
    (rev : table entry = reverseInstruction (p 1) (p 0) entry (pc (birth (k+r))))
    (inst : ∀ s, table (pc s) = pack p (record (k+r)) pc done s) :
    let cells := (cacheCells xs).reverse
    Runs (TM2.step table) ⟨some entry,(none,v),frame p b [] (wire cells) (stack score tail)⟩
      ⟨some done,(none,v),frame p b [] (wire cells) (stack score (cells++tail))⟩
      (2*(cacheCells xs).length+2) := by
  dsimp only
  have r₁ := reverse_pair p table v b _ _ rev [] (wire (cacheCells xs).reverse) (stack score tail)
  rw [wire_reverse,List.reverse_reverse,List.append_nil] at r₁
  have r₂ := pack_run p (record (k+r)) pc done table inst v b (legal_cache xs) [] tail
  rw [List.append_nil,← wire_reverse] at r₂
  have both := thenRun _ r₁ r₂
  rw [List.length_reverse,show (wire (cacheCells xs)).length = (cacheCells xs).length
      by simp [wire]] at both
  rw [show 2*(cacheCells xs).length+2 = (cacheCells xs).length+1+((cacheCells xs).length+1) by omega]
  simpa only [wire_reverse] using both

/-- Native-to-window output. Stop on the distinct endRows token. In
particular a stop inside a signed rational does not terminate this pass. -/
def spill (again done bad : Labels L) : Stmt A L S :=
  readLetter (p 0) score false fun
    | none => .goto (fun _ => bad)
    | some c => .push (p 1) (fun _ => atom c)
        (.goto (fun _ => if c = .endRows then done else again))

theorem spill_step (again done bad : Labels L)
    (inst : table again = spill p again done bad)
    (c : Cell) (xs : List Cell) (ys zs : List Symbol) :
    TM2.step table ⟨some again,(none,v),frame p b (stack score (c::xs)) ys zs⟩ =
      some ⟨some (if c = .endRows then done else again),(none,v),
        frame p b (stack score xs) (atom c::ys) zs⟩ := by
  have front : frame p b (stack score (c::xs)) ys zs (p 0) = stack score (c::xs) := by simp [frame]
  have second : update (frame p b (stack score (c::xs)) ys zs) (p 0) (stack score xs) (p 1) =
      ys := by simp [frame]
  have changes (x y x' y' : List Symbol) :
      update (update (frame p b x y zs) (p 0) x') (p 1) y' = frame p b x' y' zs := by
    funext k
    by_cases h : k = p 2
    · subst k; simp [frame]
    by_cases j : k = p 1
    · subst k; simp [frame]
    by_cases i : k = p 0
    · subst k; simp [frame]
    simp [frame,h,i,j]
  simp only [TM2.step,inst,spill,readLetter_aux _ _ _ _ _ _ _ front,
    Bool.false_eq_true,ite_false,List.head?_cons,List.tail_cons,TM2.stepAux,second,changes]

theorem spill_run (again done bad : Labels L) (inst : table again = spill p again done bad)
    (xs tail : List Cell) (endFree : Cell.endRows ∉ xs) (ys zs : List Symbol) :
    Runs (TM2.step table)
      ⟨some again,(none,v),frame p b (stack score (xs ++ .endRows :: tail)) ys zs⟩
      ⟨some done,(none,v),frame p b (stack score tail)
        (none :: (wire xs).reverse ++ ys) zs⟩ (xs.length+1) := by
  induction xs generalizing ys with
  | nil =>
    have last := spill_step p table v b again done bad inst .endRows tail ys zs
    rw [if_pos rfl] at last
    exact last
  | cons c xs ih =>
    simp only [List.mem_cons,not_or] at endFree
    have head := spill_step p table v b again done bad inst c (xs ++ .endRows :: tail) ys zs
    rw [if_neg (Ne.symm endFree.1)] at head
    simp only [List.cons_append,wire_cons,List.reverse_cons,List.append_assoc,
      List.length_cons]
    rw [show xs.length+1+1 = 1+(xs.length+1) by omega]
    exact thenRun _ (n := 1) head (ih endFree.2 (atom c::ys))


/-- A complete native result can be consumed without knowing its length.
The two nonempty tails are arbitrary. Both stacks on the receiving side
are in the order used by StoredFrames, with empty scratch on return. -/
theorem write_back (entry reverse done bad : Labels L)
    (read : table entry = spill p entry reverse bad)
    (replay : table reverse = reverseInstruction (p 1) (p 2) reverse done)
    (xs tail : List Cell) (endFree : Cell.endRows ∉ xs) (zs : List Symbol) :
    Runs (TM2.step table)
      ⟨some entry,(none,v),frame p b (stack score (xs ++ .endRows :: tail)) [] zs⟩
      ⟨some done,(none,v),frame p b (stack score tail) [] (wire xs ++ none::zs)⟩
      (2*xs.length+3) := by
  have first := spill_run p table v b _ _ _ read xs tail endFree [] zs
  have last := reverseRuns table (p 1) (p 2) reverse done (by simp) replay v
    (update b (p 0) (stack score tail)) (none :: (wire xs).reverse ++ []) zs
  simp only [List.append_nil,List.reverse_cons,List.reverse_reverse,List.append_assoc,
    List.singleton_append,List.length_cons,List.length_reverse] at last first
  have equal : (wire xs).length = xs.length := by simp [wire]
  rw [equal] at last
  rw [show 2*xs.length+3 = xs.length+1+(xs.length+1+1) by omega]
  exact thenRun _ first last

open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3ScoreTape (encodeWord)
theorem no_end (words : List RationalWord) :
    Cell.endRows ∉ words.flatMap encodeRational := by
  simp [encodeRational,encodeWord]

theorem end_code :
    wire [.endRows] = [none] ∧
    stack score [.endRows] = List.replicate 6 (some false) ++ [some true] ∧
    wire [.endRows] ≠ stack score [.endRows] := by decide

end Boundary

theorem asRun {α : Type} {f : α → Option α} {x y : α}
    (h : f x = some y) : Runs f x y 1 := h

namespace Fetch
open EntryMachine.RawEvent
variable {A L S : Type} {d D : ℕ} {net : Fin D → I4.LayerWeights d}

variable [DecidableEq A] (cfg : Recognizer net) (event : A) (tag dst : Ports A)
    (pc : PC → Labels L) (next : Kind → Labels L) (bad : Labels L)
    (table : Labels L → Stmt A L S)
    (installed : ∀ j, table (pc j) = code cfg event tag dst pc next bad j)
    (se : (Sum.inr event : Ports A) ≠ dst)
    (td : tag ≠ dst) (tw : tag ≠ .inl .word) (dw : dst ≠ .inl .word)
    (v : S)


def Delivered (cfg : Recognizer net) (dst : Ports A) (w : List Bool) (i : ℕ)
    (before after : Ports A → List Symbol) : Prop :=
  match rawAt w i with
  | some t => after dst = RawEmbedding.table cfg.embedding t
  | none => after = before

include installed se td tw dw in
theorem run_with_tag (te : tag ≠ .inr event) (w : List Bool) (i : ℕ)
    (b : Ports A → List Symbol) (h : pending event tag w i b)
    (empty : i < eosRow w → b dst = []) :
    ∃ after t, t ≤ 4 ∧
      Runs (TM2.step table) ⟨some (pc .start),(none,v),b⟩
        ⟨some (next (channel w i)),(none,v),after⟩ t ∧
      pending event tag w (i+1) after ∧ Delivered cfg dst w i b after ∧
      (∀ tok, rawAt w i = some tok → ∃ tail, after (.inr event) = tokenCode tok ++ tail) ∧
      ∀ k, k ≠ .inl .word → k ≠ .inr event → k ≠ tag → k ≠ dst → after k = b k := by
  obtain ⟨flag,word,bos⟩ := h
  cases i with
  | zero =>
    have first : TM2.step table ⟨some (pc .start),(none,v),b⟩ =
        some ⟨some (pc (.embed false)),(none,v),b⟩ := by
      simp [TM2.step,installed,code,TM2.stepAux,flag,phase]
    have run := emit cfg event tag dst pc next bad table installed se td v b 0 false []
      (bos rfl) (empty (by unfold eosRow; omega)) (by simp [flag,phase])
    have early : ¬ eosRow w ≤ 1 := by unfold eosRow; omega
    have init : channel w 0 = .raw false := by simp [channel,eosRow]
    rw [init]
    refine ⟨_,3,by decide,thenRun (TM2.step table) (asRun first) run,?_,?_,?_,?_⟩
    · simp [pending,phase,rawResult,early,Ne.symm tw,Ne.symm dw,word]
    · simp [Delivered,rawAt,prompt,rawResult,Ne.symm td]
    · intro tok he
      change some (0 : Fin 4) = some tok at he
      cases Option.some.inj he
      exact ⟨[],by simp [rawResult,Ne.symm te,se,bos rfl]⟩
    · intro k _ _ ht hd; simp [rawResult,ht,hd]
  | succ i =>
    by_cases late : eosRow w ≤ i+1
    · have step : TM2.step table ⟨some (pc .start),(none,v),b⟩ =
          some ⟨some (next .feedback),(none,v),b⟩ := by
        simp [TM2.step,installed,code,TM2.stepAux,flag,phase,late]
      rw [channel,if_pos late]
      refine ⟨b,1,by decide,step,?_,?_,?_,fun _ _ _ _ _ => rfl⟩
      · have above : eosRow w ≤ i+1+1 := by omega
        have old : w.length ≤ i := by unfold eosRow at late; omega
        simp [pending,flag,word,phase,late,above,List.drop_eq_nil_of_le old,
          List.drop_eq_nil_of_le (show w.length ≤ i+1 by omega)]
      · have r : rawAt w (i+1) = none := List.getElem?_eq_none (by rwa [prompt_length])
        simp [Delivered,r]
      · intro tok he
        have hr : rawAt w (i+1) = none := List.getElem?_eq_none (by rwa [prompt_length])
        rw [hr] at he
        cases he
    have h₀ := empty (by omega)
    have first : TM2.step table ⟨some (pc .start),(none,v),b⟩ =
        some ⟨some (pc .read),(none,v),b⟩ := by
      simp [TM2.step,installed,code,TM2.stepAux,flag,phase,late]
    simp only [Nat.succ_sub_one] at word
    by_cases inside : i < w.length
    · rw [List.drop_eq_getElem_cons inside,List.map_cons] at word
      have bit := step_bit table event (pc .read) (pc (.embed false)) (pc (.embed true)) bad
        (installed _) v b _ _ word
      let mid := update (update b (.inl .word) ((w.drop (i+1)).map some)) (.inr event)
        (tokenCode (bitToken w[i]) ++ (b (.inr event)).drop 2)
      have run := emit cfg event tag dst pc next bad table installed se td v mid (bitToken w[i]) false
        ((b (.inr event)).drop 2) (by simp [mid]) (by simp [mid,Ne.symm se,dw,h₀])
        (by simp [mid,te,tw,flag,phase])
      have early : ¬ eosRow w ≤ i+1+1 := by unfold eosRow; omega
      have raw : rawAt w (i+1) = some (bitToken w[i]) := by
        simp [rawAt,prompt,List.getElem?_append_left,inside,bitToken]
      simp only [channel,if_neg late,decide_eq_false early]
      refine ⟨_,4,by decide,thenRun (TM2.step table) (asRun first) (thenRun (TM2.step table) (asRun bit) run),?_,?_,?_,?_⟩
      · simp [pending,phase,rawResult,early,Ne.symm tw,Ne.symm dw,mid]
      · simp [Delivered,raw,rawResult,Ne.symm td]
      · intro tok he
        rw [raw] at he
        cases Option.some.inj he
        exact ⟨(b (.inr event)).drop 2,by simp [rawResult,mid,Ne.symm te,se]⟩
      · intro k hw he ht hd; simp [rawResult,mid,ht,hd,hw,he]
    · have eq : i = w.length := by unfold eosRow at late; omega
      subst i
      simp only [List.drop_length,List.map_nil] at word
      have eos := step_eos table event (pc .read) (pc (.embed false)) (pc (.embed true)) bad
        (installed _) v b word
      let mid := update b (.inr event) (tokenCode 3 ++ (b (.inr event)).drop 2)
      have run := emit cfg event tag dst pc next bad table installed se td v mid 3 true
        ((b (.inr event)).drop 2) (by simp [mid]) (by simp [mid,Ne.symm se,h₀])
        (by simp [mid,te,flag,phase])
      have raw : rawAt w (w.length+1) = some 3 := by simp [rawAt,prompt]
      have atEnd : channel w (w.length+1) = .raw true := by simp [channel,eosRow]
      rw [atEnd]
      refine ⟨_,4,by decide,thenRun (TM2.step table) (asRun first) (thenRun (TM2.step table) (asRun eos) run),?_,?_,?_,?_⟩
      · simp [pending,phase,rawResult,eosRow,Ne.symm tw,Ne.symm dw,mid,word,
          List.drop_eq_nil_of_le (Nat.le_succ w.length)]
      · simp [Delivered,raw,rawResult,Ne.symm td]
      · intro tok he
        rw [raw] at he
        cases Option.some.inj he
        exact ⟨(b (.inr event)).drop 2,by simp [rawResult,mid,Ne.symm te,se]⟩
      · intro k _ he ht hd; simp [rawResult,mid,ht,hd,he]

include installed se td tw dw in
theorem run (te : tag ≠ .inr event) (w : List Bool) (i : ℕ)
    (b : Ports A → List Symbol) (h : pending event tag w i b)
    (empty : i < eosRow w → b dst = []) :
    ∃ after t, t ≤ 4 ∧
      Runs (TM2.step table) ⟨some (pc .start),(none,v),b⟩
        ⟨some (next (channel w i)),(none,v),after⟩ t ∧
      pending event tag w (i+1) after ∧ Delivered cfg dst w i b after ∧
      ∀ k, k ≠ .inl .word → k ≠ .inr event → k ≠ tag → k ≠ dst → after k = b k := by
  obtain ⟨after,t,ht,r,ph,del,_,rest⟩ :=
    run_with_tag cfg event tag dst pc next bad table installed se td tw dw v te w i b h empty
  exact ⟨after,t,ht,r,ph,del,rest⟩

end Fetch

namespace Boundary
open PEJ3ScoreTape (Cell)
open StoredFrames (wire)
open WindowAlphabet (score stack token put put_aux readLetter readLetter_aux)
variable {A L S : Type} [DecidableEq A] (p : Fin 3 ↪ Ports A)
    (table : Labels L → Stmt A L S) (v : S) (b : Ports A → List Symbol)

/-- Reverse native cells as whole tokens. Reversing the bits within
a token would instead move its final true to the front. -/
def turn (src dst : Ports A) (again done : Labels L) : Stmt A L S :=
  readLetter src score false fun
    | none => .goto (fun _ => done)
    | some c => put dst score.size (fun _ => (score.index c).val) (.goto (fun _ => again))

theorem turn_run (src dst : Ports A) (ne : dst ≠ src) (again done : Labels L)
    (inst : table again = turn src dst again done) (xs ys : List Cell)
    (source : b src = stack score xs) (target : b dst = stack score ys) :
    Runs (TM2.step table) ⟨some again,(none,v),b⟩
      ⟨some done,(none,v),update (update b src []) dst (stack score (xs.reverse ++ ys))⟩
      (xs.length+1) := by
  induction xs generalizing ys b with
  | nil =>
    have back : update (update b src []) dst (stack score ys) = b := by
      change b src = [] at source
      rw [← source,Function.update_eq_self,← target,Function.update_eq_self]
    simp only [List.reverse_nil,List.nil_append,back]
    have same : update b src (stack score []) = b := by rw [← source,Function.update_eq_self]
    simp [Runs,TM2.step,inst,turn,readLetter_aux src score false _ _ _ _ source,same,TM2.stepAux]
  | cons x xs ih =>
    let u := update (update b src (stack score xs)) dst (stack score (x::ys))
    have first : TM2.step table ⟨some again,(none,v),b⟩ = some ⟨some again,(none,v),u⟩ := by
      simp only [TM2.step,inst,turn,readLetter_aux _ _ _ _ _ _ _ source,
        List.head?_cons,List.tail_cons,Bool.false_eq_true,ite_false,
        put_aux _ _ _ (fun _ => (score.index x).val) _ _ (score.index x).isLt.le,
        Function.update_of_ne ne,target,TM2.stepAux,u,stack_cons]
    have last := ih u (x::ys) (by simp [u,Ne.symm ne]) (by simp [u])
    have eq (a : List Symbol) : update (update u src []) dst a =
        update (update b src []) dst a := by
      funext i
      by_cases h : i = dst
      · subst i; simp
      by_cases f : i = src
      · subst i; simp [Ne.symm ne]
      simp [u,h,f]
    rw [eq] at last
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show xs.length+1+1 = 1+(xs.length+1) by omega]
    exact thenRun (TM2.step table) (asRun first) last

/-- p0 is the original wire, p1 and p2 are empty on entry.
The input is restored and the native right stack receives the
original order, above its existing tail. -/
theorem right {Q : Type} (parse : Q → Symbol → Cell × Q)
    (pc : Q → Labels L) (rev again done : Labels L)
    (dst : Ports A) (away : ∀ j, dst ≠ p j)
    (inst : ∀ s, table (pc s) = pack p parse pc rev s)
    (rewind : table rev = reverseInstruction (p 1) (p 0) rev again)
    (rotate : table again = turn (p 2) dst again done)
    {q u : Q} {xs : List Cell} (typed : Reads parse q xs u)
    (ys : List Cell) (target : b dst = stack score ys) :
    let initial := frame p b (wire xs) [] []
    Runs (TM2.step table) ⟨some (pc q),(none,v),initial⟩
      ⟨some done,(none,v),update initial dst (stack score (xs++ys))⟩
      (3*xs.length+3) := by
  intro initial
  have a := pack_run p parse pc rev table inst v b typed [] []
  simp only [List.append_nil,show stack score [] = [] by rfl] at a
  have r := reverse_pair p table v b rev again rewind [] (wire xs).reverse (stack score xs.reverse)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,show (wire xs).length = xs.length
      by simp [wire]] at r
  have g := turn_run table v (frame p b (wire xs) [] (stack score xs.reverse))
    (p 2) dst (away 2) again done rotate xs.reverse ys (by simp [frame])
      ((outside p b _ _ _ dst away).trans target)
  rw [List.reverse_reverse,List.length_reverse] at g
  simp only [frame,Function.update_idem] at g
  rw [show 3*xs.length+3 = xs.length+1+(xs.length+1)+(xs.length+1) by omega]
  exact thenRun _ (thenRun _ a r) g

end Boundary

namespace Boundary
open PEJ3ScoreTape (Cell)
open PEJ3CacheValueProjection (CacheRow cacheCells)
open WindowAlphabet (score stack put put_aux)
open StoredFrames (wire)

variable {A L S : Type} [DecidableEq A]

/-- Only applicable at the *right* port of the cache-end cursor.
At that port the next separator is an endRows, not a word stop.
The original stack, including its tail, is left alone. -/
def endCopy (src dst : Ports A) (next bad : Labels L) : Stmt A L S :=
  .peek src (fun v x => (x,v.2))
    (.branch (fun v => v.1 == some none)
      (.load (fun v => (none,v.2))
        (put dst score.size (fun _ => (score.index .endRows).val) (.goto (fun _ => next))))
      (.load (fun v => (none,v.2)) (.goto (fun _ => bad))))

theorem cache_end (src dst : Ports A) (ne : src ≠ dst) (pc next bad : Labels L)
    (table : Labels L → Stmt A L S) (inst : table pc = endCopy src dst next bad)
    (v : S) (b : Ports A → List Symbol) (tail : List Symbol) (old : List Cell)
    (fromEnd : b src = none :: tail) (space : b dst = stack score old) :
    let out := update b dst (stack score (.endRows::old))
    Runs (TM2.step table) ⟨some pc,(none,v),b⟩ ⟨some next,(none,v),out⟩ 1 ∧
    out src = none :: tail := by
  constructor
  · have aux := (score.index .endRows).isLt.le
    simp only [Runs,Function.iterate_one,Option.bind_some,TM2.step,inst,endCopy,TM2.stepAux,
      fromEnd,List.head?_cons,beq_self_eq_true,Bool.cond_true,
      put_aux _ _ _ (fun _ => (score.index .endRows).val) _ _ aux,space]
    rfl
  · exact (Function.update_of_ne ne _ _).trans fromEnd

namespace Tests
def lanes : Fin 3 ↪ Ports (Fin 3) := Function.Embedding.inr

def program : Labels (Fin 4) → Stmt (Fin 3) (Fin 4) Unit
  | .inr 0 => spill lanes (.inr 0) (.inr 1) (.inr 3)
  | .inr 1 => reverseInstruction (lanes 1) (lanes 2) (.inr 1) (.inr 2)
  | _ => .halt

def roundtrip (xs : List Cell) : Bool := Id.run do
  let b := frame lanes (fun _ => []) (stack score (xs ++ [.endRows,.origin])) [] [some false]
  let initial : Config (Fin 3) (Fin 4) Unit := ⟨some (.inr 0),(none,()),b⟩
  let tick := fun x : Option (Config (Fin 3) (Fin 4) Unit) => x.bind (TM2.step program)
  let some final := tick^[2*xs.length+3] (some initial) | return false
  return final.l == some (.inr 2) && final.stk (lanes 0) == stack score [.origin] &&
    final.stk (lanes 1) == [] && final.stk (lanes 2) == wire xs ++ [none,some false]

#guard roundtrip []
#guard roundtrip [.sign true,.stop,.sign false,.bit false,.bit true,.stop]
#guard wire [.stop] == wire [.endRows] && stack score [.stop] != stack score [.endRows]
#guard wire [.sign false] == wire [.bit false] && stack score [.sign false] != stack score [.bit false]
#guard record 2 (birth 2) none == (.stop,startWord 2 2 le_rfl)
end Tests
end Boundary

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K Y C : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype C]

local notation "P₀" => payloadPorts (Bank.scheduler : Fin 7 ↪ Tapes net K)
local notation "S₀" => (Bank.positions : Lanes ↪ Ports (Tapes net K))
variable (cfg : Recognizer net) (p : Program net K Y C)

/-- A bound chosen with the fixed positional subroutine. -/
def posCost : ℕ :=
  match cfg.encoding with
  | .none => 1
  | .geometric B => Row.coefficient B (Row.fixedC cfg B)

variable (w : List Bool) (H i : ℕ) (v : CellStore C) (bank : Ports (Tapes net K) → List Symbol)

theorem position_run (valid : cfg.Valid) (hk : cfg.k0 = 1) (hi : i < windowLength w H) :
    let n := lengthArg cfg.encoding w+i+3
    let q := precision cfg.encoding w cfg.a (i+1)
    let start := readyBank P₀ (Bank.location Row.entry : Loc D Y) v bank n cfg.a i q
    let atPlan := (Plan.label (firstPlan cfg) 0 : Loc D Y)
    ∃ (dest : Ports (Tapes net K) → List Symbol) (t : ℕ),
      t ≤ posCost cfg * localWork (windowLength w H) (peak cfg.encoding w cfg.a H) ∧
      Runs (deployed cfg p).step start (readyBank P₀ atPlan v dest n cfg.a i q) t ∧
      (readyBank P₀ atPlan v dest n cfg.a i q).stk = dest ∧
      dest (S₀ (Row.dst,true)) = offsetWire cfg w i ++ none :: start.stk (S₀ (Row.dst,true)) ∧
      ∀ j, (∀ u, j ≠ S₀ u) → dest j = start.stk j := by
  dsimp only
  cases h : cfg.encoding with
  | geometric B =>
    have hB : 1 < B := by simpa only [Recognizer.Valid,h] using valid
    obtain ⟨ref,dest,t,ev,run,ret,_,cap,_⟩ := geometric_position cfg p B hB h w H i hi v bank
    rw [← offsetWire_of_evaluate cfg w i ref ev] at ret
    have hp : firstPlan cfg = none := by simp [firstPlan,h]
    have cost : t ≤ Row.coefficient B (Row.fixedC cfg B) * localWork (windowLength w H) (Q cfg w H) :=
      cap.trans (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _
        (Nat.zero_lt_of_lt hi)).trans (Nat.le_add_right _ _)))
    have same := return_bank P₀ S₀ (Row.dst,true) Bank.apartP (Bank.location Row.entry : Loc D Y)
      (Plan.label none 0 : Loc D Y) v bank dest (w.length+i+3) cfg.a i
      (J5.rowPrecision cfg.a cfg.k0 w.length (i+1)) _ ret
    have width : peak (.geometric B) w cfg.a H = Q cfg w H := by
      unfold Q peak
      rw [hk,geom_precision]
    rw [hp,geom_length,← geom_precision]
    have pp : J5.rowPrecision cfg.a 1 w.length (i+1) = J5.rowPrecision cfg.a cfg.k0 w.length (i+1) := by rw [hk]
    rw [pp]
    refine ⟨dest,t,?_,?_,?_,ret.1,ret.2.1⟩
    · simpa only [posCost,h,width] using cost
    · rw [same]; exact run
    · rw [same]
  | none =>
    have installed : (bus cfg p).program (bus cfg p).positionStart = Plan.noOffset (S₀ (Row.dst,true)) (Plan.label (firstPlan cfg) 0 : Loc D Y) := by
      change positionProgram cfg Row.entry = _
      unfold positionProgram
      rw [h]
    obtain ⟨run,_⟩ := Plan.none_ready cfg h (bus cfg p) (S₀ (Row.dst,true)) (Bank.apartP _) (Plan.label (firstPlan cfg) 0 : Loc D Y) installed w i v bank
    let start := readyBank P₀ (Bank.location Row.entry : Loc D Y) v bank
      (lengthArg cfg.encoding w+i+3) cfg.a i (precision cfg.encoding w cfg.a (i+1))
    let wire := offsetWire cfg w i
    let dest := update start.stk (S₀ (Row.dst,true)) (wire ++ none :: start.stk (S₀ (Row.dst,true)))
    have eq : wire = StoredFrames.wire (PEJ3CacheRoundCodes.encodeRational
        (PEJ5FramedRowAndCache.fractionOf
          ((position cfg w).referenceOffset cfg.a 1 (lengthArg cfg.encoding w) i))) := by
      simp [wire,offsetWire,position,h,PEJ5FramedOnlineEvaluator.Position.referenceOffset,
        PEJ5FramedOnlineEvaluator.Position.offset]
    rw [← eq] at run
    let lanes : Unit ↪ Ports (Tapes net K) := ⟨fun _ => (S₀ (Row.dst,true)),fun _ _ _ => rfl⟩
    have r : returned lanes () wire start.stk dest :=
      ⟨Function.update_self ..,fun j ne => Function.update_of_ne (ne ()) _ _,
        fun _ => ⟨wire,Function.update_self ..⟩⟩
    have same := return_bank P₀ lanes () (fun _ j => Bank.apartP _ j)
      (Bank.location Row.entry : Loc D Y) (Plan.label (firstPlan cfg) 0 : Loc D Y) v bank dest
      (lengthArg cfg.encoding w+i+3) cfg.a i (precision cfg.encoding w cfg.a (i+1)) wire r
    rw [← h]
    refine ⟨dest,1,?_,run,?_,Function.update_self ..,fun j hj => Function.update_of_ne (hj _) _ _⟩
    · have hc : posCost cfg = 1 := by simp [posCost,h]
      rw [hc,one_mul]
      exact (Nat.zero_lt_of_lt hi).trans_le (work_floor w H cfg.encoding cfg.a).1
    · rw [same]

local notation "E₀" => (Bank.operands : Fin 3 ↪ Ports (Tapes net K))
local notation "U₀" => (Bank.work : (Fin 2 ⊕ K) ↪ Ports (Tapes net K))

def denominatorCost : ℕ :=
  let f := divisors cfg (firstPlan cfg)
  (PEJ5FramedRowAndCache.fractionOf (1/f.1/f.2)).denominator.length

theorem plan_run (hi : i < windowLength w H) (blank : bank (E₀ 1) = []) :
    let f := divisors cfg (firstPlan cfg)
    let q := precision cfg.encoding w cfg.a (i+1)
    let start := readyBank P₀ (Plan.label (firstPlan cfg) 0 : Loc D Y) v bank
      (lengthArg cfg.encoding w+i+3) cfg.a i q
    let result := ScaleReady.preparedBank E₀ start.stk q f.1 f.2
    ∃ t ≤ (40+2*denominatorCost cfg) * localWork (windowLength w H) (peak cfg.encoding w cfg.a H),
      Runs (deployed cfg p).step start ⟨some (Bank.layer (.inl Fetch.PC.start)),(none,v),result⟩ t := by
  intro f q start result
  let j := firstPlan cfg
  let z := bus cfg p
  have clear : start.stk (E₀ 1) = [] := by
    have ne (l : Fin 7) : E₀ 1 ≠ P₀ l := Ne.symm (Bank.sep l 1)
    simp [start,readyBank,atRow,UnaryProduct.config,StoredFrames.atField,StoredFrames.tapes,ne,blank]
  obtain ⟨code,frame⟩ := Plan.installed cfg z j
  obtain ⟨⟨t,cap,run⟩,_⟩ := ScaleReady.prepare P₀ E₀ Bank.sep
    (label j 0) (label j 1) (label j 2) (sub (Row.Address ⊕ (Fetch.PC ⊕ Y)) j)
    (label j 3) (label j 4) (label j 5) (label j 6) (label j 7)
    (jumpX (.inr (z.resume j))) (cellReg C) (deployed cfg p).m f.1 f.2
    rfl code frame v (cellSave v) ((cellReg C).symm_apply_eq.mpr (cellRegs v).symm)
    bank (lengthArg cfg.encoding w+i+3) cfg.a i q clear
  have back : jumpX (.inr (z.resume j)) =
      (Bank.layer (.inl Fetch.PC.start) : Loc D Y) := by
    have e : resumeAt cfg p j = .inl .start := if_pos rfl
    change Bank.layer (resumeAt cfg p j) = _
    rw [e]
  rw [back] at run
  refine ⟨t,?_,run⟩
  let J := windowLength w H
  let Qm := peak cfg.encoding w cfg.a H
  let W := localWork J Qm
  have hq : q ≤ Qm := Nat.mul_le_mul_left _ (Nat.add_le_add_left hi _)
  have baseBound := overhead_le J H q Qm (by unfold J windowLength eosRow; omega) hq
  unfold overhead at baseBound
  have full : (ScaleReady.budget q f.1 f.2).denominator.length = denominatorCost cfg+q := by
    rw [ScaleReady.budget,NoPEBudgetMachine.dyadicWord,PEJ3FramedHeadBitTime.Precision.shift_length]
    rfl
  have small : q ≤ (ScaleReady.budget q 1 1).denominator.length := by
    rw [ScaleReady.budget,NoPEBudgetMachine.dyadicWord,PEJ3FramedHeadBitTime.Precision.shift_length]
    omega
  rw [full] at cap
  have plus : 2*denominatorCost cfg ≤ 2*denominatorCost cfg * W :=
    Nat.le_mul_of_pos_right _ ((Nat.zero_lt_of_lt hi).trans_le (work_floor w H cfg.encoding cfg.a).1)
  change t ≤ (40+2*denominatorCost cfg)*W
  rw [add_mul]
  unfold W at *
  omega

end

/-- No effect on ambient stacks away from the seven scheduling ports. -/
theorem ambient_cell {A L S : Type} [DecidableEq A] (ports : Fin 7 ↪ Ports A) (pc : Labels L)
    (v : S) (b : Ports A → List Symbol) (n a i q : ℕ) (j : Ports A)
    (outside : ∀ u, j ≠ ports u) : (readyBank ports pc v b n a i q).stk j = b j := by
  simp [readyBank,atRow,UnaryProduct.config,StoredFrames.atField,StoredFrames.tapes,outside]

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K Y C : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype C]


local notation "P₀" => payloadPorts (Bank.scheduler : Fin 7 ↪ (Tapes net K))
local notation "E₀" => (Bank.operands : Fin 3 ↪ Ports (Tapes net K))
local notation "S₀" => (Bank.positions : Lanes ↪ Ports (Tapes net K))
local notation "U₀" => (Bank.work : (Fin 2 ⊕ K) ↪ Ports (Tapes net K))

variable (cfg : Recognizer net) (p : Program net K Y C)

variable (w : List Bool) (H i : ℕ) (v : CellStore C) (bank : Ports (Tapes net K) → List Symbol)

def entryFactor := posCost cfg + (40+2*denominatorCost cfg)

theorem ready_to_fetch (valid : cfg.Valid) (hk : cfg.k0 = 1) (hi : i < windowLength w H)
    (blank : bank (E₀ 1) = []) :
    let n := lengthArg cfg.encoding w+i+3
    let q := precision cfg.encoding w cfg.a (i+1)
    let source := readyBank P₀ ((Bank.location : Row.Address → Loc D Y) Row.entry) v bank n cfg.a i q
    let f := divisors cfg (firstPlan cfg)
    ∃ (dest : Ports (Tapes net K) → List Symbol) (t : ℕ), t ≤ entryFactor cfg * localWork (windowLength w H) (peak cfg.encoding w cfg.a H) ∧
      Runs (deployed cfg p).step source ⟨some ((Bank.layer : Fetch.PC ⊕ Y → Loc D Y) (.inl .start)),(none,v),
        ScaleReady.preparedBank E₀ dest q f.1 f.2⟩ t ∧
      dest (S₀ (Row.dst,true)) = offsetWire cfg w i ++ none :: source.stk (S₀ (Row.dst,true)) ∧
      ∀ j, (∀ u, j ≠ S₀ u) → dest j = source.stk j := by
  intro n q source f
  obtain ⟨dest,t,tc,go,same,offset,rest⟩ := position_run cfg p w H i v bank valid hk hi
  have clear : dest (E₀ 1) = [] :=
    (rest _ (fun u => Ne.symm (Bank.apartE u 1))).trans
      ((ambient_cell P₀ ((Bank.location : Row.Address → Loc D Y) Row.entry) v bank n cfg.a i q (E₀ 1)
        (fun j => Ne.symm (Bank.sep j 1))).trans blank)
  obtain ⟨s,sc,finish⟩ := plan_run cfg p w H i v dest hi clear
  rw [same] at finish
  exact ⟨dest,t+s,by rw [entryFactor,add_mul]; exact Nat.add_le_add tc sc,
    thenRun _ go finish,offset,rest⟩

/-- Slots read by the prompt scanner are pairwise disjoint from
the scheduled width, position scratch, tolerance and KV banks. -/
def PreparedAt (cfg : Recognizer net) (w : List Bool) (i : ℕ)
    (before after : Ports (Tapes net K) → List Symbol) : Prop :=
  let f := divisors cfg (firstPlan cfg)
  let q := precision cfg.encoding w cfg.a (i+1)
  let tau := ScaleReady.budget q f.1 f.2
  after (S₀ (Row.dst,true)) = offsetWire cfg w i ++ none :: before (S₀ (Row.dst,true)) ∧
  after (P₀ 5) = (PEJ3WeightEncode.encode q).map some ∧
  after (P₀ 6) = (PEJ3WeightEncode.encode i).map some ∧
  after (E₀ 0) = ScaleReady.signedOrigin tau.numerator ++ before (E₀ 0) ∧
  after (E₀ 1) = tau.denominator.map some ∧
  after (E₀ 2) = SchedulerFrames.pack true tau.denominator (before (E₀ 2)) ∧
  (∀ h, after (.inr (Bank.cache h)) = before (.inr (Bank.cache h))) ∧
  (∀ k, after (U₀ (.inr k)) = before (U₀ (.inr k))) ∧
  after (.inr Bank.counter) = before (.inr Bank.counter) ∧
  ∀ j, after (P₀ j) =
    (readyBank P₀ ((Bank.location : Row.Address → Loc D Unit) Row.entry) () before
      (lengthArg cfg.encoding w+i+3) cfg.a i q).stk (P₀ j)

theorem launch (carried : eosRow w ≤ i → ∃ tail, bank (.inr Bank.event) = RawEvent.tokenCode 3 ++ tail)
    (valid : cfg.Valid) (hk : cfg.k0 = 1) (hi : i < windowLength w H)
    (blank : bank (E₀ 1) = []) (pend : Fetch.pending (Bank.event : Tapes net K) (U₀ (.inl 0)) w i bank)
    (empty : i < eosRow w → bank (U₀ (.inl 1)) = []) :
    let n := lengthArg cfg.encoding w+i+3
    let q := precision cfg.encoding w cfg.a (i+1)
    let source := readyBank P₀ ((Bank.location : Row.Address → Loc D Y) Row.entry) v bank n cfg.a i q
    let b := (Bank.layer : Fetch.PC ⊕ Y → Loc D Y) (.inr (p.beginLayer (Fetch.channel w i)))
    ∃ (after : Ports (Tapes net K) → List Symbol) (t : ℕ), t ≤ (entryFactor cfg + 4)*localWork (windowLength w H) (peak cfg.encoding w cfg.a H) ∧
      Runs (deployed cfg p).step source ⟨some b,(none,v),after⟩ t ∧
      PreparedAt cfg w i bank after ∧ Fetch.pending (Bank.event : Tapes net K) (U₀ (.inl 0)) w (i+1) after ∧
      (∃ tail, after (.inr Bank.event) = RawEvent.tokenCode ((rawAt w i).getD 3) ++ tail) ∧
      (match rawAt w i with
        | some t => after (U₀ (.inl 1)) = RawEmbedding.table cfg.embedding t
        | none => after (U₀ (.inl 1)) = bank (U₀ (.inl 1))) := by
  intro n q source b
  obtain ⟨dest,t,tc,prep,offset,rest⟩ := ready_to_fetch cfg p w H i v bank valid hk hi blank
  let f := divisors cfg (firstPlan cfg)
  let mid := ScaleReady.preparedBank E₀ dest q f.1 f.2
  have on (j : Ports (Tapes net K)) (off : ∀ u, j ≠ S₀ u) (sep : ∀ u, j ≠ P₀ u) :
      dest j = bank j := (rest _ off).trans (ambient_cell _ _ _ _ _ _ _ _ _ sep)
  have kept (j : Ports (Tapes net K)) (e : ∀ u, j ≠ E₀ u) : mid j = dest j := by
    simp [mid,ScaleReady.preparedBank,e]
  have passthrough (j : Ports (Tapes net K)) (e : ∀ u, j ≠ E₀ u)
      (off : ∀ u, j ≠ S₀ u) (sep : ∀ u, j ≠ P₀ u) : mid j = bank j :=
    (kept j e).trans (on j off sep)
  have aux (k : Fin 2 ⊕ K) : mid (U₀ k) = bank (U₀ k) :=
    passthrough _ (by intros u h; cases h) (by intros u h; cases h) (by intros u h; cases h)
  have word : mid (.inl .word) = bank (.inl .word) :=
    passthrough _ (by intros u h; cases h) (by intros u h; cases h) (by intros u h; cases h)
  have event : mid (.inr (Bank.event : Tapes net K)) = bank (.inr (Bank.event : Tapes net K)) :=
    passthrough _ (by intros u h; cases h) (by intros u h; cases h) (by intros u h; cases h)
  have phase : Fetch.pending (Bank.event : Tapes net K) (U₀ (.inl 0)) w i mid :=
    ⟨(aux _).trans pend.1,word.trans pend.2.1,fun h => event.trans (pend.2.2 h)⟩
  obtain ⟨after,s,sc,run,pend',input,tagged,fr⟩ := Fetch.run_with_tag cfg (Bank.event : Tapes net K) (U₀ (.inl 0)) (U₀ (.inl 1))
    (fun l => (Bank.layer : Fetch.PC ⊕ Y → Loc D Y) (.inl l)) (fun k => (Bank.layer : Fetch.PC ⊕ Y → Loc D Y) (.inr (p.beginLayer k))) (FixedWindow.exitLabel false)
    (deployed cfg p).m (fetch_at cfg p) (by intro e; cases e) (by simp) (by intro e; cases e)
    (by intro e; cases e) v (by intro e; cases e) w i mid phase (fun h => (aux _).trans (empty h))
  refine ⟨after,t+s,?_,thenRun _ prep run,?_,pend',?_,?_⟩
  · have low := (Nat.zero_lt_of_lt hi).trans_le (work_floor w H cfg.encoding cfg.a).1
    rw [add_mul]
    exact Nat.add_le_add tc (sc.trans (Nat.le_mul_of_pos_right _ low))
  · have extra (u : Fin 3) : dest (E₀ u) = bank (E₀ u) :=
      on _ (fun j => Ne.symm (Bank.apartE j u)) (fun j => Ne.symm (Bank.sep j u))
    have e (u : Fin 3) : after (E₀ u) = mid (E₀ u) :=
      fr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    have sch (u : Fin 7) : after (P₀ u) = source.stk (P₀ u) :=
      (fr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans
        ((kept _ (Bank.sep u)).trans (rest _ (fun j => Ne.symm (Bank.apartP j u))))
    have idx := readyBank_words P₀ ((Bank.location : Row.Address → Loc D Y) Row.entry) v bank n cfg.a i q
    refine ⟨?_,(sch 5).trans idx.2,(sch 6).trans idx.1,?_,?_,?_,?_,?_,?_,sch⟩
    · exact (fr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans
        ((kept _ (Bank.apartE _)).trans (offset.trans (by rw [ambient_cell _ _ _ _ _ _ _ _ _ (Bank.apartP _)])))
    · rw [e]; simp [mid,ScaleReady.preparedBank,extra,q,f]
    · rw [e]; simp [mid,ScaleReady.preparedBank,q,f]
    · rw [e]; simp [mid,ScaleReady.preparedBank,extra,q,f]
    · intro h
      exact (fr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans
        (passthrough _ (by intros u h; cases h) (by intros u h; cases h) (by intros u h; cases h))
    · intro k
      exact (fr _ (by intro h; cases h) (by intro h; cases h) (by simp) (by simp)).trans (aux _)
    · exact (fr _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans
        (passthrough _ (by intros u h; cases h) (by intros u h; cases h) (by intros u h; cases h))
  · cases hw : rawAt w i with
    | some tok => exact tagged tok hw
    | none =>
      have late : eosRow w ≤ i := by
        have outside : (prompt w).length ≤ i := List.getElem?_eq_none_iff.mp hw
        rwa [prompt_length] at outside
      unfold Fetch.Delivered at input
      rw [hw] at input
      change after = mid at input
      rw [input,event]
      exact carried late
  · unfold Fetch.Delivered at input
    cases hr : rawAt w i with
    | none =>
      rw [hr] at input
      change after = mid at input
      rw [input]
      exact aux _
    | some tok =>
      rw [hr] at input
      exact input


/-- The entry does not assume a prepared row. Its last configuration
is immediately before the positional addition to the literal BOS vector.
The caches have precisely the initial right marker, and all common work
ports are still empty. -/
theorem from_input (valid : cfg.Valid) (hk : cfg.k0 = 1) (ha : 1 ≤ cfg.a) :
    let r := host cfg p
    let initial := masked w H 0 r.counter (rawBank w r.event r.caches)
    let W := localWork (windowLength w H) (peak cfg.encoding w cfg.a H)
    ∃ (after : Ports (Tapes net K) → List Symbol) (t : ℕ),
      t ≤ (130 + (entryFactor cfg + 4))*W ∧
      Runs (deployed cfg p).step (initList (deployed cfg p) (windowInput w H))
        ⟨some (Bank.layer (.inr (p.beginLayer (.raw false)))),(none,p.init),after⟩ t ∧
      PreparedAt cfg w 0 initial after ∧
      Fetch.pending Bank.event (U₀ (.inl 0)) w 1 after ∧
      after (U₀ (.inl 1)) = RawEmbedding.table cfg.embedding 0 ∧
      (∀ h, after (.inr (Bank.cache h)) = [none]) ∧ (∀ k, after (U₀ (.inr k)) = []) := by
  intro r initial W
  let chain := (Bank.cache : FixedWindow.HeadIndex net ↪ Tapes net K)
  have out : r.event ∉ r.caches := by
    rw [show r.caches = FixedWindow.headPorts net chain from rfl,
        FixedWindow.mem_headPorts_iff]
    rintro ⟨u,e⟩
    cases e
  have peek (j : Tapes net K) (away : j ≠ r.counter) :
      initial (.inr j) =
        FixedWindow.bootPayload r.event r.caches j := by
    have ne : (Sum.inr j : Ports (Tapes net K)) ≠ .inr r.counter := Sum.inr_injective.ne away
    unfold initial masked
    rw [Function.update_of_ne ne]
    rfl
  have look := FixedWindow.bootPayload_lookup r.event r.caches
    (FixedWindow.headPorts_nodup net chain) out
  have clear (j : Tapes net K) (away : j ≠ r.counter) (event : j ≠ r.event)
      (other : ∀ u, chain u ≠ j) : initial (.inr j) = [] := by
    rw [peek _ away,look,if_neg event,if_neg]
    exact fun m => (FixedWindow.mem_headPorts_iff net chain j).mp m |>.elim fun h e => other h e
  have work (k : Fin 2 ⊕ K) : initial (U₀ k) = [] :=
    clear (.inr (.inr (.inr (.inr (.inr k))))) (by intro h; cases h)
      (by intro h; cases h) (by intro u h; cases h)
  have clean : initial (E₀ 1) = [] :=
    clear (.inr (.inl 1)) (by intro h; cases h) (by intro h; cases h) (by intro u h; cases h)
  have phase : Fetch.pending r.event (U₀ (.inl 0)) w 0 initial := by
    refine ⟨work _,by simp [initial,masked,rawBank,tapeContents],fun _ => ?_⟩
    rw [peek _ (by intro h; cases h),look,if_pos rfl]
    rfl
  obtain ⟨t,tc,a⟩ := first_entry cfg p ha w H
  obtain ⟨after,s,sc,b,live,pending,_,bos⟩ := launch cfg p w H 0 p.init initial
    (by unfold eosRow; intros; omega) valid hk
    (by unfold windowLength eosRow; omega) clean phase (fun _ => work _)
  rw [show Fetch.channel w 0 = .raw false by simp [Fetch.channel,eosRow]] at b
  refine ⟨after,t+s,by rw [add_mul]; exact Nat.add_le_add tc sc,
    thenRun _ a b,live,pending,bos,?_,fun k => (live.2.2.2.2.2.2.2.1 k).trans (work _)⟩
  intro h
  rw [live.2.2.2.2.2.2.1 h,peek _ (by intro e; cases e)]
  exact FixedWindow.bootPayload_cache _ _ (FixedWindow.headPorts_nodup net chain) out
    (FixedWindow.headPorts_mem net chain h)

end

namespace Return
open PEJ5StoredRowReturn
open PEJ3ScoreTape (Cursor)
open PEJ5FramedRowAndCache (HiddenAt)
open StoredFrames (wire)
open Comparison (c₁ c₂)

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]

/-- Scan, comparison, cache left halves and per-layer private work
are disjoint by construction. The last summand is for the layer routines. -/
abbrev Extra (net : Fin D → I4.LayerWeights d) (K : Type) :=
  (Fin 4 ⊕ Fin 6) ⊕ FixedWindow.HeadIndex net ⊕ K
abbrev Pool (net : Fin D → I4.LayerWeights d) (K : Type) := Tapes net (Extra net K)
abbrev Reg (θ : ℚ) (V : Type) := Comparison.Core (Comparison.Scratch (c₁ θ) (c₂ θ) V)

def fields (net : Fin D → I4.LayerWeights d) (K : Type) : Fin 4 ↪ Ports (Pool net K) :=
  ⟨fun i => Bank.work (.inr (.inl (.inl i))), fun _ _ h =>
    Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Bank.work.injective h)))⟩

def productsAt (net : Fin D → I4.LayerWeights d) (K : Type) : Fin 6 ↪ Ports (Pool net K) :=
  ⟨fun i => Bank.work (.inr (.inl (.inr i))), fun _ _ h =>
    Sum.inr.inj (Sum.inl.inj (Sum.inr.inj (Bank.work.injective h)))⟩

def left (net : Fin D → I4.LayerWeights d) (K : Type) (h : FixedWindow.HeadIndex net) :
    Ports (Pool net K) := Bank.work (.inr (.inr (.inl h)))

def addresses (D d : ℕ) (Y : Type) : Block d ↪ Loc D (Block d ⊕ Y) where
  toFun k := Bank.layer (.inr (.inl k))
  inj' := by
    intro i j e
    simpa [Bank.layer,jumpX,reach,FixedWindow.rowLabel,FixedWindow.row,PEJ5WindowMachineTime.RowPrecisionMachine.Installed.resume,here] using e

structure BodyCode (cfg : Recognizer net) (K Y V : Type) where
  init : V
  start : Fetch.Kind → Y
  resume : Option (Fin D) → Y
  code : Y → Op net (Extra net K) (Block d ⊕ Y) (Reg cfg.threshold V)

variable (cfg : Recognizer net) (body : BodyCode cfg K Y V)
local notation "u₀" => fields net K
local notation "cmp₀" => productsAt net K
local notation "addr" => addresses D d Y

def install : Program net (Extra net K) (Block d ⊕ Y) (Reg cfg.threshold V) where
  init := saved cfg.threshold body.init false
  test := Comparison.test
  beginLayer k := .inr (body.start k)
  again j := .inr (body.resume j)
  commands := Sum.elim (blockCode cfg u₀ cmp₀ Bank.event addr) body.code

theorem installed_at (j : Block d) :
    (deployed cfg (install cfg body)).m (addr j) =
      blockCode (Y := V) cfg u₀ cmp₀ Bank.event addr j := rfl

def resident {i : ℕ} (w : List Bool) (x : Prefix net i)
    (b : Ports (Pool net K) → List Symbol) : Prop :=
  Fetch.pending Bank.event (Bank.work (.inl 0)) w i b ∧
  (eosRow w ≤ i → ∃ tail, b (.inr Bank.event) = RawEvent.tokenCode 3 ++ tail) ∧
  b (Bank.operands 1) = [] ∧ b (Bank.work (.inl 1)) = [] ∧
  ∀ j h, OnStacks b (left net K ⟨j,h⟩) (.inr (Bank.cache ⟨j,h⟩)) (x.live.caches j h)

def inv (w : List Bool) {i : ℕ} (x : Prefix net i) (v : Comparison.Store cfg.threshold V)
    (b : Ports (Pool net K) → List Symbol) : Prop :=
  v = saved cfg.threshold body.init x.accepted ∧ resident w x b ∧
  ∃ (src fresh : Cursor) (value : Fin d → ℚ) (tail : List Symbol),
    x.live.hidden = some src ∧ HiddenAt src value ∧ HiddenAt fresh value ∧ fresh.left = [] ∧
    b (u₀ 3) = wire fresh.right ++ tail ∧ wire fresh.right = feedbackFrame src

def returned (w : List Bool) {i : ℕ} (x : Prefix net i)
    (src : Cursor) (b : Ports (Pool net K) → List Symbol) : Prop :=
  x.live.hidden = some src ∧ resident w x b ∧
  b (u₀ 0) = wire src.right ∧ b (u₀ 1) = [] ∧ b (u₀ 2) = [] ∧
  ∀ j, b (cmp₀ j) = []

variable (w : List Bool) (H : ℕ) {i : ℕ} (prev : Prefix net i) (next : Prefix net (i+1))
    (v : Cursor) (b : Ports (Pool net K) → List Symbol)

omit [Fintype K] [Fintype Y] [Fintype V] in
theorem keep_control (h : resident w next b) (x : Cursor) :
    resident w next (installFeedback (u₀ 3) x b) := by
  obtain ⟨pend,ev,empty,raw,cache⟩ := h
  have same (j : Ports (Pool net K)) (e : j ≠ u₀ 3) : installFeedback (u₀ 3) x b j = b j :=
    PEJ5StoredRowReturn.untouched (u₀ 3) x b j e
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Fetch.pending
    rw [same _ (by intro h; cases h),same _ (by intro h; cases h),same _ (by intro h; cases h)]
    exact pend
  · rw [same _ (by intro h; cases h)]; exact ev
  · exact (same _ (by intro h; cases h)).trans empty
  · exact (same _ (by intro h; cases h)).trans raw
  · intro j l
    exact (cache j l).keep (u₀ 3) x (by intro h; cases h) (by intro h; cases h)


/-- For a zero-layer decoder the new hidden field comes straight from
the addition at the input. No last-layer rounding is available to bound
it. Allow one field width per position in this case. -/
def readLimit (D J Q : ℕ) := if D = 0 then J * bits J Q else bits J Q

theorem readLimit_le {D J Q : ℕ} (hj : 1 ≤ J) : readLimit D J Q ≤ localWork J Q := by
  have step : bits J Q ≤ bits J Q ^ 5 := Nat.le_pow (by decide)
  have cap : J * bits J Q ≤ localWork J Q :=
    (Nat.mul_le_mul_left J step).trans (Nat.le_add_right _ _)
  unfold readLimit
  split
  · exact cap
  · exact (Nat.le_mul_of_pos_left _ hj).trans cap

theorem bits_le_readLimit {D J Q : ℕ} (hj : 1 ≤ J) : bits J Q ≤ readLimit D J Q := by
  unfold readLimit
  split
  · exact Nat.le_mul_of_pos_left _ hj
  · exact le_rfl

theorem raw_width_cost {D J Q len width : ℕ} (hj : 1 ≤ J)
    (bound : len ≤ width * readLimit D J Q) (C : ℕ) :
    6*(len+1) + 7*len + 3*C + 30 ≤ (13*width+3*C+36) * localWork J Q := by
  have low : 1 ≤ localWork J Q := by
    have u : 1 ≤ bits J Q := by unfold bits; omega
    exact u.trans ((bits_le_readLimit (D := D) hj).trans (readLimit_le hj))
  have cap := bound.trans (Nat.mul_le_mul_left width (readLimit_le hj))
  have scaled := Nat.le_mul_of_pos_right (3*C+36) low
  rw [add_mul,add_mul,Nat.mul_assoc 13]
  rw [add_mul] at scaled
  omega

def endFactor (width : ℕ) := costFactor d width (c₁ cfg.threshold+c₂ cfg.threshold)

/-- The field entry sees exactly the stack returned by the emitter.
The threshold operands are not arguments. The second trace exhibits
the deadline gate on the very configuration returned by the first. -/
theorem finish (valid : cfg.Valid) (hi : i < windowLength w H)
    (pre : prefixRun cfg w i = some prev) (step : Schedule145.step cfg w prev = some next)
    (data : returned w next v b) (tag : ∃ tail,
      b (.inr Bank.event) = RawEvent.tokenCode ((rawAt w i).getD 3) ++ tail)
    (width : ℕ) (size : frameWidth v ≤ width * readLimit D (windowLength w H) (peak cfg.encoding w cfg.a H)) :
    let r := host cfg (install cfg body)
    let n := lengthArg cfg.encoding w+i+3
    let q := precision cfg.encoding w cfg.a (i+1)
    let src := readyBank (payloadPorts r.slots) (field (scans addr) none 0)
      (saved cfg.threshold body.init prev.accepted) (masked w H i r.counter b) n cfg.a i q
    let out := installFeedback (u₀ 3) v b
    let endState := saved cfg.threshold body.init next.accepted
    let mid := readyBank (payloadPorts r.slots) (if eosRow w ≤ i+1 then ctl (X := Body D (Block d ⊕ Y)) 1 else ctl 2)
      endState (masked w H i r.counter out) n cfg.a i q
    (∃ t ≤ endFactor cfg width * localWork (windowLength w H) (peak cfg.encoding w cfg.a H),
      Runs (deployed cfg (install cfg body)).step src mid t) ∧
    inv cfg body w next endState out ∧
    (eosRow w ≤ i+1 → r.test endState = next.accepted) ∧
    Runs (deployed cfg (install cfg body)).step mid
      (readyBank (payloadPorts r.slots)
        (if i+1 < windowLength w H then ctl 2 else FixedWindow.exitLabel next.accepted)
        endState (masked w H (i+1) r.counter out) n cfg.a i q)
      (if eosRow w ≤ i+1 then 1 else 0) := by
  intro r n q src out endState mid
  obtain ⟨hidden,mem,source,bak,tmp,clean⟩ := data
  obtain ⟨tail,event⟩ := tag
  obtain ⟨scan,mul⟩ := block_installed cfg r u₀ cmp₀ addr (installed_at cfg body)
  have pass (k : Ports (Pool net K)) (hc : k ≠ .inr r.counter)
      (hs : ∀ j, k ≠ payloadPorts r.slots j) : rowBank cfg r w H i b k = b k :=
    prepared_other _ _ _ _ _ _ _ _ _ _ hc hs
  have onU (j) := pass (u₀ j) (by intro h; cases h) (by intros k h; cases h)
  have onP (j) := pass (cmp₀ j) (by intro h; cases h) (by intros k h; cases h)
  have onE := pass (.inr r.event) (by intro h; cases h) (by intros k h; cases h)
  refine ⟨?_,?_,fun _ => rfl,?_⟩
  · by_cases empty : D = 0
    · obtain ⟨t,hc,run⟩ := storedFrame_runs cfg r u₀ cmp₀ (scans addr) (products addr)
        scan mul (by intros j k h; cases h) (by intro h; cases h)
        w prev next step valid pre v hidden body.init (rowBank cfg r w H i b)
        ((onU 0).trans source) ((onU 1).trans bak) ((onU 2).trans tmp)
        (fun j => (onP j).trans (clean j)) tail (onE.trans event)
      have cap := raw_width_cost (Nat.zero_lt_of_lt hi) size (c₁ cfg.threshold+c₂ cfg.threshold)
      have absorb : 13*width + 3*(c₁ cfg.threshold+c₂ cfg.threshold) + 36 ≤
          endFactor cfg width := by
        have pos : 1 ≤ d := Nat.zero_lt_of_lt cfg.coordinate.isLt
        have h := Nat.le_mul_of_pos_left (2*width+4) pos
        unfold endFactor costFactor
        omega
      have swap : rowBank cfg r w H i out =
          installFeedback (u₀ 3) v (rowBank cfg r w H i b) := by
        have a : u₀ 3 ≠ .inr r.counter := by intro e; cases e
        have f : ∀ j, u₀ 3 ≠ payloadPorts r.slots j := by intros j e; cases e
        unfold rowBank out installFeedback
        rw [prepared_update _ _ _ _ _ _ _ _ _ _ a f,prepared_other _ _ _ _ _ _ _ _ _ _ a f]
      rw [← swap] at run
      exact ⟨t,hc.trans (cap.trans (Nat.mul_le_mul_right _ absorb)),run⟩
    · rw [readLimit,if_neg empty] at size
      exact storedRowReturn_runs cfg r u₀ cmp₀ (scans addr) (products addr) scan mul
        (by intros j k h; cases h) (by intro h; cases h)
        w prev next step valid pre v hidden H width hi size body.init b
        (by intro h; cases h) (by intros k h; cases h) ((onU 0).trans source)
        ((onU 1).trans bak) ((onU 2).trans tmp) (fun j => (onP j).trans (clean j)) tail (onE.trans event)
  · obtain ⟨x,hx⟩ := hidden_of_step cfg valid w prev next pre step v hidden
    obtain ⟨fresh,rep,atStart,feedback⟩ := feedback_read (u₀ 3) v b hx
    have exactCopy : wire fresh.right = feedbackFrame v := by
      suffices wire fresh.right ++ b (u₀ 3) = feedbackFrame v ++ b (u₀ 3) from
        List.append_cancel_right this
      rw [← feedback]
      simp [installFeedback]
    exact ⟨rfl,keep_control w next b mem v,v,fresh,x,b (u₀ 3),hidden,hx,rep,atStart,
      feedback,exactCopy⟩
  · exact gate_after_return cfg r (free cfg (install cfg body)) rfl w H i hi body.init next.accepted
      out n q

end
end Return

namespace Return
open PEJ5StoredRowReturn
open PEJ3ScoreTape (Cursor)
open PEJ5FramedRowAndCache (HiddenAt)
open StoredFrames (wire)
open Comparison (c₁ c₂)

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]

variable (cfg : Recognizer net) (body : BodyCode cfg K Y V)
local notation "u₀" => fields net K
local notation "cmp₀" => productsAt net K
local notation "addr" => addresses D d Y

variable (w : List Bool) (H : ℕ) {i : ℕ} (prev : Prefix net i) (next : Prefix net (i+1))
    (v : Cursor) (b : Ports (Pool net K) → List Symbol)


local notation "U₀" => (Bank.work : (Fin 2 ⊕ Extra net K) ↪ Ports (Pool net K))
local notation "E₀" => (Bank.operands : Fin 3 ↪ Ports (Pool net K))

omit [Fintype Y] [Fintype V] in
theorem boot_resident :
    let r := host cfg (install cfg body)
    resident w (start (net := net)) (rawBank w r.event r.caches) := by
  intro r
  let initial := rawBank w r.event r.caches
  let chain := (Bank.cache : FixedWindow.HeadIndex net ↪ Pool net K)
  have out : r.event ∉ r.caches := by
    rw [show r.caches = FixedWindow.headPorts net chain from rfl,
        FixedWindow.mem_headPorts_iff]
    rintro ⟨u,e⟩
    cases e
  have peek (j : Pool net K) (_away : j ≠ r.counter) :
      initial (.inr j) =
        FixedWindow.bootPayload r.event r.caches j := by
    rfl
  have look := FixedWindow.bootPayload_lookup r.event r.caches
    (FixedWindow.headPorts_nodup net chain) out
  have clear (j : Pool net K) (away : j ≠ r.counter) (event : j ≠ r.event)
      (other : ∀ u, chain u ≠ j) : initial (.inr j) = [] := by
    rw [peek _ away,look,if_neg event,if_neg]
    exact fun m => (FixedWindow.mem_headPorts_iff net chain j).mp m |>.elim fun h e => other h e
  have work (k : Fin 2 ⊕ Extra net K) : initial (U₀ k) = [] :=
    clear (.inr (.inr (.inr (.inr (.inr k))))) (by intro h; cases h)
      (by intro h; cases h) (by intro u h; cases h)
  have clean : initial (E₀ 1) = [] :=
    clear (.inr (.inl 1)) (by intro h; cases h) (by intro h; cases h) (by intro u h; cases h)
  have phase : Fetch.pending r.event (U₀ (.inl 0)) w 0 initial := by
    refine ⟨work _,by simp [initial,rawBank,tapeContents],fun _ => ?_⟩
    rw [peek _ (by intro h; cases h),look,if_pos rfl]
    rfl

  refine ⟨phase,by unfold eosRow; intros; omega,clean,work _,?_⟩
  intro j l
  rw [FixedWindow.start_cache_cursor]
  refine ⟨work _,?_⟩
  change initial (.inr (chain ⟨j,l⟩)) = [none]
  rw [peek _ (by intro e; cases e)]
  exact FixedWindow.bootPayload_cache _ _ (FixedWindow.headPorts_nodup net chain) out
    (FixedWindow.headPorts_mem net chain _)

/-- The data read by the first layer. In a feedback call we retain the
whole vector in an actual stack, not just the observed coordinate. -/
def Supplied (cfg : Recognizer net) (w : List Bool) (i : ℕ) (x : Prefix net i)
    (m : Ports (Pool net K) → List Symbol) : Prop :=
  match rawAt w i with
  | some tok => m (U₀ (.inl 1)) = RawEmbedding.table cfg.embedding tok
  | none => m (U₀ (.inl 1)) = [] ∧ ∃ (src fresh : Cursor) (value : Fin d → ℚ) (tail : List Symbol),
      x.live.hidden = some src ∧ HiddenAt src value ∧ HiddenAt fresh value ∧ fresh.left = [] ∧
      m (u₀ 3) = wire fresh.right ++ tail ∧ wire fresh.right = feedbackFrame src

def top (m : Ports (Pool net K) → List Symbol) : (deployed cfg (install cfg body)).Cfg :=
  ⟨some (Bank.layer (.inr (.inr (body.start (Fetch.channel w i))))),
    (none,saved cfg.threshold body.init prev.accepted),m⟩

def last (m : Ports (Pool net K) → List Symbol) : (deployed cfg (install cfg body)).Cfg :=
  readyBank (payloadPorts (host cfg (install cfg body)).slots) (field (scans addr) none 0)
    (saved cfg.threshold body.init prev.accepted) (masked w H i Bank.counter m)
    (lengthArg cfg.encoding w+i+3) cfg.a i (precision cfg.encoding w cfg.a (i+1))

theorem masked_other {A : Type} [DecidableEq A] (w : List Bool) (H i : ℕ) (counter : A)
    (bank : Ports A → List Symbol) (j : Ports A) (away : j ≠ .inr counter) :
    masked w H i counter bank j = bank j :=
  Function.update_of_ne away _ _

theorem entrance (valid : cfg.Valid) (hk : cfg.k0 = 1) (hi : i < windowLength w H)
    (pre : prefixRun cfg w i = some prev) (reg : Comparison.Store cfg.threshold V)
    (live : GeometricClock.live w (install cfg body).init Bank.event
      (host cfg (install cfg body)).caches (inv cfg body w) prev reg b) :
    let r := host cfg (install cfg body)
    let src := readyBank (payloadPorts r.slots) (jumpX r.first) reg
      (masked w H i r.counter b) (lengthArg cfg.encoding w+i+3) cfg.a i
      (precision cfg.encoding w cfg.a (i+1))
    ∃ (m : Ports (Pool net K) → List Symbol) (t : ℕ),
      t ≤ (entryFactor cfg+4) * localWork (windowLength w H) (peak cfg.encoding w cfg.a H) ∧
      Runs (deployed cfg (install cfg body)).step src (top cfg body w prev m) t ∧
      PreparedAt cfg w i (masked w H i r.counter b) m ∧
      Fetch.pending Bank.event (U₀ (.inl 0)) w (i+1) m ∧
      (∃ tail, m (.inr Bank.event) = RawEvent.tokenCode ((rawAt w i).getD 3) ++ tail) ∧
      Supplied cfg w i prev m ∧
      ∀ j l, OnStacks m (left net K ⟨j,l⟩) (.inr (Bank.cache ⟨j,l⟩)) (prev.live.caches j l) := by
  intro r src
  have init : reg = saved cfg.threshold body.init prev.accepted ∧ resident w prev b := by
    by_cases zero : i = 0
    · subst i
      rw [GeometricClock.live,if_pos rfl] at live
      rw [prefixRun] at pre
      cases Option.some.inj pre
      exact ⟨live.1,live.2.symm ▸ boot_resident cfg body w⟩
    · rw [GeometricClock.live,if_neg zero] at live
      exact ⟨live.1,live.2.1⟩
  obtain ⟨rEq,pend,carry,blank,raw,cache⟩ := init
  let am := masked w H i r.counter b
  have same (j : Ports (Pool net K)) (ne : j ≠ .inr r.counter) : am j = b j :=
    masked_other w H i r.counter b j ne
  have event : am (.inr r.event) = b (.inr r.event) := same _ (by intro h; cases h)
  have phase : Fetch.pending Bank.event (U₀ (.inl 0)) w i am := by
    refine ⟨(same _ (by intro h; cases h)).trans pend.1,
      (same _ (by intro h; cases h)).trans pend.2.1,fun e => event.trans (pend.2.2 e)⟩
  have carried : eosRow w ≤ i → ∃ tail, am (.inr r.event) = RawEvent.tokenCode 3 ++ tail := by
    rw [event]; exact carry
  obtain ⟨m,t,cap,run,ready,pending,tag,input⟩ :=
    launch cfg (install cfg body) w H i (saved cfg.threshold body.init prev.accepted) am
      carried valid hk hi ((same _ (by intro h; cases h)).trans blank) phase
      (fun _ => (same _ (by intro h; cases h)).trans raw)
  have work (k : Extra net K) : m (U₀ (.inr k)) = b (U₀ (.inr k)) :=
    (ready.2.2.2.2.2.2.2.1 k).trans (same _ (by intro h; cases h))
  refine ⟨m,t,cap,?_,ready,pending,tag,?_,?_⟩
  · unfold src; rw [rEq]; exact run
  · unfold Supplied
    cases h : rawAt w i with
    | some tok => rw [h] at input; exact input
    | none =>
      have nz : i ≠ 0 := by intro e; subst i; simp [rawAt,prompt] at h
      rw [GeometricClock.live,if_neg nz] at live
      obtain ⟨s,f,x,tail,hidden,hx,hf,leftEmpty,bits,copy⟩ := live.2.2
      rw [h] at input
      exact ⟨input.trans ((same _ (by intro e; cases e)).trans raw),
        s,f,x,tail,hidden,hx,hf,leftEmpty,(work _).trans bits,copy⟩
  · intro j l
    exact ⟨(work _).trans (cache j l).1,(ready.2.2.2.2.2.2.1 ⟨j,l⟩).trans
      ((same _ (by intro e; cases e)).trans (cache j l).2)⟩


end
end Return

namespace Return
open PEJ5StoredRowReturn
open PEJ3ScoreTape (Cursor)
open PEJ5FramedRowAndCache (HiddenAt)
open StoredFrames (wire)
open Comparison (c₁ c₂)

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]

variable (cfg : Recognizer net) (body : BodyCode cfg K Y V)
local notation "u₀" => fields net K
local notation "cmp₀" => productsAt net K
local notation "addr" => addresses D d Y

variable (w : List Bool) (H : ℕ) {i : ℕ} (prev : Prefix net i) (next : Prefix net (i+1))
    (v : Cursor) (b : Ports (Pool net K) → List Symbol)


local notation "U₀" => (Bank.work : (Fin 2 ⊕ Extra net K) ↪ Ports (Pool net K))
local notation "E₀" => (Bank.operands : Fin 3 ↪ Ports (Pool net K))


local notation "J₀" => windowLength w H
local notation "Q₀" => peak cfg.encoding w cfg.a H
local notation "r₀" => host cfg (install cfg body)
local notation "m₀" => deployed cfg (install cfg body)

def scratch (net : Fin D → I4.LayerWeights d) (K : Type) (k : K) : Ports (Pool net K) :=
  Bank.work (.inr (.inr (.inr k)))

/-- At row boundaries the emitter's previous frame still occupies port
zero. Port three is a different stack, containing the copy for feedback.
Keeping both in the invariant avoids assuming a free erasure. -/
def available (width : ℕ) {i : ℕ} (x : Prefix net i)
    (mem : Ports (Pool net K) → List Symbol) : Prop :=
  (∀ k, mem (scratch net K k) = []) ∧
  mem (u₀ 1) = [] ∧ mem (u₀ 2) = [] ∧ (∀ j, mem (cmp₀ j) = []) ∧
  (match x.live.hidden with
    | none => mem (u₀ 0) = []
    | some src => mem (u₀ 0) = wire src.right ∧ frameWidth src ≤ width * readLimit D J₀ Q₀ ∧
        src.right.length = frameWidth src + 1)

def repeatable (width : ℕ) {i : ℕ} (x : Prefix net i) (reg : Comparison.Store cfg.threshold V)
    (mem : Ports (Pool net K) → List Symbol) : Prop :=
  inv cfg body w x reg mem ∧ available cfg w H width x mem

omit [Fintype Y] [Fintype V] in
theorem boot_work (k : Extra net K) :
    let r := host cfg (install cfg body)
    rawBank w r.event r.caches (U₀ (.inr k)) = [] := by
  intro r
  let chain := (Bank.cache : FixedWindow.HeadIndex net ↪ Pool net K)
  have out : r.event ∉ r.caches := by
    rw [show r.caches = FixedWindow.headPorts net chain from rfl,
        FixedWindow.mem_headPorts_iff]
    rintro ⟨u,e⟩
    cases e
  let initial := rawBank w r.event r.caches
  have peek (j : Pool net K) (_away : j ≠ r.counter) :
      initial (.inr j) =
        FixedWindow.bootPayload r.event r.caches j := by
    rfl
  have look := FixedWindow.bootPayload_lookup r.event r.caches
    (FixedWindow.headPorts_nodup net chain) out
  have clear (j : Pool net K) (away : j ≠ r.counter) (event : j ≠ r.event)
      (other : ∀ u, chain u ≠ j) : initial (.inr j) = [] := by
    rw [peek _ away,look,if_neg event,if_neg]
    exact fun m => (FixedWindow.mem_headPorts_iff net chain j).mp m |>.elim fun h e => other h e
  have work (x : Fin 2 ⊕ Extra net K) : initial (U₀ x) = [] :=
    clear (.inr (.inr (.inr (.inr (.inr x))))) (by intro h; cases h)
      (by intro h; cases h) (by intro u h; cases h)
  exact work _

omit [Fintype Y] [Fintype V] in
theorem ready_work (width : ℕ) (reg : Comparison.Store cfg.threshold V)
    (pre : prefixRun cfg w i = some prev)
    (ok : GeometricClock.live w (install cfg body).init Bank.event
      (host cfg (install cfg body)).caches (repeatable cfg body w H width) prev reg b) :
    GeometricClock.live w (install cfg body).init Bank.event
      (host cfg (install cfg body)).caches (inv cfg body w) prev reg b ∧
    available cfg w H width prev b := by
  by_cases h : i = 0
  · subst i
    rw [GeometricClock.live,if_pos rfl] at ok ⊢
    rw [prefixRun] at pre
    cases Option.some.inj pre
    refine ⟨ok,?_⟩
    rw [ok.2]
    have empty := boot_work cfg body w
    exact ⟨fun _ => empty _,empty _,empty _,fun _ => empty _,empty _⟩
  · rw [GeometricClock.live,if_neg h] at ok ⊢
    exact ok

omit [DecidableEq K] [Fintype K] in
theorem move_work (width : ℕ) (m : Ports (Pool net K) → List Symbol)
    (eq : ∀ k, m (U₀ (.inr k)) = b (U₀ (.inr k)))
    (avail : available cfg w H width prev b) : available cfg w H width prev m := by
  obtain ⟨a,c,d,e,f⟩ := avail
  refine ⟨fun k => (eq _).trans (a k),(eq _).trans c,(eq _).trans d,
    fun j => (eq _).trans (e j),?_⟩
  have h : m (u₀ 0) = b (u₀ 0) := eq _
  rw [h]
  exact f

omit [Fintype K] in
theorem after_copy (width : ℕ) (data : returned w next v b)
    (empty : ∀ k, b (scratch net K k) = [])
    (size : frameWidth v ≤ width * readLimit D J₀ Q₀ ∧ v.right.length = frameWidth v + 1) :
    available cfg w H width next (installFeedback (u₀ 3) v b) := by
  obtain ⟨hid,_,src,bak,tmp,clean⟩ := data
  have same (k : Ports (Pool net K)) (ne : k ≠ u₀ 3) :=
    PEJ5StoredRowReturn.untouched (u₀ 3) v b k ne
  refine ⟨fun k => (same _ (by intro h; cases h)).trans (empty k),
    (same _ (by intro h; cases h)).trans bak,(same _ (by intro h; cases h)).trans tmp,
    fun j => (same _ (by intro h; cases h)).trans (clean j),?_⟩
  rw [hid]
  exact ⟨(same _ (by intro h; cases h)).trans src,size⟩

/-- The open interval in the trace. It starts at the first layer,
*after* actual PE evaluation, choice of scale and prompt/feedback fetch.
It ends at the first field scan, *before* copying or testing a bit.
The deadline, acceptance test, continuation and output are not premises. -/
def layerSegment (width cost : ℕ) : Prop :=
  ∀ i < J₀, ∀ (x : Prefix net i) (y : Prefix net (i+1)),
    prefixRun cfg w i = some x → Schedule145.step cfg w x = some y →
    ∀ before m : Ports (Pool net K) → List Symbol,
      PreparedAt cfg w i (masked w H i Bank.counter before) m →
      Fetch.pending Bank.event (U₀ (.inl 0)) w (i+1) m →
      (∃ tail, m (.inr Bank.event) = RawEvent.tokenCode ((rawAt w i).getD 3) ++ tail) →
      Supplied cfg w i x m → available cfg w H width x m →
      (∀ j l, OnStacks m (left net K ⟨j,l⟩) (.inr (Bank.cache ⟨j,l⟩)) (x.live.caches j l)) →
      ∃ (src : Cursor) (out : Ports (Pool net K) → List Symbol) (t : ℕ),
        t ≤ cost * localWork J₀ Q₀ ∧
        Runs (m₀).step (top cfg body w x m) (last cfg body w H x out) t ∧
        returned w y src out ∧ out (.inr Bank.event) = m (.inr Bank.event) ∧
        (∀ k, out (scratch net K k) = []) ∧ frameWidth src ≤ width * readLimit D J₀ Q₀ ∧
        src.right.length = frameWidth src + 1

def rowFactor (width cost : ℕ) := entryFactor cfg + 4 + cost + endFactor cfg width

theorem join_row (valid : cfg.Valid) (hk : cfg.k0 = 1) {width cost : ℕ}
    (layers : layerSegment cfg body w H width cost) :
    Driver.computes cfg r₀ w H (repeatable cfg body w H width) (rowFactor cfg width cost) := by
  intro i hi x y reg before live pre step
  obtain ⟨live',space⟩ := ready_work cfg body w H x before width reg pre live
  obtain ⟨m,t,tc,launchRun,ready,pend,tag,sup,cache⟩ :=
    entrance cfg body w H x before valid hk hi pre reg live'
  have space' := move_work cfg w H x before width m
    (fun k => (ready.2.2.2.2.2.2.2.1 k).trans
      (masked_other w H i (r₀).counter before _ (by intro e; cases e))) space
  obtain ⟨src,out,s,sc,mid,data,ev,empty,size⟩ :=
    layers i hi x y pre step before m ready pend tag sup space' cache
  have tag' : ∃ tail, out (.inr Bank.event) = RawEvent.tokenCode ((rawAt w i).getD 3) ++ tail := by
    rw [ev]; exact tag
  obtain ⟨⟨f,fc,exitRun⟩,inv',test,_⟩ :=
    finish cfg body w H x y src out valid hi pre step data tag' width size.1
  refine ⟨saved cfg.threshold body.init y.accepted,installFeedback (u₀ 3) src out,t+s+f,?_,
    thenRun (m₀).step (thenRun (m₀).step launchRun mid) exitRun,
    ⟨inv',after_copy cfg w H y src out width data empty size⟩,test⟩
  rw [rowFactor,add_mul,add_mul]
  exact Nat.add_le_add (Nat.add_le_add tc sc) fc

open PETagFrames (machineStatementBudget measured)

/-- Both clocks measure one run, including output erasure. The existential
observation is inclusive on both ends, including the one-point window. -/
theorem join_window (valid : cfg.Valid) (hk : cfg.k0 = 1) (ha : 1 ≤ cfg.a) {width cost : ℕ}
    (layers : layerSegment cfg body w H width cost) :
    let m := deployed cfg (install cfg body)
    let C := factor cfg (host cfg (install cfg body)) (rowFactor cfg width cost)
    let B := bits J₀ Q₀
    let input := initList m (windowInput w H)
    let output := haltList m [some (answer cfg w H)]
    ∃ t ops, Runs m.step input output t ∧ measured m t input = some (output,ops) ∧
      ops ≤ t * machineStatementBudget m ∧
      t ≤ C * (J₀^2*B^5 + J₀^4*B^4) ∧
      t ≤ C * ((2*cfg.a+2)^5 + (2*cfg.a+2)^4) * (radius cfg.encoding w H)^8 ∧
      (answer cfg w H = true ↔ ∃ s ≤ H, hit cfg w (eosRow w+s)) := by
  obtain ⟨t,ops,run,audit,bound,work,eighth⟩ :=
    Driver.window_clock cfg r₀ w H (repeatable cfg body w H width)
      (free cfg (install cfg body)) (join_row cfg body w H valid hk layers) valid ha
  exact ⟨t,ops,run,audit,bound,work,eighth,answer_iff cfg w valid H⟩

end
end Return

namespace Boarding

noncomputable section
open Return
open PEJ3Installed (Sym Key Table)
open PEJ5NativeLayerTail (Mem overlay overlay_at overlay_away)
open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalHorner
open scoped PEJ3Installed PEJ3Installed.Multiply PEJ3Installed.Update PEJ3Installed.Horner PEJ3Installed.Scan
attribute [local instance] laneEnum positionEnum laneEq

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K Y V A L : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
    [DecidableEq A] [Fintype A] [Fintype L]


/-- The native control flags live inside the scratch component of
the window register. The two counters and accepted bit stay outside. -/
def splitRegister (θ : ℚ) (V : Type) :
    Comparison.Store θ (V × PEJ3Installed.Register) ≃
      Comparison.Store θ V × PEJ3Installed.Register where
  toFun := fun (((i,j,(v,r)),p,b),q) => ((((i,j,v),p,b),q),r)
  invFun := fun ((((i,j,v),p,b),q),r) => (((i,j,(v,r)),p,b),q)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def flags : WindowAlphabet.Alphabet (Option Bool) where
  size := 3
  index
    | none => 0
    | some false => 1
    | some true => 2
  letter := ![none,some false,some true]
  inverse x := by rcases x with _ | (_ | _) <;> rfl

def alphabet : ∀ k : Key A, WindowAlphabet.Alphabet (Sym k)
  | .inl _ => flags
  | .inr _ => WindowAlphabet.score

def privatePorts (net : Fin D → I4.LayerWeights d) (K : Type) : K ↪ Ports (Pool net K) :=
  ⟨scratch net K,by
    intro i j h
    exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Bank.work.injective h)))⟩

def labels (D d : ℕ) (Y : Type) : Y ↪ Loc D (PEJ5StoredRowReturn.Block d ⊕ Y) where
  toFun y := Bank.layer (.inr (.inr y))
  inj' := by
    intro i j h
    simpa [Bank.layer,jumpX,reach,FixedWindow.rowLabel,FixedWindow.row,
      PEJ5WindowMachineTime.RowPrecisionMachine.Installed.resume,here] using h

variable (cfg : Recognizer net) (body : BodyCode cfg K Y (V × PEJ3Installed.Register))
    (keys : Key A ↪ K) (pc : L ↪ Y) (ret : Y) (t : Table A L)

local notation "π₀" => keys.trans (privatePorts net K)
local notation "φ₀" => pc.trans (labels D d Y)
local notation "exit₀" => labels D d Y ret
local notation "M₁" => deployed cfg (install cfg body)

def compileHead (V : Type) (l : L) : Op net (Extra net K)
    (PEJ5StoredRowReturn.Block d ⊕ Y) (Reg cfg.threshold (V × PEJ3Installed.Register)) :=
  WindowAlphabet.compile alphabet π₀ φ₀ exit₀ (splitRegister cfg.threshold V) (t.code l)

/-- Exact image of a native state. In particular no raw cache or
untyped field is coerced to a native score symbol. -/
def bankAt (other : Mem (Ports (Pool net K))) (a : A → Cursor) (s : Drive.State) :=
  overlay π₀ other (fun k => WindowAlphabet.stack (alphabet k) (PEJ3Installed.memory t a s k))

def stateAt (other : Mem (Ports (Pool net K))) (reg : Comparison.Store cfg.threshold V)
    (l : L) (a : A → Cursor) (s : Drive.State) : (M₁).Cfg :=
  ⟨some (φ₀ l),(none,(splitRegister cfg.threshold V).symm (reg,none,none)),
   bankAt keys t other a s⟩

variable (other : Mem (Ports (Pool net K))) (reg₀ : Comparison.Store cfg.threshold V)

omit [DecidableEq K] [Fintype K] in
theorem read_native (a : A → Cursor) (s : Drive.State) (i : A) (r : Bool) :
    bankAt keys t other a s (π₀ (.inr (.inr i,r))) =
      WindowAlphabet.stack WindowAlphabet.score (PEJ3Installed.half (a i) r) :=
  overlay_at ..

omit [DecidableEq K] [Fintype K] in
theorem keep_cache (a : A → Cursor) (s : Drive.State) (i : FixedWindow.HeadIndex net) :
    let m := bankAt keys t other a s
    m (left net K i) = other (left net K i) ∧
    m (.inr (Bank.cache i)) = other (.inr (Bank.cache i)) := by
  exact ⟨overlay_away _ _ _ (by intro k h; cases h),
    overlay_away _ _ _ (by intro k h; cases h)⟩

/-- This is a translation of the native table into the actual caller,
including its saved comparison state. Entry and return are specified by
every stack, with the same residual bank on the two sides. -/
theorem table_run (put : ∀ l, body.code (pc l) = compileHead cfg keys pc ret t V l)
    {a a' : A → Cursor} {s s' : Drive.State} {l l' : L} {n : ℕ}
    (run : Runs (PEJ3Installed.machine t).step
      (PEJ3Installed.atPC t l a s) (PEJ3Installed.atPC t l' a' s') n) :
    Runs (M₁).step (stateAt cfg body keys pc t other reg₀ l a s)
      (stateAt cfg body keys pc t other reg₀ l' a' s') n := by
  have code : ∀ j, (M₁).m (φ₀ j) = WindowAlphabet.compile alphabet π₀ φ₀ exit₀
      (splitRegister cfg.threshold V) (t.code j) := put
  have initial : WindowAlphabet.Linked alphabet π₀ φ₀ exit₀ (splitRegister cfg.threshold V)
      reg₀ other (PEJ3Installed.atPC t l a s) (stateAt cfg body keys pc t other reg₀ l a s) :=
    ⟨rfl,rfl,fun k => overlay_at π₀ other
      (fun j => WindowAlphabet.stack (alphabet j) (PEJ3Installed.memory t a s j)) k,
      fun _ h => overlay_away π₀ other
      (fun j => WindowAlphabet.stack (alphabet j) (PEJ3Installed.memory t a s j)) h⟩
  obtain ⟨⟨p,v,m⟩,steps,hl,hv,on,off⟩ := WindowAlphabet.run (PEJ3Installed.machine t)
    alphabet π₀ φ₀ exit₀ (splitRegister cfg.threshold V) reg₀ other (M₁).m code initial run
  have same : m = bankAt keys t other a' s' := by
    funext i
    by_cases e : ∃ k, π₀ k = i
    · obtain ⟨k,rfl⟩ := e
      exact (on k).trans (overlay_at π₀ other
        (fun j => WindowAlphabet.stack (alphabet j) (PEJ3Installed.memory t a' s' j)) k).symm
    · have away : ∀ k, π₀ k ≠ i := fun k hk => e ⟨k,hk⟩
      exact (off i away).trans (overlay_away _ _ _ away).symm
  change p = some (φ₀ l') at hl
  change v = (none,(splitRegister cfg.threshold V).symm (reg₀,none,none)) at hv
  subst p v m
  exact steps

open PEJ3FramedHeadBitTime (FramedInput)
open PEJ3FramedHeadBitTime.Output (readFrame)
open PEJ3Installed.Head
open PEJ3Installed.Head.Prepared

/-- The common handoff with J.3. All dimensions, labels, registers
and ports are fixed independently of the row number and its words.
The scan executes once. Its framed output and cache end are read on
the two physical right stacks of the very same returning machine. -/
theorem prepared_head {n k h b g : ℕ} {f : FramedInput n k h}
    {u : PEJ3Installed.Scan.Window f b} {a : Role ⊕ A → Cursor} {s : Drive.State}
    {z : Division.Zone}
    (wires : Key (Aux A) ↪ K) (native : Table (Aux A) L)
    (address : (block (A := A) k h).Label ↪ L) (done : L)
    (inside : (block k h).Installed native address done)
    (put : ∀ l, body.code (pc l) = compileHead cfg wires pc ret native V l)
    (e : Edges) (old : List Cell) (J Q field : ℕ) (sizes : Cost.Widths u g J field)
    (bound : u.B ≤ bits J Q)
    (x : Base f b g (Cost.width u field) u a s z) (τ boundV : ℚ)
    (hb : b = J3.exponentialBits (n+1) τ boundV) (hg : g = J5.vectorBits h τ) :
    ∃ (r : Result) (ticks : ℕ),
      let out := stateAt cfg body wires pc native other reg₀ done (x.finish e r) r.last
      Recovered x e r ∧
      readFrame h (x.finish e r (reg .output)) = some (r.report g x.junk) ∧
      r.out.map (PEJ3Installed.Head.Lanes.readout g) = List.ofFn (prescribed f τ boundV) ∧
      ticks ≤ Cost.constant u field * localWork J Q ∧
      Runs (M₁).step
        (stateAt cfg body wires pc native other reg₀ (address (block k h).entry)
          (x.start e old) s) out ticks ∧
      out.stk (privatePorts net K (wires (.inr (.inr (reg .output),true)))) =
        WindowAlphabet.stack WindowAlphabet.score (PEJ3Installed.Head.Lanes.front g r.out x.junk).right ∧
      (∀ side, out.stk (privatePorts net K (wires (.inr (.inr (reg .cache),side)))) =
        WindowAlphabet.stack WindowAlphabet.score (PEJ3Installed.half f.cacheEnd side)) ∧
      ∀ i, out.stk (left net K i) = other (left net K i) ∧
        out.stk (.inr (Bank.cache i)) = other (.inr (Bank.cache i)) := by
  obtain ⟨r,ticks,ok,read,eq,_,_,time,trace⟩ :=
    charged_runs e old J field sizes x τ boundV hb hg native address done inside
  refine ⟨r,ticks,ok,read,eq,?_,
    table_run cfg body wires pc ret native other reg₀ put trace,?_,?_,
    keep_cache wires native other (x.finish e r) r.last⟩
  · refine time.trans (Nat.mul_le_mul_left _ (Nat.add_le_add ?_ ?_))
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
  · have head := read_native wires native other (x.finish e r) r.last (reg .output) true
    rw [ok.output] at head
    exact head
  · intro side
    have kept := read_native wires native other (x.finish e r) r.last (reg .cache) side
    rw [ok.cache] at kept
    exact kept

end
end Boarding

namespace Restore

open Return PEJ5StoredRowReturn
open PEJ5NativeLayerTail (Mem overlay overlay_at overlay_away Cmd Exec)
open PETagFrames (statementBudget machineStatementBudget)
open PEJ3ScoreTape (Cursor)

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq

/-- A bound on one private port, independent of a potentially very
long cache elsewhere. This counts multiple pushes in one transition. -/
theorem growth_aux {T : FinTM2} (u : T.Stmt) (v : T.σ) (s : PETagFrames.StackMap T) (j : T.K) :
    ((TM2.stepAux u v s).stk j).length ≤ (s j).length + statementBudget u := by
  induction u generalizing v s with
  | push k f u ih =>
    rw [TM2.stepAux,statementBudget]
    refine (ih _ _).trans ?_
    by_cases eq : j = k
    · subst j; simp; omega
    · rw [Function.update_of_ne eq]; omega
  | pop k f u ih =>
    rw [TM2.stepAux,statementBudget]
    refine (ih _ _).trans ?_
    by_cases eq : j = k
    · subst j; simp; omega
    · rw [Function.update_of_ne eq]; omega
  | peek k f u ih | load f u ih =>
    rw [TM2.stepAux,statementBudget]
    exact (ih _ _).trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  | branch f x y hx hy =>
    rw [TM2.stepAux,statementBudget]
    cases f v
    · exact (hy _ _).trans (Nat.add_le_add_left ((le_max_right _ _).trans (Nat.le_add_left _ _)) _)
    · exact (hx _ _).trans (Nat.add_le_add_left ((le_max_left _ _).trans (Nat.le_add_left _ _)) _)
  | goto | halt => exact Nat.le_add_right _ _

theorem growth (T : FinTM2) {x y : T.Cfg} {t : ℕ} (run : Runs T.step x y t) (j : T.K) :
    (y.stk j).length ≤ (x.stk j).length + t * machineStatementBudget T := by
  induction t generalizing y with
  | zero =>
    cases Option.some.inj run
    simp
  | succ t ih =>
    unfold Runs at run
    rw [Function.iterate_succ_apply'] at run
    cases eq : (fun a : Option T.Cfg => a.bind T.step)^[t] (some x) with
    | none => rw [eq] at run; cases run
    | some z =>
      rw [eq] at run
      have prev := ih eq
      rcases z with ⟨_ | l,v,s⟩
      · contradiction
      change some (TM2.stepAux (T.m l) v s) = some y at run
      cases Option.some.inj run
      let _ := T.ΛFin
      have bound : statementBudget (T.m l) ≤ machineStatementBudget T :=
        Finset.le_sup (f := fun i => statementBudget (T.m i)) (Finset.mem_univ l)
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (growth_aux (T := T) (T.m l) v s j).trans (Nat.add_le_add prev bound)

theorem prepare_overlay {A P : Type} [DecidableEq A] (slots : Fin 7 ↪ A)
    (w : List Bool) (H i : ℕ) (counter : A) (base : Mem (Ports A)) (b a q : ℕ)
    (port : P ↪ Ports A) (m : Mem P)
    (hc : ∀ l, port l ≠ .inr counter) (hs : ∀ l j, port l ≠ payloadPorts slots j) :
    overlay port (preparedTape slots w H i counter base b a q) m =
      preparedTape slots w H i counter (overlay port base m) b a q := by
  funext k
  by_cases h : ∃ l, port l = k
  · obtain ⟨l,rfl⟩ := h
    rw [prepared_other _ _ _ _ _ _ _ _ _ _ (hc l) (hs l),overlay_at,overlay_at]
  · have away : ∀ l, port l ≠ k := fun l e => h ⟨l,e⟩
    rw [overlay_away _ _ _ away]
    simp only [preparedTape,masked,Function.update_apply,overlay_away port base m away]

open PEJ5NativeLayerTail.Storage (wipe wipe_exec)

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
    (cfg : Recognizer net) (body : BodyCode cfg K Y V)
    (w : List Bool) (H : ℕ) {i : ℕ} (prev : Prefix net i)

local notation "r₁" => host cfg (install cfg body)
local notation "m₁" => deployed cfg (install cfg body)
local notation "P₁" => Ports (Pool net K)
local notation "L₁" => Loc D (Block d ⊕ Y)
local notation "W₁" => localWork (windowLength w H) (peak cfg.encoding w cfg.a H)
local notation "finalPC" => field (scans (addresses D d Y)) none 0

def privateSlots (net : Fin D → I4.LayerWeights d) (K : Type) :
    K ↪ Fin 2 ⊕ Extra net K :=
  ⟨fun k => .inr (.inr (.inr k)),by intro _ _ h; cases h; rfl⟩

def jumpBody (Y : Type) (d : ℕ) : Y ↪ Fetch.PC ⊕ Block d ⊕ Y :=
  Function.Embedding.inr.trans Function.Embedding.inr

def clean (K : Type) [Fintype K] := wipe (fun _ : K => false)
variable (tags : Fin (clean K).span ↪ Y)

def cleanupPC (d D : ℕ) (tags : Fin (clean K).span ↪ Y) : Loc D (Block d ⊕ Y) :=
  Boarding.labels D d Y (tags ⟨0,(clean K).span_pos⟩)

def cleanupCode (V : Type) : Fin (clean K).span → Op net (Extra net K) (Block d ⊕ Y)
    (Reg cfg.threshold V) :=
  PEJ5NativeLayerTail.Native.instructions (privateSlots net K) (clean K)
    (tags.trans (jumpBody Y d)) finalPC

def checkpoint (pc : L₁) (m : Mem (Ports (Pool net K))) : (m₁).Cfg :=
  ⟨some pc,(none,saved cfg.threshold body.init prev.accepted),
    rowBank cfg r₁ w H i m⟩

def cleared (m : Mem (Ports (Pool net K))) :=
  overlay (Boarding.privatePorts net K) m (fun _ => [])

def sweepCost (cost : ℕ) :=
  (1 + Fintype.card K * 3) * (cost * machineStatementBudget m₁ + 1)

theorem sweep (put : ∀ j, body.code (tags j) = cleanupCode cfg tags V j)
    (m out : Mem (Ports (Pool net K))) (t cost : ℕ)
    (run : Runs (m₁).step (top cfg body w prev m)
      (checkpoint cfg body w H prev (cleanupPC d D tags) out) t)
    (cleanStart : ∀ k, m (scratch net K k) = []) (tc : t ≤ cost * W₁)
    (hi : i < windowLength w H) :
    ∃ n ≤ sweepCost cfg body cost * W₁, Runs (m₁).step
      (checkpoint cfg body w H prev (cleanupPC d D tags) out)
      (last cfg body w H prev (cleared out)) n := by
  let port := Boarding.privatePorts net K
  let tail := out ∘ port
  let T := machineStatementBudget m₁
  have small (k : K) (_ : false = false) : (tail k).length ≤ t*T := by
    have h := growth m₁ run (port k)
    change (rowBank cfg r₁ w H i out (port k)).length ≤ (m (scratch net K k)).length+t*T at h
    unfold rowBank at h
    rw [prepared_other _ _ _ _ _ _ _ _ _ _ (by intro e; cases e) (by intros j e; cases e),
      cleanStart,List.length_nil,Nat.zero_add] at h
    exact h
  obtain ⟨n,hc,erase⟩ := wipe_exec (fun _ : K => false) tail (t*T) small
  refine ⟨n,hc.trans ?_,?_⟩
  · have low := (Nat.zero_lt_of_lt hi).trans_le (work_floor w H cfg.encoding cfg.a).1
    rw [sweepCost,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [add_mul,one_mul,Nat.mul_right_comm cost]
    exact Nat.add_le_add (Nat.mul_le_mul_right T tc) low
  · let p := install cfg body
    have steps := PEJ5NativeLayerTail.Native.installed_runs cfg Row.entry
      (resumeAt cfg p) p.init p.test (positionProgram cfg) (rowProgram cfg p)
      (privateSlots net K) (clean K) (tags.trans (jumpBody Y d)) finalPC put
      (rowBank cfg r₁ w H i out) (saved cfg.threshold body.init prev.accepted) erase
    have commute (x : Mem K) :
        overlay port (rowBank cfg r₁ w H i out) x =
        rowBank cfg r₁ w H i (overlay port out x) :=
      prepare_overlay _ _ _ _ _ _ _ _ _ _ _
        (by intro k e; cases e) (by intro k j e; cases e)
    change Runs (m₁).step
      ⟨some (cleanupPC d D tags),(none,saved cfg.threshold body.init prev.accepted),
        overlay port (rowBank cfg r₁ w H i out) (out ∘ port)⟩
      ⟨some finalPC,(none,saved cfg.threshold body.init prev.accepted),
        overlay port (rowBank cfg r₁ w H i out) (fun _ => [])⟩ n at steps
    erw [commute,commute,PEJ5NativeLayerTail.overlay_self] at steps
    exact steps

/-- Only the distinguished output goes to the public readout stack.
All other operands, including the caller's header, go to K. -/
def sink {P : Type} (net : Fin D → I4.LayerWeights d) (dst : P) (slot : P ↪ K) :
    P ↪ Fin 2 ⊕ Extra net K := by
  classical
  refine ⟨fun j => if j = dst then .inr (.inl (.inl 0)) else privateSlots net K (slot j),?_⟩
  intro i j h
  dsimp only at h
  split_ifs at h with ei ej
  · exact ei.trans ej.symm
  · cases h
  · cases h
  · exact slot.injective ((privateSlots net K).injective h)

omit [DecidableEq K] [Fintype K] in
theorem sink_at {P : Type} (dst : P) (slot : P ↪ K) :
    sink net dst slot dst = .inr (.inl (.inl 0)) := by
  classical
  change (if dst = dst then (Sum.inr (Sum.inl (Sum.inl 0)) : Fin 2 ⊕ Extra net K) else privateSlots net K (slot dst)) = _
  exact if_pos rfl

omit [DecidableEq K] [Fintype K] in
theorem sink_other {P : Type} (dst : P) (slot : P ↪ K) (x : P) (h : x ≠ dst) :
    sink net dst slot x = privateSlots net K (slot x) := by
  classical
  change (if x = dst then (Sum.inr (Sum.inl (Sum.inl 0)) : Fin 2 ⊕ Extra net K) else privateSlots net K (slot x)) = _
  exact if_neg h

omit [DecidableEq K] [Fintype K] in
/-- Wiping the private stack file after the final layer leaves exactly
the emitted frame, and no private denominator or header. -/
theorem read_port {P : Type} (dst : P) (slot : P ↪ K)
    (b : Mem (Ports (Pool net K))) (result : Mem P) :
    let p := PEJ5NativeLayerTail.Native.ports (net := net) (I := Lanes) (sink net dst slot)
    let final := cleared (overlay p b result)
    final (fields net K 0) = result dst ∧
    (∀ k, final (scratch net K k) = []) ∧
    ∀ j, j ≠ fields net K 0 → (∀ k, j ≠ scratch net K k) → final j = b j := by
  intro p final
  have location : p dst = fields net K 0 := by
    change Bank.work (sink net dst slot dst) = fields net K 0
    rw [sink_at]; rfl
  refine ⟨?_,fun k => overlay_at (Boarding.privatePorts net K) (overlay p b result)
    (fun _ => []) k,?_⟩
  · unfold final cleared
    rw [overlay_away _ _ _ (by intro k h; cases h),← location,overlay_at]
  · intro j ne outside
    unfold final cleared
    rw [overlay_away _ _ _ (fun k => Ne.symm (outside k))]
    apply overlay_away
    intro k eq
    by_cases h : k = dst
    · subst k; exact ne (eq.symm.trans location)
    · change Bank.work (sink net dst slot k) = j at eq
      rw [sink_other _ _ _ h] at eq
      exact outside (slot k) eq.symm

omit [DecidableEq K] [Fintype K] in
theorem retained (next : Prefix net (i+1)) (src : Cursor)
    (b out : Mem (Ports (Pool net K))) (res : resident w next b)
    (hidden : next.live.hidden = some src)
    (cleanA : b (fields net K 1) = []) (cleanB : b (fields net K 2) = [])
    (products : ∀ j, b (productsAt net K j) = [])
    (emitted : out (fields net K 0) = StoredFrames.wire src.right)
    (stays : ∀ j, j ≠ fields net K 0 → (∀ k, j ≠ scratch net K k) → out j = b j) :
    returned w next src out ∧ out (.inr Bank.event) = b (.inr Bank.event) := by
  obtain ⟨pend,ev,empty,raw,cache⟩ := res
  have event := stays (.inr Bank.event) (by intro e; cases e) (by intros k e; cases e)
  have f (j : Fin 4) (ne : j ≠ 0) : out (fields net K j) = b (fields net K j) :=
    stays _ (fun h => ne ((fields net K).injective h)) (by intros k e; cases e)
  refine ⟨⟨hidden,⟨?_,?_,?_,?_,?_⟩,emitted,(f 1 (by decide)).trans cleanA,
    (f 2 (by decide)).trans cleanB,?_⟩,event⟩
  · unfold Fetch.pending
    rw [stays _ (by intro h; cases h) (by intros k e; cases e),
      stays _ (by intro h; cases h) (by intros k e; cases e),event]
    exact pend
  · rw [event]; exact ev
  · exact (stays _ (by intro e; cases e) (by intros k e; cases e)).trans empty
  · exact (stays _ (by intro e; cases e) (by intros k e; cases e)).trans raw
  · intro j h
    exact ⟨(stays _ (by intro e; cases e) (by intros k e; cases e)).trans (cache j h).1,
      (stays _ (by intro e; cases e) (by intros k e; cases e)).trans (cache j h).2⟩
  · intro j
    exact (stays _ (by intro e; cases e) (by intros k e; cases e)).trans (products j)

open PEJ5NativeLayerTail.Link (Layer)
open PEJ5NativeLayerTail.Incoming (Packets tails tagged)
open I4 I10 J3 J4 J5
open PEJ5FramedRowAndCache (fractionOf emitHidden)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open LayerOutputResidual (Fits)

variable {W : I4.LayerWeights d} {bias : I4.LayerBiases W} {eps : ℚ}
    (L : Layer W bias eps true) (slot : L.Key ↪ K) (entry : Fin L.rightProgram.span ↪ Y)

/-- Both root programs and floor are installed at the same fixed precision policy. -/
theorem layer_program (W : I4.LayerWeights d) (b : I4.LayerBiases W)
    (eps : ℚ) (last : Bool) : ∃ L : Layer W b eps last, L.projection.Accepts :=
  PEJ5NativeLayerTail.Link.layer_accepting W b eps last (PEJ4NativeRoot.rootOp d false)
    (PEJ4NativeRoot.rootOp d last) PEJ5NativeRound.roundOne

def tailValue (W : I4.LayerWeights d) (b : I4.LayerBiases W) (eps : ℚ)
    (s : ℕ) (t : RationalWord) (hidden : Fin d → RationalWord) (a : Packets W) :=
  rationalLayerTail W b eps (s,t.getValue) true
    ((fun i => (hidden i).getValue) +
      rationalAffine W.WO b.bO (concatHeads W.valueDims (fun h => (a h).readout)))

def tailCode (V : Type) : Fin L.rightProgram.span → Op net (Extra net K) (Block d ⊕ Y)
    (Reg cfg.threshold V) :=
  PEJ5NativeLayerTail.Native.instructions (sink net L.output slot) L.rightProgram
    (entry.trans (jumpBody Y d)) (cleanupPC d D tags)

def tailSource (under : Mem (Ports (Pool net K))) (input : Mem L.Key) : (m₁).Cfg :=
  Cmd.atPC (PEJ5NativeLayerTail.Native.ports (sink net L.output slot))
    (rowBank cfg r₁ w H i under) (saved cfg.threshold body.init prev.accepted)
    (Boarding.labels D d Y (entry ⟨0,L.rightProgram.span_pos⟩)) input


open PEJ5NativeLayerTail.Static (erase erase_exec)

variable (wipeAt : Fin (erase L.output).span ↪ Y)

def eraseCode (V : Type) : Fin (erase L.output).span → Op net (Extra net K) (Block d ⊕ Y)
    (Reg cfg.threshold V) :=
  PEJ5NativeLayerTail.Native.instructions (sink net L.output slot) (erase L.output)
    (wipeAt.trans (jumpBody Y d)) (Boarding.labels D d Y (entry ⟨0,L.rightProgram.span_pos⟩))

def beforeErase (under : Mem (Ports (Pool net K))) (input : Mem L.Key) (old : List Symbol) :
    (m₁).Cfg :=
  Cmd.atPC (PEJ5NativeLayerTail.Native.ports (sink net L.output slot))
    (rowBank cfg r₁ w H i under) (saved cfg.threshold body.init prev.accepted)
    (Boarding.labels D d Y (wipeAt ⟨0,(erase L.output).span_pos⟩)) (update input L.output old)

/-- Erase only the old public output on field 0. The other stacks,
including the real right heads and the header, remain in place. -/
theorem erase_output (put : ∀ j, body.code (wipeAt j) = eraseCode cfg L slot entry wipeAt V j)
    (under : Mem (Ports (Pool net K))) (input : Mem L.Key) (empty : input L.output = [])
    (old : List Symbol) :
    Runs (m₁).step (beforeErase cfg body w H prev L slot wipeAt under input old)
      (tailSource cfg body w H prev L slot entry under input) (2*old.length+1) := by
  let pr := install cfg body
  have wipe := erase_exec (update input L.output old) L.output
  rw [Function.update_self,Function.update_idem,← empty,Function.update_eq_self] at wipe
  exact PEJ5NativeLayerTail.Native.installed_runs cfg Row.entry
    (resumeAt cfg pr) pr.init pr.test (positionProgram cfg) (rowProgram cfg pr)
    (sink net L.output slot) (erase L.output) (wipeAt.trans (jumpBody Y d))
    (Boarding.labels D d Y (entry ⟨0,L.rightProgram.span_pos⟩)) put
    (rowBank cfg r₁ w H i under) (saved cfg.threshold body.init prev.accepted) wipe

omit [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V] in
theorem erase_bound (hi : i < windowLength w H) (m : Mem (Ports (Pool net K))) (width : ℕ)
    (space : available cfg w H width prev m) :
    2*(m (fields net K 0)).length+1 ≤ (2*width+3) * W₁ := by
  have low := (Nat.zero_lt_of_lt hi).trans_le (work_floor w H cfg.encoding cfg.a).1
  have old := space.2.2.2.2
  rw [add_mul,Nat.mul_assoc]
  cases h : prev.live.hidden with
  | none =>
    rw [h] at old
    change m (fields net K 0) = [] at old
    rw [old,List.length_nil]
    omega
  | some src =>
    rw [h] at old
    obtain ⟨eq,hw,full⟩ := old
    rw [eq,StoredFrames.wire,List.length_map,full]
    have := hw.trans (Nat.mul_le_mul_left width (readLimit_le (Nat.zero_lt_of_lt hi)))
    omega

omit [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V] in
theorem packet_port (s : ℕ) (t : RationalWord) (hidden : Fin d → RationalWord)
    (a : Packets W) (past suffix : List Symbol) (h : Fin W.headCount) :
    L.scoredInput s t hidden a past suffix (.inl (.inl ⟨some h,PEJ5NativeLayerTail.Head.Key.right⟩)) =
      WindowAlphabet.stack WindowAlphabet.score (a h).input.right := rfl

def totalCost (cost : ℕ) := cost + sweepCost cfg body cost

/-- A last-layer arrival is sufficient. Neither a clear header nor the
terminal scan nor time for cleanup is a caller obligation. The command
starts with the actual hidden and head cursors, the storage field and the
tolerance. The output port is fixed to field zero by construction. -/
theorem terminal (put : ∀ j, body.code (tags j) = cleanupCode cfg tags V j)
    (erasePut : ∀ j, body.code (wipeAt j) = eraseCode cfg L slot entry wipeAt V j)
    (inst : ∀ j, body.code (entry j) = tailCode cfg tags L slot entry V j)
    (ok : L.projection.Accepts)
    {s A B U R : ℕ} {t : RationalWord} {hidden : Fin d → RationalWord}
    (a : Packets W) (past suffix : List Symbol) (raw : ∀ h, (a h).Size A B)
    (he : 0 < eps) (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    (hp : ∀ j, 0 < value (hidden j).denominator)
    (p : PEJ5NativeLayerTail.Width.Params d s eps t B)
    (weight : PEJ5NativeLayerTail.Width.Weights W bias B)
    (hx : ∀ j, Fits (hidden j) B)
    (ho : ∀ j k, Fits (fractionOf (W.WO j k)) B) (hb : ∀ j, Fits (fractionOf (bias.bO j)) B)
    (hi : i < windowLength w H) (le : B ≤ U * bits (windowLength w H) (peak cfg.encoding w cfg.a H))
    (ha : A ≤ R * (windowLength w H+(bits (windowLength w H) (peak cfg.encoding w cfg.a H))^2))
    (m under : Mem (Ports (Pool net K))) (next : Prefix net (i+1))
    (space : available cfg w H (d * (2*PEJ5NativeLayerTail.Width.wholeWidth W U+4)) prev m)
    (res : resident w next under) (tag : under (.inr Bank.event) = m (.inr Bank.event))
    (bak : under (fields net K 1) = []) (tmp : under (fields net K 2) = [])
    (cmp : ∀ j, under (productsAt net K j) = [])
    (bind : next.live.hidden = some (emitHidden (tailValue W bias eps s t hidden a)).input)
    {t₀ cost : ℕ} (tc : t₀ ≤ cost * W₁)
    (toTail : Runs (m₁).step (top cfg body w prev m)
      (beforeErase cfg body w H prev L slot wipeAt under (L.scoredInput s t hidden a past suffix)
        (m (fields net K 0))) t₀) :
    let width := d * (2*PEJ5NativeLayerTail.Width.wholeWidth W U+4)
    ∃ (src : Cursor) (final : Mem (Ports (Pool net K))) (time : ℕ),
      time ≤ totalCost cfg body (cost+(2*width+3)+L.rightFactor R U) * W₁ ∧
      Runs (m₁).step (top cfg body w prev m) (last cfg body w H prev final) time ∧
      returned w next src final ∧ final (.inr Bank.event) = m (.inr Bank.event) ∧
      (∀ k, final (scratch net K k) = []) ∧
      frameWidth src ≤ width * readLimit D (windowLength w H) (peak cfg.encoding w cfg.a H) ∧
      src.right.length = frameWidth src + 1 := by
  intro width
  let pr := install cfg body
  let port := PEJ5NativeLayerTail.Native.ports (net := net) (I := Lanes) (sink net L.output slot)
  let x := tailValue W bias eps s t hidden a
  let mem := L.returnTo s t x (tails W (tagged W a)) past suffix
  let b := overlay port under mem
  have hj := Nat.zero_lt_of_lt hi
  let z := 2*(m (fields net K 0)).length+1
  have zc := erase_bound cfg w H prev hi m width space
  have start := thenRun (m₁).step toTail (erase_output cfg body w H prev L slot entry wipeAt
    erasePut under (L.scoredInput s t hidden a past suffix) rfl (m (fields net K 0)))
  obtain ⟨u,uc,tail,_,_,_,_,hw,_⟩ :=
    L.right_runs ok cfg Row.entry (resumeAt cfg pr) pr.init pr.test
      (positionProgram cfg) (rowProgram cfg pr)
      (sink net L.output slot) (entry.trans (jumpBody Y d)) (cleanupPC d D tags) inst
      (rowBank cfg r₁ w H i under) (saved cfg.threshold body.init prev.accepted)
      a past suffix raw he pt ht hp p weight hx ho hb hj le ha
  have eq : overlay port (rowBank cfg r₁ w H i under) mem = rowBank cfg r₁ w H i b :=
    prepare_overlay _ _ _ _ _ _ _ _ _ _ _
      (by intro k e; cases e) (by intro k j e; cases e)
  have trace : Runs (m₁).step (top cfg body w prev m)
      (checkpoint cfg body w H prev (cleanupPC d D tags) b) (t₀+z+u) := by
    refine thenRun (m₁).step start ?_
    unfold checkpoint
    erw [← eq]
    exact tail
  have allTime : t₀+z+u ≤ (cost+(2*width+3)+L.rightFactor R U)*W₁ := by
    rw [add_mul,add_mul]; exact Nat.add_le_add (Nat.add_le_add tc zc) uc
  obtain ⟨v,vc,done⟩ := sweep cfg body w H prev tags put m b (t₀+z+u) (cost+(2*width+3)+L.rightFactor R U)
    trace space.1 allTime hi
  obtain ⟨write,cleaned,stay⟩ := read_port L.output slot under mem
  obtain ⟨result,ev⟩ := retained w next (emitHidden x).input under (cleared b)
    res bind bak tmp cmp write stay
  refine ⟨(emitHidden x).input,cleared b,t₀+z+u+v,?_,thenRun (m₁).step trace done,
    result,ev.trans tag,cleaned,?_,?_⟩
  · rw [totalCost,add_mul]
    exact Nat.add_le_add allTime vc
  · exact hw.trans (Nat.mul_le_mul_left width (bits_le_readLimit hj))
  · rw [emitHidden,PEJ5FramedRowAndCache.emit_framed]
    simp only [frameWidth_eq,List.length_append,List.length_singleton]

end
end Restore

namespace Shift

open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitAdd (add addWithCarry)
open PEJ3BitMultiply (mul mul_length_le)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3AffineToBirthCache (affineCoordinate)
open PEJ5FramedRowAndCache (fractionOf fractionOf_positive emitHidden emit_framed)
open PEJ5FramedOnlineEvaluator (Prepared shiftInput prepareInput State Input Position)
open PEJ5StoredRowReturn (frameWidth frameWidth_eq)
open LayerOutputResidual (Fits)
open private carryTail cell from PEJ3BitAdd
open private wordProduct wordSum timesSigned plusSigned from PEJ3AffineToBirthCache
open private shiftCoordinate shiftCoordinate_spec writeShifted shiftInput_returns_words
  from PEJ5FramedOnlineEvaluator

variable {d : ℕ}

def shifted (xs : Option (Fin d) → RationalWord) (i : Fin d) :=
  (affineCoordinate (d := 1) (fun _ => fractionOf 1) (fun _ => xs (some i)) (xs none)).word

def packed (x : Fin d → RationalWord) (r : ℚ) : Option (Fin d) → RationalWord
  | none => fractionOf r
  | some j => x j

theorem real_shift (x : Fin d → RationalWord) (past tail : List Cell) (r : ℚ)
    (hp : ∀ i, 0 < value (x i).denominator) :
    ∃ z, shiftInput d ⟨past,wordCells x ++ Cell.endRows::tail⟩ r = some z ∧
      z.tape.input = ⟨[],wordCells (shifted (packed x r)) ++ [Cell.endRows]⟩ ∧
      ∀ i, 0 < value (shifted (packed x r) i).denominator := by
  refine ⟨_,shiftInput_returns_words x r past tail hp,?_,fun i =>
    (shiftCoordinate_spec (x i) (fractionOf r) (hp i) (fractionOf_positive r)).1⟩
  simp [writeShifted,emit_framed,shiftCoordinate]
  rfl

/-- A generic multiplicative estimate would compound at every feedback
position. In this circuit the multiplicand is always the fixed word one.
The optional addition only changes a freshly prepended zero. -/
theorem mul_one_word (xs : List Bool) : mul [true] xs = xs := by
  have noCarry (ys : List Bool) : carryTail ys false = (ys,false) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      cases y <;> simp [carryTail,cell,ih]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [mul,ih,add,addWithCarry,cell,noCarry]

def widthAt (x : RationalWord) (B : ℕ) : Prop :=
  x.numerator.2.length ≤ 2*B ∧ x.denominator.length ≤ B

theorem widen {x : RationalWord} {a b : ℕ} (h : widthAt x a) (le : a ≤ b) :
    widthAt x b := ⟨h.1.trans (Nat.mul_le_mul_left 2 le),h.2.trans le⟩

theorem width_step {x : Fin d → RationalWord} {r : ℚ} {a b : ℕ} (i : Fin d)
    (hx : widthAt (x i) a) (hr : Fits (fractionOf r) b) :
    widthAt (shifted (packed x r) i) (a + (2*b+1)) := by
  let y := fractionOf r
  have fit : y.numerator.2.length ≤ b ∧ y.denominator.length ≤ b := hr
  have left := mul_length_le (x i).numerator.2 y.denominator
  have right := mul_length_le y.numerator.2 (x i).denominator
  have den := mul_length_le (x i).denominator y.denominator
  have width := (PEJ3SignedSubtract.sub_spec (Bool.xor false (x i).numerator.1)
    (mul (x i).numerator.2 y.denominator) (!y.numerator.1)
    (mul y.numerator.2 (x i).denominator)).2.1
  have one : fractionOf 1 = ⟨(false,[true]),[true]⟩ := by rfl
  obtain ⟨hn,hd⟩ := hx
  change widthAt (wordSum (wordProduct (fractionOf 1) (x i)).word y).word _
  rw [one]
  simp only [widthAt,wordSum,wordProduct,timesSigned,plusSigned,mul_one_word]
  exact ⟨by omega,by omega⟩

def Frame (B : ℕ) (src : Cursor) : Prop :=
  ∃ x : Fin d → RationalWord, src = ⟨[],wordCells x ++ [Cell.endRows]⟩ ∧
    ∀ i, widthAt (x i) B ∧ 0 < value (x i).denominator

theorem shifted_frame {B b : ℕ} {src : Cursor} {r : ℚ} {z : Prepared}
    (h : Frame (d := d) B src) (hr : Fits (fractionOf r) b)
    (run : shiftInput d src r = some z) : Frame (d := d) (B+(2*b+1)) z.tape.input := by
  obtain ⟨x,rfl,hw⟩ := h
  obtain ⟨out,eq,frame,pos⟩ := real_shift x [] [] r (fun j => (hw j).2)
  cases Option.some.inj (eq.symm.trans run)
  exact ⟨_,frame,fun i => ⟨width_step i (hw i).1 hr,pos i⟩⟩

theorem raw_frame {b B : ℕ} (x : Fin d → ℚ)
    (hx : ∀ i, Fits (fractionOf (x i)) b) (h : b ≤ B) :
    Frame (d := d) B (emitHidden x).input := by
  refine ⟨fun i => fractionOf (x i),by simp [emitHidden,emit_framed],fun i => ?_⟩
  have ⟨a,c⟩ := hx i
  exact ⟨⟨a.trans (by omega),c.trans h⟩,fractionOf_positive _⟩

def allowance (b i : ℕ) := b+i*(2*b+1)

variable {Token : Type} (embed : Token → Fin d → ℚ)

theorem prepared_frame {i b : ℕ} (token : Input Token) {r : ℚ} (prev : Option Cursor)
    (hx : ∀ t j, Fits (fractionOf (embed t j)) b)
    (hr : Fits (fractionOf r) b)
    (old : ∀ c, prev = some c → Frame (d := d) (allowance b i) c)
    {z : Prepared} (hz : prepareInput embed token r prev = some z) :
    Frame (d := d) (allowance b (i+1)) z.tape.input := by
  rw [show allowance b (i+1) = allowance b i + (2*b+1) by
    rw [allowance,allowance,Nat.succ_mul,Nat.add_assoc]]
  cases token with
  | raw t =>
    rw [prepareInput] at hz
    cases e : shiftInput d (emitHidden (embed t)).input r with
    | none => rw [e] at hz; cases hz
    | some out =>
      rw [e] at hz
      cases Option.some.inj hz
      exact shifted_frame (z := out) (raw_frame (embed t) (hx t) (Nat.le_add_right _ _)) hr e
  | feedback =>
    rw [prepareInput] at hz
    cases prev with
    | none => cases hz
    | some c => exact shifted_frame (old c rfl) hr hz

section EmptyDepth
variable (net : Fin 0 → I4.LayerWeights d) (radii : ℕ → Fin 0 → ℚ)
    (bias : (j : Fin 0) → I4.LayerBiases (net j))
    (eps : ℚ) (mode : Position) (a k len dmax : ℕ) (inputs : ℕ → Input Token)

local notation "exec₀" => PEJ5FramedOnlineEvaluator.runOnline net radii bias eps mode a k len dmax embed inputs

/-- A zero-layer run returns exactly the shifted tape. A feedback
position may therefore add another denominator without a reduction.
No hypothesis on a fictitious last layer is used. -/
theorem zero_depth {i b : ℕ} (hx : ∀ t j, Fits (fractionOf (embed t j)) b)
    (hr : ∀ j < i, ∀ p, mode.evaluate a k len j = some p → Fits (fractionOf p.offset) b)
    (x : State net i) (run : exec₀ i = some x) :
    ∀ c, x.hidden = some c → Frame (d := d) (allowance b i) c := by
  induction i with
  | zero =>
    rw [PEJ5FramedOnlineEvaluator.runOnline] at run
    cases Option.some.inj run
    intro c e; cases e
  | succ i ih =>
    rw [PEJ5FramedOnlineEvaluator.runOnline] at run
    cases prev : exec₀ i with
    | none => rw [prev] at run; cases run
    | some y =>
      have past := ih (fun j h => hr j (Nat.lt_succ_of_lt h)) y prev
      rw [prev] at run
      simp only [bind,Option.bind_some,PEJ5FramedOnlineEvaluator.step] at run
      cases pos : mode.evaluate a k len i with
      | none => rw [pos] at run; cases run
      | some p =>
        simp only [pos,Option.bind_some] at run
        cases prep : prepareInput embed (inputs i) p.offset y.hidden with
        | none => rw [prep] at run; cases run
        | some z =>
          have ok := prepared_frame embed (inputs i) y.hidden hx (hr i (Nat.lt_succ_self i) p pos) past prep
          simp only [prep,Option.bind_some,PEJ5FramedRowAndCache.runRow,
            PEJ5FramedRowAndCache.runPrefix,pure] at run
          cases Option.some.inj run
          intro c h
          cases Option.some.inj h
          exact ok
end EmptyDepth

theorem actual_width {J Q i C : ℕ} (hi : i ≤ J) (hj : 0 < J) {c : Cursor}
    (h : Frame (d := d) (allowance (C * bits J Q) i) c) :
    frameWidth c ≤ d * (4*(3*C+1)+4) * Return.readLimit 0 J Q := by
  let B := bits J Q
  let a := allowance (C*B) i
  have low : 1 ≤ B := by unfold B bits; omega
  have grow : a ≤ (3*C+1)*(J*B) := by
    calc
      _ ≤ J*(C*B)+J*(2*(C*B)+B) :=
        Nat.add_le_add (Nat.le_mul_of_pos_left _ hj) (Nat.mul_le_mul hi (by omega))
      _ = _ := by ring
  have one := low.trans (Nat.le_mul_of_pos_left B hj)
  obtain ⟨x,rfl,hw⟩ := h
  have bound := PEJ5NativeLayerTail.Width.wordCells_length_le (B := 2*a) x
    (fun j => ⟨(hw j).1.1,(hw j).1.2.trans (show a ≤ 2*a by omega)⟩)
  rw [frameWidth_eq x [] [],Return.readLimit,if_pos rfl,Nat.mul_assoc d]
  have lane : 2*(2*a)+4 ≤ (4*(3*C+1)+4)*(J*B) := by
    rw [add_mul,Nat.mul_assoc 4]
    omega
  exact bound.trans (Nat.mul_le_mul_left _ lane)

open PEJ5NativeLayerTail.Static (ArrayProgram Panel makePanel unpack affine unpack_word fixed)

theorem program : ArrayProgram (shifted (d := d)) := by
  intro i
  exact affine (n := 1) (fun _ _ => fractionOf 1) (fun x _ => unpack x (some i))
    (fun x => unpack x none) (fun _ => fixed _) (fun _ => unpack_word _) (unpack_word _)

theorem fixed_shift (d : ℕ) : Nonempty (Panel (shifted (d := d))) :=
  makePanel program

/-- Quadratic panel time still fits the row budget even if no layer
rounds the hidden vector between two consecutive additions. -/
theorem shift_clock {J Q B H : ℕ} (hj : 0 < J) (hb : B ≤ H*(J*bits J Q)) (C : ℕ) :
    C*(B+1)^2 ≤ C*(H+1)^2 * localWork J Q := by
  let b := bits J Q
  have low : 1 ≤ b := by unfold b bits; omega
  have one := low.trans (Nat.le_mul_of_pos_left b hj)
  have grow : B+1 ≤ (H+1)*(J*b) := by
    rw [add_mul,one_mul]; exact Nat.add_le_add hb one
  calc
    _ ≤ C*((H+1)*(J*b))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left grow _)
    _ = C*(H+1)^2*((J^2)*(b^2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul
      (Nat.pow_le_pow_right hj (show 2 ≤ 3 by decide))
      (Nat.pow_le_pow_right low (show 2 ≤ 4 by decide))).trans (Nat.le_add_left _ _))

section Install
open Return
open PEJ5NativeLayerTail (Mem overlay Cmd)
noncomputable section
attribute [local instance] laneEnum positionEnum laneEq

variable {D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
    (cfg : Recognizer net) (body : BodyCode cfg K Y V) (P : Panel (shifted (d := d)))
    (inputsAt : ((Option (Fin d) × Bool) ⊕ P.T) ↪ K) (tags : Fin P.code.span ↪ Y) (ret : Y)

local notation "s₀" => inputsAt.trans (Restore.privateSlots net K)
local notation "a₀" => tags.trans (Restore.jumpBody Y d)
local notation "r₀" => Boarding.labels D d Y ret

def shiftCode (V : Type) : Fin P.code.span → Op net (Extra net K)
    (PEJ5StoredRowReturn.Block d ⊕ Y) (Reg cfg.threshold V) :=
  PEJ5NativeLayerTail.Native.instructions s₀ P.code a₀ r₀

/-- Add the actual position word to every hidden coordinate in the
host. The equality is on unreduced words, including their signs. -/
theorem field_add (put : ∀ j, body.code (tags j) = shiftCode cfg P inputsAt tags ret V j)
    (other : Mem (Ports (Pool net K))) (reg : Comparison.Store cfg.threshold V)
    (x : Fin d → RationalWord) (r : ℚ) (past tail : List Cell)
    (hp : ∀ i, 0 < value (x i).denominator)
    {B H J Q : ℕ} (hw : ∀ i, Fits (packed x r i) B)
    (hj : 0 < J) (hb : B ≤ H * (J * bits J Q)) :
    let port := PEJ5NativeLayerTail.Native.ports (net := net) (I := Lanes) s₀
    let input := PEJ5NativeLayerTail.Static.fields (packed x r)
    let dst := shifted (packed x r)
    ∃ z, shiftInput d ⟨past,wordCells x ++ Cell.endRows::tail⟩ r = some z ∧
      z.tape.input = ⟨[],wordCells dst ++ [Cell.endRows]⟩ ∧
      (∀ j, 0 < value (dst j).denominator) ∧
      ∃ ticks ≤ P.C * (H+1)^2 * localWork J Q,
        Runs (deployed cfg (install cfg body)).step
          (Cmd.atPC port other reg (Boarding.labels D d Y (tags ⟨0,P.code.span_pos⟩))
            (Sum.elim input (fun _ => [])))
          (Cmd.atPC port other reg r₀
            (Sum.elim input (overlay P.dst (fun _ => []) (PEJ5NativeLayerTail.Static.fields dst))))
          ticks := by
  intro port input dst
  let pr := install cfg body
  obtain ⟨z,hz,shape,pos⟩ := real_shift x past tail r hp
  obtain ⟨_,ticks,cost,run⟩ := P.run (packed x r) B hw
  exact ⟨z,hz,shape,pos,ticks,cost.trans (shift_clock hj hb _),
    PEJ5NativeLayerTail.Native.installed_runs cfg Row.entry
      (resumeAt cfg pr) pr.init pr.test (positionProgram cfg) (rowProgram cfg pr)
      s₀ P.code a₀ r₀ put other reg run⟩

end
end Install

end Shift

namespace Boarding
open Return
open PEJ3FramedHeadBitTime (FramedInput)
open PEJ5NativeLayerTail.Incoming (Packet)
open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3Installed (Key)
open PEJ5NativeLayerTail (Mem)
open WindowAlphabet (stack score)
open scoped PEJ3Installed PEJ3Installed.Multiply PEJ3Installed.Update PEJ3Installed.Horner
open scoped PEJ3Installed.Scan PEJ3Installed.Head PEJ3Installed.Build

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K Y V A : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
    [DecidableEq A] [Fintype A]
    (cfg : Recognizer net) (body : BodyCode cfg K Y (V × PEJ3Installed.Register))
    {n k h b g field J Q : ℕ} {f : FramedInput n k h}
    {u : PEJ3Installed.Scan.Window f b} {a : PEJ3Installed.Build.Bank A}

local notation "block₀" => (PEJ3Installed.Build.joined (A := A) k h)
local notation "lab" => labels D d Y
local notation "M₂" => deployed cfg (install cfg body)


/-- The native standalone halt is translated to one host jump. Its
target is a different label so the caller can immediately use the
grid at the right head without another wire conversion. -/
theorem joined_to_packet (keys : Key (PEJ3Installed.Build.Aux A) ↪ K)
    (pc : ((block₀).Label ⊕ Unit) ↪ Y) (ret : Y)
    (other : Mem (Ports (Pool net K))) (reg₀ : Comparison.Store cfg.threshold V)
    (separate : pc (.inr ()) ≠ ret)
    (put : ∀ l, body.code (pc l) = compileHead cfg keys pc ret (block₀).standalone V l)
    (x : PEJ3Installed.Build.Layout f g a)
    (sizes : PEJ3Installed.Head.Prepared.Cost.Widths u g J field)
    (bound : u.B ≤ bits J Q) (init : PEJ3Installed.Build.Start u a) (s : Drive.State)
    (ready : Weight.Ready s) (τ range : ℚ)
    (hb : b = J3.exponentialBits (n+1) τ range) (hg : g = J5.vectorBits h τ) :
    let native := (block₀).standalone
    let start := stateAt cfg body keys pc native other reg₀ native.start a s
    let v := (splitRegister cfg.threshold V).symm (reg₀,none,none)
    ∃ (y : PEJ3Installed.Build.Bank A) (r : PEJ3Installed.Head.Prepared.Result) (ticks : ℕ) (packet : Packet h),
      let m := bankAt keys native other y r.last
      PEJ3Installed.Build.Return x u field s y r ∧
      packet.input = y (PEJ3Installed.Head.reg .output) ∧
      packet.readout = PEJ3Installed.Head.Prepared.prescribed f τ range ∧
      packet.Size (Packet.rawFactor u.c field 1 * (J+bits J Q^2))
        (Packet.fieldFactor field 1 * bits J Q) ∧
      ticks+1 ≤ (PEJ3Installed.Build.factor u field+1) * localWork J Q ∧
      lab (pc (.inr ())) ≠ lab ret ∧
      Runs (M₂).step start ⟨some (lab ret),(none,v),m⟩ (ticks+1) ∧
      m (privatePorts net K (keys (.inr (.inr (PEJ3Installed.Head.reg .output),true)))) =
        stack score packet.input.right ∧
      (∀ side, m (privatePorts net K (keys (.inr (.inr (PEJ3Installed.Head.reg .cache),side)))) =
        stack score (PEJ3Installed.half f.cacheEnd side)) ∧
      ∀ j, m (left net K j) = other (left net K j) ∧
        m (.inr (Bank.cache j)) = other (.inr (Bank.cache j)) := by
  intro native start v
  obtain ⟨y,r,ticks,got,values,_,charged,run⟩ :=
    PEJ3Installed.Build.joined_runs x sizes init s ready τ range hb hg native (block₀).liftPC
      (.inr ()) (block₀).standalone_installed
  have hostRun := table_run cfg body keys pc ret native other reg₀ put run
  have endCode : (M₂).m (lab (pc (.inr ()))) = .goto (fun _ => lab ret) :=
    put (.inr ())
  let m := bankAt keys native other y r.last
  have jump : Runs (M₂).step
      (stateAt cfg body keys pc native other reg₀ (.inr ()) y r.last)
      ⟨some (lab ret),(none,v),m⟩ 1 := by
    change some (TM2.stepAux ((M₂).m (lab (pc (.inr ())))) (none,v) m) =
      some ⟨some (lab ret),(none,v),m⟩
    rw [endCode]
    rfl
  obtain ⟨atOutput,readout,ws⟩ :=
    Packet.prepared (g := g) (J := J) (Q := Q) (c := u.c) (field := field) (R := 1) (u := u.B)
      f τ range r.out got.length x.junk (y (PEJ3Installed.Head.reg .output))
      got.output got.width values sizes.count sizes.grid sizes.val
      (show u.B ≤ 1 * bits J Q by simpa using bound)
  refine ⟨y,r,ticks,Packet.ofList g r.out got.length x.junk,got,atOutput,readout,ws,?_,
    (lab).injective.ne separate,thenRun (M₂).step hostRun jump,?_,?_,
    keep_cache keys native other y r.last⟩
  · have cap : ticks ≤ PEJ3Installed.Build.factor u field * localWork J Q :=
      charged.trans (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))))
    have j : 1 ≤ J := (Nat.succ_pos _).trans_le sizes.count
    have low : 1 ≤ bits J Q := by unfold bits; omega
    rw [add_mul,one_mul]
    exact Nat.add_le_add cap (low.trans ((Return.bits_le_readLimit (D := D) j).trans
      (Return.readLimit_le j)))
  · rw [atOutput]
    exact read_native keys native other y r.last (PEJ3Installed.Head.reg .output) true
  · intro side
    have kept := read_native keys native other y r.last (PEJ3Installed.Head.reg .cache) side
    rw [got.cache] at kept
    exact kept

end
end Boarding

namespace Shift
open PEJ3ScoreTape (Cursor)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ5StoredRowReturn (frameWidth)
open LayerOutputResidual (Fits)

/-- Close the width obligation at the very prefix consumed by the
reader. Both width hypotheses are on single fresh input scalars. -/
theorem zero_window {d : ℕ} {net : Fin 0 → I4.LayerWeights d}
    (cfg : Recognizer net) (valid : cfg.Valid)
    (w : List Bool) (H i C : ℕ) (hi : i < windowLength w H)
    (embed : ∀ t j, Fits (fractionOf (cfg.embedding t j))
      (C * bits (windowLength w H) (peak cfg.encoding w cfg.a H)))
    (offset : ∀ j < windowLength w H, ∀ p,
      (position cfg w).evaluate cfg.a 1 (lengthArg cfg.encoding w) j = some p →
      Fits (fractionOf p.offset) (C * bits (windowLength w H) (peak cfg.encoding w cfg.a H)))
    (prev : Prefix net i) (next : Prefix net (i+1))
    (pre : prefixRun cfg w i = some prev) (step : Schedule145.step cfg w prev = some next)
    (src : Cursor) (hid : next.live.hidden = some src) :
    frameWidth src ≤ d * (4*(3*C+1)+4) *
      Return.readLimit 0 (windowLength w H) (peak cfg.encoding w cfg.a H) ∧
    src.right.length = frameWidth src + 1 := by
  obtain ⟨state,_,got,actual,_⟩ := Schedule145.prefix_spec cfg w valid (i+1)
  rw [prefixRun,pre,Option.bind_some,step] at got
  cases Option.some.inj got
  have run := zero_depth cfg.embedding net (radii cfg w) cfg.bias cfg.eps (position cfg w)
    cfg.a 1 (lengthArg cfg.encoding w) cfg.dmax (events w) embed
    (fun j h => offset j (Nat.lt_of_lt_of_le h hi)) next.live actual src hid
  refine ⟨actual_width hi (Nat.zero_lt_of_lt hi) run,?_⟩
  obtain ⟨xs,rfl,_⟩ := run
  rw [PEJ5StoredRowReturn.frameWidth_eq xs [] []]
  simp

/-- A single coefficient for all embedding cells and every actual
position evaluation. It is fixed even when the set of coordinates is empty. -/
def entryScale {d D : ℕ} {net : Fin D → I4.LayerWeights d} (cfg : Recognizer net) :=
  max (PEJ11ReducedOffsetWidth.coefficient cfg)
    (Finset.univ.sup fun p : Fin 4 × Fin d =>
      let q := fractionOf (cfg.embedding p.1 p.2)
      max q.numerator.2.length q.denominator.length)

theorem entry_width {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (valid : cfg.Valid) (w : List Bool) (H : ℕ) :
    let B := entryScale cfg * bits (windowLength w H) (peak cfg.encoding w cfg.a H)
    (∀ t j, Fits (fractionOf (cfg.embedding t j)) B) ∧
      ∀ i < windowLength w H, ∀ r,
        (position cfg w).evaluate cfg.a 1 (lengthArg cfg.encoding w) i = some r →
        Fits (fractionOf r.offset) B := by
  intro B
  let b := bits (windowLength w H) (peak cfg.encoding w cfg.a H)
  constructor
  · intro t j
    let sz := fun p : Fin 4 × Fin d =>
      let q := fractionOf (cfg.embedding p.1 p.2)
      max q.numerator.2.length q.denominator.length
    have h : sz (t,j) ≤ B :=
      (Finset.le_sup (f := sz) (Finset.mem_univ (t,j))).trans
        ((le_max_right _ _).trans (Nat.le_mul_of_pos_right (entryScale cfg)
          (show 0 < b by unfold b bits; omega)))
    exact max_le_iff.mp h
  · intro i hi r ev
    have h := PEJ11ReducedOffsetWidth.live cfg valid w H i hi r ev
    have le : PEJ11ReducedOffsetWidth.coefficient cfg * b ≤ B :=
      Nat.mul_le_mul_right b (le_max_left _ _)
    exact ⟨h.1.trans le,h.2.trans le⟩

/-- No externally supplied widths for the depth-zero feedback path.
The second conjunct controls the old physical output, including the delimiter. -/
theorem zero_live {d : ℕ} {net : Fin 0 → I4.LayerWeights d}
    (cfg : Recognizer net) (valid : cfg.Valid)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H)
    (prev : Prefix net i) (next : Prefix net (i+1))
    (pre : prefixRun cfg w i = some prev) (step : Schedule145.step cfg w prev = some next)
    (src : Cursor) (hid : next.live.hidden = some src) :
    frameWidth src ≤ d * (4*(3*entryScale cfg+1)+4) *
      Return.readLimit 0 (windowLength w H) (peak cfg.encoding w cfg.a H) ∧
    src.right.length = frameWidth src + 1 := by
  obtain ⟨embed,offset⟩ := entry_width cfg valid w H
  exact zero_window cfg valid w H i (entryScale cfg) hi embed offset prev next pre step src hid


end Shift

namespace Header
open Return
open PEJ5NativeLayerTail (Mem overlay)
open PEJ5StoredRowReturn (Block OnStacks)
open PEJ5NativePlanHeader (Registers planCmd planHeader_runs seed rowQ work_pins Pins)
open PEJ4NativeRoot
open PEJ3CacheRoundCodes (RationalWord)

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq
set_option maxRecDepth 4096
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
    (cfg : Recognizer net) (body : BodyCode cfg K Y V) (j : Fin D)
    (slots : Work.Key (Registers cfg j) ↪ K)
    (tags : Fin (planCmd cfg j).span ↪ Y) (ret : Y)

local notation "workAt" => slots.trans (Restore.privateSlots net K)
local notation "place" => tags.trans (Restore.jumpBody Y d)
local notation "stopAt" => Boarding.labels D d Y ret
local notation "unitPC" => tags (Fin.mk 0 (PEJ5NativeLayerTail.Cmd.span_pos (planCmd cfg j)))
local notation "mac" => deployed cfg (install cfg body)

theorem first_eq : PEJ5NativePlanHeader.first cfg j = firstPlan cfg := by
  have h := Nat.zero_lt_of_lt j.isLt
  cases mode : cfg.encoding <;> simp [PEJ5NativePlanHeader.first,firstPlan,mode,h]

def commands (V : Type) : Fin (planCmd cfg j).span → Op net (Extra net K)
    (Block d ⊕ Y) (Return.Reg cfg.threshold V) :=
  PEJ5NativePlanHeader.Host.instructions workAt (planCmd cfg j) place stopAt

def actualPins (m : Mem (Ports (Pool net K))) (z : List Bool) (s : ℕ) (t : RationalWord)
    (v : Fin (net j).headCount → RationalWord) :=
  Pins (fun k : Registers cfg j => m (scratch net K (slots (Work.arg k)))) z s t v

variable (w : List Bool) (H : ℕ) {i : ℕ} (prev : Prefix net i)

def resume (m : Mem (Ports (Pool net K))) : (mac).Cfg :=
  ⟨some stopAt,(none,PEJ5StoredRowReturn.saved cfg.threshold body.init prev.accepted),m⟩

/-- The seed denominator lives on E1, not on a new work tape. P5 and P6
are the live binary precision and index. Every non-private stack survives. -/
theorem header_run (put : ∀ a, body.code (tags a) = commands cfg j slots tags ret V a)
    (valid : cfg.Valid) (eps : 0 < cfg.eps) (hi : i < windowLength w H)
    (m : Mem (Ports (Pool net K)))
    (precisionIn : m (.inr (Bank.scheduler 5)) = (PEJ3WeightEncode.encode (rowQ cfg w i)).map some)
    (indexIn : m (.inr (Bank.scheduler 6)) = (PEJ3WeightEncode.encode i).map some)
    (seedIn : m (Bank.operands 1) =
      (ScaleReady.budget (rowQ cfg w i) (divisors cfg (firstPlan cfg)).1
        (divisors cfg (firstPlan cfg)).2).denominator.map some)
    (empty : ∀ a, m (scratch net K (slots a)) = []) :
    ∃ z s ticks t v out, PEJ5NativePlanHeader.Result cfg j w H i z s ticks t v ∧
      Runs (mac).step (resume cfg body (unitPC) prev m)
        (resume cfg body ret prev out) ticks ∧
      actualPins cfg j slots out z s t v ∧
      (∀ k, (∀ a, scratch net K (slots a) ≠ k) → out k = m k) := by
  let pr := install cfg body
  have den : m (Bank.operands 1) = (PEJ5NativePlanHeader.seed cfg j (rowQ cfg w i)).denominator.map some := by
    unfold PEJ5NativePlanHeader.seed
    rw [first_eq]
    exact seedIn
  obtain ⟨z,s,ticks,t,v,h,run,away,_⟩ :=
    planHeader_runs cfg Row.entry (resumeAt cfg pr) pr.init pr.test (positionProgram cfg)
      (rowProgram cfg pr) j w H i valid eps hi workAt place stopAt put m
      (PEJ5StoredRowReturn.saved cfg.threshold body.init prev.accepted)
      precisionIn indexIn den empty
  refine ⟨z,s,ticks,t,v,_,h,run,?_,away⟩
  exact work_pins workAt m (PEJ5NativePlanHeader.endRow cfg j w i z s)
    h.2.2.2.2.2.2.2.2.2

/-- A real row checkpoint through the first budget and physical plan.
The entry tag can be chosen separately for a prompt and a feedback row. -/
theorem ready_header (put : ∀ a, body.code (tags a) = commands cfg j slots tags ret V a)
    (entry : body.start (Fetch.channel w i) = unitPC)
    (valid : cfg.Valid) (hk : cfg.k0 = 1) (eps : 0 < cfg.eps) (hi : i < windowLength w H)
    (pre : prefixRun cfg w i = some prev) (reg : Comparison.Store cfg.threshold V)
    (b : Mem (Ports (Pool net K))) (width : ℕ)
    (live : GeometricClock.live w (install cfg body).init Bank.event
      (host cfg (install cfg body)).caches (repeatable cfg body w H width) prev reg b) :
    let r := host cfg (install cfg body)
    let src := readyBank (payloadPorts r.slots) (jumpX r.first) reg
      (masked w H i r.counter b) (lengthArg cfg.encoding w+i+3) cfg.a i
      (precision cfg.encoding w cfg.a (i+1))
    let rate := (PEJ5NativePlanHeader.blueprint cfg j).rate (PEJ5NativePlanHeader.baseWidth cfg j)
    ∃ z s ticks t v m out time,
      PEJ5NativePlanHeader.Result cfg j w H i z s ticks t v ∧
      Runs (mac).step src (resume cfg body ret prev out) (time+ticks) ∧
      time+ticks ≤ (entryFactor cfg+4+rate)*localWork (windowLength w H)
        (peak cfg.encoding w cfg.a H) ∧
      actualPins cfg j slots out z s t v ∧
      Supplied cfg w i prev m ∧
      PreparedAt cfg w i (masked w H i r.counter b) m ∧
      (∀ k, (∀ a, scratch net K (slots a) ≠ k) → out k = m k) ∧
      ∀ l h, OnStacks out (left net K ⟨l,h⟩) (.inr (Bank.cache ⟨l,h⟩)) (prev.live.caches l h) := by
  intro r src rate
  obtain ⟨live',space⟩ := ready_work cfg body w H prev b width reg pre live
  obtain ⟨m,time,tc,run,prepared,_,_,sup,cache⟩ :=
    entrance cfg body w H prev b valid hk hi pre reg live'
  have free := move_work cfg w H prev b width m
    (fun k => (prepared.2.2.2.2.2.2.2.1 k).trans
      (masked_other w H i r.counter b _ (by intro e; cases e))) space
  obtain ⟨z,s,ticks,t,v,out,ok,plan,pins,side⟩ := header_run cfg body j slots tags ret
    w H prev put valid eps hi m prepared.2.1 prepared.2.2.1 prepared.2.2.2.2.1 (fun a => free.1 _)
  have begin : top cfg body w prev m = resume cfg body (unitPC) prev m := by
    unfold top; rw [entry]; rfl
  rw [begin] at run
  refine ⟨z,s,ticks,t,v,m,out,time,ok,thenRun (mac).step run plan,?_,pins,sup,prepared,side,?_⟩
  · rw [add_mul]; exact Nat.add_le_add tc ok.1
  · intro l h
    exact ⟨(side _ (by intro a e; cases e)).trans (cache l h).1,
      (side _ (by intro a e; cases e)).trans (cache l h).2⟩

end
end Header

namespace Birth
open Return PEJ5NativeHeadPrepare
open PEJ5StoredRowReturn (Block OnStacks saved frameWidth)
open PEJ5NativePlanHeader (Registers)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (Cursor Cell)
open PEJ5FramedRowAndCache (HiddenAt prepareHead HeadPrepared fractionOf ExtendsCache)
open PEJ3FramedHeadBitTime (FramedInput)
open LayerOutputResidual (Fits)
open StoredFrames (wire storage)
open PEJ4NativeRoot

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
    (cfg : Recognizer net) (body : BodyCode cfg K Y V) (j : Fin D) (h : Fin (net j).headCount)
    (slots : Work.Key (Registers cfg j) ↪ K) (lanes : PortId ↪ K)

local instance poolEq {e N : ℕ} {model : Fin N → I4.LayerWeights e} {S : Type}
    [DecidableEq S] : DecidableEq (Pool model S) := by
  unfold Pool Tapes Bank.Aux
  infer_instance

local notation "weightAt" => (I4.LayerWeights.heads (net j) h)
local notation "macroAt" => (headBlock weightAt false)
local notation "node" => (Sigma.mk j h : FixedWindow.HeadIndex net)
local notation "stackMap" => (Ports (Pool net K) → List Symbol)
local notation "exe" => deployed cfg (install cfg body)

/-- Work lane 2 is the existing cache left stack. The fixed binary grid
is on lane 1 by the choice of lanes, not copied from the unary header. -/
def arrange (a : FixedWindow.HeadIndex net) (lanes : PortId ↪ K) :
    PortId ↪ Fin 2 ⊕ Extra net K where
  toFun k := if k = 2 then .inr (.inr (.inl a)) else Restore.privateSlots net K (lanes k)
  inj' := by
    intro x y e
    dsimp only at e
    split_ifs at e with ex ey
    · exact ex.trans ey.symm
    · cases e
    · cases e
    · exact lanes.injective ((Restore.privateSlots net K).injective e)

def ports (a : FixedWindow.HeadIndex net) (lanes : PortId ↪ K) :
    PortId ↪ Ports (Pool net K) :=
  bankPorts a (arrange a lanes)

local notation "pin" => (ports node lanes)

variable (w : List Bool) (H : ℕ) {i : ℕ} (prev : Prefix net i)

local notation "Jₕ" => windowLength w H
local notation "Qₕ" => peak cfg.encoding w cfg.a H
local notation "Bₕ" => bits Jₕ Qₕ
local notation "gridRate" => PEJ5NativePlanHeader.Blueprint.scale (PEJ5NativePlanHeader.blueprint cfg j)
    (PEJ5NativePlanHeader.baseWidth cfg j)

/-- The same host prepares a single actual head. Use the two stacks of
the running prefix, and the binary word returned by this row's header.
No query, cache witness or new integer code is an input. -/
theorem head_in_bank (tags : PEJ5NativeHeadPrepare.Label macroAt ↪ Y) (ret : Y)
    (put : ∀ a : PEJ5NativeHeadPrepare.Label macroAt, body.code (tags a) =
      PEJ5NativeHeadPrepare.code pin (p := macroAt) (fun l => Boarding.labels D d Y (tags l)) (Boarding.labels D d Y ret) a)
    (gridAt : lanes 1 = slots (Work.arg .binary))
    (valid : cfg.Valid) (pre : prefixRun cfg w i = some prev) (hi : i < Jₕ)
    (m : stackMap)
    {z : List Bool} {s tick : ℕ} {t : RationalWord} {v : Fin (net j).headCount → RationalWord}
    (plan : PEJ5NativePlanHeader.Result cfg j w H i z s tick t v)
    (pins : Header.actualPins cfg j slots m z s t v)
    (hidden : Cursor) (x : Fin d → ℚ) (hx : HiddenAt hidden x)
    (source : m (scratch net K (lanes 0)) = wire hidden.right)
    (old : OnStacks m (left net K node) (.inr (Bank.cache node)) (prev.live.caches j h))
    (blank : ∀ k : PortId, 5 ≤ k.val → m (scratch net K (lanes k)) = [])
    (A : ℕ) (hw : frameWidth hidden ≤ A * Bₕ) :
    let a := A + gridRate
    let L := (widthFactor weightAt a + a + 1) * Bₕ
    ∃ (ref : PEJ5KVOnline.State net i) (xs : Fin d → RationalWord) (tail : List Cell)
        (p : HeadPrepared (weightAt).qkDim (weightAt).valueDim) (n : ℕ) (out : stackMap)
        (f : FramedInput i (weightAt).qkDim (weightAt).valueDim),
      Schedule145.reference cfg w i = some ref ∧
      hidden.right = wordCells xs ++ Cell.endRows :: tail ∧
      (∀ r, 0 < value (xs r).denominator ∧ (xs r).getValue = x r) ∧
      (∀ r, Fits (xs r) (a * Bₕ)) ∧
      prepareHead weightAt s xs (prev.live.caches j h) = some p ∧
      n ≤ blockFactor weightAt a * localWork Jₕ Qₕ ∧
      Runs (exe).step (Header.resume cfg body (tags (entry macroAt)) prev m)
        (Header.resume cfg body ret prev out) n ∧
      OnStacks out (left net K node) (.inr (Bank.cache node)) p.appended.appended.tape ∧
      out (scratch net K (lanes 4)) =
        storage (fun r => fractionOf (p.query r)) ++ m (scratch net K (lanes 4)) ∧
      p.query = I10.projectQuery weightAt x ∧
      (∀ r, Fits (fractionOf (p.query r)) (widthFactor weightAt a * Bₕ)) ∧
      ExtendsCache (prev.live.caches j h) p.appended.appended.tape ∧
      f.scale = 1 ∧ f.query = p.query ∧
      f.stored = I10.writeCache s (ref.cache j h) (I10.projectKV weightAt x) ∧
      f.birth = PEJ3BornWords.writeBirths s (ref.birth j h) ∧
      f.cacheEnd = p.appended.appended.tape ∧ f.rows (Fin.last i) = p.appended.readback.row ∧
      (f.rows (Fin.last i)).birth = s ∧
      (∀ r, ((f.rows (Fin.last i)).keys r).2.length ≤ L) ∧
      (∀ r, ((f.rows (Fin.last i)).values r).2.length ≤ L) ∧
      (∀ k, k ≠ pin 2 → k ≠ pin 3 → k ≠ pin 4 → out k = m k) := by
  intro a L
  obtain ⟨y,ref,found,_,hr,atRef,_⟩ := Schedule145.prefix_spec cfg w valid i
  cases Option.some.inj (pre.symm.trans found)
  obtain oldAt := atRef.2 j h
  obtain ⟨_,grid,small,wg,_⟩ := plan
  subst s
  obtain inst := bank_installed cfg Row.entry (resumeAt cfg (install cfg body)) (install cfg body).init (install cfg body).test
    (positionProgram cfg) (rowProgram cfg (install cfg body)) weightAt false node (arrange node lanes)
    (tags.trans (Restore.jumpBody Y d)) (Boarding.labels D d Y ret) put
  obtain (gr : m (pin 1) = (GridInput.binary z).cells) := by
    change m (scratch net K (lanes 1)) = z.map some
    rw [gridAt]; exact pins.1
  obtain (work : ∀ k : PortId, 5 ≤ k.val → m (pin k) = []) := by
    intro k e
    have h₂ : k ≠ 2 := by rintro rfl; exact (by decide : ¬ 5 ≤ (2 : PortId).val) e
    have h₃ : k ≠ 3 := by rintro rfl; exact (by decide : ¬ 5 ≤ (3 : PortId).val) e
    have eq : pin k = scratch net K (lanes k) := by
      change (if k = 3 then Sum.inr (Bank.cache node) else Bank.work (arrange node lanes k) :
        Ports (Pool net K)) = _
      rw [if_neg h₃]
      have hh : arrange node lanes k = Restore.privateSlots net K (lanes k) := if_neg h₂
      rw [hh]; rfl
    rw [eq]
    exact blank k e
  obtain (size : A * Bₕ ≤ a * Bₕ) := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  obtain (pad : gridRate * Bₕ ≤ a * Bₕ) := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  obtain jp := Nat.zero_lt_of_lt hi
  obtain ⟨xs,tail,p,n,eq,words,ok,run,cost,hq,fit,_,ext,made,inFit⟩ :=
    driver_prepareHead cfg (host cfg (install cfg body)) weightAt (.binary z) pin
      (fun l => Boarding.labels D d Y (tags l)) (Boarding.labels D d Y ret) inst
      (saved cfg.threshold body.init prev.accepted) m hidden x hx source gr
      (prev.live.caches j h) (ref.cache j h) (ref.birth j h) oldAt old.1 old.2 work
      a Jₕ Qₕ jp (hw.trans size) (by change (z.map some).length ≤ _; rw [List.length_map]; exact small.trans pad) (wg.trans pad)
  obtain (den : ∀ r, 0 < value (xs r).denominator) := fun r => (words r).1
  obtain ⟨_,_,f,unit,query,stored,birth,parked,lastEq,_⟩ :=
    PEJ5NativeScale.from_prepared weightAt (value z) xs x den (fun r => (words r).2)
      (prev.live.caches j h) (ref.cache j h) (ref.birth j h) oldAt p ok
  obtain ⟨hl,hright,oq⟩ := output_ports (K := Ports (Pool net K)) pin m p.appended.appended.tape
    (fun r => fractionOf (p.query r))
  obtain ⟨born,keys,vals,_⟩ := born_widths weightAt xs den a Bₕ (value z)
    (by unfold bits; omega) (wg.trans pad) inFit
  obtain rowEq := lastEq.trans made
  obtain (hsize : (f.rows (Fin.last i)).birth = value z) := by rw [rowEq]; exact born
  obtain (kw : ∀ r, ((f.rows (Fin.last i)).keys r).2.length ≤ L) := by rw [rowEq]; exact keys
  obtain (vw : ∀ r, ((f.rows (Fin.last i)).values r).2.length ≤ L) := by rw [rowEq]; exact vals
  obtain side := output_side (K := Ports (Pool net K)) pin m p.appended.appended.tape (fun r => fractionOf (p.query r))
  exact ⟨ref,xs,tail,p,n,outputBank (K := Ports (Pool net K)) pin m p.appended.appended.tape
    (fun r => fractionOf (p.query r)),f,hr,eq,words,inFit,ok,cost,run,⟨hl,hright⟩,oq,
    hq,(fun r => (fit r).2.2),ext,unit,query,stored,birth,parked,lastEq,hsize,kw,vw,side⟩

open PEJ5BirthCacheWidth (cacheCoeff prefix_history bounded_records prepareHead_cache_width
  rows_of_cells_eq windowBits_pos parked)
open PEJ3CacheValueProjection (CacheRow cacheCells)

/-- Use the very query operand decoded in head_in_bank. Widths of old
records come from their physical history, without identifying two
queries by equality of their projected keys. -/
theorem actual_history (valid : cfg.Valid) (ha : 1 ≤ cfg.a) (he : 0 < cfg.eps) (hd : d ≤ cfg.dmax)
    (pre : prefixRun cfg w i = some prev) (hi : i < Jₕ)
    (A s : ℕ) (grid : s ≤ A * Bₕ)
    (xs : Fin d → RationalWord) (x : Fin d → ℚ)
    (words : ∀ r, 0 < value (xs r).denominator ∧ (xs r).getValue = x r)
    (fit : ∀ r, Fits (xs r) (A * Bₕ))
    (p : HeadPrepared (weightAt).qkDim (weightAt).valueDim)
    (ok : prepareHead weightAt s xs (prev.live.caches j h) = some p)
    (f : FramedInput i (weightAt).qkDim (weightAt).valueDim)
    (same : f.cacheEnd = p.appended.appended.tape) :
    let B := max (cacheCoeff cfg) (widthFactor weightAt A + A + 1) * Bₕ
    ∃ (older : Fin i → CacheRow (weightAt).qkDim (weightAt).valueDim),
      prev.live.caches j h = parked older [] ∧
      f.rows = Fin.snoc (α := fun _ => CacheRow (weightAt).qkDim (weightAt).valueDim)
        older p.appended.readback.row ∧
      f.cacheTail = [] ∧
      (∀ r, PEJ5NativeScale.Cache.FitsRow (f.rows r) B) := by
  intro B
  obtain ⟨y,ref,found,_,_,atRef,_⟩ := Schedule145.prefix_spec cfg w valid i
  cases Option.some.inj (pre.symm.trans found)
  obtain ⟨older,old,rs⟩ := bounded_records
    (prefix_history cfg valid ha he hd w H i hi.le prev pre j h) (atRef.2 j h)
  have cap : (widthFactor weightAt A + A + 1)*Bₕ ≤ B :=
    Nat.mul_le_mul_right _ (le_max_right ..)
  have le : cacheCoeff cfg * Bₕ ≤ B := Nat.mul_le_mul_right _ (le_max_left ..)
  have wide (r) : PEJ5BirthCacheWidth.RowFits B (older r) :=
    ⟨(rs r).2.1.trans le,fun a => ((rs r).2.2.1 a).trans le,
      fun a => ((rs r).2.2.2 a).trans le⟩
  rw [old] at ok
  obtain ⟨dst,_,width,_⟩ := prepareHead_cache_width weightAt s xs x (fun r => (words r).1)
    (fun r => (words r).2) older [] (ref.birth j h) (ref.cache j h)
    (fun r => (rs r).1) A Bₕ B (windowBits_pos cfg w H) grid fit wide cap p ok
  rw [List.drop_nil] at dst
  let rows := Fin.snoc (α := fun _ => CacheRow (weightAt).qkDim (weightAt).valueDim)
    older p.appended.readback.row
  have cells : cacheCells (List.ofFn f.rows) = cacheCells (List.ofFn rows) :=
    List.reverse_injective (congrArg Cursor.left (same.trans dst))
  have eq := rows_of_cells_eq cells
  have tail : f.cacheTail = [] := List.cons.inj (congrArg Cursor.right (same.trans dst)) |>.2
  have bounded (r) : PEJ5NativeScale.Cache.FitsRow (f.rows r) B := by
    rw [eq]; exact width r
  exact ⟨older,old,eq,tail,bounded⟩

end
end Birth

namespace Feedback
open I4 I10 J5
open PEJ3CacheRoundCodes (RationalWord)
open PEJ5FramedRowAndCache (fractionOf emitHidden emit_framed layerPlan)
open PEJ5StoredRowReturn (frameWidth frameWidth_eq)
open LayerOutputResidual (Fits)
open PEJ3WeightEncode (encode_canonical encode_value)
open PEJ3BinaryWidths (length_le_of_value_le_pow)
open PEJ6QuadraticWindowGain (windowRadius)
open PEJ6StandardOnlineTrajectory (standardBaseline)

theorem round_den (s : ℕ) (x : ℚ) : (J1.roundDown s x).den ≤ 2^s := by
  let b := (2:ℕ)^s
  have hb : b ≠ 0 := by unfold b; positivity
  have eq : Rat.divInt ⌊(2:ℚ)^s * x⌋ b = J1.roundDown s x := by
    simp [Rat.divInt_eq_div,b,J1.roundDown]
  obtain ⟨m,hm,_,hd⟩ := Rat.divInt_num_den (Int.natCast_ne_zero.mpr hb) eq
  have hp : 1 ≤ m.natAbs := by omega
  have p := congrArg Int.natAbs hd
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at p
  exact (Nat.le_mul_of_pos_right _ hp).trans p.ge

theorem normalized_fits (x : ℚ) (d s : ℕ)
    (ha : |x| ≤ normalizedRadius d) (hd : x.den ≤ 2^s) :
    Fits (fractionOf x) ((d+1).size+s+1) := by
  have eq : (x.num.natAbs : ℚ)/x.den = |x| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,
      ← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) x.den),← abs_div,Rat.num_div_den]
  have hd' : 0 < (x.den:ℚ) := by exact_mod_cast x.den_pos
  have le : x.num.natAbs ≤ (d+1)*x.den := by
    unfold normalizedRadius at ha
    exact_mod_cast (div_le_iff₀ hd').mp (eq.le.trans ha)
  constructor
  · apply length_le_of_value_le_pow (encode_canonical x.num.natAbs)
    rw [encode_value,pow_add]
    exact le.trans (Nat.mul_le_mul (Nat.size_le.mp (le_refl _)).le hd)
  · apply length_le_of_value_le_pow (encode_canonical x.den)
    rw [encode_value]
    exact hd.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

variable {d D : ℕ} {net : Fin D → LayerWeights d} (cfg : Recognizer net) (j : Fin D)

theorem radii_ok (hv : cfg.Valid) (w : List Bool) (i : ℕ) (l : Fin D) : 0 ≤ radii cfg w i l := by
  cases mode : cfg.encoding with
  | none =>
    simp only [radii,mode]
    exact (by positivity : (0:ℚ) ≤ (d:ℚ)+1).trans (normalizedRadius_le_noPERadius _ _)
  | geometric B =>
    have hb : 1 < B := by simpa [Recognizer.Valid,mode] using hv
    have base := GeometricClock.baseline_nonneg cfg B hb w l
    simp only [radii,mode,PEJ6StandardOnlineTrajectory.standardRadius,windowRadius]
    split
    · exact mul_nonneg base (Nat.cast_nonneg _)
    · exact base

/-- Uniform in the residual. In particular the incoming feedback width
does not enter the bound used to start the next row. -/
theorem tail_fits (hv : cfg.Valid) (he : 0 < cfg.eps) (ha : 1 ≤ cfg.a)
    (hd : d ≤ cfg.dmax) (w : List Bool) (i : ℕ) (r : Fin d → ℚ) (l : Fin d) :
    let p := layerPlan net (radii cfg w i) j cfg.eps (position cfg w).pe cfg.a 1
      (lengthArg cfg.encoding w) cfg.dmax i
    Fits (fractionOf (rationalLayerTail (net j) (cfg.bias j) cfg.eps p true r l))
      ((d+1).size+p.1+1) := by
  intro p
  let R := radii cfg w i
  let pe := (position cfg w).pe
  let len := lengthArg cfg.encoding w
  let q := rowPrecision cfg.a 1 len (i+1)
  let C := modelEvalConstant net cfg.eps R
  let M := modelFactors net cfg.eps R
  have hr : ∀ k, 0 ≤ R k := radii_ok cfg hv w i
  have hc := modelEvalConstant_ge_one net cfg.eps R
  have hq : 1 ≤ q := Nat.mul_pos ha (pow_pos (by omega) _)
  have hm : (3:ℚ) ≤ M j := (net j).factorM_ge_three cfg.eps (R j) he.le (hr j)
  have ht : (p.2:ℝ) ≤ 1 := by
    have ht' : (headWritePlan pe q cfg.dmax C M j).2 ≤ 1/6 := by
      cases pe
      · exact noPEBudget_le_one_sixth q C (M j) hq hc hm
      · exact peBudget_le_one_sixth q C (M j) hq hc hm
    have one : p.2 ≤ (1:ℚ) := ht'.trans (by norm_num)
    exact_mod_cast one
  let y := ffnResidual (net j) (cfg.bias j) (normalizeWithPlan p false cfg.eps r)
  let out := normalizeWithPlan p true cfg.eps y
  let _ : NeZero d := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt l.isLt)⟩
  have err := normalizeWithPlan_error pe cfg.a 1 len (i+1) cfg.dmax C M j true cfg.eps y
    hd he (zero_lt_one.trans_le hc) (modelFactors_pos net cfg.eps R he.le hr)
  have rad : ‖realVector out‖ ≤ (normalizedRadius d:ℝ) :=
    stored_normalized_norm_le (fun k => (y k:ℝ)) cfg.eps (by exact_mod_cast he) _ (err.trans ht)
  have coord := (PiLp.norm_apply_le (realVector out) l).trans rad
  change ‖(out l:ℝ)‖ ≤ (normalizedRadius d:ℝ) at coord
  rw [Real.norm_eq_abs] at coord
  apply normalized_fits (out l) d p.1
  · exact_mod_cast coord
  · unfold out normalizeWithPlan normalizeOnGrid J4.normalize
    dsimp only [layerGrid,if_true]
    exact round_den _ _

def coefficient (cfg : Recognizer net) (j : Fin D) := (d+1).size + (PEJ5NativePlanHeader.blueprint cfg j).scale
    (PEJ5NativePlanHeader.baseWidth cfg j) + 1

theorem feedback_width (hv : cfg.Valid) (he : 0 < cfg.eps) (ha : 1 ≤ cfg.a)
    (hd : d ≤ cfg.dmax) (w : List Bool) (H i : ℕ) {z : List Bool} {s ticks : ℕ}
    {t : RationalWord} {v : Fin (net j).headCount → RationalWord}
    (plan : PEJ5NativePlanHeader.Result cfg j w H i z s ticks t v) (r : Fin d → ℚ) :
    let B := bits (windowLength w H) (peak cfg.encoding w cfg.a H)
    let y := rationalLayerTail (net j) (cfg.bias j) cfg.eps (s,t.getValue) true r
    (∀ l, Fits (fractionOf (y l)) (coefficient cfg j * B)) ∧
      frameWidth (emitHidden y).input ≤ d*(2*coefficient cfg j+4)*B := by
  intro B y
  have one : 1 ≤ B := by unfold B bits; omega
  have fit (l : Fin d) : Fits (fractionOf (y l)) (coefficient cfg j * B) := by
    obtain ⟨_,_,_,hs,eq,_⟩ := plan
    have here := tail_fits cfg j hv he ha hd w i r l
    dsimp only at here
    rw [← eq] at here
    have le : (d+1).size+s+1 ≤ coefficient cfg j * B := by
      rw [coefficient,add_mul,add_mul,one_mul]
      exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ one) hs) one
    exact ⟨here.1.trans le,here.2.trans le⟩
  refine ⟨fit,?_⟩
  rw [emitHidden,emit_framed]
  change frameWidth ⟨[],PEJ3CacheRoundCodes.wordCells (fun l => fractionOf (y l)) ++ [PEJ3ScoreTape.Cell.endRows]⟩ ≤ _
  rw [frameWidth_eq (fun l => fractionOf (y l)) [] []]
  refine (PEJ5NativeLayerTail.Width.wordCells_length_le _ fit).trans ?_
  rw [Nat.mul_assoc d,add_mul,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ one) _)

end Feedback

namespace HeadScale
open Return PEJ5NativeScale
open PEJ5NativeLayerTail (Mem overlay overlay_at overlay_away overlay_self Cmd)
open PEJ5StoredRowReturn (Block OnStacks)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3CacheValueProjection (CacheRow cacheCells)
open PEJ3ScoreTape (Cell)
open PEJ3BitSubtract (value)
open PEJ5FramedRowAndCache (HeadPrepared fractionOf scaleFromCache)
open LayerOutputResidual (Fits)
open StoredFrames (wire storage)
open PEJ5NativeScale.Bus (Full frame queryWords)
open PEJ5NativeLayerTail

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000

variable {k v : ℕ} {T : Type}

/-- The four split operands are read at their actual header lanes.
There is no demand for a second copy of the norm or query. -/
def divisor (b : Fin 4) : Full k v T :=
  .inr (.inr (.inl (.inl (Fin.castLE (by decide) b))))

theorem inputs {X : Type} (ports : Full k v T ↪ X) (m : Mem X)
    (p : HeadPrepared k v) (tail : List Symbol) (t u : RationalWord)
    (leftIn : m (ports Bus.left) = wire p.appended.appended.tape.left)
    (queryIn : m (ports Bus.query) = storage (queryWords p) ++ tail)
    (t₁ : m (ports (divisor 0)) = Static.signed (Static.splitWord t false))
    (t₂ : m (ports (divisor 1)) = Static.signed (Static.splitWord t true))
    (u₁ : m (ports (divisor 2)) = Static.signed (Static.splitWord u false))
    (u₂ : m (ports (divisor 3)) = Static.signed (Static.splitWord u true))
    (fresh : ∀ r, r ≠ Bus.left → r ≠ Bus.query → (∀ b, r ≠ divisor b) → m (ports r) = []) :
    m ∘ ports = frame p tail t u [] := by
  funext r
  by_cases l : r = Bus.left
  · subst r; exact leftIn
  by_cases q : r = Bus.query
  · subst r; exact queryIn
  by_cases h : ∃ b, r = divisor b
  · obtain ⟨b,rfl⟩ := h
    fin_cases b
    · exact t₁
    · exact t₂
    · exact u₁
    · exact u₂
  rw [Function.comp_apply,fresh r l q (fun b e => h ⟨b,e⟩)]
  rcases r with ((a|a)|(i|((i|i)|i)))
  · rfl
  · rfl
  · fin_cases i
    · exact (l rfl).elim
    · exact (q rfl).elim
    · rfl
  · fin_cases i
    · exact (h ⟨0,rfl⟩).elim
    · exact (h ⟨1,rfl⟩).elim
    · exact (h ⟨2,rfl⟩).elim
    · exact (h ⟨3,rfl⟩).elim
    · rfl
    · rfl
  · simp [frame,Bus.packed,Bus.state,Bus.backing]
  · rfl

/-- At width zero the prescribed bracket is [1,1]. There is no search
or dot product to run. The value width is unrestricted. -/
theorem zero_scale (tol bound : ℚ) : J3.headScale 0 tol bound = 1 := by
  have step (δ : ℚ) : J4.bisectionFuel δ 1 1 = 0 := by
    simp [J4.bisectionFuel]
  simp [J3.headScale,J3.scaleDen,step,J4.sqrtBracket]

/-- Specialize the code at the fixed model dimension. Both branches use
the same scratch interface and leave the cache and query in place. -/
theorem scale_code (k v c : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (cmd : Cmd (Full k v T)) (K : ℕ),
    ∀ {n : ℕ} (p : HeadPrepared k v)
      (rows : Fin (n+1) → CacheRow k v) (birth : Fin (n+1) → ℕ)
      (stored : Fin (n+1) → I10.KV k v) (tail : List PEJ3ScoreTape.Cell),
      (∀ i, PEJ3CacheBirthWrite.Represents (rows i) (birth i) (stored i)) →
      p.appended.appended.tape = ⟨(cacheCells (List.ofFn rows)).reverse,.endRows::tail⟩ →
      ∀ (suffix : Tape) (τ V : RationalWord), 0 < τ.getValue →
      0 < value τ.denominator → 0 < value V.denominator →
      ∀ B J Q : ℕ, n+1 ≤ J → B ≤ c*bits J Q →
      Fits τ B → Fits V B → (∀ i, Fits (queryWords p i) B) → (∀ i, Cache.FitsRow (rows i) B) →
      ∃ s t, scaleFromCache n v τ.getValue V.getValue p.query p.appended.appended.tape = some s ∧
        s.cacheAfter = p.appended.appended.tape ∧ t ≤ K*localWork J Q ∧
        Exec cmd (frame p suffix τ V []) (frame p suffix τ V (Active.word (fractionOf s.scale))) t := by
  cases k with
  | succ k => exact Bus.program_exec (k+1) v c (Nat.succ_pos k)
  | zero =>
    let dst : Full 0 v Unit := Bus.output
    let xs := Active.word (fractionOf 1)
    exact ⟨Unit,inferInstance,inferInstance,Active.literal dst xs,xs.length+1,by
      intro n p rows birth stored tail rep parked suffix τ V _ _ _ B J Q hj _ _ _ _ _
      have framed := PEJ5FramedRowAndCache.scaleFromCache_framed τ.getValue V.getValue
        p.query rows birth stored rep tail
      dsimp only at framed
      rw [zero_scale,← parked] at framed
      have low : 1 ≤ localWork J Q := by
        have u : 1 ≤ bits J Q := by unfold bits; omega
        have pos : 1 ≤ J := by omega
        exact u.trans ((bits_le_readLimit (D := 0) pos).trans (readLimit_le pos))
      let m : Mem (Full 0 v Unit) := frame p suffix τ V []
      obtain ⟨_,_,empty,word,kept⟩ := Bus.frame_ports (T := Unit) p suffix τ V (fractionOf 1)
      have eq : frame (T := Unit) p suffix τ V xs = update m dst (xs ++ m dst) := by
        funext r
        by_cases e : r = dst
        · subst r
          rw [Function.update_self]
          change _ = xs ++ frame (T := Unit) p suffix τ V [] Bus.output
          rw [empty,List.append_nil]
          exact word
        · rw [Function.update_of_ne e]; exact kept _ e
      have run := Active.literal_exec dst xs m
      rw [← eq] at run
      exact ⟨_,_,framed,rfl,Nat.le_mul_of_pos_right _ low,run⟩⟩

/-- Compile the complete cache fold and the bisection into the caller's
table before seeing w or H. At invocation the stacks are those left by
the preparation code. The only changed port receives the canonical scale. -/
theorem install_fold (k v c : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (cmd : Cmd (Full k v T)) (rate : ℕ),
    ∀ {d D : ℕ} {net : Fin D → I4.LayerWeights d} {K Y V : Type}
      [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
      (cfg : Recognizer net) (body : BodyCode cfg K Y V)
      (slots : Full k v T ↪ Fin 2 ⊕ Extra net K) (tags : Fin cmd.span ↪ Y) (ret : Y),
      (∀ l, body.code (tags l) = Native.instructions slots cmd
        (tags.trans (Restore.jumpBody Y d)) (Boarding.labels D d Y ret) l) →
    ∀ {n : ℕ} (p : HeadPrepared k v)
      (rows : Fin (n+1) → CacheRow k v) (birth : Fin (n+1) → ℕ)
      (stored : Fin (n+1) → I10.KV k v) (tail : List PEJ3ScoreTape.Cell),
      (∀ l, PEJ3CacheBirthWrite.Represents (rows l) (birth l) (stored l)) →
      p.appended.appended.tape = ⟨(cacheCells (List.ofFn rows)).reverse,.endRows::tail⟩ →
    ∀ (suffix : List Symbol) (τ q : RationalWord),
      0 < τ.getValue → 0 < value τ.denominator → 0 < value q.denominator →
    ∀ B J Q : ℕ, n+1 ≤ J → B ≤ c*bits J Q →
      Fits τ B → Fits q B → (∀ i, Fits (queryWords p i) B) → (∀ l, Cache.FitsRow (rows l) B) →
    ∀ (m : Mem (Ports (Pool net K))) (store : Comparison.Store cfg.threshold V)
      (head : FixedWindow.HeadIndex net),
      let port := Native.ports (net := net) (I := Lanes) slots
      let loc := Boarding.labels D d Y
      m (.inr (Bank.cache head)) = wire p.appended.appended.tape.right →
      m ∘ port = frame p suffix τ q [] →
      ∃ s ticks out, scaleFromCache n v τ.getValue q.getValue p.query p.appended.appended.tape = some s ∧
        s.cacheAfter = p.appended.appended.tape ∧ ticks ≤ rate * localWork J Q ∧
        Runs (deployed cfg (install cfg body)).step
          ⟨some (loc (tags ⟨0,cmd.span_pos⟩)),(none,store),m⟩
          ⟨some (loc ret),(none,store),out⟩ ticks ∧
        OnStacks out (port Bus.left) (.inr (Bank.cache head)) s.cacheAfter ∧
        out (port Bus.query) = storage (queryWords p) ++ suffix ∧
        out (port Bus.output) = wire (encodeRational (fractionOf s.scale)) ∧
        ∀ r, r ≠ port Bus.output → out r = m r := by
  obtain ⟨T,ft,dt,cmd,rate,start⟩ := scale_code k v c
  refine ⟨T,ft,dt,cmd,rate,?_⟩
  intro d D net K Y V dk fk fy fv cfg body slots tags ret put n p rows birth stored tail rep
    parked suffix τ q ht pt pv B J Q hj hw hτ hq width bounds m reg head port loc right ready
  let pr := install cfg body
  obtain ⟨s,ticks,got,same,cost,exec⟩ :=
    start p rows birth stored tail rep parked suffix τ q ht pt pv B J Q hj hw hτ hq width bounds
  have run := Native.installed_runs cfg Row.entry (resumeAt cfg pr) pr.init pr.test
    (positionProgram cfg) (rowProgram cfg pr) slots cmd (tags.trans (Restore.jumpBody Y d))
    (loc ret) put m reg exec
  let w := fractionOf s.scale
  let out := overlay port m (frame p suffix τ q (Active.word w))
  have cache : out (.inr (Bank.cache head)) = wire s.cacheAfter.right := by
    unfold out port
    rw [Native.cache_preserved,same,right]
  have begin : overlay port m (frame p suffix τ q []) = m := by
    rw [← ready]; exact overlay_self _ _
  have stopped : Runs (deployed cfg pr).step
      ⟨some (loc (tags ⟨0,cmd.span_pos⟩)),(none,reg),m⟩ ⟨some (loc ret),(none,reg),out⟩ ticks := by
    change Runs (deployed cfg pr).step
      ⟨some (loc (tags ⟨0,cmd.span_pos⟩)),(none,reg),overlay port m (frame p suffix τ q [])⟩
      ⟨some (loc ret),(none,reg),out⟩ ticks at run
    erw [begin] at run
    exact run
  obtain ⟨leftEq,queryEq,_,write,stay⟩ := Bus.frame_ports (T := T) p suffix τ q w
  have keep (r) (ne : r ≠ port Bus.output) : out r = m r := by
    by_cases h : ∃ i, r = port i
    · obtain ⟨i,rfl⟩ := h
      exact (overlay_at _ _ _ _).trans ((stay i (fun eq => ne (congrArg port eq))).trans
        (congrFun ready i).symm)
    · exact overlay_away _ _ _ (fun i e => h ⟨i,e.symm⟩)
  refine ⟨s,ticks,out,got,same,cost,stopped,⟨?_,cache⟩,?_,?_,keep⟩
  · rw [same]
    exact (overlay_at _ _ _ _).trans ((stay _ (by intro h; cases h)).trans leftEq)
  · exact (overlay_at _ _ _ _).trans ((stay _ (by intro h; cases h)).trans queryEq)
  · exact (overlay_at _ _ _ _).trans write

end
end HeadScale

namespace Ingress
open Return Shift PEJ5ShiftFrameIO
open PEJ5NativeLayerTail (Cmd Mem overlay overlay_at)
open PEJ3ScoreTape (Cursor Cell)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ5StoredRowReturn (Block feedbackFrame_eq)
open PEJ5FramedOnlineEvaluator (PositionResult shiftInput)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ3BitSubtract (value)
open StoredFrames (wire storage)
open LayerOutputResidual (Fits)

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
    (cfg : Recognizer net) (body : BodyCode cfg K Y V)
    (P : PEJ5NativeLayerTail.Static.Panel (shifted (d := d)))
    (slots : Key P ↪ Fin 2 ⊕ Extra net K)

local notation "livePort" => (Bank.positions (Row.dst,true) : Ports (Pool net K))
local notation "hostPorts" => ports (net := net) P (Row.dst,true) slots
local notation "blockIO" => Cmd.rename hostPorts (PEJ5ShiftFrameIO.code P)
local notation "labelsAt" => Boarding.labels D d Y
local notation "target" => deployed cfg (install cfg body)

omit [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V] in
theorem live_offset (w : List Bool) (i : ℕ) (p : PositionResult) (hk : cfg.k0 = 1)
    (ev : (position cfg w).evaluate cfg.a 1 (lengthArg cfg.encoding w) i = some p)
    (suffix : List Symbol) :
    offsetWire cfg w i ++ none :: suffix =
      storage (fun _ : Fin 1 => fractionOf p.offset) ++ suffix := by
  have eq : (position cfg w).evaluate cfg.a cfg.k0 w.length i = some p := by
    rw [hk]
    cases mode : cfg.encoding with
    | geometric B => rw [mode,geom_length] at ev; exact ev
    | none =>
      have hn : position cfg w = .none := by simp [position,mode]
      rw [hn] at ev ⊢
      exact ev
  rw [offsetWire_of_evaluate cfg w i p eq]
  simp [storage,wordCells,List.ofFn_succ,wire,List.append_assoc]

def ioCode (tags : Fin (blockIO).span ↪ Y) (ret : Y) (V : Type) : Fin (blockIO).span → Op net (Extra net K) (Block d ⊕ Y)
    (Return.Reg cfg.threshold V) :=
  Cmd.block (Function.Embedding.refl _) blockIO (fun a => labelsAt (tags a)) (labelsAt ret)

theorem identity_overlay {X : Type} (m b : Mem X) :
    overlay (Function.Embedding.refl _) b m = m := by
  funext i
  exact overlay_at (Function.Embedding.refl _) b m i

/-- Both real input frames are consumed. The tails are left intact
even if the preceding position had a different precision. -/
theorem shifted_run (tags : Fin (blockIO).span ↪ Y) (ret : Y)
    (put : ∀ a, body.code (tags a) = ioCode cfg P slots tags ret V a)
    (reg : Comparison.Store cfg.threshold V) (w : List Bool) (H i : ℕ)
    (hi : i < windowLength w H) (hk : cfg.k0 = 1)
    (p : PositionResult) (ev : (position cfg w).evaluate cfg.a 1 (lengthArg cfg.encoding w) i = some p)
    (m : Mem (Ports (Pool net K))) (x : Fin d → RationalWord) (tail tail₂ : List Symbol)
    (src : m (Bank.work (slots (hidden P))) = storage x ++ tail)
    (pos : m livePort = offsetWire cfg w i ++ none :: tail₂)
    (free : ∀ k, k ≠ hidden P → k ≠ offset P → m (Bank.work (slots k)) = [])
    (hp : ∀ j, 0 < value (x j).denominator)
    {B A : ℕ} (fit : ∀ j, Fits (x j) B) (ho : Fits (fractionOf p.offset) B)
    (le : B ≤ A*(windowLength w H * bits (windowLength w H) (peak cfg.encoding w cfg.a H))) :
    let y := shifted (packed x p.offset)
    let out := update (update (update m (Bank.work (slots (hidden P))) tail)
        livePort tail₂) (Bank.work (slots (result P))) (storage y)
    ∃ z, shiftInput d ⟨[],wordCells x ++ [Cell.endRows]⟩ p.offset = some z ∧
      z.tape.input = ⟨[],wordCells y ++ [Cell.endRows]⟩ ∧
      (∀ j, 0 < value (y j).denominator) ∧ (∀ j, Fits (y j) (P.C*(B+1))) ∧
      ∃ n ≤ PEJ5ShiftFrameIO.C P * (A+1)^2 * localWork (windowLength w H)
        (peak cfg.encoding w cfg.a H),
      Runs (target).step
        ⟨some (labelsAt (tags ⟨0,(blockIO).span_pos⟩)),(none,reg),m⟩
        ⟨some (labelsAt ret),(none,reg),out⟩ n := by
  intro y out
  have ready (k) : m (hostPorts k) = PEJ5ShiftFrameIO.start P x (fractionOf p.offset) tail tail₂ k := by
    rw [start_eq]
    by_cases off : k = offset P
    · subst k
      rw [ports_offset,if_neg (by simp [PEJ5ShiftFrameIO.hidden,PEJ5ShiftFrameIO.offset]),if_pos rfl,pos,live_offset cfg w i p hk ev]
    rw [ports_work _ _ _ _ off,if_neg off]
    split
    · subst k; exact src
    · exact free k (by assumption) off
  obtain ⟨fit',n,cost,exec⟩ :=
    run_positions P (Row.dst,true) slots m x (fractionOf p.offset) tail tail₂ B fit ho ready
  obtain ⟨z,eq,shape,den⟩ := real_shift x [] [] p.offset hp
  refine ⟨z,eq,shape,den,fit',n,cost.trans (shift_clock (Nat.zero_lt_of_lt hi) le _),?_⟩
  have run := Cmd.block_runs (A := Pool net K) (Function.Embedding.refl _) (target).m
    m reg exec (fun a => labelsAt (tags a)) (labelsAt ret) (fun a => put a)
  unfold Cmd.atPC at run
  erw [identity_overlay,identity_overlay] at run
  exact run

end
end Ingress

namespace Dispatch
open PEJ5NativeLayerTail (Cmd)
open PEJ5NativeScale

open PEJ5NativeScale.Bus (Full queryWords)
open PEJ5FramedRowAndCache (scaleFromCache)
open PEJ3CacheRoundCodes (encodeRational)
open HeadScale (divisor)
open Return PEJ5NativeHeadPrepare
open PEJ5StoredRowReturn (Block OnStacks saved frameWidth)
open PEJ5NativePlanHeader (Registers)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (Cursor Cell)
open PEJ5FramedRowAndCache (HiddenAt prepareHead HeadPrepared fractionOf ExtendsCache)
open PEJ3FramedHeadBitTime (FramedInput)
open LayerOutputResidual (Fits)
open StoredFrames (wire storage)
open PEJ4NativeRoot

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (j : Fin D) (h : Fin (net j).headCount)

local notation "Wₕ" => (I4.LayerWeights.heads (net j) h)
local notation "blockₕ" => (headBlock Wₕ false)
local notation "headId" => (Sigma.mk j h : FixedWindow.HeadIndex net)
local notation "rateₕ" => PEJ5NativePlanHeader.Blueprint.scale (PEJ5NativePlanHeader.blueprint cfg j)
    (PEJ5NativePlanHeader.baseWidth cfg j)

def cap (A : ℕ) : ℕ :=
  max (PEJ5BirthCacheWidth.cacheCoeff cfg) (widthFactor Wₕ (A + rateₕ) + (A + rateₕ) + 1)

/-- Name the four split fields of the current header in the order
consumed by the real scale command. -/
def tap (a : Fin 4) : Work.Key (Registers cfg j) :=
  Work.arg (.output (if a.val < 2 then none else some h) (some (decide (a.val % 2 = 1))))

/-- All code and the bound are fixed before input. The caller assigns
lanes, but supplies neither an intermediate query nor an enlarged cache.
The score scale is for this very history, including the fresh record. -/
theorem prepare_to_scale (A : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T)
      (cmd : Cmd (Full (Wₕ).qkDim (Wₕ).valueDim T)) (C F : ℕ),
    ∀ {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
      (body : BodyCode cfg K Y V)
      (slots : Work.Key (Registers cfg j) ↪ K) (lanes : PortId ↪ K)
      (bus : Full (Wₕ).qkDim (Wₕ).valueDim T ↪ Fin 2 ⊕ Extra net K)
      (tags : PEJ5NativeHeadPrepare.Label blockₕ ↪ Y) (labels : Fin cmd.span ↪ Y) (ret : Y),
    let port := PEJ5NativeLayerTail.Native.ports (net := net) (I := Lanes) bus
    let pin := Birth.ports headId lanes
    let loc := Boarding.labels D d Y
    let enter := labels ⟨0,cmd.span_pos⟩
    (∀ a : PEJ5NativeHeadPrepare.Label blockₕ, body.code (tags a) =
      PEJ5NativeHeadPrepare.code pin (p := blockₕ) (fun l => loc (tags l)) (loc enter) a) →
    (∀ a, body.code (labels a) = PEJ5NativeLayerTail.Native.instructions bus cmd
      (labels.trans (Restore.jumpBody Y d)) (loc ret) a) →
    lanes 1 = slots (Work.arg .binary) →
    port Bus.left = pin 2 → port Bus.query = pin 4 →
    (∀ b, port (divisor b) = scratch net K (slots (tap cfg j h b))) →
    (∀ g, let r := scratch net K (slots (Work.arg (.output g none)))
      r ≠ pin 2 ∧ r ≠ pin 3 ∧ r ≠ pin 4 ∧ r ≠ port Bus.output) →
    cfg.Valid → 1 ≤ cfg.a → 0 < cfg.eps → d ≤ cfg.dmax →
    ∀ (w : List Bool) (H i : ℕ) (prev : Prefix net i),
    let J := windowLength w H
    let Q := peak cfg.encoding w cfg.a H
    let B := cap cfg j h A * bits J Q
    prefixRun cfg w i = some prev → i < J →
    ∀ (m : Ports (Pool net K) → List Symbol)
      {z : List Bool} {s tick : ℕ} {t : RationalWord} {v : Fin (net j).headCount → RationalWord},
    PEJ5NativePlanHeader.Result cfg j w H i z s tick t v →
    Header.actualPins cfg j slots m z s t v →
    ∀ (src : Cursor) (x : Fin d → ℚ), HiddenAt src x → frameWidth src ≤ A * bits J Q →
    m (scratch net K (lanes 0)) = wire src.right →
    OnStacks m (left net K headId) (.inr (Bank.cache headId)) (prev.live.caches j h) →
    (∀ k : PortId, 5 ≤ k.val → m (scratch net K (lanes k)) = []) →
    m (pin 4) = [] →
    (∀ a, a ≠ Bus.left → a ≠ Bus.query → (∀ b, a ≠ divisor b) → m (port a) = []) →
    ∃ (ref : PEJ5KVOnline.State net i) (xs : Fin d → RationalWord) (tail : List Cell) (p : HeadPrepared (Wₕ).qkDim (Wₕ).valueDim)
      (f : FramedInput i (Wₕ).qkDim (Wₕ).valueDim) (scale : PEJ5FramedRowAndCache.ScaleResult)
      (ticks : ℕ) (out : Ports (Pool net K) → List Symbol),
      Schedule145.reference cfg w i = some ref ∧
      src.right = wordCells xs ++ Cell.endRows :: tail ∧
      (∀ r, 0 < value (xs r).denominator ∧ (xs r).getValue = x r) ∧
      prepareHead Wₕ s xs (prev.live.caches j h) = some p ∧
      p.query = I10.projectQuery Wₕ x ∧
      PEJ5LayerParameterWidth.AtWidth cfg j w i z s t v
        (PEJ5LayerParameterWidth.coefficient cfg * bits J Q) ∧
      1 ≤ (v h).getValue ∧
      PEJ3Installed.Front.Fields f t (v h) (bits J Q) J F ∧
      f.query = p.query ∧ f.scale = scale.scale ∧ f.cacheEnd = p.appended.appended.tape ∧ f.cacheTail = [] ∧
      f.stored = I10.writeCache s (ref.cache j h) (I10.projectKV Wₕ x) ∧
      f.birth = PEJ3BornWords.writeBirths s (ref.birth j h) ∧
      ExtendsCache (prev.live.caches j h) p.appended.appended.tape ∧
      (∀ r, Fits (queryWords p r) B) ∧ (∀ r, PEJ5NativeScale.Cache.FitsRow (f.rows r) B) ∧
      scaleFromCache i (Wₕ).valueDim t.getValue (v h).getValue p.query f.cacheEnd = some scale ∧
      scale.scale = J3.headScale (Wₕ).qkDim (J3.scoreTolerance t.getValue (v h).getValue)
        (J3.dotBound p.query f.stored) ∧
      ticks ≤ C * localWork J Q ∧
      Runs (deployed cfg (install cfg body)).step
        (Header.resume cfg body (tags (entry blockₕ)) prev m)
        (Header.resume cfg body ret prev out) ticks ∧
      OnStacks out (port Bus.left) (.inr (Bank.cache headId)) f.cacheEnd ∧
      out (port Bus.query) = wire (PEJ3Installed.Front.Query.query f ++ [Cell.endRows]) ∧
      out (port Bus.output) = wire (encodeRational (PEJ3Installed.Front.Query.scale f)) ∧
      out (scratch net K (slots (Work.arg (.output none none)))) = PEJ5NativeLayerTail.Active.word t ∧
      out (scratch net K (slots (Work.arg (.output (some h) none)))) = PEJ5NativeLayerTail.Active.word (v h) ∧
      (∀ a, a ≠ pin 2 → a ≠ pin 3 → a ≠ pin 4 → a ≠ port Bus.output → out a = m a) := by
  let a := A + rateₕ
  obtain ⟨T,ft,dt,cmd,rate,fold⟩ :=
    HeadScale.install_fold (Wₕ).qkDim (Wₕ).valueDim (cap cfg j h A)
  obtain ⟨F,front⟩ := PEJ5ScaleFrontFields.scale_front_fields (Wₕ).qkDim (Wₕ).valueDim (cap cfg j h A)
  refine ⟨T,ft,dt,cmd,blockFactor Wₕ a + rate,F,?_⟩
  intro K Y V dk fk fy fv body slots lanes bus tags labels ret port pin loc enter
    put installed grid l q access original valid ha he hd w H i prev J Q B pre hi m z s tick t v plan
    pins src x hidden hw source old empty queryEmpty vacant
  obtain ⟨ref,xs,tail,p,n,mid,f,reference,words,den,inputFit,ok,cost,run,cache,
    query,identity,queryFit,ext,_,_,fs,fb,fp,_,_,_,_,away⟩ :=
    Birth.head_in_bank cfg body j h slots lanes w H prev tags enter put grid valid pre hi
      m plan pins src x hidden source old empty A hw
  have parameters := PEJ5LayerParameterWidth.of_result_factor plan le_rfl
  have pos := PEJ5LayerParameterWidth.value_ge_one plan valid h
  obtain ⟨_,_,_,hs,_,pt,ht,fit,range,_⟩ := plan
  have gs : rateₕ * bits J Q ≤ a * bits J Q := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  obtain ⟨_,_,_,endRows,width⟩ := Birth.actual_history cfg j h w H prev valid ha he hd pre hi
    a s (hs.trans gs) xs x den inputFit p ok f fp
  have c : widthFactor Wₕ a + a + 1 ≤ cap cfg j h A := le_max_right ..
  have high : a * bits J Q ≤ B := Nat.mul_le_mul_right _ (le_trans (by omega) c)
  have bound : widthFactor Wₕ a * bits J Q ≤ B := Nat.mul_le_mul_right _ (le_trans (by omega) c)
  have qFit (r) : Fits (queryWords p r) B :=
    ⟨(queryFit r).1.trans bound,(queryFit r).2.trans bound⟩
  have τFit : Fits t B :=
    ⟨fit.1.trans (gs.trans high),fit.2.trans (gs.trans high)⟩
  have vFit : Fits (v h) B :=
    ⟨(range h).2.2.1.trans (gs.trans high),(range h).2.2.2.trans (gs.trans high)⟩
  have side (r) (hl : r ≠ Bus.left) (hq : r ≠ Bus.query) : mid (port r) = m (port r) := by
    apply away
    · rw [← l]; exact fun e => hl (port.injective e)
    · intro e; cases e
    · rw [← q]; exact fun e => hq (port.injective e)
  have tapAt (b : Fin 4) : mid (port (divisor b)) = m (scratch net K (slots (tap cfg j h b))) :=
    (side _ (by intro e; cases e) (by intro e; cases e)).trans (congrArg m (access b))
  have splitInput : mid ∘ port = Bus.frame p [] t (v h) [] := by
    apply HeadScale.inputs
    · rw [l]; exact cache.1
    · rw [q]; change m (scratch net K (lanes 4)) = [] at queryEmpty; rw [queryEmpty] at query; exact query
    · rw [tapAt]; exact pins.2.2.1 false
    · rw [tapAt]; exact pins.2.2.1 true
    · rw [tapAt]; exact (pins.2.2.2.2 h).2 false
    · rw [tapAt]; exact (pins.2.2.2.2 h).2 true
    · exact fun r hl hq off => (side r hl hq).trans (vacant r hl hq off)
  obtain ⟨scale,n',out,got,kept,cost',run',post,query',dst,rest⟩ :=
    fold cfg body bus labels ret installed p f.rows f.birth f.stored f.cacheTail
      f.represented fp.symm [] t (v h) ht pt (range h).1 B J Q hi le_rfl
      τFit vFit qFit width mid (saved cfg.threshold body.init prev.accepted) headId cache.2 splitInput
  have small : 1 ≤ bits J Q := by unfold bits; omega
  have big : J ≤ 2 ^ bits J Q := by
    have clog : J+1 ≤ 2 ^ Nat.clog 2 (J+1) :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
    exact (Nat.le_succ _).trans (clog.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))
  obtain ⟨u,uq,us,uc,rowsEq,ub,ust,_,wireQ,_,wireS,fields⟩ :=
    front small hi big p f.rows f.birth f.stored f.cacheTail f.represented fp.symm
      t (v h) ht pt (range h).1 τFit vFit qFit width scale got kept
  have uc' := uc.trans kept
  have frameEq := uc'.trans fp.symm
  have tailEq : u.cacheTail = f.cacheTail :=
    (List.cons.inj (congrArg Cursor.right frameEq)).2
  have wide : ∀ r, PEJ5NativeScale.Cache.FitsRow (u.rows r) B := by
    rw [rowsEq]; exact width
  rw [← fp] at got
  have framed := PEJ5FramedRowAndCache.scaleFromCache_framed t.getValue (v h).getValue
    p.query f.rows f.birth f.stored f.represented f.cacheTail
  have same := Option.some.inj (got.symm.trans framed)
  rw [kept,← fp] at post
  rw [List.append_nil] at query'
  have time : n + n' ≤ (blockFactor Wₕ a + rate) * localWork J Q := by
    rw [add_mul]; exact Nat.add_le_add cost cost'
  have stay (g) :
      out (scratch net K (slots (Work.arg (.output g none)))) =
        m (scratch net K (slots (Work.arg (.output g none)))) := by
    obtain ⟨al,ar,aq,ao⟩ := original g
    exact (rest _ ao).trans (away _ al ar aq)
  rw [← frameEq] at got post
  have val := congrArg PEJ5FramedRowAndCache.ScaleResult.scale same
  rw [← ust] at val
  exact ⟨ref,xs,tail,p,u,scale,n+n',out,reference,words,den,ok,identity,parameters,pos,fields,uq,us,uc',tailEq.trans endRows,
    ust.trans fs,ub.trans fb,ext,qFit,wide,got,val,time,
    thenRun (deployed cfg (install cfg body)).step run run',post,query'.trans wireQ,dst.trans wireS,
    (stay none).trans pins.2.2.2.1,(stay (some h)).trans (pins.2.2.2.2 h).1,
    fun r hl hr hq ne => (rest r ne).trans (away r hl hr hq)⟩

end
end Dispatch

namespace Arrival
open PETagFrames (machineStatementBudget measured)
open Return Shift
open PEJ5NativeLayerTail (Cmd Exec Mem)
open PEJ5NativeLayerTail.Static (Panel erase erase_exec)
open PEJ5StoredRowReturn (frameWidth feedbackFrame_eq saved Block field scans)
open PEJ5FramedOnlineEvaluator (prepareInput PositionResult Prepared)
open PEJ5FramedRowAndCache (fractionOf fractionOf_positive emitHidden emit_framed)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3ScoreTape (Cell Cursor)
open PEJ5ShiftFrameIO (Key result offset ports)
open LayerOutputResidual (Fits)
open StoredFrames (wire storage)
open EntryMachine.RawEvent

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    {K : Type} [DecidableEq K] (cfg : Recognizer net)
    (w : List Bool) (H : ℕ) {i : ℕ} (prev : Prefix net i)
    (m : Mem (Ports (Pool net K)))

local notation "Jₐ" => windowLength w H
local notation "Qₐ" => peak cfg.encoding w cfg.a H
local notation "bₐ" => bits Jₐ Qₐ
local notation "timing" => localWork Jₐ Qₐ
local notation "unitₐ" => readLimit D Jₐ Qₐ
local notation "rawPin" => (Bank.work (Sum.inl 1) : Ports (Pool net K))
local notation "positions" => (Bank.positions (Row.dst,true) : Ports (Pool net K))
local notation "denPin" => (Bank.operands 1 : Ports (Pool net K))

def feedback : Fetch.Kind → Bool
  | .feedback => true
  | .raw _ => false

def lane (net : Fin D → I4.LayerWeights d) (K : Type) : Bool → Fin 2 ⊕ Extra net K
  | false => .inl 1
  | true => .inr (.inl (.inl 3))

local notation "feed" => feedback (Fetch.channel w i)

theorem carried (hi : eosRow w ≤ i+1) : (rawAt w i).getD 3 = 3 := by
  by_cases outer : eosRow w ≤ i
  · have nil : rawAt w i = none := List.getElem?_eq_none (by rwa [prompt_length])
    rw [nil]; rfl
  have eq : i = w.length+1 := by unfold eosRow at *; omega
  simp [rawAt,eq,prompt]

omit [DecidableEq K] in
/-- The vector for feedback is read at the copy port and its length is
bounded on the original, where the stored-row invariant records it. -/
theorem operands (width : ℕ) (valid : cfg.Valid) (hi : i < Jₐ)
    (space : available cfg w H width prev m) (sup : Supplied cfg w i prev m)
    (p : PositionResult)
    (ev : (position cfg w).evaluate cfg.a 1 (lengthArg cfg.encoding w) i = some p) :
    let A := max width (entryScale cfg)
    let B := A * unitₐ
    ∃ (xs : Fin d → RationalWord) (tail : List Symbol) (z : Prepared),
      m (Bank.work (lane net K feed)) = storage xs ++ tail ∧
      (feed = false → tail = []) ∧ (feed = true → m rawPin = []) ∧
      (∀ j, Fits (xs j) B) ∧ Fits (fractionOf p.offset) B ∧
      prepareInput cfg.embedding (events w i) p.offset prev.live.hidden = some z ∧
      z.tape.input = ⟨[],wordCells (shifted (packed xs p.offset)) ++ [Cell.endRows]⟩ ∧
      ∀ j, 0 < value ((shifted (packed xs p.offset) j).denominator) := by
  intro A B
  obtain ⟨emb,off⟩ := entry_width cfg valid w H
  have le : entryScale cfg * bₐ ≤ B :=
    Nat.mul_le_mul (le_max_right ..) (bits_le_readLimit (Nat.zero_lt_of_lt hi))
  have f := off i hi p ev
  have fp : Fits (fractionOf p.offset) B := ⟨f.1.trans le,f.2.trans le⟩
  unfold Supplied at sup
  cases token : rawAt w i with
  | some tok =>
    have early : ¬ eosRow w ≤ i := fun e =>
      (by have nil : rawAt w i = none := List.getElem?_eq_none (by rwa [prompt_length])
          rw [nil] at token; cases token)
    let xs := fun j => fractionOf (cfg.embedding tok j)
    have pos (j) : 0 < value (xs j).denominator := fractionOf_positive _
    obtain ⟨z,eq,shape,den⟩ := real_shift xs [] [] p.offset pos
    let raw := emitHidden (cfg.embedding tok)
    have hh : raw.input = ⟨[],wordCells xs ++ [Cell.endRows]⟩ := by
      simp [raw,emitHidden,emit_framed,xs]
    have flag : feed = false := by simp [Fetch.channel,early,feedback]
    rw [token] at sup
    refine ⟨xs,[],⟨z.tape,raw.traffic.plus z.work⟩,?_,fun _ => rfl,?_,?_,fp,?_,shape,den⟩
    · rw [flag,List.append_nil]; exact sup
    · simp [flag]
    · exact fun j => ⟨(emb tok j).1.trans le,(emb tok j).2.trans le⟩
    · rw [events,token]
      change Option.map _ (PEJ5FramedOnlineEvaluator.shiftInput d raw.input p.offset) = _
      rw [hh,eq]; rfl
  | none =>
    have late : eosRow w ≤ i := by
      have h : (prompt w).length ≤ i := List.getElem?_eq_none_iff.mp token
      rwa [prompt_length] at h
    have flag : feed = true := by simp [Fetch.channel,late,feedback]
    rw [token] at sup
    obtain ⟨raw,src,_,_,tail,hid,rep,_,_,front,copy⟩ := sup
    have live := space.2.2.2.2
    rw [hid] at live
    obtain ⟨_,bound,_⟩ := live
    obtain ⟨xs,past,rest,rfl,hp,_⟩ := rep
    rw [copy,feedbackFrame_eq xs past rest] at front
    obtain ⟨z,eq,shape,den⟩ := real_shift xs past rest p.offset hp
    refine ⟨xs,tail,z,?_,?_,fun _ => raw,?_,fp,?_,shape,den⟩
    · rw [flag]; exact front
    · simp [flag]
    · intro j
      have fit := PEJ5NativeHeadPrepare.visible_fits xs past rest j
      have cap : frameWidth ⟨past,wordCells xs ++ Cell.endRows :: rest⟩ ≤ B :=
        bound.trans (Nat.mul_le_mul_right _ (le_max_left ..))
      exact ⟨fit.1.trans cap,fit.2.trans cap⟩
    · simp [events,token,prepareInput,hid,eq]

/-- Recover the exact position and shifted tape consumed by the same
step, without introducing another evaluator for depth zero. -/
theorem no_layers {model : Fin 0 → I4.LayerWeights d} (c : Recognizer model)
    (x : Prefix model i) (y : Prefix model (i+1))
    (step : Schedule145.step c w x = some y) :
    ∃ p, (position c w).evaluate c.a 1 (lengthArg c.encoding w) i = some p ∧
      ∀ z, prepareInput c.embedding (events w i) p.offset x.live.hidden = some z →
        y.live.hidden = some z.tape.input := by
  unfold Schedule145.step at step
  cases s : PEJ5FramedOnlineEvaluator.step model (radii c w) c.bias c.eps (position c w)
      c.a 1 (lengthArg c.encoding w) c.dmax c.embedding x.live (events w i) with
  | none => rw [s] at step; cases step
  | some u =>
    simp only [s,bind,Option.bind_some] at step
    have equal : y.live = u := by
      split at step
      · cases hid : u.hidden with
        | none => rw [hid] at step; cases step
        | some src =>
          rw [hid,Option.bind_some] at step
          cases obs : observe c.coordinate c.threshold src with
          | none => rw [obs] at step; cases step
          | some out => rw [obs,Option.bind_some] at step; cases Option.some.inj step; rfl
      · cases Option.some.inj step; rfl
    simp only [PEJ5FramedOnlineEvaluator.step,bind] at s
    cases pos : (position c w).evaluate c.a 1 (lengthArg c.encoding w) i with
    | none => rw [pos] at s; cases s
    | some p =>
      refine ⟨p,rfl,?_⟩
      intro z hz
      simp only [pos,Option.bind_some,hz,PEJ5FramedRowAndCache.runRow,
        PEJ5FramedRowAndCache.runPrefix,pure] at s
      rw [equal,← Option.some.inj s]
      rfl

theorem payload_eq {A L L' S S' : Type} [DecidableEq A] (p : Fin 7 ↪ Ports A)
    (pc : Labels L) (pc' : Labels L') (v : S) (v' : S')
    (b b' : Mem (Ports A)) (n a i q : ℕ) (j : Fin 7) :
    (readyBank p pc v b n a i q).stk (p j) = (readyBank p pc' v' b' n a i q).stk (p j) := by
  fin_cases j <;>
    simp [readyBank,atRow,UnaryProduct.config,StoredFrames.atField,StoredFrames.tapes]

/-- These seven ports and the counter already have their return values.
No initialization step is charged a second time. -/
theorem checkpoint {Y V : Type} [Fintype K] [Fintype Y] [Fintype V]
    (body : BodyCode cfg K Y V)
    (before out : Mem (Ports (Pool net K)))
    (ready : PreparedAt cfg w i (masked w H i Bank.counter before) m)
    (payload : ∀ j, out (.inr (Bank.scheduler j)) = m (.inr (Bank.scheduler j)))
    (counter : out (.inr Bank.counter) = m (.inr Bank.counter)) :
    last cfg body w H prev out =
      ⟨some (field (scans (addresses D d Y)) none 0),
        (none,saved cfg.threshold body.init prev.accepted),out⟩ := by
  let p := payloadPorts (Bank.scheduler : Fin 7 ↪ Pool net K)
  let addr := field (scans (addresses D d Y)) none 0
  let reg := saved cfg.threshold body.init prev.accepted
  let raw := masked w H i (Bank.counter : Pool net K) out
  let n := lengthArg cfg.encoding w+i+3
  let q := precision cfg.encoding w cfg.a (i+1)
  have same : (readyBank p addr reg raw n cfg.a i q).stk = out := by
    funext k
    by_cases h : ∃ j, k = p j
    · obtain ⟨j,rfl⟩ := h
      exact (payload_eq _ _ _ _ _ _ _ _ _ _ _ _).trans
        ((ready.2.2.2.2.2.2.2.2.2 j).symm.trans (payload j).symm)
    · rw [ambient_cell p addr reg raw n cfg.a i q k (fun j e => h ⟨j,e⟩)]
      by_cases e : k = .inr Bank.counter
      · subst k
        rw [counter,ready.2.2.2.2.2.2.2.2.1]
        simp [raw,masked]
      · exact masked_other w H i _ _ k e
  change (readyBank p addr reg raw n cfg.a i q) = _
  exact congrArg (fun b => (⟨some addr,(none,reg),b⟩ :
    (deployed cfg (install cfg body)).Cfg)) same

theorem seed_bound (hi : i < Jₐ) (before : Mem (Ports (Pool net K)))
    (ready : PreparedAt cfg w i before m) :
    2*(m denPin).length + 1 ≤ (2*denominatorCost cfg+3) * timing := by
  have le : precision cfg.encoding w cfg.a (i+1) ≤ Qₐ :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left hi _)
  have f := work_floor w H cfg.encoding cfg.a
  have one := (Nat.zero_lt_of_lt hi).trans_le f.1
  have low := (Nat.le_pow (by decide : 0 < 2)).trans f.2
  have term := Nat.le_mul_of_pos_right (2*denominatorCost cfg) one
  rw [ready.2.2.2.2.1,List.length_map,ScaleReady.budget,NoPEBudgetMachine.dyadicWord,
    PEJ3FramedHeadBitTime.Precision.shift_length,add_mul]
  change 2*(denominatorCost cfg + precision cfg.encoding w cfg.a (i+1)) + 1 ≤ _
  omega

section NoLayer

variable {model : Fin 0 → I4.LayerWeights d}
  (c : Recognizer model) (P : Panel (shifted (d := d)))

local notation "hiddenKey" => PEJ5ShiftFrameIO.hidden P
local notation "pool₀" => Pool model (Key P)
local notation "memₐ" => Mem (Ports pool₀)
local notation "uₐ" => fields model (Key P)
local notation "Eₐ" => (Bank.operands 1 : Ports pool₀)
local notation "Sₐ" => (Bank.positions (Row.dst,true) : Ports pool₀)

/-- The two branches share the result and panel work area. Only the
source lane changes on the transition from EOS to feedback. -/
def slots (model : Fin 0 → I4.LayerWeights d) (P : Panel (shifted (d := d))) (back : Bool) :
    Key P ↪ Fin 2 ⊕ Extra model (Key P) where
  toFun k := if k = PEJ5ShiftFrameIO.hidden P then lane model (Key P) back
    else if k = result P then .inr (.inl (.inl 0)) else .inr (.inr (.inr k))
  inj' := by
    intro x y eq
    cases back <;> dsimp only [lane] at eq <;>
      split_ifs at eq <;> simp_all

def inputCommand (back : Bool) : Cmd (Ports pool₀) :=
  (PEJ5ShiftFrameIO.code P).rename (ports P (Row.dst,true) (slots model P back))

def command (back : Bool) : Cmd (Ports pool₀) :=
  .seq (erase (uₐ 0)) (.seq (erase Eₐ) (inputCommand (model := model) P back))

abbrev Control (model : Fin 0 → I4.LayerWeights d) (P : Panel (shifted (d := d))) :=
  (b : Bool) × Fin (command (model := model) P b).span

def start (back : Bool) : Control model P :=
  ⟨back,0,(command (model := model) P back).span_pos⟩

def body : BodyCode c (Key P) (Control model P) Unit where
  init := ()
  start z := start P (feedback z)
  resume _ := start P false
  code t := Cmd.block (Function.Embedding.refl _) (command P t.1)
    (fun a => Boarding.labels 0 d (Control model P) ⟨t.1,a⟩)
    (field (scans (addresses 0 d (Control model P))) none 0) t.2

theorem deployed_exec (x : Prefix model i) (a b : memₐ) {n : ℕ}
    (run : Exec (command P feed) a b n) :
    Runs (deployed c (install c (body c P))).step (top c (body c P) w x a)
      ⟨some (field (scans (addresses 0 d (Control model P))) none 0),
        (none,saved c.threshold () x.accepted),b⟩ n := by
  let prog := deployed c (install c (body c P))
  have proof := Cmd.block_runs (A := pool₀) (Function.Embedding.refl _) prog.m a
    (saved c.threshold () x.accepted) run
    (fun j => Boarding.labels 0 d (Control model P) ⟨feed,j⟩)
    (field (scans (addresses 0 d (Control model P))) none 0) (fun _ => rfl)
  unfold Cmd.atPC at proof
  erw [Ingress.identity_overlay,Ingress.identity_overlay] at proof
  exact proof

local notation "cc" => peak c.encoding w c.a H
local notation "bill" => localWork Jₐ cc

def width : ℕ := d * (4*(3*entryScale c+1)+4)

def cost : ℕ := (2*width c+3) + ((2*denominatorCost c+3) +
  PEJ5ShiftFrameIO.C P * (max (width c) (entryScale c) + 1)^2)

theorem no_layer_segment (valid : c.Valid) (hk : c.k0 = 1) :
    layerSegment c (body c P) w H (width c) (cost c P) := by
  intro i hi x y pre step before bank ready pending event sup space _
  obtain ⟨p,ev,final⟩ := no_layers w c x y step
  obtain ⟨xs,tail,z,src,empty,raw,fit,ho,hz,shape,_⟩ :=
    operands c w H x bank (width c) valid hi space sup p ev
  have hid := final z hz
  let shiftedWords := shifted (packed xs p.offset)
  let a := update bank (uₐ 0) []
  let b := update a Eₐ []
  let loc := slots model P (feedback (Fetch.channel w i))
  let dst := (Bank.work (loc (result P)) : Ports pool₀)
  let which := feedback (Fetch.channel w i)
  let input := (Bank.work (lane model (Key P) which) : Ports pool₀)
  let old := masked w H i (Bank.counter : Pool model (Key P)) before
  let A := max (width c) (entryScale c)
  let B := A * readLimit 0 Jₐ cc
  have diff : input ≠ uₐ 0 := by
    unfold input; cases which <;> intro e <;> cases e
  have isKey : (Bank.work (loc hiddenKey) : Ports pool₀) = input := by
    rfl
  have front : b input = storage xs ++ tail := by
    rw [show b input = bank input from
      (Function.update_of_ne (show input ≠ Eₐ by unfold input; intro e; cases e) _ _).trans
        (Function.update_of_ne diff _ _)]
    exact src
  have atDst : dst = uₐ 0 := by
    rfl
  have clear : b (uₐ 0) = [] := by
    unfold b a
    rw [Function.update_of_ne (by intro e; cases e),Function.update_self]
  have place : b Sₐ = storage (fun _ : Fin 1 => fractionOf p.offset) ++ old Sₐ := by
    unfold b a
    rw [Function.update_of_ne (by intro e; cases e),Function.update_of_ne (by intro e; cases e),
      ready.1, Ingress.live_offset c w i p hk ev]
  have vacant (k) (h₀ : k ≠ hiddenKey) : b (Bank.work (loc k)) = [] := by
    by_cases h : k = result P
    · subst k; change b dst = []; rw [atDst,clear]
    have on : Bank.work (loc k) = scratch model (Key P) k := by
      unfold scratch; apply congrArg Bank.work
      change (if k = hiddenKey then lane model (Key P) which else
        if k = result P then Sum.inr (Sum.inl (Sum.inl 0)) else
          Sum.inr (Sum.inr (Sum.inr k))) = _
      rw [if_neg h₀,if_neg h]
    unfold b a
    rw [on,Function.update_of_ne (by intro e; cases e),
      Function.update_of_ne (by intro e; cases e)]
    exact space.1 _
  have readyIO (k) : b (ports P (Row.dst,true) loc k) =
      PEJ5ShiftFrameIO.start P xs (fractionOf p.offset) tail (old Sₐ) k := by
    rw [PEJ5ShiftFrameIO.start_eq]
    by_cases off : k = offset P
    · subst k
      rw [PEJ5ShiftFrameIO.ports_offset,
        if_neg (by simp [offset,PEJ5ShiftFrameIO.hidden]),if_pos rfl,place]
    rw [PEJ5ShiftFrameIO.ports_work _ _ _ _ off,if_neg off]
    split
    · subst k; rw [isKey,front]
    · exact vacant k (by assumption)
  obtain ⟨_,n,nt,execIO⟩ := PEJ5ShiftFrameIO.run_positions P (Row.dst,true) loc b xs
    (fractionOf p.offset) tail (old Sₐ) B fit ho readyIO
  let out := update (update (update b input tail) Sₐ (old Sₐ)) (uₐ 0) (storage shiftedWords)
  have run : Exec (inputCommand (model := model) P which) b out n := by
    rw [isKey,show (Bank.work (loc (result P)) : Ports pool₀) = uₐ 0 from atDst] at execIO
    exact execIO
  have passes (k : Ports pool₀) (h₀ : k ≠ uₐ 0) (h₁ : k ≠ Sₐ)
      (h₂ : k ≠ input) (h₃ : k ≠ Eₐ) : out k = bank k := by
    unfold out b a
    rw [Function.update_of_ne h₀,Function.update_of_ne h₁,Function.update_of_ne h₂,
      Function.update_of_ne h₃,Function.update_of_ne h₀]
  have erase₁ := erase_exec bank (uₐ 0)
  have erase₂ := erase_exec a Eₐ
  have combined := deployed_exec w c P x _ _ (Exec.seq erase₁ (Exec.seq erase₂ run))
  have restored := checkpoint c w H x bank (body c P) before out ready
    (fun _ => passes _ (by intro e; cases e) (by intro e; cases e)
      (by unfold input; intro e; cases e) (by intro e; cases e))
    (passes _ (by intro e; cases e) (by intro e; cases e)
      (by unfold input; intro e; cases e) (by intro e; cases e))
  rw [← restored] at combined
  have eventKept : out (.inr Bank.event) = bank (.inr Bank.event) :=
    passes _ (by intro e; cases e) (by intro e; cases e)
      (by unfold input; intro e; cases e) (by intro e; cases e)
  have passWork (j : Fin 2 ⊕ Extra model (Key P)) (h : Bank.work j ≠ uₐ 0)
      (k : Bank.work j ≠ input) : out (Bank.work j) = bank (Bank.work j) :=
    passes _ h (by intro e; cases e) k (by intro e; cases e)
  have tagEq : out (Bank.work (.inl 0)) = bank (Bank.work (.inl 0)) :=
    passWork _ (by intro e; cases e) (by unfold input; cases which <;> intro e <;> cases e)
  have wordEq : out (.inl .word) = bank (.inl .word) :=
    passes _ (by intro e; cases e) (by intro e; cases e)
      (by unfold input; intro e; cases e) (by intro e; cases e)
  have pend : Fetch.pending Bank.event (Bank.work (.inl 0)) w (i+1) out := by
    unfold Fetch.pending
    rw [tagEq,wordEq,eventKept]
    exact pending
  have carry (hi' : eosRow w ≤ i+1) : ∃ tail, out (.inr Bank.event) =
      tokenCode 3 ++ tail := by
    rw [carried w hi'] at event
    rwa [eventKept]
  have clearE : out Eₐ = [] := by
    unfold out b input
    rw [Function.update_of_ne (by intro e; cases e),Function.update_of_ne (by intro e; cases e),
      Function.update_of_ne (by intro e; cases e),Function.update_self]
  have clearRaw : out (Bank.work (.inl 1)) = [] := by
    cases e : which with
    | true =>
      rw [passWork _ (by intro g; cases g) (by unfold input; rw [e]; intro g; cases g)]
      exact raw e
    | false =>
      have inp : input = Bank.work (.inl 1) := by unfold input; rw [e]; rfl
      unfold out
      rw [Function.update_of_ne (by intro g; cases g),Function.update_of_ne (by intro g; cases g),
        inp,Function.update_self,empty e]
  have clean (j : Fin 4) (h : j = 1 ∨ j = 2) : out (uₐ j) = bank (uₐ j) := by
    rcases h with rfl|rfl <;> apply passWork <;>
      first | intro e; cases e | unfold input; cases which <;> intro e <;> cases e
  have returns : returned w y z.tape.input out := by
    refine ⟨hid,⟨pend,carry,clearE,clearRaw,fun j => Fin.elim0 j⟩,?_,
      (clean 1 (.inl rfl)).trans space.2.1,(clean 2 (.inr rfl)).trans space.2.2.1,?_⟩
    · unfold out; rw [Function.update_self,shape]; rfl
    · intro j
      exact (passWork _ (by intro e; cases e)
        (by unfold input; cases which <;> intro e <;> cases e)).trans (space.2.2.2.1 j)
  have privateEmpty (k) : out (scratch model (Key P) k) = [] :=
    (passWork _ (by intro e; cases e)
      (by unfold input; cases which <;> intro e <;> cases e)).trans (space.1 k)
  obtain ⟨limit,length⟩ := zero_live c valid w H i hi x y pre step _ hid
  refine ⟨_,out,_,?_,combined,returns,eventKept,privateEmpty,limit,length⟩
  have eraseTime := Restore.erase_bound c w H x hi bank (width c) space
  have denTime := seed_bound c w H bank hi old ready
  have cleanTime : 2*(a Eₐ).length+1 ≤ (2*denominatorCost c+3)*bill := by
    unfold a; rw [Function.update_of_ne (by intro e; cases e)]; exact denTime
  have costPanel := nt.trans (shift_clock (H := A) (B := B) (Q := cc) (Nat.zero_lt_of_lt hi)
    (by simp [B,readLimit]) _)
  unfold cost
  rw [add_mul,add_mul (2*denominatorCost c+3)]
  exact Nat.add_le_add eraseTime (Nat.add_le_add cleanTime costPanel)

/-- A single fixed driver suffices for every word and deadline at depth
zero. There is no required layer certificate, including when H = 0. -/
theorem zero_driver (valid : c.Valid) (hk : c.k0 = 1) (ha : 1 ≤ c.a) :
    ∃ P : Panel (shifted (d := d)),
      let r := host c (install c (body c P))
      let M := deployed c (install c (body c P))
      let C := rowFactor c (width c) (cost c P)
      let R := factor c r C
      r.Free ∧ ∀ (w : List Bool) (H : ℕ),
      Driver.computes c r w H (repeatable c (body c P) w H (width c)) C ∧
      let J := windowLength w H
      let b := bits J (peak c.encoding w c.a H)
      let input := initList M (windowInput w H)
      let output := haltList M [some (answer c w H)]
      ∃ t ops, Runs M.step input output t ∧ measured M t input = some (output,ops) ∧
        ops ≤ t * machineStatementBudget M ∧
        t ≤ R * (J^2*b^5+J^4*b^4) ∧
        t ≤ R * ((2*c.a+2)^5+(2*c.a+2)^4) * (radius c.encoding w H)^8 ∧
        (answer c w H = true ↔ ∃ s ≤ H, hit c w (eosRow w+s)) := by
  obtain ⟨panel⟩ := fixed_shift d
  refine ⟨panel,?_⟩
  intro r M C R
  refine ⟨free c (install c (body c panel)),?_⟩
  intro w H
  have h := no_layer_segment w H c panel valid hk
  exact ⟨join_row c (body c panel) w H valid hk h, join_window c (body c panel) w H valid hk ha h⟩

end NoLayer
end
end Arrival

namespace Wiring
open PEJ5HeadWireBridge
open PEJ3ScoreTape (Cell)
open StoredFrames (wire)
open WindowAlphabet (stack score)
open Boundary
open scoped PEJ3Installed PEJ3Installed.Multiply PEJ3Installed.Update
open scoped PEJ3Installed.Horner PEJ3Installed.Scan PEJ3Installed.Head
open scoped PEJ3Installed.Build PEJ3Installed.Shift PEJ3Installed.Front

noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
variable {A L S U : Type} [DecidableEq A] {k d : ℕ}

theorem typed (xs : List Cell) (h : Legal xs) : Reads signed true xs true := by
  rcases h with ⟨words,rfl⟩|⟨w,rfl⟩
  · exact signed_rationals words
  · exact (signed_word w.numerator).append (signed_word (false,w.denominator))

def lines {I : Type} [Fintype I] (pc : I → Labels L) (code : I → Stmt A L S) :
    Lines A L S :=
  Finset.univ.toList.map (fun j => (pc j,code j))

omit [DecidableEq A] in
theorem contained {I : Type} [Fintype I] (pc : I → Labels L) (code : I → Stmt A L S)
    (host : Host A L S) :
    Contains host (lines pc code) ↔ ∀ j, host (pc j) = code j := by
  constructor
  · intro h j
    exact h (pc j,code j) (List.mem_map.mpr ⟨j,by simp,rfl⟩)
  · intro h x mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact h j

abbrev Side := Bool ⊕ Bool

def rightCode (p : Fin 3 ↪ Ports A) (dst : Ports A) (pc : Side → Labels L)
    (leave : Labels L) : Side → Stmt A L S
  | .inl s => pack p signed (fun b => pc (.inl b)) (pc (.inr false)) s
  | .inr false => reverseInstruction (p 1) (p 0) (pc (.inr false)) (pc (.inr true))
  | .inr true => turn (p 2) dst (pc (.inr true)) leave

def readRight (p : Fin 3 ↪ Ports A) (dst : Ports A) (pc : Side → Labels L)
    (leave : Labels L) : Right A L S p dst (pc (.inl true)) leave where
  lines := lines pc (rightCode p dst pc leave)
  run host ok v b xs legal empty away := by
    have inst := (contained pc _ host).mp ok
    have run := Boundary.right p host v b signed (fun s => pc (.inl s))
      (pc (.inr false)) (pc (.inr true)) leave dst away (fun s => inst (.inl s))
      (inst (.inr false)) (inst (.inr true)) (typed xs legal) [] empty
    rw [List.append_nil] at run
    exact run

abbrev Past (k d : ℕ) := Option (Boundary.State (k+d))

def leftCode (p : Fin 3 ↪ Ports A) (pc : Past k d → Labels L)
    (leave : Labels L) : Past k d → Stmt A L S
  | none => reverseInstruction (p 1) (p 0) (pc none) (pc (some (birth (k+d))))
  | some s => pack p (record (k+d)) (fun b => pc (some b)) leave s

def readLeft (p : Fin 3 ↪ Ports A) (pc : Past k d → Labels L)
    (leave : Labels L) : Left A L S k d p (pc none) leave where
  lines := lines pc (leftCode p pc leave)
  run host ok v b rows := by
    have inst := (contained pc _ host).mp ok
    have run := cache_left p host v b rows [] (pc none) leave (fun s => pc (some s))
      (inst none) (fun s => inst (some s))
    dsimp only at run
    rw [List.append_nil] at run
    exact run

def readEnd (src dst : Ports A) (entry leave bad : Labels L) :
    EndCopy A L S src dst entry leave where
  lines := [(entry,endCopy src dst leave bad)]
  run host ok v b tail old ne srcEq dstEq :=
    (cache_end src dst ne entry leave bad host (ok _ (List.mem_singleton_self _))
      v b tail old srcEq dstEq).1

instance argEnum : Fintype Arg :=
  ⟨{.query,.scale,.tol,.bound},by intro a; cases a <;> decide⟩

abbrev PC (k d : ℕ) := (Arg × Side) ⊕ Option (Past k d)

variable {e : MapTo U A} (z : Layout e) (pc : PC k d → Labels L) (target bad : Labels L)

def line (i : Arg) (s : Side) := pc (.inl (i,s))

def chain : Arg → Labels L
  | .query => line pc .scale (.inl true)
  | .scale => line pc .tol (.inl true)
  | .tol => line pc .bound (.inl true)
  | .bound => pc (.inr (some none))

def route : Route A L S U e z k d target where
  beginAt i := line pc i (.inl true)
  rewind := pc (.inr (some none))
  mark := pc (.inr none)
  query := readRight (z.p .query) _ (line pc .query) _
  scale := readRight (z.p .scale) _ (line pc .scale) _
  tol := readRight (z.p .tol) _ (line pc .tol) _
  bound := readRight (z.p .bound) _ (line pc .bound) _
  past := readLeft z.l (fun s => pc (.inr (some s))) _
  next := readEnd z.r (e (cacheKey true)) (pc (.inr none)) target bad

def code : PC k d → Stmt A L S
  | .inl (i,r) => rightCode (z.p i) (e (axis i)) (line pc i) (chain pc i) r
  | .inr (some r) => leftCode z.l (fun s => pc (.inr (some s))) (pc (.inr none)) r
  | .inr none => endCopy z.r (e (cacheKey true)) target bad

theorem wired (host : Host A L S) (installed : ∀ i, host (pc i) = code z pc target bad i) :
    (route z pc target bad).put host := by
  have each (i : Arg) :
      Contains host (readRight (z.p i) (e (axis i)) (line pc i) (chain pc i)).lines :=
    (contained _ _ _).mpr (fun r => installed (.inl (i,r)))
  have leftOk : Contains host (readLeft (k := k) (d := d) z.l
      (fun s => pc (.inr (some s))) (pc (.inr none))).lines :=
    (contained _ _ _).mpr (fun s => installed (.inr (some s)))
  refine ⟨each .query,each .scale,each .tol,each .bound,leftOk,?_⟩
  intro x h
  obtain rfl := List.mem_singleton.mp h
  exact installed (.inr none)

end
end Wiring

namespace Wiring
open Return PEJ5HeadWireBridge
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3FramedHeadBitTime (FramedInput)
open PEJ3Installed.Front (Fields)
open PEJ5NativeLayerTail.Incoming (Packet)
open WindowAlphabet (stack score)
open PEJ5StoredRowReturn (Block)
open scoped PEJ3Installed PEJ3Installed.Multiply PEJ3Installed.Update
open scoped PEJ3Installed.Horner PEJ3Installed.Scan PEJ3Installed.Head
open scoped PEJ3Installed.Build PEJ3Installed.Shift PEJ3Installed.Front

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

def engine (k v : ℕ) := PEJ3Installed.Front.Whole.Reuse.program (A := Unit) k v

abbrev NativePC (k v : ℕ) := (engine k v).Label ⊕ Unit

variable {D d k v n J Q C : ℕ} {net : Fin D → I4.LayerWeights d}
    {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
    (cfg : Recognizer net) (body : BodyCode cfg K Y (V × PEJ3Installed.Register))
    (keys : Axis Unit ↪ K) (native : NativePC k v ↪ Y) (loadPC : PC k v ↪ Y) (ret : Y)

local notation "links" => keys.trans (Boarding.privatePorts net K)
local notation "addr" => Boarding.labels D d Y
local notation "dispatch" => native.trans addr
local notation "target" => deployed cfg (install cfg body)

/-- The physical load and the standalone head use disjoint host labels.
At the compiled halt the table jumps once to ret. -/
theorem packet (z : Layout links)
    (mount : ∀ j, body.code (native j) = Boarding.compileHead cfg keys native ret (engine k v).standalone V j)
    (emit : ∀ j, body.code (loadPC j) = code z (loadPC.trans addr) (dispatch ((engine k v).liftPC (engine k v).entry)) (addr ret) j)
    {f : FramedInput n k v} {t u : RationalWord}
    (ok : Fields f t u (bits J Q) J C) (m : Mem (Pool net K)) (source : Source z f t u m)
    (reg : Comparison.Store cfg.threshold V) :
    let save := (Boarding.splitRegister cfg.threshold V).symm (reg,none,none)
    ∃ (a : Packet v) (out : Mem (Pool net K)) (ticks : ℕ),
      a.readout = PEJ3Installed.Head.Prepared.prescribed f t.getValue u.getValue ∧
      a.Size (Packet.rawFactor ok.window.c (PEJ3Installed.Front.field v C) 1 * (J+bits J Q^2))
        (Packet.fieldFactor (PEJ3Installed.Front.field v C) 1 * bits J Q) ∧
      out (links outputKey) = stack score a.input.right ∧
      (∀ side, out (links (cacheKey side)) = stack score (PEJ3Installed.half f.cacheEnd side)) ∧
      Kept links m out ∧
      (∀ q side, PEJ3Installed.Front.Whole.Reuse.owned q = true →
        out (links (.inr (q,side))) = []) ∧
      ticks ≤ (PEJ5HeadWireBridge.factor Unit k v C 1 + 1) * localWork J Q ∧
      Runs (target).step (At (addr (loadPC (.inl (.query,.inl true)))) save m)
        (At (addr ret) save out) ticks := by
  intro save
  let M := (target).m
  have linked : Mounted Boarding.flags (engine k v).standalone links dispatch (addr ret)
      (Boarding.splitRegister cfg.threshold V) M := by
    intro i
    have al : Boarding.alphabet (A := PEJ3Installed.Front.Aux Unit) =
        PEJ5HeadWireBridge.alphabet Boarding.flags := by funext k; cases k <;> rfl
    rw [← al]
    exact mount i
  have hostLoad := wired z (loadPC.trans addr) (dispatch ((engine k v).liftPC (engine k v).entry)) (addr ret) M (fun j => emit j)
  obtain ⟨words,a,out,ticks,_,_,read,size,pin,cached,kept,clean,_,bill,run⟩ :=
    PEJ5HeadWireBridge.installed Boarding.flags (engine k v).standalone ok (R := 1) (Q := Q)
      (by simp) (engine k v).liftPC (.inr ()) (engine k v).standalone_installed linked
      (route z (loadPC.trans addr) (dispatch ((engine k v).liftPC (engine k v).entry)) (addr ret)) hostLoad source reg
  have jump : M (dispatch (.inr ())) = .goto (fun _ => addr ret) := linked (.inr ())
  exact ⟨a,out,_,read,size,pin,cached,kept,(fun q side h => clean.clean Boarding.flags (engine k v).standalone q side h),
    jump_bound ((Nat.succ_pos n).trans_le ok.rows) bill,return_jump run jump⟩

end
end Wiring

namespace Combined
open Dispatch
open scoped PEJ3Installed PEJ3Installed.Multiply PEJ3Installed.Update
open scoped PEJ3Installed.Horner PEJ3Installed.Scan PEJ3Installed.Head
open scoped PEJ3Installed.Build PEJ3Installed.Shift PEJ3Installed.Front
open PEJ5HeadWireBridge (Axis Layout Source outputKey cacheKey Kept Away)
open PEJ5NativeLayerTail.Incoming (Packet)
open WindowAlphabet (stack score)
open PEJ5NativeLayerTail (Cmd)
open PEJ5NativeScale

open PEJ5NativeScale.Bus (Full queryWords)
open PEJ5FramedRowAndCache (scaleFromCache)
open PEJ3CacheRoundCodes (encodeRational)
open HeadScale (divisor)
open Return PEJ5NativeHeadPrepare
open PEJ5StoredRowReturn (Block OnStacks saved frameWidth)
open PEJ5NativePlanHeader (Registers)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (Cursor Cell)
open PEJ5FramedRowAndCache (HiddenAt prepareHead HeadPrepared fractionOf ExtendsCache)
open PEJ3FramedHeadBitTime (FramedInput)
open LayerOutputResidual (Fits)
open StoredFrames (wire storage)
open PEJ4NativeRoot

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (j : Fin D) (h : Fin (net j).headCount)

local notation "Wₕ" => (I4.LayerWeights.heads (net j) h)
local notation "blockₕ" => (headBlock Wₕ false)
local notation "headId" => (Sigma.mk j h : FixedWindow.HeadIndex net)
local notation "rateₕ" => PEJ5NativePlanHeader.Blueprint.scale (PEJ5NativePlanHeader.blueprint cfg j)
    (PEJ5NativePlanHeader.baseWidth cfg j)

/-- One entry and one return in the installed body. Only the public
stacks, the planner's words, and empty private stacks are inputs. -/
theorem head_run (A : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T)
      (cmd : Cmd (Full (Wₕ).qkDim (Wₕ).valueDim T)) (C F : ℕ),
    ∀ {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
      (body : BodyCode cfg K Y (V × PEJ3Installed.Register))
      (slots : Work.Key (Registers cfg j) ↪ K) (lanes : PortId ↪ K)
      (bus : Full (Wₕ).qkDim (Wₕ).valueDim T ↪ Fin 2 ⊕ Extra net K)
      (tags : PEJ5NativeHeadPrepare.Label blockₕ ↪ Y) (labels : Fin cmd.span ↪ Y)
      (keys : Axis Unit ↪ K) (native : Wiring.NativePC (Wₕ).qkDim (Wₕ).valueDim ↪ Y)
      (loader : Wiring.PC (Wₕ).qkDim (Wₕ).valueDim ↪ Y) (ret : Y)
      (layout : Layout (keys.trans (Boarding.privatePorts net K))),
    let links := keys.trans (Boarding.privatePorts net K)
    let motor := Wiring.engine (Wₕ).qkDim (Wₕ).valueDim
    let start := loader (.inl (.query,.inl true))
    let port := PEJ5NativeLayerTail.Native.ports (net := net) (I := Lanes) bus
    let pin := Birth.ports headId lanes
    let loc := Boarding.labels D d Y
    let enter := labels ⟨0,cmd.span_pos⟩
    (∀ a : PEJ5NativeHeadPrepare.Label blockₕ, body.code (tags a) =
      PEJ5NativeHeadPrepare.code pin (p := blockₕ) (fun l => loc (tags l)) (loc enter) a) →
    (∀ a, body.code (labels a) = PEJ5NativeLayerTail.Native.instructions bus cmd
      (labels.trans (Restore.jumpBody Y d)) (loc start) a) →
    (∀ a, body.code (native a) = Boarding.compileHead cfg keys native ret motor.standalone V a) →
    (∀ a, body.code (loader a) = Wiring.code layout (loader.trans loc)
      (loc (native (motor.liftPC motor.entry))) (loc ret) a) →
    body.init.2 = (none,none) →
    layout.p .query 0 = port Bus.query → layout.p .scale 0 = port Bus.output →
    layout.p .tol 0 = scratch net K (slots (Work.arg (.output none none))) →
    layout.p .bound 0 = scratch net K (slots (Work.arg (.output (some h) none))) →
    layout.l 1 = port Bus.left → layout.r = .inr (Bank.cache headId) →
    lanes 1 = slots (Work.arg .binary) →
    port Bus.left = pin 2 → port Bus.query = pin 4 →
    (∀ b, port (divisor b) = scratch net K (slots (tap cfg j h b))) →
    (∀ g, let r := scratch net K (slots (Work.arg (.output g none)))
      r ≠ pin 2 ∧ r ≠ pin 3 ∧ r ≠ pin 4 ∧ r ≠ port Bus.output) →
    cfg.Valid → 1 ≤ cfg.a → 0 < cfg.eps → d ≤ cfg.dmax →
    ∀ (w : List Bool) (H i : ℕ) (prev : Prefix net i),
    let J := windowLength w H
    let Q := peak cfg.encoding w cfg.a H
    let B := cap cfg j h A * bits J Q
    prefixRun cfg w i = some prev → i < J →
    ∀ (m : Ports (Pool net K) → List Symbol)
      {z : List Bool} {s tick : ℕ} {t : RationalWord} {v : Fin (net j).headCount → RationalWord},
    PEJ5NativePlanHeader.Result cfg j w H i z s tick t v →
    Header.actualPins cfg j slots m z s t v →
    ∀ (src : Cursor) (x : Fin d → ℚ), HiddenAt src x → frameWidth src ≤ A * bits J Q →
    m (scratch net K (lanes 0)) = wire src.right →
    OnStacks m (left net K headId) (.inr (Bank.cache headId)) (prev.live.caches j h) →
    (∀ k : PortId, 5 ≤ k.val → m (scratch net K (lanes k)) = []) →
    m (pin 4) = [] →
    (∀ a, a ≠ Bus.left → a ≠ Bus.query → (∀ b, a ≠ divisor b) → m (port a) = []) →
    let fresh := fun r => r ≠ pin 2 ∧ r ≠ pin 3 ∧ r ≠ pin 4 ∧ r ≠ port Bus.output ∧ m r = []
    (∀ i, fresh (layout.p i 1) ∧ fresh (layout.p i 2)) →
    fresh (layout.l 0) → (∀ a, fresh (links a)) →
    ∃ (ref : PEJ5KVOnline.State net i) (xs : Fin d → RationalWord) (tail : List Cell) (p : HeadPrepared (Wₕ).qkDim (Wₕ).valueDim)
      (f : FramedInput i (Wₕ).qkDim (Wₕ).valueDim) (scale : PEJ5FramedRowAndCache.ScaleResult)
      (fields : PEJ3Installed.Front.Fields f t (v h) (bits J Q) J F)
      (a : Packet (Wₕ).valueDim) (ticks : ℕ) (out : Ports (Pool net K) → List Symbol),
      Schedule145.reference cfg w i = some ref ∧
      src.right = wordCells xs ++ Cell.endRows :: tail ∧
      (∀ r, 0 < value (xs r).denominator ∧ (xs r).getValue = x r) ∧
      prepareHead Wₕ s xs (prev.live.caches j h) = some p ∧
      p.query = I10.projectQuery Wₕ x ∧
      PEJ5LayerParameterWidth.AtWidth cfg j w i z s t v
        (PEJ5LayerParameterWidth.coefficient cfg * bits J Q) ∧
      1 ≤ (v h).getValue ∧
      f.query = p.query ∧ f.scale = scale.scale ∧ f.cacheEnd = p.appended.appended.tape ∧ f.cacheTail = [] ∧
      f.stored = I10.writeCache s (ref.cache j h) (I10.projectKV Wₕ x) ∧
      f.birth = PEJ3BornWords.writeBirths s (ref.birth j h) ∧
      ExtendsCache (prev.live.caches j h) p.appended.appended.tape ∧
      (∀ r, Fits (queryWords p r) B) ∧ (∀ r, PEJ5NativeScale.Cache.FitsRow (f.rows r) B) ∧
      scaleFromCache i (Wₕ).valueDim t.getValue (v h).getValue p.query f.cacheEnd = some scale ∧
      scale.scale = J3.headScale (Wₕ).qkDim (J3.scoreTolerance t.getValue (v h).getValue)
        (J3.dotBound p.query f.stored) ∧
      a.readout = (J3.certifiedHeadStep s t.getValue (v h).getValue
        (I10.projectQuery Wₕ x) (ref.cache j h) (I10.projectKV Wₕ x)).2 ∧
      a.Size (Packet.rawFactor fields.window.c (PEJ3Installed.Front.field (Wₕ).valueDim F) 1 *
        (J+bits J Q^2)) (Packet.fieldFactor (PEJ3Installed.Front.field (Wₕ).valueDim F) 1 * bits J Q) ∧
      ticks ≤ C * localWork J Q ∧
      Runs (deployed cfg (install cfg body)).step
        (Header.resume cfg body (tags (entry blockₕ)) prev m)
        (Header.resume cfg body ret prev out) ticks ∧
      OnStacks out (left net K headId) (.inr (Bank.cache headId)) f.cacheEnd ∧
      out (links outputKey) = stack score a.input.right ∧
      (∀ side, out (links (cacheKey side)) = stack score (PEJ3Installed.half f.cacheEnd side)) ∧
      (∀ u side, PEJ3Installed.Front.Whole.Reuse.owned u = true →
        out (links (.inr (u,side))) = []) ∧
      (∀ r, Away links r → r ≠ pin 2 → r ≠ pin 3 → r ≠ pin 4 → r ≠ port Bus.output →
        out r = m r) := by
  obtain ⟨T,ft,dt,cmd,C,F,go⟩ := prepare_to_scale cfg j h A
  refine ⟨T,ft,dt,cmd,C + (PEJ5HeadWireBridge.factor Unit (Wₕ).qkDim (Wₕ).valueDim F 1 + 1),F,?_⟩
  intro K Y V dk fk fy fv body slots lanes bus tags labels keys native loader ret layout
    links motor start port pin loc enter put installed mounted translated blank pq ps pt pv pl pr
    grid l q access original valid ha he hd w H i prev J Q B pre hi m z s tick t v plan
    pins src x hidden hw source old empty queryEmpty vacant fresh spare rev free
  obtain ⟨ref,xs,tail,p,f,scale,n,mid,reference,words,den,ok,identity,parameters,pos,fields,
    uq,us,uc,ct,ust,ub,ext,qFit,wide,got,val,paid,run,post,query,dst,tol,range,rest⟩ :=
    go body slots lanes bus tags labels start put installed grid l q access original valid ha he hd
      w H i prev pre hi m plan pins src x hidden hw source old empty queryEmpty vacant
  have clean (r) (hr : fresh r) : mid r = [] := by
    obtain ⟨l₀,r₀,q₀,s₀,zero⟩ := hr
    exact (rest r l₀ r₀ q₀ s₀).trans zero
  have ready : Source layout f t (v h) mid := by
    apply Source.of_empty ct
    · rw [pq,query,storage,PEJ5HeadWireBridge.query_cells]
    · rw [ps]; exact dst
    · rw [pt]; exact tol
    · rw [pv]; exact range
    · exact fun i => ⟨clean _ (spare i).1,clean _ (spare i).2⟩
    · exact clean _ rev
    · rw [pl]; exact post.1
    · rw [pr,post.2,FramedInput.cacheEnd,ct]; rfl
    · exact fun r => clean _ (free r)
  obtain ⟨a,out,n',read,size,pinOut,cached,kept,cleared,bill,run'⟩ :=
    Wiring.packet cfg body keys native loader ret layout mounted translated fields mid ready
      (saved cfg.threshold body.init.1 prev.accepted)
  have same : (Boarding.splitRegister cfg.threshold V).symm
      (saved cfg.threshold body.init.1 prev.accepted,none,none) =
      saved cfg.threshold body.init prev.accepted := by
    rw [← blank]; rfl
  rw [same] at run'
  have result : a.readout = (J3.certifiedHeadStep s t.getValue (v h).getValue
      (I10.projectQuery Wₕ x) (ref.cache j h) (I10.projectKV Wₕ x)).2 := by
    rw [read,PEJ3Installed.Head.Prepared.prescribed,us,val,uq,identity,ust]
    rfl
  have publicCache : OnStacks out (left net K headId) (.inr (Bank.cache headId)) f.cacheEnd := by
    have past := kept _ layout.past
    have endRows := kept _ layout.next
    rw [pl] at past
    rw [pr] at endRows
    rw [← show port Bus.left = left net K headId from l]
    exact ⟨past.trans post.1,endRows.trans post.2⟩
  exact ⟨ref,xs,tail,p,f,scale,fields,a,n+n',out,reference,words,den,ok,identity,parameters,pos,
    uq,us,uc,ct,ust,ub,ext,qFit,wide,got,val,result,size,by rw [add_mul]; exact Nat.add_le_add paid bill,
    thenRun (deployed cfg (install cfg body)).step run run',publicCache,pinOut,cached,cleared,
    fun r off hl hr hq ne => (kept _ off).trans (rest r hl hr hq ne)⟩

end
end Combined

namespace Socket
open Dispatch
open scoped PEJ3Installed PEJ3Installed.Multiply PEJ3Installed.Update
open scoped PEJ3Installed.Horner PEJ3Installed.Scan PEJ3Installed.Head
open scoped PEJ3Installed.Build PEJ3Installed.Shift PEJ3Installed.Front
open PEJ5HeadWireBridge (Axis Layout Source outputKey cacheKey Kept Away)
open PEJ5NativeLayerTail.Incoming (Packet)
open WindowAlphabet (stack score)
open PEJ5NativeLayerTail (Cmd)
open PEJ5NativeScale

open PEJ5NativeScale.Bus (Full queryWords)
open PEJ5FramedRowAndCache (scaleFromCache)
open PEJ3CacheRoundCodes (encodeRational)
open HeadScale (divisor)
open Return PEJ5NativeHeadPrepare
open PEJ5StoredRowReturn (Block OnStacks saved frameWidth)
open PEJ5NativePlanHeader (Registers)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (Cursor Cell)
open PEJ5FramedRowAndCache (HiddenAt prepareHead HeadPrepared fractionOf ExtendsCache)
open PEJ3FramedHeadBitTime (FramedInput)
open LayerOutputResidual (Fits)
open StoredFrames (wire storage)
open PEJ4NativeRoot

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (j : Fin D) (h : Fin (net j).headCount)

local notation "Wₕ" => (I4.LayerWeights.heads (net j) h)
local notation "blockₕ" => (headBlock Wₕ false)
local notation "headId" => (Sigma.mk j h : FixedWindow.HeadIndex net)

variable {T K Y V : Type}

abbrev Space (k v : ℕ) (T : Type) :=
  PortId ⊕ Full k v T ⊕ Axis Unit ⊕ Fin 2

abbrev Zone (T : Type) :=
  Unit ⊕ Work.Key (Registers cfg j) ⊕ Space (Wₕ).qkDim (Wₕ).valueDim T

variable (box : Zone cfg j h T ↪ K)
local notation "room" => Zone cfg j h T
local notation "pins" => Full (I4.HeadWeights.qkDim Wₕ) (I4.HeadWeights.valueDim Wₕ) T
local notation "extend" => Restore.privateSlots net K
local notation "privateAt" => Boarding.privatePorts net K
local notation "locate" => box.trans privateAt

def header : Work.Key (Registers cfg j) ↪ K :=
  ⟨fun i => box (.inr (.inl i)),fun _ _ e => Sum.inl.inj (Sum.inr.inj (box.injective e))⟩

def lanes : PortId ↪ K where
  toFun k := box (if k = 0 then .inl () else if k = 1 then
    .inr (.inl (Work.arg .binary)) else .inr (.inr (.inl k)))
  inj' := by
    intro a b eq
    have e := box.injective eq
    split_ifs at e with a₀ b₀ a₁ b₁
    all_goals try solve | exact a₀.trans b₀.symm | exact a₁.trans b₁.symm
    all_goals cases e <;> first | rfl | simp_all

def keys : Axis Unit ↪ K :=
  ⟨fun i => box (.inr (.inr (.inr (.inr (.inl i))))), by
    intro a b e
    exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (box.injective e)))))⟩

theorem tap_injective : Function.Injective (tap cfg j h) := by
  intro i l eq
  fin_cases i <;> fin_cases l <;> first | rfl | cases eq

open Classical in
/-- A static choice among four header pins. It depends on the instruction
index alone and is made before either the input or horizon is supplied. -/
def place (i : pins) : room :=
  if i = Bus.query then .inr (.inr (.inl 4)) else
  if e : ∃ b, i = divisor b then .inr (.inl (tap cfg j h e.choose))
  else .inr (.inr (.inr (.inl i)))

theorem place_injective : Function.Injective (place cfg j h (T := T)) := by
  intro x y eq
  unfold place at eq
  by_cases hx : x = Bus.query
  · rw [if_pos hx] at eq
    split_ifs at eq with hy h <;> first | exact hx.trans hy.symm | cases eq
  rw [if_neg hx] at eq
  by_cases hy : y = Bus.query
  · rw [if_pos hy] at eq
    split_ifs at eq <;> cases eq
  rw [if_neg hy] at eq
  split_ifs at eq with leftTap rightTap
  · exact leftTap.choose_spec.trans ((congrArg divisor
      (tap_injective cfg j h (Sum.inl.inj (Sum.inr.inj eq)))).trans rightTap.choose_spec.symm)
  · cases eq
  · cases eq
  · exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj eq)))

open Classical in
def bus : pins ↪ Fin 2 ⊕ Extra net K where
  toFun i := if i = Bus.left then .inr (.inr (.inl headId)) else extend (box (place cfg j h i))
  inj' := by
    intro x y e
    dsimp only at e
    split_ifs at e with l r
    · exact l.trans r.symm
    · cases e
    · cases e
    · exact place_injective cfg j h (box.injective ((extend).injective e))

local notation "liveBus" => PEJ5NativeLayerTail.Native.ports (net := net) (I := Lanes) (bus cfg j h box)
local notation "pin" => Birth.ports headId (lanes cfg j h box)

theorem grid : lanes cfg j h box 1 = header cfg j h box (Work.arg .binary) := rfl

theorem publicLeft : liveBus Bus.left = pin 2 := by
  change Bank.work (bus cfg j h box Bus.left) = _
  simp only [bus]
  rfl

theorem query : liveBus Bus.query = pin 4 := by
  change Bank.work (bus cfg j h box Bus.query) = _
  simp only [bus,Function.Embedding.coeFn_mk,place,
    if_neg (show (Bus.query : pins) ≠ Bus.left by intro e; cases e),if_true]
  rfl

theorem split (b : Fin 4) :
    liveBus (divisor b) = scratch net K (header cfg j h box (tap cfg j h b)) := by
  have occ : ∃ a, (divisor b : pins) = divisor a := ⟨b,rfl⟩
  have val : b = occ.choose := by
    have eq := occ.choose_spec
    have e := Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj eq)))
    have e' := congrArg Fin.val e
    exact Fin.ext e'
  change Bank.work (bus cfg j h box (divisor b)) = _
  simp only [bus,Function.Embedding.coeFn_mk,place,
    if_neg (show (divisor b : pins) ≠ Bus.left by intro e; cases e),
    if_neg (show (divisor b : pins) ≠ Bus.query by intro e; cases e),dif_pos occ,← val]
  rfl

open PEJ5HeadWireBridge (Arg)

local notation "path₀" => Function.Embedding.trans (keys cfg j h box) privateAt

def spare (i : Fin 2) : room := .inr (.inr (.inr (.inr (.inr i))))

def socket : Arg → room
  | .query => .inr (.inr (.inl 4))
  | .scale => .inr (.inr (.inr (.inl Bus.output)))
  | .tol => .inr (.inl (Work.arg (.output none none)))
  | .bound => .inr (.inl (Work.arg (.output (some h) none)))

def triple {X : Type} (x y z : X) (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) : Fin 3 ↪ X :=
  ⟨![x,y,z],by
    intro i j eq
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (a eq).elim | exact (b eq).elim | exact (c eq).elim |
        exact (a eq.symm).elim | exact (b eq.symm).elim | exact (c eq.symm).elim⟩

local notation "pinAt" => socket cfg j h (T := T)
local notation "tmpAt" => spare cfg j h (T := T)

def selector (i : Arg) : Fin 3 ↪ room :=
  triple (pinAt i) (tmpAt 0) (tmpAt 1)
    (by cases i <;> intro eq <;> cases eq) (by cases i <;> intro eq <;> cases eq)
    (by intro eq; cases eq)

def layout : Layout path₀ where
  p i := (selector cfg j h i).trans locate
  l := triple (locate (tmpAt 0)) (left net K headId) (path₀ (cacheKey false))
    (by intro eq; have n := Bank.work.injective eq; cases n)
    (by
      intro eq
      have same := (locate).injective (show locate (tmpAt 0) =
        locate (.inr (.inr (.inr (.inr (.inl (cacheKey false)))))) from eq)
      cases same)
    (by intro eq; have n := Bank.work.injective eq; cases n)
  r := .inr (Bank.cache headId)
  outside i n a eq := by
    have e := (locate).injective (show
      locate (.inr (.inr (.inr (.inr (.inl a))))) = locate (selector cfg j h i n) from eq)
    cases i <;> fin_cases n <;> cases e
  spare a eq := by
    have e := (locate).injective (show
      locate (.inr (.inr (.inr (.inr (.inl a))))) = locate (tmpAt 0) from eq)
    cases e
  past _ e := by have n := Bank.work.injective e; cases n
  toLeft := rfl
  next _ e := by cases e

theorem ordinary (i : pins) (hl : i ≠ Bus.left) (hq : i ≠ Bus.query) (off : ∀ b, i ≠ divisor b) :
    liveBus i = locate (.inr (.inr (.inr (.inl i)))) := by
  have no : ¬ ∃ b, i = divisor b := fun ⟨b,eq⟩ => off b eq
  change Bank.work (bus cfg j h box i) = _
  simp only [bus,Function.Embedding.coeFn_mk,place,if_neg hl,if_neg hq,dif_neg no]
  rfl

theorem scalar : liveBus Bus.output = locate (pinAt .scale) :=
  ordinary cfg j h box _ (by intro eq; cases eq) (by intro eq; cases eq)
    (by intro b eq; fin_cases b <;> cases eq)

theorem header_off (g : Option (Fin (net j).headCount)) :
    let r := scratch net K (header cfg j h box (Work.arg (.output g none)))
    r ≠ pin 2 ∧ r ≠ pin 3 ∧ r ≠ pin 4 ∧ r ≠ liveBus Bus.output := by
  intro r
  rw [scalar]
  change _ ∧ _ ∧ locate (.inr (.inl (Work.arg (.output g none)))) ≠ locate (pinAt .query) ∧
    locate (.inr (.inl (Work.arg (.output g none)))) ≠ locate (pinAt .scale)
  refine ⟨?_,?_,?_,?_⟩
  · intro e; have n := Bank.work.injective e; cases n
  · intro e; change scratch net K _ = .inr (Bank.cache headId) at e; cases e
  · intro e; have k := (locate).injective e; cases k
  · intro e; have k := (locate).injective e; cases k

variable [DecidableEq K] [DecidableEq T]

abbrev Tag (span : ℕ) :=
  PEJ5NativeHeadPrepare.Label blockₕ ⊕ Fin span ⊕ Wiring.PC (Wₕ).qkDim (Wₕ).valueDim ⊕
    Wiring.NativePC (Wₕ).qkDim (Wₕ).valueDim

variable {span : ℕ} (pc : Tag (net := net) j h span ↪ Y)

def prepareAt : PEJ5NativeHeadPrepare.Label blockₕ ↪ Y :=
  Function.Embedding.inl.trans pc

def scaleAt : Fin span ↪ Y :=
  Function.Embedding.inl.trans (Function.Embedding.inr.trans pc)

def loadAt : Wiring.PC (Wₕ).qkDim (Wₕ).valueDim ↪ Y :=
  Function.Embedding.inl.trans (Function.Embedding.inr.trans (Function.Embedding.inr.trans pc))

def nativeAt : Wiring.NativePC (Wₕ).qkDim (Wₕ).valueDim ↪ Y :=
  Function.Embedding.inr.trans (Function.Embedding.inr.trans (Function.Embedding.inr.trans pc))

local notation "loc" => Boarding.labels D d Y
local notation "machine₀" => Wiring.engine (I4.HeadWeights.qkDim Wₕ) (I4.HeadWeights.valueDim Wₕ)
def instructions (cmd : Cmd (Full (Wₕ).qkDim (Wₕ).valueDim T))
    (pc : Tag (net := net) j h cmd.span ↪ Y) (ret : Y) (V : Type) : Tag (net := net) j h cmd.span → Op net (Extra net K)
    (Block d ⊕ Y) (Return.Reg cfg.threshold (V × PEJ3Installed.Register))
  | .inl a => PEJ5NativeHeadPrepare.code pin (p := blockₕ) (fun l => loc ((prepareAt (net := net) j h pc) l))
      (loc ((scaleAt (net := net) j h pc) ⟨0,cmd.span_pos⟩)) a
  | .inr (.inl a) => PEJ5NativeLayerTail.Native.instructions (bus cfg j h box) cmd
      (((scaleAt (net := net) j h pc)).trans (Restore.jumpBody Y d)) (loc ((loadAt (net := net) j h pc) (.inl (.query,.inl true)))) a
  | .inr (.inr (.inl a)) => Wiring.code (layout cfg j h box) (((loadAt (net := net) j h pc)).trans loc)
      (loc ((nativeAt (net := net) j h pc) ((machine₀).liftPC (machine₀).entry))) (loc ret) a
  | .inr (.inr (.inr a)) =>
      Boarding.compileHead cfg (keys cfg j h box) (nativeAt (net := net) j h pc) ret (machine₀).standalone V a

end
end Socket

namespace Socket
open Dispatch
open scoped PEJ3Installed PEJ3Installed.Multiply PEJ3Installed.Update
open scoped PEJ3Installed.Horner PEJ3Installed.Scan PEJ3Installed.Head
open scoped PEJ3Installed.Build PEJ3Installed.Shift PEJ3Installed.Front
open PEJ5HeadWireBridge (Axis Layout Source outputKey cacheKey Kept Away)
open PEJ5NativeLayerTail.Incoming (Packet)
open WindowAlphabet (stack score)
open PEJ5NativeLayerTail (Cmd)
open PEJ5NativeScale

open PEJ5NativeScale.Bus (Full queryWords)
open PEJ5FramedRowAndCache (scaleFromCache)
open PEJ3CacheRoundCodes (encodeRational)
open HeadScale (divisor)
open Return PEJ5NativeHeadPrepare
open PEJ5StoredRowReturn (Block OnStacks saved frameWidth)
open PEJ5NativePlanHeader (Registers)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (Cursor Cell)
open PEJ5FramedRowAndCache (HiddenAt prepareHead HeadPrepared fractionOf ExtendsCache)
open PEJ3FramedHeadBitTime (FramedInput)
open LayerOutputResidual (Fits)
open StoredFrames (wire storage)
open PEJ4NativeRoot

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (j : Fin D) (h : Fin (net j).headCount)

local notation "Wₕ" => (I4.LayerWeights.heads (net j) h)
local notation "blockₕ" => (headBlock Wₕ false)
local notation "headId" => (Sigma.mk j h : FixedWindow.HeadIndex net)

/-- Finite controller and numeric constants only. The correctness of a
controller is proved separately for every choice of ambient table. -/
structure ModuleCode {dim : ℕ} (W : I4.HeadWeights dim) where
  index : Type
  finiteIndex : Fintype index
  indexEq : DecidableEq index
  scaleCmd : Cmd (Full W.qkDim W.valueDim index)
  rate : ℕ
  field : ℕ

attribute [instance] ModuleCode.finiteIndex ModuleCode.indexEq

namespace ModuleCode

variable {dim : ℕ} {W : I4.HeadWeights dim} (p : ModuleCode W)

abbrev Pool := Space W.qkDim W.valueDim p.index

def bound := PEJ3Installed.Front.field W.valueDim p.field

/-- Expand the constant in the actual Scan.Window constructed from
Fields. The denominator and precision factors are independent of w,H. -/
def raw : ℕ :=
  let m := 6*p.bound+2
  let n := (9*W.qkDim+8)*p.bound
  Packet.rawFactor ((n+(m+1))*m+1) p.bound 1

def visible := Packet.fieldFactor p.bound 1

end ModuleCode

/-- The actual runHead returns the very same cache cursor and readout.
This equality retains the original signs and padding. -/
def sameHead {dim : ℕ} (W : I4.HeadWeights dim) (s n : ℕ) (t v : ℚ)
    (src old dest : Cursor) (res : Fin W.valueDim → ℚ) : Prop :=
  ∃ (xs : Fin dim → RationalWord) (tail : List Cell)
    (o : PEJ5FramedRowAndCache.HeadResult W.qkDim W.valueDim),
    src.right = wordCells xs ++ Cell.endRows :: tail ∧
    (∀ r, 0 < value (xs r).denominator) ∧
    PEJ5FramedRowAndCache.runHead W s n t v xs old = some o ∧ o.cache = dest ∧ o.readout = res

/-- A head uses a single finite subtable. The common hidden vector and
plan are shared, and its private zone starts blank. All other heads'
zones, the plan, the hidden input and the other public caches survive. -/
theorem mounted_run (A : ℕ) :
    ∃ p : ModuleCode Wₕ,
    ∀ {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
      (body : BodyCode cfg K Y (V × PEJ3Installed.Register))
      (box : Zone cfg j h p.index ↪ K) (pc : Tag (net := net) j h p.scaleCmd.span ↪ Y) (ret : Y),
    let slots := header cfg j h box
    let links := (keys cfg j h box).trans (Boarding.privatePorts net K)
    let tags := prepareAt (net := net) j h pc
    (∀ a, body.code (pc a) = instructions cfg j h box p.scaleCmd pc ret V a) →
    body.init.2 = (none,none) →
    cfg.Valid → 1 ≤ cfg.a → 0 < cfg.eps → d ≤ cfg.dmax →
    ∀ (w : List Bool) (H i : ℕ) (prev : Prefix net i),
    let J := windowLength w H
    let Q := peak cfg.encoding w cfg.a H
    prefixRun cfg w i = some prev → i < J →
    ∀ (m : Ports (Pool net K) → List Symbol)
      {z : List Bool} {s tick : ℕ} {t : RationalWord} {v : Fin (net j).headCount → RationalWord},
    PEJ5NativePlanHeader.Result cfg j w H i z s tick t v →
    Header.actualPins cfg j slots m z s t v →
    ∀ (src : Cursor) (x : Fin d → ℚ), HiddenAt src x → frameWidth src ≤ A * bits J Q →
    m (scratch net K (box (.inl ()))) = wire src.right →
    OnStacks m (left net K headId) (.inr (Bank.cache headId)) (prev.live.caches j h) →
    (∀ a, m (scratch net K (box (.inr (.inr a)))) = []) →
    ∃ (ref : PEJ5KVOnline.State net i) (f : FramedInput i (Wₕ).qkDim (Wₕ).valueDim)
      (a : Packet (Wₕ).valueDim) (ticks : ℕ) (out : Ports (Pool net K) → List Symbol),
      Schedule145.reference cfg w i = some ref ∧
      f.cacheTail = [] ∧
      f.stored = I10.writeCache s (ref.cache j h) (I10.projectKV Wₕ x) ∧
      f.birth = PEJ3BornWords.writeBirths s (ref.birth j h) ∧
      ExtendsCache (prev.live.caches j h) f.cacheEnd ∧
      sameHead Wₕ s i t.getValue (v h).getValue src (prev.live.caches j h) f.cacheEnd a.readout ∧
      a.readout = (J3.certifiedHeadStep s t.getValue (v h).getValue
        (I10.projectQuery Wₕ x) (ref.cache j h) (I10.projectKV Wₕ x)).2 ∧
      a.Size (p.raw * (J+bits J Q^2)) (p.visible * bits J Q) ∧
      ticks ≤ p.rate * localWork J Q ∧
      Runs (deployed cfg (install cfg body)).step
        (Header.resume cfg body (tags (entry blockₕ)) prev m)
        (Header.resume cfg body ret prev out) ticks ∧
      OnStacks out (left net K headId) (.inr (Bank.cache headId)) f.cacheEnd ∧
      out (links outputKey) = stack score a.input.right ∧
      (∀ r, r ≠ left net K headId → r ≠ .inr (Bank.cache headId) →
        (∀ b, r ≠ scratch net K (box (.inr (.inr b)))) → out r = m r) := by
  obtain ⟨T,ft,dt,cmd,C,F,go⟩ := Combined.head_run cfg j h A
  refine ⟨⟨T,ft,dt,cmd,C,F⟩,?_⟩
  intro K Y V dk fk fy fv body box pc ret slots links tags put blank valid ha he hd
    w H i prev J Q pre hi m z s tick t v plan pins src x hidden hw source old empty
  let l := lanes cfg j h box
  let pin := Birth.ports headId l
  let ports := PEJ5NativeLayerTail.Native.ports (net := net) (I := Lanes) (bus cfg j h box)
  let openAt := box.trans (Boarding.privatePorts net K)
  let z₀ := layout cfg j h box
  have idle (a : PortId) (big : 5 ≤ a.val) : m (scratch net K (l a)) = [] := by
    have n₀ : a ≠ 0 := by intro eq; subst a; contradiction
    have n₁ : a ≠ 1 := by intro eq; subst a; contradiction
    change m (scratch net K (box (if a = 0 then .inl () else if a = 1 then
      .inr (.inl (Work.arg .binary)) else .inr (.inr (.inl a))))) = []
    rw [if_neg n₀,if_neg n₁]
    exact empty (.inl a)
  have vacant (a) (hl : a ≠ Bus.left) (hq : a ≠ Bus.query) (off : ∀ b, a ≠ divisor b) :
      m (ports a) = [] := by
    rw [show ports a = _ from ordinary cfg j h box a hl hq off]
    exact empty (.inr (.inl a))
  let fresh := fun r => r ≠ pin 2 ∧ r ≠ pin 3 ∧ r ≠ pin 4 ∧ r ≠ ports Bus.output ∧ m r = []
  have extra (a) : fresh (openAt (.inr (.inr (.inr (.inr a))))) := by
    unfold fresh
    rw [show ports Bus.output = _ from scalar cfg j h box]
    refine ⟨?_,?_,?_,?_,empty (.inr (.inr a))⟩
    · intro e; have r := Bank.work.injective e; cases r
    · intro e
      change scratch net K _ = .inr (Bank.cache headId) at e
      cases e
    · intro e
      have r := openAt.injective (show openAt (.inr (.inr (.inr (.inr a)))) =
        openAt (.inr (.inr (.inl 4))) from e)
      cases r
    · intro e; have r := openAt.injective e; cases r
  have spareOK (a) : fresh (z₀.p a 1) ∧ fresh (z₀.p a 2) := by
    cases a <;> exact ⟨extra (.inr 0),extra (.inr 1)⟩
  obtain ⟨ref,xs,tail,p,f,scale,fields,a,n,out,reference,words,den,ok,_,_,_,_,_,uc,ct,ust,ub,ext,
    _,_,_,_,read,size,paid,run,cache,output,_,_,rest⟩ :=
    go body slots l (bus cfg j h box) tags (scaleAt (net := net) j h pc) (keys cfg j h box)
      (nativeAt (net := net) j h pc) (loadAt (net := net) j h pc) ret z₀
      (fun a => put (.inl a)) (fun a => put (.inr (.inl a)))
      (fun a => put (.inr (.inr (.inr a)))) (fun a => put (.inr (.inr (.inl a)))) blank
      (query cfg j h box).symm (scalar cfg j h box).symm rfl rfl (publicLeft cfg j h box).symm rfl
      (grid cfg j h box) (publicLeft cfg j h box) (query cfg j h box)
      (split cfg j h box) (header_off cfg j h box) valid ha he hd w H i prev pre hi m plan
      pins src x hidden hw source old idle (empty (.inl 4)) vacant spareOK (extra (.inr 0))
      (fun a => extra (.inl a))
  rw [← uc] at ext
  have exactCall : sameHead Wₕ s i t.getValue (v h).getValue src (prev.live.caches j h)
      f.cacheEnd a.readout := by
    obtain ⟨_,ref₀,found,_,hr,atRef,_⟩ := Schedule145.prefix_spec cfg w valid i
    cases Option.some.inj (pre.symm.trans found)
    cases Option.some.inj (reference.symm.trans hr)
    obtain ⟨o,job,readEq,_,_⟩ := PEJ5FramedRowAndCache.runHead_framed Wₕ s t.getValue
      (v h).getValue xs x (fun r => (den r).1) (fun r => (den r).2)
      (prev.live.caches j h) (ref.cache j h) (ref.birth j h) (atRef.2 j h)
    have eq := PEJ5BirthCacheWidth.cache_after_head Wₕ s t.getValue (v h).getValue xs
      (prev.live.caches j h) o job p ok f.rows f.birth f.stored f.cacheTail uc.symm f.represented
    exact ⟨xs,tail,o,words,(fun r => (den r).1),job,eq.trans uc.symm,readEq.trans read.symm⟩
  refine ⟨ref,f,a,n,out,reference,ct,ust,ub,ext,exactCall,read,size,paid,run,cache,output,?_⟩
  intro r hl hr off
  apply rest r (fun a => (off (.inr (.inr (.inl a)))).symm) hl hr (off (.inl 4))
  rw [scalar]
  exact off (.inr (.inl Bus.output))

end
end Socket

namespace Heads
open Socket PEJ4NativeRoot
open scoped PEJ3Installed PEJ3Installed.Multiply PEJ3Installed.Update
open scoped PEJ3Installed.Horner PEJ3Installed.Scan PEJ3Installed.Head
open scoped PEJ3Installed.Build PEJ3Installed.Shift PEJ3Installed.Front
open PEJ5HeadWireBridge (Axis Layout Source outputKey cacheKey Kept Away)
open PEJ5NativeLayerTail.Incoming (Packet Packets)
open WindowAlphabet (stack score)
open Return PEJ5NativeHeadPrepare
open PEJ5StoredRowReturn (Block OnStacks frameWidth)
open PEJ5NativePlanHeader (Registers)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3ScoreTape (Cursor)
open PEJ5FramedRowAndCache (HiddenAt ExtendsCache)
open PEJ3FramedHeadBitTime (FramedInput)
open StoredFrames (wire)

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (j : Fin D) (h : Fin (net j).headCount)

local notation "Wₕ" => (I4.LayerWeights.heads (net j) h)
local notation "blockₕ" => (headBlock Wₕ false)
local notation "headId" => (Sigma.mk j h : FixedWindow.HeadIndex net)

abbrev Group {dim : ℕ} (W : I4.LayerWeights dim) := (g : Fin W.headCount) → ModuleCode (W.heads g)

variable (p : Group (net j)) {K Y V : Type}

abbrev Store :=
  Unit ⊕ Work.Key (Registers cfg j) ⊕ Σ g, (p g).Pool

abbrev Label := Σ g, Tag (net := net) j g (p g).scaleCmd.span

variable (slot : Store cfg j p ↪ K) (tags : Label (net := net) j p ↪ Y) (ret : Y)

def zone : Zone cfg j h (p h).index ↪ K where
  toFun
    | .inl u => slot (.inl u)
    | .inr (.inl i) => slot (.inr (.inl i))
    | .inr (.inr i) => slot (.inr (.inr ⟨h,i⟩))
  inj' := by
    rintro (u|a|b) (v|c|d) eq <;> have same := slot.injective eq <;> cases same <;> rfl

def pc : Tag (net := net) j h (p h).scaleCmd.span ↪ Y where
  toFun a := tags ⟨h,a⟩
  inj' := by intro a b e; cases tags.injective e; rfl

def headerPorts : Work.Key (Registers cfg j) ↪ K where
  toFun a := slot (.inr (.inl a))
  inj' := by intro a b e; cases slot.injective e; rfl

def mark (u : ℕ) : Y :=
  if b : u < (net j).headCount then
    tags ⟨⟨u,b⟩,.inl (entry (headBlock ((net j).heads ⟨u,b⟩) false))⟩
  else ret

theorem mark_at : mark (net := net) j p tags ret h.val =
    prepareAt (net := net) j h (pc (net := net) j h p tags) (entry blockₕ) := by
  rw [mark,dif_pos h.isLt]
  rfl

theorem mark_end : mark (net := net) j p tags ret (net j).headCount = ret :=
  dif_neg (lt_irrefl _)

def code [DecidableEq K] (V : Type) (a : Label (net := net) j p) : Op net (Extra net K)
    (Block d ⊕ Y) (Return.Reg cfg.threshold (V × PEJ3Installed.Register)) :=
  instructions cfg j a.1 (zone cfg j a.1 p slot) (p a.1).scaleCmd (pc (net := net) j a.1 p tags)
    (mark (net := net) j p tags ret (a.1.val+1)) V a.2

local notation "PN" => Ports (Pool net K)
local notation "lane" => slot.trans (Boarding.privatePorts net K)

def localPort (a : (p h).Pool) : PN := lane (.inr (.inr ⟨h,a⟩))

def aside (r : PN) : Prop :=
  r ≠ left net K headId ∧ r ≠ .inr (Bank.cache headId) ∧ ∀ a, r ≠ localPort cfg j h p slot a

theorem common (a : Unit ⊕ Work.Key (Registers cfg j)) :
    aside cfg j h p slot (lane (Sum.map id Sum.inl a)) := by
  refine ⟨?_,?_,?_⟩
  · intro e; have eq := Bank.work.injective e; cases eq
  · intro e; cases e
  · intro b e
    have eq := (lane).injective e
    cases a <;> cases eq

theorem other (g : Fin (net j).headCount) (ne : h ≠ g) :
    aside cfg j g p slot (left net K headId) ∧
    aside cfg j g p slot (.inr (Bank.cache headId)) ∧
    ∀ a, aside cfg j g p slot (localPort cfg j h p slot a) := by
  have idx : headId ≠ (⟨j,g⟩ : FixedWindow.HeadIndex net) := by
    intro eq; cases eq; exact ne rfl
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,fun a => ⟨?_,?_,?_⟩⟩
  · intro e; exact idx (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Bank.work.injective e))))
  · intro e; cases e
  · intro b e; have eq := Bank.work.injective e; cases eq
  · intro e; cases e
  · intro e; exact idx (Bank.cache.injective (Sum.inr.inj e))
  · intro b e; cases e
  · intro e; have eq := Bank.work.injective e; cases eq
  · intro e; cases e
  · intro b e
    have eq := Sum.inr.inj (Sum.inr.inj ((lane).injective e))
    exact ne (congrArg Sigma.fst eq)

def rate := (net j).headCount * ∑ g, (p g).rate
def raw := ∑ g, (p g).raw
def visible := ∑ g, (p g).visible

def packetOut := localPort cfg j h p slot (.inr (.inr (.inl outputKey)))

def Held (u : ℕ) (m out : PN → List Symbol) :=
  ∀ r, (∀ g : Fin (net j).headCount, g.val < u → aside cfg j g p slot r) → out r = m r

def channel (src : Cursor) {i : ℕ} (prev : Prefix net i) (ref : PEJ5KVOnline.State net i)
    (s : ℕ) (t : RationalWord) (v : Fin (net j).headCount → RationalWord) (x : Fin d → ℚ)
    (J Q : ℕ) (m : PN → List Symbol) (f : FramedInput i (Wₕ).qkDim (Wₕ).valueDim)
    (a : Packet (Wₕ).valueDim) : Prop :=
  f.cacheTail = [] ∧
  f.stored = I10.writeCache s (ref.cache j h) (I10.projectKV Wₕ x) ∧
  f.birth = PEJ3BornWords.writeBirths s (ref.birth j h) ∧
  ExtendsCache (prev.live.caches j h) f.cacheEnd ∧
  sameHead Wₕ s i t.getValue (v h).getValue src (prev.live.caches j h) f.cacheEnd a.readout ∧
  a.readout = (J3.certifiedHeadStep s t.getValue (v h).getValue
    (I10.projectQuery Wₕ x) (ref.cache j h) (I10.projectKV Wₕ x)).2 ∧
  a.Size (raw (net := net) j p * (J+bits J Q^2)) (visible (net := net) j p * bits J Q) ∧
  OnStacks m (left net K headId) (.inr (Bank.cache headId)) f.cacheEnd ∧
  m (packetOut cfg j h p slot) = stack score a.input.right

theorem channel_next (src : Cursor) {i : ℕ} (prev : Prefix net i) (ref : PEJ5KVOnline.State net i)
    (s : ℕ) (t : RationalWord) (v : Fin (net j).headCount → RationalWord) (x : Fin d → ℚ)
    (J Q : ℕ) {m out : PN → List Symbol} {f : FramedInput i (Wₕ).qkDim (Wₕ).valueDim}
    {a : Packet (Wₕ).valueDim}
    (ok : channel cfg j h p slot src prev ref s t v x J Q m f a)
    (g : Fin (net j).headCount) (ne : h ≠ g)
    (keep : ∀ r, aside cfg j g p slot r → out r = m r) :
    channel cfg j h p slot src prev ref s t v x J Q out f a := by
  obtain ⟨off₁,off₂,off₃⟩ := other cfg j h p slot g ne
  obtain ⟨ct,ust,ub,ext,exactCall,read,size,cache,pin⟩ := ok
  exact ⟨ct,ust,ub,ext,exactCall,read,size,⟨(keep _ off₁).trans cache.1,(keep _ off₂).trans cache.2⟩,
    (keep _ (off₃ _)).trans pin⟩

/-- A single table executes the heads in order. A completed channel
retains both public cache halves and its private, scored output. -/
theorem group_run (A : ℕ) :
    ∃ programs : Group (net j),
    ∀ {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
      (body : BodyCode cfg K Y (V × PEJ3Installed.Register))
      (box : Store cfg j programs ↪ K) (labels : Label (net := net) j programs ↪ Y) (leave : Y),
    (∀ a, body.code (labels a) = code cfg j programs box labels leave V a) →
    body.init.2 = (none,none) →
    cfg.Valid → 1 ≤ cfg.a → 0 < cfg.eps → d ≤ cfg.dmax →
    ∀ (w : List Bool) (H i : ℕ) (prev : Prefix net i),
    let J := windowLength w H
    let Q := peak cfg.encoding w cfg.a H
    prefixRun cfg w i = some prev → i < J →
    ∀ (m : Ports (Pool net K) → List Symbol)
      {z : List Bool} {s tick : ℕ} {t : RationalWord} {v : Fin (net j).headCount → RationalWord},
    PEJ5NativePlanHeader.Result cfg j w H i z s tick t v →
    Header.actualPins cfg j (headerPorts cfg j programs box) m z s t v →
    ∀ (src : Cursor) (x : Fin d → ℚ), HiddenAt src x → frameWidth src ≤ A * bits J Q →
    m (scratch net K (box (.inl ()))) = wire src.right →
    (∀ g, OnStacks m (left net K ⟨j,g⟩) (.inr (Bank.cache ⟨j,g⟩)) (prev.live.caches j g)) →
    (∀ g a, m (localPort cfg j g programs box a) = []) →
    ∃ (ref : PEJ5KVOnline.State net i)
      (frames : ∀ g, FramedInput i ((net j).heads g).qkDim ((net j).heads g).valueDim)
      (packets : Packets (net j)) (ticks : ℕ) (out : Ports (Pool net K) → List Symbol),
      Schedule145.reference cfg w i = some ref ∧
      (∀ g, channel cfg j g programs box src prev ref s t v x J Q out (frames g) (packets g)) ∧
      ticks ≤ rate (net := net) j programs * localWork J Q ∧
      Runs (deployed cfg (install cfg body)).step
        (Header.resume cfg body (mark (net := net) j programs labels leave 0) prev m)
        (Header.resume cfg body leave prev out) ticks ∧
      Held cfg j programs box (net j).headCount m out := by
  classical
  choose programs each using (fun g => mounted_run cfg j g A)
  refine ⟨programs,?_⟩
  intro K Y V dk fk fy fv body box labels leave put blank valid ha he hd
    w H i prev J Q pre hi m z s tick t v plan pins src x hidden hw source old empty
  obtain ⟨_,ref,_,_,reference,_,_⟩ := Schedule145.prefix_spec cfg w valid i
  let lab := mark (net := net) j programs labels leave
  let a := ∑ g, (programs g).rate
  let M := deployed cfg (install cfg body)
  have loop (u : ℕ) (le : u ≤ (net j).headCount) :
      ∃ (n : ℕ) (b : Ports (Pool net K) → List Symbol),
        Runs M.step (Header.resume cfg body (lab 0) prev m) (Header.resume cfg body (lab u) prev b) n ∧
        n ≤ u*a*localWork J Q ∧ Held cfg j programs box u m b ∧
        ∀ g : Fin (net j).headCount, g.val < u → ∃ f y, channel cfg j g programs box src prev ref
          s t v x J Q b f y := by
    induction u with
    | zero => exact ⟨0,m,rfl,Nat.zero_le _,fun _ _ => rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
    | succ u ih =>
      let g : Fin (net j).headCount := ⟨u,le⟩
      obtain ⟨n,b,run,cost,live,done⟩ := ih (Nat.le_of_succ_le le)
      have same (r) (a₀ : ∀ k : Fin (net j).headCount, k.val < u → aside cfg j k programs box r) : b r = m r :=
        live r a₀
      have later (k : Fin (net j).headCount) (hk : k.val < u) :=
        other cfg j g programs box k (by intro e; subst k; exact lt_irrefl u hk)
      have before : OnStacks b (left net K ⟨j,g⟩) (.inr (Bank.cache ⟨j,g⟩)) (prev.live.caches j g) :=
        ⟨(same _ (fun k h => (later k h).1)).trans (old g).1,
         (same _ (fun k h => (later k h).2.1)).trans (old g).2⟩
      have free (r) := (same _ (fun k h => (later k h).2.2 r)).trans (empty g r)
      have atInput := (same _ (fun k _ => common cfg j k programs box (.inl ()))).trans source
      have atHeader : Header.actualPins cfg j (headerPorts cfg j programs box) b z s t v := by
        unfold Header.actualPins
        have eq : (fun r : Registers cfg j =>
            b (scratch net K (headerPorts cfg j programs box (Work.arg r)))) =
            (fun r : Registers cfg j =>
            m (scratch net K (headerPorts cfg j programs box (Work.arg r)))) :=
          funext (fun r => same _ (fun k _ => common cfg j k programs box (.inr (Work.arg r))))
        rw [eq]
        exact pins
      obtain ⟨ref',f,y,n',out,eq,ct,ust,ub,ext,exactCall,read,size,bill,segment,cache,output,away⟩ :=
        each g body (zone cfg j g programs box) (pc (net := net) j g programs labels) (lab (u+1))
          (fun l => put ⟨g,l⟩) blank valid ha he hd w H i prev pre hi b plan
          atHeader src x hidden hw atInput before free
      cases Option.some.inj (reference.symm.trans eq)
      have head : lab u = prepareAt (net := net) j g (pc (net := net) j g programs labels)
          (entry (headBlock ((net j).heads g) false)) :=
        mark_at (net := net) j g programs labels leave
      rw [← head] at segment
      have stay (r) (off : aside cfg j g programs box r) : out r = b r :=
        away r off.1 off.2.1 off.2.2
      have rateBound : (programs g).rate ≤ a :=
        Finset.single_le_sum (f := fun k => (programs k).rate) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
      refine ⟨n+n',out,thenRun M.step run segment,?_,?_,?_⟩
      · rw [Nat.succ_mul,add_mul]
        exact Nat.add_le_add cost (bill.trans (Nat.mul_le_mul_right _ rateBound))
      · intro r off
        exact (stay r (off g (Nat.lt_succ_self _))).trans
          (live r (fun k h => off k (Nat.lt_succ_of_lt h)))
      · intro k hk
        by_cases hit : k = g
        · subst k
          have rawLe : (programs g).raw ≤ raw (net := net) j programs :=
            Finset.single_le_sum (f := fun l => (programs l).raw) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
          have valLe : (programs g).visible ≤ visible (net := net) j programs :=
            Finset.single_le_sum (f := fun l => (programs l).visible) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
          exact ⟨f,y,ct,ust,ub,ext,exactCall,read,
            size.mono (Nat.mul_le_mul_right _ rawLe) (Nat.mul_le_mul_right _ valLe),cache,output⟩
        · have low : k.val < u := lt_of_le_of_ne (Nat.le_of_lt_succ hk) (fun e => hit (Fin.ext e))
          obtain ⟨f₀,y₀,good⟩ := done k low
          exact ⟨f₀,y₀,channel_next cfg j k programs box src prev ref s t v x J Q good g hit stay⟩
  obtain ⟨n,b,run,paid,held,allHeads⟩ := loop (net j).headCount le_rfl
  choose frames packets result using (fun g => allHeads g g.isLt)
  have endAt : lab (net j).headCount = leave := mark_end (net := net) j programs labels leave
  rw [endAt] at run
  exact ⟨ref,frames,packets,n,b,reference,result,paid,run,held⟩

open PEJ5NativePlanHeader (planCmd rowQ)

abbrev TableLabel := Fin (planCmd cfg j).span ⊕ Label (net := net) j p

variable (board : TableLabel cfg j p ↪ Y)

def planAt : Fin (planCmd cfg j).span ↪ Y := Function.Embedding.inl.trans board

def headsAt : Label (net := net) j p ↪ Y := Function.Embedding.inr.trans board

def first : Y := planAt cfg j p board ⟨0,(planCmd cfg j).span_pos⟩

def instructions [DecidableEq K] (V : Type) : TableLabel cfg j p → Op net (Extra net K)
    (Block d ⊕ Y) (Return.Reg cfg.threshold (V × PEJ3Installed.Register))
  | .inl a => Header.commands cfg j (headerPorts cfg j p slot) (planAt cfg j p board)
      (mark (net := net) j p (headsAt cfg j p board) ret 0) (V × PEJ3Installed.Register) a
  | .inr a => code cfg j p slot (headsAt cfg j p board) ret V a

def total := (PEJ5NativePlanHeader.blueprint cfg j).rate
    (PEJ5NativePlanHeader.baseWidth cfg j) + rate (net := net) j p

/-- The initial header and all native heads share one register and one
copy of the layer input. The scheduler, seed and other layers survive. -/
theorem planned_group (A : ℕ) :
    ∃ programs : Group (net j),
    ∀ {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
      (body : BodyCode cfg K Y (V × PEJ3Installed.Register))
      (box : Store cfg j programs ↪ K) (labels : TableLabel cfg j programs ↪ Y) (leave : Y),
    (∀ a, body.code (labels a) = instructions cfg j programs box leave labels V a) →
    body.init.2 = (none,none) →
    cfg.Valid → 1 ≤ cfg.a → 0 < cfg.eps → d ≤ cfg.dmax →
    ∀ (w : List Bool) (H i : ℕ) (prev : Prefix net i),
    let J := windowLength w H
    let Q := peak cfg.encoding w cfg.a H
    prefixRun cfg w i = some prev → i < J →
    ∀ (m : Ports (Pool net K) → List Symbol),
    m (.inr (Bank.scheduler 5)) = (PEJ3WeightEncode.encode (rowQ cfg w i)).map some →
    m (.inr (Bank.scheduler 6)) = (PEJ3WeightEncode.encode i).map some →
    m (Bank.operands 1) = (ScaleReady.budget (rowQ cfg w i) (divisors cfg (firstPlan cfg)).1
      (divisors cfg (firstPlan cfg)).2).denominator.map some →
    ∀ (src : Cursor) (x : Fin d → ℚ), HiddenAt src x → frameWidth src ≤ A * bits J Q →
    m (scratch net K (box (.inl ()))) = wire src.right →
    (∀ g, OnStacks m (left net K ⟨j,g⟩) (.inr (Bank.cache ⟨j,g⟩)) (prev.live.caches j g)) →
    (∀ r, m (scratch net K (box (.inr r))) = []) →
    ∃ (z : List Bool) (s tick : ℕ) (t : RationalWord) (v : Fin (net j).headCount → RationalWord)
      (ref : PEJ5KVOnline.State net i)
      (frames : ∀ g, FramedInput i ((net j).heads g).qkDim ((net j).heads g).valueDim)
      (packets : Packets (net j)) (ticks : ℕ) (out : Ports (Pool net K) → List Symbol),
      PEJ5NativePlanHeader.Result cfg j w H i z s tick t v ∧
      Header.actualPins cfg j (headerPorts cfg j programs box) out z s t v ∧
      out (scratch net K (box (.inl ()))) = wire src.right ∧
      Schedule145.reference cfg w i = some ref ∧
      (∀ g, channel cfg j g programs box src prev ref s t v x J Q out (frames g) (packets g)) ∧
      ticks ≤ total cfg j programs * localWork J Q ∧
      Runs (deployed cfg (install cfg body)).step
        (Header.resume cfg body (first cfg j programs labels) prev m)
        (Header.resume cfg body leave prev out) ticks ∧
      ∀ r, (∀ a, scratch net K (box a) ≠ r) →
        (∀ g, r ≠ left net K ⟨j,g⟩) → (∀ g, r ≠ .inr (Bank.cache ⟨j,g⟩)) → out r = m r := by
  obtain ⟨programs,go⟩ := group_run cfg j A
  refine ⟨programs,?_⟩
  intro K Y V dk fk fy fv body box labels leave put blank valid ha he hd
    w H i prev J Q pre hi m prec idx seed src x hidden hw source old empty
  let slots := headerPorts cfg j programs box
  let labels₀ := planAt cfg j programs labels
  let labels₁ := headsAt cfg j programs labels
  let enter := mark (net := net) j programs labels₁ leave 0
  let port := box.trans (Boarding.privatePorts net K)
  obtain ⟨z,s,tick,t,v,b,plan,beginRun,pins,side⟩ :=
    Header.header_run cfg body j slots labels₀ enter w H prev (fun a => put (.inl a))
      valid he hi m prec idx seed (fun r => empty (.inl r))
  have inEq : b (port (.inl ())) = wire src.right := by
    refine (side _ ?_).trans source
    intro a e
    have eq := port.injective (show port (.inr (.inl a)) = port (.inl ()) from e)
    cases eq
  have keep (g) : OnStacks b (left net K ⟨j,g⟩) (.inr (Bank.cache ⟨j,g⟩)) (prev.live.caches j g) := by
    refine ⟨(side _ ?_).trans (old g).1,(side _ ?_).trans (old g).2⟩
    · intro a e; have eq := Bank.work.injective e; cases eq
    · intro a e; cases e
  have free (g a) : b (localPort cfg j g programs box a) = [] := by
    refine (side _ ?_).trans (empty (.inr ⟨g,a⟩))
    intro k e
    have eq := port.injective (show port (.inr (.inl k)) = port (.inr (.inr ⟨g,a⟩)) from e)
    cases eq
  obtain ⟨ref,frames,packets,n,out,reference,allHeads,paid,segment,held⟩ :=
    go body box labels₁ leave (fun a => put (.inr a)) blank valid ha he hd w H i prev pre hi b
      plan pins src x hidden hw inEq keep free
  have stayed (a) : out (port (Sum.map id Sum.inl a)) = b (port (Sum.map id Sum.inl a)) :=
    held _ (fun g _ => common cfg j g programs box a)
  refine ⟨z,s,tick,t,v,ref,frames,packets,tick+n,out,plan,?_,(stayed (.inl ())).trans inEq,
    reference,allHeads,?_,thenRun (deployed cfg (install cfg body)).step beginRun segment,?_⟩
  · unfold Header.actualPins
    have eq : (fun r : Registers cfg j => out (scratch net K (slots (Work.arg r)))) =
        (fun r : Registers cfg j => b (scratch net K (slots (Work.arg r)))) :=
      funext (fun r => stayed (.inr (Work.arg r)))
    rw [show headerPorts cfg j programs box = slots from rfl,eq]
    exact pins
  · rw [total,add_mul]
    exact Nat.add_le_add plan.1 paid
  · intro r outOfBox nl nr
    have safe (g) : aside cfg j g programs box r :=
      ⟨nl g,nr g,fun a => (outOfBox (.inr (.inr ⟨g,a⟩))).symm⟩
    exact (held _ (fun g _ => safe g)).trans (side r (fun a => outOfBox (.inr (.inl a))))

end
end Heads

namespace Panel
open Heads Return PEJ4NativeRoot
open PEJ5NativeLayerTail (Mem overlay overlay_at overlay_away)
open PEJ5NativeLayerTail.Link (Layer)
open PEJ5NativeLayerTail.Incoming (Packets)
open PEJ5NativeLayerTail
open PEJ5NativePlanHeader (Registers)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3ScoreTape (Cursor)
open StoredFrames (wire storage)
open WindowAlphabet (stack score)

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq
set_option maxRecDepth 16000
set_option maxHeartbeats 6200000

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
    (cfg : Recognizer net) (j : Fin D) (p : Group (net j))
    {b : I4.LayerBiases (net j)} {eps : ℚ} {last : Bool}
    (L : Layer (net j) b eps last) {K : Type}

abbrev Input := Unit ⊕ Fin (net j).headCount ⊕ Option Bool

def socket : Input (net := net) j ↪ L.Key where
  toFun
    | .inl _ => .inl (.inl ⟨none,Scatter.Key.right⟩)
    | .inr (.inl h) => .inl (.inl ⟨some h,Head.Key.right⟩)
    | .inr (.inr bit) => .inr (.inl bit)
  inj' := by
    rintro (⟨⟩|h|i) (⟨⟩|g|k) eq <;> cases eq <;> rfl

def headerKey : Option Bool → Work.Key (Registers cfg j)
  | none => Work.arg .unary
  | some b => Work.arg (.output none (some b))

def source : Input (net := net) j ↪ Store cfg j p where
  toFun
    | .inl _ => .inl ()
    | .inr (.inl h) => .inr (.inr ⟨h,.inr (.inr (.inl PEJ5HeadWireBridge.outputKey))⟩)
    | .inr (.inr bit) => .inr (.inl (headerKey cfg j bit))
  inj' := by
    rintro (⟨⟩|h|i) (⟨⟩|g|k) eq <;> try solve | cases eq <;> rfl
    cases i <;> cases k <;> cases eq <;> rfl

open Classical in
def patch {I P Z : Type} (a : I ↪ P) (r : I ↪ Z) : P ↪ Z ⊕ P where
  toFun u := if h : ∃ i, a i = u then .inl (r h.choose) else .inr u
  inj' := by
    intro x y e
    dsimp only at e
    split_ifs at e with hx hy
    · exact hx.choose_spec.symm.trans ((congrArg a (r.injective (Sum.inl.inj e))).trans hy.choose_spec)
    all_goals cases e
    rfl

theorem patch_hit {I P Z : Type} (a : I ↪ P) (r : I ↪ Z) (i : I) :
    patch a r (a i) = .inl (r i) := by
  have ex : ∃ k, a k = a i := ⟨i,rfl⟩
  classical
  change (if h : ∃ k, a k = a i then Sum.inl (r h.choose) else Sum.inr (a i)) = _
  rw [dif_pos ex, a.injective ex.choose_spec]

theorem patch_miss {I P Z : Type} (a : I ↪ P) (r : I ↪ Z) (u : P)
    (off : ∀ i, a i ≠ u) : patch a r u = .inr u := by
  have n : ¬∃ i, a i = u := fun ⟨i,h⟩ => off i h
  classical
  change (if h : ∃ k, a k = u then Sum.inl (r h.choose) else Sum.inr u) = _
  rw [dif_neg n]

abbrev Room := Store cfg j p ⊕ L.Key

variable (space : Room cfg j p L ↪ K)

def bank : Store cfg j p ↪ K := Function.Embedding.inl.trans space

def next : L.Key ↪ K := (patch (socket (net := net) j L) (source cfg j p)).trans space

theorem input {z : List Bool} {s : ℕ} {t : RationalWord} {v : Fin (net j).headCount → RationalWord}
    (hidden : Fin d → RationalWord) (a : Packets (net j))
    (m : Ports (Pool net K) → List Symbol)
    (pins : Header.actualPins cfg j (headerPorts cfg j p (bank cfg j p L space)) m z s t v)
    (live : m (scratch net K (space (.inl (.inl ())))) = storage hidden)
    (ports : ∀ g, m (packetOut cfg j g p (bank cfg j p L space)) = stack score (a g).input.right)
    (empty : ∀ l, m (scratch net K (space (.inr l))) = []) :
    ∀ l, m (scratch net K (next cfg j p L space l)) = L.scoredInput s t hidden a [] [] l := by
  intro l
  by_cases hit : ∃ i, socket (net := net) j L i = l
  · obtain ⟨i,rfl⟩ := hit
    change m (scratch net K (space (patch (socket (net := net) j L) (source cfg j p) _))) = _
    rw [patch_hit]
    rcases i with ⟨⟩|g|(_|b)
    · change _ = storage hidden ++ []
      rw [List.append_nil]
      exact live
    · exact ports g
    · exact pins.2.1
    · exact pins.2.2.1 b
  · change m (scratch net K (space (patch (socket (net := net) j L) (source cfg j p) _))) = _
    rw [patch_miss _ _ _ (fun i e => hit ⟨i,e⟩),empty]
    rcases l with ((⟨_|g,l⟩|l)|(l|l))
    · cases l <;> first | rfl | exact (hit ⟨.inl (),rfl⟩).elim
    · cases l <;> first | rfl | exact (hit ⟨.inr (.inl g),rfl⟩).elim
    · rfl
    · exact (hit ⟨.inr (.inr l),rfl⟩).elim
    · rfl

end
end Panel

namespace Panel
open Heads Return PEJ4NativeRoot PEJ5FramedRowAndCache
open PEJ5NativeLayerTail.Incoming (Packets)
open PEJ3CacheRoundCodes (wordCells RationalWord)
open PEJ3BitSubtract (value)
open PEJ3FramedHeadBitTime (FramedInput)
open PEJ3ScoreTape (Cursor Cell)
open PEJ3AffineToBirthCache (readHidden_framed)
open I4 I10 J3 J4 J5

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d} (cfg : Recognizer net)
    (j : Fin D) (p : Heads.Group (net j)) {K : Type}

def vector (xs : Fin d → RationalWord) : Cursor :=
  ⟨[],wordCells xs ++ [Cell.endRows]⟩

def valueAt (s : ℕ) (t : RationalWord) (xs : Fin d → RationalWord)
    (a : Packets (net j)) :=
  rationalLayerTail (net j) (cfg.bias j) cfg.eps (s,t.getValue) (decide (j.val+1=D))
    ((fun i => (xs i).getValue) +
      rationalAffine (net j).WO (cfg.bias j).bO
        (concatHeads (net j).valueDims (fun h => (a h).readout)))

theorem unique_input (xs ys : Fin d → RationalWord)
    (px : ∀ r, 0 < value (xs r).denominator) (py : ∀ r, 0 < value (ys r).denominator)
    (tail : List Cell) (same : (vector xs).right = wordCells ys ++ Cell.endRows :: tail) :
    xs = ys := by
  have h₁ := readHidden_framed xs px [] [Cell.endRows]
  have h₂ := readHidden_framed ys py [] (Cell.endRows :: tail)
  dsimp only at h₁ h₂
  change wordCells xs ++ [Cell.endRows] = _ at same
  rw [← same] at h₂
  exact congrArg (fun r => r.input) (Option.some.inj (h₁.symm.trans h₂))

variable (w : List Bool) (H : ℕ) {i : ℕ} (prev : Prefix net i)

def call (xs : Fin d → RationalWord) :=
  runLayer net (radii cfg w i) j (cfg.bias j) cfg.eps (position cfg w).pe
    cfg.a 1 (lengthArg cfg.encoding w) cfg.dmax i (prev.live.caches j) (vector xs)

/-- Match the actual next cursors, including the sign and every padding
bit. The proof uses the same framed jobs for all heads of the layer. -/
theorem agrees (slot : Store cfg j p ↪ K) (valid : cfg.Valid) (pre : prefixRun cfg w i = some prev)
    {z : List Bool} {s tick : ℕ} {t : RationalWord} {v : Fin (net j).headCount → RationalWord}
    (plan : PEJ5NativePlanHeader.Result cfg j w H i z s tick t v)
    (xs : Fin d → RationalWord) (px : ∀ r, 0 < value (xs r).denominator)
    {ref : PEJ5KVOnline.State net i} (reference : Schedule145.reference cfg w i = some ref)
    (m : Ports (Pool net K) → List Symbol)
    (f : ∀ g, FramedInput i ((net j).heads g).qkDim ((net j).heads g).valueDim)
    (a : Packets (net j))
    (out : ∀ g, channel cfg j g p slot (vector xs) prev ref s t v (fun i => (xs i).getValue)
      (windowLength w H) (peak cfg.encoding w cfg.a H) m (f g) (a g)) :
    ∃ result, call cfg j w prev xs = some result ∧
      result.hidden = emitHidden (valueAt cfg j s t xs a) ∧
      ∀ g, result.caches g = (f g).cacheEnd ∧ (result.heads g).readout = (a g).readout := by
  obtain ⟨_,ref',found,_,hr,atRef,_⟩ := Schedule145.prefix_spec cfg w valid i
  cases Option.some.inj (pre.symm.trans found)
  cases Option.some.inj (reference.symm.trans hr)
  have hidden : HiddenAt (vector xs) (fun i => (xs i).getValue) := ⟨xs,[],[],rfl,px,fun _ => rfl⟩
  obtain ⟨result,ok,_,_⟩ := runLayer_framed net (radii cfg w i) j (cfg.bias j) cfg.eps
    (position cfg w).pe cfg.a 1 (lengthArg cfg.encoding w) cfg.dmax
    (prev.live.caches j) (ref.cache j) (ref.birth j) (vector xs) _ hidden (atRef.2 j)
  obtain ⟨_,_,_,_,params,_,_,_,bounds,_⟩ := plan
  have exactHead (g) : result.caches g = (f g).cacheEnd ∧ (result.heads g).readout = (a g).readout := by
    have job := PEJ5BirthCacheWidth.layer_job net (radii cfg w i) j (cfg.bias j) cfg.eps
      (position cfg w).pe cfg.a 1 (lengthArg cfg.encoding w) cfg.dmax i (prev.live.caches j)
      xs px result ok g
    dsimp only at job
    rw [← params,← (bounds g).2.1] at job
    obtain ⟨ys,tail,o,words,py,foundHead,cache,read⟩ := (out g).2.2.2.2.1
    cases unique_input xs ys px py tail words
    cases Option.some.inj (job.symm.trans foundHead)
    exact ⟨cache,read⟩
  refine ⟨result,ok,?_,exactHead⟩
  have reads : (fun g => (result.heads g).readout) = fun g => (a g).readout :=
    funext (fun g => (exactHead g).2)
  unfold runLayer vector at ok
  rw [readHidden_framed xs px [] [Cell.endRows]] at ok
  simp only [bind,Option.bind_some] at ok
  obtain ⟨jobs,_,answer⟩ := Option.bind_eq_some_iff.mp ok
  unfold valueAt
  rw [← reads,params,← Option.some.inj answer]

end
end Panel

namespace Panel
open Heads Return PEJ4NativeRoot PEJ5FramedRowAndCache
open PEJ5NativeLayerTail.Incoming (Packet Packets)
open PEJ5NativeLayerTail.Link (Layer)
open PEJ5NativeLayerTail (overlay overlay_self)
open PEJ5StoredRowReturn (OnStacks frameWidth saved Block)
open PEJ5NativePlanHeader (rowQ)
open LayerOutputResidual (Fits)
open StoredFrames (wire storage)
open scoped PEJ3Installed PEJ3Installed.Multiply PEJ3Installed.Update
open scoped PEJ3Installed.Horner PEJ3Installed.Scan PEJ3Installed.Head
open scoped PEJ3Installed.Build PEJ3Installed.Shift PEJ3Installed.Front
open PEJ3CacheRoundCodes (wordCells RationalWord)
open PEJ3BitSubtract (value)
open PEJ3FramedHeadBitTime (FramedInput)
open PEJ3ScoreTape (Cursor Cell)
open PEJ3AffineToBirthCache (readHidden_framed)
open I4 I10 J3 J4 J5

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d} (cfg : Recognizer net)
    (j : Fin D) (p : Heads.Group (net j)) {K : Type}

abbrev Stage := Layer (net j) (cfg.bias j) cfg.eps (decide (j.val+1=D))

variable (layer : Stage cfg j)

def allowance (A : ℕ) :=
  max (PEJ5LayerParameterWidth.coefficient cfg) (max A (Heads.visible (net := net) j p))

def exitWidth (A : ℕ) :=
  PEJ5NativeLayerTail.Width.wholeWidth (net j) (allowance cfg j p A)

def bill (A : ℕ) := Heads.total cfg j p +
  layer.rightFactor (Heads.raw (net := net) j p) (allowance cfg j p A)

def emitCode {Y : Type} [DecidableEq K] (room : Room cfg j p layer ↪ K)
    (tailAt : Fin layer.rightProgram.span ↪ Y) (leave : Y) (V : Type) :
    Fin layer.rightProgram.span → Op net (Extra net K)
    (Block d ⊕ Y) (Return.Reg cfg.threshold (V × PEJ3Installed.Register)) :=
  PEJ5NativeLayerTail.Native.instructions
    ((next cfg j p layer room).trans (Restore.privateSlots net K)) layer.rightProgram
    (tailAt.trans (Restore.jumpBody Y d)) (Boarding.labels D d Y leave)

/-- One layer on the common host. The hidden frame, scheduler words,
budget seed, and live cache halves are the only data inputs. -/
theorem layer_run (ok : layer.projection.Accepts) (A : ℕ) :
    ∃ programs : Heads.Group (net j),
    ∀ {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
      (body : BodyCode cfg K Y (V × PEJ3Installed.Register))
      (room : Room cfg j programs layer ↪ K) (labels : TableLabel cfg j programs ↪ Y)
      (tailAt : Fin layer.rightProgram.span ↪ Y) (leave : Y),
    let box := bank cfg j programs layer room
    (∀ a, body.code (labels a) = Heads.instructions cfg j programs box
      (tailAt ⟨0,layer.rightProgram.span_pos⟩) labels V a) →
    (∀ a, body.code (tailAt a) = emitCode cfg j programs layer room tailAt leave V a) →
    body.init.2 = (none,none) →
    cfg.Valid → 1 ≤ cfg.a → 0 < cfg.eps → d ≤ cfg.dmax →
    ∀ (w : List Bool) (H i : ℕ) (prev : Prefix net i),
    let J := windowLength w H
    let Q := peak cfg.encoding w cfg.a H
    prefixRun cfg w i = some prev → i < J →
    ∀ (m : Ports (Pool net K) → List Symbol),
    m (.inr (Bank.scheduler 5)) = (PEJ3WeightEncode.encode (rowQ cfg w i)).map some →
    m (.inr (Bank.scheduler 6)) = (PEJ3WeightEncode.encode i).map some →
    m (Bank.operands 1) = (ScaleReady.budget (rowQ cfg w i) (divisors cfg (firstPlan cfg)).1
      (divisors cfg (firstPlan cfg)).2).denominator.map some →
    ∀ (xs : Fin d → RationalWord), (∀ l, 0 < value (xs l).denominator) →
    frameWidth (vector xs) ≤ A * bits J Q → (∀ l, Fits (xs l) (A * bits J Q)) →
    m (scratch net K (box (.inl ()))) = storage xs →
    (∀ g, OnStacks m (left net K ⟨j,g⟩) (.inr (Bank.cache ⟨j,g⟩)) (prev.live.caches j g)) →
    (∀ r, m (scratch net K (box (.inr r))) = []) →
    (∀ l, m (scratch net K (room (.inr l))) = []) →
    let U := exitWidth cfg j programs A
    ∃ (result : LayerResult (net j)) (y : Fin d → ℚ)
      (ticks : ℕ) (out : Ports (Pool net K) → List Symbol),
      call cfg j w prev xs = some result ∧ result.hidden = emitHidden y ∧
      ticks ≤ bill cfg j programs layer A * localWork J Q ∧
      Runs (deployed cfg (install cfg body)).step
        (Header.resume cfg body (Heads.first cfg j programs labels) prev m)
        (Header.resume cfg body leave prev out) ticks ∧
      out (scratch net K (room (.inr layer.output))) = wire result.hidden.input.right ∧
      frameWidth result.hidden.input ≤ d*(2*U+4)*bits J Q ∧
      (∀ l, Fits (fractionOf (y l)) (U*bits J Q)) ∧
      (∀ g, OnStacks out (left net K ⟨j,g⟩) (.inr (Bank.cache ⟨j,g⟩)) (result.caches g) ∧
        ExtendsCache (prev.live.caches j g) (result.caches g)) ∧
      ∀ r, (∀ a, scratch net K (room a) ≠ r) →
        (∀ g, r ≠ left net K ⟨j,g⟩) → (∀ g, r ≠ .inr (Bank.cache ⟨j,g⟩)) → out r = m r := by
  obtain ⟨programs,go⟩ := planned_group cfg j A
  refine ⟨programs,?_⟩
  intro K Y V dk fk fy fv body room labels tailAt leave box put emit blank valid ha he hd
    w H i prev J Q pre hi m prec idx seed xs px wx fit source old empty free U
  let x := fun r => (xs r).getValue
  have hidden : HiddenAt (vector xs) x := ⟨xs,[],[],rfl,px,fun _ => rfl⟩
  obtain ⟨z,s,tick,t,v,ref,frames,packets,n,b,plan,pins,live,reference,allHeads,paid,segment,side⟩ :=
    go body box labels (tailAt ⟨0,layer.rightProgram.span_pos⟩) put blank valid ha he hd
      w H i prev pre hi m prec idx seed (vector xs) x hidden wx source old empty
  obtain ⟨result,job,eq,cache⟩ :=
    agrees cfg j programs w H prev box valid pre plan xs px reference b frames packets allHeads
  let y := valueAt cfg j s t xs packets
  let port := (next cfg j programs layer room).trans (Restore.privateSlots net K)
  let bus := PEJ5NativeLayerTail.Native.ports (net := net) (I := Lanes) port
  have free' (l) : b (scratch net K (room (.inr l))) = [] := by
    refine (side _ ?_ ?_ ?_).trans (free l)
    · intro a e
      have hit := room.injective ((Boarding.privatePorts net K).injective e)
      cases hit
    · intro g e; have hit := Bank.work.injective e; cases hit
    · intro g e; cases e
  have front : b ∘ bus = layer.scoredInput s t xs packets [] [] := by
    exact funext (input cfg j programs layer room xs packets b pins live
      (fun g => (allHeads g).2.2.2.2.2.2.2.2) free')
  let B := allowance cfg j programs A
  have headBound : Heads.visible (net := net) j programs ≤ B :=
    (le_max_right _ _).trans (le_max_right _ _)
  have dataBound : A ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨pt,ht,params,weights,ho,hb,_⟩ :=
    PEJ5LayerParameterWidth.of_result_factor plan
      (show PEJ5LayerParameterWidth.coefficient cfg ≤ B from le_max_left _ _)
  have ws (g) : (packets g).Size (Heads.raw (net := net) j programs * (J+bits J Q^2)) (B*bits J Q) :=
    (allHeads g).2.2.2.2.2.2.1.mono le_rfl (Nat.mul_le_mul_right _ headBound)
  have fits (r) : Fits (xs r) (B*bits J Q) :=
    ⟨(fit r).1.trans (Nat.mul_le_mul_right _ dataBound),(fit r).2.trans (Nat.mul_le_mul_right _ dataBound)⟩
  let pr := install cfg body
  obtain ⟨n',bill',tail,_,output,rest,_,width,_,good,_⟩ :=
    layer.right_runs ok cfg Row.entry (resumeAt cfg pr) pr.init pr.test
      (positionProgram cfg) (rowProgram cfg pr)
      port (tailAt.trans (Restore.jumpBody Y d)) (Boarding.labels D d Y leave)
      emit b (saved cfg.threshold body.init prev.accepted)
      packets [] [] ws he pt ht px params weights fits ho hb (Nat.zero_lt_of_lt hi)
      (le_refl (B * bits J Q)) (le_refl (Heads.raw (net := net) j programs * (J+bits J Q^2)))
  let final := overlay bus b (layer.returnTo s t y (PEJ5NativeLayerTail.Incoming.tails (net j)
    (PEJ5NativeLayerTail.Incoming.tagged (net j) packets)) [] [])
  have ret : Runs (deployed cfg pr).step
      (Header.resume cfg body (tailAt ⟨0,layer.rightProgram.span_pos⟩) prev b)
      (Header.resume cfg body leave prev final) n' := by
    rw [← front] at tail
    unfold PEJ5NativeLayerTail.Cmd.atPC at tail
    rw [overlay_self] at tail
    exact tail
  have kept r (off : ∀ a, scratch net K (room a) ≠ r) : final r = b r :=
    rest r (fun l => off (patch (socket (net := net) j layer) (Panel.source cfg j programs) l))
  have dst : next cfg j programs layer room layer.output = room (.inr layer.output) := by
    change room (patch (socket (net := net) j layer) (Panel.source cfg j programs) layer.output) = _
    rw [patch_miss]
    rintro (u|g|bit) h <;> cases h
  refine ⟨result,y,n+n',final,job,eq,?_,thenRun (deployed cfg pr).step segment ret,?_,?_,good,?_,?_⟩
  · rw [bill,add_mul]; exact Nat.add_le_add paid bill'
  · rw [eq,← dst]; exact output
  · rw [eq]; exact width
  · intro g
    rw [(cache g).1]
    obtain ⟨_,_,_,ext,_,_,_,saved',_⟩ := allHeads g
    exact ⟨⟨(kept _ (by intro l e; have hit := Bank.work.injective e; cases hit)).trans saved'.1,
      (kept _ (by intro l e; cases e)).trans saved'.2⟩,ext⟩
  · intro r off l r'
    exact (kept r off).trans (side r (fun a => off (.inl a)) l r')
end
end Panel

namespace Tower
open Panel
open Heads Return PEJ4NativeRoot PEJ5FramedRowAndCache
open PEJ5NativeLayerTail.Incoming (Packet Packets)
open PEJ5NativeLayerTail.Link (Layer)
open PEJ5NativeLayerTail (overlay overlay_self)
open PEJ5StoredRowReturn (OnStacks frameWidth saved Block)
open PEJ5NativePlanHeader (rowQ)
open LayerOutputResidual (Fits)
open StoredFrames (wire storage)
open scoped PEJ3Installed PEJ3Installed.Multiply PEJ3Installed.Update
open scoped PEJ3Installed.Horner PEJ3Installed.Scan PEJ3Installed.Head
open scoped PEJ3Installed.Build PEJ3Installed.Shift PEJ3Installed.Front
open PEJ3CacheRoundCodes (wordCells RationalWord)
open PEJ3BitSubtract (value)
open PEJ3FramedHeadBitTime (FramedInput)
open PEJ3ScoreTape (Cursor Cell)
open PEJ3AffineToBirthCache (readHidden_framed)
open I4 I10 J3 J4 J5

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d} (cfg : Recognizer net)
    (j : Fin D) {K Y V : Type}
open PEJ5BirthCacheWidth (InputFrame inputCoeff sourceCoeff windowBits windowBits_pos)
open PEJ5StoredRowReturn (frameWidth_eq)
open PEJ5FramedRowAndCache (runPrefix runRow RowTapes)

/-- A uniform input bound is available independently of the width
chosen by the previous compiled layer. -/
def width := d*(2*inputCoeff cfg+4) + inputCoeff cfg

theorem fitsUp {x : RationalWord} {a b : ℕ} (h : Fits x a) (le : a ≤ b) : Fits x b :=
  ⟨h.1.trans le,h.2.trans le⟩

theorem fit {c : Cursor} {B : ℕ} (one : 1 ≤ B)
    (inFrame : InputFrame d (inputCoeff cfg*B) c) :
    frameWidth c ≤ width cfg * B ∧ c.right.length = frameWidth c + 1 ∧
    ∃ xs : Fin d → RationalWord, c = vector xs ∧ (∀ i, 0 < value (xs i).denominator) ∧
      ∀ i, Fits (xs i) (width cfg * B) := by
  obtain ⟨xs,eq,pos,h⟩ := inFrame
  subst c
  refine ⟨?_,?_,xs,rfl,pos,fun i => fitsUp (h i)
    (Nat.mul_le_mul_right _ (Nat.le_add_left ..))⟩
  · rw [frameWidth_eq xs [] []]
    refine (PEJ5NativeLayerTail.Width.wordCells_length_le _ h).trans ?_
    unfold width
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
    rw [Nat.mul_assoc d,add_mul,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ one) _)
  · rw [frameWidth_eq xs [] []]
    simp

abbrev Stages := ∀ l, Stage cfg l
abbrev Groups (net : Fin D → I4.LayerWeights d) := ∀ l, Heads.Group (net l)

variable (layers : Stages cfg) (p : Groups net)

abbrev Key := Fin (D+1) ⊕ Σ l, Room cfg l (p l) (layers l)

abbrev Label := Σ l, TableLabel cfg l (p l) ⊕ Fin (layers l).rightProgram.span

variable (slot : Key cfg layers p ↪ K) (labels : Label cfg layers p ↪ Y) (ret : Y)

def hidden (j : Fin D) : Room cfg j (p j) (layers j) := .inl (.inl ())
def output (j : Fin D) : Room cfg j (p j) (layers j) := .inr (layers j).output

def link : Fin 2 ↪ Room cfg j (p j) (layers j) :=
  ⟨![hidden cfg layers p j,output cfg layers p j],by
    intro a b e; fin_cases a <;> fin_cases b <;> first | rfl | cases e⟩

def pair (j : Fin D) : Fin 2 ↪ Fin (D+1) :=
  ⟨![j.castSucc,j.succ],by
    intro a b e
    have ne : j.castSucc ≠ j.succ := by intro eq; have := congrArg Fin.val eq; simp at this
    fin_cases a <;> fin_cases b <;> first | rfl | exact (ne e).elim | exact (ne e.symm).elim⟩

def inject : (Fin (D+1) ⊕ Room cfg j (p j) (layers j)) ↪ Key cfg layers p where
  toFun
    | .inl k => .inl k
    | .inr l => .inr ⟨j,l⟩
  inj' := by rintro (a|b) (c|d) e <;> cases e <;> rfl

def room := ((patch (link cfg j layers p) (pair j)).trans (inject cfg j layers p)).trans slot

theorem enter : room cfg j layers p slot (.inl (.inl ())) = slot (.inl j.castSucc) := by
  change slot (inject cfg j layers p
    (patch (link cfg j layers p) (pair j) (link cfg j layers p 0))) = _
  rw [patch_hit]
  rfl

theorem leave : room cfg j layers p slot (.inr (layers j).output) = slot (.inl j.succ) := by
  change slot (inject cfg j layers p
    (patch (link cfg j layers p) (pair j) (link cfg j layers p 1))) = _
  rw [patch_hit]
  rfl

theorem address (l : Room cfg j (p j) (layers j)) :
    room cfg j layers p slot l = slot (.inl j.castSucc) ∨
    room cfg j layers p slot l = slot (.inl j.succ) ∨
    room cfg j layers p slot l = slot (.inr ⟨j,l⟩) := by
  by_cases ex : ∃ i, link cfg j layers p i = l
  · obtain ⟨i,rfl⟩ := ex
    fin_cases i
    · exact .inl (enter cfg j layers p slot)
    · exact .inr (.inl (leave cfg j layers p slot))
  · right; right
    change slot (inject cfg j layers p (patch (link cfg j layers p) (pair j) l)) = _
    rw [patch_miss _ _ _ (fun i e => ex ⟨i,e⟩)]
    rfl

def startTags : TableLabel cfg j (p j) ↪ Y :=
  ⟨fun a => labels ⟨j,.inl a⟩,by intro a b e; cases labels.injective e; rfl⟩

def endTags : Fin (layers j).rightProgram.span ↪ Y :=
  ⟨fun a => labels ⟨j,.inr a⟩,by intro a b e; cases labels.injective e; rfl⟩

def mark (t : ℕ) : Y :=
  if h : t < D then Heads.first cfg ⟨t,h⟩ (p ⟨t,h⟩)
    (startTags cfg ⟨t,h⟩ layers p labels) else ret

def code [DecidableEq K] (V : Type) (l : Label cfg layers p) :
    Op net (Extra net K) (Block d ⊕ Y) (Return.Reg cfg.threshold (V × PEJ3Installed.Register)) :=
  let r := room cfg l.1 layers p slot
  let a := startTags cfg l.1 layers p labels
  let b := endTags cfg l.1 layers p labels
  Sum.elim (Heads.instructions cfg l.1 (p l.1) (bank cfg l.1 (p l.1) (layers l.1) r)
    (b ⟨0,(layers l.1).rightProgram.span_pos⟩) a V)
    (emitCode cfg l.1 (p l.1) (layers l.1) r b (mark cfg layers p labels ret (l.1.val+1)) V) l.2

def rate := ∑ g, bill cfg g (p g) (layers g) (width cfg)

local notation "PN" => Ports (Pool net K)
local notation "injectAt" => slot.trans (Boarding.privatePorts net K)
local notation "location" => room cfg j layers p slot

def safe (r : PN) : Prop :=
  (∀ a, scratch net K (location a) ≠ r) ∧
  (∀ g, r ≠ left net K ⟨j,g⟩) ∧ (∀ g, r ≠ .inr (Bank.cache ⟨j,g⟩))

theorem cache_safe (l : Fin D) (ne : l ≠ j) (g : Fin (net l).headCount) :
    safe cfg j layers p slot (left net K ⟨l,g⟩) ∧
    safe cfg j layers p slot (.inr (Bank.cache ⟨l,g⟩)) := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro a e; have n := Bank.work.injective e; cases n
  · intro h e
    exact ne (congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Bank.work.injective e)))))
  · intro h e; cases e
  · intro a e; cases e
  · intro h e; cases e
  · intro h e; exact ne (congrArg Sigma.fst (Bank.cache.injective (Sum.inr.inj e)))

theorem vacant (l : Fin D) (lt : j.val < l.val)
    (a : Room cfg l (p l) (layers l)) (ne : a ≠ .inl (.inl ())) :
    safe cfg j layers p slot (scratch net K (room cfg l layers p slot a)) := by
  refine ⟨?_,?_,?_⟩
  · intro b e
    have eq := (Boarding.privatePorts net K).injective e
    rcases address cfg l layers p slot a with ea|ea|ea
    · exact ne ((room cfg l layers p slot).injective (ea.trans (enter cfg l layers p slot).symm))
    · rw [ea] at eq
      rcases address cfg j layers p slot b with eb|eb|eb <;>
        rw [eb] at eq <;> have v := slot.injective eq
      · have := congrArg Fin.val (Sum.inl.inj v); simp at this; omega
      · have := congrArg Fin.val (Sum.inl.inj v); simp at this; omega
      · cases v
    · rw [ea] at eq
      rcases address cfg j layers p slot b with eb|eb|eb <;>
        rw [eb] at eq <;> have v := slot.injective eq
      · cases v
      · cases v
      · exact (ne_of_lt lt) (congrArg (fun r => r.fst.val) (Sum.inr.inj v))
  · intro g e; have n := Bank.work.injective e; cases n
  · intro g e; cases e

def held (t : ℕ) (m b : PN → List Symbol) : Prop :=
  ∀ r, (∀ k : Fin D, k.val < t → safe cfg k layers p slot r) → b r = m r

def relay (t : Fin (D+1)) : PN := injectAt (.inl t)

variable (w : List Bool) {i : ℕ} (prev : PEJ5WindowMachineTime.Prefix net i) (src : Cursor)

def partialRow := PEJ5FramedRowAndCache.runPrefix net (radii cfg w i) cfg.bias cfg.eps (position cfg w).pe
  cfg.a 1 (lengthArg cfg.encoding w) cfg.dmax i prev.live.caches src

theorem frame (valid : cfg.Valid) (ha : 1 ≤ cfg.a) (he : 0 < cfg.eps) (hd : d ≤ cfg.dmax)
    (H : ℕ) (hi : i < windowLength w H)
    (start : InputFrame d (inputCoeff cfg * windowBits cfg w H) src)
    (t : ℕ) (ht : t ≤ D) {u : PEJ5FramedRowAndCache.Prefix net t ht}
    (got : partialRow cfg w prev src t ht = some u) :
    InputFrame d (inputCoeff cfg * windowBits cfg w H) u.hidden := by
  by_cases zero : t = 0
  · subst t
    rw [partialRow,PEJ5FramedRowAndCache.runPrefix] at got
    cases Option.some.inj got
    exact start
  obtain ⟨xs,eq,den,fit⟩ := PEJ5BirthCacheWidth.layer_source_width cfg valid ha he hd w H i hi
    prev.live.caches src t ht u got (Nat.pos_of_ne_zero zero)
  have le : sourceCoeff cfg ≤ inputCoeff cfg := by unfold inputCoeff; omega
  exact ⟨xs,eq,den,fun r => fitsUp (fit r) (Nat.mul_le_mul_right _ le)⟩

/-- One fixed family, one real stack between neighboring layers.
There is no previous-layer size parameter in the choice of the next program. -/
theorem run_all :
    ∃ (ls : Stages cfg) (programs : Groups net),
    ∀ {K Y V : Type} [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
      (body : BodyCode cfg K Y (V × PEJ3Installed.Register))
      (box : Key cfg ls programs ↪ K) (pc : Label cfg ls programs ↪ Y) (leaveAt : Y),
    (∀ a, body.code (pc a) = code cfg ls programs box pc leaveAt V a) →
    body.init.2 = (none,none) →
    cfg.Valid → 1 ≤ cfg.a → 0 < cfg.eps → d ≤ cfg.dmax →
    ∀ (w : List Bool) (H i : ℕ) (prev : PEJ5WindowMachineTime.Prefix net i),
    let J := windowLength w H
    let Q := peak cfg.encoding w cfg.a H
    prefixRun cfg w i = some prev → i < J →
    ∀ (m : Ports (Pool net K) → List Symbol),
    m (.inr (Bank.scheduler 5)) = (PEJ3WeightEncode.encode (rowQ cfg w i)).map some →
    m (.inr (Bank.scheduler 6)) = (PEJ3WeightEncode.encode i).map some →
    m (Bank.operands 1) = (ScaleReady.budget (rowQ cfg w i) (divisors cfg (firstPlan cfg)).1
      (divisors cfg (firstPlan cfg)).2).denominator.map some →
    ∀ (src : Cursor) (result : PEJ5FramedRowAndCache.Prefix net D le_rfl),
    partialRow cfg w prev src D le_rfl = some result →
    InputFrame d (inputCoeff cfg * bits J Q) src →
    m (relay cfg ls programs box 0) = wire src.right →
    (∀ l g, OnStacks m (left net K ⟨l,g⟩) (.inr (Bank.cache ⟨l,g⟩)) (prev.live.caches l g)) →
    (∀ a, a ≠ .inl 0 → m (scratch net K (box a)) = []) →
    ∃ (n : ℕ) (out : Ports (Pool net K) → List Symbol),
      Runs (deployed cfg (install cfg body)).step
        (Header.resume cfg body (mark cfg ls programs pc leaveAt 0) prev m)
        (Header.resume cfg body leaveAt prev out) n ∧
      n ≤ D * rate cfg ls programs * localWork J Q ∧
      out (relay cfg ls programs box (Fin.last D)) = wire result.hidden.right ∧
      frameWidth result.hidden ≤ width cfg * bits J Q ∧
      result.hidden.right.length = frameWidth result.hidden + 1 ∧
      (∀ l g, OnStacks out (left net K ⟨l,g⟩) (.inr (Bank.cache ⟨l,g⟩)) (result.caches l g)) ∧
      ∀ r, (∀ a, scratch net K (box a) ≠ r) →
        (∀ l g, r ≠ left net K ⟨l,g⟩) → (∀ l g, r ≠ .inr (Bank.cache ⟨l,g⟩)) → out r = m r := by
  classical
  choose ls accepted using (fun l : Fin D =>
    Restore.layer_program (net l) (cfg.bias l) cfg.eps (decide (l.val+1=D)))
  choose programs execute using (fun l : Fin D =>
    layer_run cfg l (ls l) (accepted l) (width cfg))
  refine ⟨ls,programs,?_⟩
  intro K Y V dk fk fy fv body box pc leaveAt put blank valid ha he hd
    w H i prev J Q pre hi m prec idx seed src result full start source old empty
  let entry := mark cfg ls programs pc leaveAt
  let line := relay cfg ls programs box
  let M := deployed cfg (install cfg body)
  have loop (t : ℕ) (ht : t ≤ D) (u : PEJ5FramedRowAndCache.Prefix net t ht)
      (ok : partialRow cfg w prev src t ht = some u) :
      ∃ n b, Runs M.step (Header.resume cfg body (entry 0) prev m)
        (Header.resume cfg body (entry t) prev b) n ∧
        n ≤ t * rate cfg ls programs * localWork J Q ∧
        b (line ⟨t,Nat.lt_succ_of_le ht⟩) = wire u.hidden.right ∧
        held cfg ls programs box t m b ∧
        ∀ l : Fin t, ∀ g, OnStacks b (left net K ⟨l.castLE ht,g⟩)
          (.inr (Bank.cache ⟨l.castLE ht,g⟩)) (u.caches l g) := by
    induction t with
    | zero =>
      rw [partialRow,PEJ5FramedRowAndCache.runPrefix] at ok
      cases Option.some.inj ok
      exact ⟨0,m,rfl,Nat.zero_le _,source,fun _ _ => rfl,fun l => Fin.elim0 l⟩
    | succ t ih =>
      rw [partialRow,PEJ5FramedRowAndCache.runPrefix] at ok
      obtain ⟨before,prior,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨after,job,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases Option.some.inj ok
      let l := (Fin.last t).castLE ht
      let patch₀ := room cfg l ls programs box
      obtain ⟨n,b,run,paid,stored,same,done⟩ := ih (Nat.le_of_succ_le ht) before prior
      obtain ⟨size,_,xs,eq,den,fit₀⟩ := fit cfg (windowBits_pos cfg w H)
        (frame cfg w prev src valid ha he hd H hi start t (Nat.le_of_succ_le ht) prior)
      rw [eq] at job stored size
      have keep (k : Fin D) (hk : k.val < t) (g) :=
        cache_safe cfg k ls programs box l (by intro e; have := congrArg Fin.val e; change t = _ at this; omega) g
      have caches (g) : OnStacks b (left net K ⟨l,g⟩) (.inr (Bank.cache ⟨l,g⟩))
          (prev.live.caches l g) :=
        ⟨(same _ (fun k hk => (keep k hk g).1)).trans (old l g).1,
         (same _ (fun k hk => (keep k hk g).2)).trans (old l g).2⟩
      have unused (a) (ne : a ≠ .inl (.inl ())) : b (scratch net K (patch₀ a)) = [] := by
        rw [same _ (fun k hk => vacant cfg k ls programs box l hk a ne)]
        rcases address cfg l ls programs box a with ea|ea|ea
        · exact (ne (patch₀.injective (ea.trans (enter cfg l ls programs box).symm))).elim
        · change m (scratch net K (room cfg l ls programs box a)) = _
          rw [ea]
          exact empty _ (by intro e; have := congrArg Fin.val (Sum.inl.inj e); simp at this)
        · change m (scratch net K (room cfg l ls programs box a)) = _
          rw [ea]; exact empty _ (by intro e; cases e)
      have hold5 : b (.inr (Bank.scheduler 5)) = _ := (same _ (fun _ _ =>
        ⟨(by intros a e; cases e),(by intros g e; cases e),(by intros g e; cases e)⟩)).trans prec
      have hold6 : b (.inr (Bank.scheduler 6)) = _ := (same _ (fun _ _ =>
        ⟨(by intros a e; cases e),(by intros g e; cases e),(by intros g e; cases e)⟩)).trans idx
      have hold1 : b (Bank.operands 1) = _ := (same _ (fun _ _ =>
        ⟨(by intros a e; cases e),(by intros g e; cases e),(by intros g e; cases e)⟩)).trans seed
      have inPort : b (scratch net K (patch₀ (.inl (.inl ())))) = storage xs := by
        rw [show patch₀ (.inl (.inl ())) = _ from enter cfg l ls programs box]
        exact stored
      obtain ⟨r,y,moves,c,got,_,cost,segment,write,_,_,allCaches,off⟩ :=
        execute l body patch₀ (startTags cfg l ls programs pc) (endTags cfg l ls programs pc)
          (entry (t+1)) (fun a => put ⟨l,.inl a⟩) (fun a => put ⟨l,.inr a⟩)
          blank valid ha he hd w H i prev pre hi b hold5 hold6 hold1 xs den size fit₀ inPort
          caches (fun a => unused (.inl (.inr a)) (by intro e; cases e))
          (fun a => unused (.inr a) (by intro e; cases e))
      cases Option.some.inj (job.symm.trans got)
      have here : entry t = Heads.first cfg l (programs l) (startTags cfg l ls programs pc) := by
        unfold entry mark
        exact dif_pos (show t < D from ht)
      rw [← here] at segment
      have stay (r) (h : safe cfg l ls programs box r) : c r = b r := off _ h.1 h.2.1 h.2.2
      refine ⟨n+moves,c,thenRun M.step run segment,?_,?_,?_,?_⟩
      · have le : bill cfg l (programs l) (ls l) (width cfg) ≤ rate cfg ls programs :=
          Finset.single_le_sum (f := fun j => bill cfg j (programs j) (ls j) (width cfg))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
        rw [Nat.succ_mul,add_mul]
        exact Nat.add_le_add paid (cost.trans (Nat.mul_le_mul_right _ le))
      · rw [show patch₀ (.inr (ls l).output) = _ from leave cfg l ls programs box] at write
        exact write
      · intro r h
        exact (stay r (h l (Nat.lt_succ_self _))).trans (same r (fun k low => h k (Nat.lt_succ_of_lt low)))
      · intro k
        refine Fin.lastCases ?_ (fun q => ?_) k
        · intro g
          simp only [Fin.snoc_last]
          exact (allCaches g).1
        · intro g
          simp only [Fin.snoc_castSucc]
          have distinct : q.castSucc.castLE ht ≠ l := by
            intro e
            have eq' := congrArg Fin.val e
            exact (ne_of_lt q.isLt) eq'
          obtain ⟨hl,hr⟩ := cache_safe cfg l ls programs box _ distinct g
          exact ⟨(stay _ hl).trans (done q g).1,(stay _ hr).trans (done q g).2⟩
  obtain ⟨n,b,run,cost,stored,same,caches⟩ := loop D le_rfl result full
  obtain ⟨hw,len,_⟩ := fit cfg (windowBits_pos cfg w H)
    (frame cfg w prev src valid ha he hd H hi start D le_rfl full)
  have fin : entry D = leaveAt := dif_neg (lt_irrefl _)
  rw [fin] at run
  refine ⟨n,b,run,cost,stored,hw,len,caches,?_⟩
  intro r off l r'
  apply same
  intro k _
  refine ⟨?_,l k,r' k⟩
  intro a e
  rcases address cfg k ls programs box a with ea|ea|ea <;> rw [ea] at e <;> exact off _ e

end
end Tower

namespace Unload
open Return
open PEJ5NativeLayerTail (Cmd Exec Mem overlay overlay_self overlay_at overlay_away)
open PEJ5NativeLayerTail.Static (erase erase_exec)
open PEJ5NativeLayerTail.Link
open PEJ5StoredRowReturn (rowBank frameWidth saved Block field scans)
open PEJ3ScoreTape (Cursor)
open StoredFrames (wire)
noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq
set_option maxRecDepth 15000
set_option maxHeartbeats 5600000

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d} {K Y V : Type}
    [DecidableEq K] [Fintype K] [Fintype Y] [Fintype V]
    (cfg : Recognizer net) (body : BodyCode cfg K Y V)
    (w : List Bool) (H : ℕ) {i : ℕ} (x : Prefix net i)

local notation "poolᵢ" => Pool net K
local notation "pinsᵢ" => Ports poolᵢ
local notation "uᵢ" => fields net K
local notation "seedᵢ" => (Bank.operands 1 : pinsᵢ)
local notation "Jᵢ" => windowLength w H
local notation "Qᵢ" => peak cfg.encoding w cfg.a H
local notation "meter" => localWork Jᵢ Qᵢ
local notation "Mᵢ" => deployed cfg (install cfg body)

variable (net : Fin D → I4.LayerWeights d) in
def connect (k : K) : Relay.Wire ↪ Ports (Pool net K) where
  toFun
    | .src => scratch net K k
    | .tmp => fields net K 1
    | .dst => fields net K 0
  inj' := by intro i j h; cases i <;> cases j <;> first | rfl | cases h

variable (net : Fin D → I4.LayerWeights d) in
def transfer (k : K) : Cmd (Ports (Pool net K)) :=
  .seq (erase (Bank.operands 1)) (.seq (erase (fields net K 0)) (Relay.code.rename (connect net k)))

variable (k : K) (pc : Fin (transfer net k).span ↪ Y) (sweepAt : Fin (Restore.clean K).span ↪ Y)

def code (V : Type) (a : Fin (transfer net k).span) :
    Op net (Extra net K) (Block d ⊕ Y) (Reg cfg.threshold V) :=
  Cmd.block (Function.Embedding.refl _) (transfer net k)
    (fun l => Boarding.labels D d Y (pc l)) (Restore.cleanupPC d D sweepAt) a

def fee (width : ℕ) := (2*denominatorCost cfg+3) + ((2*width+3)+(10*width+12))

def cost (width prior : ℕ) :=
  prior+fee cfg width+Restore.sweepCost cfg body (prior+fee cfg width)

theorem flush (put : ∀ j, body.code (pc j) = code cfg k pc sweepAt V j)
    (clean : ∀ j, body.code (sweepAt j) = Restore.cleanupCode cfg sweepAt V j)
    (hi : i < Jᵢ) (before m b : Mem pinsᵢ) (y : Prefix net (i+1)) (src : Cursor)
    (hidden : y.live.hidden = some src)
    (ready : PreparedAt cfg w i (masked w H i Bank.counter before) m)
    (width prior t : ℕ) (space : available cfg w H width x m)
    (arrive : Runs (Mᵢ).step (top cfg body w x m)
      (Header.resume cfg body (pc ⟨0,(transfer net k).span_pos⟩) x b) t)
    (paid : t ≤ prior * meter)
    (write : b (scratch net K k) = wire src.right)
    (bound : frameWidth src ≤ width * bits Jᵢ Qᵢ)
    (len : src.right.length = frameWidth src + 1)
    (res : resident w y (update b seedᵢ []))
    (event : b (.inr Bank.event) = m (.inr Bank.event))
    (seed : b seedᵢ = m seedᵢ)
    (old : b (uᵢ 0) = m (uᵢ 0))
    (tmp : b (uᵢ 1) = []) (tmp₂ : b (uᵢ 2) = [])
    (cmp : ∀ j, b (productsAt net K j) = [])
    (payload : ∀ j, b (.inr (Bank.scheduler j)) = m (.inr (Bank.scheduler j)))
    (counter : b (.inr Bank.counter) = m (.inr Bank.counter)) :
    ∃ out n, n ≤ cost cfg body width prior * meter ∧
      Runs (Mᵢ).step (top cfg body w x m) (last cfg body w H x out) n ∧
      returned w y src out ∧ out (.inr Bank.event) = m (.inr Bank.event) ∧
      ∀ z, out (scratch net K z) = [] := by
  let v := update b seedᵢ []
  let z := update v (uᵢ 0) []
  let p := connect net k
  let xs := wire src.right
  let out := overlay p z (Relay.finish xs)
  have start : Relay.start xs = z ∘ p := by
    funext a
    cases a with
    | src =>
      change wire src.right = z (scratch net K k)
      unfold z v
      rw [Function.update_of_ne (by intro e; cases e),Function.update_of_ne (by intro e; cases e),write]
    | tmp =>
      change [] = z (uᵢ 1)
      unfold z v
      rw [Function.update_of_ne (by intro e; cases e),Function.update_of_ne (by intro e; cases e),tmp]
    | dst => change [] = z (uᵢ 0); unfold z; rw [Function.update_self]
  have relay := (Relay.run xs).rename p z
  rw [start,overlay_self] at relay
  let n := 2*(b seedᵢ).length+1 + (2*(v (uᵢ 0)).length+1 + (10*xs.length+2))
  have exec : Exec (transfer net k) b out n :=
    Exec.seq (erase_exec b seedᵢ) (Exec.seq (erase_exec v (uᵢ 0)) relay)
  have away (r : pinsᵢ) (h : r ≠ uᵢ 0) (h₁ : r ≠ uᵢ 1)
      (h₂ : ∀ a, r ≠ scratch net K a) : out r = v r := by
    have diff : ∀ a, p a ≠ r := by
      rintro (_|_|_)
      · exact (h₂ k).symm
      · exact h₁.symm
      · exact h.symm
    unfold out z
    rw [overlay_away _ _ _ diff,Function.update_of_ne h]
  have ports (r : pinsᵢ) (h : r ≠ uᵢ 0) (h₁ : r ≠ uᵢ 1)
      (h₂ : ∀ a, r ≠ scratch net K a) (hs : r ≠ seedᵢ) : out r = b r :=
    (away r h h₁ h₂).trans (Function.update_of_ne hs _ _)
  have init := Arrival.checkpoint cfg w H x m body before out ready
    (fun j => (ports _ (by intro e; cases e) (by intro e; cases e)
      (by intros a e; cases e) (by intro e; cases e)).trans (payload j))
    ((ports _ (by intro e; cases e) (by intro e; cases e)
      (by intros a e; cases e) (by intro e; cases e)).trans counter)
  have eq : rowBank cfg (host cfg (install cfg body)) w H i out = out :=
    congrArg (fun r => r.stk) init
  have run : Runs (Mᵢ).step (Header.resume cfg body (pc ⟨0,(transfer net k).span_pos⟩) x b)
      (Restore.checkpoint cfg body w H x (Restore.cleanupPC d D sweepAt) out) n := by
    have h := Cmd.block_runs (A := poolᵢ) (Function.Embedding.refl _) (Mᵢ).m b
      (saved cfg.threshold body.init x.accepted) exec (fun a => Boarding.labels D d Y (pc a))
      (Restore.cleanupPC d D sweepAt) put
    unfold Cmd.atPC at h
    erw [Ingress.identity_overlay,Ingress.identity_overlay] at h
    unfold Restore.checkpoint
    rw [eq]
    exact h
  have price : n ≤ fee cfg width * meter := by
    have first := Arrival.seed_bound cfg w H m hi _ ready
    have second := Restore.erase_bound cfg w H x hi m width space
    have floor := work_floor w H cfg.encoding cfg.a
    have one := (Nat.zero_lt_of_lt hi).trans_le floor.1
    have ble : bits Jᵢ Qᵢ ≤ meter := (bits_le_readLimit (D := D) (Nat.zero_lt_of_lt hi)).trans
      (readLimit_le (Nat.zero_lt_of_lt hi))
    unfold n fee v
    rw [seed,Function.update_of_ne (by intro e; cases e),old,add_mul,add_mul (2*width+3)]
    refine Nat.add_le_add first (Nat.add_le_add second ?_)
    have wc : xs.length = frameWidth src+1 := by simp only [xs,wire,List.length_map,len]
    rw [wc,add_mul,Nat.mul_assoc]
    have le := bound.trans (Nat.mul_le_mul_left width ble)
    omega
  have charge : t+n ≤ (prior+fee cfg width)*meter := by
    rw [add_mul]; exact Nat.add_le_add paid price
  have both := thenRun (Mᵢ).step arrive run
  obtain ⟨j,hj,swept⟩ := Restore.sweep cfg body w H x sweepAt clean m out _ _ both space.1 charge hi
  have no (r : pinsᵢ) (h : ∀ a, r ≠ scratch net K a) : Restore.cleared out r = out r :=
    overlay_away _ _ _ (fun a => (h a).symm)
  have tmp₁ : v (uᵢ 1) = [] := (Function.update_of_ne (by intro e; cases e) _ _).trans tmp
  obtain ⟨done,tag⟩ := Restore.retained w y src v (Restore.cleared out) res hidden tmp₁
    ((Function.update_of_ne (by intro e; cases e) _ _).trans tmp₂)
    (fun a => (Function.update_of_ne (by intro e; cases e) _ _).trans (cmp a))
    ((no _ (by intros a e; cases e)).trans (overlay_at p z (Relay.finish xs) .dst))
    (by
      intro r h off
      rw [no r off]
      by_cases ht : r = uᵢ 1
      · subst r; rw [tmp₁]; exact overlay_at p z (Relay.finish xs) .tmp
      · exact away _ h ht off)
  refine ⟨_,_,?_,thenRun (Mᵢ).step both swept,done,tag.trans
    ((Function.update_of_ne (by intro e; cases e) _ _).trans event),?_⟩
  · rw [cost,add_mul]; exact Nat.add_le_add charge hj
  · intro a
    exact overlay_at (Boarding.privatePorts net K) out (fun _ => []) a
end
end Unload

namespace Load
open Return Shift
open PEJ5NativeLayerTail (Cmd Exec Mem)
open PEJ5NativeLayerTail.Static (Panel)
open PEJ5StoredRowReturn (saved Block)
open PEJ5FramedOnlineEvaluator (prepareInput PositionResult Prepared)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ3ScoreTape (Cell Cursor)
open PEJ5ShiftFrameIO (Key result offset ports)
open StoredFrames (wire storage)

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq
set_option maxRecDepth 16000
set_option maxHeartbeats 5600000
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d} {A Y V : Type}
    [DecidableEq A] [Fintype A] [Fintype Y] [Fintype V]
    (cfg : Recognizer net) (P : Panel (shifted (d := d)))
    (body : BodyCode cfg (Key P ⊕ A) Y V)
    (w : List Bool) (H : ℕ) {i : ℕ} (x : Prefix net i)

local notation "storeᵢ" => (Key P ⊕ A)
local notation "poolᵢ" => Pool net storeᵢ
local notation "pinsᵢ" => Ports poolᵢ
local notation "uᵢ" => fields net storeᵢ
local notation "Jᵢ" => windowLength w H
local notation "Qᵢ" => peak cfg.encoding w cfg.a H
local notation "meter" => localWork Jᵢ Qᵢ
local notation "Mᵢ" => deployed cfg (install cfg body)
local notation "feed" => Arrival.feedback (Fetch.channel w i)
local notation "hiddenKey" => PEJ5ShiftFrameIO.hidden P
local notation "Sᵢ" => (Bank.positions (Row.dst,true) : pinsᵢ)
local notation "rawᵢ" => (Bank.work (Sum.inl 1) : pinsᵢ)

variable (net : Fin D → I4.LayerWeights d) in
def slots (P : Panel (shifted (d := d))) (k : A) (back : Bool) :
    Key P ↪ Fin 2 ⊕ Extra net (Key P ⊕ A) where
  toFun j := if j = PEJ5ShiftFrameIO.hidden P then Arrival.lane net (Key P ⊕ A) back
    else if j = result P then .inr (.inr (.inr (.inr k))) else .inr (.inr (.inr (.inl j)))
  inj' := by
    intro x y eq
    cases back <;> dsimp only [Arrival.lane] at eq <;> split_ifs at eq <;> simp_all

variable (k : A)
local notation "enterᵢ" => scratch net storeᵢ (Sum.inr k)

def command (back : Bool) : Cmd pinsᵢ :=
  (PEJ5ShiftFrameIO.code P).rename (ports P (Row.dst,true) (slots net P k back))

abbrev Label (net : Fin D → I4.LayerWeights d) (P : Panel (shifted (d := d))) (k : A) :=
  (b : Bool) × Fin (command (net := net) P k b).span

variable (labels : Label net P k ↪ Y) (ret : Y)

def start (b : Bool) := labels ⟨b,0,(command (net := net) P k b).span_pos⟩

def code (V : Type) (a : Label net P k) : Op net (Extra net storeᵢ) (Block d ⊕ Y)
    (Return.Reg cfg.threshold V) :=
  Cmd.block (Function.Embedding.refl _) (command P k a.1)
    (fun j => Boarding.labels D d Y (labels ⟨a.1,j⟩)) (Boarding.labels D d Y ret) a.2

def cost := PEJ5ShiftFrameIO.C P * (max (Tower.width cfg) (entryScale cfg)+1)^2

theorem load_input (put : ∀ j, body.code (labels j) = code cfg P k labels ret V j)
    (go : ∀ c, body.start c = start P k labels (Arrival.feedback c))
    (valid : cfg.Valid) (hk : cfg.k0 = 1) (hi : i < Jᵢ)
    (before m : Mem pinsᵢ)
    (ready : PreparedAt cfg w i (masked w H i Bank.counter before) m)
    (sup : Supplied cfg w i x m) (space : available cfg w H (Tower.width cfg) x m)
    (p : PositionResult)
    (ev : (position cfg w).evaluate cfg.a 1 (lengthArg cfg.encoding w) i = some p)
    (prepared : Prepared)
    (input : prepareInput cfg.embedding (events w i) p.offset x.live.hidden = some prepared) :
    ∃ n b, Runs (Mᵢ).step (top cfg body w x m) (Header.resume cfg body ret x b) n ∧
      n ≤ cost cfg P * meter ∧ b enterᵢ = wire prepared.tape.input.right ∧
      b rawᵢ = [] ∧ ∀ r, r ≠ enterᵢ → r ≠ Sᵢ → r ≠ rawᵢ → r ≠ uᵢ 3 → b r = m r := by
  obtain ⟨xs,tail,z,src,empty,raw,fit,ho,hz,shape,_⟩ :=
    Arrival.operands cfg w H x m (Tower.width cfg) valid hi space sup p ev
  cases Option.some.inj (input.symm.trans hz)
  let shiftedWords := shifted (packed xs p.offset)
  let loc := slots net P k feed
  let which := feed
  let lane := (Bank.work (Arrival.lane net storeᵢ which) : pinsᵢ)
  let old := masked w H i (Bank.counter : poolᵢ) before
  let coeff := max (Tower.width cfg) (entryScale cfg)
  let B := coeff * readLimit D Jᵢ Qᵢ
  have isKey : (Bank.work (loc hiddenKey) : pinsᵢ) = lane := by rfl
  have front : m lane = storage xs ++ tail := src
  have place : m Sᵢ = storage (fun _ : Fin 1 => fractionOf p.offset) ++ old Sᵢ := by
    rw [ready.1, Ingress.live_offset cfg w i p hk ev]
  have vacant (a) (h₀ : a ≠ hiddenKey) : m (Bank.work (loc a)) = [] := by
    by_cases h : a = result P
    · subst a; exact space.1 (.inr k)
    have on : Bank.work (loc a) = scratch net storeᵢ (.inl a) := by
      unfold scratch; apply congrArg Bank.work
      change (if a = hiddenKey then Arrival.lane net storeᵢ which else
        if a = result P then Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) else
          Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) = _
      rw [if_neg h₀,if_neg h]
    rw [on]; exact space.1 _
  have readyIO (k) : m (ports P (Row.dst,true) loc k) =
      PEJ5ShiftFrameIO.start P xs (fractionOf p.offset) tail (old Sᵢ) k := by
    rw [PEJ5ShiftFrameIO.start_eq]
    by_cases off : k = offset P
    · subst k
      rw [PEJ5ShiftFrameIO.ports_offset,
        if_neg (by simp [offset,PEJ5ShiftFrameIO.hidden]),if_pos rfl,place]
    rw [PEJ5ShiftFrameIO.ports_work _ _ _ _ off,if_neg off]
    split
    · subst k; rw [isKey,front]
    · exact vacant k (by assumption)
  obtain ⟨_,n,nt,execIO⟩ := PEJ5ShiftFrameIO.run_positions P (Row.dst,true) loc m xs
    (fractionOf p.offset) tail (old Sᵢ) B fit ho readyIO
  let out := update (update (update m lane tail) Sᵢ (old Sᵢ)) enterᵢ (storage shiftedWords)
  have exec : Exec (command (net := net) P k which) m out n := by
    rw [isKey,show (Bank.work (loc (result P)) : pinsᵢ) = enterᵢ by rfl] at execIO
    exact execIO
  have run := Cmd.block_runs (A := poolᵢ) (Function.Embedding.refl _) (Mᵢ).m m
    (saved cfg.threshold body.init x.accepted) exec
    (fun j => Boarding.labels D d Y (labels ⟨which,j⟩)) (Boarding.labels D d Y ret)
    (fun j => put ⟨which,j⟩)
  unfold Cmd.atPC at run
  erw [Ingress.identity_overlay,Ingress.identity_overlay] at run
  refine ⟨n,out,?_,?_,?_,?_,?_⟩
  · unfold top; rw [go]; exact run
  · exact nt.trans (shift_clock (H := coeff) (B := B) (Q := Qᵢ) (Nat.zero_lt_of_lt hi)
      (by unfold B readLimit; split; exact le_rfl; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hi))) _)
  · unfold out; rw [Function.update_self,shape]; rfl
  · unfold out
    rw [Function.update_of_ne (by intro e; cases e),Function.update_of_ne (by intro e; cases e)]
    cases e : which with
    | true =>
      rw [Function.update_of_ne (by unfold lane; rw [e]; intro g; cases g)]
      exact raw e
    | false =>
      have inp : lane = rawᵢ := by unfold lane; rw [e]; rfl
      rw [inp,Function.update_self,empty e]
  · intro r h hs hr hf
    have ne : r ≠ lane := by unfold lane; cases which; exact hr; exact hf
    unfold out
    rw [Function.update_of_ne h,Function.update_of_ne hs,Function.update_of_ne ne]
end
end Load

namespace Circuit
open Return Shift
open PEJ5NativeLayerTail (Cmd Exec Mem)
open PEJ5NativeLayerTail.Static (Panel)
open PEJ5StoredRowReturn (OnStacks frameWidth saved Block)
open PEJ5FramedOnlineEvaluator (prepareInput PositionResult Prepared)
open PEJ3ScoreTape (Cursor)
open StoredFrames (wire)
open EntryMachine.RawEvent
open scoped PEJ3Installed PEJ3Installed.Multiply PEJ3Installed.Update
open scoped PEJ3Installed.Horner PEJ3Installed.Scan PEJ3Installed.Head
open scoped PEJ3Installed.Build PEJ3Installed.Shift PEJ3Installed.Front

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 5000
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d} (cfg : Recognizer net)
    (P : Panel (shifted (d := d))) (layers : Tower.Stages cfg) (p : Tower.Groups net)

abbrev Key := PEJ5ShiftFrameIO.Key P ⊕ Tower.Key cfg layers p
local notation "cells" => Key cfg P layers p
local notation "aux" => Tower.Key cfg layers p
local instance towerEq : DecidableEq (Tower.Key cfg layers p) := Classical.typeDecidableEq _
local notation "poolᵢ" => Pool net cells
local notation "pinsᵢ" => Ports poolᵢ
local notation "regᵢ" => (Unit × PEJ3Installed.Register)
local notation "inputᵢ" => (Sum.inl 0 : aux)
local notation "exitᵢ" => (Sum.inr (Sum.inl (Fin.last D)) : cells)
local notation "labels₁" => Load.Label net P inputᵢ
local notation "labels₂" => Tower.Label cfg layers p
local notation "labels₃" => Fin (Cmd.span (Unload.transfer net exitᵢ))
local notation "labels₄" => Fin (Cmd.span (Restore.clean cells))

abbrev Label := labels₁ ⊕ labels₂ ⊕ labels₃ ⊕ labels₄
local notation "tag" => Label cfg P layers p

def bank : aux ↪ cells := Function.Embedding.inr
def loadAt : labels₁ ↪ tag := Function.Embedding.inl
def layerAt : labels₂ ↪ tag := Function.Embedding.inl.trans Function.Embedding.inr
def readAt : labels₃ ↪ tag := (Function.Embedding.inl.trans Function.Embedding.inr).trans
  Function.Embedding.inr
def cleanAt : labels₄ ↪ tag := (Function.Embedding.inr.trans Function.Embedding.inr).trans
  Function.Embedding.inr
local notation "getᵢ" => loadAt cfg P layers p
local notation "runᵢ" => layerAt cfg P layers p
local notation "putᵢ" => readAt cfg P layers p
local notation "endᵢ" => cleanAt cfg P layers p
local notation "boxᵢ" => bank cfg P layers p
def unloadAt : tag := putᵢ ⟨0,(Unload.transfer net exitᵢ).span_pos⟩
def first : tag := Tower.mark cfg layers p runᵢ (unloadAt cfg P layers p) 0

/-- The four disjoint instruction blocks share a single finite register and
the input and output stacks of the fixed chain of layers. -/
def body : BodyCode cfg cells tag regᵢ where
  init := ((),none,none)
  start z := Load.start P inputᵢ getᵢ (Arrival.feedback z)
  resume _ := Load.start P inputᵢ getᵢ false
  code := Sum.elim (Load.code cfg P inputᵢ getᵢ (first cfg P layers p) regᵢ)
    (Sum.elim (Tower.code cfg layers p boxᵢ runᵢ (unloadAt cfg P layers p) Unit)
      (Sum.elim (Unload.code cfg exitᵢ putᵢ endᵢ regᵢ) (Restore.cleanupCode cfg endᵢ regᵢ)))

def prior := Load.cost cfg P + D * Tower.rate cfg layers p
def cost := Unload.cost cfg (body cfg P layers p) (Tower.width cfg) (prior cfg P layers p)

theorem live_step (w : List Bool) {i : ℕ} (x : Prefix net i) (y : Prefix net (i+1))
    (step : Schedule145.step cfg w x = some y) :
    PEJ5FramedOnlineEvaluator.step net (radii cfg w) cfg.bias cfg.eps (position cfg w)
      cfg.a 1 (lengthArg cfg.encoding w) cfg.dmax cfg.embedding x.live (events w i) = some y.live := by
  unfold Schedule145.step at step
  cases s : PEJ5FramedOnlineEvaluator.step net (radii cfg w) cfg.bias cfg.eps (position cfg w)
      cfg.a 1 (lengthArg cfg.encoding w) cfg.dmax cfg.embedding x.live (events w i) with
  | none => rw [s] at step; cases step
  | some u =>
    simp only [s,bind,Option.bind_some] at step
    have equal : y.live = u := by
      split at step
      · cases hid : u.hidden with
        | none => rw [hid] at step; cases step
        | some src =>
          rw [hid,Option.bind_some] at step
          cases obs : observe cfg.coordinate cfg.threshold src with
          | none => rw [obs] at step; cases step
          | some out => rw [obs,Option.bind_some] at step; cases Option.some.inj step; rfl
      · cases Option.some.inj step; rfl
    rw [equal]

end
end Circuit

namespace Circuit
open Return Shift
open PEJ5NativeLayerTail (Cmd Exec Mem)
open PEJ5NativeLayerTail.Static (Panel)
open PEJ5StoredRowReturn (OnStacks frameWidth saved Block)
open PEJ5FramedOnlineEvaluator (prepareInput PositionResult Prepared)
open PEJ3ScoreTape (Cursor)
open StoredFrames (wire)
open EntryMachine.RawEvent
open scoped PEJ3Installed PEJ3Installed.Multiply PEJ3Installed.Update
open scoped PEJ3Installed.Horner PEJ3Installed.Scan PEJ3Installed.Head
open scoped PEJ3Installed.Build PEJ3Installed.Shift PEJ3Installed.Front

noncomputable section
attribute [local instance] laneEnum positionEnum laneEq Birth.poolEq towerEq
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 5000
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d} (cfg : Recognizer net)

/-- The bank, table and rate are chosen before observing w or H. The two
boundary transitions execute on the same stacks as the tower. -/
theorem positive (valid : cfg.Valid) (hk : cfg.k0 = 1)
    (ha : 1 ≤ cfg.a) (he : 0 < cfg.eps) (hd : d ≤ cfg.dmax) (depth : 0 < D) :
    ∃ (P : Panel (shifted (d := d))) (ls : Tower.Stages cfg) (ps : Tower.Groups net),
      ∀ w H, layerSegment cfg (body cfg P ls ps) w H (Tower.width cfg) (cost cfg P ls ps) := by
  obtain ⟨panel⟩ := fixed_shift d
  obtain ⟨ls,ps,execute⟩ := Tower.run_all cfg
  let K := Key cfg panel ls ps
  let mbody := body cfg panel ls ps
  let box := bank cfg panel ls ps
  let finish := unloadAt cfg panel ls ps
  let target := (Sum.inl 0 : Tower.Key cfg ls ps)
  let output := (Sum.inr (Sum.inl (Fin.last D)) : K)
  have tower := execute (V := Unit) mbody box (layerAt cfg panel ls ps) finish
    (fun _ => rfl) rfl valid ha he hd
  refine ⟨panel,ls,ps,?_⟩
  intro w H i hi x y pre step before m ready pending event sup space caches
  obtain ⟨r,z,res,ev,input,full,hidden,cache,_⟩ := PEJ5FramedOnlineEvaluator.step_uses_actual net
    (radii cfg w) cfg.bias cfg.eps (position cfg w) cfg.a 1 (lengthArg cfg.encoding w)
    cfg.dmax cfg.embedding x.live (events w i) (live_step cfg w x y step)
  obtain ⟨state,_,found,framed,_⟩ := Schedule145.prefix_spec cfg w valid i
  cases Option.some.inj (pre.symm.trans found)
  have initial := PEJ5BirthCacheWidth.prepared_input_width cfg valid ha he hd w H i hi
    depth x.live framed r ev z (events w i) input
  obtain ⟨n,a,load,charge,source,raw,early⟩ := Load.load_input cfg panel mbody w H x
    target (loadAt cfg panel ls ps) (first cfg panel ls ps) (fun _ => rfl) (fun _ => rfl)
    valid hk hi before m ready sup space r ev z input
  have work (j : Fin 2 ⊕ Extra net K) (h : j ≠ .inr (.inr (.inr (.inr target))))
      (h₁ : j ≠ .inl 1) (h₂ : j ≠ .inr (.inl (.inl 3))) :
      a (Bank.work j) = m (Bank.work j) :=
    early _ (fun e => h (Bank.work.injective e)) (by intro e; cases e)
      (fun e => h₁ (Bank.work.injective e)) (fun e => h₂ (Bank.work.injective e))
  have fresh (j) (h : j ≠ target) : a (scratch net K (box j)) = [] :=
    (work _ (by intro e; cases e; exact h rfl) (by intro e; cases e)
      (by intro e; cases e)).trans (space.1 _)
  have old (l g) : OnStacks a (left net K ⟨l,g⟩) (.inr (Bank.cache ⟨l,g⟩))
      (x.live.caches l g) :=
    ⟨(work _ (by intro e; cases e) (by intro e; cases e)
      (by intro e; cases e)).trans (caches l g).1,
      (early _ (by intro e; cases e) (by intro e; cases e)
        (by intro e; cases e) (by intro e; cases e)).trans (caches l g).2⟩
  obtain ⟨t,b,stack,tc,write,size,len,cacheOut,away⟩ := tower w H i x pre hi a
    ((early _ (by intro e; cases e) (by intro e; cases e)
      (by intro e; cases e) (by intro e; cases e)).trans ready.2.1)
    ((early _ (by intro e; cases e) (by intro e; cases e)
      (by intro e; cases e) (by intro e; cases e)).trans ready.2.2.1)
    ((early _ (by intro e; cases e) (by intro e; cases e)
      (by intro e; cases e) (by intro e; cases e)).trans ready.2.2.2.2.1)
    z.tape.input res full initial source old fresh
  have preserve (j : Ports (Pool net K))
      (h : ∀ k, scratch net K (box k) ≠ j)
      (l : ∀ r g, j ≠ left net K ⟨r,g⟩) (c : ∀ r g, j ≠ .inr (Bank.cache ⟨r,g⟩))
      (hs : j ≠ Bank.positions (Row.dst,true)) (hr : j ≠ Bank.work (.inl 1))
      (hf : j ≠ fields net K 3) : b j = m j :=
    (away j h l c).trans (early _ (h target).symm hs hr hf)
  have keep (j : Ports (Pool net K)) (e : b j = m j) (hs : j ≠ Bank.operands 1) :
      update b (Bank.operands 1) [] j = m j := (Function.update_of_ne hs _ _).trans e
  have evEq : b (.inr Bank.event) = m (.inr Bank.event) :=
    preserve _ (by intros k e; cases e) (by intros k g e; cases e)
      (by intros k g e; cases e) (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
  have data : resident w y (update b (Bank.operands 1) []) := by
    refine ⟨?_,?_,Function.update_self ..,?_,?_⟩
    · unfold Fetch.pending
      rw [keep (Bank.work (.inl 0)) (preserve _ (by intros k e; cases e)
        (by intros k g e; cases e) (by intros k g e; cases e) (by intro e; cases e)
        (by intro e; cases e) (by intro e; cases e)) (by intro e; cases e),
        keep (.inl .word) (preserve _ (by intros k e; cases e)
        (by intros k g e; cases e) (by intros k g e; cases e) (by intro e; cases e)
        (by intro e; cases e) (by intro e; cases e)) (by intro e; cases e),
        keep _ evEq (by intro e; cases e)]
      exact pending
    · intro later
      rw [Arrival.carried w later] at event
      rwa [keep _ evEq (by intro e; cases e)]
    · rw [Function.update_of_ne (by intro e; cases e),away _ (by intros k e; cases e)
        (by intros k g e; cases e) (by intros k g e; cases e)]
      exact raw
    · intro l g
      rw [cache]
      exact ⟨(Function.update_of_ne (by intro e; cases e) _ _).trans (cacheOut l g).1,
        (Function.update_of_ne (by intro e; cases e) _ _).trans (cacheOut l g).2⟩
  have loaded := thenRun (deployed cfg (install cfg mbody)).step load stack
  have paid : n+t ≤ prior cfg panel ls ps * localWork (windowLength w H) (peak cfg.encoding w cfg.a H) := by
    rw [prior,add_mul]; exact Nat.add_le_add charge tc
  obtain ⟨out,u,price,run,returns,same,clear⟩ := Unload.flush cfg mbody w H x output
    (readAt cfg panel ls ps) (cleanAt cfg panel ls ps) (fun _ => rfl) (fun _ => rfl)
    hi before m b y res.hidden hidden ready _ _ _ space loaded paid write size len data evEq
    (preserve _ (by intros k e; cases e) (by intros k g e; cases e)
      (by intros k g e; cases e) (by intro e; cases e) (by intro e; cases e) (by intro e; cases e))
    (preserve _ (by intros k e; cases e) (by intros k g e; cases e)
      (by intros k g e; cases e) (by intro e; cases e) (by intro e; cases e) (by intro e; cases e))
    ((preserve _ (by intros k e; cases e) (by intros k g e; cases e)
      (by intros k g e; cases e) (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)).trans space.2.1)
    ((preserve _ (by intros k e; cases e) (by intros k g e; cases e)
      (by intros k g e; cases e) (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)).trans space.2.2.1)
    (fun j => (preserve _ (by intros k e; cases e) (by intros k g e; cases e)
      (by intros k g e; cases e) (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)).trans (space.2.2.2.1 j))
    (fun _ => preserve _ (by intros k e; cases e) (by intros k g e; cases e)
      (by intros k g e; cases e) (by intro e; cases e) (by intro e; cases e) (by intro e; cases e))
    (preserve _ (by intros k e; cases e) (by intros k g e; cases e)
      (by intros k g e; cases e) (by intro e; cases e) (by intro e; cases e) (by intro e; cases e))
  exact ⟨res.hidden,out,u,price,run,returns,same,clear,
    size.trans (Nat.mul_le_mul_left _ (bits_le_readLimit (Nat.zero_lt_of_lt hi))),len⟩

open PETagFrames (machineStatementBudget measured)

/-- The complete open interval in Return.join_row is now an output
of construction, also for the empty chain of layers. -/
theorem assembled (valid : cfg.Valid) (hk : cfg.k0 = 1)
    (ha : 1 ≤ cfg.a) (he : 0 < cfg.eps) (hd : d ≤ cfg.dmax) :
    ∃ (K Y V : Type) (_ : DecidableEq K) (_ : Fintype K) (_ : Fintype Y) (_ : Fintype V)
      (program : BodyCode cfg K Y V) (width price : ℕ),
      ∀ w H, layerSegment cfg program w H width price := by
  cases D with
  | zero =>
    obtain ⟨panel⟩ := fixed_shift d
    exact ⟨PEJ5ShiftFrameIO.Key panel,Arrival.Control net panel,Unit,
      inferInstance,inferInstance,inferInstance,inferInstance,
      Arrival.body cfg panel,Arrival.width cfg,Arrival.cost cfg panel,
      fun w H => Arrival.no_layer_segment w H cfg panel valid hk⟩
  | succ D =>
    obtain ⟨panel,ls,ps,rows⟩ := positive cfg valid hk ha he hd (Nat.succ_pos D)
    exact ⟨Key cfg panel ls ps,Label cfg panel ls ps,Unit × PEJ3Installed.Register,
      inferInstance,inferInstance,inferInstance,inferInstance,
      body cfg panel ls ps,Tower.width cfg,cost cfg panel ls ps,rows⟩

/-- A single finite table and coefficient for all windows. Both charges
refer to the trace starting with the input word and ending with just the
answer symbol. EOS and the endpoint are both observed. -/
theorem fixed_window (valid : cfg.Valid) (hk : cfg.k0 = 1)
    (ha : 1 ≤ cfg.a) (he : 0 < cfg.eps) (hd : d ≤ cfg.dmax) :
    ∃ (A X S : Type) (_ : DecidableEq A) (_ : Fintype A) (_ : Fintype X) (_ : Fintype S)
      (r : Driver.Layout A X S) (c : ℕ),
      r.Free ∧ ∀ (w : List Bool) (H : ℕ),
      (∃ inv : {i : ℕ} → Prefix net i → Driver.CellStore S → (Ports A → List Symbol) → Prop,
        Driver.computes cfg r w H inv c) ∧
      let M := Driver.machine cfg r
      let R := Driver.factor cfg r c
      let J := windowLength w H
      let b := bits J (peak cfg.encoding w cfg.a H)
      let input := initList M (windowInput w H)
      let output := haltList M [some (answer cfg w H)]
      ∃ t ops, Runs M.step input output t ∧ measured M t input = some (output,ops) ∧
        ops ≤ t * machineStatementBudget M ∧
        t ≤ R * (J^2*b^5+J^4*b^4) ∧
        t ≤ R * ((2*cfg.a+2)^5+(2*cfg.a+2)^4) * (radius cfg.encoding w H)^8 ∧
        (answer cfg w H = true ↔ ∃ s ≤ H, hit cfg w (eosRow w+s)) := by
  obtain ⟨K,Y,V,eqK,finK,finY,finV,program,width,price,rows⟩ := assembled cfg valid hk ha he hd
  refine ⟨Pool net K,Body D (Block d ⊕ Y),Return.Reg cfg.threshold V,
    inferInstance,inferInstance,inferInstance,inferInstance,host cfg (install cfg program),rowFactor cfg width price,
    free cfg (install cfg program),?_⟩
  intro w H
  exact ⟨⟨repeatable cfg program w H width,join_row cfg program w H valid hk (rows w H)⟩,
    join_window cfg program w H valid hk ha (rows w H)⟩

/-- The downstream driver reduction takes just this projection. -/
theorem construction (valid : cfg.Valid) (hk : cfg.k0 = 1)
    (ha : 1 ≤ cfg.a) (he : 0 < cfg.eps) (hd : d ≤ cfg.dmax) :
    ∃ (A X S : Type) (_ : DecidableEq A) (_ : Fintype A) (_ : Fintype X) (_ : Fintype S)
      (r : Driver.Layout A X S) (c : ℕ), r.Free ∧ ∀ w H,
      ∃ inv : {i : ℕ} → Prefix net i → Driver.CellStore S → (Ports A → List Symbol) → Prop,
        Driver.computes cfg r w H inv c := by
  obtain ⟨A,X,S,eqA,finA,finX,finS,r,c,free,run⟩ := fixed_window cfg valid hk ha he hd
  exact ⟨A,X,S,eqA,finA,finX,finS,r,c,free,fun w H => (run w H).1⟩

end
end Circuit

end CoconutDecember.PEJ5DeployedWindow
