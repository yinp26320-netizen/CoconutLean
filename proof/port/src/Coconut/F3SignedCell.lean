import Coconut.F3CoefficientRun

/-!
# F.2–F.3: the product-table and signed cells on the shared 185 stacks

145-page draft e882d36c, pp. 103–105, 116–117 and 122.
The product block owns the two copies and the two multiplications.
Its exit is the erase instruction when the first row stack is empty.
The other caller owns this label on a nonempty first row stack.

All clocks below count instructions on the same parallel table. They
stop before execution of the continuation. The product sum retains
its high zeroes. Only the signed path runs the final magnitude trim.
-/

namespace Coconut.F3SignedCell
open F3CoefficientRun F3CoefficientRun.FrontSpace C7R6StackTable
open ParallelStore (Edit Origin RuleX Short)
open NativeStackCompiler (wire boolCodec)
open NoPECoefficientMultiplyCarry (digit carry)
open NoPECoefficientDivisionTM2Writeback (Sym)

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {D : ℕ}

abbrev W := List Bool
abbrev Letter := Fin 4
abbrev Tape := List Letter
abbrev Bank := Fin k → Tape
abbrev Heads := Fin k → Option Letter
abbrev Frame (D : ℕ) := Config (q D) 4 k
def bits (w : W) := wire boolCodec w
def glyph := NativeStackCompiler.low
def unbit (i : Letter) := decide (i = 1)

theorem bits_eq (w : W) : bits w = w.map F4EncodedPopGate.glyph := by
  induction w with
  | nil => rfl
  | cons b v ih =>
    change glyph b :: bits v = _
    rw [ih]
    cases b <;> rfl

theorem bit_read (w : W) : (bits w).head?.map unbit = w.head? := by
  cases w with
  | nil => rfl
  | cons b v => cases b <;> rfl

structure Flags where
  kind : Letter
  neg : Bool
  sign : Bool

def flags (f : Flags) : Letter := NativeStackCompiler.pair f.sign f.neg
def plain : Flags := ⟨0,false,false⟩
def shifted (f : Flags) := decide (f.kind = 1)

inductive Slot where
  | x | old | l | r | t | c | kind | flag
  deriving DecidableEq

def port : Slot ↪ Fin k where
  toFun
    | .x => 90 | .old => 92 | .l => 93 | .r => 94 | .t => 95
    | .c => 102 | .kind => 103 | .flag => 104
  inj' := by intro i j; cases i <;> cases j <;> decide

def outer (i : Fin k) := (i.val < 89 ∨ 97 < i.val) ∧ (i.val < 102 ∨ 109 < i.val)

theorem off (i : Fin k) (h : outer i) : ∀ z, port z ≠ i := by
  rintro z rfl
  unfold outer at h
  cases z <;> revert h <;> decide

structure Six (α : Type) where
  x : α
  old : α
  l : α
  r : α
  t : α
  c : α

abbrev Words := Six W
abbrev View := Six (Option Bool)
def heads (v : Words) : View :=
  ⟨v.x.head?, v.old.head?, v.l.head?, v.r.head?, v.t.head?, v.c.head?⟩

set_option backward.isDefEq.respectTransparency false in
inductive Phase where
  | sum | first | second
  deriving Fintype, DecidableEq

inductive Ctl where
  | erase | flip | cast
  | scan (phase : Phase) (s b c : Bool)
  | rewind (phase : Phase) (s : Bool)
  | load | handoff (s : Bool) | turn (s : Bool) | digits (s : Bool) | marker (s : Bool)
  | copy (s : Bool) | restore (s : Bool)
  | drop (s : Bool) | convert (s c : Bool) | trim (s : Bool) | send (s : Bool)
  deriving Fintype, DecidableEq

inductive Dest where
  | more (a : Ctl)
  | exit (s : Bool)

def label (D : ℕ) (a : Ctl) : Fin (q D) :=
  if a = .erase then (prod D).pc .out else
    ⟨D + 2^16 + (Fintype.equivFin Ctl a).val,by
      have := (Fintype.equivFin Ctl a).isLt
      have : Fintype.card Ctl ≤ 128 := by decide
      unfold q
      omega⟩

def ret (D : ℕ) (kind : Letter) (s : Bool) : Fin (q D) :=
  ⟨D+10000+2*kind.val+s.toNat, by unfold q; cases s <;> simp <;> omega⟩

def dest (D : ℕ) (f : Flags) : Dest → Fin (q D)
  | .more a => label D a
  | .exit s => ret D f.kind s

theorem label_range (D : ℕ) (a : Ctl) (ha : a ≠ .erase) :
    D+2^16 ≤ (label D a).val ∧ (label D a).val < D+2^20 := by
  have hx := (Fintype.equivFin Ctl a).isLt
  have : Fintype.card Ctl ≤ 128 := by decide
  simp only [label,if_neg ha]
  omega

theorem out_range (D : ℕ) :
    D+23 ≤ ((prod D).pc .out).val ∧ ((prod D).pc .out).val < D+9964 := by
  change D+23 ≤ D+23+(mulIndex .out).val ∧ D+23+(mulIndex .out).val < D+9964
  omega

theorem label_inj (D : ℕ) : Function.Injective (label D) := by
  intro a b h
  have hx := out_range D
  by_cases ha : a = .erase
  · by_cases hb : b = .erase
    · exact ha.trans hb.symm
    · have := label_range D b hb
      subst a
      rw [show label D .erase = (prod D).pc .out from rfl] at h
      have := congrArg Fin.val h
      omega
  by_cases hb : b = .erase
  · have := label_range D a ha
    subst b
    rw [show label D .erase = (prod D).pc .out from rfl] at h
    have := congrArg Fin.val h
    omega
  apply (Fintype.equivFin Ctl).injective
  apply Fin.ext
  simp only [label,if_neg ha,if_neg hb,Fin.mk.injEq] at h
  omega

def internal (D : ℕ) (i : Fin (q D)) :=
  (D+23 ≤ i.val ∧ i.val < D+9964) ∨
  (D+2^16 ≤ i.val ∧ i.val < D+2^20)

theorem internal_label (D : ℕ) (a : Ctl) : internal D (label D a) := by
  by_cases h : a = .erase
  · subst a; exact .inl (out_range D)
  · exact .inr (label_range _ _ h)

theorem not_ret (D : ℕ) (kind : Letter) (s : Bool) : ¬ internal D (ret D kind s) := by
  unfold internal ret
  cases s <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

/-! Each of the six work lanes can read one old source. There is no
access to an unbounded operand in the instruction selector. -/

inductive Op where
  | keep | pop | push (b : Bool) | clear | fromLeft | fromCol

abbrev Ops := Six Op
def stay : Ops := ⟨.keep,.keep,.keep,.keep,.keep,.keep⟩
def written (v : Words) (w : W) : Op → W
  | .keep => w
  | .pop => w.tail
  | .push b => b :: w
  | .clear => []
  | .fromLeft => v.l
  | .fromCol => v.c

def perform (v : Words) (o : Ops) : Words :=
  ⟨written v v.x o.x, written v v.old o.old, written v v.l o.l,
    written v v.r o.r, written v v.t o.t, written v v.c o.c⟩

def finishAdd (f : Flags) (p : Phase) (s : Bool) : Dest :=
  match p with
  | .sum => if f.kind = 0 then .exit s else .more .load
  | .first => .more (.handoff s)
  | .second => .more (.marker s)

def command (f : Flags) (h : View) : Ctl → Dest × Ops
  | .erase =>
    match h.old with
    | some _ => (.more .erase, {stay with old := .pop})
    | none => (.more .flip, stay)
  | .flip =>
    match h.r with
    | some b => (.more .flip, {stay with r := .pop, t := .push b})
    | none => (.more .cast, stay)
  | .cast =>
    match h.t with
    | some b => (.more .cast, {stay with t := .pop, r := .push b})
    | none => (.more (.scan .sum false false false), stay)
  | .scan p s b c =>
    let a := h.l.getD s
    let z := xor (h.r.getD false) b
    let n := if h.l.isNone && h.r.isNone then Ctl.rewind p (highSign s b c)
      else .scan p s b (carry a z c)
    (.more n, {stay with l := .pop, r := .pop, t := .push (digit a z c)})
  | .rewind p s =>
    match h.t with
    | some b => (.more (.rewind p s), {stay with t := .pop, l := .push b})
    | none => (finishAdd f p s, stay)
  | .load =>
    (.more (.scan .first false f.sign f.sign),
      {stay with old := .fromLeft, l := .clear, r := .fromCol, c := .clear})
  | .handoff s => (.more (.turn s),stay)
  | .turn s =>
    match h.old with
    | some b => (.more (.turn s), {stay with old := .pop, t := .push b})
    | none => (.more (.digits s), stay)
  | .digits s =>
    match h.t with
    | some b => (.more (.digits s), {stay with t := .pop, r := .push b})
    | none => (.more (.scan .second s f.neg f.neg), stay)
  | .marker s => (.more (if shifted f then .copy s else .drop s), stay)
  | .copy s =>
    match h.x with
    | some b => (.more (.copy s), {stay with x := .pop, t := .push b})
    | none => (.more (.restore s), stay)
  | .restore s =>
    match h.t with
    | some b => (.more (.restore s), {stay with x := .push b, t := .pop, r := .push false})
    | none => (.more (.drop s), {stay with r := .pop})
  | .drop s =>
    match h.r with
    | some _ => (.more (.drop s), {stay with l := .pop, r := .pop})
    | none => (.more (.convert s s), stay)
  | .convert s c =>
    match h.l with
    | some b => (.more (.convert s (carry false (xor b s) c)),
        {stay with l := .pop, t := .push (digit false (xor b s) c)})
    | none => (.more (.trim s), {stay with t := .push c})
  | .trim s =>
    match h.t with
    | some false => (.more (.trim s), {stay with t := .pop})
    | some true => (.more (.send s), {stay with t := .pop, l := .push true})
    | none => (.exit false, stay)
  | .send s =>
    match h.t with
    | some b => (.more (.send s), {stay with t := .pop, l := .push b})
    | none => (.exit s, stay)

def field (f : Flags) (v : Words) : Slot → Tape
  | .x => bits v.x | .old => bits v.old | .l => bits v.l | .r => bits v.r
  | .t => bits v.t | .c => bits v.c | .kind => [f.kind] | .flag => [flags f]

def localFile (f : Flags) (a : Dest) (v : Words) (i : Slot) : Tape :=
  match a with
  | .more _ => field f v i
  | .exit _ => if i = .kind ∨ i = .flag then [] else field f v i

def file (b : Bank) (f : Flags) (a : Dest) (v : Words) : Bank :=
  Function.extend port (localFile f a v) b

@[simp] theorem file_at (b : Bank) (f : Flags) (a : Dest) (v : Words) (i : Slot) :
    file b f a v (port i) = localFile f a v i := port.injective.extend_apply _ _ _

theorem file_off (b : Bank) (f : Flags) (a : Dest) (v : Words) (i : Fin k)
    (h : ∀ j, port j ≠ i) : file b f a v i = b i :=
  Function.extend_apply' _ _ _ (not_exists.mpr h)

def pick (h : Heads) : Flags :=
  let v := (h (port .flag)).getD 0
  ⟨(h (port .kind)).getD 0,decide (v.val % 2 = 1),decide (2 ≤ v.val)⟩

def peek (h : Heads) : View :=
  let b := fun i => (h (port i)).map unbit
  ⟨b .x,b .old,b .l,b .r,b .t,b .c⟩

def act (i : Slot) : Op → Edit 4 k
  | .keep => ⟨[],.copy (port i)⟩
  | .pop => ⟨[],.tail (port i)⟩
  | .push b => ⟨[glyph b],.copy (port i)⟩
  | .clear => ⟨[],.empty⟩
  | .fromLeft => ⟨[],.copy (port .l)⟩
  | .fromCol => ⟨[],.copy (port .c)⟩

def operation (a : Dest) (o : Ops) : Slot → Op
  | .x => o.x | .old => o.old | .l => o.l | .r => o.r | .t => o.t | .c => o.c
  | .kind | .flag => match a with | .more _ => .keep | .exit _ => .clear

def writes (a : Dest) (o : Ops) : Fin k → Edit 4 k :=
  Function.extend port (fun i => act i (operation a o i)) (fun j => ⟨[],.copy j⟩)

def rule (D : ℕ) (a : Ctl) (h : Heads) : RuleX (q D) 4 k :=
  let f := pick h
  let z := command f (peek h) a
  ⟨dest D f z.1, writes z.1 z.2⟩

def allow (a : Ctl) (h : Heads) := a = .erase → h (rowPort 0) = none

def Installed (P : Host D) : Prop :=
  ∀ a h, allow a h → P.code (label D a) h = some (rule D a h)

def attach (P : Host D) : Host D := by
  classical
  exact ⟨Function.extend (label D)
    (fun a h => if allow a h then some (rule D a h) else P.code (label D a) h) P.code⟩

theorem installed (P : Host D) : Installed (attach P) := by
  classical
  intro a h ok
  simp only [attach,(label_inj D).extend_apply, if_pos ok]

theorem nonempty_out (P : Host D) (h : Heads) (hne : h (rowPort 0) ≠ none) :
    (attach P).code ((prod D).pc .out) h = P.code ((prod D).pc .out) h := by
  classical
  change (attach P).code (label D .erase) h = _
  simp only [attach,(label_inj D).extend_apply,if_neg (show ¬ allow .erase h from fun u => hne (u rfl))]
  rfl

theorem untouched (P : Host D) (i : Fin (q D)) (h : ∀ a, label D a ≠ i) :
    (attach P).code i = P.code i := by
  classical
  simp only [attach,Function.extend_apply' _ _ _ (not_exists.mpr h)]

theorem leaves_return (P : Host D) (j : Letter) (s : Bool) :
    (attach P).code (ret D j s) = P.code (ret D j s) :=
  untouched P _ (by rintro a e; exact not_ret D j s (e ▸ internal_label D a))

theorem small (a : Ctl) (h : Heads) (i : Fin k) :
    ((rule D a h).write i).front.length ≤ 1 := by
  by_cases hit : ∃ j, port j = i
  · obtain ⟨j,rfl⟩ := hit
    simp only [rule,writes,port.injective.extend_apply]
    generalize operation _ _ _ = x
    cases x <;> simp [act]
  · simp only [rule,writes,Function.extend_apply' _ _ _ hit]
    exact Nat.zero_le _

theorem short {P : Host D} {H : ℕ} (old : Short P H) :
    Short (attach P) (max 2 H) := by
  classical
  intro b i
  let h : Heads := fun j => finSuccEquiv 4 (b.2 j)
  by_cases hit : ∃ a, label D a = b.1
  · obtain ⟨a,ha⟩ := hit
    by_cases yes : allow a h
    · have eq := installed P a h yes
      unfold h at eq
      simp only [ParallelStore.edit,ParallelStore.decode,← ha,eq]
      exact (small (D:=D) a h i).trans (Nat.le_trans (show 1 ≤ 2 by decide) (le_max_left 2 H))
    · have eq : (attach P).code b.1 h = P.code b.1 h := by
        rw [← ha]
        simp only [attach,(label_inj D).extend_apply,if_neg yes]
      unfold h at eq
      simp only [ParallelStore.edit,ParallelStore.decode,eq]
      exact (old b i).trans (le_max_right _ _)
  · have eq := untouched P b.1 (not_exists.mp hit)
    simp only [ParallelStore.edit,ParallelStore.decode,eq]
    exact (old b i).trans (le_max_right _ _)

/-! ## Single-instruction interpretation -/

abbrev Point := Dest × Words

def advance (f : Flags) (v : Words) (a : Ctl) : Point :=
  let (b,o) := command f (heads v) a
  (b,perform v o)

def state (D : ℕ) (b : Bank) (f : Flags) (p : Point) : Frame D :=
  ⟨dest D f p.1, file b f p.1 p.2⟩

theorem select_read (b : Bank) (f : Flags) (a : Ctl) (v : Words) :
    let h := fun i => (file b f (.more a) v i).head?
    pick h = f ∧ peek h = heads v := by
  simp only [pick,peek,file_at,localFile,field,List.head?_cons,Option.getD_some,bit_read,heads,and_true]
  rcases f with ⟨j,_|_,_|_⟩ <;>
    simp [flags,NativeStackCompiler.pair,NativeStackCompiler.low,NativeStackCompiler.high]

theorem tail_bits (w : W) : (bits w).tail = bits w.tail := by cases w <;> rfl

theorem op_read (b : Bank) (f : Flags) (a : Ctl) (v : Words) (i : Slot) (w : W)
    (same : field f v i = bits w) (op : Op) :
    (act i op).read (file b f (.more a) v) = bits (written v w op) := by
  cases op <;> simp only [act,Edit.read,Origin.read,file_at,localFile,written,
    List.nil_append] <;> first | rfl | (rw [same] <;> first | rfl | apply tail_bits)

theorem writes_read (b : Bank) (f : Flags) (a : Ctl) (v : Words) (y : Dest) (o : Ops) :
    (fun i => (writes y o i).read (file b f (.more a) v)) =
      file b f y (perform v o) := by
  funext i
  by_cases hit : ∃ j, port j = i
  · obtain ⟨j,rfl⟩ := hit
    simp only [writes,port.injective.extend_apply,file_at]
    cases j
    · cases y <;> exact op_read b f a v .x v.x rfl _
    · cases y <;> exact op_read b f a v .old v.old rfl _
    · cases y <;> exact op_read b f a v .l v.l rfl _
    · cases y <;> exact op_read b f a v .r v.r rfl _
    · cases y <;> exact op_read b f a v .t v.t rfl _
    · cases y <;> exact op_read b f a v .c v.c rfl _
    · cases y <;> simp [operation,act,Edit.read,Origin.read,localFile,field]
    · cases y <;> simp [operation,act,Edit.read,Origin.read,localFile,field]
  · simp only [writes,Function.extend_apply' _ _ _ hit,Edit.read,Origin.read,List.nil_append,
      file_off _ _ _ _ _ (not_exists.mp hit)]

structure Interval (P : Host D) (x y : Frame D) (t : ℕ) : Prop where
  last : (ParallelStore.next P)^[t] x = y
  live : ∀ i < t, internal D ((ParallelStore.next P)^[i] x).pc ∧
    ¬ halted P.control ((ParallelStore.next P)^[i] x)
  save : ∀ i ≤ t, ∀ j, outer j → ((ParallelStore.next P)^[i] x).stacks j = x.stacks j

variable {P : Host D} {x y z : Frame D} {n m t u : ℕ}

theorem Interval.cat (a : Interval P x y t) (b : Interval P y z u) :
    Interval P x z (t+u) := by
  refine ⟨by rw [Nat.add_comm,Function.iterate_add_apply,a.last,b.last],?_,?_⟩
  · intro i hi
    by_cases h : i < t
    · exact a.live i h
    rw [← Nat.sub_add_cancel (le_of_not_gt h),Function.iterate_add_apply,a.last]
    exact b.live _ (by omega)
  · intro i hi j hj
    by_cases h : i ≤ t
    · exact a.save i h j hj
    rw [← Nat.sub_add_cancel (by omega : t ≤ i),Function.iterate_add_apply,a.last]
    have eq := a.save t le_rfl j hj
    rw [a.last] at eq
    exact (b.save _ (by omega) j hj).trans eq

theorem Interval.zero (P : Host D) (x : Frame D) : Interval P x x 0 := by
  refine ⟨rfl,by simp,?_⟩
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  intros
  rfl

theorem issue (put : Installed P) (b : Bank) (empty : b (rowPort 0) = [])
    (f : Flags) (a : Ctl) (v : Words) :
    Interval P (state D b f (.more a,v)) (state D b f (advance f v a)) 1 := by
  let h := fun i => (file b f (.more a) v i).head?
  have yes : allow a h := by
    intro _
    unfold h
    rw [file_off _ _ _ _ _ (off (rowPort 0)
      (show outer (rowPort 0) by unfold outer; decide)),empty]
    rfl
  have cmd := put a h yes
  obtain ⟨one,two⟩ := select_read b f a v
  have eq : ParallelStore.next P (state D b f (.more a,v)) =
      state D b f (advance f v a) := by
    rw [ParallelStore.apply_next]
    unfold h at cmd
    simp only [state,dest,cmd,rule,one,two,writes_read,advance]
  refine ⟨eq,?_,?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    refine ⟨internal_label D a,?_⟩
    unfold h at cmd
    simp [state,dest,halted,instruction,ParallelStore.Table.control,cmd]
  · intro i hi j hj
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · rfl
    · rw [Function.iterate_one,eq]
      simp only [state,file_off _ _ _ _ _ (off _ hj)]

inductive Chain (f : Flags) : Point → ℕ → Point → Prop where
  | idle {p} : Chain f p 0 p
  | one {a : Ctl} {v : Words} {p} (e : advance f v a = p) : Chain f (.more a,v) 1 p
  | join {p r s n m} : Chain f p n r → Chain f r m s → Chain f p (n+m) s

variable {f : Flags} {p r z' : Point}

theorem Chain.pre {a : Ctl} {v : Words} (u : Chain f p n r) (e : advance f v a = p) :
    Chain f (.more a,v) (n+1) r := by rw [Nat.add_comm]; exact .join (.one e) u

theorem Chain.run (u : Chain f p n r) (put : Installed P) (b : Bank) (empty : b (rowPort 0) = []) :
    Interval P (state D b f p) (state D b f r) n := by
  induction u with
  | idle => exact Interval.zero _ _
  | one e => subst_vars; exact issue put b empty _ _ _
  | join _ _ i j => exact i.cat j

/-! ## Refinement of the two request machines

All columns entering an adder come from digit words. The head
projection below agrees with qbit even on the other constructors. -/

def column (v : List Sym) : W := v.map (fun d => qbit [d])

theorem column_digits (v : W) : column (v.map Sym.digit) = v := by
  induction v with
  | nil => rfl
  | cons b v ih => exact congrArg (List.cons b) ih

def addView (f : Flags) (p : Phase) (x old c : W) : Add → Point
  | .scan s b h u v t => (.more (.scan p s b h),⟨x,old,u,column v,t,c⟩)
  | .rewind s t u => (.more (.rewind p s),⟨x,old,u,[],t,c⟩)
  | .done s w => (finishAdd f p s,⟨x,old,w,[],[],c⟩)

theorem add_one (f : Flags) (p : Phase) (x old c : W) (a : Add)
    (live : ∀ s w, a ≠ .done s w) :
    Chain f (addView f p x old c a) 1 (addView f p x old c (addStep a)) := by
  cases a with
  | done s w => exact (live s w rfl).elim
  | scan s b h u v t =>
    cases v with
    | nil => cases u <;> exact .one rfl
    | cons a v => cases a <;> cases u <;> exact .one rfl
  | rewind s t u => cases t <;> exact .one rfl

def post : ProductCell.State → Prop
  | .erase .. | .flip .. | .cast .. | .add .. => True
  | _ => False

def productView (f : Flags) (c : W) : ProductCell.State → Point
  | .erase _ x _ l r o => (.more .erase,⟨x,o,l,r,[],c⟩)
  | .flip _ x _ l r t => (.more .flip,⟨x,[],l,r,t,c⟩)
  | .cast _ x _ l t u => (.more .cast,⟨x,[],l,column u,t,c⟩)
  | .add _ x _ a => addView f .sum x [] c a
  | _ => (.more .erase,⟨[],[],[],[],[],c⟩)

theorem prod_one (f : Flags) (c : W) {u v : ProductCell.State} (h : post u)
    (e : ProductCell.request u = .tick v) :
    post v ∧ Chain f (productView f c u) 1 (productView f c v) := by
  cases u with
  | erase a x l t r o | flip a x l t o r | cast a x l t o r =>
    cases o <;> simp only [ProductCell.request,Request.tick.injEq] at e <;>
      subst v <;> exact ⟨trivial,.one rfl⟩
  | add a x l w =>
    cases w with
    | done => cases e
    | scan s b cy y v' t =>
      cases e; exact ⟨trivial,add_one f .sum x [] c (.scan s b cy y v' t) (by simp)⟩
    | rewind s t y =>
      cases e; exact ⟨trivial,add_one f .sum x [] c (.rewind s t y) (by simp)⟩
  | _ => contradiction

theorem prod_chain (f : Flags) (c : W) {u v : ProductCell.State}
    (w : F3CoefficientRun.Walk ProductCell.request u n v) (h : post u) :
    Chain f (productView f c u) n (productView f c v) := by
  induction w with
  | refl => exact .idle
  | @next u v z t e _ ih =>
    obtain ⟨ok,step⟩ := prod_one f c h e
    rw [Nat.add_comm]
    exact step.join (ih ok)

def ending (x : W) : Finish → Point
  | .drop s w r => (.more (.drop s),⟨x,[],w,r,[],[]⟩)
  | .convert s c w t => (.more (.convert s c),⟨x,[],w,[],t,[]⟩)
  | .trim s t => (.more (.trim s),⟨x,[],[],[],t,[]⟩)
  | .restore s t w => (.more (.send s),⟨x,[],w,[],t,[]⟩)
  | .ready s w => (.exit s,⟨x,[],w,[],[],[]⟩)

theorem end_one (f : Flags) (x : W) (a : Finish) (live : ∀ s w, a ≠ .ready s w) :
    Chain f (ending x a) 1 (ending x (finishStep a)) := by
  cases a with
  | drop s w r => cases r <;> exact .one rfl
  | convert s c w t => cases w <;> exact .one rfl
  | trim s t =>
    cases t with
    | nil => exact .one rfl
    | cons b t => cases b <;> exact .one rfl
  | restore s t w => cases t <;> exact .one rfl
  | ready s w => exact (live s w rfl).elim

def signedView (f : Flags) : SignedCell.State → Point
  | .multiply _ _ _ c u => productView f (column c) u
  | .first _ _ x w a => addView f .first x w [] a
  | .flip _ _ s x b w t => (.more (.turn s),⟨x,w,b,[],t,[]⟩)
  | .digits _ _ s x b t u => (.more (.digits s),⟨x,[],b,column u,t,[]⟩)
  | .second _ x a => addView f .second x [] [] a
  | .copy s w x t => (.more (.copy s),⟨x,[],w,[],t,[]⟩)
  | .restore s w t x r => (.more (.restore s),⟨x,[],w,r,t,[]⟩)
  | .finish x a => ending x a

def valid (f : Flags) : SignedCell.State → Prop
  | .multiply sh neg sign _ a =>
    sh = shifted f ∧ neg = f.neg ∧ sign = f.sign ∧ post a
  | .first sh neg .. | .flip sh neg .. | .digits sh neg .. =>
    sh = shifted f ∧ neg = f.neg
  | .second sh .. => sh = shifted f
  | _ => True

theorem signed_one (f : Flags) (kind : f.kind ≠ 0) {u v : SignedCell.State}
    (h : valid f u) (e : SignedCell.fetch u = .tick v) :
    valid f v ∧ Chain f (signedView f u) 1 (signedView f v) := by
  cases u with
  | multiply sh neg sign c a =>
    obtain ⟨rfl,rfl,rfl,hp⟩ := h
    rw [SignedCell.fetch] at e
    cases eq : ProductCell.request a with
    | tick u =>
      rw [eq] at e
      cases e
      obtain ⟨ok,step⟩ := prod_one f (column c) hp eq
      exact ⟨⟨rfl,rfl,rfl,ok⟩,step⟩
    | close u =>
      rw [eq] at e
      cases a with
      | erase _ _ _ _ _ o | flip _ _ _ _ o _ | cast _ _ _ _ o _ => cases o <;> cases eq
      | add l y b p =>
        cases p with
        | done s w =>
          cases eq
          cases l <;> cases b <;> cases s <;> cases e
          refine ⟨⟨rfl,rfl⟩,?_⟩
          simp only [signedView,productView,addView,finishAdd,if_neg kind]
          exact .one rfl
        | _ => cases eq
      | _ => contradiction
    | _ => rw [eq] at e; cases e
  | first sh neg x w a =>
    obtain ⟨rfl,rfl⟩ := h
    cases a with
    | done s b => cases e; exact ⟨⟨rfl,rfl⟩,.one rfl⟩
    | scan s b c y v' t =>
      cases e; exact ⟨⟨rfl,rfl⟩,add_one f .first x w [] (.scan s b c y v' t) (by simp)⟩
    | rewind s t y =>
      cases e; exact ⟨⟨rfl,rfl⟩,add_one f .first x w [] (.rewind s t y) (by simp)⟩
  | flip sh neg s x b w t =>
    obtain ⟨rfl,rfl⟩ := h
    cases w <;> cases e <;> exact ⟨⟨rfl,rfl⟩,.one rfl⟩
  | digits sh neg s x b t u =>
    obtain ⟨rfl,rfl⟩ := h
    cases t with
    | nil => cases e; exact ⟨rfl,.one rfl⟩
    | cons => cases e; exact ⟨⟨rfl,rfl⟩,.one rfl⟩
  | second sh x a =>
    change sh = shifted f at h
    cases a with
    | done s y =>
      cases sh <;> cases e <;> refine ⟨trivial,.one ?_⟩ <;>
        simp only [advance,command,← h] <;> rfl
    | scan s b c y v' t =>
      cases sh <;> cases e <;> exact ⟨h,add_one f .second x [] [] (.scan s b c y v' t) (by simp)⟩
    | rewind s t y =>
      cases sh <;> cases e <;> exact ⟨h,add_one f .second x [] [] (.rewind s t y) (by simp)⟩
  | copy s w x t => cases x <;> cases e <;> exact ⟨trivial,.one rfl⟩
  | restore s w t x r => cases t <;> cases e <;> exact ⟨trivial,.one rfl⟩
  | finish x a =>
    cases a with
    | ready => cases e
    | drop s w k => cases e; exact ⟨trivial,end_one f x (.drop s w k) (by simp)⟩
    | convert s c w t => cases e; exact ⟨trivial,end_one f x (.convert s c w t) (by simp)⟩
    | trim s t => cases e; exact ⟨trivial,end_one f x (.trim s t) (by simp)⟩
    | restore s t w => cases e; exact ⟨trivial,end_one f x (.restore s t w) (by simp)⟩

theorem signed_chain (f : Flags) (kind : f.kind ≠ 0) {u v : SignedCell.State}
    (w : F3CoefficientRun.Walk SignedCell.fetch u n v) (h : valid f u) :
    Chain f (signedView f u) n (signedView f v) := by
  induction w with
  | refl => exact .idle
  | next e _ ih =>
    obtain ⟨ok,step⟩ := signed_one f kind h e
    rw [Nat.add_comm]
    exact step.join (ih ok)

/-! ## Exact instruction boundaries and intervening physical groups -/

open ParallelStore (next steps)

theorem Interval.first (h : Interval P x y t) (i : ℕ) (hi : i < t)
    (j : Letter) (s : Bool) : ((next P)^[i] x).pc ≠ ret D j s := by
  intro e
  exact not_ret D j s (e ▸ (h.live i hi).1)

theorem Interval.walk (h : Interval P x y t) :
    ParallelStore.Walk P (fun i => (next P)^[i] x) t :=
  fun i hi => ⟨(Function.iterate_succ_apply' _ _ _).symm,(h.live i hi).2⟩

def Physical (P : Host D) (x y : Frame D) (t : ℕ) :=
  (steps P t).length = 3*t ∧
  Groups.run (steps P t) (pack x 0) = pack y 0 ∧
  ∀ j ≤ 3*t, let w := Groups.run ((steps P t).take j) (pack x 0)
    ScaleBounds.Bounded 1 w ∧ w (regIndex (q D) 4 k carrier) = 1 ∧
    (∀ i, w (regIndex (q D) 4 k (data i)) = values ((next P)^[j/3] x) 0 i) ∧
    (∀ i, outer i → w (regIndex (q D) 4 k (data (stack i))) = Stack.encode (x.stacks i)) ∧
    (j < 3*t → internal D ((next P)^[j/3] x).pc)

theorem Interval.groups (g : Interval P x y t) : Physical P x y t := by
  obtain ⟨e,m⟩ := ParallelStore.physical g.walk
  refine ⟨ParallelStore.length P _,e.trans (congrArg (fun z => pack z 0) g.last),?_⟩
  intro j hj
  obtain ⟨size,c,v⟩ := m j hj
  refine ⟨size,c,v,?_,fun h => (g.live _ (by omega : j/3 < t)).1⟩
  intro i hi
  exact (v (stack i)).trans (congrArg Stack.encode (g.save (j/3) (by omega) i hi))

theorem Interval.part (g : Interval P x y t) {i j : ℕ} (a : i ≤ j) (b : j ≤ t) :
    Interval P ((next P)^[i] x) ((next P)^[j] x) (j-i) := by
  refine ⟨by rw [← Function.iterate_add_apply,Nat.sub_add_cancel a],?_,?_⟩
  · intro l hl
    rw [← Function.iterate_add_apply]
    exact g.live _ (by omega)
  · intro l hl u hu
    rw [← Function.iterate_add_apply]
    exact (g.save _ (by omega) u hu).trans (g.save i (by omega) u hu).symm

open ProductBlock (Steps)
variable {A : Aux D}

def Charges (σ : ℕ → ℕ) (n : ℕ) :=
  ∀ i < n, σ i < σ (i+1) ∧ σ (i+1) ≤ σ i + 16

/-- The ticks of a product are extracted from its instruction tree,
including the four transfers. No subdivision of an aggregate bound. -/
theorem product_clock (h : Steps (prod D) A x y n t) :
    ∃ σ : ℕ → ℕ, σ 0 = 0 ∧ σ n = t ∧ Charges σ n ∧
      ∀ i ≤ n, σ i ≤ t ∧ ∃ v, Steps (prod D) A x v i (σ i) := by
  induction h with
  | idle =>
    refine ⟨fun _ => 0,rfl,rfl,by intro i hi; omega,?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨le_rfl,_,.idle⟩
  | @one x y t lo hi eq live ext =>
    refine ⟨fun i => if i = 0 then 0 else t,rfl,rfl,?_,?_⟩
    · intro i hi'
      obtain rfl : i = 0 := by omega
      exact ⟨lo,by simpa using hi⟩
    · intro i hi'
      rcases show i=0 ∨ i=1 by omega with rfl|rfl
      · exact ⟨Nat.zero_le _,_,.idle⟩
      · exact ⟨le_rfl,_,.one lo hi eq live ext⟩
  | @join x y z n m t u one _ ih jh =>
    obtain ⟨σ,h0,hn,inc,pre⟩ := ih
    obtain ⟨ρ,g0,gm,rate,sub⟩ := jh
    let clock (i : ℕ) := if i ≤ n then σ i else t+ρ (i-n)
    have right (i : ℕ) (h : n ≤ i) : clock i = t+ρ (i-n) := by
      unfold clock
      split
      · obtain rfl : i = n := by omega
        simp [hn,g0]
      · rfl
    refine ⟨clock,by simp [clock,h0],by rw [right _ (by omega),Nat.add_sub_cancel_left,gm],?_,?_⟩
    · intro i hi
      by_cases h : i < n
      · simp only [clock,if_pos h.le,if_pos (show i+1 ≤ n from h)]
        exact inc i h
      · rw [right i (by omega),right (i+1) (by omega),show i+1-n=i-n+1 by omega]
        have := rate (i-n) (by omega)
        omega
    · intro i hi
      by_cases h : i ≤ n
      · simp only [clock,if_pos h]
        obtain ⟨le,v⟩ := pre i h
        exact ⟨by omega,v⟩
      · rw [right i (by omega)]
        obtain ⟨le,v,r⟩ := sub (i-n) (by omega)
        have hit := one.join r
        rw [Nat.add_sub_of_le (by omega : n ≤ i)] at hit
        exact ⟨by omega,v,hit⟩

def OnProd (P : Host D) (A : Aux D) :=
  ParallelStore.On P (ProductBlock.attach (prod D) A) (ProductBlock.inside (prod D))

theorem before_product (onP : OnProd P A)
    (step : Steps (prod D) (ProductBlock.attach (prod D) A) x y n t) :
    Interval P x y t := by
  let Q := ProductBlock.attach (prod D) A
  obtain ⟨_,_,eq,live,save⟩ := step.bounds
  have go := ParallelStore.inherited onP x t live
  have same (i : ℕ) (hi : i ≤ t) : (next P)^[i] x = run Q x i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      exact (go i hi).1
  refine ⟨(same t le_rfl).trans eq,?_,?_⟩
  · intro i hi
    rw [same i hi.le]
    exact ⟨.inl ((ranges _).2 (live i hi).1),(go i hi).2⟩
  · intro i hi j hj
    rw [same i hi]
    apply save i hi
    rintro l rfl
    have : ((prod D).lane l).val = 89+(0+l.val) := rfl
    unfold outer at hj
    omega

/-! ## The live bank at the boundaries of the two calls -/

structure Ready (b : Bank) (f : Flags) (c : W) : Prop where
  col : b 102 = bits c
  tag : b 103 = [f.kind]
  signs : b 104 = [flags f]
  empty : ∀ i : Fin k, 105 ≤ i.val → i.val ≤ 109 → b i = []
  row : b (rowPort 0) = []

def input (D : ℕ) (b : Bank) (a x l o : W) : Frame D :=
  ProductBlock.pos (prod D) b (ProductBlock.first .ca) (ProductBlock.input a x l o)

def middle (D : ℕ) (b : Bank) (a x l o : W) : Frame D :=
  ProductBlock.pos (prod D) b .out (ProductBlock.output a x l o)

def startPoint (a x l o c : W) : Point :=
  (.more .erase,⟨x,o,ProductCell.product a l,ProductCell.product x o,[],c⟩)

def stopPoint (x : W) (s : Bool) (w : W) : Point := (.exit s,⟨x,[],w,[],[],[]⟩)

def output (D : ℕ) (b : Bank) (f : Flags) (a x l o : W) (s : Bool) (w : W) : Frame D :=
  state D (middle D b a x l o).stacks f (stopPoint x s w)

theorem input_off (D : ℕ) (b : Bank) (a x l o : W) (i : Fin k) (hi : outer i) :
    (input D b a x l o).stacks i = b i := by
  apply ProductBlock.file_off
  rintro j rfl
  have : ((prod D).lane j).val = 89+(0+j.val) := rfl
  unfold outer at hi
  omega

theorem middle_off (D : ℕ) (b : Bank) (a x l o : W) (i : Fin k) (hi : 98 ≤ i.val) :
    (middle D b a x l o).stacks i = b i := by
  apply ProductBlock.file_off
  rintro j rfl
  have : ((prod D).lane j).val = 89+(0+j.val) := rfl
  omega

theorem middle_at (D : ℕ) (b : Bank) (a x l o : W) (i : Fin 9) :
    (middle D b a x l o).stacks ((prod D).lane i) =
      bits (ProductBlock.output a x l o i) := ProductBlock.file_read _ _ _ _

theorem start_eq (D : ℕ) (b : Bank) (a x l o c : W) (h : Ready b f c) :
    state D (middle D b a x l o).stacks f (startPoint a x l o c) = middle D b a x l o := by
  let y := middle D b a x l o
  suffices eq : file y.stacks f (.more .erase) (startPoint a x l o c).2 = y.stacks from
    congrArg (fun g => (⟨y.pc,g⟩ : Frame D)) eq
  funext i
  by_cases hit : ∃ j, port j = i
  · obtain ⟨j,rfl⟩ := hit
    rw [file_at]
    cases j
    · exact (middle_at D b a x l o 1).symm
    · exact (middle_at D b a x l o 3).symm
    · exact (middle_at D b a x l o 4).symm
    · exact (middle_at D b a x l o 5).symm
    · exact (middle_at D b a x l o 6).symm
    · exact ((middle_off D b a x l o 102 (by decide)).trans h.col).symm
    · exact ((middle_off D b a x l o 103 (by decide)).trans h.tag).symm
    · exact ((middle_off D b a x l o 104 (by decide)).trans h.signs).symm
  · exact file_off _ _ _ _ _ (not_exists.mp hit)

structure Returned (y : Frame D) (b : Bank) (f : Flags) (a x l : W) (s : Bool) (w : W) : Prop where
  pc : y.pc = ret D f.kind s
  left : y.stacks 89 = bits a
  node : y.stacks 90 = bits x
  low : y.stacks 91 = bits l
  result : y.stacks 93 = bits w
  reset : ∀ i : Fin k, i.val = 92 ∨ (94 ≤ i.val ∧ i.val ≤ 97) ∨
    (102 ≤ i.val ∧ i.val ≤ 109) → y.stacks i = []
  keep : ∀ i, outer i → y.stacks i = b i

theorem output_at (D : ℕ) (b : Bank) (a x l o c : W) (h : Ready b f c) (s : Bool) (w : W) :
    Returned (output D b f a x l o s w) b f a x l s w := by
  let z := output D b f a x l o s w
  have untouched' (i : Fin k) (hi : ∀ j, port j ≠ i) :
      z.stacks i = (middle D b a x l o).stacks i := file_off _ _ _ _ _ hi
  have read (i : Slot) : z.stacks (port i) = localFile f (.exit s) (stopPoint x s w).2 i :=
    file_at _ _ _ _ _
  refine ⟨rfl,?_,read .x,?_,read .l,?_,?_⟩
  · exact (untouched' 89 (by intro j; cases j <;> decide)).trans (middle_at D b a x l o 0)
  · exact (untouched' 91 (by intro j; cases j <;> decide)).trans (middle_at D b a x l o 2)
  · intro i hi
    by_cases high : 105 ≤ i.val
    · refine (untouched' i ?_).trans ((middle_off D b a x l o i (by omega)).trans
        (h.empty i high (by omega)))
      rintro j rfl
      cases j <;> revert high <;> decide
    have choices : i=92 ∨ i=94 ∨ i=95 ∨ i=96 ∨ i=97 ∨ i=102 ∨ i=103 ∨ i=104 := by
      simp only [Fin.ext_iff]
      change i.val=92 ∨ i.val=94 ∨ i.val=95 ∨ i.val=96 ∨ i.val=97 ∨
        i.val=102 ∨ i.val=103 ∨ i.val=104
      omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact read .old
    · exact read .r
    · exact read .t
    · exact (untouched' 96 (by intro j; cases j <;> decide)).trans (middle_at D b a x l o 7)
    · exact (untouched' 97 (by intro j; cases j <;> decide)).trans (middle_at D b a x l o 8)
    · exact read .c
    · exact read .kind
    · exact read .flag
  · intro i hi
    apply (untouched' i (off _ hi)).trans
    apply ProductBlock.file_off
    rintro j rfl
    have : ((prod D).lane j).val = 89+(0+j.val) := rfl
    unfold outer at hi
    omega

/-! ## Joining exactly at the product exit -/

structure Receipt (P : Host D) (A : Aux D) (b : Bank) (f : Flags)
    (a x l o : W) (n : ℕ) (s : Bool) (w : W) (τ : ℕ → ℕ) : Prop where
  zero : τ 0 = 0
  inc : Charges τ n
  before : ProductCell.firstTicks a x l o ≤ n
  cuts : ∀ i ≤ ProductCell.firstTicks a x l o, ∃ y,
    Steps (prod D) (ProductBlock.attach (prod D) A) (input D b a x l o) y i (τ i)
  split : Steps (prod D) (ProductBlock.attach (prod D) A) (input D b a x l o)
    (middle D b a x l o) (ProductCell.firstTicks a x l o) (τ (ProductCell.firstTicks a x l o))
  after : ∀ i, ProductCell.firstTicks a x l o ≤ i → i ≤ n →
    τ i = τ (ProductCell.firstTicks a x l o) + (i - ProductCell.firstTicks a x l o)
  lower : n ≤ τ n
  upper : τ n ≤ 16*n
  groups_le : (steps P (τ n)).length ≤ 48*n
  run : Interval P (input D b a x l o) (output D b f a x l o s w) (τ n)
  first : ∀ i < τ n, ∀ j t, ((next P)^[i] (input D b a x l o)).pc ≠ ret D j t
  groups : Physical P (input D b a x l o) (output D b f a x l o s w) (τ n)
  result : Returned (output D b f a x l o s w) b f a x l s w

theorem combine (onP : OnProd P A) (put : Installed P) (b : Bank) {a x l o c w : W}
    {s : Bool} (h : Ready b f c) (tail : Chain f (startPoint a x l o c) m (stopPoint x s w)) :
    ∃ τ, Receipt P A b f a x l o (ProductCell.firstTicks a x l o + m) s w τ := by
  let n := ProductCell.firstTicks a x l o
  let mid := middle D b a x l o
  obtain ⟨t,prodSteps,_⟩ := ProductBlock.parallel (prod D) A onP b a x l o
  obtain ⟨σ,h0,hn,hinc,pre⟩ := product_clock prodSteps
  have bound : n ≤ t ∧ t ≤ 16*n := ⟨prodSteps.bounds.1,prodSteps.bounds.2.1⟩
  have endRun := tail.run put mid.stacks
    ((middle_off D b a x l o (rowPort 0) (by decide)).trans h.row)
  unfold mid at endRun
  rw [start_eq _ _ _ _ _ _ _ h] at endRun
  have run := (before_product onP prodSteps).cat endRun
  let τ (i : ℕ) := if i ≤ n then σ i else t+(i-n)
  have after (i : ℕ) (hi : n ≤ i) : τ i = t+(i-n) := by
    unfold τ
    split
    · obtain rfl : i = n := by omega
      simpa using hn
    · rfl
  have split : τ n = t := by simp [τ,hn,n]
  have price : τ (n+m) = t+m := by rw [after _ (by omega),Nat.add_sub_cancel_left]
  have actual : Interval P (input D b a x l o) (output D b f a x l o s w) (τ (n+m)) := by
    rw [price]; exact run
  change ∃ τ, Receipt P A b f a x l o (n+m) s w τ
  refine ⟨τ,by simp [τ,h0],?_,Nat.le_add_right _ _,?_,?_,?_,by omega,by omega,
    by rw [ParallelStore.length]; omega,actual,actual.first,actual.groups,output_at D b a x l o c h s w⟩
  · intro i hi
    by_cases lt : i < n
    · simp only [τ,if_pos lt.le,if_pos (show i+1 ≤ n from lt)]
      exact hinc i lt
    · rw [after i (by omega),after (i+1) (by omega)]
      omega
  · intro i hi
    rw [show τ i = σ i from if_pos hi]
    exact (pre i hi).2
  · rw [show τ (ProductCell.firstTicks a x l o) = t from split]
    exact prodSteps
  · intro i hi _
    rw [show τ (ProductCell.firstTicks a x l o) = t from split]
    exact after i hi

variable {b : Bank} {a l o w : W} {s : Bool} {τ : ℕ → ℕ}

theorem Receipt.each {x : W} (h : Receipt P A b f a x l o n s w τ) (i : ℕ) (hi : i < n) :
    let d := τ (i+1)-τ i
    let start := input D b a x l o
    1 ≤ d ∧ d ≤ 16 ∧ 3 ≤ 3*d ∧ 3*d ≤ 48 ∧
    Physical P ((next P)^[τ i] start) ((next P)^[τ (i+1)] start) d := by
  have inc := h.inc i hi
  have bd (j : ℕ) (hj : i+1 ≤ j) (hjn : j ≤ n) : τ (i+1) ≤ τ j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hsame : i = j
      · rw [hsame]
      exact (ih (by omega) (by omega)).trans (h.inc j hjn).1.le
  have hi' := bd n hi (le_refl n)
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega,(h.run.part inc.1.le hi').groups⟩

/-- Remove a *known* prefix of the same walk. A shorter closing walk
cannot stop in this prefix because all of its transitions are ticks. -/
theorem peel {α : Type} {fetch : α → Request α} {x y z : α}
    (pre : F3CoefficientRun.Walk fetch x m y)
    (all : F3CoefficientRun.Walk fetch x n z) (stop : fetch z = .close z) :
    ∃ r, n = m+r ∧ F3CoefficientRun.Walk fetch y r z := by
  induction pre generalizing n with
  | refl => exact ⟨n,by omega,all⟩
  | next e _ ih =>
    cases all with
    | refl => rw [stop] at e; cases e
    | next e' rest =>
      cases Request.tick.inj (e.symm.trans e')
      obtain ⟨r,eq,h⟩ := ih rest
      exact ⟨r,by omega,h⟩

theorem product_parallel (onP : OnProd P A) (put : Installed P) (base : Bank)
    (h : Ready base plain []) {a x l o w : W}
    (all : F3CoefficientRun.Walk ProductCell.request (ProductCell.start a x l o) n
      (.add a x l (.done false w))) :
    ∃ τ, Receipt P A base plain a x l o n false w τ := by
  obtain ⟨r,rfl,tail⟩ := peel (ProductCell.products a x l o) all rfl
  exact combine onP put base h (prod_chain plain [] tail trivial)

theorem signed_parallel (onP : OnProd P A) (put : Installed P) (base : Bank)
    (f : Flags) (kind : f.kind ≠ 0) {x o c w : W} (h : Ready base f c) {s : Bool}
    (all : F3CoefficientRun.Walk SignedCell.fetch
      (SignedCell.start (shifted f) f.neg f.sign x o (c.map Sym.digit)) n
      (.finish x (.ready s w))) :
    ∃ τ, Receipt P A base f [] x [] o n s w τ := by
  have pre := SignedCell.multiply (shifted f) f.neg f.sign c (ProductCell.products [] x [] o)
  obtain ⟨r,rfl,tail⟩ := peel pre all rfl
  have path := signed_chain f kind tail ⟨rfl,rfl,rfl,trivial⟩
  simp only [signedView,column_digits] at path
  exact combine onP put base h path

/-! Numbers, widths and budgets are consequences for the same calls. -/
open NoPECoefficientDivisionWriteback (num decode)

theorem product_value (onP : OnProd P A) (put : Installed P) (base : Bank)
    (h : Ready base plain []) (a x l o : W) {B F : ℕ}
    (ha : a.length ≤ F) (hx : x.length ≤ F) (hf : F ≤ B)
    (hl : l.length ≤ B) (ho : o.length ≤ B) :
    ∃ n w τ, Receipt P A base plain a x l o n false w τ ∧
      num w = num a * num l + num x * num o ∧
      w.length ≤ max l.length o.length + 2*F + 1 ∧ n ≤ ProductCell.work B ∧
      τ n ≤ 16*ProductCell.work B ∧ (steps P (τ n)).length ≤ 48*ProductCell.work B := by
  obtain ⟨n,w,go,value,width,cap⟩ := ProductCell.run a x l o ha hx hf hl ho
  obtain ⟨τ,paid⟩ := product_parallel onP put base h go
  exact ⟨n,w,τ,paid,value,width,cap,paid.upper.trans (Nat.mul_le_mul_left _ cap),
    paid.groups_le.trans (Nat.mul_le_mul_left _ cap)⟩

theorem signed_value (onP : OnProd P A) (put : Installed P) (base : Bank)
    (f : Flags) (kind : f.kind ≠ 0) (x o c : W) (h : Ready base f c) {B F : ℕ}
    (hx : x.length ≤ F) (hf : F ≤ B) (ho : o.length ≤ B) (hc : c.length ≤ B) :
    ∃ n s w τ, Receipt P A base f [] x [] o n s w τ ∧ SignedCell.Canonical s w ∧
      decode s w = (decode f.sign c + (num x : ℤ)*decode f.neg o) >>>
        (if shifted f then x.length-1 else 0) ∧
      w.length ≤ max o.length c.length + 2*F + 4 ∧ n ≤ SignedCell.budget B ∧
      τ n ≤ 16*SignedCell.budget B ∧ (steps P (τ n)).length ≤ 48*SignedCell.budget B := by
  obtain ⟨n,s,w,go,can,value,width,cap⟩ :=
    SignedCell.run (shifted f) f.neg f.sign x o c hx hf ho hc
  obtain ⟨τ,paid⟩ := signed_parallel onP put base f kind h go
  exact ⟨n,s,w,τ,paid,can,value,width,cap,paid.upper.trans (Nat.mul_le_mul_left _ cap),
    paid.groups_le.trans (Nat.mul_le_mul_left _ cap)⟩

/-! ## Interfaces for the common host -/

theorem untouched_elsewhere (P : Host D) (i : Fin (q D))
    (out : i ≠ (prod D).pc .out) (outside : i.val < D+2^16 ∨ D+2^20 ≤ i.val) :
    (attach P).code i = P.code i := by
  apply untouched
  rintro a rfl
  by_cases h : a = .erase
  · subst a; exact out rfl
  have := label_range D a h
  omega

theorem preserves_product (h : OnProd P A) : OnProd (attach P) A := by
  intro i hi heads
  have out : i ≠ (prod D).pc .out := by
    rintro rfl
    exact ProductBlock.exit_free _ hi
  have := (ranges i).2 hi
  rw [untouched_elsewhere P i out (by omega)]
  exact h i hi heads

theorem Installed.inherit_rows {Q : Host D} (put : Installed P)
    (out : ∀ h : Heads, h (rowPort 0) = none →
      Q.code ((prod D).pc .out) h = P.code ((prod D).pc .out) h)
    (inside : ∀ i : Fin (q D), D+2^16 ≤ i.val → i.val < D+2^20 → Q.code i = P.code i) :
    Installed Q := by
  intro a h ok
  by_cases ha : a = .erase
  · subst a
    exact (out h (ok rfl)).trans (put _ _ ok)
  have l := label_range D a ha
  rw [inside _ l.1 l.2]
  exact put _ _ ok

/-- Start from the actual caller configuration by checking just the
nine operand lanes. All other lanes are taken from that same bank. -/
theorem input_eq (z : Frame D) (a x l o : W) (pc : z.pc = (prod D).pc (ProductBlock.first .ca))
    (read : ∀ i, z.stacks ((prod D).lane i) = bits (ProductBlock.input a x l o i)) :
    input D z.stacks a x l o = z := by
  have eq : ProductBlock.file (prod D) z.stacks (ProductBlock.input a x l o) = z.stacks := by
    funext i
    by_cases hit : ∃ j, (prod D).lane j = i
    · obtain ⟨j,rfl⟩ := hit
      exact (ProductBlock.file_read _ _ _ j).trans (read j).symm
    · exact ProductBlock.file_off _ _ _ _ (not_exists.mp hit)
  simp only [input,ProductBlock.pos,eq,← pc]

end
end Coconut.F3SignedCell
