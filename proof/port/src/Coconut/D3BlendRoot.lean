import Coconut.D3TreePort

/-!
D.1/D.3. Physical addition, truncated subtraction and the digital square
root from D3MomentRecordTape. The quotient runs first, with the original
two ports. The second piece reuses scratch and needs no postcondition on
the divider's scratch. It processes the *padded word*, including all zeros.
The paper's greatest-root specification is already related to this
digit-pair algorithm by Digital.Square.index_eq.
-/

namespace Coconut.ParallelStore.Tree.BR
open C7R6StackTable
open D3MomentRecordTape.Configured D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 1200000
set_option maxRecDepth 9500

variable {q k : ℕ}

/-- X and Y are L and R. T is the reversed blend word, S is the stack
of base-four digits, M and E hold the root and saved remainder. -/
inductive Cell where
  | X | Y | T | S | M | E
  deriving DecidableEq

structure Six (α : Type) where
  x : α
  y : α
  t : α
  s : α
  m : α
  e : α

open Cell

def Six.get {α} (v : Six α) : Cell → α
  | X => v.x
  | Y => v.y
  | T => v.t
  | S => v.s
  | M => v.m
  | E => v.e

def Six.map {α β} (f : α → β) (v : Six α) : Six β :=
  ⟨f v.x,f v.y,f v.t,f v.s,f v.m,f v.e⟩

theorem Six.get_map {α β} (f : α → β) (v : Six α) (i : Cell) :
    (v.map f).get i = f (v.get i) := by cases i <;> rfl

abbrev Tape := List (Fin 4)
abbrev Store := Six Tape
abbrev Look := Six (Option (Fin 4))

/-- Literal lengths are bounded syntactically, also for malformed heads. -/
inductive Op where
  | nil
  | copy (a : Cell)
  | pop (a : Cell)
  | push (d : Fin 4) (a : Cell)
  | two (d e : Fin 4) (a : Cell)

def Op.eval (b : Store) : Op → Tape
  | .nil => []
  | .copy i => b.get i
  | .pop i => (b.get i).tail
  | .push d i => d :: b.get i
  | .two d e i => d :: e :: b.get i

def Op.edit (p : Cell → Fin k) : Op → Edit 4 k
  | .nil => ⟨[],.empty⟩
  | .copy i => ⟨[],.copy (p i)⟩
  | .pop i => ⟨[],.tail (p i)⟩
  | .push d i => ⟨[d],.copy (p i)⟩
  | .two d e i => ⟨[d,e],.copy (p i)⟩

/-- ack consumes the emptiness test of the *completed* subtraction.
Only the low digit of a partially collected pair is stored in control. -/
inductive Label where
  | scan (sub carry : Bool)
  | back (discard : Bool)
  | ack
  | init
  | low
  | high (l : Bool)
  | read
  | wipe
  deriving DecidableEq, Fintype

abbrev RowSpec := Option Label × Six Op
abbrev View := Option Label × Store

def digitBits (i : Fin 4) : Bool × Bool :=
  (decide (i = 1 ∨ i = 3), decide (i = 2 ∨ i = 3))

@[simp] theorem digitBits_digit (d : Bool × Bool) : digitBits (Collect.digit d) = d := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> rfl

open Collect (bit get digit)

/-- The same scan and back rows service standalone gates and trial
subtraction. No word length or future observation is used. -/
def rule (sqrt : Bool) : Label → Look → RowSpec
  | .scan n c,h =>
    if h.x = none ∧ h.y = none then
      (some (.back (n && c)),⟨.nil,.nil,.push (bit c) T,.copy S,.copy M,.copy E⟩)
    else
      let a := get h.x
      let b := get h.y
      (some (.scan n (Series.carry n a b c)),
        ⟨.pop X,.pop Y,.push (bit (Series.bit a b c)) T,.copy S,.copy M,.copy E⟩)
  | .back discard,h =>
    match h.t with
    | none => (some .ack,⟨.copy X,.nil,.nil,.copy S,.copy M,.copy E⟩)
    | some a => (some (.back discard),
        ⟨if discard then .copy X else .push a X,.nil,.pop T,.copy S,.copy M,.copy E⟩)
  | .ack,h =>
    if sqrt then
      if h.x = none then
        (some .read,⟨.nil,.nil,.nil,.copy S,.push 0 M,.copy E⟩)
      else
        (some .read,⟨.nil,.nil,.nil,.copy S,.push 1 M,.copy X⟩)
    else (none,⟨.copy X,.nil,.nil,.nil,.nil,.nil⟩)
  | .init,_ => (some .low,⟨.copy X,.nil,.nil,.nil,.nil,.nil⟩)
  | .low,h =>
    match h.x with
    | none => (some .read,⟨.nil,.nil,.nil,.copy S,.nil,.nil⟩)
    | some a => (some (.high (get (some a))),⟨.pop X,.nil,.nil,.copy S,.nil,.nil⟩)
  | .high l,h =>
    (some .low,⟨.pop X,.nil,.nil,.push (digit (l,get h.x)) S,.nil,.nil⟩)
  | .read,h =>
    match h.s with
    | none => (some .wipe,⟨.nil,.nil,.nil,.nil,.copy M,.copy E⟩)
    | some a =>
      let d := digitBits a
      let x := Op.two (bit d.1) (bit d.2) E
      (some (.scan true false),⟨x,.two 1 0 M,.nil,.pop S,.copy M,x⟩)
  | .wipe,h =>
    if h.e = none then (none,⟨.copy M,.nil,.nil,.nil,.nil,.nil⟩)
    else (some .wipe,⟨.nil,.nil,.nil,.nil,.copy M,.pop E⟩)

def fire (sqrt : Bool) (l : Label) (v : Store) : View :=
  let a := rule sqrt l (v.map List.head?)
  (a.1,a.2.map (Op.eval v))

/-- A finite path certificate. Each cons corresponds to exactly one
installed row. There is no transition out of the return address. -/
inductive Path (sqrt : Bool) : View → View → ℕ → Prop
  | refl (x) : Path sqrt x x 0
  | cons {l v y n} : Path sqrt (fire sqrt l v) y n → Path sqrt (some l,v) y (n+1)

theorem Path.cat {u : Bool} {x y z : View} {a b : ℕ}
    (f : Path u x y a) (g : Path u y z b) : Path u x z (a+b) := by
  induction f with
  | refl => simpa using g
  | cons _ ih => rw [Nat.succ_add]; exact .cons (ih g)

theorem single (u : Bool) (l : Label) (v : Store) :
    Path u (some l,v) (fire u l v) 1 := .cons (.refl _)

/-- Transport a first run without padding its physical duration. -/
theorem simulate {α : Type} {f : α → α} {stop : α → Bool} {u : Bool}
    (v : α → View)
    (step : ∀ a, stop a = false → ∃ d, 0 < d ∧ d ≤ 2 ∧ Path u (v a) (v (f a)) d)
    {a b t} (run : First f stop a t b) :
    ∃ d, d ≤ 2*t ∧ Path u (v a) (v b) d := by
  induction t generalizing a with
  | zero =>
    have e : a = b := run.1
    subst b
    exact ⟨0,le_rfl,.refl _⟩
  | succ t ih =>
    obtain ⟨d,_,hd,p⟩ := step a (run.2.2 0 (Nat.succ_pos _))
    have tail : First f stop (f a) t b := by
      refine ⟨by rw [← Function.iterate_succ_apply]; exact run.1,run.2.1,?_⟩
      intro j hj
      rw [← Function.iterate_succ_apply]
      exact run.2.2 _ (Nat.succ_lt_succ hj)
    obtain ⟨e,he,r⟩ := ih tail
    exact ⟨d+e,by omega,p.cat r⟩

@[simp] theorem enc_nil : enc [] = [] := rfl
@[simp] theorem enc_cons (a : Bool) (w : Word) : enc (a::w) = bit a :: enc w := rfl

def bv (s m e : Tape) : Blend → View
  | .scan n c x y r => (some (.scan n c),⟨enc x,enc y,enc r,s,m,e⟩)
  | .back b r z => (some (.back b),⟨enc z,[],enc r,s,m,e⟩)
  | .halt z => (some .ack,⟨enc z,[],[],s,m,e⟩)

theorem blend_step (u : Bool) (s m e : Tape) (a : Blend) (h : blended a = false) :
    ∃ d, 0 < d ∧ d ≤ 2 ∧ Path u (bv s m e a) (bv s m e (blendStep a)) d := by
  refine ⟨1,by decide,by decide,?_⟩
  cases a with
  | halt => contradiction
  | scan n c x y r =>
    cases x <;> cases y <;> apply Path.cons <;>
      simp [bv,blendStep,fire,rule,Six.map,Op.eval,Six.get,Collect.gets,
        show get none = false from rfl] <;> exact .refl _
  | back b r z =>
    cases r <;> cases b <;> exact .cons (.refl _)

def sv : Square.PC → View
  | .collect x s => (some .low,⟨enc x,[],[],s.map digit,[],[]⟩)
  | .read s m e => (some .read,⟨[],[],[],s.map digit,enc m,enc e⟩)
  | .trial s m e a => bv (s.map digit) (enc m) (enc e) a
  | .wipe m e => (some .wipe,⟨[],[],[],[],enc m,enc e⟩)
  | .halt m => (none,⟨enc m,[],[],[],[],[]⟩)

/-- The first row saves the low bit in a label. The second pops the high
bit (even on an empty tail) and prepends the same digit as Collect.put. -/
theorem pair_step (l : Bool) (w : Word) (s : Square.Digits) :
    Path true (sv (.collect (l::w) s))
      (sv (.collect w.tail (Collect.put (l::w) s))) 2 := by
  cases w with
  | nil => cases l <;> exact .cons (.cons (.refl _))
  | cons h w => cases l <;> cases h <;> exact .cons (.cons (.refl _))

theorem square_step (a : Square.PC) (h : Square.done a = false) :
    ∃ d, 0 < d ∧ d ≤ 2 ∧ Path true (sv a) (sv (Square.step a)) d := by
  cases a with
  | halt => contradiction
  | collect w s =>
    cases w with
    | nil => exact ⟨1,by decide,by decide,.cons (.refl _)⟩
    | cons l w =>
      refine ⟨2,by decide,by decide,?_⟩
      cases w <;> exact pair_step l _ s
  | read s m e =>
    refine ⟨1,by decide,by decide,?_⟩
    cases s with
    | nil => exact .cons (.refl _)
    | cons d s =>
      apply Path.cons
      simp only [Square.step,sv,bv,fire,rule,Six.map,List.map_cons,List.head?_cons,
        digitBits_digit,Op.eval,Six.get,List.tail_cons,Square.next,Square.test,enc_cons]
      exact .refl _
  | trial s m e a =>
    cases a with
    | halt z =>
      refine ⟨1,by decide,by decide,?_⟩
      cases z <;> exact .cons (.refl _)
    | scan n c x y r => exact blend_step true _ _ _ (.scan n c x y r) rfl
    | back b r z => exact blend_step true _ _ _ (.back b r z) rfl
  | wipe m e =>
    refine ⟨1,by decide,by decide,?_⟩
    cases e <;> exact .cons (.refl _)

def result (z : Word) : View := (none,⟨enc z,[],[],[],[],[]⟩)

theorem blend_path {n : Bool} {x y z : Word} {t : ℕ} (h : (blend n).Runs (x,y) t z) :
    ∃ d, 0 < d ∧ d ≤ 2*(t+1) ∧
      Path false (some (.scan n false),⟨enc x,enc y,[],[],[],[]⟩) (result z) d := by
  obtain ⟨a,r,out⟩ := h
  change Blend at a
  change First blendStep blended (.scan n false x y []) t a at r
  obtain ⟨d,le,p⟩ := simulate (bv [] [] []) (blend_step false [] [] []) r
  have ha := r.2.1
  cases a with
  | scan | back => contradiction
  | halt w =>
    change w = z at out
    subst w
    have last : Path false (bv [] [] [] (.halt z)) (result z) 1 := .cons (.refl _)
    exact ⟨d+1,by omega,by omega,p.cat last⟩

theorem square_path {x z : Word} {t : ℕ} (h : Square.machine.Runs x t z)
    (y r s m e : Tape) :
    ∃ d, 0 < d ∧ d ≤ 2*(t+1) ∧
      Path true (some .init,⟨enc x,y,r,s,m,e⟩) (result z) d := by
  obtain ⟨a,rn,out⟩ := h
  change Square.PC at a
  change First Square.step Square.done (.collect x []) t a at rn
  obtain ⟨d,le,p⟩ := simulate sv square_step rn
  have ha := rn.2.1
  cases a with
  | collect | read | trial | wipe => contradiction
  | halt w =>
    change w = z at out
    subst w
    exact ⟨d+1,by omega,by omega,.cons p⟩

/-! Installation on the host's label and stack injections. -/

/-- Only the first four private addresses are used after division. The
argument is the same thirteen-slot injection required by the divider. -/
structure Space (D : Ports k) where
  port : Fin 13 ↪ Fin k
  left : ∀ i, port i ≠ D.L
  right : ∀ i, port i ≠ D.R
  free : ∀ i, ¬ D.protect (port i)

namespace Space
variable {D : Ports k} (B : Space D)

def addr : Cell → Fin k
  | X => D.L
  | Y => D.R
  | T => B.port 0
  | S => B.port 1
  | M => B.port 2
  | E => B.port 3

theorem inj : Function.Injective B.addr := by
  intro i j
  cases i <;> cases j <;>
    simp [addr,D.distinct,Ne.symm D.distinct,B.left,B.right,
      fun i => Ne.symm (B.left i),fun i => Ne.symm (B.right i),B.port.injective.eq_iff]

theorem outside (i : Cell) : ¬ D.protect (B.addr i) := by
  cases i <;> first | exact D.left_free | exact D.right_free | exact B.free _

def fetch {α} (h : Fin k → α) : Six α :=
  ⟨h D.L,h D.R,h (B.port 0),h (B.port 1),h (B.port 2),h (B.port 3)⟩

theorem fetch_get {α} (h : Fin k → α) (i : Cell) :
    (B.fetch h).get i = h (B.addr i) := by cases i <;> rfl

theorem eval_edit (op : Op) (b : Bits k) :
    (op.edit B.addr).read b = op.eval (B.fetch b) := by
  cases op <;> simp [Op.edit,Edit.read,Origin.read,Op.eval,fetch_get]

noncomputable def write (v : Six Op) (j : Fin k) : Edit 4 k := by
  classical
  exact if h : ∃ i, B.addr i = j then (v.get h.choose).edit B.addr else ⟨[],.copy j⟩

theorem write_size (v : Six Op) (j : Fin k) : (B.write v j).front.length ≤ 2 := by
  unfold write
  split
  · rename_i a
    cases v.get a.choose <;> simp [Op.edit]
  · exact Nat.zero_le _

theorem on_port (v : Six Op) (i : Cell) :
    B.write v (B.addr i) = (v.get i).edit B.addr := by
  have h : ∃ r, B.addr r = B.addr i := ⟨i,rfl⟩
  rw [write,dif_pos h,B.inj h.choose_spec]

theorem hold (v : Six Op) (j : Fin k) (h : D.protect j) (b : Bits k) :
    (B.write v j).read b = b j := by
  have off : ¬∃ i, B.addr i = j := by
    rintro ⟨i,rfl⟩
    exact B.outside i h
  rw [write,dif_neg off]
  rfl

theorem fetch_write (v : Six Op) (b : Bits k) :
    B.fetch (fun j => (B.write v j).read b) = v.map (Op.eval (B.fetch b)) := by
  have h (i : Cell) :
      (B.fetch (fun j => (B.write v j).read b)).get i =
        (v.map (Op.eval (B.fetch b))).get i := by
    rw [fetch_get,Six.get_map,on_port,eval_edit]
  exact congrArg₆_mk h
where
  congrArg₆_mk {a c : Store} (f : ∀ i, a.get i = c.get i) : a = c := by
    cases a
    cases c
    have hz := And.intro (f X) (And.intro (f Y) (And.intro (f T) (And.intro (f S) (And.intro (f M) (f E)))))
    simp only [Six.get] at hz
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := hz
    rfl

def count := Fintype.card Label
noncomputable def index : Label ≃ Fin count := Fintype.equivFin _

noncomputable def address (pc : Fin count ↪ Fin q) (ret : Fin q) : Option Label → Fin q
  | none => ret
  | some l => pc (index l)

noncomputable def table (q : ℕ) (u : Bool) (l : Label) : Piece q k where
  count := count
  start := index l
  row pc ret i h :=
    let a := rule u (index.symm i) (B.fetch h)
    ⟨address pc ret a.1,B.write a.2⟩

theorem small (q : ℕ) (u : Bool) (l : Label) : (B.table q u l).Small 2 :=
  fun _ _ _ _ _ => B.write_size _ _

variable {P : Code q k} {u : Bool} {start : Label}
  {pc : Fin count ↪ Fin q} {ret : Fin q}

theorem execute (inst : ((B.table q u start).block pc ret).Installed P)
    {a z : View} {t : ℕ} (p : Path u a z t)
    (b : Bits k) (hb : B.fetch b = a.2) :
    ∃ w, B.fetch w = z.2 ∧ Trace P (Set.range pc) D.protect
      ⟨address pc ret a.1,b⟩ ⟨address pc ret z.1,w⟩ t := by
  induction p generalizing b with
  | refl x =>
    exact ⟨b,hb,rfl,fun i hi => (Nat.not_lt_zero _ hi).elim,by
      intro i hi j _
      obtain rfl := Nat.eq_zero_of_le_zero hi
      rfl⟩
  | @cons l v y n _ ih =>
    change B.fetch b = v at hb
    let a := rule u l (v.map List.head?)
    let w : Bits k := fun j => (B.write a.2 j).read b
    have hw : B.fetch w = (fire u l v).2 := by
      dsimp only [w,fire]
      rw [fetch_write,hb]
    have headEq : B.fetch (eyes b) = v.map List.head? := by rw [← hb]; rfl
    have step := Block.execute _ inst (index l) b
    simp only [Piece.block,table,Equiv.symm_apply_apply,headEq] at step
    have tr : Trace P (Set.range pc) D.protect ⟨pc (index l),b⟩
        ⟨address pc ret (fire u l v).1,w⟩ 1 :=
      Trace.one step.1 step.2 ⟨index l,rfl⟩ (fun j hj => B.hold a.2 j hj b)
    obtain ⟨c,hc,t'⟩ := ih w hw
    refine ⟨c,hc,?_⟩
    rw [Nat.add_comm]
    exact tr.cat t'

theorem init_fetch {b : Bits k} {x y : Word} (fresh : D.fresh b)
    (left : b D.L = enc x) (right : b D.R = enc y) :
    B.fetch b = ⟨enc x,enc y,[],[],[],[]⟩ := by
  have empty (i) : b (B.port i) = [] := fresh _ (B.free i) (B.left i) (B.right i)
  simp only [fetch,left,right,empty]

end Space

variable {D : Ports k} (B : Space D)

def blendGate : Bool → Gate
  | false => .plus
  | true => .minus

theorem apply_blend (n : Bool) : (blendGate n).apply = blend n := by cases n <;> rfl

theorem blend_core (q : ℕ) (n : Bool) :
    D.Core (blendGate n) (B.table q false (.scan n false)) 2 := by
  intro x y z t _ run P pc ret _ inst b fresh left right
  rw [apply_blend] at run
  obtain ⟨d,pos,le,p⟩ := blend_path run
  obtain ⟨w,hw,tr⟩ := B.execute (start := .scan n false) inst p b (B.init_fetch fresh left right)
  exact ⟨d,w,pos,le,congrArg Six.x hw,tr⟩

noncomputable def blend_piece (q : ℕ) (n : Bool) :
    Ports.Primitive D q (blendGate n) 2 2 :=
  ⟨B.table q false (.scan n false),B.small _ _ _,blend_core B q n⟩

noncomputable def plus (q : ℕ) : Ports.Primitive D q .plus 2 2 := blend_piece B q false
noncomputable def minus (q : ℕ) : Ports.Primitive D q .minus 2 2 := blend_piece B q true

/-- The first square row discards all six local contents except the left
word. No right or private stack is assumed empty at the quotient return. -/
theorem square_piece (q : ℕ) {x z : Word} {t : ℕ}
    (h : Square.machine.Runs x t z) (b : Bits k) (left : b D.L = enc x) :
    (B.table q true .init).Acts 2 (t+1) D.protect b (fun w => w D.L = enc z) := by
  intro P pc ret inst
  obtain ⟨d,pos,le,p⟩ := square_path h (b D.R) (b (B.port 0)) (b (B.port 1))
    (b (B.port 2)) (b (B.port 3))
  obtain ⟨w,hw,tr⟩ := B.execute (start := .init) inst p b (by
    change B.fetch b = ⟨enc x,_,_,_,_,_⟩
    rw [← left]
    rfl)
  exact ⟨d,w,pos,le,congrArg Six.x hw,tr⟩

/-- Recover the exact first-run witness by determinism, including its
duration. Equality of decoded natural numbers would not suffice here. -/
theorem unique_run {X Y : Type} {f : Box X Y} {a : X} {b c : Y} {i j : ℕ}
    (h : f.Runs a i b) (r : f.Runs a j c) : i = j ∧ b = c := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := r
  have e : i = j := le_antisymm
    (hs.lower (by rw [hv.1,hv.2.1])) (hv.lower (by rw [hs.1,hs.2.1]))
  subst j
  exact ⟨rfl,congrArg f.out (hs.1.symm.trans hv.1)⟩

theorem split_root {x y z : Word} {t : ℕ} (hy : Gate.root.valid (F4ReciprocalBitStream.valueLE y))
    (hr : Gate.root.apply.Runs (x,y) t z) :
    ∃ u v a, t = u+(v+1) ∧ (Gate.divide false).apply.Runs (x,y) u a ∧
      Square.machine.Runs a v z := by
  obtain ⟨u,a,_,ha,_,_⟩ := TapeDiv.quotient_runs false x y hy
  obtain ⟨v,w,_,hw,_,_⟩ := Square.runs a
  change Square.root.Runs _ _ _ at hr
  obtain ⟨time,out⟩ := unique_run hr (ha.chain hw)
  subst w
  exact ⟨u,v,a,time,ha,hw⟩

/-- The first subprogram is installed at the original call site and uses
the original freshness witness. Its return label enters the square table. -/
theorem root_core (Q : Ports.Primitive D q (.divide false) 32 1) :
    D.Core .root (Q.code.join (B.table q true .init)) 32 := by
  intro x y z t valid run P pc ret _ inst b fresh left right
  obtain ⟨u,v,a,rfl,hq,hs⟩ := split_root valid run
  let g := B.table q true .init
  obtain ⟨qi,si⟩ := Piece.split Q.code g pc ret inst
  have sep (i : Fin Q.code.count) :
      (Piece.li.trans pc) i ≠ pc (Piece.ri g.start) := by
    intro he
    have eq := pc.injective he
    have bad : (Sum.inl i : Fin Q.code.count ⊕ Fin g.count) = Sum.inr g.start := finSumFinEquiv.injective eq
    cases bad
  obtain ⟨d,w,pd,hd,hw,tq⟩ := Q.runs x y a u valid hq P _ _ sep qi b fresh left right
  obtain ⟨e,c,pe,he,hc,ts⟩ := square_piece B q hs w hw P _ _ si
  have lift {n m : ℕ} (i : Fin n ↪ Fin m) (j : Fin m ↪ Fin q) :
      ∀ a, a ∈ Set.range (i.trans j) → a ∈ Set.range j := by
    rintro _ ⟨l,rfl⟩
    exact ⟨i l,rfl⟩
  refine ⟨d+e,c,by omega,by omega,hc,?_⟩
  exact (tq.mono (lift Piece.li pc) (fun _ h => h)).cat
    (ts.mono (lift Piece.ri pc) (fun _ h => h))

noncomputable def root (Q : Ports.Primitive D q (.divide false) 32 1) :
    Ports.Primitive D q .root 32 2 :=
  ⟨Q.code.join (B.table q true .init),
   Piece.small _ _ (fun pc ret i h j => (Q.small pc ret i h j).trans (by decide))
     (B.small q true .init),root_core B Q⟩

theorem plus_count (q : ℕ) : (plus B q).code.count = Space.count := rfl
theorem minus_count (q : ℕ) : (minus B q).code.count = Space.count := rfl
theorem square_count (q : ℕ) : (B.table q true .init).count = Space.count := rfl

theorem root_count {n : ℕ} (Q : Ports.Primitive D q (.divide false) 32 1)
    (h : Q.code.count = n) : (root B Q).code.count = n + Space.count :=
  congrArg (fun i => i+Space.count) h

open F4ReciprocalBitStream (valueLE)

theorem zero_word (x : Word) (h : valueLE x = 0) :
    x = List.replicate x.length false := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    cases a <;> simp [valueLE] at h
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (List.cons false) (ih (by omega))

/-- Underflow is the *only* empty result. In particular successful equality
is not the empty encoding of zero: it includes the final false carry. -/
theorem minus_words {x y z : Word} {t : ℕ}
    (run : Gate.minus.apply.Runs (x,y) t z) :
    (z = [] ↔ valueLE x < valueLE y) ∧
    (valueLE x = valueLE y →
      z = List.replicate (max x.length y.length + 1) false) := by
  let n := max x.length y.length
  obtain ⟨b,w,len,eq,r⟩ := blend_scan true false x y []
  have path : (blend true).Runs (x,y) (n+(0+n)+3)
      (if true && b then [] else w ++ [b]) := ⟨_,r,rfl⟩
  change (blend true).Runs _ _ _ at run
  obtain ⟨_,rfl⟩ := unique_run run path
  have lt : (valueLE w : ℤ) < 2^n := by
    have t := word_lt w
    rw [len] at t
    dsimp only [n]
    exact_mod_cast t
  change w.length = n at len
  change (valueLE w : ℤ) + 2^n * _ = _ at eq
  cases b
  · simp [Series.sign] at eq
    constructor
    · simp; omega
    · intro same
      have hz : valueLE (w ++ [false]) = 0 := by rw [append_high]; simp; omega
      have out := zero_word _ hz
      rw [List.length_append,len,List.length_singleton] at out
      exact out
  · simp [Series.sign] at eq
    constructor
    · simp only [Bool.and_self,if_true,true_iff]
      omega
    · intro same
      omega

theorem earliest {P : Code q k} {n : ℕ} {pc : Fin n ↪ Fin q} {ret : Fin q}
    {J : Fin k → Prop} {x y : State q k} {d : ℕ}
    (sep : ∀ i,pc i ≠ ret) (tr : Trace P (Set.range pc) J x y d) :
    ∀ i < d, ((ParallelStore.next P)^[i] x).pc ≠ ret := by
  intro i hi
  obtain ⟨l,h⟩ := (tr.mid i hi).1
  exact fun he => sep l (h.trans he)

theorem label_count : Space.count = 13 := by decide

/-- Optional uniform time factor for consumers installing all gates. -/
noncomputable def addSub (q : ℕ) (n : Bool) :
    Ports.Primitive D q (blendGate n) 32 2 where
  code := (blend_piece B q n).code
  small := (blend_piece B q n).small
  runs := by
    intro x y z t valid run P pc ret sep inst b fresh hx hy
    obtain ⟨d,w,pos,le,out,tr⟩ :=
      (blend_piece B q n).runs x y z t valid run P pc ret sep inst b fresh hx hy
    exact ⟨d,w,pos,by omega,out,tr⟩

theorem addSub_count (q : ℕ) (n : Bool) : (addSub B q n).code.count = 13 := label_count

theorem root_labels (Q : Ports.Primitive D q (.divide false) 32 1) :
    (root B Q).code.count = Q.code.count + 13 :=
  congrArg (Nat.add Q.code.count) label_count

end Coconut.ParallelStore.Tree.BR
