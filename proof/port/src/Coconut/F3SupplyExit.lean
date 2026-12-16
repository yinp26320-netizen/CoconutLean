import Coconut.F3CoefficientRun

/-!
F.3, final Supply segment. The caller has already taken the last .head
transition. The two unary reads use disjoint copies of the FrameTable
control on the same four stacks. Both saved frames remain untouched.
The three low zeros take two table rows. The last merge tick publishes
the new ready word w, accumulator x and row counter m, in Release order.
All three sources are read before stack 154 is reused for the counter.
-/

namespace Coconut.F3CoefficientRun.SupplyExit
open FrontSpace (Host q k)
open C7R6StackTable (Config halted pack stack regIndex data carrier values)
open ParallelStore (RuleX Edit Bank Short)
open ProductCell (Word)
open Inlet (Tape)
open F4EncodedPopGate (glyph)
open F4ReciprocalBitStream (frame)
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev Buf := Bank 4 k
abbrev Head := Fin k → Option (Fin 4)
abbrev Row (D : ℕ) := RuleX (q D) 4 k
abbrev State (D : ℕ) := Config (q D) 4 k
abbrev Edit4 := Edit 4 k
variable {D : ℕ}

inductive Label where
  | clear
  | pad
  | merge
  | read (acc : Bool) (t : FrameTable.Tag)
  deriving DecidableEq

def offset : Label → ℕ
  | .clear => 0
  | .pad => 1
  | .merge => 2
  | .read false t => 3 + (FrameTable.tagIndex t).val
  | .read true t => 22 + (FrameTable.tagIndex t).val

theorem offset_bound (l : Label) : offset l < 41 := by
  cases l with
  | read a t => cases a <;> simp only [offset] <;> omega
  | _ => decide

theorem offset_inj : Function.Injective offset := by
  rintro (_|_|_|⟨a,t⟩) (_|_|_|⟨b,u⟩) h <;>
    try cases a
  all_goals try cases b
  all_goals simp only [offset] at h
  all_goals first | rfl | omega | exact congrArg _ (FrameTable.tagIndex.injective
    (Fin.ext (by omega)))

def pc (D : ℕ) (z : Bool) (l : Label) : Fin (q D) :=
  ⟨D + 2^21 + 2*offset l + z.toNat,by
    have := offset_bound l
    unfold FrontSpace.q
    cases z <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega⟩

def Inside (D : ℕ) (i : Fin (q D)) := D+2^21 ≤ i.val ∧ i.val < D+2^22

theorem inside (D : ℕ) (z : Bool) (l : Label) : Inside D (pc D z l) := by
  have := offset_bound l
  unfold Inside pc
  cases z <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem pc_inj {z s : Bool} {l r : Label} (h : pc D z l = pc D s r) :
    z=s ∧ l=r := by
  have e := congrArg Fin.val h
  suffices z=s ∧ offset l=offset r from ⟨this.1,offset_inj this.2⟩
  cases z <;> cases s <;> simp [pc] at e ⊢ <;> omega

theorem entry_pc (D : ℕ) (z : Bool) : (pc D z .clear).val = D+2^21+z.toNat := by
  simp [pc,offset]

theorem away {i : Fin (q D)} (h : Inside D i) (z : Bool) :
    i ≠ (FrontSpace.exit D).tag z := by
  rintro rfl
  have e := h.1
  change D+2^21 ≤ D+2+(if z then 1 else 0) at e
  split at e <;> omega

def site (D : ℕ) (z a : Bool) : FrameTable.Site (q D) k where
  loc := (FrontSpace.frame D).loc
  tag := ⟨fun t => pc D z (.read a t),by
    intro i j e
    exact (Label.read.inj (pc_inj e).2).2⟩

def resultPort (s : Bool) : Fin k := if s then 101 else 100

def Outside (i : Fin k) : Prop :=
  i ≠ 8 ∧ i ≠ 136 ∧ i ≠ 169 ∧ i ≠ 98 ∧ i ≠ 99 ∧ i ≠ 100 ∧ i ≠ 101 ∧
    i ≠ 137 ∧ i ≠ 152 ∧ i ≠ 153 ∧ i ≠ 154

def keep (i : Fin k) : Edit4 := ⟨[],.copy i⟩
def empty : Edit4 := ⟨[],.empty⟩
def pop (r : Fin k) (i : Fin k) : Edit4 :=
  if i=r then ⟨[],.tail r⟩ else keep i

def reset (i : Fin k) : Edit4 :=
  if i=98 ∨ i=99 ∨ i=100 ∨ i=101 then empty else keep i

def beginCoeff (i : Fin k) : Edit4 :=
  if i=98 then keep 133 else reset i

def saveCoeff (s : Bool) (i : Fin k) : Edit4 :=
  if i=137 then ⟨[0,0],.copy (resultPort s)⟩
  else if i=98 then keep 134 else reset i

def third (i : Fin k) : Edit4 := if i=137 then ⟨[0],.copy 137⟩ else keep i

def saveAcc (s : Bool) (i : Fin k) : Edit4 :=
  if i=154 then keep (resultPort s) else reset i

def slide (i : Fin k) : Edit4 :=
  if i=154 then ⟨[0],.copy 154⟩ else pop 137 i

def publish (i : Fin k) : Edit4 :=
  if i=152 then keep 154 else if i=153 then keep 131 else if i=154 then keep 132 else keep i

def reader (D : ℕ) (z a : Bool) (t : FrameTable.Tag) (h : Head) : Row D :=
  let r := FrameTable.rule (site D z a) t h
  ⟨r.pc,fun i => Edit.old i (r.actions i)⟩

def row (D : ℕ) (z : Bool) : Label → Head → Row D
  | .clear,h =>
    if (h 8).isSome then ⟨pc D z .clear,pop 8⟩
    else if (h 136).isSome then ⟨pc D z .clear,pop 136⟩
    else if (h 169).isSome then ⟨pc D z .clear,pop 169⟩
    else ⟨pc D z (.read false (.start true)),beginCoeff⟩
  | .pad,_ => ⟨pc D z (.read true (.start true)),third⟩
  | .merge,h =>
    if (h 137).isSome then ⟨pc D z .merge,slide⟩
    else ⟨(FrontSpace.exit D).tag z,publish⟩
  | .read false (.exit s),_ => ⟨pc D z .pad,saveCoeff s⟩
  | .read true (.exit s),_ => ⟨pc D z .merge,saveAcc s⟩
  | .read a t,h => reader D z a t h

def Installed (P : Host D) := ∀ z l h, P.code (pc D z l) h = some (row D z l h)

def install (P : Host D) : Host D := by
  classical
  exact ⟨fun i h => if e : ∃ l : Bool × Label, pc D l.1 l.2 = i then
    some (row D e.choose.1 e.choose.2 h) else P.code i h⟩

theorem installed (P : Host D) : Installed (install P) := by
  intro z l h
  have e : ∃ a : Bool × Label, pc D a.1 a.2 = pc D z l := ⟨(z,l),rfl⟩
  obtain ⟨a,b⟩ := pc_inj e.choose_spec
  simp only [install,dif_pos e,a,b]

theorem outside (P : Host D) {i : Fin (q D)} (h : ¬Inside D i) :
    (install P).code i = P.code i := by
  have e : ¬∃ a : Bool × Label, pc D a.1 a.2 = i := by
    rintro ⟨a,rfl⟩
    exact h (inside _ _ _)
  funext
  simp only [install,dif_neg e]

theorem mounted {P : Host D} (hp : Installed P) (A : FrontSpace.Aux D) :
    Installed (FrontSpace.mount P A) := by
  intro z l h
  rw [FrontSpace.outside P A _ (Or.inr (by have := (inside D z l).1; omega)),hp]

theorem reader_small (z a : Bool) (t : FrameTable.Tag) (h : Head) (i : Fin k) :
    ((reader D z a t h).write i).front.length ≤ 2 := by
  unfold reader
  dsimp only
  cases (FrameTable.rule (site D z a) t h).actions i <;> simp [Edit.old]

theorem row_small (z : Bool) (l : Label) (h : Head) (i : Fin k) :
    ((row D z l h).write i).front.length ≤ 2 := by
  cases l with
  | read a t =>
    cases t <;> cases a <;> first | exact reader_small _ _ _ _ _ | skip
    all_goals
      simp only [row,saveCoeff,saveAcc,reset,keep,empty]
      split_ifs <;> simp
  | clear | pad | merge =>
    simp only [row]
    (try split_ifs) <;> simp only [pop,beginCoeff,reset,third,slide,publish,empty,keep] <;>
      split_ifs <;> simp

theorem short {P : Host D} {H : ℕ} (h : Short P H) : Short (install P) (max 2 H) := by
  classical
  intro b i
  by_cases found : ∃ l : Bool × Label, pc D l.1 l.2 = b.1
  · obtain ⟨⟨z,l⟩,e⟩ := found
    change pc D z l = _ at e
    unfold ParallelStore.edit ParallelStore.decode
    rw [← e,installed P z l]
    exact (row_small (D:=D) z l (fun j => finSuccEquiv 4 (b.2 j)) i).trans (le_max_left _ _)
  · have eq : (install P).code b.1 = P.code b.1 := by
      funext
      simp only [install,dif_neg found]
    unfold ParallelStore.edit ParallelStore.decode
    rw [eq]
    exact (h b i).trans (le_max_right _ _)

def loc := (FrontSpace.frame 0).loc

theorem off_loc {i : Fin k} (h : Outside i) : ∀ j, i ≠ loc j := by
  obtain ⟨_,_,_,a,b,c,d,_⟩ := h
  intro j
  fin_cases j
  · exact a
  · exact b
  · exact c
  · exact d

theorem reader_keep (z a : Bool) (t : FrameTable.Tag) (h : Head) {i : Fin k}
    (off : ∀ j, i ≠ loc j) : (reader D z a t h).write i = keep i := by
  simp only [reader,FrameTable.rule]
  rw [FrameTable.other (site D z a) _ _ off]
  rfl

theorem row_keep (z : Bool) (l : Label) (h : Head) {i : Fin k} (off : Outside i) :
    (row D z l h).write i = keep i := by
  have os := off_loc off
  obtain ⟨a,b,c,d,e,f,g,r,s,t,j⟩ := off
  cases l with
  | read mode tag =>
    cases tag <;> cases mode <;> first | exact reader_keep _ _ _ _ os | skip
    all_goals simp [row,saveCoeff,saveAcc,reset,r,j,d,e,f,g]
  | clear | pad | merge =>
    simp only [row]
    (try split_ifs) <;> simp [beginCoeff,pop,reset,third,slide,publish,a,b,c,d,e,f,g,r,s,t,j]

def heads (b : Buf) : Head := fun i => (b i).head?
def write (b : Buf) (r : Fin k → Edit4) : Buf := fun i => (r i).read b

structure Edge (P : Host D) (x y : State D) : Prop where
  step : ParallelStore.next P x = y
  active : ¬ halted P.control x
  inner : Inside D x.pc
  hold : ∀ i, Outside i → y.stacks i = x.stacks i

def OneTick (P : Host D) (x y : State D) :=
  Edge P x y ∨ ∃ c, Edge P x c ∧ Edge P c y

variable {P : Host D}

theorem fire (hp : Installed P) {z : Bool} {l : Label} {b : Buf} {a : Fin (q D)}
    {w : Fin k → Edit4} (h : row D z l (heads b) = ⟨a,w⟩) :
    Edge P ⟨pc D z l,b⟩ ⟨a,write b w⟩ := by
  have t := ParallelStore.write_at (P:=P) (b:=b) ((hp z l (heads b)).trans (congrArg some h))
  refine ⟨t.1,t.2.1,inside _ _ _,?_⟩
  intro i off
  have e := row_keep (D:=D) z l (heads b) off
  rw [h] at e
  change (w i).read b = _
  change w i = _ at e
  rw [e]
  rfl

/-- A frame state occupies only the four physical reader slots. -/
def Fits (b : Buf) (r : FrameTable.Registers) :=
  ∀ i, b (loc i) = FrameTable.files r i

def framed (D : ℕ) (z a : Bool) (b : Buf) (r : FrameTable.Registers) : State D :=
  ⟨pc D z (.read a r.tag),b⟩

open FrameTable (Registers assign live files slot)

theorem frame_one (hp : Installed P) (z a : Bool) {r s : Registers} {b : Buf}
    (fit : Fits b r) (ha : live r.tag = true) (h : FrameTable.One r s) :
    ∃ c, Edge P (framed D z a b r) (framed D z a c s) ∧ Fits c s ∧ (∀ j, (∀ i, j ≠ loc i) → c j = b j) := by
  let d := site D z a
  let u := FrameTable.code r.tag (fun j => (files r j).head?)
  let w := fun i => Edit.old i (FrameTable.extend d u.act (fun _ => .keep) i)
  have fr : row D z (.read a r.tag) (heads b) = reader D z a r.tag (heads b) := by
    cases e : r.tag <;> cases a <;> first | rfl | simp [e,FrameTable.live] at ha
  have head : (fun j => heads b (d.loc j)) = fun j => (files r j).head? := by
    funext j
    exact congrArg List.head? (fit j)
  obtain ⟨tag,post⟩ := Prod.mk.inj h
  change u.tag = s.tag at tag
  change (fun j => (u.act j).apply (files r j)) = files s at post
  have e : row D z (.read a r.tag) (heads b) = ⟨pc D z (.read a s.tag),w⟩ := by
    rw [fr]
    change (⟨d.tag (FrameTable.code r.tag (fun j => heads b (d.loc j))).tag,
      fun i => Edit.old i (FrameTable.extend d
        (FrameTable.code r.tag (fun j => heads b (d.loc j))).act (fun _ => .keep) i)⟩ : Row D) = _
    rw [head]
    change (⟨d.tag u.tag,w⟩ : Row D) = _
    rw [tag]
    rfl
  refine ⟨write b w,fire hp e,?_,?_⟩
  · intro i
    change (Edit.old (d.loc i) (FrameTable.extend d u.act (fun _ => .keep) (d.loc i))).read b = _
    rw [ParallelStore.old_read,FrameTable.local_read]
    change (u.act i).apply (b (loc i)) = _
    rw [fit i]
    exact congrFun post i
  · intro j off
    change (Edit.old j (FrameTable.extend d u.act (fun _ => .keep) j)).read b = _
    rw [FrameTable.other d _ _ off]
    rfl

theorem frame_tick (hp : Installed P) (z a side : Bool) {u v : Expand.PC} {b : Buf}
    (fit : Fits b (assign side u)) (h : Expand.fetch u = .tick v) (hv : v ≠ .fault) :
    ∃ c t, OneTick P (framed D z a b (assign side u)) (framed D z a c (assign t v)) ∧
      Fits c (assign t v) ∧ (∀ j, (∀ i, j ≠ loc i) → c j = b j) := by
  have ha : live (assign side u).tag = true := by
    cases u <;> cases side <;> first | rfl | skip
    all_goals simp [Expand.fetch] at h <;> exact (hv h.symm).elim
  obtain ⟨t,r⟩ := FrameTable.small side h hv
  rcases r with r|⟨m,hm,r,s⟩
  · obtain ⟨c,e,f,p⟩ := frame_one hp z a fit ha r
    exact ⟨c,t,.inl e,f,p⟩
  · obtain ⟨c,e,f,p⟩ := frame_one hp z a fit ha r
    obtain ⟨w,g,j,y⟩ := frame_one hp z a f hm s
    exact ⟨w,t,.inr ⟨_,e,g⟩,j,fun i e => (y i e).trans (p i e)⟩

theorem result_read {b : Buf} {side : Bool} {s : Tape} {w : Word}
    (f : Fits b (assign side (.done s w))) : b (resultPort side) = w.map glyph := by
  cases side
  · exact f 2
  · exact f 3

theorem begin_fit (b : Buf) :
    Fits (write b beginCoeff) (assign false (.start true (b 133))) := by
  intro i
  fin_cases i <;> rfl

theorem pad_fit (b : Buf) (s : Bool) :
    Fits (write (write b (saveCoeff s)) third) (assign false (.start true (b 134))) := by
  intro i
  fin_cases i <;> rfl


def Clean (b : Buf) := b 8=[] ∧ b 136=[] ∧ b 169=[]

def Freed (b : Buf) :=
  Clean b ∧ b 98=[] ∧ b 99=[] ∧ b 100=[] ∧ b 101=[]

theorem clean_frame {b c : Buf} (h : Clean b)
    (p : ∀ j, (∀ i, j ≠ loc i) → c j = b j) : Clean c :=
  ⟨(p 8 (by intro i; fin_cases i <;> decide)).trans h.1,
    (p 136 (by intro i; fin_cases i <;> decide)).trans h.2.1,
    (p 169 (by intro i; fin_cases i <;> decide)).trans h.2.2⟩

open FactorLoop (Constants)

/-- At a logical boundary the two original precision frames need not
be copied into an external trace. The table reads them from 133 and 134. -/
inductive Aligned (D : ℕ) (z : Bool) : Supply.PC → State D → Prop where
  | clear (c : Constants) (a s p : Tape) (t : ProductSweep.Tape) (b : Buf)
      (src : b 133=c.precision) (acc : b 134=a)
      (hs : b 8=s) (hp : b 136=p) (ht : b 169=t.map ProductInit.cell) :
      Aligned D z (.rows a (.clear c s p t)) ⟨pc D z .clear,b⟩
  | coeff (l q a : Tape) (u : Expand.PC) (b : Buf) (side : Bool)
      (acc : b 134=a) (fit : Fits b (assign side u)) (empty : Clean b) :
      Aligned D z (.coeff l q a u) (framed D z false b (assign side u))
  | acc (c : Constants) (t : Word) (u : Expand.PC) (b : Buf) (side : Bool)
      (saved : b 137=t.map glyph) (fit : Fits b (assign side u)) (empty : Clean b) :
      Aligned D z (.acc c t u) (framed D z true b (assign side u))
  | merge (c : Constants) (a : Tape) (t w : Word) (b : Buf)
      (saved : b 137=t.map glyph) (hw : b 154=w.map glyph) (empty : Freed b) :
      Aligned D z (.merge c a t w) ⟨pc D z .merge,b⟩
  | ready (c : Constants) (a : Tape) (w : Word) (b : Buf)
      (hm : b 154=b 132) (hx : b 153=b 131) (hw : b 152=w.map glyph)
      (empty : Freed b) (zero : b 137=[]) :
      Aligned D z (.ready c a w) ⟨(FrontSpace.exit D).tag z,b⟩

def Good : Supply.PC → Prop
  | .fault => False
  | .coeff _ _ _ u | .acc _ _ u => u ≠ .fault
  | _ => True

theorem previous_good {u v : Supply.PC} (h : Supply.fetch u=.tick v)
    (hv : Good v) : Good u := by
  cases u with
  | fault =>
    have e : Supply.PC.fault=v := Request.tick.inj h
    exact e.symm ▸ hv
  | coeff _ _ _ u | acc _ _ u =>
    intro e
    subst u
    cases h
    exact hv rfl
  | _ => trivial

theorem closed_frame {u v : Expand.PC} (h : Expand.fetch u=.close v) :
    ∃ s w, u=.done s w ∧ v=.done s w := by
  unfold Expand.fetch at h
  split at h <;> cases h
  exact ⟨_,_,rfl,rfl⟩

theorem advance_clear (hp : Installed P) (z : Bool) (c : Constants)
    (a s p : Tape) (t : ProductSweep.Tape) (b : Buf)
    (src : b 133=c.precision) (acc : b 134=a)
    (hs : b 8=s) (hprior : b 136=p) (ht : b 169=t.map ProductInit.cell)
    {v : Supply.PC} (h : Supply.fetch (.rows a (.clear c s p t))=.tick v) :
    ∃ y, OneTick P ⟨pc D z .clear,b⟩ y ∧ Aligned D z v y := by
  cases s with
  | cons g s =>
    cases h
    have e : row D z .clear (heads b)=⟨pc D z .clear,pop 8⟩ := by simp [row,heads,hs]
    refine ⟨_,.inl (fire hp e),.clear _ _ _ _ _ _ src acc ?_ hprior ht⟩
    exact congrArg List.tail hs
  | nil =>
    cases p with
    | cons g p =>
      cases h
      have e : row D z .clear (heads b)=⟨pc D z .clear,pop 136⟩ := by
        simp [row,heads,hs,hprior]
      exact ⟨_,.inl (fire hp e),.clear _ _ _ _ _ _ src acc hs (congrArg List.tail hprior) ht⟩
    | nil =>
      cases t with
      | cons g t =>
        cases h
        have e : row D z .clear (heads b)=⟨pc D z .clear,pop 169⟩ := by
          simp [row,heads,hs,hprior,ht]
        exact ⟨_,.inl (fire hp e),.clear _ _ _ _ _ _ src acc hs hprior (congrArg List.tail ht)⟩
      | nil =>
        cases h
        have e : row D z .clear (heads b)=⟨pc D z (.read false (.start true)),beginCoeff⟩ := by
          simp [row,heads,hs,hprior,ht]
        have f := begin_fit b
        rw [src] at f
        exact ⟨_,.inl (fire hp e),.coeff _ _ _ _ _ false acc f ⟨hs,hprior,ht⟩⟩

theorem advance {z : Bool} (hp : Installed P) {u v : Supply.PC} {x : State D}
    (s : Aligned D z u x) (h : Supply.fetch u=.tick v) (ok : Good v) :
    ∃ y, OneTick P x y ∧ Aligned D z v y := by
  cases s with
  | clear c a s p t b src acc hs hprior ht =>
    exact advance_clear hp z c a s p t b src acc hs hprior ht h
  | coeff l q a u b side acc fit cl =>
    cases e : Expand.fetch u with
    | tick r =>
      simp only [Supply.fetch,e,Request.tick.injEq] at h
      subst v
      obtain ⟨b',i,g,f,p⟩ := frame_tick hp z false side fit e ok
      exact ⟨_,g,.coeff _ _ _ _ _ i ((p 134 (by intro j; fin_cases j <;> decide)).trans acc)
        f (clean_frame cl p)⟩
    | close r =>
      obtain ⟨s,t,rfl,rfl⟩ := closed_frame e
      simp only [Supply.fetch,e,Request.tick.injEq] at h
      subst v
      have h₁ : row D z (.read false (.exit side)) (heads b)=⟨pc D z .pad,saveCoeff side⟩ := rfl
      have h₂ : row D z .pad (heads (write b (saveCoeff side)))=
          ⟨pc D z (.read true (.start true)),third⟩ := rfl
      have f := pad_fit b side
      rw [acc] at f
      have tag : (assign side (.done s t)).tag = .exit side := by cases side <;> rfl
      unfold framed
      rw [tag]
      refine ⟨_,.inr ⟨_,fire hp h₁,fire hp h₂⟩,
        .acc _ _ _ _ false ?_ f ⟨cl.1,cl.2.1,cl.2.2⟩⟩
      change (0 : Fin 4)::0::0::b (resultPort side) = _
      rw [result_read fit]
      rfl
    | pair r g =>
      simp only [Supply.fetch,e,Request.tick.injEq] at h
      subst v
      exact False.elim ok
  | acc c t u b side saved fit cl =>
    cases e : Expand.fetch u with
    | tick r =>
      simp only [Supply.fetch,e,Request.tick.injEq] at h
      subst v
      obtain ⟨b',i,g,f,p⟩ := frame_tick hp z true side fit e ok
      exact ⟨_,g,.acc _ _ _ _ i ((p 137 (by intro j; fin_cases j <;> decide)).trans saved)
        f (clean_frame cl p)⟩
    | close r =>
      obtain ⟨s,w,rfl,rfl⟩ := closed_frame e
      simp only [Supply.fetch,e,Request.tick.injEq] at h
      subst v
      have h₁ : row D z (.read true (.exit side)) (heads b)=
          ⟨pc D z .merge,saveAcc side⟩ := rfl
      have tag : (assign side (.done s w)).tag = .exit side := by cases side <;> rfl
      unfold framed
      rw [tag]
      exact ⟨_,.inl (fire hp h₁),.merge _ _ _ _ _ saved (result_read fit)
        ⟨⟨cl.1,cl.2.1,cl.2.2⟩,rfl,rfl,rfl,rfl⟩⟩
    | pair r g =>
      simp only [Supply.fetch,e,Request.tick.injEq] at h
      subst v
      exact False.elim ok
  | merge c a t w b saved hw cl =>
    obtain ⟨⟨e₁,e₂,e₃⟩,e₄,e₅,e₆,e₇⟩ := cl
    cases t with
    | nil =>
      cases h
      have e : row D z .merge (heads b)=⟨(FrontSpace.exit D).tag z,publish⟩ := by
        simp [row,heads,saved]
      exact ⟨_,.inl (fire hp e),.ready _ _ _ _ rfl rfl hw ⟨⟨e₁,e₂,e₃⟩,e₄,e₅,e₆,e₇⟩ saved⟩
    | cons g t =>
      cases h
      have e : row D z .merge (heads b)=⟨pc D z .merge,slide⟩ := by simp [row,heads,saved]
      exact ⟨_,.inl (fire hp e),.merge _ _ _ _ _ (congrArg List.tail saved)
        (congrArg (List.cons 0) hw) ⟨⟨e₁,e₂,e₃⟩,e₄,e₅,e₆,e₇⟩⟩
  | ready => cases h

/-- The physical state is always the iterate of the one installed table. -/
def atStep (P : Host D) (x : State D) (i : ℕ) := (ParallelStore.next P)^[i] x

theorem at_succ (P : Host D) (x : State D) (i : ℕ) :
    atStep P x (i+1)=ParallelStore.next P (atStep P x i) :=
  Function.iterate_succ_apply' _ _ _

theorem shifted {x y : State D} {d : ℕ} (h : atStep P x d=y) (j : ℕ) :
    atStep P x (j+d)=atStep P y j := by
  subst y
  exact Function.iterate_add_apply _ _ _ _

def Segment (P : Host D) (x : State D) (d : ℕ) :=
  ∀ i < d, Edge P (atStep P x i) (atStep P x (i+1))

theorem Segment.hold {x : State D} {d : ℕ} (s : Segment P x d)
    {j : ℕ} (hj : j ≤ d) {i : Fin k} (hi : Outside i) :
    (atStep P x j).stacks i = x.stacks i := by
  induction j with
  | zero => rfl
  | succ j ih => exact ((s j hj).hold i hi).trans (ih (by omega))

theorem Segment.cat {x y : State D} {d n : ℕ} (s : Segment P x d)
    (h : atStep P x d=y) (t : Segment P y n) : Segment P x (n+d) := by
  intro j hj
  by_cases e : j < d
  · exact s j e
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
    rw [Nat.add_comm d l,show l+d+1=l+1+d by omega,shifted h,shifted h]
    exact t l (by omega)

theorem tick_length {x y : State D} (t : OneTick P x y) :
    ∃ d, 0 < d ∧ d ≤ 2 ∧ atStep P x d=y ∧ Segment P x d := by
  rcases t with e|⟨m,e,f⟩
  · refine ⟨1,by decide,by decide,e.step,?_⟩
    intro i hi
    obtain rfl : i=0 := by omega
    rw [at_succ]
    change Edge P x (ParallelStore.next P x)
    rw [e.step]
    exact e
  · have h : atStep P x 1=m := e.step
    refine ⟨2,by decide,by decide,?_,?_⟩
    · rw [show 2=1+1 from rfl,at_succ,h,f.step]
    · intro i hi
      interval_cases i
      · change Edge P x (atStep P x 1)
        rw [h]
        exact e
      · rw [at_succ P x 1,h,f.step]
        exact f

/-- Every logical prefix has a physical boundary on this orbit, including
the empty prefix. The extra steps belong to doubling and padding only. -/
structure Simulation (P : Host D) (z : Bool) (u : Supply.PC) (x : State D)
    (n : ℕ) (τ : ℕ → ℕ) : Prop where
  zero : τ 0=0
  rate : ∀ i < n, τ i+1 ≤ τ (i+1) ∧ τ (i+1) ≤ τ i+2
  edges : Segment P x (τ n)
  sync : ∀ i ≤ n, ∃ v, Walk Supply.fetch u i v ∧ Aligned D z v (atStep P x (τ i))

theorem Simulation.bounds {z u x n τ} (s : Simulation P z u x n τ)
    {j : ℕ} (hj : j ≤ n) : j ≤ τ j ∧ τ j ≤ 2*j := by
  induction j with
  | zero => simp [s.zero]
  | succ j ih =>
    have prev := ih (by omega)
    have := s.rate j hj
    omega

theorem simulate {z : Bool} (hp : Installed P) {u v : Supply.PC} {n : ℕ}
    (w : Walk Supply.fetch u n v) (ok : Good v) :
    Good u ∧ ∀ x, Aligned D z u x → ∃ τ, Simulation P z u x n τ ∧
      Aligned D z v (atStep P x (τ n)) := by
  induction w with
  | refl =>
    refine ⟨ok,fun x f => ⟨fun _ => 0,⟨rfl,by simp,?_,?_⟩,f⟩⟩
    · intro i hi
      exact (Nat.not_lt_zero i hi).elim
    · intro i hi
      obtain rfl : i=0 := by omega
      exact ⟨_,.refl,f⟩
  | @next u v r n e _ ih =>
    obtain ⟨g,go⟩ := ih ok
    refine ⟨previous_good e g,?_⟩
    intro x f
    obtain ⟨y,one,p⟩ := advance hp f e g
    obtain ⟨d,pos,le,h,first⟩ := tick_length one
    obtain ⟨τ,s,last⟩ := go y p
    let σ : ℕ → ℕ := fun i => Nat.casesOn i 0 (fun j => τ j+d)
    refine ⟨σ,⟨rfl,?_,first.cat h s.edges,?_⟩,?_⟩
    · rintro (_|i) hi
      · change 0+1 ≤ τ 0+d ∧ τ 0+d ≤ 0+2
        rw [s.zero]
        omega
      · change τ i+d+1 ≤ τ (i+1)+d ∧ τ (i+1)+d ≤ τ i+d+2
        have := s.rate i (by omega)
        omega
    · rintro (_|i) hi
      · exact ⟨_,.refl,f⟩
      · obtain ⟨v',w',p'⟩ := s.sync i (by omega)
        refine ⟨_,.next e w',?_⟩
        change Aligned D z v' (atStep P x (τ i+d))
        rw [shifted h]
        exact p'
    · change Aligned D z r (atStep P x (τ n+d))
      rw [shifted h]
      exact last

theorem clear_walk (c : Constants) (a s p : Tape) (t : ProductSweep.Tape) :
    Walk Supply.fetch (.rows a (.clear c s p t)) (s.length+p.length+t.length+1)
      (.coeff c.length c.round a (.start true c.precision)) := by
  induction s with
  | cons g s ih =>
    rw [List.length_cons,Nat.succ_add,Nat.succ_add]
    exact .next rfl ih
  | nil =>
    simp only [List.length_nil,Nat.zero_add]
    induction p with
    | cons g p ih =>
      rw [List.length_cons,Nat.succ_add]
      exact .next rfl ih
    | nil =>
      simp only [List.length_nil,Nat.zero_add]
      induction t with
      | nil => exact .next rfl .refl
      | cons g t ih => exact .next rfl ih

/-- Values present immediately after the caller's last empty-row branch.
No marker output, scratch initialization or return-state fact is required. -/
structure Entry (z : Bool) (c : Constants) (a s p : Tape) (t : ProductSweep.Tape)
    (m x : Word) (b : State D) : Prop where
  label : b.pc=pc D z .clear
  len : b.stacks 0=c.length
  precision : b.stacks 133=c.precision
  acc : b.stacks 134=a
  round : b.stacks 135=c.round
  scale : b.stacks 8=s
  prior : b.stacks 136=p
  tape : b.stacks 169=t.map ProductInit.cell
  raw : b.stacks 131=x.map glyph
  marks : b.stacks 132=m.map glyph

theorem Entry.aligned {z c a s p t m x} {b : State D} (f : Entry z c a s p t m x b) :
    Aligned D z (.rows a (.clear c s p t)) b := by
  rcases b with ⟨i,b⟩
  obtain ⟨label,_,src,acc,_,hs,hp,ht,_,_⟩ := f
  change i = _ at label
  subst i
  exact .clear c a s p t b src acc hs hp ht

/-- Concrete first return, with the external frame preserved even between
the two physical rows of a single logical tick. Arguments m,x,w track
entry and output words. The packed consumer reads w,x,m. -/
structure Return (P : Host D) (z : Bool) (b : State D) (d : ℕ) (m x w : Word) : Prop where
  path : Segment P b d
  call : PackedExit.call (FrontSpace.exit D) (atStep P b d) w x m z
  freed : Freed (atStep P b d).stacks
  zero : (atStep P b d).stacks 137=[]

theorem Return.before {z b d m x w} (r : Return P z b d m x w)
    {j : ℕ} (h : j < d) :
    Inside D (atStep P b j).pc ∧ ¬halted P.control (atStep P b j) ∧
      ∀ s, (atStep P b j).pc ≠ (FrontSpace.exit D).tag s :=
  ⟨(r.path j h).inner,(r.path j h).active,away (r.path j h).inner⟩

theorem Return.protected {z b d m x w} (r : Return P z b d m x w)
    {j : ℕ} (h : j ≤ d) {i : Fin k} (off : Outside i) :
    (atStep P b j).stacks i=b.stacks i := r.path.hold h off

theorem Return.frames {z c a s p t m x w d b} (r : Return P z b d m x w)
    (f : Entry z c a s p t m x b) {j : ℕ} (h : j ≤ d) :
    let v := (atStep P b j).stacks
    v 0=c.length ∧ v 133=c.precision ∧ v 134=a ∧ v 135=c.round ∧
      v 131=x.map glyph ∧ v 132=m.map glyph :=
  ⟨(r.protected h (i:=0) (by unfold Outside; decide)).trans f.len,
   (r.protected h (i:=133) (by unfold Outside; decide)).trans f.precision,
   (r.protected h (i:=134) (by unfold Outside; decide)).trans f.acc,
   (r.protected h (i:=135) (by unfold Outside; decide)).trans f.round,
   (r.protected h (i:=131) (by unfold Outside; decide)).trans f.raw,
   (r.protected h (i:=132) (by unfold Outside; decide)).trans f.marks⟩

theorem return_of_walk (hp : Installed P) {z c a s p t m x w n c' a'} {b : State D}
    (f : Entry z c a s p t m x b)
    (run : Walk Supply.fetch (.rows a (.clear c s p t)) n (.ready c' a' w)) :
    ∃ τ, Simulation P z (.rows a (.clear c s p t)) b n τ ∧
      Return P z b (τ n) m x w := by
  obtain ⟨τ,sim,r⟩ := (simulate (z:=z) hp run trivial).2 b f.aligned
  have hm := (sim.edges.hold (le_refl _) (i:=132) (by unfold Outside; decide)).trans f.marks
  have hx := (sim.edges.hold (le_refl _) (i:=131) (by unfold Outside; decide)).trans f.raw
  have last : PackedExit.call (FrontSpace.exit D) (atStep P b (τ n)) w x m z ∧
      Freed (atStep P b (τ n)).stacks ∧ (atStep P b (τ n)).stacks 137=[] := by
    generalize atStep P b (τ n)=y at hm hx r ⊢
    cases r with
    | ready _ _ _ _ e g hw freed zero =>
      exact ⟨⟨rfl,hw,g.trans hx,e.trans hm⟩,freed,zero⟩
  exact ⟨τ,sim,sim.edges,last.1,last.2.1,last.2.2⟩

/-- The complete F.3 tail, charged from the first clear to the last
merge, inclusive. Supply.markers constructs the witness for both frames. -/
theorem first_return (hp : Installed P) {z : Bool} {p n : ℕ} {r s prior : Tape}
    {t : ProductSweep.Tape} {m x : Word} {b : State D}
    (f : Entry z (FactorLoop.constants n r) (Supply.accFrame p n) s prior t m x b) :
    let u := Supply.PC.rows (Supply.accFrame p n) (.clear (FactorLoop.constants n r) s prior t)
    ∃ i τ, Walk Supply.fetch u i (Supply.final p n r) ∧ Simulation P z u b i τ ∧
      Return P z b (τ i) m x (List.replicate (slots p n) false) ∧
      0 < i ∧ i ≤ s.length+prior.length+t.length+Supply.cost p n ∧
      i ≤ τ i ∧ τ i ≤ 2*i := by
  intro u
  obtain ⟨j,run,le⟩ := Supply.markers p n r
  have g := Inlet.join (clear_walk (FactorLoop.constants n r) (Supply.accFrame p n) s prior t) run
  obtain ⟨τ,path,endp⟩ := return_of_walk hp f (c':=FactorLoop.constants n r)
    (a':=Supply.accFrame p n) (w:=List.replicate (slots p n) false) g
  exact ⟨_,τ,g,path,endp,by omega,by omega,path.bounds (le_refl _)⟩

open ParallelStore (steps)
open FiniteCircuit

theorem Return.walk {z b d m x w} (r : Return P z b d m x w) :
    ParallelStore.Walk P (atStep P b) d :=
  fun j h => ⟨(r.path j h).step,(r.path j h).active⟩

/-- Three finite groups per table step. The last prefix already exposes
the signed release port. Executing Release itself is the caller's job. -/
theorem Return.physical {z b d m x w} (r : Return P z b d m x w) :
    (steps P d).length=3*d ∧
    Groups.run (steps P d) (pack b 0)=pack (atStep P b d) 0 ∧
    Release.Read (PackedExit.bank (FrontSpace.exit D)) (Groups.run (steps P d) (pack b 0))
      w x m z ∧
    ∀ j ≤ 3*d, let y := Groups.run ((steps P d).take j) (pack b 0)
      (∀ i, |y i| ≤ 1) ∧ y (regIndex (q D) 4 k carrier)=1 ∧
      ∀ l, y (regIndex (q D) 4 k (data l))=values (atStep P b (j/3)) 0 l := by
  obtain ⟨endp,pre⟩ := ParallelStore.physical r.walk
  refine ⟨ParallelStore.length P d,endp,?_,pre⟩
  change Groups.run (steps P d) (pack b 0)=_ at endp
  rw [endp]
  exact PackedExit.read r.call 0

theorem Return.group_prefix {z b d m x w} (r : Return P z b d m x w)
    {j : ℕ} (h : j ≤ 3*d) :
    (∀ i, Outside i → Groups.run ((steps P d).take j) (pack b 0)
      (regIndex (q D) 4 k (data (stack i)))=Stack.encode (b.stacks i)) ∧
    (j < 3*d → ∀ s, (atStep P b (j/3)).pc ≠ (FrontSpace.exit D).tag s) := by
  refine ⟨?_,fun e => (r.before (j:=j/3) (by omega)).2.2⟩
  intro i off
  rw [(r.physical.2.2.2 j h).2.2 (stack i),← r.protected (j:=j/3) (by omega) off]
  simp [values,stack]
end
end Coconut.F3CoefficientRun.SupplyExit
