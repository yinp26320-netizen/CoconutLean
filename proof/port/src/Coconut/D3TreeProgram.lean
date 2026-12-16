import Coconut.D3TreePort
import Coconut.D3ExecutedPrice

/-!
# D.3. Compiling the endpoint expressions and the two fingerprint programs

The library fixes a bound on the number of control states before
choosing the size of the host. Each primitive keeps the other live
stacks through every internal step. The expression code reuses temporary
slots and returns the complete word, including any leading zero bits.

The two branches of `Pair.dispatch` use the caller's three input words.
The installed table determines every step up to the first return.
The arithmetic time bound is charged on that same segment.

Original proofs by the Coconut project's second mathematical lead
(第二数学负责人). Integrated and checked by …7bed for the 145-page draft
e882d36c, appendices D.3, G.4 and G.5. Source manifests in order

* 168b174798cbfc75966bc58b5c6033322d296fb82598d39af2103acd3ac4f323
* 21fe0d74c5acfa3e2aa4125e0737901cc6b21497e7ea9dce442e1203f14de2af

The gate library itself is supplied separately.
-/

-- TreeLeaf
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

def leaf (q : ℕ) (dst : Fin k) (e : Edit 4 k) : Piece q k :=
  ⟨1,0,fun _ r _ _ => ⟨r,fun i => if i=dst then e else ⟨[],.copy i⟩⟩⟩

theorem leaf_small (dst : Fin k) {e : Edit 4 k} {H : ℕ} (he : e.front.length ≤ H) :
    (leaf q dst e).Small H := by
  intro _ _ _ _ j
  simp only [leaf]
  split
  · exact he
  · exact Nat.zero_le _

theorem leaf_acts (dst : Fin k) (e : Edit 4 k) {A : ℕ} (pos : 0 < A)
    (J : Fin k → Prop) (free : ¬ J dst) (b : Bits k) :
    (leaf q dst e).Acts A 1 J b (fun w => w dst = e.read b) := by
  intro P a r h
  let w : Bits k := fun i => (if i=dst then e else ⟨[],.copy i⟩).read b
  have step := ((leaf q dst e).block a r).execute h (0 : Fin 1) b
  refine ⟨1,w,by decide,by rw [Nat.mul_one]; exact Nat.succ_le_of_lt pos,by simp [w],?_⟩
  apply Trace.one step.1 step.2 ⟨(0:Fin 1),rfl⟩
  intro j hj
  have ne : j ≠ dst := fun e => free (e ▸ hj)
  change w j = b j
  exact congrArg (fun z => Edit.read b z) (if_neg ne)

namespace Counter
def duo (r : Fin q) (u v : Fin k) (x y : Edit 4 k) : RuleX q 4 k :=
  ⟨r,fun i => if i=u then x else if i=v then y else ⟨[],.copy i⟩⟩

def fill (b : Bits k) (u v : Fin k) (x y : List (Fin 4)) : Bits k :=
  fun i => if i=u then x else if i=v then y else b i

theorem duo_apply (r : Fin q) (b : Bits k) (u v : Fin k) (x y : Edit 4 k) :
    (fun j => ((duo r u v x y).write j).read b) = fill b u v (x.read b) (y.read b) := by
  funext i
  simp only [duo,fill]
  split
  · rfl
  split <;> rfl

@[simp] theorem top (b : Bits k) (u v : Fin k) (x y : List (Fin 4)) :
    fill b u v x y u = x := by simp [fill]
@[simp] theorem bottom (b : Bits k) {u v : Fin k} (neq : u ≠ v) (x y : List (Fin 4)) :
    fill b u v x y v = y := by simp [fill,neq.symm]
@[simp] theorem twice (b : Bits k) (u v : Fin k) (x y z w : List (Fin 4)) :
    fill (fill b u v x y) u v z w = fill b u v z w := by
  funext j;unfold fill
  by_cases a : j=u <;> by_cases c : j=v <;> simp [a,c]

def clock (x : List Unit) : List (Fin 4) := x.map fun _ => 0

def meter (q : ℕ) (src u v : Fin k) (c : ℕ) : Piece q k :=
  ⟨3,0,fun pc ret i h =>
    if i=0 then duo (pc 1) u v ⟨List.replicate c 0,.empty⟩ ⟨[],.copy src⟩
    else if i=1 then
      if h u = none then duo (pc 2) u v ⟨[1],.empty⟩ ⟨[],.copy v⟩
      else duo (pc 1) u v ⟨[],.tail u⟩ ⟨[],.tail v⟩
    else
      if h v = none then duo ret u v ⟨[],.copy u⟩ ⟨[],.empty⟩
      else duo (pc 2) u v ⟨[0],.copy u⟩ ⟨[],.tail v⟩⟩

theorem small (src u v : Fin k) {H c : ℕ} (hc : c ≤ H) (pos : 1 ≤ H) :
    (meter q src u v c).Small H := by
  intro pc r i h j
  simp only [meter]
  split_ifs <;> simp only [duo] <;> split_ifs <;> simp [hc,pos]

end Counter

end Coconut.ParallelStore.Tree

-- TreeMeter
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Counter
variable {P : Code q k} {pc : Fin 3 ↪ Fin q} {ret : Fin q} {src u v : Fin k}
  {c : ℕ} {J : Fin k → Prop}

def phase (pc : Fin 3 ↪ Fin q) (r : Fin q) (b : Bits k) (u v : Fin k) :
    Pulse → State q k
  | .skip m x => ⟨pc 1,fill b u v (clock m) (enc x)⟩
  | .grow x z => ⟨pc 2,fill b u v (enc z) (enc x)⟩
  | .halt z => ⟨r,fill b u v (enc z) []⟩

theorem atom (h : ((meter q src u v c).block pc ret).Installed P) (i : Fin 3) (w : Bits k)
    (e : RuleX q 4 k) (live : (meter q src u v c).row pc ret i (eyes w) = e) :
    next P ⟨pc i,w⟩ = ⟨e.pc,fun j => (e.write j).read w⟩ ∧
      ¬halted P.control ⟨pc i,w⟩ := by
  subst e
  exact ((meter q src u v c).block pc ret).execute h i w

theorem enter (h : ((meter q src u v c).block pc ret).Installed P)
    (free : ¬J u) (spare : ¬J v) (b : Bits k) (x : Word) (input : b src = enc x) :
    Trace P (Set.range pc) J ⟨pc 0,b⟩ (phase pc ret b u v ((power c).init x)) 1 := by
  have t := atom h 0 b (duo (pc 1) u v ⟨List.replicate c 0,.empty⟩ ⟨[],.copy src⟩) rfl
  refine Trace.one (t.1.trans ?_) t.2 ⟨0,rfl⟩ ?_
  · rw [duo_apply]
    simp only [duo,power,phase,clock,List.map_replicate,Edit.read,Origin.read,input,
      List.append_nil,List.nil_append]
  · intro j hj
    have a : j≠u := fun e => free (e ▸ hj)
    have b : j≠v := fun e => spare (e ▸ hj)
    simp [power,phase,fill,a,b]

theorem read_tail (x : Word) : (enc x).tail = enc x.tail := by cases x <;> rfl

theorem operate (h : ((meter q src u v c).block pc ret).Installed P)
    (diff : u≠v) (b : Bits k) (s : Pulse) (hs : pulsed s = false) :
    let x := phase pc ret b u v s
    next P x = phase pc ret b u v (pulseStep s) ∧
      x.pc ∈ Set.range pc ∧ ¬ halted P.control x := by
  cases s with
  | halt => contradiction
  | skip m x =>
    cases m with
    | nil =>
      have t := atom h 1 (fill b u v (clock []) (enc x))
        (duo (pc 2) u v ⟨[1],.empty⟩ ⟨[],.copy v⟩) (by simp [meter,eyes,clock])
      refine ⟨t.1.trans ?_,⟨1,rfl⟩,t.2⟩
      rw [duo_apply]
      simp only [duo,pulseStep,phase,Edit.read,Origin.read,bottom _ diff,twice]
      rfl
    | cons a m =>
      have t := atom h 1 (fill b u v (clock (a::m)) (enc x))
        (duo (pc 1) u v ⟨[],.tail u⟩ ⟨[],.tail v⟩) (by simp [meter,eyes,clock])
      refine ⟨t.1.trans ?_,⟨1,rfl⟩,t.2⟩
      rw [duo_apply]
      simp only [duo,pulseStep,phase,Edit.read,Origin.read,top,bottom _ diff,twice,read_tail]
      rfl
  | grow x z =>
    cases x with
    | nil =>
      have t := atom h 2 (fill b u v (enc z) (enc []))
        (duo ret u v ⟨[],.copy u⟩ ⟨[],.empty⟩)
        (by simp [meter,eyes,bottom _ diff,enc])
      refine ⟨t.1.trans ?_,⟨2,rfl⟩,t.2⟩
      rw [duo_apply]
      simp only [duo,pulseStep,phase,Edit.read,Origin.read,top,twice,List.nil_append]
    | cons a x =>
      have t := atom h 2 (fill b u v (enc z) (enc (a::x)))
        (duo (pc 2) u v ⟨[0],.copy u⟩ ⟨[],.tail v⟩)
        (by simp [meter,eyes,bottom _ diff,enc])
      refine ⟨t.1.trans ?_,⟨2,rfl⟩,t.2⟩
      rw [duo_apply]
      simp only [duo,pulseStep,phase,Edit.read,Origin.read,top,bottom _ diff,twice]
      rfl
end Counter

end Coconut.ParallelStore.Tree

-- TreePower
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Counter
variable {P : Code q k} {pc : Fin 3 ↪ Fin q} {ret : Fin q} {src u v : Fin k}
  {c t : ℕ} {J : Fin k → Prop}

theorem outside (pc : Fin 3 ↪ Fin q) (ret : Fin q) (b : Bits k) (s : Pulse)
    {j : Fin k} (a : j≠u) (z : j≠v) :
    (phase pc ret b u v s).stacks j = b j := by
  cases s <;> simp [phase,fill,a,z]

theorem follow (h : ((meter q src u v c).block pc ret).Installed P)
    (free : ¬J u) (spare : ¬J v) (diff : u≠v) (b : Bits k) (s z : Pulse)
    (run : D3MomentRecordTape.Configured.First pulseStep pulsed s t z) :
    Trace P (Set.range pc) J (phase pc ret b u v s) (phase pc ret b u v z) t := by
  have e (i : ℕ) (hi : i≤t) :
      (next P)^[i] (phase pc ret b u v s) = phase pc ret b u v (pulseStep^[i] s) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
      exact (operate h diff b _ (run.2.2 i hi)).1
  refine ⟨by rw [e t le_rfl,run.1],?_,?_⟩
  · intro i hi
    rw [e i hi.le]
    exact (operate h diff b _ (run.2.2 i hi)).2
  · intro i hi j hj
    have a : j≠u := fun e => free (e ▸ hj)
    have w : j≠v := fun e => spare (e ▸ hj)
    rw [e i hi,outside _ _ _ _ a w,outside _ _ _ _ a w]

theorem acts {A : ℕ} (pos : 0<A) (free : ¬J u) (spare : ¬J v)
    (diff : u≠v) (b : Bits k) (x y : Word) (input : b src = enc x)
    (run : (power c).Runs x t y) :
    (meter q src u v c).Acts A (t+1) J b (fun w => w u = enc y) := by
  intro P pc ret h
  obtain ⟨z,run,out⟩ := run
  have last : z = Pulse.halt y := by
    have e : pulsed z = true := run.2.1
    cases z with
    | halt w => exact congrArg Pulse.halt out
    | _ => contradiction
  subst z
  have first := enter h free spare b x input
  have rest := follow h free spare diff b ((power c).init x) (Pulse.halt y) run
  refine ⟨t+1,fill b u v (enc y) [],Nat.succ_pos _,Nat.le_mul_of_pos_left _ pos,top ..,?_⟩
  have z := first.cat rest
  rw [Nat.add_comm 1 t] at z
  exact z

end Counter

end Coconut.ParallelStore.Tree

-- TreeProgram
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

open ExecutedPrice (Fixed Erased)
structure Room (ι : Type) (k : ℕ) where
  src : ι → Fin k
  dst : ℕ → Fin k
  tmp : Fin k
  ext : Fin k → Prop
  input : ∀ i, ext (src i)

namespace Room
def held (R : Room ι k) (d : ℕ) (j : Fin k) := R.ext j ∨ ∃ i<d, R.dst i = j
def free (R : Room ι k) (d : ℕ) :=
  ¬R.held d (R.dst d) ∧ ¬R.held d R.tmp ∧ R.dst d ≠ R.tmp
def loaded (R : Room ι k) (x : ι → Word) (b : Bits k) :=
  ∀ i, b (R.src i) = enc (x i)
theorem widen (R : Room ι k) (d j) (a : R.held d j) : R.held (d+1) j := by
  rcases a with e | ⟨i,hi,e⟩
  · exact .inl e
  · exact .inr ⟨i,by omega,e⟩

theorem saved {R : Room ι k} {d} {b w : Bits k} {x : ι → Word}
    (h : R.loaded x b) (same : ∀ i,R.held d i → w i=b i) : R.loaded x w :=
  fun i => (same _ (.inl (R.input i))).trans (h i)
end Room

abbrev Kit (q k : ℕ) := Gate → ℕ → Piece q k

/-- The gate receives both routed operands. Its output must be the same
word, including all leading zeroes, as the source gate returns. -/
def Implements (G : Kit q k) (R : Room ι k) (A : ℕ) :=
  ∀ (g : Gate) (d : ℕ), R.free d → R.free (d+1) → ∀ (b : Bits k) (x y z : Word)
    (t : ℕ), b (R.dst d) = enc x → b (R.dst (d+1)) = enc y →
    g.valid (F4ReciprocalBitStream.valueLE y) → g.apply.Runs (x,y) t z →
    (G g d).Acts A (t+1) (R.held d) b (fun w => w (R.dst d) = enc z)

def emit (G : Kit q k) (R : Room ι k) : Expr ι → ℕ → Piece q k
  | .literal x,d => leaf q (R.dst d) ⟨enc x,.empty⟩
  | .read i,d => leaf q (R.dst d) ⟨[],.copy (R.src i)⟩
  | .unitAt i c,d => Counter.meter q (R.src i) (R.dst d) R.tmp c
  | .gate g e f,d => ((emit G R e d).join (emit G R f (d+1))).join (G g d)

def height : Expr ι → ℕ
  | .gate _ e f => max (height e) (height f+1)
  | _ => 0

theorem small {G : Kit q k} {H : ℕ} (gsmall : ∀ g d, (G g d).Small H)
    (R : Room ι k) (h : 1 ≤ H) {e : Expr ι} (eH : Fixed H e) (d : ℕ) :
    (emit G R e d).Small H := by
  induction eH generalizing d with
  | lit l => rw [emit]; apply leaf_small;simp [enc,l]
  | read => rw [emit];exact leaf_small _ (Nat.zero_le _)
  | skip l => rw [emit];exact Counter.small _ _ _ l h
  | gate _ _ le ri => rw [emit];exact Piece.small _ _ (Piece.small _ _ (le d) (ri (d+1))) (gsmall _ _)

def nodes : Expr ι → ℕ
  | .gate _ e f => nodes e + nodes f + 1
  | _ => 0

theorem sizes (G : Kit q k) (R : Room ι k) (e : Expr ι) (d : ℕ) :
    (emit G R e d).count = (emit G R (Erased e) d).count ∧
    height e = height (Erased e) := by
  induction e generalizing d with
  | literal | read | unitAt => exact ⟨rfl,rfl⟩
  | gate g e f a b =>
    obtain ⟨i,j⟩ := a d
    obtain ⟨l,r⟩ := b (d+1)
    simp only [Erased,emit,Piece.join,height,i.symm,j.symm,l.symm,r.symm,and_self]

theorem price {G : Kit q k} {Q : ℕ} (bound : ∀ g d,(G g d).count ≤ Q)
    (R : Room ι k) (e : Expr ι) (d : ℕ) :
    (emit G R e d).count ≤ nodes e*(Q+3)+3 := by
  induction e generalizing d with
  | literal | read | unitAt => simp [emit,leaf,Counter.meter,nodes]
  | gate g e f a b =>
    simp only [emit,Piece.join,nodes,Nat.add_mul,Nat.one_mul]
    have := bound g d
    have he := a d
    have hf := b (d+1)
    omega

end Coconut.ParallelStore.Tree

-- TreeExact
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

open F4ReciprocalBitStream (valueLE)
theorem unique {X Y : Type} {f : Box X Y} {x : X} {y z : Y} {t u : ℕ}
    (a : f.Runs x t y) (b : f.Runs x u z) : t=u ∧ y=z := by
  obtain ⟨s,h,rfl⟩ := a
  obtain ⟨r,g,rfl⟩ := b
  obtain rfl : t=u := Nat.le_antisymm
    (h.lower (g.1.symm ▸ g.2.1)) (g.lower (h.1.symm ▸ h.2.1))
  exact ⟨rfl,congrArg f.out (h.1.symm.trans g.1)⟩

variable {G : Kit q k} {R : Room ι k} {A : ℕ} {d : ℕ}

theorem derive (pos : 0<A) (ok : Implements G R A)
    (e : Expr ι) (x : ι → Word) (valid : e.valid x)
    (free : ∀ j, d≤j → j≤d + height e → R.free j) (b : Bits k) (src : R.loaded x b) :
    ∃ t y, e.program.Runs x t y ∧ valueLE y = e.eval x ∧
      (emit G R e d).Acts A (t+1) (R.held d) b (fun w => w (R.dst d) = enc y) := by
  induction e generalizing d b with
  | literal w =>
    refine ⟨0,w,Box.wire_only _ _,rfl,?_⟩
    rw [emit]
    have f := (free d le_rfl (Nat.le_add_right ..)).1
    simpa only [Edit.read,Origin.read,List.append_nil] using
      (leaf_acts (q:=q) (R.dst d) ⟨enc w,.empty⟩ pos _ f b)
  | read i =>
    refine ⟨0,x i,Box.wire_only _ _,rfl,?_⟩
    rw [emit]
    have f := (free d le_rfl (Nat.le_add_right ..)).1
    have z := src i
    simpa only [Edit.read,Origin.read,List.nil_append,z] using
      (leaf_acts (q:=q) (R.dst d) ⟨[],.copy (R.src i)⟩ pos _ f b)
  | unitAt i c =>
    obtain ⟨z,h,_,v⟩ := power_runs c (x i)
    obtain ⟨a,w,l⟩ := free d le_rfl (Nat.le_add_right ..)
    exact ⟨_,z,Box.Runs.wire (x:=x) (fun a => a i) id h,v,Counter.acts pos a w l b _ _ (src i) h⟩
  | gate g e f left right =>
    obtain ⟨ve,vf,hg⟩ := valid
    simp only [height] at free
    have low : ∀ j, d≤j → j≤d+height e → R.free j := fun j h z => free j h (by omega)
    have up : ∀ j, d+1≤j → j≤d+1+height f → R.free j := fun j h z => free j (by omega) (by omega)
    obtain ⟨t,y,a,va,l⟩ := left ve low b src
    obtain ⟨u,z,h,vz,_⟩ := right vf up b src
    rw [← vz] at hg
    obtain ⟨v,w,_,c,_,vw⟩ := g.runs y z hg
    refine ⟨_,w,(a.both h).chain c,by rw [vw,va,vz]; rfl,?_⟩
    rw [emit,show t+(u+1)+(v+1)+1=(t+1+(u+1))+(v+1) by omega]
    have body : ((emit G R e d).join (emit G R f (d+1))).Acts A (t+1+(u+1))
        (R.held d) b (fun s => s (R.dst d) = enc y ∧ s (R.dst (d+1)) = enc z) := by
      apply Piece.Acts.seq l
      intro s ans keep
      obtain ⟨u',z',j,_,r⟩ := right vf up s (Room.saved src keep)
      obtain ⟨rfl,rfl⟩ := unique h j
      exact r.weaken (R.widen d) (fun _ o same =>
        ⟨(same _ (.inr ⟨d,by omega,rfl⟩)).trans ans,o⟩)
    exact body.seq (fun s ans _ => ok g d (low d le_rfl (by omega))
      (up (d+1) le_rfl (by omega)) s y z w v ans.1 ans.2 hg c)

theorem measured (pos : 0<A) (ok : Implements G R A)
    (e : Expr ι) (x : ι → Word) (valid : e.valid x)
    (free : ∀ j, d≤j → j≤d + height e → R.free j) (b : Bits k) (src : R.loaded x b)
    {t : ℕ} {y : Word} (time : e.program.Runs x t y) :
    (emit G R e d).Acts A (t+1) (R.held d) b (fun w => w (R.dst d) = enc y) := by
  obtain ⟨u,z,run,_,e⟩ := derive pos ok e x valid free b src
  obtain ⟨rfl,rfl⟩ := unique time run
  exact e

end Coconut.ParallelStore.Tree

-- TreeResult
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

variable {A t d : ℕ} {J : Fin k → Prop} {P : Code q k}
  {ret : Fin q} {b z : Bits k}

def During (P : Code q k) {n : ℕ} (a : Fin n ↪ Fin q) (ret : Fin q)
    (J : Fin k → Prop) (x : State q k) (d : ℕ) : Prop :=
  ∀ j ≤ 3*d, let w := Groups.run ((steps P d).take j) (pack x 0)
    (∀ i, |w i| ≤ 1) ∧ w (regIndex q 4 k carrier) = 1 ∧
    (∀ i, J i → w (regIndex q 4 k (data (stack i))) = Stack.encode (x.stacks i)) ∧
    w (regIndex q 4 k (data completion)) = 0 ∧
    (j < 3*d → w (regIndex q 4 k (data (C7R6StackTable.control ret))) = 0 ∧
      ∃ i,w (regIndex q 4 k (data (C7R6StackTable.control (a i)))) = 1)

theorem actual {n : ℕ} {a : Fin n ↪ Fin q} {x : State q k}
    (sep : ∀ i,a i ≠ ret)
    (tr : Trace P (Set.range a) J x ⟨ret,z⟩ d) :
    Groups.run (steps P d) (pack x 0) = pack ⟨ret,z⟩ 0 ∧
    During P a ret J x d ∧
    ∀ j<d, ((next P)^[j] x).pc ≠ ret := by
  refine ⟨tr.groups.1,?_,?_⟩
  · intro j hj
    obtain ⟨r,c,o,m,v⟩ := tr.groups.2 j hj
    exact ⟨r,c,o,v completion,fun low => by
      obtain ⟨i,e⟩ := m low
      refine ⟨?_,i,?_⟩
      · exact (v _).trans (if_neg (show ret ≠ ((next P)^[j/3] x).pc from
          fun f => sep i (e.trans f.symm)))
      · exact (v _).trans (if_pos e)⟩
  · intro j hj
    obtain ⟨i,e⟩ := (tr.mid j hj).1
    exact fun f => sep i (e.trans f)

theorem result {G : Kit q k} {R : Room ι k} (pos : 0<A) (ok : Implements G R A)
    (e : Expr ι) (x : ι → Word) (valid : e.valid x)
    (free : ∀ j, d≤j → j≤d + height e → R.free j)
    (src : R.loaded x b) {y : Word} (time : e.program.Runs x t y)
    (a : Fin (emit G R e d).count ↪ Fin q)
    (sep : ∀ i,a i ≠ ret) (installed : ((emit G R e d).block a ret).Installed P) :
    let x₀ : State q k := ⟨a (emit G R e d).start,b⟩
    ∃ (n : ℕ) (w : Bits k), 0 < n ∧ n ≤ A*(t+1) ∧ w (R.dst d) = enc y ∧
      (∀ i,R.held d i → w i = b i) ∧
      Trace P (Set.range a) (R.held d) x₀ ⟨ret,w⟩ n ∧
      Groups.run (steps P n) (pack x₀ 0) = pack ⟨ret,w⟩ 0 ∧
      During P a ret (R.held d) x₀ n ∧
      ∀ j<n, ((next P)^[j] x₀).pc ≠ ret := by
  intro x₀
  obtain ⟨n,w,lo,hi,out,tr⟩ := measured pos ok e x valid free b src time P a ret installed
  exact ⟨n,w,lo,hi,out,tr.keeps,tr,actual sep tr⟩

end Coconut.ParallelStore.Tree

-- TreeWipe
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Ports
variable (D : Ports k)
def live (f : Bool) (i : Fin k) : Bool :=
  @decide _ (D.mask i) || decide (i = D.L) || (f && decide (i = D.R))

theorem live_iff (f : Bool) (i : Fin k) :
    D.live f i = true ↔ D.protect i ∨ i = D.L ∨ f = true ∧ i = D.R := by
  simp [live,or_assoc]

def tidy (f : Bool) (b : Bits k) : Bits k := fun i => if D.live f i then b i else []

theorem tidy_L (f : Bool) (b : Bits k) : D.tidy f b D.L = b D.L :=
  if_pos ((D.live_iff f _).mpr (.inr (.inl rfl)))

theorem tidy_R (b : Bits k) : D.tidy true b D.R = b D.R :=
  if_pos ((D.live_iff true _).mpr (.inr (.inr ⟨rfl,rfl⟩)))

theorem initial (b : Bits k) : D.fresh (D.tidy true b) := by
  intro i no l r
  simp [tidy,live_iff,no,l,r]

theorem final (b : Bits k) : D.released (D.tidy false b) := by
  intro i no l
  simp [tidy,live_iff,no,l]

def wipe (q : ℕ) (f : Bool) : Piece q k :=
  ⟨1,0,fun _ ret _ _ => ⟨ret,fun i => if D.live f i then ⟨[],.copy i⟩ else ⟨[],.empty⟩⟩⟩

theorem wipe_small (f : Bool) (H : ℕ) : (D.wipe q f).Small H := by
  intro _ _ _ _ i
  simp only [wipe]
  split <;> exact Nat.zero_le _

theorem wipe_run (f : Bool) {P : Code q k} (pc : Fin (D.wipe q f).count ↪ Fin q)
    (ret : Fin q) (install : ((D.wipe q f).block pc ret).Installed P) (b : Bits k) :
    Trace P (Set.range pc) D.protect ⟨pc (D.wipe q f).start,b⟩ ⟨ret,D.tidy f b⟩ 1 := by
  have st := ((D.wipe q f).block pc ret).execute install (0:Fin 1) b
  refine Trace.one (st.1.trans ?_) st.2 ⟨(0:Fin 1),rfl⟩ ?_
  · congr 1
    funext j
    simp only [Piece.block,wipe,tidy]
    split <;> rfl
  · intro i hi
    exact if_pos ((D.live_iff f i).mpr (.inl hi))
end Ports

end Coconut.ParallelStore.Tree

-- TreeWrap
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

theorem apart {n m : ℕ} (pc : Fin (n+m) ↪ Fin q) (i : Fin n) (j : Fin m) :
    pc (Piece.li i) ≠ pc (Piece.ri j) := by
  intro e
  have f : (Sum.inl i : Fin n ⊕ Fin m) = .inr j := finSumFinEquiv.injective (pc.injective e)
  cases f

namespace Ports
variable (D : Ports k) (C : Piece q k)
def wrapper := ((D.wipe q true).join C).join (D.wipe q false)

theorem width : (D.wrapper C).count = 1+C.count+1 := rfl

theorem small {H : ℕ} (sm : C.Small H) : (D.wrapper C).Small H :=
  Piece.small _ _ (Piece.small _ _ (D.wipe_small _ _) sm) (D.wipe_small _ _)

theorem wrap_run {g : Gate} {A : ℕ} (core : D.Core g C A) (b : Bits k)
    (x y z : Word) (t : ℕ) (l : b D.L = enc x) (r : b D.R = enc y)
    (h : g.valid (F4ReciprocalBitStream.valueLE y)) (run : g.apply.Runs (x,y) t z) :
    (D.wrapper C).Acts (A+2) (t+1) D.protect b
      (fun w => w D.L = enc z ∧ D.released w) := by
  intro P pc ret ins
  let F := D.wipe q true
  let E := D.wipe q false
  let ab : Fin (F.count+C.count) ↪ Fin q := Piece.li.trans pc
  let a : Fin F.count ↪ Fin q := Piece.li.trans ab
  let m : Fin C.count ↪ Fin q := Piece.ri.trans ab
  let s : Fin E.count ↪ Fin q := Piece.ri.trans pc
  obtain ⟨load,post⟩ := Piece.split (F.join C) E pc ret ins
  obtain ⟨pre,body⟩ := Piece.split F C ab (s E.start) load
  have init := D.wipe_run true a (m C.start) pre b
  have diff : ∀ j,m j ≠ s E.start := fun j => apart pc (Piece.ri j) E.start
  obtain ⟨d,w,_,bound,ans,tr⟩ := core x y z t h run P m (s E.start) diff body
    (D.tidy true b) (D.initial b) ((D.tidy_L _ _).trans l) ((D.tidy_R _).trans r)
  have tail := D.wipe_run false s ret post w
  have x1 : ∀ i,i ∈ Set.range a → i ∈ Set.range pc :=
    fun _ ⟨i,e⟩ => ⟨Piece.li (Piece.li i),e⟩
  have x2 : ∀ i,i ∈ Set.range m → i ∈ Set.range pc :=
    fun _ ⟨i,e⟩ => ⟨Piece.li (Piece.ri i),e⟩
  have x3 : ∀ i,i ∈ Set.range s → i ∈ Set.range pc :=
    fun _ ⟨i,e⟩ => ⟨Piece.ri i,e⟩
  refine ⟨1+d+1,D.tidy false w,by omega,by rw [Nat.add_mul];omega,
    ⟨(D.tidy_L _ _).trans ans,D.final w⟩,?_⟩
  exact ((init.mono x1 (fun _ i => i)).cat (tr.mono x2 (fun _ i => i))).cat
    (tail.mono x3 (fun _ i => i))
end Ports

end Coconut.ParallelStore.Tree

-- TreeLinked
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Room
variable (R : Room ι k)
@[instance_reducible] def known (mask : DecidablePred R.ext) (d : ℕ) : DecidablePred (R.held d) := by
  intro j
  unfold held
  infer_instance

def pair (d : ℕ) := R.free d ∧ R.free (d+1)

def test (mask : DecidablePred R.ext) (d : ℕ) : Decidable (R.pair d) := by
  unfold pair free held
  infer_instance

def frame (mask : DecidablePred R.ext) (d : ℕ) (h : R.pair d) : Ports k :=
  ⟨R.dst d,R.dst (d+1),R.held d,R.known mask d,
    fun e => h.2.1 (.inr ⟨d,by omega,e⟩),h.1.1,fun e => h.2.1 (R.widen d _ e)⟩
end Room

/-- Parameters are chosen before q. In particular the same bound Q
must be supplied before allocating the addresses of the whole tree. -/
structure Library (R : Room ι k) (A H Q : ℕ) where
  mask : DecidablePred R.ext
  atom : ∀ (q : ℕ) (g : Gate) (d : ℕ) (h : R.pair d), (R.frame mask d h).Primitive q g A H
  bound : ∀ q g d h,(atom q g d h).code.count ≤ Q

namespace Library
variable {R : Room ι k} {A H Q : ℕ} (L : Library R A H Q)
def kit (q : ℕ) : Kit q k := fun g d =>
  @dite _ (R.pair d) (R.test L.mask d)
    (fun h => (R.frame L.mask d h).wrapper (L.atom q g d h).code)
    (fun _ => leaf q R.tmp ⟨[],.empty⟩)

theorem good : Implements (L.kit q) R (A+2) := by
  intro g d l r b x y z t hx hy hv hr
  have h : R.pair d := ⟨l,r⟩
  rw [kit,dif_pos h]
  have a := (R.frame L.mask d h).wrap_run _ (L.atom q g d h).runs b x y z t hx hy hv hr
  exact a.weaken (fun _ e => e) (fun _ e _ => e.1)

theorem cost (g : Gate) (d : ℕ) : (L.kit q g d).count ≤ Q+2 := by
  unfold kit
  split
  · rename_i h
    rw [Ports.width]
    have := L.bound q g d h
    omega
  · simp [leaf]

theorem compact (g : Gate) (d : ℕ) : (L.kit q g d).Small H := by
  unfold kit
  split
  · rename_i h
    exact Ports.small _ _ (L.atom q g d h).small
  · exact leaf_small _ (Nat.zero_le _)

def budget (Q : ℕ) (e : Expr ι) := nodes e * (Q+2+3) + 3
def program (q : ℕ) (e : Expr ι) (d : ℕ) := emit (L.kit q) R e d

theorem count (e : Expr ι) (d : ℕ) : (L.program q e d).count ≤ budget Q e :=
  price L.cost R e d

theorem bounded {e : Expr ι} (d : ℕ) (h : 1 ≤ H) (fix : ExecutedPrice.Fixed H e) :
    (L.program q e d).Small H := small L.compact R h fix d
end Library

end Coconut.ParallelStore.Tree

-- TreeSeat
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Piece
variable (C : Piece q k) (base : ℕ)
def seat (room : base + C.count < q) : Fin C.count ↪ Fin q where
  toFun i := ⟨base+i.val,by omega⟩
  inj' := by intro i j h; apply Fin.ext; exact Nat.add_left_cancel (congrArg Fin.val h)

def exitPC (room : base + C.count < q) : Fin q := ⟨base+C.count,room⟩

theorem disjoint (room : base + C.count < q) (i : Fin C.count) :
    C.seat base room i ≠ C.exitPC base room :=
  by
    intro e
    have h : base+i.val = base+C.count := congrArg Fin.val e
    exact i.isLt.ne (Nat.add_left_cancel h)

def deploy (room : base + C.count < q) (ret : Fin q) (P : Code q k) :=
  (C.block (C.seat base room) ret).add P

theorem short {P : Code q k} {H : ℕ} (room : base + C.count < q) (ret : Fin q)
    (s : Short P H) (l : C.Small H) : Short (C.deploy base room ret P) H :=
  Block.short_add _ s (l _ ret)

theorem keep {P : Code q k} (room : base + C.count < q) (ret a : Fin q)
    (out : a.val < base ∨ base+C.count ≤ a.val) :
    (C.deploy base room ret P).code a = P.code a := by
  apply Block.outside
  intro i he
  have e : base+i.val = a.val := congrArg Fin.val he
  omega

end Piece

namespace Library
variable {R : Room ι k} {A H Q : ℕ} (L : Library R A H Q)

theorem fit (e : Expr ι) (d base : ℕ) (size : base + budget Q e < q) :
    base + (L.program q e d).count < q :=
  lt_of_le_of_lt (Nat.add_le_add_left (L.count e d) base) size

theorem run (e : Expr ι) (d base : ℕ) (size : base + budget Q e < q)
    (fix : ExecutedPrice.Fixed H e) (pos : 1 ≤ H) {P : Code q k} (short : Short P H) :
    let C := L.program q e d
    let f := L.fit e d base size
    let pc := C.seat base f
    let ret := C.exitPC base f
    let T := C.deploy base f ret P
    Short T H ∧ (C.block pc ret).Installed T ∧
      (∀ a : Fin q, a.val < base ∨ base+C.count ≤ a.val → T.code a = P.code a) ∧
      ∀ (x : ι → Word), e.valid x → (∀ j, d≤j → j≤d + height e → R.free j) →
      ∀ (b : Bits k), R.loaded x b → ∀ (t : ℕ) (y : Word), e.program.Runs x t y →
      let x₀ : State q k := ⟨pc C.start,b⟩
      ∃ (n : ℕ) (w : Bits k), 0 < n ∧ n ≤ (A+2)*(t+1) ∧ w (R.dst d) = enc y ∧
      (∀ i,R.held d i → w i = b i) ∧
      Trace T (Set.range pc) (R.held d) x₀ ⟨ret,w⟩ n ∧
      Groups.run (steps T n) (pack x₀ 0) = pack ⟨ret,w⟩ 0 ∧
      During T pc ret (R.held d) x₀ n ∧
      ∀ j<n, ((next T)^[j] x₀).pc ≠ ret := by
  intro C f pc ret T
  have ins : (C.block pc ret).Installed T := Block.installed _ P
  refine ⟨C.short _ _ _ short (L.bounded d pos fix),ins,C.keep _ _ _,?_⟩
  intro x valid free b src t y time
  exact result (by omega) L.good e x valid free src time pc (C.disjoint base f) ins
end Library

end Coconut.ParallelStore.Tree

-- TreeBound
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

theorem shape (a d s : ℚ) (r : ℕ) (b : Bool) :
    nodes (Endpoint.key a d s r) = 36 ∧ height (Endpoint.key a d s r) = 13 ∧
    nodes (Endpoint.weight s) = 16 ∧ height (Endpoint.weight s) = 7 ∧
    nodes (Pair.scaled b false) = 12 ∧ height (Pair.scaled b false) = 3 ∧
    nodes (Pair.cap b) = 14 ∧ height (Pair.cap b) = 5 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- r+1 work registers shared by all gates, with the first also serving
as the counter's temporary outside gate calls. -/
structure Layout (ι : Type) (k h r : ℕ) where
  ext : Fin k → Prop
  mask : DecidablePred ext
  src : ι → Fin k
  input : ∀ i,ext (src i)
  slot : Fin h ↪ Fin k
  priv : Fin (r+1) ↪ Fin k
  separate : ∀ i j,slot i ≠ priv j
  allow : ∀ i,¬ext (slot i)
  private_free : ∀ j,¬ext (priv j)

namespace Layout
variable {h r : ℕ} (D : Layout ι k h r)
def room : Room ι k :=
  ⟨D.src,fun i => if e : i<h then D.slot ⟨i,e⟩ else D.priv 0,D.priv 0,D.ext,D.input⟩

theorem low (i : ℕ) (a : i<h) : D.room.dst i = D.slot ⟨i,a⟩ := by
  simp [room,a]

theorem free (i : ℕ) : D.room.free i ↔ i<h := by
  constructor
  · intro g
    by_contra z
    exact g.2.2 (by simp [room,z])
  intro a
  have away (l : ℕ) (v : l<h) (j : Fin (r+1)) : D.room.dst l ≠ D.priv j := by
    rw [D.low l v];exact D.separate _ _
  refine ⟨?_,?_,away _ a _⟩
  · rw [D.low i a]
    rintro (e|⟨l,g,e⟩)
    · exact D.allow _ e
    rw [D.low l (by omega)] at e
    exact g.ne (congrArg Fin.val (D.slot.injective e))
  · rintro (e|⟨l,g,e⟩)
    · exact D.private_free _ e
    exact away l (by omega) 0 e

theorem storage (d : ℕ) (g : D.room.pair d) (j : Fin (r+1)) :
    let E := D.room.frame D.mask d g
    ¬E.protect (D.priv j) ∧ D.priv j ≠ E.L ∧ D.priv j ≠ E.R := by
  have n := (D.free _).mp g.2
  have away (l : ℕ) (v : l<h) : D.room.dst l ≠ D.priv j := by
    rw [D.low _ v];exact D.separate _ _
  refine ⟨?_,(away d (by omega)).symm,(away _ n).symm⟩
  rintro (e|⟨l,g',e⟩)
  · exact D.private_free _ e
  exact away _ (by omega) e

theorem ready (e : Expr ι) (d : ℕ) (heightOk : d + height e < h) :
    ∀ j,d≤j → j≤d + height e → D.room.free j :=
  fun j _ u => (D.free j).mpr (u.trans_lt heightOk)
end Layout

end Coconut.ParallelStore.Tree

-- TreeBill
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Piece
variable {C E : Piece q k} {A B t u v d : ℕ} {J : Fin k → Prop} {b : Bits k}
  {L R : Bits k → Prop}

theorem Acts.pay (x : C.Acts A t J b L) (le : A*t ≤ B*u) : C.Acts B u J b L := by
  intro P pc ret installed
  obtain ⟨n,w,h,k,l,r⟩ := x P pc ret installed
  exact ⟨n,w,h,k.trans le,l,r⟩

theorem Acts.link (x : C.Acts A t J b L)
    (y : ∀ w,L w → (∀ i,J i → w i=b i) → E.Acts B u J w R)
    (le : A*t+B*u ≤ d*v) : (C.join E).Acts d v J b R := by
  have f := x.pay (B:=1) (u:=A*t) (by simp)
  apply Acts.pay (f.seq (u:=B*u) (fun w z h => (y w z h).pay (by simp)))
  simpa only [one_mul] using le

theorem Acts.after (x : C.Acts A (t+1) J b L)
    (y : ∀ w,L w → (∀ i,J i → w i=b i) → E.Acts 1 1 J w R) :
    (C.join E).Acts (A+1) (t+1) J b R :=
  x.link y (by rw [Nat.add_mul];omega)

theorem Acts.same (x : C.Acts A t J b L) (ab : A ≤ B) :
    C.Acts B t J b L := x.pay (Nat.mul_le_mul_right _ ab)

def Complete (C : Piece q k) (P : Code q k) (pc : Fin C.count ↪ Fin q) (ret : Fin q)
    (J : Fin k → Prop) (b : Bits k) (A t : ℕ) (L : Bits k → Prop) :=
  let x : State q k := ⟨pc C.start,b⟩
  ∃ n w,0<n ∧ n ≤ A*t ∧ L w ∧ (∀ i,J i → w i=b i) ∧
    Trace P (Set.range pc) J x ⟨ret,w⟩ n ∧
    Groups.run (steps P n) (pack x 0) = pack ⟨ret,w⟩ 0 ∧ During P pc ret J x n ∧
    ∀ j<n, ((next P)^[j] x).pc ≠ ret

theorem Acts.complete (x : C.Acts A t J b L) {P : Code q k} {pc : Fin C.count ↪ Fin q}
    {ret : Fin q} (sep : ∀ i,pc i ≠ ret) (inst : (C.block pc ret).Installed P) :
    C.Complete P pc ret J b A t L := by
  obtain ⟨n,w,h,k,l,r⟩ := x P pc ret inst
  exact ⟨n,w,h,k,l,r.keeps,r,actual sep r⟩

end Piece
namespace Ports
variable (D : Ports k)
theorem wiped (b : Bits k) (f : Bool) :
    (D.wipe q f).Acts 1 1 D.protect b (fun w => w=D.tidy f b) :=
  fun _ a r h => ⟨1,_,by decide,le_rfl,rfl,D.wipe_run f a r h b⟩
end Ports

end Coconut.ParallelStore.Tree

-- TreePair
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Twin
variable {A H Q h r : ℕ} {D : Layout Pair.Slot k h r}

def ports (D : Layout Pair.Slot k h r) (ok : 7 ≤ h) :=
  D.room.frame D.mask 0 ⟨(D.free 0).mpr (by omega),(D.free 1).mpr (by omega)⟩

def body (L : Library D.room A H Q) (q : ℕ) (key : Bool) :=
  (L.program q (Pair.scaled key false) 0).join (L.program q (Pair.cap key) 1)

def pairCode (L : Library D.room A H Q) (ok : 7 ≤ h) (q : ℕ) (key : Bool) :=
  (body L q key).join ((ports D ok).wipe q true)

def done (D : Layout Pair.Slot k h r) (ok : 7 ≤ h) (z : Word × Word) (w : Bits k) :=
  w (D.room.dst 0) = enc z.1 ∧ w (D.room.dst 1) = enc z.2 ∧ (ports D ok).fresh w

variable (L : Library D.room A H Q) (ok : 7 ≤ h)
theorem valid (s : Control) : (Pair.scaled (Pair.isKey s) false).valid (Pair.inputs s) ∧
    (Pair.cap (Pair.isKey s)).valid (Pair.inputs s) := by
  cases s <;> exact Pair.terms_valid _ _ _ _ _

theorem limit (key : Bool) :
    (pairCode L ok q key).count ≤ 26*(Q+5)+7 := by
  obtain ⟨_,_,_,_,hl,_,hr,_⟩ := shape 0 0 0 0 key
  have l := L.count (q:=q) (Pair.scaled key false) 0
  have u := L.count (q:=q) (Pair.cap key) 1
  simp only [Library.budget,hl,hr] at l u
  simp only [pairCode,body,Piece.join,Ports.wipe]
  omega

theorem short (key : Bool) (hh : 11 ≤ H) : (pairCode L ok q key).Small H := by
  obtain ⟨l,r⟩ := ExecutedPrice.basic hh key
  unfold pairCode body
  exact Piece.small _ _ (Piece.small _ _ (L.bounded _ (by omega) l) (L.bounded _ (by omega) r))
    (Ports.wipe_small _ _ _)

theorem evaluate (s : Control) (b : Bits k) (load : D.room.loaded (Pair.inputs s) b) :
    ∃ (t : ℕ) (z : Word × Word), Pair.dispatch.Runs s t (s,z) ∧
      (pairCode L ok q (Pair.isKey s)).Acts (A+3) (t+1) D.ext b (done D ok z) := by
  obtain ⟨vl,vr⟩ := valid s
  obtain ⟨_,_,_,_,_,hl,_,hr⟩ := shape 0 0 0 0 (Pair.isKey s)
  have up := D.ready (Pair.cap (Pair.isKey s)) 1 (by omega)
  have low := D.ready (Pair.scaled (Pair.isKey s) false) 0 (by omega)
  obtain ⟨t,x,hx,_,left⟩ := derive (by omega) (L.good (q:=q)) _ _ vl low b load
  obtain ⟨u,y,hy,_,_⟩ := derive (by omega) (L.good (q:=q)) _ _ vr up b load
  have run : Pair.dispatch.Runs s (t+(u+1)) (s,x,y) := Pair.dispatch_runs (hx.both hy)
  have both : (body L q (Pair.isKey s)).Acts (A+2) (t+(u+1)+1) (D.room.held 0) b
      (fun w => w (D.room.dst 0) = enc x ∧ w (D.room.dst 1) = enc y) := by
    rw [show t+(u+1)+1 = t+1+(u+1) by omega]
    apply left.seq
    intro w l keep
    obtain ⟨u',y',a,_,e⟩ := derive (by omega) (L.good (q:=q)) _ _ vr up w (Room.saved load keep)
    obtain ⟨rfl,rfl⟩ := unique hy a
    exact e.weaken (D.room.widen 0) (fun _ ans same =>
      ⟨(same _ (.inr ⟨0,by omega,rfl⟩)).trans l,ans⟩)
  refine ⟨_,(x,y),run,?_⟩
  have f : (pairCode L ok q (Pair.isKey s)).Acts (A+3) (t+(u+1)+1)
      (D.room.held 0) b (done D ok (x,y)) := by
    unfold pairCode
    apply both.after
    intro w l _
    let E := ports D ok
    apply (E.wiped w true).weaken (fun _ i => i)
    intro w' eq _
    subst w'
    exact ⟨(E.tidy_L _ _).trans l.1,(E.tidy_R _).trans l.2,E.initial w⟩
  exact f.weaken (fun _ e => .inl e) (fun _ e _ => e)
end Twin

end Coconut.ParallelStore.Tree

-- TreeDispatch
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Piece
variable (C : Piece q k)

theorem allocation {P : Code q k} {H : ℕ} {base : ℕ} (cap : base+C.count < q)
    (hp : Short P H) (hc : C.Small H) :
    let pc := C.seat base cap
    let ret := C.exitPC base cap
    let T := C.deploy base cap ret P
    Short T H ∧ (C.block pc ret).Installed T ∧
    (∀ a : Fin q, a.val < base ∨ base+C.count ≤ a.val → T.code a = P.code a) ∧
    ∀ (J : Fin k → Prop) b A t (L : Bits k → Prop), C.Acts A t J b L →
      C.Complete T pc ret J b A t L := by
  intro pc ret T
  have h : (C.block pc ret).Installed T := Block.installed _ P
  exact ⟨C.short base cap ret hp hc,h,C.keep _ _ _,
    fun _ _ _ _ _ run => run.complete (C.disjoint base cap) h⟩
end Piece

namespace Twin
variable {A H Q h r : ℕ} {D : Layout Pair.Slot k h r}
  (L : Library D.room A H Q) (ok : 7 ≤ h)

theorem dispatch {s : Control} {t : ℕ} {z : Pair.Result} (b : Bits k)
    (load : D.room.loaded (Pair.inputs s) b) (run : Pair.dispatch.Runs s t z) :
    z.1 = s ∧ (pairCode L ok q (Pair.isKey s)).Acts (A+3) (t+1) D.ext b (done D ok z.2) := by
  obtain ⟨u,y,e,m⟩ := evaluate (q:=q) L ok s b load
  obtain ⟨rfl,rfl⟩ := unique run e
  exact ⟨rfl,m⟩

theorem first {s : Control} {t : ℕ} {z : Pair.Result} (b : Bits k)
    (load : D.room.loaded (Pair.inputs s) b) (run : Pair.dispatch.Runs s t z)
    {P : Code q k} {pc : Fin (pairCode L ok q (Pair.isKey s)).count ↪ Fin q} {ret : Fin q}
    (sep : ∀ i,pc i ≠ ret)
    (inst : ((pairCode L ok q (Pair.isKey s)).block pc ret).Installed P) :
    z.1 = s ∧ (pairCode L ok q (Pair.isKey s)).Complete P pc ret D.ext b (A+3) (t+1)
      (done D ok z.2) := by
  have a := dispatch (q:=q) L ok b load run
  exact ⟨a.1,a.2.complete sep inst⟩
end Twin

end Coconut.ParallelStore.Tree
