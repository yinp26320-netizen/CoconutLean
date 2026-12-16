import Coconut.NativeStoreSlice
import Coconut.D3MomentRecordTape

/-!
# Protected traces, composable table fragments and the D.3 gate interface

Original proofs by the Coconut project's second mathematical lead
(第二数学负责人), reviewed by the mathematical lead (…7bed).
Package fifteen, manifest SHA-256
4c6743cc00a90b26fff0d78396e1cb2b664205ba61de3932ad5a3d74ede72a0b.
Integrated by Codex …1139 on the 145-page draft e882d36c.
The three sources follow the manifest order. Their local imports are
replaced by the project imports above (2333797a, 2c579687).

A primitive receives fresh private slots. Its trace keeps the protected
slots intact even at intermediate times. The caller owns the two clearing
instructions outside the primitive and the separation of return labels.
-/

/- TreeTrace.lean -/
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}


abbrev State (q k : ℕ) := Config q 4 k
abbrev Bits (k : ℕ) := Bank 4 k
abbrev Code (q k : ℕ) := Table q 4 k

def enc (x : Word) : List (Fin 4) := x.map fun a => if a then 1 else 0

structure Trace (P : Code q k) (inside : Fin q → Prop) (keep : Fin k → Prop)
    (x y : State q k) (d : ℕ) : Prop where
  last : (next P)^[d] x = y
  mid : ∀ i < d, inside ((next P)^[i] x).pc ∧ ¬ halted P.control ((next P)^[i] x)
  save : ∀ i ≤ d, ∀ j, keep j → ((next P)^[i] x).stacks j = x.stacks j

namespace Trace
variable {P : Code q k} {U V : Fin q → Prop} {J K : Fin k → Prop}
  {x y z : State q k} {t u : ℕ}

theorem mono (h : Trace P U J x y t) (a : ∀ i, U i → V i) (b : ∀ j, K j → J j) :
    Trace P V K x y t :=
  ⟨h.last,fun i hi => ⟨a _ (h.mid i hi).1,(h.mid i hi).2⟩,
    fun i hi j hj => h.save i hi j (b j hj)⟩

theorem keeps (h : Trace P U J x y t) (j) (hj : J j) : y.stacks j = x.stacks j :=
  h.last ▸ h.save t le_rfl j hj

theorem cat (a : Trace P U J x y t) (b : Trace P U J y z u) : Trace P U J x z (t+u) := by
  refine ⟨by rw [Nat.add_comm,Function.iterate_add_apply,a.last,b.last],?_,?_⟩
  · intro i hi
    by_cases low : i < t
    · exact a.mid i low
    rw [← Nat.sub_add_cancel (show t ≤ i by omega),Function.iterate_add_apply,a.last]
    exact b.mid _ (by omega)
  · intro i hi j hj
    by_cases low : i ≤ t
    · exact a.save i low j hj
    rw [← Nat.sub_add_cancel (show t ≤ i by omega),Function.iterate_add_apply,a.last]
    exact (b.save _ (by omega) j hj).trans (a.keeps j hj)

theorem walk (h : Trace P U J x y t) : Walk P (fun i => (next P)^[i] x) t :=
  fun i hi => ⟨(Function.iterate_succ_apply' _ _ _).symm,(h.mid i hi).2⟩

theorem one (eq : next P x = y) (active : ¬halted P.control x) (pc : U x.pc)
    (same : ∀ j, J j → y.stacks j = x.stacks j) : Trace P U J x y 1 := by
  refine ⟨eq,?_,?_⟩
  · intro i hi
    obtain rfl : i=0 := by omega
    exact ⟨pc,active⟩
  · intro i hi j hj
    obtain rfl|rfl : i=0 ∨ i=1 := by omega
    · rfl
    · change (next P x).stacks j = _
      rw [eq,same j hj]

theorem groups (h : Trace P U J x y t) :
    Groups.run (steps P t) (pack x 0) = pack y 0 ∧
    ∀ j ≤ 3*t, let v := Groups.run ((steps P t).take j) (pack x 0)
      (∀ i, |v i| ≤ 1) ∧ v (regIndex q 4 k carrier) = 1 ∧
      (∀ i, J i → v (regIndex q 4 k (data (stack i))) = Stack.encode (x.stacks i)) ∧
      (j < 3*t → U ((next P)^[j/3] x).pc) ∧
      ∀ a, v (regIndex q 4 k (data a)) = values ((next P)^[j/3] x) 0 a := by
  obtain ⟨e,b⟩ := physical h.walk
  refine ⟨e.trans (congrArg (fun w => pack w 0) h.last),?_⟩
  intro j hj
  have r := b j hj
  refine ⟨r.1,r.2.1,?_,fun hj' => (h.mid _ (by omega)).1,r.2.2⟩
  intro i hi
  exact (r.2.2 (stack i)).trans (congrArg Stack.encode (h.save (j/3) (by omega) i hi))

end Trace

end Coconut.ParallelStore.Tree

/- TreePiece.lean -/
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}


structure Piece (q k : ℕ) where
  count : ℕ
  start : Fin count
  row : (Fin count ↪ Fin q) → Fin q → Fin count → Heads 4 k → RuleX q 4 k

namespace Piece
variable (f g : Piece q k)

def block (pc : Fin f.count ↪ Fin q) (ret : Fin q) : Block q 4 k f.count :=
  ⟨pc,f.row pc ret⟩
def Small (H : ℕ) :=
  ∀ pc ret i h j, ((f.row pc ret i h).write j).front.length ≤ H

def li {n m : ℕ} : Fin n ↪ Fin (n+m) where
  toFun i := finSumFinEquiv (.inl i : Fin n ⊕ Fin m)
  inj' := fun _ _ e => Sum.inl.inj (finSumFinEquiv.injective e)
def ri {n m : ℕ} : Fin m ↪ Fin (n+m) where
  toFun i := finSumFinEquiv (.inr i : Fin n ⊕ Fin m)
  inj' := fun _ _ e => Sum.inr.inj (finSumFinEquiv.injective e)

def join : Piece q k where
  count := f.count + g.count
  start := li f.start
  row pc ret i := Sum.elim (f.row (li.trans pc) (pc (ri g.start)))
    (g.row (ri.trans pc) ret) (finSumFinEquiv.symm i)

variable {P : Code q k} (pc : Fin (f.count+g.count) ↪ Fin q) (ret : Fin q)
theorem split (a : ((join f g).block pc ret).Installed P) :
    (f.block (li.trans pc) (pc (ri g.start))).Installed P ∧
    (g.block (ri.trans pc) ret).Installed P := by
  let e : (Fin f.count ⊕ Fin g.count) ≃ Fin (f.count + g.count) := finSumFinEquiv
  let select := Sum.elim (f.row (li.trans pc) (pc (ri g.start))) (g.row (ri.trans pc) ret)
  constructor
  · intro i h
    have pick : e.symm (li (m := g.count) i) = .inl i := e.symm_apply_apply (.inl i)
    exact (a (li (m := g.count) i) h).trans (congrArg (fun z => some (select z h)) pick)
  · intro i h
    have pick : e.symm (ri (n := f.count) i) = .inr i := e.symm_apply_apply (.inr i)
    exact (a (ri (n := f.count) i) h).trans (congrArg (fun z => some (select z h)) pick)

theorem small {H : ℕ} (u : f.Small H) (v : g.Small H) : (join f g).Small H := by
  intro a r i h j
  simp only [join]
  cases finSumFinEquiv.symm i with
  | inl x => exact u _ _ x _ _
  | inr x => exact v _ _ x _ _

def Acts (A t : ℕ) (J : Fin k → Prop) (b : Bits k) (goal : Bits k → Prop) :=
  ∀ (P : Code q k) (pc : Fin f.count ↪ Fin q) (ret : Fin q),
    (f.block pc ret).Installed P →
    ∃ d w, 0 < d ∧ d ≤ A*t ∧ goal w ∧
      Trace P (Set.range pc) J ⟨pc f.start,b⟩ ⟨ret,w⟩ d

variable {f g} {A t u : ℕ} {J K : Fin k → Prop} {b : Bits k} {L R : Bits k → Prop}

theorem Acts.weaken (x : f.Acts A t J b L) (keep : ∀ i,K i → J i)
    (finish : ∀ w, L w → (∀ i, J i → w i = b i) → R w) : f.Acts A t K b R := by
  intro p a r h
  obtain ⟨d,w,lo,hi,out,tr⟩ := x p a r h
  exact ⟨d,w,lo,hi,finish w out tr.keeps,tr.mono (fun _ z => z) keep⟩

theorem Acts.seq (x : f.Acts A t J b L)
    (y : ∀ w, L w → (∀ i, J i → w i = b i) → g.Acts A u J w R) :
    (join f g).Acts A (t+u) J b R := by
  intro p a r h
  obtain ⟨l,r'⟩ := split f g a r h
  obtain ⟨d,w,lo,hi,out,tr⟩ := x p (li.trans a) (a (ri g.start)) l
  obtain ⟨e,z,lo',hi',ans,tail⟩ := y w out tr.keeps p (ri.trans a) r r'
  have rise {n m : ℕ} (i : Fin n ↪ Fin m) (j : Fin m ↪ Fin q) :
      ∀ s, s ∈ Set.range (i.trans j) → s ∈ Set.range j := by
    rintro _ ⟨u,rfl⟩
    exact ⟨i u,rfl⟩
  refine ⟨d+e,z,by omega,by rw [Nat.mul_add];exact Nat.add_le_add hi hi',ans,?_⟩
  exact (tr.mono (rise li a) (fun _ z => z)).cat (tail.mono (rise ri a) (fun _ z => z))

end Piece

end Coconut.ParallelStore.Tree

/- TreePort.lean -/
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}


/-- L and R are the two operand slots. Every slot outside them that is
not in protect is a private temporary. -/
structure Ports (k : ℕ) where
  L : Fin k
  R : Fin k
  protect : Fin k → Prop
  mask : DecidablePred protect
  distinct : L ≠ R
  left_free : ¬protect L
  right_free : ¬protect R

namespace Ports
variable (D : Ports k)

def fresh (b : Bits k) := ∀ i, ¬D.protect i → i ≠ D.L → i ≠ D.R → b i = []
def released (w : Bits k) := ∀ i, ¬D.protect i → i ≠ D.L → w i = []

/-- Primitive implementation contract. The common wrapper clears private
scratch at entry, then clears it and the right operand on return. The
primitive can leave arbitrary rubbish outside protect and L. -/
def Core (g : Gate) (C : Piece q k) (A : ℕ) :=
  ∀ (x y z : Word) (t : ℕ), g.valid (F4ReciprocalBitStream.valueLE y) →
    g.apply.Runs (x,y) t z →
    ∀ (P : Code q k) (pc : Fin C.count ↪ Fin q) (ret : Fin q),
    (∀ i,pc i ≠ ret) → (C.block pc ret).Installed P →
    ∀ b : Bits k, D.fresh b → b D.L = enc x → b D.R = enc y →
    ∃ (d : ℕ) (w : Bits k), 0 < d ∧ d ≤ A*(t+1) ∧ w D.L = enc z ∧
      Trace P (Set.range pc) D.protect ⟨pc C.start,b⟩ ⟨ret,w⟩ d

/-- The size of each prefix must be bounded on all observations.
The choice of the addresses and of the continuation is unrestricted. -/
structure Primitive (D : Ports k) (q : ℕ) (g : Gate) (A H : ℕ) where
  code : Piece q k
  small : code.Small H
  runs : D.Core g code A

end Ports

end Coconut.ParallelStore.Tree
