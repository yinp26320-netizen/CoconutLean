import Coconut.F3PhysicalClock

namespace Coconut.F3Stash
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host q k prod rowPort)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
open ExecutedPrice.RealClock
open F4ReciprocalBitStream (frame recordBit)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (coefficientBits)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {D : ℕ}


/-! A single parallel stack instruction per FactorLoop tick from
putScale through the pair dispatch, with both original frames read-only. -/
abbrev Cfg (D : ℕ) := Config (q D) 4 k
abbrev B := Bank 4 k
def bits (w : Word) := w.map glyph

inductive Lane where
  | scale | prior | x | b | src | rev | val | tmp | y | count | a | sq | sign | sd | s
  | m0 | m1 | m2 | m3 | m5 | m6 | r0 | r2
  deriving DecidableEq

def port : Lane ↪ Fin k where
  toFun
    | .scale => 8 | .prior => 136 | .x => 110 | .b => 111 | .src => 112 | .rev => 113
    | .val => 114 | .tmp => 115 | .y => 117 | .count => 118 | .a => 119 | .sq => 120
    | .sign => 121 | .sd => 122 | .s => 123
    | .m0 => 89 | .m1 => 90 | .m2 => 91 | .m3 => 92 | .m5 => 94 | .m6 => 95
    | .r0 => 125 | .r2 => 127
  inj' := by intro i j e; cases i <;> cases j <;> first | rfl | contradiction

inductive Tag where
  | scale | node | flip | start (m : Bool) | read (m : Bool) | dbl (d : Bool)
  | back (m : Bool) | done (m : Bool) | marks
  deriving DecidableEq

def offset : Tag → ℕ
  | .scale => 2^20 | .node => 2^20+1 | .flip => 2^20+2
  | .start m => 2^20+3+m.toNat | .read m => 2^20+5+m.toNat
  | .dbl d => 2^20+7+d.toNat | .back m => 2^20+9+m.toNat
  | .done m => 2^20+11+m.toNat | .marks => 2^20+13

theorem limits (t : Tag) : 2^20 ≤ offset t ∧ offset t < 2^20+14 := by
  cases t <;> first | decide | (rename_i b; cases b <;> decide)

def pc (D : ℕ) : Tag ↪ Fin (q D) where
  toFun t := ⟨D+offset t,by have := limits t; unfold q; omega⟩
  inj' := by
    intro i j e
    have h : offset i = offset j := Nat.add_left_cancel (congrArg Fin.val e)
    cases i <;> cases j <;> try rfl
    all_goals try contradiction
    all_goals casesm* Bool <;> first | rfl | contradiction


def entry (D : ℕ) := pc D .scale
def exit (D : ℕ) := (prod D).pc (ProductBlock.first .ml)

def internal (D : ℕ) (i : Fin (q D)) := D+2^20 ≤ i.val ∧ i.val < D+2^20+14

theorem pc_bound (D : ℕ) (t : Tag) : internal D (pc D t) := by
  unfold internal
  have h : (pc D t).val = D+offset t := rfl
  have := limits t
  omega


def outer (i : Fin k) := i.val ≠ 8 ∧ i.val ≠ 136 ∧ (i.val < 89 ∨ 130 < i.val)

theorem off {i : Fin k} (h : outer i) : ∀ l, port l ≠ i := by
  rintro l rfl
  unfold outer at h
  cases l <;> revert h <;> decide

inductive Op where
  | keep | clear | pop | copy (other : Lane) | push (g : Fin 4) | lit (g : Fin 4)

  | zeros | fromTmp (d : Bool) | len | prec

abbrev Ops := Lane → Op
abbrev Local := Lane → Tape
abbrev Heads := Lane → Option (Fin 4)

def act (l : Lane) : Op → Edit 4 k
  | .keep => ⟨[],.copy (port l)⟩
  | .clear => ⟨[],.empty⟩
  | .pop => ⟨[],.tail (port l)⟩
  | .copy j => ⟨[],.copy (port j)⟩
  | .push g => ⟨[g],.copy (port l)⟩
  | .lit g => ⟨[g],.empty⟩

  | .zeros => ⟨[0,0],.copy (port l)⟩
  | .fromTmp d => ⟨if d then [0] else [],.copy (port .tmp)⟩
  | .len => ⟨[],.copy 0⟩
  | .prec => ⟨[],.copy 133⟩

def effect (b : B) (v : Local) (l : Lane) : Op → Tape
  | .keep => v l
  | .clear => []
  | .pop => (v l).tail
  | .copy j => v j
  | .push g => g :: v l
  | .lit g => [g]

  | .zeros => 0::0::v l
  | .fromTmp d => if d then 0::v .tmp else v .tmp
  | .len => b 0
  | .prec => b 133

def command (D : ℕ) (h : Heads) : Tag → Fin (q D) × Ops
  | .scale =>
    match h .s with
    | some g => (pc D .scale,fun | .s => .pop | .scale => .push g | _ => .keep)
    | none => (pc D .node,fun | .scale => .push 2 | .count => .push 0 | _ => .keep)
  | .node =>
    match h .x with
    | some g => (pc D .node,fun | .x => .pop | .prior => .push g | _ => .keep)
    | none => (pc D .flip,fun | .prior => .push 2 | _ => .keep)
  | .flip =>
    match h .a,h .b with
    | some g,_ => (pc D .flip,fun | .a => .pop | .m5 => .push g | _ => .keep)
    | none,some g => (pc D .flip,fun | .b => .pop | .m6 => .push g | _ => .keep)
    | none,none => (pc D (.start false),fun | .src => .len | _ => .keep)
  | .start m => (pc D (.read m),fun | .src => .pop | .rev => .push 2 | _ => .keep)
  | .read m =>
    let g := (h .src).getD 3
    if g.val < 2 then
      if m then (pc D (.dbl (decide (g=1))),fun | .src => .pop | .rev => .push g | _ => .keep)
      else (pc D (.read false),fun | .src => .pop | .rev | .val => .push g | _ => .keep)
    else (pc D (.back m),fun | .src => .pop | .rev => .push g | _ => .keep)
  | .dbl d =>
    if (h .val).isSome then
      (pc D (.dbl d),fun | .val => .pop | .tmp => .zeros | _ => .keep)
    else (pc D (.read true),fun | .val => .fromTmp d | .tmp => .clear | _ => .keep)
  | .back m =>
    match h .rev with
    | some g => (pc D (.back m),fun | .rev => .pop | .src => .push g | _ => .keep)
    | none => (pc D (.done m),fun _ => .keep)
  | .done false =>
    (pc D (.start true),fun | .m2 => .copy .val | .val => .clear | .src => .prec | _ => .keep)
  | .done true =>
    (pc D .marks,fun | .src => .clear | .count => .zeros | _ => .keep)
  | .marks =>
    if (h .val).isSome then (pc D .marks,fun | .val => .pop | .count => .push 0 | _ => .keep)
    else (exit D, fun
      | .m0 => .copy .sign | .m1 => .copy .sq | .m3 => .copy .y | .r2 => .copy .count
      | .r0 => .lit (Dual.mark (decide (h .sd = some 1)))
      | .sign | .sq | .sd | .y | .count => .clear
      | _ => .keep)

def edits (o : Ops) : Fin k → Edit 4 k :=
  Function.extend port (fun l => act l (o l)) (fun i => ⟨[],.copy i⟩)

def rule (D : ℕ) (t : Tag) (h : Fin k → Option (Fin 4)) : RuleX (q D) 4 k :=
  let c := command D (h ∘ port) t
  ⟨c.1,edits c.2⟩

def attach (P : Host D) : Host D where
  code := Function.extend (pc D) (fun t h => some (rule D t h)) P.code

def Installed (P : Host D) := ∀ t h, P.code (pc D t) h = some (rule D t h)

theorem installed (P : Host D) : Installed (attach P) := by
  intro t h
  simp only [attach,(pc D).injective.extend_apply]

theorem outside (P : Host D) {i : Fin (q D)} (h : ¬internal D i) :
    (attach P).code i = P.code i := by
  have han : ¬∃ t, pc D t = i := by rintro ⟨t,rfl⟩; exact h (pc_bound _ _)
  simp only [attach,Function.extend_apply' _ _ _ han]

theorem small (o : Ops) (i : Fin k) : ((edits o i).front).length ≤ 2 := by
  by_cases e : ∃ l, port l = i
  · obtain ⟨l,rfl⟩ := e
    simp only [edits,port.injective.extend_apply]
    cases o l <;> simp [act]
    split <;> decide
  simp only [edits,Function.extend_apply' _ _ _ e,List.length_nil,Nat.zero_le]

theorem short {P : Host D} {H : ℕ} (old : Short P H) (pos : 2 ≤ H) :
    Short (attach P) H := by
  intro b i
  by_cases e : ∃ t, pc D t = b.1
  · obtain ⟨t,ht⟩ := e
    simp only [ParallelStore.edit,ParallelStore.decode,← ht,attach,(pc D).injective.extend_apply,rule]
    exact (small _ i).trans pos
  simp only [ParallelStore.edit,ParallelStore.decode,attach,Function.extend_apply' _ _ _ e]
  exact old b i


theorem Installed.inherit_rows {P Q : Host D} (ins : Installed P)
    (h : ∀ i, internal D i → Q.code i = P.code i) : Installed Q := by
  intro t u
  rw [h _ (pc_bound _ _),ins]

end
end Coconut.F3Stash

namespace Coconut.F3Stash
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host q k prod rowPort)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
open ExecutedPrice.RealClock
open F4ReciprocalBitStream (frame recordBit)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (coefficientBits)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {D : ℕ}


def file (b : B) (v : Local) : B := Function.extend port v b

theorem at_port (b : B) (v : Local) (l : Lane) :
    file b v (port l) = v l := port.injective.extend_apply _ _ _

theorem away (b : B) (v : Local) {i : Fin k} (no : ∀ l, port l ≠ i) :
    file b v i = b i := by
  simp only [file,Function.extend_apply' _ _ _ (not_exists.mpr no)]

def pos (b : B) (j : Fin (q D)) (v : Local) : Cfg D := ⟨j,file b v⟩
def heads (v : Local) : Heads := fun l => (v l).head?

theorem update (b : B) (v w : Local) (o : Ops) (eff : ∀ i, effect b v i (o i) = w i) :
    (fun i => (edits o i).read (file b v)) = file b w := by
  funext i
  by_cases e : ∃ l, port l = i
  · obtain ⟨l,rfl⟩ := e
    rw [at_port,← eff]
    simp only [edits,port.injective.extend_apply]
    have l0 := away b v (i:=0) (off (by unfold outer; decide))
    have l1 := away b v (i:=133) (off (by unfold outer; decide))
    cases o l <;> simp [act,Edit.read,ParallelStore.Origin.read,at_port,effect,l0,l1]
    split <;> rfl
  simp only [edits,Function.extend_apply' _ _ _ e,Edit.read,ParallelStore.Origin.read,
    List.nil_append,away _ _ (not_exists.mp e)]


variable {P : Host D} {b : B} {x y : Cfg D} {n : ℕ}

structure Run (P : Host D) (x y : Cfg D) (n : ℕ) : Prop where
  last : (ParallelStore.next P)^[n] x = y
  live : ∀ j<n, internal D ((ParallelStore.next P)^[j] x).pc ∧
    ¬halted P.control ((ParallelStore.next P)^[j] x)
  save : ∀ j≤n, ∀ i, outer i →
    ((ParallelStore.next P)^[j] x).stacks i = x.stacks i
  reserve : ∀ j≤n, ((ParallelStore.next P)^[j] x).pc ≠ exit D →
    ((ParallelStore.next P)^[j] x).stacks 125 = x.stacks 125

theorem inside_not_exit {i : Fin (q D)} (h : internal D i) : i ≠ exit D := by
  intro e
  have lo := h.1
  rw [e] at lo
  change D+2^20 ≤ D+23+(FrontSpace.mulIndex (ProductBlock.first .ml)).val at lo
  omega

theorem Run.join {z : Cfg D} {m : ℕ} (g : Run P x y m) (f : Run P y z n) :
    Run P x z (m+n) := by
  have eq (i : ℕ) : (ParallelStore.next P)^[m+i] x = (ParallelStore.next P)^[i] y := by
    rw [Nat.add_comm,Function.iterate_add_apply,g.last]
  refine ⟨(eq _).trans f.last,?_,?_,?_⟩
  · intro i hi
    by_cases h : i<m
    · exact g.live i h
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [eq]
    exact f.live a (by omega)
  · intro i hi r off
    by_cases h : i≤m
    · exact g.save i h r off
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ i)
    rw [eq]
    have keep := g.save m le_rfl r off
    rw [g.last] at keep
    exact (f.save a (by omega) r off).trans keep

  · intro i hi ne
    by_cases h : i≤m
    · exact g.reserve i h ne
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ i)
    rw [eq] at ne ⊢
    have low := inside_not_exit (f.live 0 (by omega)).1
    have safe := g.reserve m le_rfl (by rw [g.last]; exact low)
    rw [g.last] at safe
    exact (f.reserve a (by omega) ne).trans safe

theorem reserved (D : ℕ) (h : Heads) (t : Tag) :
    (command D h t).1 = exit D ∨ (command D h t).2 .r0 = .keep := by
  cases t with
  | scale => simp only [command]; cases h .s <;> exact Or.inr rfl
  | node => simp only [command]; cases h .x <;> exact Or.inr rfl
  | flip => simp only [command]; cases h .a <;> cases h .b <;> exact Or.inr rfl
  | start => exact Or.inr rfl
  | read m =>
    cases m <;> simp only [command] <;> split <;> exact Or.inr rfl
  | dbl => simp only [command]; split <;> exact Or.inr rfl
  | back => simp only [command]; cases h .rev <;> exact Or.inr rfl
  | done m => cases m <;> exact Or.inr rfl
  | marks => simp only [command]; split
             · exact Or.inr rfl
             · exact Or.inl rfl

theorem issue (ins : Installed P) (t : Tag) (v : Local) (r : Fin (q D)) (w : Local)
    (cmd : (command D (heads v) t).1 = r)
    (eff : ∀ i, effect b v i ((command D (heads v) t).2 i) = w i) :
    Run P (pos b (pc D t) v) (pos b r w) 1 := by
  have eye : ((fun i => (file b v i).head?) ∘ port) = heads v := by
    funext i
    exact congrArg List.head? (at_port b v i)
  obtain ⟨st,live,_⟩ := ParallelStore.write_at (b:=file b v)
    (ins t (fun i => (file b v i).head?))
  simp only [rule,eye,cmd] at st
  rw [update b v w _ eff] at st
  refine ⟨st,?_,?_,?_⟩
  · intro j h
    obtain rfl : j=0 := by omega
    exact ⟨pc_bound _ _,live⟩
  · intro j h i hi
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · rfl
    rw [Function.iterate_one,show ParallelStore.next P (pos b (pc D t) v) = pos b r w from st]
    exact (away b w (off hi)).trans (away b v (off hi)).symm

  · intro j h ne
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · rfl
    rw [Function.iterate_one,show ParallelStore.next P (pos b (pc D t) v) = pos b r w from st] at ne ⊢
    rcases reserved D (heads v) t with e|e
    · exact (ne (cmd.symm.trans e)).elim
    change file b w (port .r0) = file b v (port .r0)
    rw [at_port,at_port,← eff,e]
    rfl

theorem idle (P : Host D) (x : Cfg D) : Run P x x 0 := by
  refine ⟨rfl,by simp,?_,by simp⟩
  intro i hi j _
  have : i = 0 := by simpa using hi
  rw [this]; rfl


theorem Run.first (g : Run P x y n) (i : ℕ) (hi : i < n) :
    ((ParallelStore.next P)^[i] x).pc ≠ exit D ∧
      D+3 < ((ParallelStore.next P)^[i] x).pc.val := by
  have h := (g.live i hi).1.1
  exact ⟨inside_not_exit (g.live i hi).1,by omega⟩

theorem Run.physical (g : Run P x y n) :
    let c := fun i => (ParallelStore.next P)^[i] x
    ParallelStore.Walk P c n ∧ (ParallelStore.steps P n).length = 3*n ∧
    Groups.run (ParallelStore.steps P n) (C7R6StackTable.pack x 0) =
      C7R6StackTable.pack y 0 ∧
    ∀ j ≤ 3*n,
      let v := Groups.run ((ParallelStore.steps P n).take j) (C7R6StackTable.pack x 0)
      (∀ i, |v i| ≤ 1) ∧ v (C7R6StackTable.regIndex (q D) 4 k C7R6StackTable.carrier) = 1 ∧
      ∀ a, v (C7R6StackTable.regIndex (q D) 4 k (C7R6StackTable.data a)) =
        C7R6StackTable.values (c (j/3)) 0 a := by
  intro c
  have go : ParallelStore.Walk P c n := fun i h =>
    ⟨(Function.iterate_succ_apply' _ _ _).symm,(g.live i h).2⟩
  exact ⟨go,ParallelStore.length _ _,(ParallelStore.physical go).1.trans
    (congrArg (fun u => C7R6StackTable.pack u 0) g.last),(ParallelStore.physical go).2⟩


end
end Coconut.F3Stash

namespace Coconut.F3Stash
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host q k prod rowPort)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
open ExecutedPrice.RealClock
open F4ReciprocalBitStream (frame recordBit)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (coefficientBits)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {D : ℕ}


structure Data where
  sign : Bool
  sq : Bool
  sd : Bool
  y : Word

/-- The copies of y, and the accumulator and fraction signs, have separate lanes. -/
def image (u : Data) (sc prior : Tape) (x a b s ar br len count : Word)
    (src rev : Tape) (w t : Word) : Local
  | .scale => sc | .prior => prior | .x => bits x | .a => bits a | .b => bits b
  | .s => bits s | .m5 => bits ar | .m6 => bits br | .m2 => bits len
  | .src => src | .rev => rev | .val => bits w | .tmp => bits t
  | .count => bits count | .y => bits u.y
  | .sq => bits [u.sq] | .sign => bits [u.sign] | .sd => bits [u.sd]
  | _ => []

structure Context where
  u : Data
  sc : Tape
  prior : Tape
  ar : Word
  br : Word
  len : Word

def box (c : Context) (src rev : Tape) (w t : Word) :=
  image c.u c.sc c.prior [] [] [] [] c.ar c.br c.len (false::c.u.y) src rev w t

def state (D : ℕ) (z : B) (c : Context) (m : Bool) : Expand.PC → Cfg D
  | .start r src => pos z (pc D (.start r)) (box c src [] [] [])
  | .read r src rev w => pos z (pc D (.read r)) (box c src rev w [])
  | .double d src rev w t => pos z (pc D (.dbl d)) (box c src rev w t)
  | .back src rev w => pos z (pc D (.back m)) (box c src rev w [])
  | .done src w => pos z (pc D (.done m)) (box c src [] w [])
  | .fault => pos z (pc D .scale) (box c [] [] [] [])

def Good (m : Bool) : Expand.PC → Prop
  | .start r _ | .read r _ _ _ => m = r
  | .double .. => m = true
  | .fault => False
  | _ => True

variable {P : Host D} (ins : Installed P) (z : B) (c : Context) (m : Bool)
include ins

theorem expand_one {u v : Expand.PC} (h : Good m u) (e : Expand.fetch u = .tick v)
    (ok : v ≠ .fault) :
    Good m v ∧ Run P (state D z c m u) (state D z c m v) 1 := by
  cases u with
  | fault => exact False.elim h
  | done => cases e
  | start r src =>
    cases src with
    | nil => cases e; contradiction
    | cons g src =>
      rw [Expand.fetch] at e
      split at e
      · rename_i hg
        subst g
        cases e
        exact ⟨h,issue ins (.start r) _ _ _ rfl (by intro l; cases l <;> rfl)⟩
      · cases e; contradiction
  | read r src rev w =>
    change m=r at h
    subst m
    cases src with
    | nil => cases e; contradiction
    | cons g src =>
      rw [Expand.fetch] at e
      split at e
      · rename_i hg
        have two : g=0 ∨ g=1 := by
          fin_cases g <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
        rcases two with rfl|rfl <;> cases r <;> cases e
        all_goals exact ⟨rfl,issue ins (.read _) _ _ _ rfl (by intro l; cases l <;> rfl)⟩
      · split at e
        · rename_i hg
          obtain ⟨rfl,rfl⟩ := hg
          cases e
          exact ⟨trivial,issue ins (.read r) _ _ _ rfl (by intro l; cases l <;> rfl)⟩
        · cases e; contradiction
  | double d src rev w t =>
    cases w with
    | nil =>
      cases e
      cases d <;> exact ⟨h,issue ins (.dbl _) _ _ _ rfl (by intro l; cases l <;> rfl)⟩
    | cons g w =>
      cases e
      exact ⟨h,issue ins (.dbl d) _ _ _ rfl (by intro l; cases l <;> rfl)⟩
  | back src rev w =>
    cases rev <;> cases e <;>
      exact ⟨trivial,issue ins (.back m) _ _ _ rfl (by intro l; cases l <;> rfl)⟩

theorem expand_run {u v : Expand.PC} {n : ℕ} (h : Good m u)
    (g : Walk Expand.fetch u n v) (endp : SignedCuts.Ended Expand.fetch v) :
    Run P (state D z c m u) (state D z c m v) n := by
  induction g with
  | refl => exact idle _ _
  | @next t r w i e tail ih =>
    have ok : r ≠ .fault := by
      rintro rfl
      exact SignedCuts.noLoop (SignedCuts.identity _) endp (b:=.fault) rfl tail
    obtain ⟨hv,a⟩ := expand_one ins z c m h e ok
    rw [Nat.add_comm]
    exact a.join (ih hv endp)

end
end Coconut.F3Stash

namespace Coconut.F3Stash
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host q k prod rowPort)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
open ExecutedPrice.RealClock
open F4ReciprocalBitStream (frame recordBit)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (coefficientBits)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {D : ℕ}


/-- Slot 118 gets the first zero on leaving putScale. The other two are
inserted on leaving prec. Thus even the unary doubling loop needs Short 2. -/
def source (u : Data) (prior : Tape) (a b s x : Word) :=
  image u [3] (3::prior) x a b s [] [] [] u.y [] [] [] []

def reread (u : Data) (sc pr : Tape) (a b l : Word) : Context :=
  ⟨u,sc,pr,a,b,l⟩

def ready (u : Data) (sc pr : Tape) (a b l w t : Word) :=
  image u sc pr [] [] [] [] a b l t [] [] w []

def sent (u : Data) (sc pr : Tape) (a b l count : Word) : Local
  | .scale => sc | .prior => pr | .m5 => bits a | .m6 => bits b
  | .m0 => bits [u.sign] | .m1 => bits [u.sq] | .m2 => bits l | .m3 => bits u.y
  | .r0 => [Dual.mark u.sd] | .r2 => bits count
  | _ => []

variable {P : Host D} (ins : Installed P) (z : B) (u : Data)
    (sc pr : Tape) (a b s x : Word)
include ins

theorem scale :
    Run P (pos z (entry D) (source u pr a b s x))
      (pos z (pc D .node)
        (image u (frame s.reverse) (3::pr) x a b [] [] [] [] (false::u.y) [] [] [] []))
      (s.length+1) := by
  have go (w : Word) (t : Tape) :
      Run P (pos z (pc D .scale) (image u t (3::pr) x a b w [] [] [] u.y [] [] [] []))
        (pos z (pc D .node) (image u (2::(w.reverse.map recordBit ++ t))
          (3::pr) x a b [] [] [] [] (false::u.y) [] [] [] [])) (w.length+1) := by
    induction w generalizing t with
    | nil => exact issue ins _ _ _ _ rfl (by intro l; cases l <;> rfl)
    | cons g w ih =>
      rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,
        List.singleton_append,List.length_cons,Nat.add_comm (w.length+1)]
      apply Run.join _ (ih (recordBit g::t))
      cases g <;> exact issue ins _ _ _ _ rfl (by intro l; cases l <;> rfl)
  exact go _ _

theorem node :
    Run P (pos z (pc D .node)
        (image u sc (3::pr) x a b [] [] [] [] (false::u.y) [] [] [] []))
      (pos z (pc D .flip)
        (image u sc (frame x.reverse ++ pr) [] a b [] [] [] [] (false::u.y) [] [] [] []))
      (x.length+1) := by
  have go (w : Word) (t : Tape) :
      Run P (pos z (pc D .node) (image u sc t w a b [] [] [] [] (false::u.y) [] [] [] []))
        (pos z (pc D .flip) (image u sc (2::(w.reverse.map recordBit ++ t))
          [] a b [] [] [] [] (false::u.y) [] [] [] [])) (w.length+1) := by
    induction w generalizing t with
    | nil => exact issue ins _ _ _ _ rfl (by intro l; cases l <;> rfl)
    | cons g w ih =>
      rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,
        List.singleton_append,List.length_cons,Nat.add_comm (w.length+1)]
      apply Run.join _ (ih (recordBit g::t))
      cases g <;> exact issue ins _ _ _ _ rfl (by intro l; cases l <;> rfl)
  simpa [frame,List.append_assoc] using go x (3::pr)

theorem flip :
    Run P (pos z (pc D .flip)
        (image u sc pr [] a b [] [] [] [] (false::u.y) [] [] [] []))
      (state D z (reread u sc pr a.reverse b.reverse []) false (.start false (z 0)))
      (a.length+(b.length+1)) := by
  let atFlip := fun l r t v => pos z (pc D .flip)
    (image u sc pr [] l r [] t v [] (false::u.y) [] [] [] [])
  have left (w t : Word) : Run P (atFlip w b t []) (atFlip [] b (w.reverse ++ t) [])
      w.length := by
    induction w generalizing t with
    | nil => exact idle _ _
    | cons g w ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm]
      apply Run.join _ (ih (g::t))
      exact issue ins .flip _ _ _ rfl (by intro l; cases l <;> rfl)
  have right (w t : Word) : Run P (atFlip [] w a.reverse t)
      (state D z (reread u sc pr a.reverse (w.reverse ++ t) []) false (.start false (z 0)))
      (w.length+1) := by
    induction w generalizing t with
    | nil => exact issue ins .flip _ _ _ rfl (by intro l; cases l <;> rfl)
    | cons g w ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        Nat.add_comm (w.length+1)]
      apply Run.join _ (ih (g::t))
      exact issue ins .flip _ _ _ rfl (by intro l; cases l <;> rfl)
  have l := left a []
  have r := right b []
  simp only [List.append_nil] at l r
  exact l.join r

theorem enterPrec (len : Word) (src : Tape) :
    Run P (state D z (reread u sc pr a b []) false (.done src len))
      (state D z (reread u sc pr a b len) true (.start true (z 133))) 1 :=
  issue ins (.done false) _ _ _ rfl (by intro l; cases l <;> rfl)

theorem enterMarks (len w : Word) (src : Tape) :
    Run P (state D z (reread u sc pr a b len) true (.done src w))
      (pos z (pc D .marks) (ready u sc pr a b len w (false::false::false::u.y))) 1 :=
  issue ins (.done true) _ _ _ rfl (by intro l; cases l <;> rfl)

theorem marks (l : Word) (j : ℕ) (t : Word) :
    Run P (pos z (pc D .marks) (ready u sc pr a b l (List.replicate j false) t))
      (pos z (pc D .marks) (ready u sc pr a b l [] (List.replicate j false ++ t))) j := by
  induction j generalizing t with
  | zero => exact idle _ _
  | succ j ih =>
    have endEq : List.replicate (j+1) false ++ t = List.replicate j false ++ (false::t) := by
      rw [List.replicate_add,List.append_assoc,List.replicate_one,List.singleton_append]
    rw [endEq,List.replicate_succ,show j+1 = 1+j by omega]
    apply Run.join _ (ih (false::t))
    exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)

theorem dispatch (l count : Word) :
    Run P (pos z (pc D .marks) (ready u sc pr a b l [] count))
      (pos z (exit D) (sent u sc pr a b l count)) 1 := by
  rcases u with ⟨sg,sq,sd,y⟩
  cases sd <;> exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)

end
end Coconut.F3Stash

namespace Coconut.F3Stash
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host q k prod rowPort)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
open ExecutedPrice.RealClock
open F4ReciprocalBitStream (frame recordBit)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (coefficientBits)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {D : ℕ}


/-- Untouched holes in the initial scratch segment. In particular the
auxiliary lanes that neither reader visits must not leak into Dual. -/
def Clean (z : B) := ∀ i : Fin k, 89 ≤ i.val → i.val ≤ 130 → (∀ l, port l ≠ i) → z i = []

def blank (sc pr : Tape) : Local
  | .scale => sc | .prior => pr
  | _ => []

def base (z : B) (sc pr : Tape) := file z (blank sc pr)

theorem base_clear {z : B} (cl : Clean z) (sc pr : Tape) (i : Fin k)
    (lo : 89 ≤ i.val) (hi : i.val ≤ 130) : base z sc pr i = [] := by
  by_cases h : ∃ l, port l = i
  · obtain ⟨l,rfl⟩ := h
    unfold base
    rw [at_port]
    cases l <;> first | rfl | contradiction
  exact (away _ _ (not_exists.mp h)).trans (cl i lo hi (not_exists.mp h))

theorem base_ext (z : B) (sc pr : Tape) :
    base z sc pr 8 = sc ∧ base z sc pr 136 = pr ∧
      ∀ i, outer i → base z sc pr i = z i :=
  ⟨at_port _ (blank sc pr) .scale,at_port _ (blank sc pr) .prior,
    fun _ h => away _ _ (off h)⟩

theorem bits_eq (w : Word) : F3ShiftRow.bits w = bits w := by
  induction w with
  | nil => rfl
  | cons d v ih =>
    change glyph d :: F3ShiftRow.bits v = _
    rw [ih]
    rfl

theorem cfg_eq {u v : Cfg D} (l : u.pc = v.pc) (r : ∀ i, u.stacks i = v.stacks i) :
    u = v := by
  cases u
  cases v
  congr 1
  exact funext r

theorem untouched {z : B} (cl : Clean z) (v : Local) (i : Fin k)
    (h : i.val=93 ∨ i.val=96 ∨ i.val=97 ∨ i.val=126 ∨ (128 ≤ i.val ∧ i.val ≤ 130)) :
    file z v i = [] := by
  have no : ∀ l, port l ≠ i := by
    rintro l rfl
    cases l <;> revert h <;> decide
  exact (away _ _ no).trans (cl i (by omega) (by omega) no)

theorem sent_eq (D : ℕ) {z : B} (cl : Clean z) (u : Data) (sc pr : Tape)
    (a b l count acc marks : Word) (ha : z 131 = F3ShiftRow.bits acc)
    (hm : z 132 = F3ShiftRow.bits marks) :
    pos z (exit D) (sent u sc pr a b l count) =
      Dual.start D (base z sc pr) u.sign u.sq u.sd count acc marks a l b u.y := by
  let v := sent u sc pr a b l count
  let w := Dual.input u.sign u.sq a l b u.y
  let t := Dual.load D (base z sc pr) u.sd count acc marks
  apply cfg_eq
  · rfl
  intro i
  change file z v i = ProductBlock.file (prod D) t w i
  by_cases mul : ∃ j, (prod D).lane j = i
  · obtain ⟨j,rfl⟩ := mul
    rw [ProductBlock.file_read]
    change file z v _ = F3ShiftRow.bits (w j)
    rw [bits_eq]
    fin_cases j
    · exact at_port z v .m0
    · exact at_port z v .m1
    · exact at_port z v .m2
    · exact at_port z v .m3
    · exact untouched cl v 93 (by decide)
    · exact at_port z v .m5
    · exact at_port z v .m6
    · exact untouched cl v 96 (by decide)
    · exact untouched cl v 97 (by decide)
  by_cases row : ∃ j, rowPort j = i
  · obtain ⟨j,rfl⟩ := row
    unfold t
    rw [Dual.row_at]
    fin_cases j
    · exact at_port z v .r0
    · exact untouched cl v 126 (by decide)
    · exact (at_port z v .r2).trans (bits_eq count).symm
    · exact untouched cl v 128 (by decide)
    · exact untouched cl v 129 (by decide)
    · exact untouched cl v 130 (by decide)
    · exact (away z v (i:=131) (off (by unfold outer; decide))).trans ha
    · exact (away z v (i:=132) (off (by unfold outer; decide))).trans hm
  have nm := not_exists.mp mul
  have nr := not_exists.mp row
  rw [ProductBlock.file_off _ _ _ _ nm]
  unfold t Dual.load
  rw [F3ShiftRow.file_off (Front.site D) _ _ (i:=i) nr]
  unfold base
  by_cases h : ∃ j, port j = i
  · obtain ⟨j,rfl⟩ := h
    rw [at_port,at_port]
    cases j <;> first
      | rfl
      | exact (nm 0 rfl).elim
      | exact (nm 1 rfl).elim
      | exact (nm 2 rfl).elim
      | exact (nm 3 rfl).elim
      | exact (nm 5 rfl).elim
      | exact (nm 6 rfl).elim
      | exact (nr 0 rfl).elim
      | exact (nr 2 rfl).elim
  rw [away _ _ (not_exists.mp h),away _ _ (not_exists.mp h)]

/-- The actual bank suffices. No caller needs to supply a second copy
or to fix the contents of any unrelated stack. -/
structure Start (c : Cfg D) (u : Data) (n : ℕ) (pr : Tape) (a b s x acc marks : Word) : Prop where
  label : c.pc = entry D
  read : ∀ l, c.stacks (port l) = source u pr a b s x l
  clean : Clean c.stacks
  len : c.stacks 0 = frame n.bits.reverse
  prec : c.stacks 133 = frame (binary (coefficientBits n))
  accum : c.stacks 131 = F3ShiftRow.bits acc
  shifts : c.stacks 132 = F3ShiftRow.bits marks

theorem Start.same {c : Cfg D} {u : Data} {n : ℕ} {pr : Tape} {a b s x acc marks : Word}
    (h : Start c u n pr a b s x acc marks) :
    c = pos c.stacks (entry D) (source u pr a b s x) := by
  apply cfg_eq h.label
  intro i
  change c.stacks i = file c.stacks _ i
  by_cases e : ∃ l, port l = i
  · obtain ⟨l,rfl⟩ := e
    rw [at_port,h.read]
  exact (away _ _ (not_exists.mp e)).symm

def initialEmpty (i : Fin k) :=
  (89 ≤ i.val ∧ i.val ≤ 109) ∨ (112 ≤ i.val ∧ i.val ≤ 116) ∨
    (124 ≤ i.val ∧ i.val ≤ 130)

theorem Start.of_ports {c : Cfg D} {u : Data} {n : ℕ} {pr : Tape} {a b s x acc m : Word}
    (label : c.pc = entry D)
    (len : c.stacks 0 = frame n.bits.reverse)
    (prec : c.stacks 133 = frame (binary (coefficientBits n)))
    (sc : c.stacks 8 = [3]) (prior : c.stacks 136 = 3::pr)
    (hx : c.stacks 110 = F3ShiftRow.bits x)
    (hb : c.stacks 111 = F3ShiftRow.bits b)
    (hy : c.stacks 117 = F3ShiftRow.bits u.y)
    (hy' : c.stacks 118 = F3ShiftRow.bits u.y)
    (ha : c.stacks 119 = F3ShiftRow.bits a)
    (hsq : c.stacks 120 = F3ShiftRow.bits [u.sq])
    (hsg : c.stacks 121 = F3ShiftRow.bits [u.sign])
    (hsd : c.stacks 122 = F3ShiftRow.bits [u.sd])
    (hs : c.stacks 123 = F3ShiftRow.bits s)
    (accum : c.stacks 131 = F3ShiftRow.bits acc)
    (shifts : c.stacks 132 = F3ShiftRow.bits m)
    (reset : ∀ i, initialEmpty i → c.stacks i = []) :
    Start c u n pr a b s x acc m := by
  refine ⟨label,?_,?_,len,prec,accum,shifts⟩
  · simp only [bits_eq] at hx hb hy hy' ha hsq hsg hsd hs
    intro l
    cases l <;> first
      | exact sc | exact prior | exact hx | exact hb | exact hy | exact hy'
      | exact ha | exact hsq | exact hsg | exact hsd | exact hs
      | exact reset _ (by unfold initialEmpty; decide)
  · intro i lo hi no
    apply reset
    have h : i.val ≠ 110 ∧ i.val ≠ 111 ∧ i.val ≠ 117 ∧ i.val ≠ 118 ∧
        i.val ≠ 119 ∧ i.val ≠ 120 ∧ i.val ≠ 121 ∧ i.val ≠ 122 ∧ i.val ≠ 123 :=
      ⟨fun e => no .x (Fin.ext e.symm),fun e => no .b (Fin.ext e.symm),
        fun e => no .y (Fin.ext e.symm),fun e => no .count (Fin.ext e.symm),
        fun e => no .a (Fin.ext e.symm),fun e => no .sq (Fin.ext e.symm),
        fun e => no .sign (Fin.ext e.symm),fun e => no .sd (Fin.ext e.symm),
        fun e => no .s (Fin.ext e.symm)⟩
    unfold initialEmpty
    omega

end
end Coconut.F3Stash

namespace Coconut.F3Stash
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host q k prod rowPort)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
open ExecutedPrice.RealClock
open F4ReciprocalBitStream (frame recordBit)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (coefficientBits)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {D : ℕ}


/-- Logical states at the interface to RatioRow and to Supply. -/
def first (u : Data) (n : ℕ) (pr ns ws r : Tape) (tab : ProductSweep.Tape)
    (a b s x : Word) : FactorLoop.PC :=
  .putScale (FactorLoop.constants n r) ⟨⟨[3],ns,ws⟩,3::pr,tab⟩
    ⟨u.sq,u.sd,u.y,u.y.map Sym.digit⟩ a b s x

def after (n : ℕ) (pr ns ws r : Tape) (tab : ProductSweep.Tape)
    (s x : Word) : FactorLoop.PC :=
  .head (FactorLoop.constants n r) ⟨⟨frame s.reverse,ns,ws⟩,frame x.reverse ++ pr,tab⟩

def request (u : Data) (n : ℕ) (a b : Word) :=
  FactorLoop.issued n u.sq u.sd a b u.y

def target (D : ℕ) (z : B) (u : Data) (n : ℕ) (pr : Tape) (a b s x acc m : Word) :=
  Dual.start D (base z (frame s.reverse) (frame x.reverse ++ pr))
    u.sign u.sq u.sd (FactorLoop.more n u.y) acc m a.reverse n.bits b.reverse u.y

section
open Inlet (join)
open FactorLoop (fetch constants)
variable {P : Host D} {c : Cfg D} {u : Data} {n : ℕ} {pr : Tape}
  {a b s x acc m : Word} (ins : Installed P) (h : Start c u n pr a b s x acc m)

include ins h
/-- Both traces share the same two Expand walks, including every doubling
and restoration. The only additional instruction is the link dispatch. -/
theorem build (ns ws r : Tape) (tab : ProductSweep.Tape) :
    ∃ i v, Walk fetch (first u n pr ns ws r tab a b s x) i v ∧
      fetch v = .pair (after n pr ns ws r tab s x) (request u n a b) ∧
      Run P c (target D c.stacks u n pr a b s x acc m) (i+1) := by
  let d : FactorLoop.PairData := ⟨u.sq,u.sd,u.y,u.y.map Sym.digit⟩
  let sc := frame s.reverse
  let p := frame x.reverse ++ pr
  let next : FactorLoop.Carry := ⟨⟨sc,ns,ws⟩,p,tab⟩
  let k := constants n r
  obtain ⟨i,r₁,_⟩ := Expand.run false n.bits.reverse
  obtain ⟨j,r₂,_⟩ := Expand.run true (binary (coefficientBits n))
  simp only [Expand.result,Bool.false_eq_true,↓reduceIte,List.reverse_reverse] at r₁
  rw [Expand.value] at r₂
  have len := FactorLoop.expand (FactorLoop.PC.len k.precision r next d a.reverse b.reverse)
    (by intro t v e; simp [fetch,e]) r₁
  have prec := FactorLoop.expand (FactorLoop.PC.prec k.length r next d a.reverse b.reverse n.bits)
    (by intro t v e; simp [fetch,e]) r₂
  have mark (l : ℕ) (t : List Sym) :
      Walk fetch (.marks k next u.sq u.sd a.reverse b.reverse n.bits u.y
        (List.replicate l false) t) l
        (.marks k next u.sq u.sd a.reverse b.reverse n.bits u.y []
          (List.replicate l (.digit false) ++ t)) := by
    induction l generalizing t with
    | zero => exact .refl
    | succ l ih =>
      rw [List.replicate_succ,List.replicate_add,List.append_assoc,List.replicate_one,
        List.singleton_append]
      exact .next rfl (ih _)
  have seq := join len (.next rfl (join prec (.next rfl (mark (coefficientBits n)
    (.digit false::.digit false::.digit false::u.y.map Sym.digit)))))
  have left := FactorLoop.scale k d a b s x ns ws pr tab
  have right := FactorLoop.node k d a b x pr tab ⟨sc,ns,ws⟩
  have start := join (join left right) (FactorLoop.flip k next d a b)
  refine ⟨_,_,join start seq,?_,?_⟩
  · unfold request FactorLoop.issued FactorLoop.more ellOf
    rw [List.map_append,List.map_replicate,List.replicate_add,List.append_assoc]
    rfl
  let z := c.stacks
  have init := ((scale ins z u pr a b s x).join (node ins z u sc pr a b x)).join
    (flip ins z u sc p a b)
  have e₁ : z 0 = frame n.bits.reverse := h.len
  have e₂ : z 133 = frame (binary (coefficientBits n)) := h.prec
  rw [e₁] at init
  have firstRead := expand_run ins z (reread u sc p a.reverse b.reverse []) false
    (u:=.start false (frame n.bits.reverse)) rfl r₁
    (SignedCuts.close_end rfl)
  have jump := enterPrec ins z u sc p a.reverse b.reverse n.bits (frame n.bits.reverse)
  rw [e₂] at jump
  have secondRead := expand_run ins z (reread u sc p a.reverse b.reverse n.bits) true
    (u:=.start true (frame (binary (coefficientBits n)))) rfl r₂
    (SignedCuts.close_end rfl)
  have last := enterMarks ins z u sc p a.reverse b.reverse n.bits
    (List.replicate (coefficientBits n) false) (frame (binary (coefficientBits n)))
  have move := marks ins z u sc p a.reverse b.reverse n.bits (coefficientBits n)
    (false::false::false::u.y)
  have shift : List.replicate (coefficientBits n) false ++ (false::false::false::u.y) =
      FactorLoop.more n u.y := by
    unfold FactorLoop.more ellOf
    rw [List.replicate_add,List.append_assoc]
    rfl
  rw [shift] at move
  have call := dispatch ins z u sc p a.reverse b.reverse n.bits (FactorLoop.more n u.y)
  rw [sent_eq D h.clean u sc p a.reverse b.reverse n.bits (FactorLoop.more n u.y)
    acc m h.accum h.shifts] at call
  have both := init.join (firstRead.join (jump.join (secondRead.join (last.join move))))
  have full := both.join call
  rw [← show c = pos z (entry D) (source u pr a b s x) from h.same] at full
  rw [Nat.add_comm 1 (coefficientBits n),Nat.add_comm 1 (j+(coefficientBits n+1))] at full
  exact full
end

end
end Coconut.F3Stash

namespace Coconut.F3Stash
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host q k prod rowPort)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
open ExecutedPrice.RealClock
open F4ReciprocalBitStream (frame recordBit)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (coefficientBits)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {D : ℕ}


theorem unique {α : Type} {F : α → Request α} {u v w l r : α} {i j : ℕ}
    {f g : Factors} (p : Walk F u i v) (a : F v = .pair l f)
    (q : Walk F u j w) (b : F w = .pair r g) :
    i=j ∧ l=r ∧ f=g := by
  obtain ⟨_,len,tail⟩ := SignedCuts.cut p q (SignedCuts.pair_end b)
  cases tail with
  | refl =>
    have eq := Request.pair.inj (a.symm.trans b)
    exact ⟨len.symm,eq⟩
  | next e _ => exact (SignedCuts.pair_end a _ e).elim

section
variable {P : Host D} {c : Cfg D} {u : Data} {n : ℕ} {pr ns ws r : Tape}
  {tab : ProductSweep.Tape} {a b s x acc m : Word} {i : ℕ} {f : Factors}
  (ins : Installed P) (h : Start c u n pr a b s x acc m)
include ins h

/-- The exact number of native instructions on *this* first-return path,
including the link transition. No lower-bound padding or operand oracle. -/
theorem execute {v w : FactorLoop.PC}
    (walk : Walk FactorLoop.fetch (first u n pr ns ws r tab a b s x) i v)
    (endp : FactorLoop.fetch v = .pair w f) :
    w = after n pr ns ws r tab s x ∧ f = request u n a b ∧
      Run P c (target D c.stacks u n pr a b s x acc m) (i+1) := by
  obtain ⟨j,_,g,e,p⟩ := build ins h ns ws r tab
  obtain ⟨rfl,l,eq⟩ := unique walk endp g e
  exact ⟨l,eq,p⟩

/-- Supply may still have a long continuation, but this return is the
unique pair reached after the given saved row. -/
theorem through {v w : Supply.PC} {accFrame : Tape}
    (walk : Walk Supply.fetch (.rows accFrame (first u n pr ns ws r tab a b s x)) i v)
    (endp : Supply.fetch v = .pair w f) :
    w = .rows accFrame (after n pr ns ws r tab s x) ∧ f = request u n a b ∧
      Run P c (target D c.stacks u n pr a b s x acc m) (i+1) := by
  obtain ⟨j,t,g,e,p⟩ := build ins h ns ws r tab
  have st : Supply.fetch (.rows accFrame t) =
      .pair (.rows accFrame (after n pr ns ws r tab s x)) (request u n a b) := by
    simp [Supply.fetch,e]
  obtain ⟨rfl,l,eq⟩ := unique walk endp ((SignedCuts.supply accFrame).walk g) st
  exact ⟨l,eq,p⟩

/-- Starting a clock at the previous ratio row takes one step to
enter stash. That step is the caller's. The dispatch is ours, so
the two counts cancel and precisely i native instructions remain. -/
theorem from_ratio {v w : FactorLoop.PC}
    (walk : Walk FactorLoop.fetch
      (.ratio (frame n.bits.reverse) (frame (binary (coefficientBits n)))
        (.d ⟨s,u.y,u.y.map Sym.digit,ws,r,tab,u.sq,a⟩ (.done x u.sd b pr ns))) i v)
    (endp : FactorLoop.fetch v = .pair w f) :
    w = after n pr ns ws r tab s x ∧ f = request u n a b ∧
      Run P c (target D c.stacks u n pr a b s x acc m) i := by
  obtain ⟨j,t,g,e,p⟩ := build ins h ns ws r tab
  obtain ⟨rfl,l,eq⟩ := unique walk endp (.next rfl g) e
  exact ⟨l,eq,p⟩

omit ins in
theorem Start.reserved
    (run : Run P c (target D c.stacks u n pr a b s x acc m) i)
    (j : ℕ) (lt : j < i) :
    ((ParallelStore.next P)^[j] c).stacks 125 = [] :=
  (run.reserve _ lt.le (run.first j lt).1).trans (h.read .r0)

omit ins in
theorem Start.final :
    let b₀ := base c.stacks (frame s.reverse) (frame x.reverse ++ pr)
    b₀ 8 = frame s.reverse ∧ b₀ 136 = frame x.reverse ++ pr ∧
    (∀ j, outer j → b₀ j = c.stacks j) ∧
    ∀ j : Fin k, 89 ≤ j.val → j.val ≤ 130 → b₀ j = [] := by
  intro b₀
  obtain ⟨l,r,k⟩ := base_ext c.stacks (frame s.reverse) (frame x.reverse ++ pr)
  exact ⟨l,r,k,base_clear h.clean _ _⟩
end

end
end Coconut.F3Stash

namespace Coconut.F3Stash
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host q k prod rowPort)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
open ExecutedPrice.RealClock
open F4ReciprocalBitStream (frame recordBit)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (coefficientBits)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {D : ℕ}


/-- Installing the product scanner, multiplier and physical row
program does not shadow any dispatch instruction. -/
theorem dual_row (P : Host D) (A : FrontSpace.Aux D)
    {i : Fin (q D)} (hi : internal D i) :
    (Dual.table P A).code i = P.code i := by
  unfold internal at hi
  have a : ¬FrontSpace.reading D i := fun r => by
    have := (FrontSpace.ranges i).1 r
    omega
  have b : ¬ProductBlock.inside (prod D) i := fun r => by
    have := (FrontSpace.ranges i).2 r
    omega
  have c : i ≠ (FrontSpace.entry D).tag false := by
    intro e
    have : i.val=D := congrArg Fin.val e
    omega
  have d : i ≠ (prod D).pc .out := by
    intro e
    have : i.val=D+23+(FrontSpace.mulIndex .out).val := congrArg Fin.val e
    omega
  let B := Dual.tagged P
  let U := Load.attach B
  have save : (Front.stage (Front.back U)).code i = (Front.back U).code i := by
    apply F3ShiftRow.untouched
    intro j he
    have : D+2^24+j.val=i.val := congrArg Fin.val he
    omega
  have load : U.code i = B.code i := by
    have hn : ¬ ∃ j, Load.pc D j=i := by
      rintro ⟨j,e⟩
      have := Load.bounds D j
      rw [e] at this
      omega
    simp only [U,Load.attach,Function.extend_apply' _ _ _ hn]
  funext h
  change (FrontSpace.mount (Front.stage (Front.back U)) A).code i h = _
  rw [FrontSpace.others _ _ _ c a b,save,Front.back_low _ (by omega),load]
  simp only [B,Dual.tagged,d,false_and,if_false]

theorem Installed.dual {P : Host D} (ins : Installed P) (A : FrontSpace.Aux D) :
    Installed (Dual.table P A) :=
  ins.inherit_rows (fun _ hi => dual_row P A hi)

theorem Installed.scan {P : Host D} (ins : Installed P) (A : FrontSpace.Aux D) :
    Installed (Scan.table P A) := by
  apply ins.inherit_rows
  intro i hi
  unfold Scan.table
  rw [dual_row _ _ hi]
  apply Scan.outside
  intro t e
  have : D + Scan.offset t = i.val := congrArg Fin.val e
  have := Scan.limits t
  unfold internal at hi
  omega

theorem map_digits {a b : Word} (e : a.map Sym.digit = b.map Sym.digit) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | contradiction
  | cons d a ih =>
    cases b with
    | nil => contradiction
    | cons g b =>
      rw [List.map_cons,List.map_cons] at e
      obtain ⟨h,l⟩ := List.cons.inj e
      rw [Sym.digit.inj h,ih l]

/-- Match the existential words in Dual.pair by direct stack projections.
The equalities identify all operands as lists, even when a value is zero. -/
theorem align {u : Data} {n : ℕ} {a b ar x br y count : Word} {sn sd : Bool}
    (h : request u n a b = ⟨Mul.outer false false [] x ar,Mul.outer false false [] y br,
      count.map Sym.digit,sn,sd⟩) :
    ar = a.reverse ∧ x = n.bits ∧ br = b.reverse ∧ y = u.y ∧
      count = FactorLoop.more n u.y ∧ sn = u.sq ∧ sd = u.sd :=
  ⟨congrArg (fun f : Factors => f.numerator.stk .keep) h.symm,
   congrArg (fun f : Factors => f.numerator.stk .y) h.symm,
   congrArg (fun f : Factors => f.denominator.stk .keep) h.symm,
   congrArg (fun f : Factors => f.denominator.stk .y) h.symm,
   map_digits (congrArg Factors.marks h.symm),
   congrArg Factors.sq h.symm,congrArg Factors.sd h.symm⟩

end
end Coconut.F3Stash
