import Coconut.D3TreeProgram

/-!
# Two D.3 arithmetic subprograms on one physical table

The key and weight branches use the same protected inputs, sixteen
endpoint registers and the same scratch space. The key's variable offset
is stored as a literal stack and consumed by a loop with two control
states. Its value does not affect the bound on the number of labels.

The two separate continuations remain available to the caller.
A key call requires a positive grid. Each call returns a complete word
and uses the same installed rows throughout its measured execution.

Original proofs by the Coconut project's second mathematical lead
(第二数学负责人). Integrated and checked by …7bed for the 145-page draft
e882d36c, appendices D.3, G.4, G.5 and G.6. Source manifest

* 1949a28514bdac4034e33b5a7f7c6969b6abec6c4a678bd08b731ab666d10bf5
-/

-- TreeLoop
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Tail
abbrev Tape := List (Fin 4)
abbrev Eye := Option (Fin 4)
structure Pad (k : ℕ) where
  u : Fin k
  v : Fin k
  w : Fin k
  uv : u ≠ v
  uw : u ≠ w
  vw : v ≠ w
  J : Fin k → Prop
  a : ¬J u
  b : ¬J v
  c : ¬J w

structure Line (k : ℕ) where
  stop : Bool
  first : Edit 4 k
  second : Edit 4 k
  third : Edit 4 k

abbrev Test (k : ℕ) := Eye → Eye → Eye → Line k
def tiny (f : Test k) (H : ℕ) := ∀ x y z, let r := f x y z
  r.first.front.length ≤ H ∧ r.second.front.length ≤ H ∧ r.third.front.length ≤ H

namespace Pad
variable (D : Pad k)

def holds (x y z : Tape) (b : Bits k) := b D.u = x ∧ b D.v = y ∧ b D.w = z

def row (l : Line k) (a r : Fin q) : RuleX q 4 k :=
  ⟨if l.stop then r else a,fun i => if i=D.u then l.first else
    if i=D.v then l.second else if i=D.w then l.third else ⟨[],.copy i⟩⟩

def loop (q : ℕ) (f : Test k) : Piece q k :=
  ⟨1,0,fun p r _ h => D.row (f (h D.u) (h D.v) (h D.w)) (p 0) r⟩

theorem small {f : Test k} {H : ℕ} (h : tiny f H) : (D.loop q f).Small H := by
  intro p r _ g j
  obtain ⟨a,b,c⟩ := h (g D.u) (g D.v) (g D.w)
  simp only [loop,row]
  split_ifs <;> first | assumption | exact Nat.zero_le _

variable {D} {b : Bits k} {f : Test k} {a x y z i j l : Tape} {t : ℕ}

/-- Exact cost, including the final branch. -/
def Spins (D : Pad k) (f : Test k) (q : ℕ) (t : ℕ) (b : Bits k)
    (i j l : Tape) :=
  ∀ (P : Code q k) (pc : Fin (D.loop q f).count ↪ Fin q) (ret : Fin q),
  ((D.loop q f).block pc ret).Installed P →
  ∃ d, D.holds i j l d ∧ Trace P (Set.range pc) D.J
    ⟨pc (D.loop q f).start,b⟩ ⟨ret,d⟩ t

theorem acts (s : D.Spins f q (t+1) b i j l) :
    (D.loop q f).Acts 1 (t+1) D.J b (D.holds i j l) := by
  intro P pc ret h
  obtain ⟨d,state,tr⟩ := s P pc ret h
  exact ⟨_,d,Nat.succ_pos _,by simp,state,tr⟩

theorem cycle (st : D.holds x y z b) (f : Test k)
    (P : Code q k) (pc : Fin (D.loop q f).count ↪ Fin q) (ret : Fin q)
    (inst : ((D.loop q f).block pc ret).Installed P) :
    let e := f x.head? y.head? z.head?
    ∃ w,D.holds (e.first.read b) (e.second.read b) (e.third.read b) w ∧
      Trace P (Set.range pc) D.J ⟨pc (D.loop q f).start,b⟩
        ⟨if e.stop then ret else pc (D.loop q f).start,w⟩ 1 := by
  intro e
  have h := ((D.loop q f).block pc ret).execute inst (0:Fin 1) b
  have obs : (D.loop q f).row pc ret (0:Fin 1) (eyes b) = D.row e (pc (0:Fin 1)) ret := by
    simp only [loop,eyes,st.1,st.2.1,st.2.2,e]
    rfl
  let w : Bits k := fun i => ((D.row e (pc (0:Fin 1)) ret).write i).read b
  refine ⟨w,?_,?_⟩
  · simp [holds,w,row,D.uv.symm,D.uw.symm,D.vw.symm]
  · have eq := h.1
    simp only [Piece.block,obs] at eq
    refine Trace.one eq h.2 ⟨(0:Fin 1),rfl⟩ ?_
    intro j hj
    have a : j ≠ D.u := fun e => D.a (e ▸ hj)
    have c : j ≠ D.v := fun e => D.b (e ▸ hj)
    have d : j ≠ D.w := fun e => D.c (e ▸ hj)
    change w j = b j
    simp only [w,row,if_neg a,if_neg c,if_neg d]
    rfl

theorem halt (st : D.holds x y z b) (done : (f x.head? y.head? z.head?).stop = true)
    (out : let e := f x.head? y.head? z.head?
      e.first.read b = i ∧ e.second.read b = j ∧ e.third.read b = l) :
    D.Spins f q 1 b i j l := by
  intro P pc ret h
  obtain ⟨w,hw,tr⟩ := cycle st f P pc ret h
  rw [out.1,out.2.1,out.2.2] at hw
  rw [if_pos done] at tr
  exact ⟨w,hw,tr⟩

theorem tick (st : D.holds x y z b) (more : (f x.head? y.head? z.head?).stop = false)
    (next : let e := f x.head? y.head? z.head?
      ∀ w,D.holds (e.first.read b) (e.second.read b) (e.third.read b) w →
        D.Spins f q t w i j l) : D.Spins f q (t+1) b i j l := by
  intro P pc ret h
  obtain ⟨w,hw,tr⟩ := cycle st f P pc ret h
  rw [if_neg (by simp [more] : ¬(f x.head? y.head? z.head?).stop = true)] at tr
  obtain ⟨a,ha,r⟩ := next w hw P pc ret h
  refine ⟨a,ha,?_⟩
  rw [Nat.add_comm]
  exact tr.cat r
end Pad
end Tail

end Coconut.ParallelStore.Tree

-- TreeShift
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Tail.Pad
variable (D : Pad k)

def setup (src : Fin k) (n : ℕ) : Test k := fun _ _ _ =>
  ⟨true,⟨[],.copy D.u⟩,⟨[],.copy src⟩,⟨List.replicate n 0,.empty⟩⟩

def skip : Test k := fun _ y z =>
  if y=none ∨ z=none then ⟨true,⟨[],.copy D.u⟩,⟨[],.copy D.v⟩,⟨[],.empty⟩⟩
  else ⟨false,⟨[],.copy D.u⟩,⟨[],.tail D.v⟩,⟨[],.tail D.w⟩⟩

def start (q : ℕ) (src : Fin k) (n : ℕ) :=
  (D.loop q (D.setup src n)).join (D.loop q D.skip)

theorem start_small (src : Fin k) {n H : ℕ} (hn : n ≤ H) : (D.start q src n).Small H := by
  apply Piece.small
  · apply D.small
    intro x y z
    simp [setup,hn]
  · apply D.small
    intro x y z
    simp only [skip]
    split <;> simp

variable {D} {b : Bits k} {x y : Tape}
theorem skip_runs (n : ℕ) (st : D.holds x y (List.replicate n 0) b) :
    D.Spins D.skip q (min n y.length+1) b x (y.drop n) [] := by
  induction n generalizing y b with
  | zero =>
    rw [Nat.zero_min]
    apply halt st
    · simp [skip]
    · simp [skip,Edit.read,Origin.read,st.1,st.2.1]
  | succ n ih =>
    cases y with
    | nil =>
      rw [List.length_nil,Nat.min_zero]
      apply halt st
      · simp [skip]
      · simp [skip,Edit.read,Origin.read,st.1,st.2.1]
    | cons a y =>
      rw [List.length_cons,show min (n+1) (y.length+1) = min n y.length+1 by omega]
      apply tick st
      · simp [skip,List.replicate_succ]
      · simp only [skip,List.replicate_succ,List.head?_cons,reduceCtorEq,or_self,
          if_false,Edit.read,Origin.read,st.1,st.2.1,st.2.2,List.nil_append,List.tail_cons,
          List.drop_succ_cons]
        exact fun _ g => ih g

theorem prepare {src : Fin k} (n : ℕ) (raw : b D.u=x) (h : b src=y) :
    (D.start q src n).Acts 1 (min n y.length+2) D.J b (D.holds x (y.drop n) []) := by
  have st : D.holds x (b D.v) (b D.w) b := ⟨raw,rfl,rfl⟩
  have a : D.Spins (D.setup src n) q 1 b x y (List.replicate n 0) := by
    apply halt st rfl
    simp [setup,Edit.read,Origin.read,raw,h]
  rw [show min n y.length+2=1+(min n y.length+1) by omega]
  exact (acts a).seq (fun _ g _ => acts (skip_runs n g))

end Tail.Pad

end Coconut.ParallelStore.Tree

-- TreeTurn
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Tail.Pad
variable (D : Pad k)

def mark : Test k := fun _ y _ =>
  if y=none then ⟨true,⟨[],.copy D.u⟩,⟨[],.empty⟩,⟨[],.copy D.w⟩⟩
  else ⟨false,⟨[],.copy D.u⟩,⟨[],.tail D.v⟩,⟨[0],.copy D.w⟩⟩

def reverseKey : Test k := fun x _ _ =>
  match x with
  | none => ⟨true,⟨[],.empty⟩,⟨[],.copy D.v⟩,⟨[],.copy D.w⟩⟩
  | some a => ⟨false,⟨[],.tail D.u⟩,⟨[a],.copy D.v⟩,⟨[],.copy D.w⟩⟩

def strip : Test k := fun _ y _ =>
  if y=some 0 then ⟨false,⟨[],.empty⟩,⟨[],.tail D.v⟩,⟨[],.copy D.w⟩⟩
  else ⟨true,⟨[],.copy D.v⟩,⟨[],.copy D.w⟩,⟨[],.empty⟩⟩

theorem key_small {H : ℕ} (h : 1 ≤ H) :
    tiny D.mark H ∧ tiny D.reverseKey H ∧ tiny D.strip H := by
  refine ⟨?_,?_,?_⟩
  · intro x y z
    simp only [mark]
    split <;> simp [h]
  · intro x y z
    cases x <;> simp [reverseKey,h]
  · intro x y z
    simp only [strip]
    split <;> simp

variable {D} {b : Bits k} {x y z : Tape}

theorem mark_run (st : D.holds x y z b) :
    D.Spins D.mark q (y.length+1) b x [] (List.replicate y.length 0 ++ z) := by
  induction y generalizing z b with
  | nil =>
    apply halt st rfl
    simp [mark,Edit.read,Origin.read,st.1,st.2.2]
  | cons a y ih =>
    rw [List.length_cons]
    apply tick st rfl
    simp only [mark,List.head?_cons,reduceCtorEq,if_false,Edit.read,Origin.read,
      st.1,st.2.1,st.2.2,List.nil_append,List.tail_cons,List.cons_append]
    intro w g
    rw [List.replicate_add,List.append_assoc]
    exact ih g

theorem turn_key (st : D.holds x y z b) :
    D.Spins D.reverseKey q (x.length+1) b [] (x.reverse ++ y) z := by
  induction x generalizing y b with
  | nil =>
    apply halt st rfl
    simp [reverseKey,Edit.read,Origin.read,st.2.1,st.2.2]
  | cons a x ih =>
    rw [List.length_cons]
    apply tick st rfl
    simp only [reverseKey,List.head?_cons,Edit.read,Origin.read,st.1,st.2.1,st.2.2,
      List.nil_append,List.tail_cons,List.cons_append,List.reverse_cons,List.append_assoc]
    exact fun _ g => ih g

theorem strip_run {w v : Word} {t : ℕ} (st : D.holds [] (enc w) z b)
    (run : Endpoint.strip.Runs w t v) :
    D.Spins D.strip q (t+1) b (enc v) z [] := by
  induction w generalizing t b with
  | nil =>
    have done : Endpoint.strip.Runs [] 0 [] := ⟨[],⟨rfl,rfl,by simp⟩,rfl⟩
    obtain ⟨rfl,rfl⟩ := unique run done
    apply halt st rfl
    simp [strip,Edit.read,Origin.read,st.2.1,st.2.2,enc]
  | cons a w ih =>
    cases a with
    | true =>
      have done : Endpoint.strip.Runs (true::w) 0 (true::w) :=
        ⟨_,⟨rfl,rfl,by simp⟩,rfl⟩
      obtain ⟨rfl,rfl⟩ := unique run done
      apply halt st rfl
      simp [strip,Edit.read,Origin.read,st.2.1,st.2.2,enc]
    | false =>
      obtain ⟨u,_,s,g,_⟩ := Endpoint.strip_runs w
      have tail : Endpoint.strip.Runs (false::w) (u+1) (Endpoint.strip.out s) :=
        ⟨s,D3MomentRecordTape.Configured.First.next rfl g,rfl⟩
      obtain ⟨rfl,rfl⟩ := unique run tail
      apply tick st rfl
      simp only [strip,Edit.read,Origin.read,st.2.1,st.2.2,List.nil_append,enc,List.map_cons,
        List.head?_cons,Bool.false_eq_true,if_false,if_true,List.tail_cons]
      exact fun _ h => ih h ⟨_,g,rfl⟩

end Tail.Pad

end Coconut.ParallelStore.Tree

-- TreeFit
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Tail.Pad
variable (D : Pad k)

open F4ReciprocalBitStream (valueLE)
open D3MomentRecordTape (digits digits_length)

def fit : Test k := fun x y _ =>
  if y=none then ⟨true,⟨[],.empty⟩,⟨[],.empty⟩,⟨[],.copy D.w⟩⟩
  else ⟨false,⟨[],.tail D.u⟩,⟨[],.tail D.v⟩,⟨[x.getD 0],.copy D.w⟩⟩

def reverseWeight : Test k := fun _ _ z =>
  match z with
  | none => ⟨true,⟨[],.copy D.u⟩,⟨[],.empty⟩,⟨[],.empty⟩⟩
  | some a => ⟨false,⟨[a],.copy D.u⟩,⟨[],.empty⟩,⟨[],.tail D.w⟩⟩

theorem weight_small {H : ℕ} (h : 1 ≤ H) :
    tiny D.fit H ∧ tiny D.reverseWeight H := by
  constructor
  · intro x y z
    simp only [fit]
    split <;> simp [h]
  · intro x y z
    cases z <;> simp [reverseWeight,h]

variable {D} {b : Bits k} {x y z : Tape}

theorem fit_run {s : Word} (st : D.holds (enc s) y z b) :
    D.Spins D.fit q (y.length+1) b [] [] ((enc (digits y.length (valueLE s))).reverse ++ z) := by
  induction y generalizing z b s with
  | nil =>
    apply halt st rfl
    simp [fit,Edit.read,Origin.read,st.2.2,digits,enc]
  | cons a y ih =>
    have hx : decide (valueLE s % 2 = 1) = s.headD false ∧ valueLE s / 2 = valueLE s.tail := by
      cases s with
      | nil => exact ⟨rfl,rfl⟩
      | cons d t => cases d <;> simp [valueLE,List.headD]; omega
    have he : (enc s).head?.getD 0 = (if s.headD false then 1 else 0) ∧
        (enc s).tail = enc s.tail := by cases s <;> exact ⟨rfl,rfl⟩
    rw [List.length_cons,digits,hx.1,hx.2]
    apply tick st rfl
    simp only [fit,List.head?_cons,reduceCtorEq,if_false,Edit.read,Origin.read,
      st.1,st.2.1,st.2.2,List.nil_append,List.tail_cons,List.cons_append,he.1,he.2]
    intro w g
    have e := ih g
    simpa only [enc,List.map_cons,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append] using e

theorem turn_weight (st : D.holds x [] z b) :
    D.Spins D.reverseWeight q (z.length+1) b (z.reverse ++ x) [] [] := by
  induction z generalizing x b with
  | nil =>
    apply halt st rfl
    simp [reverseWeight,Edit.read,Origin.read,st.1]
  | cons a z ih =>
    rw [List.length_cons]
    apply tick st rfl
    simp only [reverseWeight,List.head?_cons,Edit.read,Origin.read,st.1,st.2.2,
      List.nil_append,List.tail_cons,List.cons_append,List.reverse_cons,List.append_assoc]
    exact fun _ g => ih g

end Tail.Pad

end Coconut.ParallelStore.Tree

-- TreeFormat
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Tail.Pad
variable (D : Pad k)

open F4ReciprocalBitStream (valueLE)
open D3MomentRecordTape (digits digits_length)
def key (q : ℕ) (src : Fin k) (c : ℕ) :=
  (((D.start q src (c+1)).join (D.loop q D.mark)).join
    (D.loop q D.reverseKey)).join (D.loop q D.strip)
def weight (q : ℕ) (src : Fin k) :=
  ((D.start q src 9).join (D.loop q D.fit)).join (D.loop q D.reverseWeight)

theorem short {H c : ℕ} (src : Fin k) (hc : c+1 ≤ H) (hh : 9 ≤ H) :
    (D.key q src c).Small H ∧ (D.weight q src).Small H := by
  obtain ⟨a,b,e⟩ := D.key_small (show 1 ≤ H by omega)
  obtain ⟨g,f⟩ := D.weight_small (show 1 ≤ H by omega)
  exact ⟨Piece.small _ _ (Piece.small _ _ (Piece.small _ _ (D.start_small src hc)
      (D.small a)) (D.small b)) (D.small e),
    Piece.small _ _ (Piece.small _ _ (D.start_small src hh) (D.small g)) (D.small f)⟩

def keyOut (a : D3MomentRecordTape.Configured.Series.Argument) (b : Bits k) :=
  a.neg = !a.m.isEmpty ∧ D.holds (enc a.m) (Counter.clock a.shifts) [] b
def weightOut (x : Word) := D.holds (enc x) [] []

variable {D} {b : Bits k} {src : Fin k} {x y : Word}

theorem key_go (c : ℕ) (raw : b D.u = enc y) (m : b src = enc x)
    {u : ℕ} {v : Word} (hs : Endpoint.strip.Runs y.reverse u v) :
    (D.key q src c).Acts 1
      (min (c+1) x.length+2+((x.drop (c+1)).length+1)+(y.length+1)+(u+1)) D.J b
      (D.keyOut (Endpoint.format (v,List.replicate (x.drop (c+1)).length ()))) := by
  have f := prepare (q:=q) (c+1) raw m
  have e : (enc x).length = x.length := by simp [enc]
  rw [e] at f
  have g : ((D.start q src (c+1)).join (D.loop q D.mark)).Acts 1
      (min (c+1) x.length+2+((x.drop (c+1)).length+1)) D.J b
      (D.holds (enc y) [] (List.replicate (x.drop (c+1)).length 0)) := by
    apply f.seq
    intro w a _
    have p := acts (q:=q) (mark_run a)
    simp only [List.append_nil,List.length_drop,e] at p
    simpa only [List.length_drop] using p
  have l : (((D.start q src (c+1)).join (D.loop q D.mark)).join (D.loop q D.reverseKey)).Acts 1
      (min (c+1) x.length+2+((x.drop (c+1)).length+1)+(y.length+1)) D.J b
      (D.holds [] (enc y.reverse) (List.replicate (x.drop (c+1)).length 0)) := by
    apply g.seq
    intro w a _
    simpa only [enc,List.length_map,List.append_nil,List.map_reverse] using
      acts (q:=q) (turn_key a)
  apply l.seq
  intro w a _
  have s := acts (q:=q) (strip_run a hs)
  apply s.weaken (fun _ h => h)
  intro z h _
  refine ⟨rfl,?_⟩
  simpa [Counter.clock,Endpoint.format] using h

theorem weight_go (raw : b D.u = enc y) (m : b src = enc x) :
    (D.weight q src).Acts 1 (min 9 x.length+2+((x.drop 9).length+1)+((x.drop 9).length+1))
      D.J b (D.weightOut (digits (x.drop 9).length (valueLE y))) := by
  have f := prepare (q:=q) 9 raw m
  have e : (enc x).length = x.length := by simp [enc]
  rw [e] at f
  have g : ((D.start q src 9).join (D.loop q D.fit)).Acts 1
      (min 9 x.length+2+((x.drop 9).length+1)) D.J b
      (D.holds [] [] (enc (digits (x.drop 9).length (valueLE y))).reverse) := by
    apply f.seq
    intro w a _
    have p := acts (q:=q) (fit_run a)
    simp only [List.append_nil,List.length_drop,e] at p
    simpa only [List.length_drop] using p
  apply g.seq
  intro w a _
  simpa only [weightOut,List.length_reverse,List.reverse_reverse,List.append_nil,enc,
    List.length_map,digits_length] using acts (q:=q) (turn_weight a)

end Tail.Pad

end Coconut.ParallelStore.Tree

-- TreeAgree
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

open F4ReciprocalBitStream (valueLE)
def Same (x y : ι → Word) : Expr ι → Prop
  | .literal _ => True
  | .read i | .unitAt i _ => x i = y i
  | .gate _ u v => Same x y u ∧ Same x y v

theorem together {e : Expr ι} {x y : ι → Word} (a : Same x y e) (v : e.valid x) :
    ∃ t u,e.program.Runs x t u ∧ e.program.Runs y t u ∧ valueLE u = e.eval x := by
  induction e with
  | literal w => exact ⟨0,w,Box.wire_only _ _,Box.wire_only _ _,rfl⟩
  | read i =>
    have h : x i = y i := a
    refine ⟨0,x i,Box.wire_only _ _,?_,rfl⟩
    rw [h];exact Box.wire_only _ _
  | unitAt i c =>
    obtain ⟨z,h,_,val⟩ := power_runs c (x i)
    refine ⟨_,z,Box.Runs.wire (x:=x) (fun a => a i) id h,?_,val⟩
    rw [show x i=y i from a] at h ⊢
    exact Box.Runs.wire (x:=y) (fun a => a i) id h
  | gate g l r left right =>
    obtain ⟨lv,rv,hg⟩ := v
    obtain ⟨t,u,m,n,h⟩ := left a.1 lv
    obtain ⟨s,w,k,o,j⟩ := right a.2 rv
    rw [← j] at hg
    obtain ⟨_,z,_,run,_,val⟩ := g.runs u w hg
    exact ⟨_,z,(m.both k).chain run,(n.both o).chain run,by rw [val,h,j];rfl⟩

theorem weight_same (x g : Word) (z : Word × Word) (s : ℚ) :
    Same (Endpoint.lane x z []) (Endpoint.lane x z g) (Endpoint.weight s) := by
  simp only [Endpoint.weight,Endpoint.sqr,Expr.high,Expr.low,Expr.minus,Expr.times,Expr.plus,
    Endpoint.lit,Same,Endpoint.lane,and_self]

end Coconut.ParallelStore.Tree

-- TreeClosing
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Tail.Pad
variable (D : Pad k)

open D3MomentRecordTape (digits)
open F4ReciprocalBitStream (valueLE)

theorem key_finish (src : Fin k) {x g y : Word} {z : Word × Word} {a d s : ℚ} {c t : ℕ}
    (e : (Endpoint.key a d s c).program.Runs (Endpoint.lane x z g) t y) :
    ∃ u arg, (Endpoint.writeKey a d s c).Runs (Endpoint.lane x z g) (t+u) arg ∧
      ∀ b : Bits k, b D.u = enc y → b src = enc x →
        (D.key q src c).Acts 1 (u+x.length+1) D.J b (D.keyOut arg) := by
  let parts := x.drop (c+1)
  obtain ⟨n,_,hr⟩ := Endpoint.strip_runs y.reverse
  have r := (reversed y).chain hr
  have marked : Endpoint.marks.Runs parts parts.length (List.replicate parts.length ()) := by
    have h := Endpoint.marks_first parts []
    rw [List.append_nil] at h
    exact ⟨_,h,rfl⟩
  have m := Box.Runs.wire (x:=Endpoint.lane x z g)
    (fun v : Endpoint.Data => (v .marks).drop (c+1)) id marked
  have v := Box.Runs.wire (x:=Endpoint.lane x z g) id Endpoint.format ((e.chain r).both m)
  rw [Nat.add_assoc t] at v
  refine ⟨_,_,v,?_⟩
  intro b raw h
  apply (key_go (q:=q) c raw h hr).pay
  unfold parts
  omega

theorem weight_finish (src : Fin k) {x y : Word} {z : Word × Word} {s : ℚ} {t : ℕ}
    (e : (Endpoint.weight s).program.Runs (Endpoint.lane x z []) t y) :
    ∃ u arg, (Endpoint.writeWeight s).Runs (Endpoint.lane x z []) (t+u) arg ∧
      ∀ b : Bits k, b D.u = enc y → b src = enc x →
        (D.weight q src).Acts 1 (u+x.length+1) D.J b (D.weightOut arg) := by
  let m := x.drop 9
  have h : Endpoint.resize.Runs (m,y) (m.length+(0+m.length)+2)
      (digits m.length (valueLE y)) := by
    have k := Endpoint.resize_first m y []
    exact ⟨_,k,rfl⟩
  have a := Box.Runs.wire (x:=Endpoint.lane x z [])
    (fun a : Endpoint.Data => (a,(a .marks).drop 9)) Prod.swap (e.left m)
  refine ⟨_,_,a.chain h,?_⟩
  intro b raw inp
  apply (weight_go (q:=q) raw inp).pay
  unfold m
  omega

end Tail.Pad

end Coconut.ParallelStore.Tree

-- TreeSite
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

structure Site (k r : ℕ) where
  keep : Fin k → Prop
  mask : DecidablePred keep
  row : Fin k
  lower : Fin k
  upper : Fin k
  grid : Fin k
  active : keep row ∧ keep lower ∧ keep upper ∧ keep grid
  addr : Fin 16 ↪ Fin k
  work : Fin (r+1) ↪ Fin k
  diff : ∀ i j,addr i ≠ work j
  openA : ∀ i,¬keep (addr i)
  openW : ∀ j,¬keep (work j)

namespace Site
variable {r : ℕ} (S : Site k r)
def pair : Layout Pair.Slot k 7 r where
  ext := S.keep
  mask := S.mask
  src
    | .row => S.row
    | .lower => S.lower
    | .upper => S.upper
  input i := by cases i; exact S.active.1; exact S.active.2.1; exact S.active.2.2.1
  slot := ⟨fun i => S.addr ⟨i.val,by omega⟩,
    fun _ _ e => Fin.ext (congrArg (fun z : Fin 16 => z.val) (S.addr.injective e))⟩
  priv := S.work
  separate _ _ := S.diff _ _
  allow _ := S.openA _
  private_free := S.openW

def guard (j : Fin k) := S.keep j ∨ j=S.addr 0 ∨ j=S.addr 1

theorem open_slot (i : Fin 16) (hi : 2 ≤ i.val) : ¬ S.guard (S.addr i) := by
  rintro (h|h|h)
  · exact S.openA _ h
  · have := S.addr.injective h; subst i; contradiction
  · have := S.addr.injective h; subst i; contradiction

def endpoint : Layout Endpoint.Pin k 14 r where
  ext := S.guard
  mask := by
    letI := S.mask
    intro i
    unfold guard
    infer_instance
  src
    | .marks => S.lower
    | .lower => S.addr 0
    | .upper => S.addr 1
    | .grid => S.grid
  input i := by
    cases i
    · exact .inl S.active.2.1
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl S.active.2.2.2
  slot := ⟨fun i => S.addr ⟨2+i.val,by omega⟩,
    fun i j e => by
      have z : 2+i.val=2+j.val := congrArg Fin.val (S.addr.injective e)
      exact Fin.ext (Nat.add_left_cancel z)⟩
  priv := S.work
  separate _ _ := S.diff _ _
  allow i := S.open_slot _ (Nat.le_add_right _ _)
  private_free j := by
    rintro (a|e|e)
    · exact S.openW _ a
    · exact S.diff _ _ e.symm
    · exact S.diff _ _ e.symm

def pad : Tail.Pad k :=
  ⟨S.addr 2,S.addr 3,S.addr 4,fun e => (by decide : (2:Fin 16)≠3) (S.addr.injective e),
    fun e => (by decide : (2:Fin 16)≠4) (S.addr.injective e),
    fun e => (by decide : (3:Fin 16)≠4) (S.addr.injective e),S.guard,
    S.open_slot _ (by decide),S.open_slot _ (by decide),S.open_slot _ (by decide)⟩

def ports : Ports k :=
  ⟨S.addr 2,S.addr 3,S.keep,S.mask,S.pad.uv,S.openA _,S.openA _⟩
def input (b : Bits k) (j x y g : Word) :=
  b S.row = enc j ∧ b S.lower = enc x ∧ b S.upper = enc y ∧ b S.grid = enc g

theorem initial {b : Bits k} {j x y g : Word} (i : S.input b j x y g) :
    S.pair.room.loaded (Pair.input j x y) b := by
  intro a
  cases a
  · exact i.1
  · exact i.2.1
  · exact i.2.2.1

theorem working {b w : Bits k} {j x y g : Word} {z : Word × Word}
    (i : S.input b j x y g) (out : Twin.done S.pair (by decide) z w)
    (keep : ∀ i,S.keep i → w i=b i) :
    S.endpoint.room.loaded (Endpoint.lane x z g) w := by
  intro a
  cases a
  · exact (keep _ S.active.2.1).trans i.2.1
  · exact out.1
  · exact out.2.1
  · exact (keep _ S.active.2.2.2).trans i.2.2.2
end Site

end Coconut.ParallelStore.Tree

-- TreeInside
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

open F4ReciprocalBitStream (valueLE)
namespace Site
variable {r A Q H : ℕ} (S : Site k r)

variable {S} (L : Library S.endpoint.room A H Q)
def runKey (q : ℕ) (a d s : ℚ) (c : ℕ) :=
  (L.program q (Endpoint.key a d s c) 0).join (S.pad.key q S.lower c)
def runWeight (q : ℕ) (s : ℚ) :=
  (L.program q (Endpoint.weight s) 0).join (S.pad.weight q S.lower)

def priceBody (A t : ℕ) (x : Word) := (A+2)*(t+1)+x.length+1

theorem payBody {x : Word} {w : Bits k} {z : Word × Word} {g : Word}
    (h : S.endpoint.room.loaded (Endpoint.lane x z g) w)
    {C E : Piece q k} {t u : ℕ} {y : Word} {f : Bits k → Prop}
    (m : C.Acts (A+2) (t+1) (S.endpoint.room.held 0) w
      (fun b => b (S.endpoint.room.dst 0)=enc y))
    (tail : ∀ b : Bits k,b S.pad.u=enc y → b S.lower=enc x →
      E.Acts 1 (u+x.length+1) S.guard b f) :
    (C.join E).Acts 1 (priceBody A (t+u) x) S.guard w f := by
  have j := m.weaken (K:=S.guard) (R:=fun b => b S.pad.u = enc y) (fun _ i => .inl i)
    (fun _ i _ => i)
  apply j.link
  · intro b a keep
    exact tail b a ((keep S.lower (.inl S.active.2.1)).trans (h .marks))
  · unfold priceBody
    rw [show t+u+1=t+1+u by omega,Nat.mul_add (A+2) (t+1)]
    have := Nat.le_mul_of_pos_left u (show 0<A+2 by omega)
    omega

theorem insideKey {a d s : ℚ} {c : ℕ} {x g : Word} {z : Word × Word}
    (hd : 0<d) (hg : 0<valueLE g) :
    ∃ t v,(Endpoint.writeKey a d s c).Runs (Endpoint.lane x z g) t v ∧
      ∀ w, S.endpoint.room.loaded (Endpoint.lane x z g) w →
      (runKey L q a d s c).Acts 1 (priceBody A t x) S.guard w (S.pad.keyOut v) := by
  have he := (shape a d s c true).2.1
  have low := S.endpoint.ready (Endpoint.key a d s c) 0 (by omega)
  have v0 := Endpoint.key_valid a d s c (Endpoint.lane x z g) hd hg
  have eq : Same (Endpoint.lane x z g) (Endpoint.lane x z g) (Endpoint.key a d s c) := by
    generalize Endpoint.key a d s c = f
    induction f with
    | literal => exact trivial
    | read | unitAt => exact rfl
    | gate _ _ _ l r => exact ⟨l,r⟩
  obtain ⟨t,y,e,_,_⟩ := together eq v0
  obtain ⟨u,v,run,tail⟩ := S.pad.key_finish (q:=q) S.lower e
  refine ⟨_,v,run,fun w h => ?_⟩
  have m := measured (by omega) (L.good (q:=q)) _ _ v0 low w h e
  exact payBody h m tail

theorem insideWeight {s : ℚ} {x : Word} (g : Word) {z : Word × Word}
    : ∃ t v,(Endpoint.writeWeight s).Runs (Endpoint.lane x z []) t v ∧
      ∀ w, S.endpoint.room.loaded (Endpoint.lane x z g) w →
      (runWeight L q s).Acts 1 (priceBody A t x) S.guard w (S.pad.weightOut v) := by
  have he := (shape 0 0 s 0 true).2.2.2.1
  have low := S.endpoint.ready (Endpoint.weight s) 0 (by omega)
  obtain ⟨t,y,e,f,_⟩ := together (weight_same x g z s) (Endpoint.weight_valid _ _)
  obtain ⟨u,v,run,tail⟩ := S.pad.weight_finish (q:=q) S.lower e
  refine ⟨_,v,run,fun w h => ?_⟩
  have m := measured (by omega) (L.good (q:=q)) _ _ (Endpoint.weight_valid _ _) low w h f
  exact payBody h m tail

end Site

end Coconut.ParallelStore.Tree

-- TreeBridge
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

open F4ReciprocalBitStream (valueLE)
namespace Site
variable {r A Q H : ℕ} (S : Site k r)

def cleaned (goal : Bits k → Prop) (b : Bits k) :=
  ∃ v,goal v ∧ b=S.ports.tidy true v

def link (L : Library S.pair.room A H Q) (key : Bool) (E : Piece q k) :=
  (Twin.pairCode L (by decide) q key).join (E.join (S.ports.wipe q true))

theorem bill (t u a n A : ℕ) (le : n≤a) :
    (A+3)*(t+1)+1*((A+2)*(u+1)+n+1+1) ≤ (A+3)*(t+(u+1)+(a+1)+1) := by
  have f := Nat.le_mul_of_pos_left a (show 0<A+3 by omega)
  have g := Nat.mul_le_mul_right (u+1) (show A+2 ≤ A+3 by omega)
  rw [show t+(u+1)+(a+1)+1=t+1+((u+1)+(a+1)) by omega,Nat.mul_add (A+3) (t+1),
    Nat.mul_add (A+3) (u+1),Nat.mul_add (A+3) a]
  omega

variable {S} (L : Library S.pair.room A H Q)
theorem bridge {Y : Type} {f : Box Endpoint.Data Y} {E : Piece q k}
    {s : Control} {b : Bits k} {j x y g : Word} {goal : Y → Bits k → Prop}
    (i : S.input b j x y g) (e : Pair.inputs s = Pair.input j x y)
    (charge : ∀ z, x.length ≤ Endpoint.scrubTime (Endpoint.dispose (s,z)))
    (call : ∀ z, ∃ u v, f.Runs (Endpoint.args (s,z)) u v ∧
      ∀ w,S.endpoint.room.loaded (Endpoint.lane x z g) w →
        E.Acts 1 (priceBody A u x) S.guard w (goal v)) :
    ∃ t v,(Endpoint.returns f).Runs s t v ∧
      (S.link L (Pair.isKey s) E).Acts (A+3) (t+1) S.keep b (S.cleaned (goal v)) := by
  have load : S.pair.room.loaded (Pair.inputs s) b := by rw [e];exact S.initial i
  obtain ⟨t,z,pair,op⟩ := Twin.evaluate (q:=q) L (by decide) s b load
  obtain ⟨u,v,src,act⟩ := call z
  refine ⟨_,v,Endpoint.returns_run pair src,?_⟩
  unfold link
  apply op.link (B:=1) (u:=priceBody A u x+1) _ (bill t u _ _ A (charge z))
  intro w out keep
  have c := act w (S.working i out keep)
  have a := c.weaken (K:=S.keep) (R:=goal v) (fun _ h => .inl h) (fun _ h _ => h)
  apply a.seq
  intro b' done _
  exact (S.ports.wiped b' true).weaken (fun _ h => h) (fun _ f' _ => ⟨b',done,f'⟩)

variable (M : Library S.endpoint.room A H Q)
def keyProgram (q p : ℕ) (eps K : ℚ) :=
  S.link L true (runKey M q (Endpoint.A p eps K) (Endpoint.D p eps K) (K/p) (offset p eps K))
def weightProgram (q p : ℕ) (eps K : ℚ) :=
  S.link L false (runWeight M q (Endpoint.strength p eps K))

open D3MomentRecordTape (Output)
theorem keyRun {p : ℕ} {eps K : ℚ} (hp : 0<p) (he : 0<eps)
    {l : Lanes} (o : Output) {j w x y : Word} {b : Bits k}
    (i : S.input b j x y l.grid) (hg : 0<valueLE l.grid) :
    ∃ t v,(Endpoint.keyBox p eps K).Runs (.key l o j w x y) t v ∧
      (keyProgram L M q p eps K).Acts (A+3) (t+1) S.keep b (S.cleaned (S.pad.keyOut v)) := by
  apply bridge L (E:=runKey M q (Endpoint.A p eps K) (Endpoint.D p eps K)
    (K/p) (offset p eps K)) (s:=.key l o j w x y) (goal:=S.pad.keyOut)
    (f:=Endpoint.writeKey _ _ _ _) i rfl
  · intro z; simp only [Endpoint.dispose,Endpoint.scrubTime];omega
  · intro z
    exact insideKey M (Endpoint.fixed K hp he).2.1 hg

theorem weightRun {p : ℕ} {eps K : ℚ} {l : Lanes} (o : Output) {j w x y : Word} {b : Bits k}
    (i : S.input b j x y l.grid) :
    ∃ t v,(Endpoint.weightBox p eps K).Runs (.weight l o j w x y) t v ∧
      (weightProgram L M q p eps K).Acts (A+3) (t+1) S.keep b (S.cleaned (S.pad.weightOut v)) := by
  apply bridge L (E:=runWeight M q (Endpoint.strength p eps K)) (s:=.weight l o j w x y)
    (goal:=S.pad.weightOut) (f:=Endpoint.writeWeight _) i rfl
  · intro z; simp only [Endpoint.dispose,Endpoint.scrubTime];omega
  · intro z
    exact insideWeight M l.grid

end Site

end Coconut.ParallelStore.Tree

-- TreeReceive
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

open F4ReciprocalBitStream (valueLE)
namespace Site
variable {r A Q H : ℕ} (S : Site k r)

open D3MomentRecordTape (Output)
open D3MomentRecordTape.Configured
def keyReady (a : Series.Argument) (z : Bits k) :=
  a.neg = !a.m.isEmpty ∧ z (S.addr 2) = enc a.m ∧ z (S.addr 3) = Counter.clock a.shifts ∧
  S.ports.fresh z

def weightReady (v : Word) (z : Bits k) :=
  z (S.addr 2)=enc v ∧ S.ports.released z

theorem key_ready {a : Series.Argument} {z : Bits k} (h : S.cleaned (S.pad.keyOut a) z) :
    S.keyReady a z := by
  obtain ⟨v,⟨neg,u,w,_⟩,rfl⟩ := h
  exact ⟨neg,(S.ports.tidy_L _ _).trans u,(S.ports.tidy_R _).trans w,S.ports.initial v⟩

theorem weight_ready {v : Word} {z : Bits k} (h : S.cleaned (S.pad.weightOut v) z) :
    S.weightReady v z := by
  obtain ⟨w,⟨u,p,_⟩,rfl⟩ := h
  refine ⟨(S.ports.tidy_L _ _).trans u,?_⟩
  intro i hi e
  by_cases z : i=S.ports.R
  · subst i;exact (S.ports.tidy_R _).trans p
  exact S.ports.initial w i hi e z

variable {S} (L : Library S.pair.room A H Q) (M : Library S.endpoint.room A H Q)
variable {p t : ℕ} {eps K : ℚ} {l : Lanes} {o : Output} {j w x y : Word} {b : Bits k}
  {P : Code q k} {ret : Fin q}

theorem keyFirst (hp : 0<p) (he : 0<eps)
    (i : S.input b j x y l.grid) (hg : 0<valueLE l.grid)
    {v : Series.Argument} (run : (Endpoint.keyBox p eps K).Runs (.key l o j w x y) t v)
    (pc : Fin (keyProgram L M q p eps K).count ↪ Fin q) (sep : ∀ a,pc a ≠ ret)
    (installed : ((keyProgram L M q p eps K).block pc ret).Installed P) :
    (keyProgram L M q p eps K).Complete P pc ret S.keep b (A+3) (t+1) (S.keyReady v) := by
  obtain ⟨u,z,h,m⟩ := keyRun (q:=q) (K:=K) (l:=l) (w:=w) L M hp he o i hg
  obtain ⟨rfl,rfl⟩ := unique run h
  exact (m.weaken (fun _ e => e) (fun _ e _ => S.key_ready e)).complete sep installed

theorem weightFirst (i : S.input b j x y l.grid)
    {v : Word} (run : (Endpoint.weightBox p eps K).Runs (.weight l o j w x y) t v)
    (pc : Fin (weightProgram L M q p eps K).count ↪ Fin q) (sep : ∀ a,pc a ≠ ret)
    (installed : ((weightProgram L M q p eps K).block pc ret).Installed P) :
    (weightProgram L M q p eps K).Complete P pc ret S.keep b (A+3) (t+1) (S.weightReady v) := by
  obtain ⟨u,z,h,m⟩ := weightRun (q:=q) (p:=p) (eps:=eps) (K:=K) (l:=l) (w:=w) L M o i
  obtain ⟨rfl,rfl⟩ := unique run h
  exact (m.weaken (fun _ e => e) (fun _ e _ => S.weight_ready e)).complete sep installed

end Site

end Coconut.ParallelStore.Tree

-- TreeCapacity
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

open F4ReciprocalBitStream (valueLE)
namespace Site
variable {r A Q H : ℕ} (S : Site k r)

open ExecutedPrice (Fixed sizeLimit)
theorem larger {h : ℕ} {e : Expr ι} (hH : h≤H) (a : Fixed h e) : Fixed H e := by
  induction a with
  | lit h => exact .lit (h.trans hH)
  | read => exact .read
  | skip h => exact .skip (h.trans hH)
  | gate _ _ x y => exact .gate x y

variable {S} (L : Library S.pair.room A H Q) (M : Library S.endpoint.room A H Q)
theorem counts (p : ℕ) (eps K : ℚ) :
    (keyProgram L M q p eps K).count ≤ 62*(Q+5)+16 ∧
    (weightProgram L M q p eps K).count ≤ 42*(Q+5)+15 := by
  have k1 := Twin.limit (q:=q) L (by decide) true
  have k2 := Twin.limit (q:=q) L (by decide) false
  have a := M.count (q:=q) (Endpoint.key (Endpoint.A p eps K) (Endpoint.D p eps K)
    (K/p) (offset p eps K)) 0
  have b := M.count (q:=q) (Endpoint.weight (Endpoint.strength p eps K)) 0
  rw [Library.budget,(shape _ _ _ _ true).1] at a
  rw [Library.budget,(shape 0 0 _ 0 true).2.2.1] at b
  change ((Twin.pairCode L (by decide) q true).count +
      (((M.program q (Endpoint.key (Endpoint.A p eps K) (Endpoint.D p eps K)
        (K/p) (offset p eps K)) 0).count+5)+1) ≤ _) ∧
    ((Twin.pairCode L (by decide) q false).count +
      (((M.program q (Endpoint.weight (Endpoint.strength p eps K)) 0).count+4)+1) ≤ _)
  omega

theorem small {p h : ℕ} {eps K : ℚ} (hp : 0<p) (he : 0<eps) (hk : 0≤K)
    (limit : offset p eps K ≤ h) (enough : sizeLimit p eps K h ≤ H) :
    (keyProgram L M q p eps K).Small H ∧ (weightProgram L M q p eps K).Small H := by
  obtain ⟨a,b,_,c,z⟩ := ExecutedPrice.circuit hp he hk limit
  have hh : 11 ≤ H := by unfold sizeLimit at enough;omega
  obtain ⟨f,g⟩ := S.pad.short (q:=q) S.lower (c.trans enough) (z.trans enough)
  have w := S.ports.wipe_small (q:=q) true H
  have k := M.bounded (q:=q) 0 (by omega) (larger enough a)
  have l := M.bounded (q:=q) 0 (by omega) (larger enough b)
  exact ⟨Piece.small _ _ (Twin.short L (by decide) true hh)
    (Piece.small _ _ (Piece.small _ _ k f) w),
    Piece.small _ _ (Twin.short L (by decide) false hh)
    (Piece.small _ _ (Piece.small _ _ l g) w)⟩

end Site

end Coconut.ParallelStore.Tree

-- TreeBoth
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

namespace Piece
structure Together (C E : Piece q k) (P : Code q k) (H : ℕ) (base : ℕ) where
  a : Fin C.count ↪ Fin q
  b : Fin E.count ↪ Fin q
  left : Fin q
  right : Fin q
  table : Code q k
  fits : Short table H
  first : (C.block a left).Installed table
  second : (E.block b right).Installed table
  distinct : left ≠ right
  apart : ∀ i j,a i ≠ b j
  freeA : ∀ i,a i ≠ left ∧ a i ≠ right
  freeB : ∀ j,b j ≠ right ∧ b j ≠ left
  outside : ∀ i,(∀ j,a j ≠ i) → (∀ j,b j ≠ i) → table.code i = P.code i
  rangeA : ∀ i,(a i).val = base+i.val
  rangeB : ∀ i,(b i).val = base+C.count+1+i.val
  endA : left.val = base+C.count
  endB : right.val = base+C.count+1+E.count

def dual (C E : Piece q k) {P : Code q k} {H base : ℕ} (hp : Short P H)
    (c : C.Small H) (e : E.Small H) (capacity : base+C.count+1+E.count<q) :
    Together C E P H base := by
  let cap : base+C.count<q := by omega
  let mid := base+C.count+1
  let a := C.seat base cap
  let b := E.seat mid capacity
  let l := C.exitPC base cap
  let r := E.exitPC mid capacity
  let T := C.deploy base cap l P
  have sep (i j) : a i ≠ b j := by
    intro eq
    have z : base+i.val = base+C.count+1+j.val := congrArg Fin.val eq
    omega
  have ini : (C.block a l).Installed T := Block.installed _ P
  refine ⟨a,b,l,r,E.deploy mid capacity r T,
    E.short mid capacity r (C.short base cap l hp c) e,
    (E.block b r).preserves ini (fun j i => (sep i j).symm),
    Block.installed _ T,?_,sep,?_,?_,?_,fun _ => rfl,fun _ => rfl,rfl,rfl⟩
  · intro eq
    have z : base+C.count = base+C.count+1+E.count := congrArg Fin.val eq
    omega
  · intro i
    refine ⟨C.disjoint _ _ _,?_⟩
    intro eq
    have z : base+i.val = base+C.count+1+E.count := congrArg Fin.val eq
    omega
  · intro j
    refine ⟨E.disjoint _ _ _,?_⟩
    intro eq
    have z : base+C.count+1+j.val = base+C.count := congrArg Fin.val eq
    omega
  · intro i x y
    exact ((E.block b r).outside T i y).trans ((C.block a l).outside P i x)
end Piece

namespace Site
open ExecutedPrice (sizeLimit)
variable {r A Q H : ℕ} {S : Site k r}
  (L : Library S.pair.room A H Q) (M : Library S.endpoint.room A H Q)
def allocate {p h base : ℕ} {eps K : ℚ} (hp : 0<p) (he : 0<eps) (hk : 0≤K)
    (limit : offset p eps K ≤ h) (enough : sizeLimit p eps K h ≤ H)
    {P : Code q k} (sp : Short P H) (capacity : base+104*(Q+5)+33≤q) :
    Piece.Together (keyProgram L M q p eps K) (weightProgram L M q p eps K) P H base :=
  Piece.dual _ _ sp (small L M hp he hk limit enough).1 (small L M hp he hk limit enough).2
    (by obtain ⟨a,b⟩ := counts (q:=q) L M p eps K;omega)
end Site

end Coconut.ParallelStore.Tree

-- TreePool
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

/-- A local proof for a gate can use all private ports. No hypothesis
about the unwritten part of the caller's table is needed. -/
def Supply (r A H Q : ℕ) :=
  ∀ (k q : ℕ) (D : Ports k) (p : Fin (r+1) ↪ Fin k),
  (∀ j,¬D.protect (p j) ∧ p j≠D.L ∧ p j≠D.R) →
  ∀ g : Gate, {v : D.Primitive q g A H // v.code.count ≤ Q}

variable {r A H Q h : ℕ}

def supply (F : Supply r A H Q) (D : Layout ι k h r) : Library D.room A H Q where
  mask := D.mask
  atom q g d h := (F k q _ D.priv (D.storage d h) g).val
  bound q g d h := (F k q _ D.priv (D.storage d h) g).property

def emptyTable (q k : ℕ) : Code q k := ⟨fun _ _ => none⟩
theorem emptyShort : Short (emptyTable q k) H := fun _ _ => Nat.zero_le _

namespace Site
def consecutive {d : ℕ} (size : d+16+(r+1)≤k) (j x y g : Fin d) : Site k r where
  keep a := a.val<d ∨ d+16+(r+1)≤a.val
  mask := by intro a;infer_instance
  row := ⟨j.val,by omega⟩
  lower := ⟨x.val,by omega⟩
  upper := ⟨y.val,by omega⟩
  grid := ⟨g.val,by omega⟩
  active := ⟨.inl j.isLt,.inl x.isLt,.inl y.isLt,.inl g.isLt⟩
  addr := ⟨fun i => ⟨d+i.val,by omega⟩,fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩
  work := ⟨fun i => ⟨d+16+i.val,by omega⟩,fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩
  diff := by
    intro i a e
    have z : d+i.val=d+16+a.val := congrArg Fin.val e
    omega
  openA := by intro i;change ¬(d+i.val<d ∨ d+16+(r+1)≤d+i.val);omega
  openW := by intro i;change ¬(d+16+i.val<d ∨ d+16+(r+1)≤d+16+i.val);omega

open ExecutedPrice (sizeLimit)
def build (S : Site k r) (F : Supply r A H Q) {p : ℕ} {eps K : ℚ}
    (hp : 0<p) (he : 0<eps) (hk : 0≤K)
    (limit : offset p eps K ≤ h) (enough : sizeLimit p eps K h ≤ H) :
    let L := supply F S.pair
    let M := supply F S.endpoint
    let n := 104*(Q+5)+33
    Piece.Together (keyProgram L M n p eps K) (weightProgram L M n p eps K)
      (emptyTable n k) H 0 :=
  allocate (supply F S.pair) (supply F S.endpoint) hp he hk limit enough emptyShort
    (by simp)
end Site

end Coconut.ParallelStore.Tree

-- TreeTwoRuns
namespace Coconut.ParallelStore.Tree
open C7R6StackTable
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
variable {q k : ℕ} {ι : Type}

open F4ReciprocalBitStream (valueLE)
namespace Site
variable {r A Q H : ℕ} (S : Site k r)

open D3MomentRecordTape (Output)
open D3MomentRecordTape.Configured
variable {S} (L : Library S.pair.room A H Q) (M : Library S.endpoint.room A H Q)
variable {p base : ℕ} {eps K : ℚ} {P : Code q k}

theorem bothFirst (hp : 0<p) (he : 0<eps)
    (T : Piece.Together (keyProgram L M q p eps K) (weightProgram L M q p eps K) P H base) :
    T.table.code T.left = P.code T.left ∧ T.table.code T.right = P.code T.right ∧
    ∀ (l : Lanes) (o : Output) (j w x y : Word) (b : Bits k), S.input b j x y l.grid →
    (∀ (t : ℕ) (v : Series.Argument), 0<valueLE l.grid →
      (Endpoint.keyBox p eps K).Runs (.key l o j w x y) t v →
      (keyProgram L M q p eps K).Complete T.table T.a T.left S.keep b (A+3) (t+1) (S.keyReady v)) ∧
    (∀ (t : ℕ) (v : Word), (Endpoint.weightBox p eps K).Runs (.weight l o j w x y) t v →
      (weightProgram L M q p eps K).Complete T.table T.b T.right S.keep b (A+3) (t+1)
        (S.weightReady v)) := by
  refine ⟨T.outside _ (fun a => (T.freeA a).1) (fun a => (T.freeB a).2),
    T.outside _ (fun a => (T.freeA a).2) (fun a => (T.freeB a).1),?_⟩
  intro l o j w x y b i
  constructor
  · intro t v hg run
    exact keyFirst L M hp he i hg run _ (fun a => (T.freeA a).1) T.first
  · intro t v run
    exact weightFirst L M i run _ (fun a => (T.freeB a).1) T.second

end Site

end Coconut.ParallelStore.Tree
