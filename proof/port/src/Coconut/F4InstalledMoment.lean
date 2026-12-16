import Coconut.F4PublishedLoader
import Coconut.F4UniformMomentRun
import Coconut.F3PhysicalClock

/- EndRoute by the math-second contributor …47c8, via …7bed. Source dated 2026-12-13
   SHA256 b7b11f93e3f94d8c4bfe871e6fbbfb63d5e22c0c51bd88556f38af54a8635088. -/

/-! # The signed coefficient exit on a single fixed table

The two PackedExit control lanes can be overwritten as soon as Release
has committed. The following four phase selectors live elsewhere. Only
the last group of a successful phase can raise the corresponding flag.
The prefix of every iteration also preserves the actual stack carrier.
-/

namespace Coconut.F3CoefficientRun.EndRoute
noncomputable section
open F4UniformMomentRun F4UniformMomentRun.Caller
open Install (Bank Outside)
open ScaleBounds (Bounded)
open Groups (Group)
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option autoImplicit false
variable {N w : ℕ}
structure S (N : ℕ) where
  l : Bank N
  done : Fin N
  tmp : Fin 4 ↪ Fin N
  hu : Fin N
  far : ∀ j, Outside l (tmp j)
  diff : ∀ j, tmp j ≠ done
  off : Outside l done
  unit : Outside l hu
  sep : ∀ j, tmp j ≠ hu
  other : done ≠ hu

def dup (g : Group N 6) (src dst : Fin N) : Group N 6 where
  A i := if i=dst then g.A src else g.A i
  C := g.C
  D i := if i=dst then g.D src else g.D i

theorem dup_eval (g : Group N 6) (u v : Fin N) (x : Vec N) :
    Groups.eval (dup g u v) x = Function.update (Groups.eval g x) v (Groups.eval g x u) := by
  funext i
  by_cases e : i=v
  · subst i; rw [Function.update_self]; simp [Groups.eval,Coconut.source,qmul,dup]
  rw [Function.update_of_ne e]
  simp [Groups.eval,Coconut.source,qmul,dup,e]

structure Segment (N : ℕ) where
  pre : List (Group N 6)
  last : Group N 6
  src : Fin N

namespace Segment
variable (f : Segment N)
def pass := Groups.run (f.pre ++ [f.last])
def code (dst : Fin N) := f.pre ++ [dup f.last f.src dst]
theorem eval (i : Fin N) (x : Vec N) :
    Groups.run (f.code i) x = Function.update (f.pass x) i (f.pass x f.src) := by
  unfold code pass
  rw [Groups.run_append,Groups.run_append]
  exact dup_eval _ _ _ _

def Holds (ctrl : Fin N → Prop) : Prop :=
  ∀ x j, ctrl j → ∀ u ≤ f.pre.length, Groups.run (f.pre.take u) x j=x j

theorem prior {ctrl : Fin N → Prop} (prior₀ : f.Holds ctrl) (i : Fin N) (x : Vec N) :
    Protected ctrl (f.code i) x (Function.update (f.pass x) i (f.pass x f.src)) := by
  refine ⟨?_,f.eval _ _⟩
  intro j h u hu
  simp only [code,List.length_append,List.length_singleton] at hu
  have le : u ≤ f.pre.length := Nat.le_of_lt_succ hu
  rw [code,List.take_append_of_le_length le]
  exact prior₀ x j h u le

end Segment
namespace S
variable (s : S N)
def arm : Segment N := ⟨[],Release.arm s.l,s.l 0⟩
def scale : Segment N := ⟨[F4PopTagGroup.gate (Restore.src s.l),F4PopTagGroup.gate (Restore.dst s.l)],
  Rescale.write s.l,s.l 7⟩
def recode : Segment N := ⟨[F4PopTagGroup.gate (Install.raw s.l),Recode.complement s.l],
  Recode.write s.l,s.l 5⟩
def restore : Segment N := ⟨[F4PopTagGroup.gate (Restore.src s.l),F4PopTagGroup.gate (Restore.dst s.l)],
  Restore.turn s.l,s.l 10⟩

variable (body : List (Group N w))
def signed := Router.combine s.hu (s.l 11) body (s.arm.code (s.tmp 0))
def launch := Router.combine s.hu (s.l 10) (s.signed body) (s.arm.code (s.tmp 0))
def dropping := Router.combine s.hu (s.tmp 0) (s.launch body) (s.scale.code (s.tmp 1))
def coding := Router.combine s.hu (s.tmp 1) (s.dropping body) (s.recode.code (s.tmp 2))
def trimming := Router.combine s.hu (s.tmp 2) (s.coding body) (s.restore.code (s.tmp 3))
def rows := Router.combine s.hu (s.tmp 3) (s.trimming body) (Commit.groups s.l s.done)
theorem depth : (s.rows body).length = max body.length 5 := by
  simp only [rows,trimming,coding,dropping,launch,signed,Router.depth,
    scale,recode,arm,restore,Segment.code,List.length_append,List.length_cons,List.length_nil,
    Commit.groups]
  omega
end S
end
end Coconut.F3CoefficientRun.EndRoute


namespace Coconut.F3CoefficientRun.EndRoute
noncomputable section
open F4UniformMomentRun F4UniformMomentRun.Caller
open Install (Bank Outside)
open ScaleBounds (Bounded)
open Groups (Group)
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option autoImplicit false
variable {N w : ℕ}

namespace S
variable {s : S N} {x y : Vec N} {body : List (Group N w)}
def Core (s : S N) (i : Fin N) := Outside s.l i ∨ i=s.l 0
def Safe (s : S N) (i : Fin N) := s.Core i ∧ i≠s.done ∧ ∀ j, s.tmp j ≠ i
def guard (s : S N) (outer : Fin N → Prop) (i : Fin N) :=
  outer i ∨ i=s.hu ∨ i=s.l 0 ∨ i=s.done ∨ ∃ j, s.tmp j=i
def between (s : S N) (outer : Fin N → Prop) (i : Fin N) :=
  (s.guard outer i ∨ i=s.l 10) ∨ i=s.l 11

structure Live (s : S N) (stage : ℕ) (x : Vec N) : Prop where
  box : Bounded 1 x
  hu : x s.hu=1
  car : x (s.l 0)=1
  low : x s.done=0
  pos : ∀ j, x (s.tmp j)=if j.val < stage then 1 else 0

theorem uCore : s.Core s.hu := .inl s.unit
theorem slot (j) : s.Core (s.tmp j) := .inl (s.far j)
theorem include_guard {outer : Fin N → Prop} (ok : ∀ i, outer i → s.Core i) :
    ∀ i, s.guard outer i → s.Core i := by
  rintro i (h|rfl|rfl|rfl|⟨j,rfl⟩)
  · exact ok i h
  · exact uCore
  · exact .inr rfl
  · exact .inl s.off
  · exact slot j

theorem one : s.Safe s.hu := ⟨uCore,s.other.symm,s.sep⟩
theorem car : s.Safe (s.l 0) := ⟨.inr rfl,s.off 0,fun j => (s.far j 0).symm⟩

variable {outer : Fin N → Prop}
theorem ordinary (h : Live s 0 x)
    (a : x (s.l 10)=0) (b : x (s.l 11)=0)
    (path : Protected (s.between outer) body x y) :
    Protected (s.guard outer) (s.rows body) x y := by
  let G := s.guard outer
  have u : G s.hu := .inr (.inl rfl)
  have t (i) : G (s.tmp i) := .inr (.inr (.inr (.inr ⟨i,rfl⟩)))
  have clear (i) : x (s.tmp i)=0 := by rw [h.pos,if_neg (Nat.not_lt_zero _)]
  have p₀ := path.left (s.arm.code (s.tmp 0)) (.inl (.inl u)) (.inr rfl) h.hu b h.box
  have p₁ := p₀.left (s.arm.code (s.tmp 0)) (.inl (.inl u)) (.inl (.inr rfl)) h.hu a h.box
  have p₂ : Protected G (s.launch body) x y := ⟨fun i hi => p₁.prior i (.inl (.inl hi)),p₁.out⟩
  exact ((((p₂.left _ u (t 0) h.hu (clear 0) h.box).left _ u (t 1) h.hu (clear 1) h.box).left
    _ u (t 2) h.hu (clear 2) h.box).left _ u (t 3) h.hu (clear 3) h.box)

theorem begin_at (body : List (Group N w)) (h : Live s 0 x)
    (tag : x (s.l 10)=1 ∨ x (s.l 10)=0 ∧ x (s.l 11)=1)
    (path : Protected (fun _ => True) (s.arm.code (s.tmp 0)) x y) :
    Protected s.Core (s.rows body) x y := by
  have p : Protected (fun _ => True) (s.launch body) x y := by
    rcases tag with a|⟨a,b⟩
    · exact path.right _ trivial trivial h.hu a h.box
    · exact (path.right body trivial trivial h.hu b h.box).left _ trivial trivial h.hu a h.box
  have al : Protected s.Core (s.launch body) x y := ⟨fun i _ => p.prior i trivial,p.out⟩
  have clear (i) : x (s.tmp i)=0 := by rw [h.pos,if_neg (Nat.not_lt_zero _)]
  exact ((((al.left _ uCore (slot 0) h.hu (clear 0) h.box).left _ uCore (slot 1) h.hu (clear 1)
    h.box).left _ uCore (slot 2) h.hu (clear 2) h.box).left _ uCore (slot 3) h.hu (clear 3) h.box)

theorem stage₁ (body : List (Group N w)) (h : Live s 1 x)
    (path : Protected s.Core (s.scale.code (s.tmp 1)) x y) :
    Protected s.Core (s.rows body) x y :=
  ((((path.right (s.launch body) uCore (slot 0) h.hu (h.pos 0) h.box).left _
    uCore (slot 1) h.hu (h.pos 1) h.box).left _ uCore (slot 2) h.hu (h.pos 2) h.box).left _
      uCore (slot 3) h.hu (h.pos 3) h.box)

theorem stage₂ (body : List (Group N w)) (h : Live s 2 x)
    (path : Protected s.Core (s.recode.code (s.tmp 2)) x y) :
    Protected s.Core (s.rows body) x y :=
  (((path.right (s.dropping body) uCore (slot 1) h.hu (h.pos 1) h.box).left _
    uCore (slot 2) h.hu (h.pos 2) h.box).left _ uCore (slot 3) h.hu (h.pos 3) h.box)

theorem stage₃ (body : List (Group N w)) (h : Live s 3 x)
    (path : Protected s.Core (s.restore.code (s.tmp 3)) x y) :
    Protected s.Core (s.rows body) x y :=
  ((path.right (s.coding body) uCore (slot 2) h.hu (h.pos 2) h.box).left _
    uCore (slot 3) h.hu (h.pos 3) h.box)

theorem stage₄ (body : List (Group N w)) (h : Live s 4 x)
    (path : Protected s.Core (Commit.groups s.l s.done) x y) :
    Protected s.Core (s.rows body) x y :=
  path.right (s.trimming body) uCore (slot 3) h.hu (h.pos 3) h.box

end S

end
end Coconut.F3CoefficientRun.EndRoute


namespace Coconut.F3CoefficientRun.EndRoute
noncomputable section
open F4UniformMomentRun F4UniformMomentRun.Caller
open Install (Bank Outside)
open ScaleBounds (Bounded)
open Groups (Group)
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option autoImplicit false
variable {N w : ℕ}

namespace S
variable {s : S N} {x y z : Vec N} {body : List (Group N w)}

structure Beat (s : S N) (body : List (Group N w)) (x y : Vec N) : Prop where
  box : Bounded 1 x
  low : x s.done=0
  one : x s.hu=1
  carry : x (s.l 0)=1
  go : Protected s.Core (s.rows body) x y
  bounded : Bounded 1 y
  keep : ∀ i, s.Safe i → y i=x i

structure Path (s : S N) (body : List (Group N w)) (x y : Vec N) (t : ℕ) : Prop where
  finish : (Groups.run (s.rows body))^[t] x=y
  each : ∀ i<t, s.Beat body ((Groups.run (s.rows body))^[i] x)
    ((Groups.run (s.rows body))^[i+1] x)

theorem Path.cat {t u : ℕ} (a : s.Path body x y t) (b : s.Path body y z u) :
    s.Path body x z (t+u) := by
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,a.finish,b.finish]
  intro i hi
  by_cases e : i<t
  · exact a.each i e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
  rw [Nat.add_assoc,Nat.add_comm t (j+1),Nat.add_comm t j,
    Function.iterate_add_apply,Function.iterate_add_apply,a.finish]
  exact b.each j (by omega)

theorem Path.of_run (v : ℕ → Vec N) (t : ℕ)
    (h : ∀ i<t, s.Beat body (v i) (v (i+1))) : s.Path body (v 0) (v t) t := by
  have eq (i) (hi : i≤t) : (Groups.run (s.rows body))^[i] (v 0)=v i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      exact (h i hi).go.out
  refine ⟨eq t le_rfl,?_⟩
  intro i hi
  rw [eq i hi.le,eq _ hi]; exact h _ hi

theorem Path.last {t : ℕ} (p : s.Path body x y t) (b : s.Beat body y z) :
    s.Path body x z (t+1) := by
  have h : s.Path body y z 1 := by
    refine ⟨?_,?_⟩
    · rw [Function.iterate_one,b.go.out]
    intro i hi
    have : i=0 := by omega
    subst i
    rw [Function.iterate_one,Function.iterate_zero_apply,b.go.out]
    exact b
  exact p.cat h

theorem Live.keep {i : ℕ} (h : s.Live i x) (box : Bounded 1 y)
    (same : ∀ j, s.Core j → y j=x j) : s.Live i y :=
  ⟨box,(same _ uCore).trans h.hu,(same _ (.inr rfl)).trans h.car,
    (same _ (.inl s.off)).trans h.low,fun j => (same _ (slot j)).trans (h.pos j)⟩

def bump (s : S N) (i : Fin 4) (x : Vec N) := Function.update x (s.tmp i) 1

theorem unchanged (i : Fin 4) (a : Fin N) (ha : s.tmp i ≠ a) :
    s.bump i x a=x a := Function.update_of_ne ha.symm _ _

theorem Live.raise (i : Fin 4) (h : s.Live i.val x) :
    s.Live (i.val+1) (s.bump i x) := by
  refine ⟨?_,(unchanged i _ (s.sep i)).trans h.hu,
    (unchanged i _ (s.far i 0).symm).trans h.car,(unchanged i _ (s.diff i)).trans h.low,?_⟩
  · intro j
    by_cases e : s.tmp i=j
    · subst j; simp [bump]
    rw [unchanged i _ e]
    exact h.box _
  intro j
  by_cases e : i=j
  · subst j; simp [bump]
  have ne := s.tmp.injective.ne e
  have nv : i.val ≠ j.val := fun a => e (Fin.ext a)
  rw [unchanged i _ ne,h.pos]
  split_ifs <;> first | rfl | omega

theorem lift (s : S N) (q : Fin 4) (f : Segment N) (body : List (Group N w))
    (h : s.Live q.val x) (n : ℕ)
    (bx : ∀ i, i ≤ n+1 → Bounded 1 (f.pass^[i] x))
    (same : ∀ i, i ≤ n+1 → ∀ j, s.Core j → f.pass^[i] x j=x j)
    (quiet : ∀ i<n, f.pass^[i+1] x f.src=0)
    (last : f.pass^[n+1] x f.src=1)
    (prior : ∀ v, s.Live q.val v →
      Protected s.Core (s.rows body) v (Function.update (f.pass v) (s.tmp q) (f.pass v f.src))) :
    let out := s.bump q (f.pass^[n+1] x)
    s.Path body x out (n+1) ∧ s.Live (q.val+1) out := by
  intro out
  let v := fun i => f.pass^[i] x
  have succ (i) : f.pass (v i) = v (i+1) := (Function.iterate_succ_apply' _ _ _).symm
  have live (i) (le : i≤n+1) : s.Live q.val (v i) := h.keep (bx i le) (same i le)
  have path : s.Path body x (v n) n := by
    apply Path.of_run v
    intro i hi
    have a := live i (by omega)
    have b := live (i+1) (by omega)
    refine ⟨a.box,a.low,a.hu,a.car,?_,b.box,
      fun j hj => (same (i+1) (by omega) j hj.1).trans (same i (by omega) j hj.1).symm⟩
    have p := prior _ a
    have z : v (i+1) (s.tmp q)=0 := (b.pos q).trans (if_neg (lt_irrefl _))
    rw [succ i] at p
    rw [show v (i+1) f.src=0 from quiet i hi,← z,Function.update_eq_self] at p
    exact p
  have a := live n (by omega)
  have b := Live.raise q (live (n+1) le_rfl)
  refine ⟨path.last ⟨a.box,a.low,a.hu,a.car,?_,b.box,?_⟩,b⟩
  · have p := prior _ a
    rw [succ n] at p
    rw [show v (n+1) f.src=1 from last] at p
    exact p
  · intro j hj
    exact (unchanged q j (hj.2.2 q)).trans ((same _ le_rfl _ hj.1).trans
      (same n (by omega) _ hj.1).symm)
end S

end
end Coconut.F3CoefficientRun.EndRoute


namespace Coconut.F3CoefficientRun.EndRoute
noncomputable section
open F4UniformMomentRun F4UniformMomentRun.Caller
open Install (Bank Outside)
open ScaleBounds (Bounded)
open Groups (Group)
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option autoImplicit false
variable {N w : ℕ}

namespace S
open FiniteCircuit (dot basis)
variable {s : S N} {x : Vec N}

theorem Core.ne {i : Fin N} (h : s.Core i) (a : Fin 14) (ha : a≠0) : i≠s.l a := by
  rcases h with h|rfl
  · exact (h a).symm
  exact s.l.injective.ne (Ne.symm ha)

theorem Core.out {i : Fin N} (h : s.Core i) :
    Recode.outside s.l i ∧ Restore.Outside s.l i := by
  have a := h.ne 2 (by decide)
  have b := h.ne 3 (by decide)
  have c := h.ne 5 (by decide)
  have d := h.ne 6 (by decide)
  have e := h.ne 7 (by decide)
  have f := h.ne 8 (by decide)
  exact ⟨⟨a,b,c,d,e,f⟩,a,b,c,d,e,f,h.ne 10 (by decide),h.ne 11 (by decide)⟩

theorem tag (L : F4PopTagGroup.Layout N) (x : Vec N) (j : Fin N)
    (hz : j ≠ L.zero) (ho : j ≠ L.one) :
    Groups.eval (F4PopTagGroup.gate L) x j = x j := by
  have ha : (F4PopTagGroup.gate L).A j = basis j := by
    funext i
    simp [F4PopTagGroup.gate,hz,ho,basis,eq_comm]
  have hd : (F4PopTagGroup.gate L).D j = 0 := by
    funext i
    simp [F4PopTagGroup.gate,hz,ho]
  change dot ((F4PopTagGroup.gate L).A j) x + dot ((F4PopTagGroup.gate L).D j) _ = _
  simp [ha,hd]

theorem scale_holds (s : S N) : s.scale.Holds s.Core := by
  intro v i hi j hj
  have a (u) := tag (Restore.src s.l) u i (hi.ne 5 (by decide)) (hi.ne 6 (by decide))
  have b (u) := tag (Restore.dst s.l) u i (hi.ne 7 (by decide)) (hi.ne 8 (by decide))
  change j ≤ 2 at hj
  interval_cases j <;> simp only [scale,List.take_zero,List.take_succ_cons,Groups.run,a,b]

theorem recode_holds (s : S N) : s.recode.Holds s.Core := by
  intro v i hi j hj
  have a (u) := tag (Install.raw s.l) u i (hi.ne 7 (by decide)) (hi.ne 8 (by decide))
  have b (u : Vec N) : Groups.eval (Recode.complement s.l) u i=u i := by
    change dot ((Recode.complement s.l).A i) u + dot ((Recode.complement s.l).D i) _ = _
    simp [Recode.complement,hi.ne 5 (by decide)]
  change j ≤ 2 at hj
  interval_cases j <;> simp only [recode,List.take_zero,List.take_succ_cons,Groups.run,a,b]

theorem restore_holds (s : S N) : s.restore.Holds s.Core := s.scale_holds

theorem commit_holds (s : S N) (v : Vec N) :
    Protected s.Core (Commit.groups s.l s.done) v (Commit.pass s.l s.done v) := by
  refine ⟨?_,rfl⟩
  intro i hi j hj
  change j < 5 at hj
  have a (u) := tag (Install.mark s.l) u i (hi.ne 5 (by decide)) (hi.ne 6 (by decide))
  have b (u) := tag (Install.raw s.l) u i (hi.ne 7 (by decide)) (hi.ne 8 (by decide))
  have c (u) := tag (Install.rev s.l) u i (hi.ne 9 (by decide)) (hi.ne 10 (by decide))
  have e (u : Vec N) : Groups.eval (Install.probe s.l) u i=u i := by
    change dot ((Install.probe s.l).A i) u + dot ((Install.probe s.l).D i) _ = _
    simp [Install.probe,hi.ne 13 (by decide)]
  interval_cases j <;> simp only [Commit.groups,List.take_zero,List.take_succ_cons,Groups.run,a,b,c,e]

end S

end
end Coconut.F3CoefficientRun.EndRoute


namespace Coconut.F3CoefficientRun.EndRoute
noncomputable section
open F4UniformMomentRun F4UniformMomentRun.Caller
open Install (Bank Outside)
open ScaleBounds (Bounded)
open Groups (Group)
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option autoImplicit false
variable {N w : ℕ}

namespace S
variable {s : S N} {x : Vec N} (body : List (Group N w))
  {m a k y t r : List Bool} {b neg : Bool}

theorem bank_at (q : Fin 4) (i : Fin 14) :
    s.bump q x (s.l i)=x (s.l i) := unchanged q _ (s.far q i).symm

theorem arm_path (live : s.Live 0 x) (entry : Release.Read s.l x m a k b)
    (tag : x (s.l 10)=1 ∨ x (s.l 10)=0 ∧ x (s.l 11)=1) :
    let v := s.bump 0 (Release.pass s.l x)
    s.Path body x v 1 ∧ s.Live 1 v ∧ Rescale.Entry s.l v m a k b := by
  intro v
  obtain ⟨e,box,keep⟩ := Release.enter entry live.box
  have alive := (live.keep box (fun i hi => by
    rcases hi with hi|rfl
    · exact keep i hi
    exact e.input.unit.trans live.car.symm))
  have next₀ := Live.raise 0 alive
  have act : Protected (fun _ => True) (s.arm.code (s.tmp 0)) x v := by
    have run := s.arm.prior (ctrl:=fun _ => True)
      (by intro _ _ _ i hi; change i≤0 at hi; rw [Nat.eq_zero_of_le_zero hi]; rfl) (s.tmp 0) x
    rw [show s.arm.pass x s.arm.src=1 from e.input.unit] at run
    exact run
  have step : s.Beat body x v :=
    ⟨live.box,live.low,live.hu,live.car,begin_at body live tag act,next₀.box,by
      intro i hi
      rw [show v i=Release.pass s.l x i from unchanged 0 _ (hi.2.2 0)]
      rcases hi.1 with h|rfl
      · exact keep i h
      exact e.input.unit.trans live.car.symm⟩
  have zero : s.Path body x x 0 := ⟨rfl,by intro i hi;omega⟩
  have run := And.intro (zero.last step) next₀
  refine ⟨run.1,run.2,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    unfold v <;> rw [bank_at] <;>
    first | exact e.input.unit | exact e.input.src | exact e.input.dst | exact e.input.neg |
      exact e.width | exact e.out | exact e.stop | exact e.dest | exact e.flag

theorem scale_path (live : s.Live 1 x) (entry : Rescale.Entry s.l x m a k b)
    (spec : finishStep^[k.length+1] (.drop b a k) = .convert b b y []) :
    let v := s.bump 1 ((Rescale.pass s.l)^[k.length+1] x)
    s.Path body x v (k.length+1) ∧ s.Live 2 v ∧ Recode.Entry s.l v m y b := by
  intro v
  obtain ⟨early,quiet,box,last,e⟩ := Rescale.to_recode entry live.box spec
  obtain ⟨_,_,_,_,_,keep⟩ := Rescale.run entry.input live.box spec
  have bd (i) (le : i ≤ k.length+1) : Bounded 1 ((Rescale.pass s.l)^[i] x) :=
    le.eq_or_lt.elim (fun h => h.symm ▸ box) (early i)
  have run := s.lift 1 s.scale body live k.length bd
    (fun i le j h => keep i j le h.out.1) quiet last
    (fun u h => stage₁ body h (s.scale.prior s.scale_holds _ _))
  refine ⟨run.1,run.2,⟨⟨?_,?_,?_,?_⟩,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    unfold v <;> rw [bank_at] <;>
    first | exact e.input.core.unit | exact e.input.core.src | exact e.input.core.dst |
      exact e.input.core.neg | exact e.input.carry | exact e.width | exact e.out |
      exact e.stop | exact e.dest | exact e.flag

theorem recode_path (live : s.Live 2 x) (entry : Recode.Entry s.l x m y b)
    (spec : finishStep^[y.length+1] (.convert b b y []) = .trim b t) :
    let v := s.bump 2 ((Recode.pass s.l)^[y.length+1] x)
    s.Path body x v (y.length+1) ∧ s.Live 3 v ∧ Restore.Start s.l v m t b := by
  intro v
  obtain ⟨early,quiet,box,last,e⟩ := Recode.to_start entry live.box spec
  obtain ⟨_,_,_,_,_,keep⟩ := Recode.run entry.input live.box spec
  have bd (i) (le : i ≤ y.length+1) : Bounded 1 ((Recode.pass s.l)^[i] x) :=
    le.eq_or_lt.elim (fun h => h.symm ▸ box) (early i)
  have run := s.lift 2 s.recode body live y.length bd
    (fun i le j h => keep i j le h.out.1) quiet last
    (fun u h => stage₂ body h (s.recode.prior s.recode_holds _ _))
  refine ⟨run.1,run.2,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    unfold v <;> rw [bank_at] <;>
    first | exact e.core.unit | exact e.core.src | exact e.core.dst | exact e.core.neg |
      exact e.markers | exact e.out | exact e.stop | exact e.dest | exact e.flag

theorem restore_path (live : s.Live 3 x) (entry : Restore.Start s.l x m t b)
    (spec : finishStep^[t.length+1] (.trim b t) = .ready neg r) :
    let v := s.bump 3 ((Restore.pass s.l)^[t.length+1] x)
    s.Path body x v (t.length+1) ∧ s.Live 4 v ∧ Install.Entry s.l v m r neg := by
  intro v
  obtain ⟨early,box,last,e,keep⟩ := Restore.to_entry entry live.box spec
  have bd (i) (le : i ≤ t.length+1) : Bounded 1 ((Restore.pass s.l)^[i] x) :=
    le.eq_or_lt.elim (fun h => h.symm ▸ box) (fun h => (early i h).1)
  have run := s.lift 3 s.restore body live t.length bd
    (fun i _ j h => keep i j h.out.2) (fun i hi => (early (i+1) (by omega)).2) last
    (fun u h => stage₃ body h (s.restore.prior s.restore_holds _ _))
  refine ⟨run.1,run.2,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold v <;> rw [bank_at] <;>
    first | exact e.unit | exact e.markers | exact e.source | exact e.tmp | exact e.out |
      exact e.sign | exact e.dest | exact e.flag

end S

end
end Coconut.F3CoefficientRun.EndRoute


namespace Coconut.F3CoefficientRun.EndRoute
noncomputable section
open F4UniformMomentRun F4UniformMomentRun.Caller
open Install (Bank Outside)
open ScaleBounds (Bounded)
open Groups (Group)
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option autoImplicit false
variable {N w : ℕ}

namespace S
open F1ReturnToNextRequest (magnitudeBits)
open NoPECoefficientDivisionWriteback (num)
variable {s : S N} {x : Vec N} (body : List (Group N w))
  {m a k y t r : List Bool} {b neg : Bool}

theorem commit_car (s : S N) (v : Vec N) : Commit.pass s.l s.done v (s.l 0)=v (s.l 0) := by
  rw [Commit.unchanged _ _ _ _ (s.off 0)]
  let u := Groups.eval (Install.probe s.l) (Install.marked s.l v)
  have eq : u (s.l 0) = v (s.l 0) :=
    (s.commit_holds v).prior _ (.inr rfl) 4 (show 4<5 by decide)
  change FiniteCircuit.dot ((Install.move s.l).A (s.l 0)) u +
    FiniteCircuit.dot ((Install.move s.l).D (s.l 0)) _ = _
  simpa +decide [Install.move,Install.is_scratch] using eq

theorem commit_path (live : s.Live 4 x) (e : Install.Entry s.l x m r neg) :
    let n := Install.ticks m.length r.length
    let z := (Commit.pass s.l s.done)^[n] x
    s.Path body x z n ∧ z s.done=1 ∧ Bounded 1 z ∧
      Install.Output s.l z (magnitudeBits m.length (num r)) neg := by
  intro n z
  let v := fun i => (Commit.pass s.l s.done)^[i] x
  have succ (i) : v (i+1) = Commit.pass s.l s.done (v i) :=
    Function.iterate_succ_apply' _ _ _
  have same (i : ℕ) (j) (hj : s.Core j) (d : j ≠ s.done) : v i j=x j := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [succ,← ih]
      rcases hj with out|rfl
      · rw [Commit.unchanged _ _ _ _ d,Install.keep_pass _ _ _ out]
      exact s.commit_car _
  obtain ⟨_,pre,flag,box,out,_,_⟩ := Commit.run s.off live.low e live.box
  refine ⟨Path.of_run v n ?_,flag,box,out⟩
  intro i hi
  have act : s.Live 4 (v i) := by
    apply live.keep (pre i hi).1
    intro j hj
    by_cases d : j=s.done
    · subst j; exact (pre i hi).2.1.trans live.low.symm
    exact same i j hj d
  have bound : Bounded 1 (v (i+1)) := by
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with h|h
    · rw [show i+1=n from h]; exact box
    exact (pre _ h).1
  refine ⟨act.box,act.low,act.hu,act.car,?_,bound,?_⟩
  · rw [succ]
    exact stage₄ body act (s.commit_holds _)
  intro j h
  exact (same _ j h.1 h.2.1).trans (same _ j h.1 h.2.1).symm

/-- Cut the actual execution at the final pull. Use the physical sign,
accumulator and scale from that pull. The interpreter clock remains
unchanged when the four private routing bits are set. -/
theorem discharge {p : ℕ} {eps K : ℚ} {a₀ : Resident.Stage p eps K}
    {c : FactorLoop.Constants} {acc : Inlet.Tape} {marks raw word : List Bool}
    {time pad : ℕ} {neg : Bool}
    (h : Delivered (Resident.fetch p eps K) a₀ (.rows (.ready c acc marks))
      marks time pad neg raw word) :
    ∃ i sign bits count u, (step (link (Resident.fetch p eps K)))^[i] (.call (.pull a₀) false [] []) =
        .call (.pull (.rows (.ready c acc marks))) sign bits count ∧
      0 < u ∧ i+u < time+pad ∧
      ∀ (s : S N) {x : Vec N}, s.Live 0 x → Release.Read s.l x marks bits count sign →
        (x (s.l 10)=1 ∨ x (s.l 10)=0 ∧ x (s.l 11)=1) →
        ∃ z, s.Path body x z u ∧ z s.done=1 ∧ Bounded 1 z ∧ Install.Output s.l z word neg := by
  obtain ⟨i,b,a,k,j,call,ts,run⟩ := Release.pre_call h
  obtain ⟨y,t,e,f,g,cap⟩ := Rescale.phases run
  obtain ⟨le,word_eq⟩ := Install.word_unique h.2
  let u := 1+(k.length+1)+(y.length+1)+(t.length+1)+Install.ticks marks.length raw.length
  refine ⟨i,b,a,k,u,call,by unfold u; omega,by unfold u; omega,?_⟩
  intro s x active entry tag₀
  obtain ⟨p₀,h₀,e₀⟩ := arm_path body active entry tag₀
  obtain ⟨p₁,h₁,e₁⟩ := scale_path body h₀ e₀ e
  obtain ⟨p₂,h₂,e₂⟩ := recode_path body h₁ e₁ f
  obtain ⟨p₃,h₃,e₃⟩ := restore_path body h₂ e₂ g
  obtain ⟨p₄,flag,box,out⟩ := commit_path body h₃ e₃
  refine ⟨_,(((p₀.cat p₁).cat p₂).cat p₃).cat p₄,flag,box,?_⟩
  rw [word_eq]
  exact out

end S

end
end Coconut.F3CoefficientRun.EndRoute


namespace Coconut.F3CoefficientRun.EndRoute
noncomputable section
open F4UniformMomentRun F4UniformMomentRun.Caller
open Install (Bank Outside)
open ScaleBounds (Bounded)
open Groups (Group)
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option autoImplicit false
variable {N w : ℕ}

namespace Physical
open FrontSpace (J E R regs embed exit intervals tmp)
open C7R6StackTable (Config data regIndex values)
variable {C D a : ℕ} (fit : C+2+(602+J D a) ≤ N)
  {hu : Fin N} (lo : hu.val ≤ C+30)

def phase : Fin 4 ↪ Fin 64 := FrontSpace.slice 59 (by decide)
def bits : Fin 4 ↪ Fin N := (phase.trans (tmp D a)).trans (embed fit)

theorem within (i : Fin 14) (j : Fin 64) :
    C+30 < (Commit.bank fit i).val ∧
    (Commit.bank fit i).val < (embed fit (tmp D a j)).val ∧
    (embed fit (tmp D a j)).val < E C D a := by
  obtain ⟨u,v,b,d,_⟩ := intervals fit ⟨0,by unfold R; omega⟩ (PackedExit.coord (exit D) i) j
  exact ⟨u.trans v,b,d⟩

theorem tailroom (j : Fin 4) :
    C+30 < (bits fit j).val ∧ (bits fit j).val < (Commit.flag fit).val := by
  obtain ⟨u,v,_⟩ := within fit 0 (phase j)
  refine ⟨u.trans v,?_⟩
  apply Nat.add_lt_add_left
  apply Nat.add_lt_add_left
  exact (show 59+j.val < 63 from by omega)

def place (lo : hu.val ≤ C+30) : S N where
  l := Commit.bank fit
  done := Commit.flag fit
  tmp := bits fit
  hu := hu
  far j i := fun e => (within fit i (phase j)).2.1.ne (congrArg Fin.val e)
  diff j := fun e => (tailroom fit j).2.ne (congrArg Fin.val e)
  off := (Commit.location fit).2
  unit i := fun e => (lo.trans_lt (within fit i 63).1).ne (congrArg Fin.val e.symm)
  sep j := fun e => (lo.trans_lt (tailroom fit j).1).ne (congrArg Fin.val e.symm)
  other := fun e => (lo.trans_lt ((tailroom fit 0).1.trans (tailroom fit 0).2)).ne
    (congrArg Fin.val e.symm)

theorem protected_wire (j : Fin N) (h : j.val ≤ C+30 ∨ E C D a ≤ j.val) :
    (place fit lo).Safe j := by
  have last : (Commit.flag fit).val < E C D a := (within fit 0 63).2.2
  refine ⟨.inl ?_,?_,?_⟩
  · intro i eq
    have p := within fit i 63
    have e : (Commit.bank fit i).val = j.val := congrArg Fin.val eq
    change C+30 < (Commit.bank fit i).val ∧
      (Commit.bank fit i).val < (Commit.flag fit).val ∧ _ at p
    omega
  · intro eq
    have e : j.val=(Commit.flag fit).val := congrArg Fin.val eq
    have p := tailroom fit 0
    omega
  intro i eq
  have e : (bits fit i).val=j.val := congrArg Fin.val eq
  have p := tailroom fit i
  omega

theorem selected {x : Vec N} {m a₁ k : List Bool} {b : Bool}
    {c : Config (FrontSpace.q D) 4 FrontSpace.k}
    (call : PackedExit.call (exit D) c m a₁ k b)
    (read : ∀ j, x (embed fit (regs D a j))=C7R6StackTable.pack c 0 j)
    (one : x hu=1) (box : Bounded 1 x)
    (cold : x (Commit.flag fit)=0) (off : ∀ j, x (bits fit j)=0) :
    let s := place fit lo
    s.Live 0 x ∧ Release.Read s.l x m a₁ k b ∧
    (x (s.l 10)=1 ∨ x (s.l 10)=0 ∧ x (s.l 11)=1) := by
  intro s
  have r := Commit.observe fit call read
  refine ⟨⟨box,one,r.unit,cold,fun j => (off j).trans (if_neg (Nat.not_lt_zero _)).symm⟩,r,?_⟩
  have sign := r.negative
  have pos : x (s.l 10) = C7R6StackTable.pack c 0
      (regIndex (FrontSpace.q D) 4 FrontSpace.k
        (data (C7R6StackTable.control ((exit D).tag false)))) :=
    read (PackedExit.bank (exit D) 10)
  have e := call.1
  cases b
  · left
    rw [pos]
    simp [C7R6StackTable.pack,FiniteCircuit.encode,values,C7R6StackTable.control,e,Machine.oneHot]
  · right
    refine ⟨?_,sign⟩
    rw [pos]
    simp [C7R6StackTable.pack,FiniteCircuit.encode,values,C7R6StackTable.control,e,Machine.oneHot,
      (exit D).tag.injective.eq_iff]

/-- One uniformly selected table, started at the two concrete
PackedExit labels. The location of the cut is obtained from the
interpreter before any observations of the packed machine are requested. -/
theorem delivered (body : List (Group N w))
    {p : ℕ} {eps K : ℚ} {a₀ : Resident.Stage p eps K}
    {c : FactorLoop.Constants} {acc : Inlet.Tape} {marks raw word : List Bool}
    {time pad : ℕ} {neg : Bool}
    (h : Delivered (Resident.fetch p eps K) a₀ (.rows (.ready c acc marks))
      marks time pad neg raw word) :
    let s := place fit lo
    ∃ i sign bits₀ count u, (step (link (Resident.fetch p eps K)))^[i] (.call (.pull a₀) false [] []) =
        .call (.pull (.rows (.ready c acc marks))) sign bits₀ count ∧
      0 < u ∧ i+u < time+pad ∧
      ∀ {x : Vec N} {cfg : Config (FrontSpace.q D) 4 FrontSpace.k},
        PackedExit.call (exit D) cfg marks bits₀ count sign →
        (∀ j, x (embed fit (regs D a j))=C7R6StackTable.pack cfg 0 j) →
        x hu=1 → Bounded 1 x → x s.done=0 → (∀ j, x (s.tmp j)=0) →
        ∃ z, s.Path body x z u ∧ z s.done=1 ∧ Bounded 1 z ∧ Install.Output s.l z word neg := by
  intro s
  obtain ⟨i,b,x,k,u,at₀,pos,cost,run⟩ := S.discharge body h
  refine ⟨i,b,x,k,u,at₀,pos,cost,?_⟩
  intro v cfg call seen one box cold low
  obtain ⟨live,entry,test⟩ := selected fit lo call seen one box cold low
  exact run s live entry test

end Physical

end
end Coconut.F3CoefficientRun.EndRoute

/-! The signed coefficient return uses four private cells beyond the actual
stack registers. The loader tests the local carrier. The surrounding selectors
test the physical unit, which is outside the bank. Only the last install group
can raise the caller's latch. -/
namespace Coconut.F4UniformMomentRun.Caller.PulseSpace.Mounted
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot)
open C7SameNetworkBoot (readerWidth)
open Successor (C)
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (J reg regs tmp embed intervals slice)
open ScaleBounds (Bounded)
open Groups (Group)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option autoImplicit false
set_option quotPrecheck false
variable {d a D a₀ : ℕ} {P : Plan d a} (Q : PulseSpace P)
  (size : Q.w=28) (space₀ : C a+2+(602+J D a₀) ≤ base d)

local notation "regs₀" => (regs D a₀).trans (embed space₀)
local notation "bank₀" => Layout.finalBank space₀
local notation "tail₀" => (tmp D a₀).trans (embed space₀)
local notation "end₀" => Commit.flag space₀
local notation "u₀" => fixedSlot d 0

/-- A single instance of the five-stage router, on the same registers that
are read by the caller. The main unit and the bank carrier are distinct. -/
abbrev site : EndRoute.S (base d) :=
  EndRoute.Physical.place space₀ (hu:=u₀) (Nat.zero_le _)

local notation "s₀" => site space₀

private theorem reassociate {A B C D : Type} (f : A ↪ B) (g : B ↪ C) (h : C ↪ D) :
    (f.trans g).trans h=f.trans (g.trans h) := by
  apply Function.Embedding.ext
  intro i
  rfl

theorem actual_bank : (s₀).l=Layout.finalBank space₀ :=
  reassociate (PackedExit.bank (FrontSpace.exit D)) (regs D a₀) (embed space₀)

theorem addresses (edge : Q.E=FrontSpace.E (C a) D a₀) :
    (s₀).l=Commit.bank space₀ ∧ (s₀).done=Q.latch ∧
    (∀ j : Fin 4, (s₀).tmp j = tail₀ ⟨59+j.val,by omega⟩) ∧
    (∀ i : Fin 64, (i.val<59 ∨ i.val=63) → ∀ j, (s₀).tmp j ≠ tail₀ i) := by
  refine ⟨rfl,Layout.last_cell Q space₀ edge,fun _ => rfl,?_⟩
  intro i outside j eq
  have h : 59+j.val=i.val := congrArg Fin.val ((tail₀).injective eq)
  omega

theorem guard_private {i : Fin (base d)}
    (lo : C a+30 < i.val) (hi : i.val<Q.latch.val) :
    ¬ Q.productionGuard size i := by
  have start : 206≤C a := by unfold C Successor.B;omega
  have fit := Q.fit
  have high := Q.high
  have last : i.val < Q.E-1 := hi
  have pc (k : Fin 8) : i≠phase P k := by
    intro h
    have eq : i.val=C a+2+k.val := congrArg Fin.val h
    omega
  rintro ((((g|h|h)|h)|h)|h)
  · rcases Q.shielded size g with h|h|h|h|h|h|h
    · omega
    · omega
    · omega
    · exact pc _ h
    · exact pc _ h
    · omega
    · omega
  · exact pc _ h
  · exact pc _ h
  · exact pc _ h
  · exact pc _ h
  · exact hi.ne (congrArg Fin.val h)

variable (edge : Q.E=FrontSpace.E (C a) D a₀)
include edge in
theorem guard_core (i) (h : Q.productionGuard size i) : (s₀).Core i := by
  refine Or.inl ?_
  intro k eq
  have b := EndRoute.Physical.within space₀ k 63
  have e : (Commit.bank space₀ k).val=i.val := congrArg Fin.val eq
  have lt : (Commit.bank space₀ k).val < (Commit.flag space₀).val := b.2.1
  have lo : C a+30 < i.val := b.1.trans_eq e
  have endEq : (Commit.flag space₀).val=Q.latch.val :=
    congrArg Fin.val (Layout.last_cell Q space₀ edge)
  exact guard_private Q size lo ((e.symm.trans_lt lt).trans_eq endEq) h

include edge in
theorem external_safe (low : P.Z+P.extra ≤ C a+31) (i : Fin (base d))
    (h : i.val<P.Z+P.extra ∨ Q.E ≤ i.val) : (s₀).Safe i := by
  apply EndRoute.Physical.protected_wire space₀
  omega

open Published

variable (pc : Fin 16 ↪ Fin (FrontSpace.q D))
    (other : Fin 185 → Option (Fin 7))
    {b : ℕ} (body : List (Group (base d) b))

local notation "loader₀" => Published.Physical.placed space₀ (pc 0) P other
local notation "rows₀" => (loader₀).rows ((s₀).rows body)

/-- The entry and the export test the same local carrier. The outer unit is
different. Thus the carrier must be protected separately from the outer bus. -/
theorem carrier :
    (loader₀).gate=(s₀).l 0 ∧ (loader₀).gate ≠ u₀ :=
  ⟨rfl, (s₀).unit 0⟩

/-- One three-group instruction of the given physical stack table.
The flags at the signed return labels are sampled only on a later feedback step. -/
def program (T : FrontSpace.Host D) :=
  Bus.Wide.place regs₀ (ParallelStore.bundle T)

theorem program_length (T : FrontSpace.Host D) : (program space₀ T).length=3 := by
  rfl

def arm :=
  Q.coefficientRows (rows₀) bank₀

theorem arm_length :
    (arm Q space₀ pc other body).length=max body.length 5 := by
  unfold arm
  rw [coefficient_depth]
  simp only [Published.Loader.rows,Router.depth,List.length_singleton,EndRoute.S.depth]
  omega

/-- The actual front of the ordinary program for the given embedded table. -/
def front (j : Idx P) {u : ℕ} (setup₀ : List (Group (base d) u))
    (T : FrontSpace.Host D) :=
  Q.frontRows₀ j setup₀ (arm Q space₀ pc other (program space₀ T))

/-- Finite induction on a local segment. Only already reached rows are
passed to the physical step, including when the segment has length zero. -/
theorem relay {X : Type} (next localStep : X → X) (ok : ℕ → X → Prop)
    (paid : ℕ → Prop) (move : X → X → Prop) {x y : X} {t u : ℕ}
    (initial : ok t x) (finish : localStep^[u] x=y)
    (path : ∀ i, i<u → move (localStep^[i] x) (localStep^[i+1] x))
    (step : ∀ t a b, ok t a → move a b → next a=b ∧ paid t ∧ ok (t+1) b) :
    next^[u] x=y ∧ ok (t+u) y ∧ ∀ i, t ≤ i → i<t+u → paid i := by
  subst y
  induction u with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.add_zero]
    exact ⟨trivial,initial,fun i le lt => (not_lt.mpr le lt).elim⟩
  | succ u ih =>
    obtain ⟨run,hit,legal⟩ := ih fun i h => path i (Nat.lt_succ_of_lt h)
    obtain ⟨eq,here,more⟩ := step _ _ _ hit (path u (Nat.lt_succ_self u))
    refine ⟨?_,more,?_⟩
    · rw [Function.iterate_succ_apply',run]; exact eq
    intro i lo hi
    rcases (show i ≤ t+u by omega).eq_or_lt with same|lt
    · exact same.symm ▸ here
    exact legal i lo lt

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace.Mounted

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace.Mounted
noncomputable section
open C7R9Tap (base)
open Successor (C)
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (J)
open Published
open ScaleBounds (Bounded)
open Groups (Group)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000
set_option quotPrecheck false
open C7DeployedLayout (Fits)
open C7R9Network (HighRow)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2ExitCarrierBound (Legal)
open Relaxation

variable {d D a₀ : ℕ} {P : Plan d G3SetupTape.a} (Q : PulseSpace P)
    (size : Q.w=28) (space₀ : C G3SetupTape.a+2+(602+J D a₀) ≤ base d)
    (pc : Fin 16 ↪ Fin (FrontSpace.q D)) (other : Fin 185 → Option (Fin 7))
    {p n r₀ s₁ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₁) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
    {g s : ℕ} (stop : Fin G3SetupTape.a) (core : List (Group G3SetupTape.a g))
    (leaf : Group (base d) s)
    {m f : ℕ} (slot : Fin m ↪ Fin (base d))
    (arithmetic : List (Group m f)) (done initial : Fin m)
    (j : Idx P) {g₁ b : ℕ} (setup₀ : List (Group (base d) g₁))
    (body : List (Group (base d) b))
    (silent : Passive res ts) (high : HighRow M) (hk : BosBounds.GainBudget eps K)
    (low : P.Z+P.extra ≤ C G3SetupTape.a+31) (edge : Q.E=FrontSpace.E (C G3SetupTape.a) D a₀)
    {σ r t : ℕ} {acc : ℝ} {stack : List (Fin 4)} {x y : Vec (base d)}
local notation "start₁" => Physical.placed space₀ (pc 0) P other
local notation "sel₁" => site space₀
local notation "mounted₁" => (start₁).rows ((sel₁).rows body)
local notation "bus₁" => Layout.finalBank space₀
local notation "front₁" => Q.frontRows₀ j setup₀ (Q.coefficientRows mounted₁ bus₁)
local notation "old₁" => Q.ordinary slot arithmetic done initial front₁ j
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)
local notation "ins" => Q.Installed size M stop core old₁ (Q.attachGate size p)
      (Q.firstGate p G₀ eps K) (Q.secondGate p G₀ eps K) (PrivatePC.finish R fit Q.cell) leaf
local notation "here" => Location R fit eps K he fs (fullRows ts fit M res) seed word
local notation "domain" => Legal R.base.base (frontRows ts fit M res)
    (G2WaitCommit.commit h₀ fit M res) eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word
local notation "st" => Q.Producing size j p σ n r acc stack

include silent high hk edge

/-- The selected instruction is consumed on this very feedback row. This
also transports the original setup frames, without looking at the coefficient
or the branch on the next row. -/
theorem execute (inst : ins) (reserve : 26 ≤ j.val)
    (state : st x) (words : Frames P p n σ x)
    (zero : x ((sel₁).done)=0) (gate : x ((sel₁).l 0)=1)
    (path : Protected ((sel₁).guard (Q.productionGuard size)) ((sel₁).rows body) x y)
    (box : Bounded 1 y)
    (hold : ∀ i : Fin (base d), i.val<P.Z+P.extra ∨ Q.E ≤ i.val → y i=x i)
    (at₀ : here t x) (before : pre t) :
    Groups.run M.next x=y ∧ domain 5 t ∧ here (t+1) y ∧ pre (t+1) ∧
      st y ∧ Frames P p n σ y := by
  have stop₀ : x Q.latch=0 := by
    rw [← Layout.last_cell Q space₀ edge]
    exact zero
  have moving := (start₁).from_one state (y:=y) (body:=(sel₁).rows body) gate
    ⟨fun i ok => path.prior i (.inl ok),path.out⟩
    (path.prior ((sel₁).l 0) (.inr (.inr (.inl rfl))))
  obtain ⟨eq,leg,loc,prev,st'⟩ := Q.produce size R fit eps K he fs ts M res seed word
    stop core leaf slot arithmetic done initial j setup₀ mounted₁ bus₁
    silent high hk inst reserve state stop₀ moving box hold at₀ before
  exact ⟨eq,leg,loc,prev,st',words.across (Q.same_production hold)⟩

include low

/-- Each private step of the output program takes exactly one physical
feedback pass. Only the strict prefixes are needed for the outer selectors. -/
theorem beat (inst : ins) (reserve : 26 ≤ j.val)
    (state : st x) (words : Frames P p n σ x)
    (step : (sel₁).Beat body x y) (at₀ : here t x) (before : pre t) :
    Groups.run M.next x=y ∧ domain 5 t ∧ here (t+1) y ∧ pre (t+1) ∧
      st y ∧ Frames P p n σ y := by
  have h : ∀ i, (sel₁).guard (Q.productionGuard size) i → (sel₁).Core i :=
    EndRoute.S.include_guard (guard_core Q size space₀ edge)
  exact execute Q size space₀ pc other R fit eps K he fs ts M res seed word stop core
    leaf slot arithmetic done initial j setup₀ body silent high hk edge inst reserve
    state words step.low step.carry ⟨fun i hi => step.go.prior i (h i hi),step.go.out⟩
    step.bounded (fun i hi => step.keep _ (external_safe Q space₀ edge low i hi)) at₀ before

/-- Lift a finite local path. The output contains the true feedback iterate,
its actual input history, and a half-open legality interval. -/
theorem follow (inst : ins) (reserve : 26 ≤ j.val)
    (state : st x) (words : Frames P p n σ x)
    {u : ℕ} (path : (sel₁).Path body x y u) (at₀ : here t x) (before : pre t) :
    (Groups.run M.next)^[u] x=y ∧ here (t+u) y ∧ pre (t+u) ∧ st y ∧
      Frames P p n σ y ∧ ∀ i, t ≤ i → i<t+u → domain 5 i := by
  let ok := fun v z => here v z ∧ pre v ∧ st z ∧ Frames P p n σ z
  have advance : ∀ v a b, ok v a → (sel₁).Beat body a b →
      Groups.run M.next a=b ∧ domain 5 v ∧ ok (v+1) b := by
    rintro v a b ⟨loc,prev,active,fields⟩ step
    exact beat Q size space₀ pc other R fit eps K he fs ts M res seed word stop core leaf
      slot arithmetic done initial j setup₀ body silent high hk low edge inst reserve
      active fields step loc prev
  have result := relay (Groups.run M.next) (Groups.run ((sel₁).rows body)) ok (domain 5)
      ((sel₁).Beat body) (t:=t) ⟨at₀,before,state,words⟩ path.finish path.each advance
  exact ⟨result.1,result.2.1.1,result.2.1.2.1,result.2.1.2.2.1,result.2.1.2.2.2,result.2.2⟩

/-- The transfer that follows the terminal instruction consumes its actual
coefficient and sign, preserves all eight numerical records, and clears the
private program. The transfer is billed once, at t+u. -/
theorem send (inst : ins) (reserve : 26 ≤ j.val)
    (state : st x) (words : Frames P p n σ x)
    {u : ℕ} (path : (sel₁).Path body x y u)
    {bs : List Bool} {neg : Bool} (flag : y (sel₁).done=1) (out : Install.Output bus₁ y bs neg)
    (at₀ : here t x) (before : pre t) :
    let z := Groups.run M.next y
    (Groups.run M.next)^[u+1] x=z ∧ here (t+u+1) z ∧ pre (t+u+1) ∧
      Q.ReadyRow z ∧ z (phase P 2)=1 ∧ z (phase P 6)=0 ∧
      Tapes j p σ n r acc stack z ∧ Frames P p n σ z ∧ RatioWords P p σ n bs neg acc z ∧
      (∀ i : Fin (base d), P.Z+P.extra ≤ i.val → z i=0) ∧
      ∀ i, t ≤ i → i<t+u+1 → domain 5 i := by
  intro z
  obtain ⟨motion,loc,prev,h,fields,legal⟩ :=
    follow Q size space₀ pc other R fit eps K he fs ts M res seed word stop core leaf
      slot arithmetic done initial j setup₀ body silent high hk low edge inst reserve
      state words path at₀ before
  have done₁ : y Q.latch=1 := by rw [← Layout.last_cell Q space₀ edge];exact flag
  obtain ⟨one,at₁,past,good,on₀,off,_,saved,ratio,cold⟩ :=
    Q.call_from_install size R fit eps K he fs ts M res seed word stop core leaf
      slot arithmetic done initial j setup₀ mounted₁ bus₁ silent high hk inst reserve
      h.available h.go done₁ h.off h.low h.idle h.tapes out loc prev
  have same := Q.same_call size R fit eps K ts M stop core leaf slot arithmetic done initial
    j setup₀ mounted₁ bus₁ inst h.available h.go done₁ h.off h.low h.idle
  refine ⟨?_,at₁,past,good,on₀,off,saved,fields.across same,ratio,cold,?_⟩
  · rw [Function.iterate_succ_apply',motion]
  intro i lo hi
  rcases (show i ≤ t+u by omega).eq_or_lt with rfl|lt
  · exact one
  exact legal i lo lt


/-- Bind the interpreter cut first. The packed table must actually reach that
cut with the indicated sign, the two stacks, the same word and the same physical
history. The rest of the coefficient run, including the first CALL, is internal. -/
theorem from_packed (inst : ins) (reserve : 26 ≤ j.val)
    {a₀' : Resident.Stage p eps K} {c : FactorLoop.Constants} {tape : Inlet.Tape}
    {marks raw bs : List Bool} {time pad : ℕ} {neg : Bool}
    (delivered : F3CoefficientRun.Delivered (Resident.fetch p eps K) a₀' (.rows (.ready c tape marks))
      marks time pad neg raw bs) :
    ∃ i sign bits count u, (F3CoefficientRun.step (F3CoefficientRun.link (Resident.fetch p eps K)))^[i]
      (.call (.pull a₀') false [] []) =
      .call (.pull (.rows (.ready c tape marks))) sign bits count ∧
      0 < u ∧ i+u < time+pad ∧
      ∀ {v : ℕ} {a : Vec (base d)} {cfg : C7R6StackTable.Config (FrontSpace.q D) 4 FrontSpace.k},
        PackedExit.call (FrontSpace.exit D) cfg marks bits count sign →
        Bus.Wide.project ((FrontSpace.regs D a₀).trans (FrontSpace.embed space₀)) a =
          C7R6StackTable.pack cfg 0 →
        a Q.latch=0 → (∀ h, a ((sel₁).tmp h)=0) → st a → Frames P p n σ a →
        here v a → pre v →
        ∃ y, let z := Groups.run M.next y
             (Groups.run M.next)^[u] a=y ∧ here (v+u) y ∧ pre (v+u) ∧
             st y ∧ Frames P p n σ y ∧ y Q.latch=1 ∧ Install.Output bus₁ y bs neg ∧
             (Groups.run M.next)^[u+1] a=z ∧ here (v+u+1) z ∧ pre (v+u+1) ∧
             Q.ReadyRow z ∧ z (phase P 2)=1 ∧ z (phase P 6)=0 ∧
             Tapes j p σ n r acc stack z ∧ Frames P p n σ z ∧ RatioWords P p σ n bs neg acc z ∧
             (∀ h : Fin (base d), P.Z+P.extra ≤ h.val → z h=0) ∧
             ∀ k, v ≤ k → k<v+u+1 → domain 5 k := by
  obtain ⟨i,sign,bits,count,u,pull,positive,cost,tail⟩ :=
    EndRoute.Physical.delivered space₀ (hu:=C7R9ReadyLayout.fixedSlot d 0)
      (Nat.zero_le _) body delivered
  refine ⟨i,sign,bits,count,u,pull,positive,cost,?_⟩
  intro v a cfg call read cold switches state words at₀ prev
  have quiet : a (Commit.flag space₀)=0 := by
    rw [← Layout.last_cell Q space₀ edge] at cold
    exact cold
  obtain ⟨y,path,on₀,_,result⟩ := tail (x:=a) call (congrFun read)
    state.available.ready.route.one state.available.ready.route.box quiet switches
  have exactBank : Install.Output bus₁ y bs neg := by
    rw [← actual_bank space₀]
    exact result
  obtain ⟨motion,hit,past,active,fields,_⟩ :=
    follow Q size space₀ pc other R fit eps K he fs ts M res seed word stop core leaf
      slot arithmetic done initial j setup₀ body silent high hk low edge inst reserve
      state words path at₀ prev
  refine ⟨y,motion,hit,past,active,fields,?_,exactBank,?_⟩
  · rw [← Layout.last_cell Q space₀ edge]; exact on₀
  exact send Q size space₀ pc other R fit eps K he fs ts M res seed word stop core leaf
    slot arithmetic done initial j setup₀ body silent high hk low edge inst reserve
    state words path on₀ exactBank at₀ prev

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace.Mounted

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace.Mounted
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot)
open FiniteCircuit F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open C7R6StackTable (Config regIndex data control values halted)
open Successor (C)
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (J reg regs tmp embed intervals)
open ScaleBounds (Bounded)
open Groups (Group)
set_option maxRecDepth 14000
set_option maxHeartbeats 1040000
set_option autoImplicit false
set_option quotPrecheck false

variable {N W H : ℕ} (e : Fin W ↪ Fin N) (groups : List (Group W H))
    (x : Vec N)

theorem restricted (i : ℕ) (j : Fin W) :
    Groups.run ((Bus.Wide.place e groups).take i) x (e j) =
      Groups.run (groups.take i) (Bus.Wide.project e x) j := by
  rw [Bus.Wide.place,extendGroups,← List.map_take]
  exact congrFun (extendGroups_reads e (Function.Embedding.refl _) (groups.take i) x) j

theorem untouched (i : ℕ) (l : Fin N) (h : ∀ j, e j ≠ l) :
    Groups.run ((Bus.Wide.place e groups).take i) x l = x l := by
  rw [Bus.Wide.place,extendGroups,← List.map_take]
  exact extendGroups_keeps _ _ _ _ _ h

theorem full (v : Vec W) (eq : Groups.run groups (Bus.Wide.project e x)=v)
    (box : Bounded 1 x) (small : Bounded 1 v) :
    let y := Groups.run (Bus.Wide.place e groups) x
    Bus.Wide.project e y=v ∧ Bounded 1 y ∧ ∀ l, (∀ j, e j ≠ l) → y l=x l := by
  intro y
  have read : Bus.Wide.project e y=v :=
    (extendGroups_reads e (Function.Embedding.refl _) groups x).trans eq
  have keep (l) (out : ∀ j, e j≠l) : y l=x l :=
    extendGroups_keeps e (Function.Embedding.refl _) groups x l out
  refine ⟨read,?_,keep⟩
  intro l
  by_cases h : ∃ j, e j=l
  · obtain ⟨j,rfl⟩ := h
    rw [← read] at small
    exact small j
  rw [keep l (not_exists.mp h)]
  exact box l

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace.Mounted

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace.Mounted
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot)
open C7R6StackTable (Config regIndex data control values halted)
open Successor (C)
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (J reg regs tmp embed intervals)
open ScaleBounds (Bounded)
open Groups (Group)
set_option maxRecDepth 14000
set_option maxHeartbeats 1040000
set_option autoImplicit false
set_option quotPrecheck false

variable {d a D a₀ : ℕ} {P : Plan d a} (Q : PulseSpace P)
  (size : Q.w=28) (space₀ : C a+2+(602+J D a₀) ≤ base d)
  (edge : Q.E=FrontSpace.E (C a) D a₀)

local notation "regs₀" => (regs D a₀).trans (embed space₀)
local notation "s₀" => site space₀
local notation "cfg₀" => C7R6StackTable.Config (FrontSpace.q D) 4 FrontSpace.k

theorem reg_span (j) (u : Fin 64) :
    C a+30 < (regs₀ j).val ∧ (regs₀ j).val < (embed space₀ (tmp D a₀ u)).val := by
  obtain ⟨z,rfl⟩ := (regIndex (FrontSpace.q D) 4 FrontSpace.k).surjective j
  obtain ⟨l,m,h,_⟩ := intervals space₀ ⟨0,by unfold FrontSpace.R;omega⟩ z u
  exact ⟨l.trans m,h⟩

include edge in
theorem guard_out (l : Fin (base d)) (h : Q.productionGuard size l) :
    ∀ j, regs₀ j ≠ l := by
  intro j eq
  obtain ⟨lo,hi⟩ := reg_span space₀ j 63
  rw [Layout.last_cell Q space₀ edge] at hi
  exact guard_private Q size lo hi (eq.symm ▸ h)

include edge in
theorem off_table (low : P.Z+P.extra ≤ C a+31)
    (l : Fin (base d)) (h : l.val < P.Z+P.extra ∨ Q.E ≤ l.val) :
    ∀ j, regs₀ j ≠ l := by
  intro j eq
  obtain ⟨lo,hi⟩ := reg_span space₀ j 63
  rw [Layout.last_cell Q space₀ edge] at hi
  have upper : (regs₀ j).val < Q.E-1 := hi
  have same := congrArg Fin.val eq
  omega

variable (T : FrontSpace.Host D)
    {v : Vec (base d)} {x₀ : C7R6StackTable.Config (FrontSpace.q D) 4 FrontSpace.k}

theorem private_read (packed : Bus.Wide.project ((FrontSpace.regs D a₀).trans (FrontSpace.embed space₀)) v = C7R6StackTable.pack x₀ 0) (j : ℕ)
    (hj : j < 3) (i : C7R6StackTable.Data (FrontSpace.q D) FrontSpace.k) :
    Groups.run ((program space₀ T).take j) v (reg space₀ (data i)) =
      v (reg space₀ (data i)) := by
  have read := restricted regs₀ (ParallelStore.bundle T) v j
    (regIndex (FrontSpace.q D) 4 FrontSpace.k (data i))
  rw [packed, ParallelStore.visible T x₀ j hj] at read
  have eq := congrFun packed (regIndex (FrontSpace.q D) 4 FrontSpace.k (data i))
  exact read.trans ((ParallelStore.visible T x₀ 0 (by decide) i).symm.trans eq.symm)

theorem prior_carrier (packed : Bus.Wide.project ((FrontSpace.regs D a₀).trans (FrontSpace.embed space₀)) v = C7R6StackTable.pack x₀ 0) (j : ℕ) :
    Groups.run ((program space₀ T).take j) v (reg space₀ C7R6StackTable.carrier) = 1 := by
  have read := restricted regs₀ (ParallelStore.bundle T) v j
    (regIndex (FrontSpace.q D) 4 FrontSpace.k C7R6StackTable.carrier)
  rw [packed] at read
  exact read.trans (ParallelStore.all_prefix T x₀ 0 (by simp) j).2

theorem fresh_bits (cold : ∀ i : Fin (base d), C a+30 < i.val →
      (∀ z, reg space₀ z ≠ i) → v i=0) :
    v (s₀).done = 0 ∧ ∀ h, v ((s₀).tmp h)=0 := by
  have clear (h : Fin 64) : v (embed space₀ (tmp D a₀ h))=0 := by
    obtain ⟨l,m,_⟩ := EndRoute.Physical.within space₀ 0 h
    refine cold _ (l.trans m) ?_
    intro z e
    exact (reg_span space₀ (regIndex _ _ _ z) h).2.ne (congrArg Fin.val e)
  exact ⟨clear 63,fun h => clear (EndRoute.Physical.phase h)⟩

theorem exit_test (packed : Bus.Wide.project ((FrontSpace.regs D a₀).trans (FrontSpace.embed space₀)) v = C7R6StackTable.pack x₀ 0)
    (inside : ∀ bit, x₀.pc ≠ (FrontSpace.exit D).tag bit) :
    v ((s₀).l 10)=0 ∧ v ((s₀).l 11)=0 := by
  have low (bit) : v (reg space₀ (data (control ((FrontSpace.exit D).tag bit))))=0 := by
    have val := congrFun packed (regIndex (FrontSpace.q D) 4 FrontSpace.k
      (data (control ((FrontSpace.exit D).tag bit))))
    simp only [C7R6StackTable.pack, FiniteCircuit.encode, Equiv.symm_apply_apply] at val
    refine val.trans ?_
    simp [values,C7R6StackTable.control,Machine.oneHot,(inside bit).symm]
  exact ⟨low false,low true⟩

include edge in
theorem protect_program (packed : Bus.Wide.project ((FrontSpace.regs D a₀).trans (FrontSpace.embed space₀)) v = C7R6StackTable.pack x₀ 0)
    (one : v ((s₀).l 0)=1) :
    Protected ((s₀).between (Q.productionGuard size))
      (program space₀ T) v (Groups.run (program space₀ T) v) := by
  refine ⟨?_,rfl⟩
  intro i member j hj
  have lt : j < 3 := hj.trans_eq (program_length space₀ T)
  have fixed (ext : ∀ k, regs₀ k ≠ i) : Groups.run ((program space₀ T).take j) v i=v i :=
    untouched regs₀ (ParallelStore.bundle T) v j i ext
  rcases member with ((outer|rfl|rfl|rfl|⟨k,rfl⟩)|rfl)|rfl
  · exact fixed (guard_out Q size space₀ edge _ outer)
  · exact fixed (guard_out Q size space₀ edge _ (Q.production_unit size))
  · exact (prior_carrier space₀ T packed j).trans one.symm
  · exact fixed (fun k eq => (reg_span space₀ k 63).2.ne (congrArg Fin.val eq))
  · exact fixed (fun n eq => (reg_span space₀ n (EndRoute.Physical.phase k)).2.ne
      (congrArg Fin.val eq))
  · exact private_read space₀ T packed _ lt (control ((FrontSpace.exit D).tag false))
  · exact private_read space₀ T packed _ lt (control ((FrontSpace.exit D).tag true))

include edge in
/-- A single stack instruction is executed exactly once. Its strict
prefixes cannot change either signed return label, the local carrier, the
caller flags, or the four final selectors. -/
theorem armed (low : P.Z+P.extra ≤ C a+31)
    (packed : Bus.Wide.project ((FrontSpace.regs D a₀).trans (FrontSpace.embed space₀)) v=C7R6StackTable.pack x₀ 0)
    (inside : ∀ bit, x₀.pc ≠ (FrontSpace.exit D).tag bit)
    (moving : ¬ halted T.control x₀)
    (bound : Bounded 1 v) (one : v (fixedSlot d 0)=1)
    (cold : v (s₀).done=0) (free : ∀ h, v ((s₀).tmp h)=0) :
    let next := Groups.run (program space₀ T) v
    Protected ((s₀).guard (Q.productionGuard size)) ((s₀).rows (program space₀ T)) v next ∧
    Bounded 1 next ∧
    (∀ i : Fin (base d), i.val < P.Z+P.extra ∨ Q.E ≤ i.val → next i=v i) ∧
    Bus.Wide.project ((FrontSpace.regs D a₀).trans (FrontSpace.embed space₀)) next=C7R6StackTable.pack (ParallelStore.next T x₀) 0 ∧
    next (s₀).done=0 ∧ ∀ h, next ((s₀).tmp h)=0 := by
  intro next
  have car : v ((s₀).l 0)=1 := prior_carrier space₀ T packed 0
  have start : (s₀).Live 0 v :=
    ⟨bound,one,car,cold,fun h => (free h).trans (if_neg (Nat.not_lt_zero _)).symm⟩
  have out : Groups.run (ParallelStore.bundle T) (Bus.Wide.project ((FrontSpace.regs D a₀).trans (FrontSpace.embed space₀)) v)=
      C7R6StackTable.pack (ParallelStore.next T x₀) 0 := by
    rw [packed,ParallelStore.bundle_run,(C7R6StackTable.haltValue_zero _ _).mpr moving]
  have small : Bounded 1 (C7R6StackTable.pack (ParallelStore.next T x₀) 0) :=
    (ParallelStore.all_prefix T (ParallelStore.next T x₀) 0 (by simp) 0).1
  obtain ⟨read,box,keep⟩ := full regs₀ (ParallelStore.bundle T) v _ out bound small
  obtain ⟨l,r⟩ := exit_test space₀ packed inside
  have path := EndRoute.S.ordinary start l r (protect_program Q size space₀ edge T packed car)
  refine ⟨path,box,fun i h => keep i (off_table Q space₀ edge low i h),read,?_,?_⟩
  · exact (keep _ fun k eq => (reg_span space₀ k 63).2.ne (congrArg Fin.val eq)).trans cold
  exact fun h => (keep _ fun k eq =>
    (reg_span space₀ k (EndRoute.Physical.phase h)).2.ne (congrArg Fin.val eq)).trans (free h)

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace.Mounted

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace.Mounted
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option quotPrecheck false

/-- Lift a finite walk by maintaining the guard and the current configuration.
One stack instruction costs one feedback pass. Internal groups never change
the count of passes. -/
theorem march {X Y : Type} (next : X → X) (trace : ℕ → Y)
    (invariant : ℕ → X → Y → Prop) (legal : ℕ → Prop)
    {t len : ℕ} {v : X}
    (start : invariant t v (trace 0))
    (step : ∀ i, i<len → ∀ x, invariant (t+i) x (trace i) →
      legal (t+i) ∧ invariant (t+i+1) (next x) (trace (i+1))) :
    (∀ i, i ≤ len → invariant (t+i) (next^[i] v) (trace i)) ∧
      ∀ i, t ≤ i → i<t+len → legal i := by
  have data (i : ℕ) (hi : i ≤ len) : invariant (t+i) (next^[i] v) (trace i) := by
    induction i with
    | zero => exact start
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (step i hi _ (ih (Nat.le_of_succ_le hi))).2
  refine ⟨data,?_⟩
  intro i lo hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  have lt : j < len := Nat.lt_of_add_lt_add_left hi
  exact (step j lt _ (data j lt.le)).1
end
end Coconut.F4UniformMomentRun.Caller.PulseSpace.Mounted

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace.Mounted
noncomputable section
/-- The published bus and the embedded instruction bus use the same order
of the three embeddings. -/
private theorem wire_assoc {α β γ δ : Type} (e : α ↪ β) (f : β ↪ γ) (g : γ ↪ δ) :
    e.trans (f.trans g)=(e.trans f).trans g := by
  apply Function.Embedding.ext
  intro i
  rfl

private theorem on_bus {q k d : ℕ} (e : Fin (C7R6StackTable.width q 4 k) ↪ Fin d)
    (x : Vec d) (y : C7R6StackTable.Config q 4 k)
    (h : x ∘ e=C7R6StackTable.pack y 0) :
    Bus.Wide.project e x=C7R6StackTable.pack y 0 := h

open C7R9Tap (base)
open Successor (C)
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (J)
open Published
open ScaleBounds (Bounded)
open Groups (Group)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000
set_option quotPrecheck false
open C7DeployedLayout (Fits)
open C7R9Network (HighRow)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2ExitCarrierBound (Legal)
open Relaxation

variable {d D a₀ : ℕ} {P : Plan d G3SetupTape.a} (Q : PulseSpace P)
    (size : Q.w=28) (space₀ : C G3SetupTape.a+2+(602+J D a₀) ≤ base d)
    (pc : Fin 16 ↪ Fin (FrontSpace.q D))
    {p n r₀ s₁ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₁) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
    {g s : ℕ} (stop : Fin G3SetupTape.a) (core : List (Group G3SetupTape.a g))
    (leaf : Group (base d) s)
    {m f : ℕ} (slot : Fin m ↪ Fin (base d))
    (arithmetic : List (Group m f)) (done initial : Fin m)
    (j : Idx P) {g₁ : ℕ} (setup₀ : List (Group (base d) g₁))
    (T : FrontSpace.Host D)
    (silent : Passive res ts) (high : HighRow M) (hk : BosBounds.GainBudget eps K)
    (low : P.Z+P.extra ≤ C G3SetupTape.a+31) (edge : Q.E=FrontSpace.E (C G3SetupTape.a) D a₀)
    {σ r t : ℕ} {acc : ℝ} {stack : List (Fin 4)} {x y : Vec (base d)}
local notation "start₁" => Physical.placed space₀ (pc 0) P Physical.other
local notation "sel₁" => site space₀
local notation "mounted₁" => (start₁).rows ((sel₁).rows (program space₀ T))
local notation "bus₁" => Layout.finalBank space₀
local notation "front₁" => Q.frontRows₀ j setup₀ (Q.coefficientRows mounted₁ bus₁)
local notation "old₁" => Q.ordinary slot arithmetic done initial front₁ j
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)
local notation "ins" => Q.Installed size M stop core old₁ (Q.attachGate size p)
      (Q.firstGate p G₀ eps K) (Q.secondGate p G₀ eps K) (PrivatePC.finish R fit Q.cell) leaf
local notation "here" => Location R fit eps K he fs (fullRows ts fit M res) seed word
local notation "domain" => Legal R.base.base (frontRows ts fit M res)
    (G2WaitCommit.commit h₀ fit M res) eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word
local notation "st" => Q.Producing size j p σ n r acc stack

local notation "regs₁" => (FrontSpace.regs D a₀).trans (FrontSpace.embed space₀)
local notation "cfg₁" => C7R6StackTable.Config (FrontSpace.q D) 4 FrontSpace.k
local notation "table₁" => program space₀ T
include silent high hk low edge



/-- The same front table implements every instruction up to the first signed
return. No condition on later control states is imposed. -/
theorem along (inst : ins) (reserve : 26 ≤ j.val)
    (state : st x) (words : Frames P p n σ x)
    (at₀ : here t x) (before : pre t) {len : ℕ} {trace : ℕ → cfg₁}
    (walk : ParallelStore.Walk T trace len)
    (early : ∀ i, i<len → ∀ sign, (trace i).pc ≠ (FrontSpace.exit D).tag sign)
    (input : Bus.Wide.project regs₁ x=C7R6StackTable.pack (trace 0) 0)
    (cold : x (sel₁).done=0) (free : ∀ h, x ((sel₁).tmp h)=0) :
    (∀ i, i ≤ len → let y := (Groups.run M.next)^[i] x
      here (t+i) y ∧ pre (t+i) ∧ st y ∧ Frames P p n σ y ∧
      Bus.Wide.project regs₁ y=C7R6StackTable.pack (trace i) 0 ∧
      y (sel₁).done=0 ∧ ∀ h, y ((sel₁).tmp h)=0) ∧
    ∀ i, t ≤ i → i<t+len → domain 5 i := by
  let ok := fun q v (cfg : cfg₁) => here q v ∧ pre q ∧ st v ∧ Frames P p n σ v ∧
      Bus.Wide.project regs₁ v=C7R6StackTable.pack cfg 0 ∧
      v (sel₁).done=0 ∧ ∀ h, v ((sel₁).tmp h)=0
  refine march (Groups.run M.next) trace ok (domain 5) (v:=x) (t:=t) (len:=len)
    ⟨at₀,before,state,words,input,cold,free⟩ ?_
  rintro i hi v ⟨loc,past,active,fields,read,zero,off⟩
  obtain ⟨next,moving⟩ := walk i hi
  obtain ⟨path,box,hold,out,q,tags⟩ :=
    armed Q size space₀ edge T low read (early i hi) moving
      active.available.ready.route.box active.available.ready.route.one zero off
  obtain ⟨eq,legal,now,prior,more,tapes⟩ :=
    execute Q size space₀ pc Physical.other R fit eps K he fs ts M res seed word stop core
      leaf slot arithmetic done initial j setup₀ table₁ silent high hk edge inst reserve active fields
      zero (prior_carrier space₀ T read 0) path box hold loc past
  rw [eq,← next]
  exact ⟨legal,now,prior,more,tapes,out,q,tags⟩

/-- At the first and every subsequent round, read the actual tally, length,
and five budget words from the calling frame. The load and the instruction
walk share the same register embedding and the same installed program. -/
theorem load_walk (inst : ins) (reserve : 26 ≤ j.val)
    (state : st x) (words : Frames P p n σ x)
    (empty : ∀ i : Fin (base d), P.Z+P.extra ≤ i.val → x i=0)
    (at₀ : here t x) (before : pre t) {len : ℕ} {trace : ℕ → cfg₁}
    (start : trace 0=(start₁).start (Published.bank p n σ) r)
    (walk : ParallelStore.Walk T trace len)
    (early : ∀ i, i<len → ∀ sign, (trace i).pc ≠ (FrontSpace.exit D).tag sign) :
    (∀ i, i ≤ len → let y := (Groups.run M.next)^[1+i] x
      here (t+1+i) y ∧ pre (t+1+i) ∧ st y ∧ Frames P p n σ y ∧
      Bus.Wide.project regs₁ y=C7R6StackTable.pack (trace i) 0 ∧
      y Q.latch=0 ∧ ∀ h, y ((sel₁).tmp h)=0) ∧
    ∀ i, t ≤ i → i<t+1+len → domain 5 i := by
  let v := Groups.eval (start₁).load x
  obtain ⟨step,good,loc,prior,st₁,fields,packed,_,_,_,cold⟩ :=
    Physical.load_step space₀ pc Q size R fit eps K he fs ts M res seed word stop core
      leaf slot arithmetic done initial j setup₀ ((sel₁).rows table₁) bus₁
      silent high hk inst reserve low edge state words empty at₀ before
  have input : Bus.Wide.project regs₁ v=C7R6StackTable.pack (trace 0) 0 := by
    rw [start]
    exact on_bus (start₁).bus v _ packed
  have assoc : (start₁).dst=FrontSpace.reg space₀ := wire_assoc
    (C7R6StackTable.regIndex (FrontSpace.q D) 4 FrontSpace.k).toEmbedding
    (FrontSpace.regs D a₀) (FrontSpace.embed space₀)
  rw [assoc] at cold
  obtain ⟨zero,off⟩ := fresh_bits space₀ (v:=v)
    (fun i high outside => cold i (by omega) outside)
  obtain ⟨hit,used⟩ := along Q size space₀ pc R fit eps K he fs ts M res seed word stop core
    leaf slot arithmetic done initial j setup₀ T silent high hk low edge inst reserve
    st₁ fields loc prior walk early input zero off
  refine ⟨?_,?_⟩
  · intro i le
    obtain ⟨a,b,c,d',e,f',g⟩ := hit i le
    have eq : (Groups.run M.next)^[1+i] x=(Groups.run M.next)^[i] v := by
      rw [Nat.add_comm 1,Function.iterate_succ_apply,step]
    rw [eq]
    refine ⟨a,b,c,d',e,?_,g⟩
    rw [← Layout.last_cell Q space₀ edge]
    exact f'
  intro i lo hi
  rcases lo.eq_or_lt with rfl|lt
  · exact good
  exact used i lt hi

open C7DeployedLayout (run)
open G5SharpLoadTime
open E3RequestWord (gridBits)
open DecodePrecisionSchedule (queryBits)
open Relaxation.StackStart
open Successor (physical)

/-- The reset is reached before any position hypothesis is made. The caller
provides a walk of the installed *digital* table up to its actual first signed
return, The walk supplies no hidden rows or physical clock.
The resulting RESET, its saved shadow, the eight frames and both work tapes
refer to one and the same word. -/
theorem to_reset (inst : ins) (reserve : 26 ≤ j.val)
    (count : R.base.base.shadowCount=96) (hr : r<n)
    (state : st x) (words : Frames P p n σ x)
    (empty : ∀ i : Fin (base d), P.Z+P.extra ≤ i.val → x i=0)
    (at₀ : here t x) (before : pre t) {cut : ℕ}
    (past : ∀ i, cut ≤ i → i<t → domain 5 i)
    {a₀' : Resident.Stage p eps K} {c : FactorLoop.Constants} {tape : Inlet.Tape}
    {marks raw bs : List Bool} {time pad : ℕ} {neg : Bool}
    (delivered : F3CoefficientRun.Delivered (Resident.fetch p eps K) a₀' (.rows (.ready c tape marks))
      marks time pad neg raw bs) :
    ∃ i sign bits len₀ u, (F3CoefficientRun.step (F3CoefficientRun.link (Resident.fetch p eps K)))^[i]
      (.call (.pull a₀') false [] []) =
      .call (.pull (.rows (.ready c tape marks))) sign bits len₀ ∧
      0 < u ∧ i+u < time+pad ∧
      ∀ {len : ℕ} {trace : ℕ → cfg₁},
        trace 0=(start₁).start (Published.bank p n σ) r →
        ParallelStore.Walk T trace len →
        (∀ k, k<len → ∀ b, (trace k).pc ≠ (FrontSpace.exit D).tag b) →
        PackedExit.call (FrontSpace.exit D) (trace len) marks bits len₀ sign →
        let jCut := t+1+len
        let wait := waitCount p n
        ∃ (b k : ℕ) (v : Vec p) (call : Vec (base d)),
          let z := jCut+u+1+2+b+1+k+1
          b ≤ 12*(r+gridBits n+queryBits p n+1)^2 ∧
          k+2 ≤ rootTerms p n*(rootBits p n+1)*(20*(n+2)) ∧
          (Groups.run M.next)^[1+len+(u+1)] x=call ∧
          here (jCut+u+1) call ∧ Q.ReadyRow call ∧ call (phase P 2)=1 ∧
          Frames P p n σ call ∧ Tapes j p σ n r acc stack call ∧
          RatioWords P p σ n bs neg acc call ∧
          ReadyNetwork.Prepared R wait v ∧ StoredMagnitude R v G₀ wait eps K n r ∧
          (∀ a, ReadySlots.Shadow R a →
            v a=physical fit (Groups.eval (save P) (Groups.eval (issue P) call)) a) ∧
          (∃ h : ℝ, 0<h ∧
            (run R.base.base (fullRows ts fit M res) eps K he fs seed word z).hidden=
              h • pair (ReadyReset.reset R v)) ∧
          pre z ∧ ∀ a, cut ≤ a → a < z → domain 5 a := by
  obtain ⟨i,sign,bits,len₀,u,atCut,positive,fee,tail⟩ :=
    from_packed Q size space₀ pc Physical.other R fit eps K he fs ts M res seed word stop core
      leaf slot arithmetic done initial j setup₀ table₁ silent high hk low edge inst reserve
      (σ:=σ) (r:=r) (acc:=acc) (stack:=stack) delivered
  refine ⟨i,sign,bits,len₀,u,atCut,positive,fee,?_⟩
  intro len trace start walk early last jCut wait
  obtain ⟨reach,charged⟩ := load_walk Q size space₀ pc R fit eps K he fs ts M res seed word
    stop core leaf slot arithmetic done initial j setup₀ T silent high hk low edge
    inst reserve state words empty at₀ before start walk early
  obtain ⟨hit,prev,live,saved,incoming,zero,off⟩ := reach len le_rfl
  obtain ⟨y,_,land,pr,s,_,high₀,out,actual,_,_,_,_,_,_,fields,_,_,legal⟩ :=
    tail last incoming zero off live saved hit prev
  have interval : ∀ l, cut ≤ l → l < jCut+u → domain 5 l := by
    intro l h lt
    by_cases a : l<t
    · exact past l h a
    by_cases b : l<jCut
    · exact charged l (not_lt.mp a) b
    exact legal l (not_lt.mp b) (Nat.lt_succ_of_lt lt)
  obtain ⟨b,k,v,one,two,tapes,ratio,ready,on₁,new,prepared,mag,hold,reset,prior,each⟩ :=
    Q.reset_from_install size R fit eps K he fs ts M res seed word stop core leaf
      slot arithmetic done initial j setup₀ mounted₁ bus₁ silent high hk inst reserve count hr
      s.available s.go high₀ s.off s.low s.idle s.tapes out land pr interval
  refine ⟨b,k,v,Groups.run M.next y,one,two,?_,new,ready,on₁,fields,tapes,ratio,
    prepared,mag,hold,reset,prior,each⟩
  rw [Nat.add_comm (1+len) (u+1),Function.iterate_add_apply]
  exact actual

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace.Mounted

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace.Mounted
noncomputable section
open C7DeployedLayout (Fits run)
open C7R9Tap (base)
open C7R6StackTable (Program)
open C7R7BinaryPublish (nativeBody radius rawWidth)
open C7R7Loader (publicationCoefficient)
open C7R7ThresholdNative (entry inputPort outputPort)
open G2WaitCommit
open G2DeployedParameters (groups)
open G2ExitCarrierBound (Legal)
open G5SharpLoadTime (waitCount rootTerms rootBits)
open DecodePrecisionSchedule (queryBits)
open E3RequestWord (gridBits)
open Groups (Group)
open Successor (C)
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (J)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000
set_option quotPrecheck false

variable {q k₀ : ℕ} (prog : Program q 2 k₀) (st : Fin q) (pin pout : Fin k₀)
local notation "body₀" => nativeBody prog st pin pout
local notation "ops₀" => C7R8Retire.rows body₀ radius
local notation "bus₀" => C7R6Recirculate.ports body₀

/-- Fix the entire engine, including the actual digital table, before the word.
The caller gets the preparation counts before proving the position bound.
The equality includes the feed-forward width so that transporting a program
also transports its publication, its earlier rows and its true call state.
The returned values are evaluated on the history used to publish this word. -/
def Returns : Prop :=
  ∀ (m D a₀ : ℕ) (P : Plan (rawWidth q k₀ m+4) G3SetupTape.a) (Q : PulseSpace P)
    (size : Q.w=28)
    (space₀ : C G3SetupTape.a+2+(602+J D a₀) ≤ base (rawWidth q k₀ m+4))
    (pc : Fin 16 ↪ Fin (FrontSpace.q D))
    {p h₀ k s h f g : ℕ} (R : ReadySlots.Layout p) (fit : Fits (rawWidth q k₀ m+4) R.base.base)
    (ts : List (Group p h₀)) (res : Room (rawWidth q k₀ m+4) k R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (hf : fs.length=6)
    (leaf : Group (base (rawWidth q k₀ m+4)) s)
    (slot : Fin h ↪ Fin (base (rawWidth q k₀ m+4))) (arithmetic : List (Group h f))
    (done initial : Fin h) (j : Idx P)
    (setup₀ : List (Group (base (rawWidth q k₀ m+4)) g)) (T : FrontSpace.Host D),
    let d := rawWidth q k₀ m+4
    let xs := front Q space₀ pc Published.Physical.other j setup₀ T
    let old := Q.ordinary slot arithmetic done initial xs j
    let G := fullDepth bus₀ ops₀ m ts old
    ∀ {width : ℕ} (next : List (Group (base d) width)),
    (⟨_,next⟩ : Σ a, List (Group (base d) a)) = ⟨_,Q.engine size R fit G eps K old leaf⟩ →
    let M := C7R9Handoff.program bus₀ ops₀ m next
    let rows := fullRows ts fit M res
    let load := Published.Physical.placed space₀ (pc 0) P Published.Physical.other
    Passive res ts → BosBounds.GainBudget eps K →
    P.Z+P.extra ≤ C G3SetupTape.a+31 → Q.E=FrontSpace.E (C G3SetupTape.a) D a₀ →
    26 ≤ j.val → R.base.base.shadowCount=96 →
    Accounting (m:=m) R ts res bus₀ ops₀ next fit fs publicationCoefficient →
    ∀ {n σ r τ t : ℕ} (word : Fin n → Bool) {b c : Bool} {v z : List Bool},
      Publication (m:=m) ts res bus₀ ops₀ next fit eps K he fs 0 0 word hf
        publicationCoefficient τ b c v z →
      τ+2 ≤ t → r<n →
      ∀ (acc : ℝ) (stack : List (Fin 4)) (x : Vec (base d)),
        Q.Producing size j p σ n r acc stack x → Frames P p n σ x →
        (∀ a : Fin (base d), P.Z+P.extra ≤ a.val → x a=0) →
        Location R fit eps K he fs rows 0 word t x →
        Before ts res fit M eps K he fs 0 word t →
        (∀ a, τ+2 ≤ a → a<t →
          Legal R.base.base (frontRows ts fit M res) (G2WaitCommit.commit h₀ fit M res)
            eps K he fs 0 word 5 a) →
        ∀ {a : Resident.Stage p eps K} {coeff : FactorLoop.Constants} {tape : Inlet.Tape}
          {marks raw bs : List Bool} {time pad : ℕ} {neg : Bool},
          F3CoefficientRun.Delivered (Resident.fetch p eps K) a (.rows (.ready coeff tape marks))
            marks time pad neg raw bs →
          ∃ i sign bits len₀ u,
            (F3CoefficientRun.step (F3CoefficientRun.link (Resident.fetch p eps K)))^[i]
              (.call (.pull a) false [] []) =
                .call (.pull (.rows (.ready coeff tape marks))) sign bits len₀ ∧
            0 < u ∧ i+u < time+pad ∧
            ∀ {len : ℕ} {trace : ℕ → C7R6StackTable.Config (FrontSpace.q D) 4 FrontSpace.k},
              trace 0=load.start (Published.bank p n σ) r →
              ParallelStore.Walk T trace len →
              (∀ k, k<len → ∀ s, (trace k).pc ≠ (FrontSpace.exit D).tag s) →
              PackedExit.call (FrontSpace.exit D) (trace len) marks bits len₀ sign →
              let jCut := t+1+len
              let wait := waitCount p n
              ∃ (b k : ℕ) (buf : Vec p) (call : Vec (base d)),
                let reset := jCut+u+1+2+b+1+k+1
                b ≤ 12*(r+gridBits n+queryBits p n+1)^2 ∧
                k+2 ≤ rootTerms p n*(rootBits p n+1)*(20*(n+2)) ∧
                (Groups.run M.next)^[1+len+(u+1)] x=call ∧
                Location R fit eps K he fs rows 0 word (jCut+u+1) call ∧
                Before ts res fit M eps K he fs 0 word reset ∧
                Frames P p n σ call ∧ Tapes j p σ n r acc stack call ∧
                RatioWords P p σ n bs neg acc call ∧
                (n+2+(reset+(wait+1)) ≤ Bus.horizon σ n →
                  Caller.Delivered P R fit eps K he fs ts M res 0 word
                    (τ+2) reset wait r σ buf call 3 stack)

theorem returns_of (prior : RecoveryPrefix prog st pin pout) :
    Returns prog st pin pout := by
  intro m D a₀ P Q size space₀ pc p h₀ k s h f g R fit ts res eps K he fs hf
    leaf slot arithmetic done initial j setup₀ T d xs old G width code shape
  let next := Q.engine size R fit G eps K old leaf
  change (⟨_,code⟩ : Σ a, List (Group (base d) a)) = ⟨_,next⟩ at shape
  obtain ⟨dim,eq⟩ := Sigma.mk.inj shape
  subst width
  have same := eq_of_heq eq
  subst code
  intro M rows load silent hk low edge reserve count budget n σ r τ t word b c v z pub le hr
    acc stack x state words empty at₀ before past a coeff tape marks raw bs time pad neg delivered
  have high : C7R9Network.HighRow M := C7R9Handoff.high bus₀ ops₀ m next
  obtain ⟨_,inst⟩ := mounted bus₀ ops₀ m Q size R fit eps K ts old leaf
  obtain ⟨i,sign,bits,len₀,u,source,positive,price,follow₀⟩ :=
    to_reset Q size space₀ pc R fit eps K he fs ts M res 0 word
      G3SetupTape.stopPort G3SetupTape.rows leaf slot arithmetic done initial j setup₀ T
      silent high hk low edge inst reserve count hr state words empty at₀ before past delivered
  refine ⟨i,sign,bits,len₀,u,source,positive,price,?_⟩
  intro len trace start walk first last jCut wait
  obtain ⟨w,k',buf,call,fee,rate,orbit,loc,ready,_,fields,cargo,ratio,prepared,mag,
    held,⟨scale,pos,row⟩,prev,late⟩ := follow₀ start walk first last
  refine ⟨w,k',buf,call,fee,rate,orbit,loc,prev,fields,cargo,ratio,?_⟩
  intro position
  let reset := jCut+u+1+2+w+1+k'+1
  have early := (prior m _ next fit ts res silent eps K he hk.1 fs hf
    0 0 n word τ b c v z pub).2
  have ev := publication_magnitude (m:=m) R ts res bus₀ ops₀ next fit eps K he fs 0 word
    hk silent pub budget (show τ+2 ≤ reset by unfold reset jCut; omega)
    early late prepared pos row hr mag
  let other := G5DeployedSetup.fullTable (Successor.capacity (space P))
    G3SetupTape.stopPort G3SetupTape.rows
    (Successor.table (space P) (Q.later size R fit G eps K old leaf))
  have route_eq (y : Vec (base d)) : Groups.run M.next y = Groups.run (route P 3 other) y := by
    simp only [M,C7R9Handoff.program,next,engine,other]
  exact certified_return P R fit eps K he fs ts M res 0 word hk hr position buf prepared
    pos row ev call ready.route.one ready.route.box 3 stack cargo.stack_eq silent high other route_eq held

theorem to_return : Returns C7R6ThresholdProgram.program entry inputPort outputPort :=
  returns_of C7R6ThresholdProgram.program entry inputPort outputPort through_release

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace.Mounted
