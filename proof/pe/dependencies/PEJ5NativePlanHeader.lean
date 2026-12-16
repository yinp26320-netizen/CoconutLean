import PEJ4NativeRoot

/-! Fixed layer plans on the actual scheduler and scale tapes.
The arithmetic reads the zero-based row and the shifted denominator of
the first budget. No row-dependent values are part of the instruction table. -/

namespace CoconutDecember.PEJ5NativePlanHeader
open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot PEJ4NativeRoot PEJ4NativeRoot.Work
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)

inductive E
  | lit (w : Word)
  | idx
  | den
  | plus (a b : E)
  | times (a b : E)

def E.eval (i d : Word) : E → Word
  | .lit w => w
  | .idx => i
  | .den => d
  | .plus a b => PEJ3BitAdd.add (a.eval i d) (b.eval i d)
  | .times a b => PEJ3BitMultiply.mul (a.eval i d) (b.eval i d)

structure RatE where
  num : E
  den : E

def RatE.word (e : RatE) (i d : Word) : RationalWord :=
  ⟨(false,e.num.eval i d),e.den.eval i d⟩

end CoconutDecember.PEJ5NativePlanHeader

namespace CoconutDecember.PEJ5NativePlanHeader

open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot PEJ4NativeRoot PEJ4NativeRoot.Work
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)

def RatE.guard (e : RatE) (i d : Word) : ℕ :=
  (RationalRoot.count (e.num.eval i d) (e.den.eval i d)).markers.length

def guardMax (i d : Word) (g : ℕ) : List RatE → ℕ
  | [] => g
  | a :: xs => max (guardMax i d g xs) (a.guard i d)

structure Blueprint (n : ℕ) where
  initial : ℕ
  guards : List RatE
  tau : RatE
  V : Fin n → RatE

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}

def first (cfg : Recognizer net) (j : Fin D) : Option (Fin D) :=
  match cfg.encoding with
  | .none => some ⟨0,Nat.zero_lt_of_lt j.isLt⟩
  | .geometric _ => none

def seed (cfg : Recognizer net) (j : Fin D) (q : ℕ) : RationalWord :=
  let f := Schedule145.Plan.divisors cfg (first cfg j)
  ScaleReady.budget q f.1 f.2

end CoconutDecember.PEJ5NativePlanHeader

namespace CoconutDecember.PEJ5NativePlanHeader

open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot PEJ4NativeRoot PEJ4NativeRoot.Work
open Function (update)

/-- Bounds count the actual digits of the word, including high padding. -/
def E.sizeBound : E → ℕ
  | .lit w => w.length
  | .idx | .den => 1
  | .plus a b => a.sizeBound + b.sizeBound + 1
  | .times a b => a.sizeBound + a.sizeBound + b.sizeBound + b.sizeBound

theorem E.eval_length (e : E) (i d : Word) :
    (e.eval i d).length ≤ e.sizeBound * (i.length+d.length+1) := by
  induction e with
  | lit w =>
    change w.length ≤ w.length * (i.length+d.length+1)
    exact Nat.le_mul_of_pos_right _ (by omega)
  | idx =>
    change i.length ≤ 1 * (i.length+d.length+1)
    omega
  | den =>
    change d.length ≤ 1 * (i.length+d.length+1)
    omega
  | plus a b ha hb =>
    refine (PEJ3BitAdd.add_length_le (a.eval i d) (b.eval i d)).trans ?_
    rw [E.sizeBound,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega
  | times a b ha hb =>
    refine (PEJ3BitMultiply.mul_length_le (a.eval i d) (b.eval i d)).trans ?_
    rw [E.sizeBound,Nat.add_mul,Nat.add_mul,Nat.add_mul]
    omega

/-- Both subtrees use the same tail of the pool. A parent keeps its two
operand slots separate from that tail and clears both before returning. -/
def E.space : E → ℕ
  | .lit _ | .idx | .den => 0
  | .plus a b | .times a b => max a.space b.space + 2

def E.cost : E → ℕ
  | .lit w => w.length + 3
  | .idx | .den => 21
  | .plus a b | .times a b => a.cost + b.cost + 150*(a.sizeBound+b.sizeBound+1)^2

namespace E

variable {R : Type} {n k : ℕ}

private abbrev Build (R : Type) (n : ℕ) := R → R → R → (Fin n ↪ R) → Code R

private def subPool (pool : Fin (k+2) ↪ R) (h : n ≤ k) : Fin n ↪ R where
  toFun j := pool ⟨j.val+2,by omega⟩
  inj' := by
    intro j l eq
    have a := congrArg Fin.val (pool.injective eq)
    apply Fin.ext
    dsimp only at a
    omega

private theorem subPool_ne (pool : Fin (k+2) ↪ R) (h : n ≤ k)
    (j : Fin n) (u : Fin (k+2)) (hu : u.val < 2) : subPool pool h j ≠ pool u := by
  intro eq
  have e : (⟨j.val+2,by omega⟩ : Fin (k+2)) = u := pool.injective eq
  have a := congrArg Fin.val e
  dsimp only at a
  omega

private def pairCode (op : R → R → R → Code R) (a : Build R n) (b : Build R k) :
    Build R (max n k + 2) := fun idx den out pool =>
  let l := pool ⟨0,by omega⟩
  let r := pool ⟨1,by omega⟩
  .seq (.seq (a idx den l (subPool pool (le_max_left n k)))
             (b idx den r (subPool pool (le_max_right n k))))
    (.seq (op l r out) (.seq (Work.clear l) (Work.clear r)))

def compile {R : Type} [DecidableEq R] : (e : E) → Build R e.space
  | .lit w => fun _ _ out _ => Active.literal (arg out) (pos w)
  | .idx => fun idx _ out _ => Work.copy idx out
  | .den => fun _ den out _ => Work.copy den out
  | .plus a b => pairCode Work.sum (compile a) (compile b)
  | .times a b => pairCode Work.product (compile a) (compile b)

private theorem busy_ne {m : Mem R} {a b : R} {w : Word}
    (ha : m a = pos w) (hb : m b = []) : a ≠ b := by
  intro eq
  have e : pos w = [] := ha.symm.trans ((congrArg m eq).trans hb)
  have h := congrArg List.length e
  rw [pos_len,List.length_nil] at h
  omega

variable [DecidableEq R]

private def Correct (idx den : R) (i d x : Word) (C : ℕ) (a : Build R n) : Prop :=
  ∀ (out : R) (pool : Fin n ↪ R) (m : Mem R),
    m idx = pos i → m den = pos d → m out = [] →
    (∀ j, m (pool j) = []) → (∀ j, pool j ≠ out) →
    Run (a idx den out pool) m (update m out (pos x)) (C*(i.length+d.length+1)^2)

private theorem copy_cost {x i d : Word} (h : x.length ≤ i.length+d.length) :
    9*x.length+12 ≤ 21*(i.length+d.length+1)^2 := by
  have : i.length+d.length+1 ≤ (i.length+d.length+1)^2 := Nat.le_self_pow (by decide) _
  omega

private theorem pair_cost {X Y A B N : ℕ} (hx : X ≤ A*N) (hy : Y ≤ B*N) (hn : 0 < N) :
    100*(X+Y+1)^2+20 + (2*(X+2)+1 + (2*(Y+2)+1)) ≤ 150*(A+B+1)^2*N^2 := by
  have h : X+Y+1 ≤ (A+B+1)*N := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega
  have sq := Nat.pow_le_pow_left h 2
  have low : X+Y+1 ≤ (X+Y+1)^2 := Nat.le_self_pow (by decide) _
  rw [Nat.mul_assoc,← Nat.mul_pow]
  omega

set_option maxHeartbeats 800000 in
private theorem pair_correct (op : R → R → R → Code R) (idx den : R) (i d x y z : Word)
    (a : Build R n) (b : Build R k) (A B C D : ℕ)
    (hx : x.length ≤ A*(i.length+d.length+1)) (hy : y.length ≤ B*(i.length+d.length+1))
    (ha : Correct idx den i d x C a) (hb : Correct idx den i d y D b)
    (hop : ∀ (l r out : R) (m : Mem R), m l = pos x → m r = pos y → m out = [] →
      Run (op l r out) m (update m out (pos z)) (100*(x.length+y.length+1)^2+20)) :
    Correct idx den i d z (C+D+150*(A+B+1)^2) (pairCode op a b) := by
  intro out pool m hi hd ho hp hn
  let u : Fin (max n k + 2) := ⟨0,by omega⟩
  let v : Fin (max n k + 2) := ⟨1,by omega⟩
  let l := pool u
  let r := pool v
  have lr : l ≠ r := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (pool.injective h))
  have lo : l ≠ out := hn u
  have ro : r ≠ out := hn v
  have hl : m l = [] := hp u
  have hr : m r = [] := hp v
  let m₁ := update m l (pos x)
  let m₂ := update m₁ r (pos y)
  let m₃ := update m₂ out (pos z)
  let m₄ := update m₃ l []
  have left := ha l (subPool pool (le_max_left n k)) m hi hd hl
    (fun j => hp ⟨j.val+2,by omega⟩) (fun j => subPool_ne pool (le_max_left n k) j u (Nat.zero_lt_succ 1))
  have right := hb r (subPool pool (le_max_right n k)) m₁
    ((Function.update_of_ne (busy_ne hi hl) _ _).trans hi)
    ((Function.update_of_ne (busy_ne hd hl) _ _).trans hd)
    ((Function.update_of_ne lr.symm _ _).trans hr)
    (fun j => (Function.update_of_ne (subPool_ne pool (le_max_right n k) j u
      (Nat.zero_lt_succ 1)) _ _).trans (hp ⟨j.val+2,by omega⟩))
    (fun j => subPool_ne pool (le_max_right n k) j v (Nat.lt_succ_self 1))
  have h₂l : m₂ l = pos x := by simp [m₂,m₁,lr]
  have h₂r : m₂ r = pos y := Function.update_self ..
  have h₂o : m₂ out = [] := by simp [m₂,m₁,lo.symm,ro.symm,ho]
  have both := hop l r out m₂ h₂l h₂r h₂o
  have h₃l : m₃ l = pos x := (Function.update_of_ne lo _ _).trans h₂l
  have h₄r : m₄ r = pos y := (Function.update_of_ne lr.symm _ _).trans
    ((Function.update_of_ne ro _ _).trans h₂r)
  have cleanL := Work.clear_run l m₃
  have cleanR := Work.clear_run r m₄
  rw [h₃l,pos_len] at cleanL
  rw [h₄r,pos_len] at cleanR
  refine ((left.seq right).seq (both.seq (cleanL.seq cleanR))).bound ?_ ?_
  · change update m₄ r [] = update m out (pos z)
    funext j
    by_cases jr : j = r
    · subst j; rw [Function.update_self, Function.update_of_ne ro, hr]
    rw [Function.update_of_ne jr]
    by_cases jl : j = l
    · subst j; unfold m₄; rw [Function.update_self, Function.update_of_ne lo, hl]
    unfold m₄ m₃ m₂ m₁
    by_cases jo : j = out
    · subst j; simp [lo.symm]
    simp [jl,jr,jo]
  · rw [Nat.add_mul (C+D), Nat.add_mul C D]
    exact Nat.add_le_add_left (pair_cost hx hy (by omega)) _

set_option maxHeartbeats 800000 in
private theorem correct (idx den : R) (i d : Word) (e : E) :
    Correct idx den i d (e.eval i d) e.cost (compile e) := by
  induction e with
  | lit w =>
    intro out pool m _ _ ho _ _
    have h := Active.literal_exec (arg out) (pos w) (ready m)
    change Exec _ _ (update (ready m) (arg out) (pos w ++ m out)) _ at h
    rw [ho,List.append_nil,ready,bank_write] at h
    refine ⟨(pos w).length+1,?_,h⟩
    rw [pos_len]
    exact Nat.le_mul_of_pos_right (w.length+3) (by positivity)
  | idx =>
    intro out pool m hi _ ho _ _
    exact (Work.copy_run idx out (busy_ne hi ho) (false,i) m hi ho).bound rfl
      (copy_cost (x := i) (i := i) (d := d) (by omega))
  | den =>
    intro out pool m _ hd ho _ _
    exact (Work.copy_run den out (busy_ne hd ho) (false,d) m hd ho).bound rfl
      (copy_cost (x := d) (i := i) (d := d) (by omega))
  | plus a b ha hb =>
    refine pair_correct Work.sum idx den i d (a.eval i d) (b.eval i d)
      (PEJ3BitAdd.add (a.eval i d) (b.eval i d)) (compile a) (compile b)
      a.sizeBound b.sizeBound a.cost b.cost (a.eval_length i d) (b.eval_length i d) ha hb ?_
    intro l r out m hl hr ho
    refine (Work.sum_run l r out _ _ m hl hr).bound rfl ?_
    rw [ho,List.length_nil]
    have : (a.eval i d).length+(b.eval i d).length+1 ≤
        ((a.eval i d).length+(b.eval i d).length+1)^2 := Nat.le_self_pow (by decide) _
    omega
  | times a b ha hb =>
    refine pair_correct Work.product idx den i d (a.eval i d) (b.eval i d)
      (PEJ3BitMultiply.mul (a.eval i d) (b.eval i d)) (compile a) (compile b)
      a.sizeBound b.sizeBound a.cost b.cost (a.eval_length i d) (b.eval_length i d) ha hb ?_
    intro l r out m hl hr ho
    refine (Work.product_run l r out _ _ m hl hr).bound rfl ?_
    rw [ho,List.length_nil]

/-- Evaluate on the two original, possibly padded operands, returning all
workspace to the caller. Input separation follows from the nonempty frames. -/
theorem compile_run {R : Type} [DecidableEq R] (e : E) (idx den out : R)
    (pool : Fin e.space ↪ R) (m : Mem R) (i d : Word)
    (hi : m idx = pos i) (hd : m den = pos d) (ho : m out = [])
    (hpool : ∀ k, m (pool k) = []) (hne : ∀ k, pool k ≠ out) :
    Run (e.compile idx den out pool) m (update m out (pos (e.eval i d)))
      (e.cost*(i.length+d.length+1)^2) :=
  correct idx den i d e out pool m hi hd ho hpool hne

end E
end CoconutDecember.PEJ5NativePlanHeader

namespace CoconutDecember.PEJ5NativePlanHeader.Marks

open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot PEJ4NativeRoot PEJ4NativeRoot.Work
open PEJ3BitSubtract (value)
open PEJ3BitAdd (add add_value add_length_le)
open Function (update)

variable {R : Type} [DecidableEq R]

/-- Each mark on a cancels at most one mark on b. The primitive pop uses
List.tail, so once b is empty further pops on it are harmless. -/
private def cancel (a b temp : R) : Code R :=
  .loop (arg a) Option.isSome
    (.seq (.pop (arg a)) (.seq (.pop (arg b)) (.push (arg temp) (some true))))

private theorem cancel_run (a b temp : R) (ab : a ≠ b) (at' : a ≠ temp) (bt : b ≠ temp)
    (m : Mem R) (x y k : ℕ) (ha : m a = marks x) (hb : m b = marks y)
    (ht : m temp = marks k) :
    Run (cancel a b temp) m
      (update (update (update m a []) b (marks (y-x))) temp (marks (k+x))) (4*x+1) := by
  induction x generalizing m y k with
  | zero =>
    have out : update (update (update m a []) b (marks (y-0))) temp (marks (k+0)) = m := by
      rw [Nat.sub_zero, Nat.add_zero, ← hb, ← ht, show ([] : Tape) = m a from ha.symm,
        Function.update_eq_self, Function.update_eq_self, Function.update_eq_self]
    rw [out]
    exact .stop (by rw [ha]; rfl)
  | succ x ih =>
    let u := update m a (m a).tail
    let v := update u b (u b).tail
    let w := update v temp (some true :: v temp)
    have step : Run (.seq (.pop (arg a)) (.seq (.pop (arg b)) (.push (arg temp) (some true))))
        m w (1+(1+1)) :=
      (pop a m).seq ((pop b _).seq (push temp (some true) _))
    have rest := ih w (y-1) (k+1)
      (by simp [w,v,u,at',ab,ha,marks,List.replicate_succ])
      (by simp [w,v,u,bt,ab.symm,hb,marks,List.tail_replicate])
      (by simp [w,v,u,bt.symm,at'.symm,ht,marks,List.replicate_succ])
    refine (Run.more (p := Option.isSome) (k := a) (by rw [ha]; rfl) step rest).bound ?_ (by omega)
    rw [show y-1-x = y-(x+1) by omega, show k+1+x = k+(x+1) by omega]
    funext i
    by_cases e : i = temp
    · subst i; simp
    by_cases f : i = b
    · subst i; simp [bt]
    by_cases h : i = a
    · subst i; simp [at',ab]
    simp [w,v,u,e,f,h]

/-- Return the saved marks and any excess of b to a. -/
def maximum (a b temp : R) : Code R :=
  .seq (cancel a b temp) (.seq (fill b a (some true)) (fill temp a (some true)))

theorem maximum_run (a b temp : R) (ab : a ≠ b) (at' : a ≠ temp) (bt : b ≠ temp)
    (m : Mem R) (x y : ℕ) (ha : m a = marks x) (hb : m b = marks y) (ht : m temp = []) :
    Run (maximum a b temp) m (update (update m a (marks (max x y))) b []) (50*(x+y+1)) := by
  have c := cancel_run a b temp ab at' bt m x y 0 ha hb ht
  rw [Nat.zero_add] at c
  let u := update (update (update m a []) b (marks (y-x))) temp (marks x)
  have e := fill_run b a ab.symm (some true) u (y-x) (by simp [u,bt])
  let v := update (update u b []) a (List.replicate (y-x) (some true) ++ u a)
  have f := fill_run temp a at'.symm (some true) v x (by simp [v,u,at'.symm,bt.symm])
  refine (c.seq (e.seq f)).bound ?_ (by omega)
  change update (update v temp []) a (List.replicate x (some true) ++ v a) = _
  have va : v a = List.replicate (y-x) (some true) := by simp [v,u,at',ab]
  rw [va, ← List.replicate_add, show x+(y-x) = max x y by omega]
  funext i
  by_cases p : i = a
  · subst i; simp [ab,marks]
  by_cases q : i = b
  · subst i; simp [v,ab.symm,bt]
  by_cases r : i = temp
  · subst i; simp [at'.symm,bt.symm,ht]
  simp [v,u,p,q,r]

private def increments (a b one : R) : Code R :=
  .loop (arg a) Option.isSome (.seq (.pop (arg a)) (Work.sum b one b))

private theorem add_one_length (q : Word) : (add q [true]).length ≤ q.length+1 := by
  cases q with
  | nil => decide
  | cons x xs =>
    refine (add_length_le (x :: xs) [true]).trans ?_
    simp only [List.length_cons,List.length_nil]
    omega

private theorem increments_run (a b one : R) (ab : a ≠ b) (ao : a ≠ one) (bo : b ≠ one)
    (m : Mem R) (g : ℕ) (q : Word) (ha : m a = marks g) (hb : m b = pos q)
    (ho : m one = pos [true]) (cap : ℕ) (hc : q.length+g ≤ cap) :
    ∃ z : Word, value z = value q + g ∧ z.length ≤ q.length+g ∧
      Run (increments a b one) m (update (update m a []) b (pos z))
        (g*(300*(cap+1))+1) := by
  induction g generalizing q m with
  | zero =>
    refine ⟨q, rfl, le_rfl, ?_⟩
    have eq : update (update m a []) b (pos q) = m := by
      rw [← hb, show ([] : Tape) = m a from ha.symm,
        Function.update_eq_self, Function.update_eq_self]
    rw [eq, Nat.zero_mul]
    exact .stop (by rw [ha]; rfl)
  | succ g ih =>
    let u := update m a (m a).tail
    have ub : u b = pos q := by simp [u,ab.symm,hb]
    have inc := sum_run b one b q [true] u ub (by simp [u,ao.symm,ho])
    let v := update u b (pos (add q [true]))
    have len := add_one_length q
    obtain ⟨z,hz,lz,run⟩ := ih v (add q [true])
      (by simp [v,u,ab,ha,marks,List.replicate_succ]) (by simp [v])
      (by simp [v,u,bo.symm,ao.symm,ho]) (by omega)
    refine ⟨z, ?_, by omega, ?_⟩
    · rw [hz, add_value, show value [true] = 1 by rfl]
      omega
    refine (Run.more (p := Option.isSome) (k := a) (by rw [ha]; rfl)
      ((pop a m).seq inc) run).bound ?_ ?_
    · funext i
      by_cases p : i = b
      · subst i; simp
      by_cases r : i = a
      · subst i; simp [ab]
      simp [v,u,p,r]
    · rw [Nat.succ_mul g (300*(cap+1)),ub,pos_len]
      simp only [List.length_cons,List.length_nil]
      omega

/-- Use the emptied marks port to reverse twice, leaving neither a sign
nor the terminator on the output. -/
private def unframe (a b : R) : Code R :=
  .seq (.pop (arg b)) (.seq (Read.flip (arg b) (arg a))
    (.seq (.pop (arg b)) (Read.flip (arg a) (arg b))))

private theorem flip_run (a b : R) (ab : a ≠ b) (m : Mem R) (q : Word) (tail : Tape)
    (ht : tail.head?.join.isSome = false) (ha : m a = q.map some ++ tail) (hb : m b = []) :
    Run (Read.flip (arg a) (arg b)) m (update (update m a tail) b (q.reverse.map some))
      (4*q.length+1) := by
  have h := Read.flip_exec (arg a) (arg b) (by simp [arg,ab]) q (ready m) tail ht ha
  rw [show ready m (arg b) = [] from hb, List.append_nil] at h
  refine ⟨_, le_rfl, ?_⟩
  rw [ready, ready, ← bank_write, ← bank_write]
  exact h

private theorem unframe_run (a b : R) (ab : a ≠ b) (m : Mem R) (q : Word)
    (ha : m a = []) (hb : m b = pos q) :
    Run (unframe a b) m (update m b (q.map some)) (8*q.length+4) := by
  let u := update m b (m b).tail
  have f := flip_run b a ab.symm u q [none] rfl
    (by simp [u,hb,pos,Static.signed,field]) (by simp [u,ab,ha])
  let v := update (update u b [none]) a (q.reverse.map some)
  let w := update v b (v b).tail
  have r := flip_run a b ab w q.reverse [] rfl
    (by simp [w,v,ab]) (by simp [w,v,ab.symm])
  rw [List.reverse_reverse, List.length_reverse] at r
  refine ((pop b m).seq (f.seq ((pop b v).seq r))).bound ?_ (by omega)
  funext i
  by_cases p : i = b
  · subst i; simp
  by_cases e : i = a
  · subst i; simp [ab,ha]
  simp [w,v,u,p,e]

def bump (a b one : R) : Code R :=
  .seq (increments a b one) (unframe a b)

theorem bump_run (a b one : R) (ab : a ≠ b) (ao : a ≠ one) (bo : b ≠ one)
    (m : Mem R) (g : ℕ) (q : Word) (ha : m a = marks g) (hb : m b = pos q)
    (ho : m one = pos [true]) :
    ∃ z : Word, value z = value q + g ∧ z.length ≤ q.length+g ∧
      Run (bump a b one) m (update (update m a []) b (z.map some))
        (1000*(q.length+g+1)^2) := by
  obtain ⟨z,hz,lz,run⟩ := increments_run a b one ab ao bo m g q ha hb ho (q.length+g) le_rfl
  have endRun := unframe_run a b ab (update (update m a []) b (pos z)) z
    (by simp [ab]) (by simp)
  refine ⟨z,hz,lz,(run.seq endRun).bound (by rw [Function.update_idem]) ?_⟩
  have h := Nat.mul_le_mul_right (300*(q.length+g+1)) (show g ≤ q.length+g by omega)
  ring_nf at h ⊢
  omega

end CoconutDecember.PEJ5NativePlanHeader.Marks

namespace CoconutDecember.PEJ5NativePlanHeader
open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot PEJ4NativeRoot PEJ4NativeRoot.Work
open PEJ3CacheRoundCodes (RationalWord)
open Function (update)

namespace TapeOp
variable {R : Type} [DecidableEq R]

theorem put (a : R) (xs : Tape) (m : Mem R) :
    Run (Active.literal (arg a) xs) m (update m a (xs ++ m a)) (xs.length+1) := by
  refine ⟨_,le_rfl,?_⟩
  rw [ready,ready,← bank_write]
  exact Active.literal_exec _ _ _

/-- Duplicate a bit prefix up to the first delimiter or the bottom.
The destination can already contain the following field. -/
theorem duplicate (a b : R) (h : a ≠ b) (xs : Word) (m : Mem R) (tail : Tape)
    (ht : tail.head?.join.isSome = false) (ha : m a = xs.map some ++ tail) :
    Run (unaryCopy a b) m (update m b (xs.map some ++ m b)) (9*xs.length+2) := by
  have f := Read.flip_exec (arg a) (tmp .carry) (by simp [arg,tmp]) xs (ready m) tail ht ha
  change Exec _ _ (update (update (ready m) _ _) _ (xs.reverse.map some ++ [])) _ at f
  rw [List.append_nil] at f
  have g := Static.restore_exec (a := tmp .carry) (b := arg a) (c := arg b)
    (by simp [tmp,arg]) (by simp [tmp,arg]) (by simp [arg,h])
    (update (update (ready m) (arg a) tail) (tmp .carry) (xs.reverse.map some)) xs.reverse (by simp)
  have run := Exec.seq f g
  rw [List.reverse_reverse,List.length_reverse] at run
  refine ⟨(4*xs.length+1)+(5*xs.length+1),by omega,?_⟩
  have xa : (update (update (ready m) (arg a) tail) (tmp .carry)
      (xs.reverse.map some)) (arg a) = tail := by
    rw [Function.update_of_ne (by simp [arg,tmp]),Function.update_self]
  have xb : (update (update (ready m) (arg a) tail) (tmp .carry)
      (xs.reverse.map some)) (arg b) = m b := by
    rw [Function.update_of_ne (by simp [arg,tmp]),Function.update_of_ne (by simp [arg,h.symm])]
    rfl
  have clearTmp : update (update (ready m) (arg a) tail) (tmp .carry) [] =
      update (ready m) (arg a) tail := by
    apply Function.update_eq_self_iff.mpr
    rw [Function.update_of_ne (by simp [arg,tmp])]
    rfl
  have restore : update (ready m) (arg a) (xs.map some ++ tail) = ready m := by
    rw [← show ready m (arg a) = xs.map some ++ tail from ha,Function.update_eq_self]
  rw [xa,xb,Function.update_idem,clearTmp,Function.update_idem,restore] at run
  rw [ready,ready,← bank_write]
  exact run

def frameBits (a b : R) : Code R :=
  .seq (.push (arg b) none) (.seq (unaryCopy a b) (.push (arg b) (some false)))

theorem frameBits_run (a b : R) (h : a ≠ b) (xs : Word) (m : Mem R)
    (ha : m a = xs.map some) (hb : m b = []) :
    Run (frameBits a b) m (update m b (pos xs)) (9*xs.length+4) := by
  have c := duplicate a b h xs (update m b (none :: m b)) [] rfl (by simp [h,ha])
  refine ((push b none m).seq (c.seq (push b (some false) _))).bound ?_ (by omega)
  simp [pos,Static.signed,field,hb]

def fieldTo (a b : R) : Code R :=
  .seq (.push (arg b) none) (unaryCopy a b)

theorem fieldTo_run (a b : R) (h : a ≠ b) (xs : Word) (m : Mem R) (ha : m a = pos xs) :
    Run (fieldTo a b) m (update m b (pos xs ++ m b)) (9*xs.length+12) := by
  have c := duplicate a b h (false::xs) (update m b (none :: m b)) [none] rfl
    (by rw [Function.update_of_ne h]; exact ha)
  refine ((push b none m).seq c).bound ?_ (by simp only [List.length_cons]; omega)
  simp [pos,Static.signed,field,List.append_assoc]

def stitch (a b o : R) : Code R := .seq (fieldTo b o) (fieldTo a o)

theorem stitch_run (a b o : R) (ao : a ≠ o) (bo : b ≠ o)
    (x y : Word) (m : Mem R) (ha : m a = pos x) (hb : m b = pos y) (ho : m o = []) :
    Run (stitch a b o) m (update m o (Active.word ⟨(false,x),y⟩))
      (9*y.length+12+(9*x.length+12)) := by
  have c := fieldTo_run b o bo y m hb
  have r := fieldTo_run a o ao x (update m o (pos y ++ m o)) (by simp [ao,ha])
  refine (c.seq r).bound ?_ le_rfl
  simp [ho,Active.word_eq,pos,Static.signed]

/-- Turn the length of the remaining payload into additional markers. -/
def markLength (a b : R) : Code R :=
  .loop (arg a) Option.isSome (.seq (.pop (arg a)) (.push (arg b) (some true)))

theorem markLength_run (a b : R) (ab : a ≠ b) (xs : Tape) (m : Mem R) (n : ℕ)
    (ha : m a = xs) (hb : m b = marks n) :
    Run (markLength a b) m (update (update m a []) b (marks (xs.length+n))) (3*xs.length+1) := by
  induction xs generalizing m n with
  | nil =>
    rw [List.length_nil,zero_add,← ha,Function.update_eq_self,← hb,Function.update_eq_self]
    exact Run.stop (by rw [ha]; rfl)
  | cons c cs ih =>
    let u := update m a (m a).tail
    let v := update u b (some true :: u b)
    have r := ih v (n+1) (by simp [v,u,ab,ha])
      (by simp [v,u,ab.symm,hb,marks,List.replicate_succ])
    have step := (pop a m).seq (push b (some true) _)
    refine (Run.more (k := a) (p := Option.isSome) (by rw [ha]; rfl) step r).bound ?_
      (by rw [List.length_cons]; omega)
    funext k
    by_cases e : k = b
    · subst k; simp [Nat.add_comm,Nat.add_left_comm]
    by_cases f : k = a
    · subst k; simp [ab]
    simp [v,u,e,f]

def dropFixed (a : R) : ℕ → Code R
  | 0 => .skip
  | n+1 => .seq (.pop (arg a)) (dropFixed a n)

theorem dropFixed_run (a : R) (m : Mem R) (n : ℕ) :
    Run (dropFixed a n) m (update m a ((m a).drop n)) (n+1) := by
  induction n generalizing m with
  | zero => simp only [List.drop_zero,Function.update_eq_self]; exact skip m
  | succ n ih =>
    refine ((pop a m).seq (ih _)).bound ?_ (by omega)
    rw [Function.update_self,Function.update_idem]
    cases m a <;> simp

/-- The first budget has a fixed denominator shifted by q low zeroes.
Discard exactly the fixed number of cells, then count the remaining q.
No claim about the bit pattern of the discarded prefix is needed. -/
def addPrecision (den unary : R) (base : ℕ) : Code R :=
  .seq (dropFixed den (base+2)) (markLength den unary)

theorem addPrecision_run (den u : R) (h : den ≠ u) (m : Mem R) (xs : Word)
    (base q g : ℕ) (len : xs.length = q+base) (hd : m den = pos xs) (hu : m u = marks g) :
    Run (addPrecision den u base) m (update (update m den []) u (marks (q+g)))
      (base+3+(3*q+1)) := by
  let ms := (m den).drop (base+2)
  have l : ms.length = q := by simp [ms,hd,len]
  have r := markLength_run den u h ms (update m den ms) g (by simp) (by simp [h.symm,hu])
  rw [l,Function.update_idem] at r
  exact (dropFixed_run den m (base+2)).seq r

end TapeOp

end CoconutDecember.PEJ5NativePlanHeader

namespace CoconutDecember.PEJ5NativePlanHeader
open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot PEJ4NativeRoot PEJ4NativeRoot.Work
open Function (update)
open PEJ3CacheRoundCodes (RationalWord)
abbrev Lane (n : ℕ) := Option (Fin n)

/-- Raw inputs live on the scheduler and first budget bank. All other
pins are in the disjoint work bank. A lane with no head index is τ. -/
inductive Reg (n k : ℕ)
  | row | prec | payload
  | idx | den | acc | top | bottom | candidate | flag | spare
  | one | binary | unary
  | output (h : Lane n) (field : Option Bool)
  | pool (i : Fin k)
  deriving DecidableEq, Fintype

variable {n k : ℕ}
def poolMap (n : ℕ) (e : E) (ok : e.space ≤ k) : Fin e.space ↪ Reg n k where
  toFun i := .pool (Fin.castLE ok i)
  inj' := by
    intro i j h
    have eq : Fin.castLE ok i = Fin.castLE ok j := Reg.pool.inj h
    have hv := congrArg (fun x : Fin k => x.val) eq
    exact Fin.ext hv

def compute (e : E) (out : Reg n k) : Code (Reg n k) :=
  if h : e.space ≤ k then e.compile .idx .den out (poolMap n e h) else .skip

def Inputs (m : Mem (Reg n k)) (i d : Word) : Prop :=
  m .idx = pos i ∧ m .den = pos d ∧ ∀ u, m (.pool u) = []

theorem compute_run (e : E) (out : Reg n k) (m : Mem (Reg n k)) (i d : Word)
    (ok : e.space ≤ k) (read : Inputs m i d) (empty : m out = [])
    (away : ∀ u, Reg.pool u ≠ out) :
    Run (compute e out) m (update m out (pos (e.eval i d))) (e.cost*(i.length+d.length+1)^2) := by
  rw [compute,dif_pos ok]
  exact E.compile_run e .idx .den out (poolMap n e ok) m i d read.1 read.2.1 empty
    (fun _ => read.2.2 _) (fun _ => away _)

def laneFields (w : RationalWord) : Option Bool → Tape
  | none => Active.word w
  | some b => Static.signed (Static.splitWord w b)

def Blueprint.lane (p : Blueprint n) : Lane n → RatE
  | none => p.tau
  | some h => p.V h

def populated (m : Mem (Reg n k)) (p : Blueprint n) (i d : Word) : Mem (Reg n k)
  | .output h b => laneFields ((p.lane h).word i d) b
  | a => m a

end CoconutDecember.PEJ5NativePlanHeader

namespace CoconutDecember.PEJ5NativePlanHeader.Lanes

open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot PEJ4NativeRoot PEJ4NativeRoot.Work
open Function (update)

variable {n k : ℕ}

/-- A partial bank changes only the three output fields of each visited lane. -/
private def filled (m : Mem (Reg n k)) (p : Blueprint n) (i d : Word) (hs : List (Lane n)) :
    Mem (Reg n k)
  | .output h b => if h ∈ hs then laneFields ((p.lane h).word i d) b else m (.output h b)
  | a => m a

private def one (p : Blueprint n) (k : ℕ) (h : Lane n) : Code (Reg n k) :=
  .seq (.seq (compute (p.lane h).num (.output h (some false)))
             (compute (p.lane h).den (.output h (some true))))
    (TapeOp.stitch (.output h (some false)) (.output h (some true)) (.output h none))

private def fee (p : Blueprint n) (h : Lane n) : ℕ :=
  (p.lane h).num.cost + (p.lane h).den.cost +
    (9*(p.lane h).den.sizeBound + 9*(p.lane h).num.sizeBound + 24)

private theorem stitch_cost (x y : E) (i d : Word) :
    9*(y.eval i d).length+12 + (9*(x.eval i d).length+12) ≤
      (9*y.sizeBound+9*x.sizeBound+24)*(i.length+d.length+1)^2 := by
  have hx := x.eval_length i d
  have hy := y.eval_length i d
  have le : i.length+d.length+1 ≤ (i.length+d.length+1)^2 := Nat.le_self_pow (by decide) _
  refine le_trans ?_ (Nat.mul_le_mul_left _ le)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 9 y.sizeBound,Nat.mul_assoc 9 x.sizeBound]
  omega

set_option maxHeartbeats 600000 in
private theorem one_run (p : Blueprint n) (h : Lane n) (m : Mem (Reg n k)) (i d : Word)
    (ok : (p.lane h).num.space ≤ k ∧ (p.lane h).den.space ≤ k)
    (read : Inputs m i d) (free : ∀ b, m (.output h b) = []) :
    Run (one p k h) m (filled m p i d [h]) (fee p h*(i.length+d.length+1)^2) := by
  let x := (p.lane h).num.eval i d
  let y := (p.lane h).den.eval i d
  let u := update m (.output h (some false)) (pos x)
  let v := update u (.output h (some true)) (pos y)
  have first := compute_run (p.lane h).num (.output h (some false)) m i d ok.1 read
    (free _) (by intro j; simp)
  have kept : Inputs u i d := by
    refine ⟨?_,?_,?_⟩
    · simp [u,read.1]
    · simp [u,read.2.1]
    · intro j; simp [u,read.2.2]
  have second := compute_run (p.lane h).den (.output h (some true)) u i d ok.2 kept
    (by simp [u,free]) (by intro j; simp)
  have join := TapeOp.stitch_run (.output h (some false)) (.output h (some true))
    (.output h none) (by simp) (by simp) x y v (by simp [v,u]) (by simp [v])
    (by simp [v,u,free])
  refine ((first.seq second).seq join).bound ?_ ?_
  · unfold v u
    funext a
    cases a with
    | output j b =>
      by_cases eq : j = h
      · subst j
        rcases b with _ | (_|_) <;> simp [filled] <;> rfl
      · simp [filled,eq]
    | _ => simp [filled]
  · rw [fee,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add_left (stitch_cost (p.lane h).num (p.lane h).den i d) _

private def steps (p : Blueprint n) (k : ℕ) : List (Lane n) → Code (Reg n k)
  | [] => .skip
  | h :: hs => .seq (one p k h) (steps p k hs)

private def charge (p : Blueprint n) : List (Lane n) → ℕ
  | [] => 1
  | h :: hs => fee p h + charge p hs

private theorem steps_run (p : Blueprint n) (i d : Word)
    (ok : ∀ h, (p.lane h).num.space ≤ k ∧ (p.lane h).den.space ≤ k)
    (hs : List (Lane n)) (nd : hs.Nodup) (m : Mem (Reg n k)) (read : Inputs m i d)
    (free : ∀ h ∈ hs, ∀ b, m (.output h b) = []) :
    Run (steps p k hs) m (filled m p i d hs) (charge p hs*(i.length+d.length+1)^2) := by
  induction hs generalizing m with
  | nil =>
    refine (Work.skip m).bound ?_ ?_
    · funext a; cases a <;> simp [filled]
    · rw [charge,one_mul]
      exact (show 1 ≤ i.length+d.length+1 by omega).trans (Nat.le_self_pow (by decide) _)
  | cons h hs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have head := one_run p h m i d (ok h) read (free h (by simp))
    have kept : Inputs (filled m p i d [h]) i d := ⟨read.1,read.2.1,read.2.2⟩
    have left (j : Lane n) (hj : j ∈ hs) (b : Option Bool) :
        filled m p i d [h] (.output j b) = [] := by
      have ne : j ≠ h := by rintro rfl; exact fresh hj
      simpa only [filled,List.mem_singleton,if_neg ne] using free j (List.mem_cons.mpr (Or.inr hj)) b
    have tail := ih rest _ kept left
    rw [charge,Nat.add_mul]
    refine (head.seq tail).bound ?_ le_rfl
    funext a
    cases a with
    | output j b =>
      by_cases hj : j ∈ hs <;> simp [filled,hj]
    | _ => rfl

/-- The tolerance lane is present even when the layer has no heads. -/
private def order (n : ℕ) : List (Lane n) :=
  (none :: List.ofFn (fun h : Fin n => some h)).dedup

private theorem order_mem (h : Lane n) : h ∈ order n := by
  rw [order,List.mem_dedup]
  cases h with
  | none => simp
  | some j => exact List.mem_cons.mpr (Or.inr (List.mem_ofFn.mpr ⟨j,rfl⟩))

def code (p : Blueprint n) (k : ℕ) : Code (Reg n k) := steps p k (order n)

/-- Each expression and each stitching pass is charged once, plus a final skip. -/
def cost (p : Blueprint n) : ℕ := charge p (order n)

theorem run (p : Blueprint n) (m : Mem (Reg n k)) (i d : Word)
    (ok : ∀ h, (p.lane h).num.space ≤ k ∧ (p.lane h).den.space ≤ k)
    (read : Inputs m i d) (free : ∀ h b, m (.output h b) = []) :
    Run (code p k) m (populated m p i d) (cost p*(i.length+d.length+1)^2) := by
  have all := steps_run p i d ok (order n) (by unfold order; apply List.nodup_dedup) m read (fun h _ => free h)
  refine all.bound ?_ le_rfl
  funext a
  cases a with
  | output h b => simp [filled,populated,order_mem h]
  | _ => rfl

end CoconutDecember.PEJ5NativePlanHeader.Lanes

namespace CoconutDecember.PEJ5NativePlanHeader.Guards

open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot PEJ4NativeRoot PEJ4NativeRoot.Work
open PEJ3BitSubtract (value)
open Function (update)

variable {n k : ℕ}

private def scale (initial : ℕ) : List RatE → ℕ
  | [] => initial
  | e :: es => scale initial es + e.num.sizeBound

private theorem scale_bound (initial : ℕ) (es : List RatE) (i d : Word) :
    guardMax i d initial es ≤ scale initial es * (i.length+d.length+1) := by
  induction es with
  | nil => exact Nat.le_mul_of_pos_right initial (by omega)
  | cons e es ih =>
    have hg : e.guard i d ≤ e.num.sizeBound * (i.length+d.length+1) :=
      (Width.count_length _ _).trans (e.num.eval_length i d)
    rw [guardMax,scale,Nat.add_mul]
    omega

def factor (p : Blueprint n) : ℕ := scale p.initial p.guards

theorem width (p : Blueprint n) (i d : Word) :
    guardMax i d p.initial p.guards ≤ factor p * (i.length+d.length+1) :=
  scale_bound p.initial p.guards i d

private def step (n k : ℕ) (e : RatE) : Code (Reg n k) :=
  .seq (compute e.num .top) (.seq (compute e.den .bottom)
    (.seq (countCode .top .bottom .candidate .flag)
      (.seq (Work.clear .top) (Marks.maximum .acc .candidate .spare))))

private def charge (e : RatE) (A : ℕ) : ℕ :=
  e.num.cost + e.den.cost + 300*(e.num.sizeBound+e.den.sizeBound+A+1)^2

private theorem charge_bound {x y g r X Y A N : ℕ} (hx : x ≤ X*N) (hy : y ≤ Y*N)
    (hg : g ≤ A*N) (hr : r ≤ x) (hn : 0 < N) :
    200*(x+y+1)^2 + (2*(x+2)+1 + 50*(g+r+1)) ≤ 300*(X+Y+A+1)^2*N^2 := by
  have h : x+y+g+1 ≤ (X+Y+A+1)*N := by
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega
  have sq := Nat.pow_le_pow_left h 2
  have small := Nat.pow_le_pow_left (show x+y+1 ≤ x+y+g+1 by omega) 2
  have low : x+y+g+1 ≤ (x+y+g+1)^2 := Nat.le_self_pow (by decide) _
  rw [Nat.mul_assoc,← Nat.mul_pow]
  omega

set_option maxHeartbeats 800000 in
private theorem step_run (e : RatE) (m : Mem (Reg n k)) (i d : Word) (g A : ℕ)
    (hg : g ≤ A*(i.length+d.length+1)) (ok : e.num.space ≤ k ∧ e.den.space ≤ k)
    (read : Inputs m i d) (pd : 0 < value (e.den.eval i d)) (a : m .acc = marks g)
    (x : m .top = []) (y : m .bottom = []) (c : m .candidate = [])
    (f : m .flag = []) (u : m .spare = []) :
    Run (step n k e) m (update m .acc (marks (max g (e.guard i d))))
      (charge e A*(i.length+d.length+1)^2) := by
  let m₁ := update m .top (pos (e.num.eval i d))
  let m₂ := update m₁ .bottom (pos (e.den.eval i d))
  let m₃ := update (update m₂ .bottom []) .candidate (marks (e.guard i d))
  let m₄ := update m₃ .top []
  have num := compute_run e.num .top m i d ok.1 read x (by simp)
  have den := compute_run e.den .bottom m₁ i d ok.2
    (by simp [Inputs,m₁,read.1,read.2.1,read.2.2]) (by simp [m₁,y]) (by simp)
  have count := count_run .top .bottom .candidate .flag (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) m₂ (e.num.eval i d) (e.den.eval i d)
    (by simp [m₂,m₁]) (by simp [m₂]) (by simp [m₂,m₁,c]) (by simp [m₂,m₁,f]) pd
  have erase := Work.clear_run .top m₃
  rw [show m₃ .top = pos (e.num.eval i d) by simp [m₃,m₂,m₁],pos_len] at erase
  have combine := Marks.maximum_run .acc .candidate .spare (by simp) (by simp) (by simp)
    m₄ g (e.guard i d) (by simp [m₄,m₃,m₂,m₁,a]) (by simp [m₄,m₃])
    (by simp [m₄,m₃,m₂,m₁,u])
  refine (num.seq (den.seq (count.seq (erase.seq combine)))).bound ?_ ?_
  · funext j
    cases j <;> simp [m₄,m₃,m₂,m₁,x,y,c]
  · have h := charge_bound (e.num.eval_length i d) (e.den.eval_length i d) hg
      (Width.count_length (e.num.eval i d) (e.den.eval i d)) (by omega)
    rw [charge,Nat.add_mul,Nat.add_mul]
    unfold RatE.guard
    omega

/-- The tail executes first, as in the defining equation of guardMax.
Each step returns all five work ports empty, also on a zero count. -/
private def visit (n k : ℕ) : List RatE → Code (Reg n k)
  | [] => .skip
  | e :: es => .seq (visit n k es) (step n k e)

private def visits (initial : ℕ) : List RatE → ℕ
  | [] => 1
  | e :: es => visits initial es + charge e (scale initial es)

private theorem visit_run (initial : ℕ) (es : List RatE) (m : Mem (Reg n k)) (i d : Word)
    (ok : ∀ e ∈ es, e.num.space ≤ k ∧ e.den.space ≤ k) (read : Inputs m i d)
    (pd : ∀ e ∈ es, 0 < value (e.den.eval i d))
    (a : m .acc = marks initial) (x : m .top = []) (y : m .bottom = [])
    (c : m .candidate = []) (f : m .flag = []) (u : m .spare = []) :
    Run (visit n k es) m (update m .acc (marks (guardMax i d initial es)))
      (visits initial es*(i.length+d.length+1)^2) := by
  induction es with
  | nil =>
    rw [visit,guardMax,visits,← a,Function.update_eq_self,Nat.one_mul]
    have hi : i.length+d.length+1 ≤ (i.length+d.length+1)^2 := Nat.le_self_pow (by decide) _
    exact (Work.skip m).bound rfl (by omega)
  | cons e es ih =>
    have tail := ih (fun z h => ok z (List.mem_cons_of_mem _ h))
      (fun z h => pd z (List.mem_cons_of_mem _ h))
    let v := update m .acc (marks (guardMax i d initial es))
    have head := step_run e v i d (guardMax i d initial es) (scale initial es)
      (scale_bound initial es i d) (ok e (by simp))
      (by simp [Inputs,v,read.1,read.2.1,read.2.2]) (pd e (by simp))
      (by simp [v]) (by simp [v,x]) (by simp [v,y]) (by simp [v,c])
      (by simp [v,f]) (by simp [v,u])
    rw [visit,guardMax,visits,Nat.add_mul]
    exact (tail.seq head).bound (by unfold v; rw [Function.update_idem]) le_rfl

/-- Only the blueprint literal and list of expression programs are fixed.
The two argument words and every intermediate count are read from the bank. -/
def code (p : Blueprint n) (k : ℕ) : Code (Reg n k) :=
  .seq (Active.literal (arg .acc) (marks p.initial)) (visit n k p.guards)

def cost (p : Blueprint n) : ℕ := p.initial+1 + visits p.initial p.guards

theorem run (p : Blueprint n) (m : Mem (Reg n k)) (i d : Word)
    (ok : ∀ e ∈ p.guards, e.num.space ≤ k ∧ e.den.space ≤ k) (read : Inputs m i d)
    (pd : ∀ e ∈ p.guards, 0 < value (e.den.eval i d)) (a : m .acc = [])
    (x : m .top = []) (y : m .bottom = []) (c : m .candidate = [])
    (f : m .flag = []) (u : m .spare = []) :
    Run (code p k) m (update m .acc (marks (guardMax i d p.initial p.guards)))
      (cost p*(i.length+d.length+1)^2) := by
  have init := TapeOp.put .acc (marks p.initial) m
  rw [marks_len,a,List.append_nil] at init
  let v := update m .acc (marks p.initial)
  have rest := visit_run p.initial p.guards v i d ok
    (by simp [Inputs,v,read.1,read.2.1,read.2.2]) pd
    (by simp [v]) (by simp [v,x]) (by simp [v,y]) (by simp [v,c])
    (by simp [v,f]) (by simp [v,u])
  refine (init.seq rest).bound (by unfold v; rw [Function.update_idem]) ?_
  rw [cost,Nat.add_mul]
  have hi : p.initial+1 ≤ (p.initial+1)*(i.length+d.length+1)^2 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  omega

end CoconutDecember.PEJ5NativePlanHeader.Guards

namespace CoconutDecember.PEJ5NativePlanHeader
open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot PEJ4NativeRoot PEJ4NativeRoot.Work
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode encode_value)
open Function (update)

variable {n k : ℕ}

def slots (i d q : Word) (x y a one binary unary : Tape) : Mem (Reg n k)
  | .row => i.map some
  | .payload => d.map some
  | .prec => q.map some
  | .idx => x
  | .den => y
  | .acc => a
  | .one => one
  | .binary => binary
  | .unary => unary
  | _ => []

def source (i d q : Word) : Mem (Reg n k) := slots i d q [] [] [] [] [] []

def target (p : Blueprint n) (i d q z : Word) (s : ℕ) : Mem (Reg n k) :=
  populated (slots i d q [] [] [] [] (z.map some) (marks s)) p i d

def openCode (n k : ℕ) : Code (Reg n k) :=
  .seq (TapeOp.frameBits .row .idx)
    (.seq (TapeOp.frameBits .payload .den)
      (.seq (TapeOp.frameBits .prec .binary) (Active.literal (arg .one) (pos [true]))))

def opened (i d q : Word) (a : Tape) : Mem (Reg n k) :=
  slots i d q (pos i) (pos d) a (pos [true]) (pos q) []

theorem open_run (i d q : Word) (n k : ℕ) :
    Run (openCode n k) (source i d q) (opened i d q []) (9*(i.length+d.length+q.length)+16) := by
  let m : Mem (Reg n k) := source i d q
  let u := update m .idx (pos i)
  let v := update u .den (pos d)
  let r := update v .binary (pos q)
  have a := TapeOp.frameBits_run .row .idx (by intro h; cases h) i m rfl rfl
  have b := TapeOp.frameBits_run .payload .den (by intro h; cases h) d u rfl rfl
  have c := TapeOp.frameBits_run .prec .binary (by intro h; cases h) q v rfl rfl
  have e := TapeOp.put .one (pos [true]) r
  refine (a.seq (b.seq (c.seq e))).bound ?_ ?_
  · funext l; cases l <;> rfl
  · rw [pos_len,List.length_singleton]; omega

def gridCode (n k : ℕ) : Code (Reg n k) :=
  .seq (unaryCopy .acc .unary)
    (.seq (Marks.bump .acc .binary .one) (clear .one))

def filled (i d q z : Word) (g : ℕ) : Mem (Reg n k) :=
  slots i d q (pos i) (pos d) [] [] (z.map some) (marks g)

theorem grid_run (i d q : Word) (g n k : ℕ) :
    ∃ z, value z = value q + g ∧ z.length ≤ q.length+g ∧
      Run (gridCode n k) (opened i d q (marks g)) (filled i d q z g)
        (9*g+2+(1000*(q.length+g+1)^2+7)) := by
  let m : Mem (Reg n k) := opened i d q (marks g)
  let u := update m .unary (marks g)
  have a := unaryCopy_run .acc .unary (by intro h; cases h) g m rfl rfl
  obtain ⟨z,hz,lz,b⟩ := Marks.bump_run .acc .binary .one (by intro h; cases h) (by intro h; cases h)
    (by intro h; cases h) u g q rfl rfl rfl
  let v := update (update u .acc []) .binary (z.map some)
  have c := clear_run .one v
  refine ⟨z,hz,lz,(a.seq (b.seq c)).bound ?_ le_rfl⟩
  funext l; cases l <;> rfl

def finishCode (n k base : ℕ) : Code (Reg n k) :=
  .seq (clear .idx) (TapeOp.addPrecision .den .unary base)

theorem finish_run (p : Blueprint n) (i d q z : Word) (g base prec k : ℕ)
    (len : d.length = prec+base) :
    Run (finishCode n k base) (populated (filled i d q z g) p i d)
      (target p i d q z (prec+g)) (2*(i.length+2)+1+(base+3+(3*prec+1))) := by
  let m : Mem (Reg n k) := populated (filled i d q z g) p i d
  have a := clear_run .idx m
  have b := TapeOp.addPrecision_run .den .unary (by intro h; cases h) (update m .idx [])
    d base prec g len rfl rfl
  refine (a.seq b).bound ?_ ?_
  · funext l; cases l <;> rfl
  · change 2*(pos i).length+1+_ ≤ _
    rw [pos_len]

def RatE.space (e : RatE) := max e.num.space e.den.space
def RatE.sizeBound (e : RatE) := max e.num.sizeBound e.den.sizeBound

def Blueprint.all (p : Blueprint n) :=
  p.guards ++ (none :: List.ofFn (fun h : Fin n => some h)).map p.lane

def Blueprint.space (p : Blueprint n) : ℕ := (p.all.map RatE.space).sum
def Blueprint.sizeBound (p : Blueprint n) : ℕ := (p.all.map RatE.sizeBound).sum

theorem room (p : Blueprint n) {e : RatE} (he : e ∈ p.all) :
    e.num.space ≤ p.space ∧ e.den.space ≤ p.space := by
  have a : e.space ≤ p.space := List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem he)
  exact max_le_iff.mp a

theorem member_lane (p : Blueprint n) (h : Lane n) : p.lane h ∈ p.all :=
  List.mem_append_right _ (List.mem_map_of_mem (by
    cases h with
    | none => simp
    | some i => exact List.mem_cons.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩))))

def program (p : Blueprint n) (base : ℕ) : Code (Reg n p.space) :=
  .seq (openCode n p.space)
    (.seq (Guards.code p p.space)
      (.seq (gridCode n p.space)
        (.seq (Lanes.code p p.space) (finishCode n p.space base))))

def clock (p : Blueprint n) (i d q : Word) (g base prec : ℕ) :=
  9*(i.length+d.length+q.length)+16 +
    (Guards.cost p*(i.length+d.length+1)^2 +
      ((9*g+2+(1000*(q.length+g+1)^2+7)) +
        (Lanes.cost p*(i.length+d.length+1)^2 +
          (2*(i.length+2)+1+(base+3+(3*prec+1))))))

theorem program_run (p : Blueprint n) (i d q : Word) (base prec : ℕ)
    (len : d.length = prec+base)
    (pd : ∀ e ∈ p.guards, 0 < value (e.den.eval i d)) :
    let g := guardMax i d p.initial p.guards
    ∃ z, value z = value q + g ∧ z.length ≤ q.length+g ∧
      Run (program p base) (source i d q) (target p i d q z (prec+g))
        (clock p i d q g base prec) := by
  let g := guardMax i d p.initial p.guards
  have a := open_run i d q n p.space
  have b := Guards.run p (opened (n := n) (k := p.space) i d q []) i d
    (fun _ he => room p (List.mem_append_left _ he)) ⟨rfl,rfl,fun _ => rfl⟩ pd
    rfl rfl rfl rfl rfl rfl
  have u : update (opened (n := n) (k := p.space) i d q []) .acc (marks g) =
      opened i d q (marks g) := by funext l; cases l <;> rfl
  rw [u] at b
  obtain ⟨z,vz,sz,c⟩ := grid_run i d q g n p.space
  have l := Lanes.run p (filled (n := n) (k := p.space) i d q z g) i d
    (fun h => room p (member_lane p h)) ⟨rfl,rfl,fun _ => rfl⟩ (fun _ _ => rfl)
  exact ⟨z,vz,sz,a.seq (b.seq (c.seq (l.seq (finish_run p i d q z g base prec p.space len))))⟩

end CoconutDecember.PEJ5NativePlanHeader

namespace CoconutDecember.PEJ5NativePlanHeader

open PEJ5WindowMachineTime ScaleRoot
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode encode_value)
open PEJ5FramedRowAndCache (fractionOf fractionOf_positive fractionOf_value)
open I4 I10 J5 PEJ6QuadraticWindowGain
open PEJ6StandardOnlineTrajectory (standardBaseline)

namespace Formula

variable {a b : Word} {s t : RatE} {x y : ℚ}

def Represents (a b : Word) (e : RatE) (x : ℚ) : Prop :=
  0 < value (e.den.eval a b) ∧ number (e.num.eval a b) / number (e.den.eval a b) = x

theorem Represents.output (h : Represents a b s x) :
    0 < value (s.word a b).denominator ∧ (s.word a b).getValue = x := by
  refine ⟨h.1, ?_⟩
  simpa [RatE.word, number, PEJ3CacheRoundCodes.RationalWord.getValue,
    PEJ3BirthValueTape.decodeSigned, PEJ3BitDivision.signedWord] using h.2

theorem Represents.guard_eq (h : Represents a b s x) : s.guard a b = guardBits x := by
  have hd : 0 < number (s.den.eval a b) := by unfold number; exact_mod_cast h.1
  exact (RationalRoot.count_spec (s.num.eval a b) (s.den.eval a b) hd).2.1.trans (congrArg guardBits h.2)

def scalar (x : ℚ) : RatE :=
  ⟨.lit (fractionOf x).numerator.2, .lit (fractionOf x).denominator⟩

theorem scalar_ok (x : ℚ) (hx : 0 ≤ x) : Represents a b (scalar x) x := by
  refine ⟨fractionOf_positive x, ?_⟩
  exact (RationalRoot.magnitude (fractionOf x)).trans
    ((congrArg abs (fractionOf_value x)).trans (abs_of_nonneg hx))

def times (s t : RatE) : RatE :=
  ⟨.times s.num t.num, .times s.den t.den⟩

def plus (s t : RatE) : RatE :=
  ⟨.plus (.times s.num t.den) (.times t.num s.den), .times s.den t.den⟩

def reciprocal (s : RatE) : RatE := ⟨s.den, s.num⟩

theorem Represents.times_ok (hs : Represents a b s x) (ht : Represents a b t y) :
    Represents a b (times s t) (x*y) := by
  simp only [Represents, times, E.eval, PEJ3BitMultiply.mul_value]
  refine ⟨Nat.mul_pos hs.1 ht.1, ?_⟩
  rw [← hs.2, ← ht.2, div_mul_div_comm]
  simp [number, PEJ3BitMultiply.mul_value]

theorem Represents.plus_ok (hs : Represents a b s x) (ht : Represents a b t y) :
    Represents a b (plus s t) (x+y) := by
  have ps : 0 < number (s.den.eval a b) := by unfold number; exact_mod_cast hs.1
  have pt : 0 < number (t.den.eval a b) := by unfold number; exact_mod_cast ht.1
  simp only [Represents, plus, E.eval, PEJ3BitMultiply.mul_value]
  refine ⟨Nat.mul_pos hs.1 ht.1, ?_⟩
  rw [← hs.2, ← ht.2, div_add_div _ _ ps.ne' pt.ne']
  simp [number, PEJ3BitMultiply.mul_value, PEJ3BitAdd.add_value, mul_comm]

theorem Represents.inv_ok (hs : Represents a b s x) (hx : 0 < x) :
    Represents a b (reciprocal s) x⁻¹ := by
  have ps : 0 < number (s.den.eval a b) := by unfold number; exact_mod_cast hs.1
  have pos := (div_pos_iff_of_pos_right ps).mp (show 0 < number (s.num.eval a b) /
      number (s.den.eval a b) by rw [hs.2]; exact hx)
  refine ⟨?_, ?_⟩
  · unfold number at pos
    exact_mod_cast pos
  · change number (s.den.eval a b) / number (s.num.eval a b) = x⁻¹
    rw [← hs.2, inv_div]

/-- The leading tape denominator already incorporates the fixed denominator
of 1/C/M. Cancel only that fixed part to recover the actual row unit. -/
def unitExpr (C M : ℚ) : RatE :=
  ⟨.lit (fractionOf (1/C/M)).denominator, .den⟩

theorem unit_ok (C M : ℚ) (q : ℕ) :
    Represents a (ScaleReady.budget q C M).denominator (unitExpr C M) (rowUnit q) := by
  let den := (fractionOf (1/C/M)).denominator
  have pd : 0 < value den := fractionOf_positive _
  have pn : 0 < number den := by unfold number; exact_mod_cast pd
  change 0 < value (PEJ3FramedHeadBitTime.Precision.shift q den) ∧
    number den / number (PEJ3FramedHeadBitTime.Precision.shift q den) = _
  rw [PEJ3FramedHeadBitTime.Precision.shift_value, RationalRoot.shifted, rowUnit]
  exact ⟨Nat.mul_pos pd (by positivity), by rw [← div_div, div_self pn.ne']⟩

def index : RatE := ⟨.idx, .lit [true]⟩

theorem index_ok (i : ℕ) : Represents (encode i) b index (i : ℚ) := by
  simp [Represents, index, E.eval, number, encode_value, show value [true] = 1 by decide]

def total : {n : ℕ} → (Fin n → RatE) → RatE
  | 0, _ => scalar 0
  | n+1, f => plus (f 0) (total (fun k : Fin n => f k.succ))

theorem total_ok {n : ℕ} (f : Fin n → RatE) (v : Fin n → ℚ)
    (h : ∀ k, Represents a b (f k) (v k)) :
    Represents a b (total f) (∑ k, v k) := by
  induction n with
  | zero =>
    simpa [total] using (scalar_ok (a := a) (b := b) 0 le_rfl)
  | succ n ih =>
    rw [total, Fin.sum_univ_succ]
    exact (h 0).plus_ok (ih (fun k => f k.succ) (fun k => v k.succ) (fun k => h k.succ))

variable {d D : ℕ} {net : Fin D → LayerWeights d}

def vr (W : HeadWeights d) (r : RatE) :=
  plus (times (scalar (matrixBound W.WV)) r) (scalar (biasBound W.bV+1))

def qr (W : HeadWeights d) (r : RatE) :=
  plus (times (scalar (matrixBound W.WQ)) r) (scalar (biasBound W.bQ))

theorem vr_ok (W : HeadWeights d) (h : Represents a b s x) :
    Represents a b (vr W s) (W.bounds x).V := by
  simpa only [vr,HeadWeights.bounds,affineRadius,add_assoc] using
    ((scalar_ok _ (matrixBound_nonneg W.WV)).times_ok h).plus_ok
      (scalar_ok _ (add_nonneg (biasBound_nonneg W.bV) zero_le_one))

theorem qr_ok (W : HeadWeights d) (h : Represents a b s x) :
    Represents a b (qr W s) (W.bounds x).Q := by
  simpa only [qr,HeadWeights.bounds,affineRadius,add_zero] using
    ((scalar_ok _ (matrixBound_nonneg W.WQ)).times_ok h).plus_ok
      (scalar_ok _ (biasBound_nonneg W.bQ))

def factorExpr (W : LayerWeights d) (eps : ℚ) (r : RatE) : RatE :=
  let x := matrixBound W.W1
  let y := matrixBound W.W2
  let dot := total (fun k => times (vr (W.heads k) r) (qr (W.heads k) r))
  plus (times (scalar (2 * twoNormGain eps x y * matrixBound W.WO))
    (plus dot (scalar W.headCount))) (scalar (3 + max 1 (1/eps) * residualGain x y))

theorem factor_ok (W : LayerWeights d) (eps : ℚ) (he : 0 < eps) (h : Represents a b s x) :
    Represents a b (factorExpr W eps s) (W.factorM eps x) := by
  let H (k : Fin W.headCount) := (W.heads k).bounds x
  have hw := matrixBound_nonneg W.W1
  have hy := matrixBound_nonneg W.W2
  have ho := matrixBound_nonneg W.WO
  have hc : 0 ≤ 2 * twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) *
      matrixBound W.WO := by unfold twoNormGain residualGain; positivity
  have hb : 0 ≤ 3 + max 1 (1/eps) * residualGain (matrixBound W.W1) (matrixBound W.W2) := by
    unfold residualGain
    positivity
  have dot := total_ok (fun k => times (vr (W.heads k) s) (qr (W.heads k) s))
    (fun k => (H k).V * (H k).Q)
    (fun k => (vr_ok (W.heads k) h).times_ok (qr_ok (W.heads k) h))
  have alg : W.factorM eps x =
      2 * twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) * matrixBound W.WO *
        ((∑ k, (H k).V*(H k).Q) + W.headCount) +
        (3 + max 1 (1/eps)*residualGain (matrixBound W.W1) (matrixBound W.W2)) := by
    unfold LayerWeights.factorM upperM
    simp only [H,HeadBounds.G,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,mul_assoc,← Finset.mul_sum]
    ring
  rw [alg]
  exact ((scalar_ok _ hc).times_ok (dot.plus_ok (scalar_ok _ (Nat.cast_nonneg W.headCount)))).plus_ok
    (scalar_ok _ hb)

def growing (r : Fin D → ℚ) (l : Fin D) : RatE :=
  if l.val = 0 then times (scalar (r l)) (plus index (scalar 2)) else scalar (r l)

theorem growing_ok (r : Fin D → ℚ) (hr : ∀ l, 0 ≤ r l) (i : ℕ) (l : Fin D) :
    Represents (encode i) b (growing r l) (windowRadius r (i+1) l) := by
  by_cases z : l.val = 0
  · simp only [growing, windowRadius, z, if_true]
    rw [show (((i+1+1 : ℕ) : ℚ)) = (i : ℚ) + 2 by push_cast; ring]
    exact (scalar_ok _ (hr l)).times_ok ((index_ok i).plus_ok (scalar_ok 2 (by norm_num)))
  · simp only [growing, windowRadius, z, if_false]
    exact scalar_ok _ (hr l)

theorem max_le (a b : Word) (g : ℕ) (es : List RatE) (k : ℕ) :
    guardMax a b g es ≤ k ↔ g ≤ k ∧ ∀ e ∈ es, e.guard a b ≤ k := by
  induction es with
  | nil => simp [guardMax]
  | cons e es ih =>
    rw [guardMax, List.forall_mem_cons]
    constructor
    · intro h
      obtain ⟨hg,hs⟩ := ih.mp (by omega)
      exact ⟨hg, by omega, hs⟩
    · rintro ⟨hg,he,hs⟩
      have := ih.mpr ⟨hg,hs⟩
      omega

def guards (dmax : ℕ) (C : ℚ) (m : Fin D → RatE) :=
  List.ofFn (fun l => times (scalar (4*dmax*C)) (m l))

theorem guards_ok (dmax : ℕ) (C : ℚ) (m : Fin D → RatE) (M : Fin D → ℚ)
    (hc : 0 < C) (h : ∀ l, Represents a b (m l) (M l)) :
    (∀ e ∈ guards dmax C m, 0 < value (e.den.eval a b)) ∧
    guardMax a b 0 (guards dmax C m) = peGuard dmax C M := by
  have nonneg : 0 ≤ 4*(dmax:ℚ)*C := by positivity
  have each (l) := (scalar_ok _ nonneg).times_ok (h l)
  constructor
  · simp only [guards, List.mem_ofFn]
    rintro _ ⟨l,rfl⟩
    exact (each l).1
  have all (k : ℕ) : guardMax a b 0 (guards dmax C m) ≤ k ↔
      ∀ l, 4*dmax*C*M l ≤ (2:ℚ)^k := by
    rw [max_le, and_iff_right (Nat.zero_le k)]
    simp only [guards,List.mem_ofFn]
    constructor
    · intro ok l
      have t := ok _ ⟨l,rfl⟩
      rwa [(each l).guard_eq,guardBits_le_iff] at t
    · rintro ok _ ⟨l,rfl⟩
      rw [(each l).guard_eq,guardBits_le_iff]
      exact ok l
  apply le_antisymm
  · apply (all _).mpr
    intro l
    exact (mul_le_mul_of_nonneg_left (layer_le_max M l) nonneg).trans (guardBits_spec _)
  · rw [peGuard,guardBits_le_iff]
    by_cases zero : 4*(dmax:ℚ)*C = 0
    · rw [zero,zero_mul]; positivity
    have pp := lt_of_le_of_ne nonneg (Ne.symm zero)
    rw [mul_comm,← le_div_iff₀ pp]
    exact layerMax_le M (by positivity) (fun l => (le_div_iff₀ pp).mpr
      (by rw [mul_comm]; exact (all _).mp le_rfl l))

/-- The plan is closed except for the binary row and shifted denominator.
Its guard starts at the fixed NoPE value or takes the maximum over layers. -/
def fixedPlan (cfg : Recognizer net) (j : Fin D) (C₀ M₀ : ℚ) :
    Blueprint (net j).headCount :=
  let r : Fin D → ℚ := noPERadius cfg.embedding
  let C := modelEvalConstant net cfg.eps r
  let M := modelFactors net cfg.eps r
  ⟨noPEGuard cfg.dmax C M, [], times (unitExpr C₀ M₀) (scalar (1/C/M j)),
    fun h => vr ((net j).heads h) (scalar (r j))⟩

def variablePlan (cfg : Recognizer net) (j : Fin D) (r : Fin D → ℚ) :
    Blueprint (net j).headCount :=
  let C := modelEvalConstant net cfg.eps r
  let m := fun l => factorExpr (net l) cfg.eps (growing r l)
  ⟨0, guards cfg.dmax C m,
    times (times (unitExpr 1 1) (scalar (1/2/C))) (reciprocal (m j)),
    fun h => vr ((net j).heads h) (growing r j)⟩

def Correct (cfg : Recognizer net) (j : Fin D) (q : ℕ) (a b : Word)
    (p : Blueprint (net j).headCount) (pe : Bool) (R : Fin D → ℚ) : Prop :=
  let t := p.tau.word a b
  let v := fun h => (p.V h).word a b
  (∀ e ∈ p.guards, 0 < value (e.den.eval a b)) ∧
  (q + guardMax a b p.initial p.guards, t.getValue) =
    headWritePlan pe q cfg.dmax (modelEvalConstant net cfg.eps R)
      (modelFactors net cfg.eps R) j ∧
  0 < value t.denominator ∧ 0 < t.getValue ∧
  ∀ h, 0 < value (v h).denominator ∧ (v h).getValue = (((net j).heads h).bounds (R j)).V

theorem fixed_ok (cfg : Recognizer net) (j : Fin D) (q : ℕ) (a : Word)
    (C₀ M₀ : ℚ) (he : 0 < cfg.eps) :
    Correct cfg j q a (ScaleReady.budget q C₀ M₀).denominator
      (fixedPlan cfg j C₀ M₀) false (noPERadius cfg.embedding) := by
  let r : Fin D → ℚ := noPERadius cfg.embedding
  let C := modelEvalConstant net cfg.eps r
  let M := modelFactors net cfg.eps r
  let b := (ScaleReady.budget q C₀ M₀).denominator
  have hr (l : Fin D) : 0 ≤ r l :=
    (by positivity : (0 : ℚ) ≤ (d : ℚ) + 1).trans (normalizedRadius_le_noPERadius _ _)
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one (modelEvalConstant_ge_one _ _ _)
  have hm : 0 < M j := modelFactors_pos net cfg.eps r he.le hr j
  have ht : Represents a b (fixedPlan cfg j C₀ M₀).tau (noPEBudget q C (M j)) := by
    rw [show noPEBudget q C (M j) = rowUnit q * (1/C/M j) by
      unfold noPEBudget; simp only [div_eq_mul_inv]; ring]
    exact (unit_ok C₀ M₀ q).times_ok (scalar_ok (1/C/M j) (by positivity))
  have pos : 0 < noPEBudget q C (M j) := by unfold noPEBudget rowUnit; positivity
  obtain ⟨hd,hv⟩ := ht.output
  refine ⟨?_, ?_, hd, lt_of_lt_of_eq pos hv.symm, ?_⟩
  · simp [fixedPlan]
  · change (q + noPEGuard cfg.dmax C M, ((fixedPlan cfg j C₀ M₀).tau.word a b).getValue) =
      (q + noPEGuard cfg.dmax C M, noPEBudget q C (M j))
    rw [hv]
  · intro k
    exact (vr_ok ((net j).heads k) (scalar_ok _ (hr j))).output

theorem variable_ok (cfg : Recognizer net) (j : Fin D) (q i : ℕ) (r : Fin D → ℚ)
    (he : 0 < cfg.eps) (hr : ∀ l, 0 ≤ r l) :
    Correct cfg j q (encode i) (ScaleReady.budget q 1 1).denominator
      (variablePlan cfg j r) true (windowRadius r (i+1)) := by
  let R := windowRadius r (i+1)
  let C := modelEvalConstant net cfg.eps r
  let M := modelFactors net cfg.eps R
  let m := fun l => factorExpr (net l) cfg.eps (growing r l)
  let b := (ScaleReady.budget q 1 1).denominator
  have fixed : modelEvalConstant net cfg.eps R = C := by
    apply modelEvalConstant_eq_of_after_first
    intro l nz
    simp [R,windowRadius,Nat.ne_of_gt nz]
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one (modelEvalConstant_ge_one _ _ _)
  have hR (l) : 0 ≤ R l := by
    unfold R windowRadius
    split
    · exact mul_nonneg (hr _) (Nat.cast_nonneg _)
    · exact hr _
  have hm : 0 < M j := modelFactors_pos net cfg.eps R he.le hR j
  have h (l) : Represents (encode i) b (m l) (M l) :=
    factor_ok _ _ he (growing_ok r hr i l)
  obtain ⟨den,grid⟩ := guards_ok cfg.dmax C m M hc h
  have ht : Represents (encode i) b (variablePlan cfg j r).tau (peBudget q C (M j)) := by
    rw [show peBudget q C (M j) = rowUnit q * (1/2/C) * (M j)⁻¹ by
      unfold peBudget; simp only [div_eq_mul_inv]; ring]
    exact ((unit_ok 1 1 q).times_ok (scalar_ok (1/2/C) (by positivity))).times_ok
      ((h j).inv_ok hm)
  have pos : 0 < peBudget q C (M j) := by unfold peBudget rowUnit; positivity
  obtain ⟨hd,hv⟩ := ht.output
  refine ⟨den, ?_, hd, lt_of_lt_of_eq pos hv.symm, ?_⟩
  · change (q + guardMax (encode i) b 0 (guards cfg.dmax C m),
        ((variablePlan cfg j r).tau.word (encode i) b).getValue) =
      headWritePlan true q cfg.dmax (modelEvalConstant net cfg.eps R) M j
    rw [grid,hv,fixed]
    rfl
  · intro k
    exact (vr_ok ((net j).heads k) (growing_ok r hr i j)).output

end Formula

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}

/-- All coefficients are compiled from the network and the layer number.
The empty list selects the common embedding in the position baseline. -/
def blueprint (cfg : Recognizer net) (j : Fin D) : Blueprint (net j).headCount :=
  match cfg.encoding with
  | .none =>
    let f := Schedule145.Plan.divisors cfg (first cfg j)
    Formula.fixedPlan cfg j f.1 f.2
  | .geometric B =>
    Formula.variablePlan cfg j (standardBaseline (standardModel cfg []) B)

theorem blueprint_spec (cfg : Recognizer net) (j : Fin D) (w : List Bool) (i : ℕ)
    (hv : cfg.Valid) (he : 0 < cfg.eps) :
    let q := Schedule145.precision cfg.encoding w cfg.a (i+1)
    let a := PEJ3WeightEncode.encode i
    let b := (seed cfg j q).denominator
    let p := blueprint cfg j
    let t := p.tau.word a b
    let v := fun h => (p.V h).word a b
    (∀ e ∈ p.guards, 0 < PEJ3BitSubtract.value (e.den.eval a b)) ∧
    (q + guardMax a b p.initial p.guards, t.getValue) =
      PEJ5FramedRowAndCache.layerPlan net (radii cfg w i) j cfg.eps (position cfg w).pe
        cfg.a 1 (Schedule145.lengthArg cfg.encoding w) cfg.dmax i ∧
    0 < PEJ3BitSubtract.value t.denominator ∧ 0 < t.getValue ∧
    ∀ h, 0 < PEJ3BitSubtract.value (v h).denominator ∧
      (v h).getValue = (((net j).heads h).bounds (radii cfg w i j)).V := by
  dsimp only
  rw [PEJ5FramedRowAndCache.layerPlan, Schedule145.base_precision]
  generalize Schedule145.precision cfg.encoding w cfg.a (i+1) = q
  change Formula.Correct cfg j q (encode i) (seed cfg j q).denominator
    (blueprint cfg j) (position cfg w).pe (radii cfg w i)
  cases mode : cfg.encoding with
  | none =>
    let f := Schedule145.Plan.divisors cfg (first cfg j)
    simp only [blueprint,position,radii,mode]
    exact Formula.fixed_ok cfg j q (encode i) f.1 f.2 he
  | geometric B =>
    have hB : 1 < B := by simpa only [Recognizer.Valid,mode] using hv
    have hf : first cfg j = none := by simp only [first,mode]
    simp only [blueprint,position,radii,mode,seed,hf]
    exact Formula.variable_ok cfg j q i (standardBaseline (standardModel cfg []) B)
      he (GeometricClock.baseline_nonneg cfg B hB [])

end CoconutDecember.PEJ5NativePlanHeader

namespace CoconutDecember.PEJ5NativePlanHeader
open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot PEJ4NativeRoot PEJ4NativeRoot.Work
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode encode_value)
open PEJ6QuadraticWindowGain GeometricClock

variable {n d D : ℕ} {net : Fin D → I4.LayerWeights d}

def baseWidth (cfg : Recognizer net) (j : Fin D) :=
  (seed cfg j 0).denominator.length

theorem seed_length (cfg : Recognizer net) (j : Fin D) (q : ℕ) :
    (seed cfg j q).denominator.length = q + baseWidth cfg j := by
  simp only [baseWidth,seed,ScaleReady.budget,NoPEBudgetMachine.dyadicWord,
    PEJ3FramedHeadBitTime.Precision.shift_length,Nat.zero_add,Nat.add_comm]

def Blueprint.scale (p : Blueprint n) (base : ℕ) :=
  (Guards.factor p + p.sizeBound + 1) * (base + 6)

def Blueprint.rate (p : Blueprint n) (base : ℕ) :=
  (Guards.cost p + Lanes.cost p + 1200) * (p.scale base)^2

theorem clock_le (p : Blueprint n) (a b c : Word) (g base q R : ℕ)
    (h : a.length+b.length+c.length+1+g ≤ R)
    (len : b.length = q+base) :
    clock p a b c g base q ≤ (Guards.cost p + Lanes.cost p + 1200) * R^2 := by
  have hs := Nat.pow_le_pow_left (show a.length+b.length+1 ≤ R by omega) 2
  have ht := Nat.pow_le_pow_left (show c.length+g+1 ≤ R by omega) 2
  have hu := Nat.mul_le_mul_left (Guards.cost p) hs
  have hv := Nat.mul_le_mul_left (Lanes.cost p) hs
  have hr : R ≤ R^2 := by rw [sq]; exact Nat.le_mul_of_pos_left R (by omega)
  unfold clock
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem lane_fits (p : Blueprint n) (a b : Word) (h : Lane n) :
    LayerOutputResidual.Fits ((p.lane h).word a b)
      (p.sizeBound * (a.length+b.length+1)) := by
  have t : (p.lane h).sizeBound ≤ p.sizeBound :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (member_lane p h))
  have v := max_le_iff.mp t
  exact ⟨((p.lane h).num.eval_length a b).trans (Nat.mul_le_mul_right _ v.1),
    ((p.lane h).den.eval_length a b).trans (Nat.mul_le_mul_right _ v.2)⟩

/-- Use the actual padded widths, including the leading zeroes of the
first shifted budget. The rate and the multiplier depend only on the
network, the chosen layer and the position mode. -/
theorem charge (p : Blueprint n) (i J q Q base : ℕ) (b : Word)
    (hi : i < J) (hq : q ≤ Q) (len : b.length = q+base) :
    let a := encode i
    let c := encode q
    let g := guardMax a b p.initial p.guards
    let R := p.scale base * bits J Q
    clock p a b c g base q ≤ p.rate base * localWork J Q ∧
    q+g ≤ R ∧ c.length+g ≤ R ∧
    ∀ h, LayerOutputResidual.Fits ((p.lane h).word a b) R := by
  let a := encode i
  let c := encode q
  let g := guardMax a b p.initial p.guards
  let B := bits J Q
  let N := (base+6)*B
  let R := p.scale base * B
  have hp : 1 ≤ B := by unfold B bits; omega
  have la : a.length ≤ Nat.clog 2 (J+1)+1 :=
    RowPrecisionMachine.index_width ((show i ≤ J+1 by omega).trans
      (Nat.le_pow_clog (by decide : 1 < 2) _))
  have lc : c.length ≤ Q+1 := RowPrecisionMachine.index_width (hq.trans Nat.lt_two_pow_self.le)
  have hb : base ≤ base*B := Nat.le_mul_of_pos_right _ hp
  have hN : a.length+b.length+c.length+1 ≤ N := by
    unfold N
    rw [Nat.add_mul]
    have eq : B = 2+Q+Nat.clog 2 (J+1) := rfl
    omega
  have hg : g ≤ Guards.factor p*N :=
    (Guards.width p a b).trans (Nat.mul_le_mul_left _ (by omega))
  have hr : R = Guards.factor p*N + p.sizeBound*N + N := by
    unfold R Blueprint.scale N
    rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul,one_mul]
  have hh : a.length+b.length+c.length+1+g ≤ R := by omega
  have ht := clock_le p a b c g base q R hh len
  have hB : B^2 ≤ localWork J Q := by
    exact (Nat.pow_le_pow_right hp (show 2 ≤ 5 by decide)).trans
      ((Nat.le_mul_of_pos_left _ (show 0 < J by omega)).trans (Nat.le_add_right _ _))
  have sw : q+g ≤ R := by omega
  have zw : c.length+g ≤ R := by omega
  refine ⟨ht.trans ?_,sw,zw,?_⟩
  · unfold R
    rw [mul_pow,← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hB
  · intro h
    have hm : p.sizeBound * (a.length+b.length+1) ≤ R :=
      (Nat.mul_le_mul_left _ (show a.length+b.length+1 ≤ N by omega)).trans (by omega)
    have hw := lane_fits p a b h
    exact ⟨hw.1.trans hm,hw.2.trans hm⟩

end CoconutDecember.PEJ5NativePlanHeader

namespace CoconutDecember.PEJ5NativePlanHeader
open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot PEJ4NativeRoot PEJ4NativeRoot.Work
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode encode_value)
open PEJ6QuadraticWindowGain GeometricClock

variable {n d D : ℕ} {net : Fin D → I4.LayerWeights d}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- Two views of each fraction are returned at once. In particular the
single wire is not one of the signed fields, and grid has no separator. -/
def Pins {k : ℕ} (out : Mem (Reg n k)) (z : Word) (s : ℕ)
    (t : RationalWord) (v : Fin n → RationalWord) : Prop :=
  out .binary = z.map some ∧
  out .unary = Link.header s t none ∧
  (∀ b, out (.output none (some b)) = Link.header s t (some b)) ∧
  out (.output none none) = Active.word t ∧
  ∀ h, out (.output (some h) none) = Active.word (v h) ∧
    ∀ b, out (.output (some h) (some b)) = Static.signed (Static.splitWord (v h) b)

theorem target_pins {k : ℕ} (p : Blueprint n) (a b c z : Word) (s : ℕ) :
    Pins (target (k := k) p a b c z s) z s (p.tau.word a b) (fun h => (p.V h).word a b) :=
  ⟨rfl,rfl,fun _ => rfl,rfl,fun _ => ⟨rfl,fun _ => rfl⟩⟩

abbrev Registers (cfg : Recognizer net) (j : Fin D) :=
  Reg (net j).headCount (blueprint cfg j).space

def planCmd (cfg : Recognizer net) (j : Fin D) : Code (Registers cfg j) :=
  program (blueprint cfg j) (baseWidth cfg j)

def rowQ (cfg : Recognizer net) (w : List Bool) (i : ℕ) :=
  Schedule145.precision cfg.encoding w cfg.a (i+1)

def beginRow (cfg : Recognizer net) (j : Fin D) (w : List Bool) (i : ℕ) :
    Mem (Registers cfg j) :=
  let q := rowQ cfg w i
  source (encode i) (seed cfg j q).denominator (encode q)

def endRow (cfg : Recognizer net) (j : Fin D) (w : List Bool) (i : ℕ)
    (z : Word) (s : ℕ) : Mem (Registers cfg j) :=
  let q := rowQ cfg w i
  target (blueprint cfg j) (encode i) (seed cfg j q).denominator (encode q) z s

def Result (cfg : Recognizer net) (j : Fin D) (w : List Bool) (H i : ℕ)
    (z : Word) (s ticks : ℕ) (t : RationalWord) (v : Fin (net j).headCount → RationalWord) : Prop :=
  let p := blueprint cfg j
  let W := windowLength w H
  let Q := Schedule145.peak cfg.encoding w cfg.a H
  let bound := p.scale (baseWidth cfg j) * bits W Q
  ticks ≤ p.rate (baseWidth cfg j) * localWork W Q ∧
  value z = s ∧ z.length ≤ bound ∧ s ≤ bound ∧
  (s,t.getValue) = PEJ5FramedRowAndCache.layerPlan net (radii cfg w i) j cfg.eps
    (position cfg w).pe cfg.a 1 (Schedule145.lengthArg cfg.encoding w) cfg.dmax i ∧
  0 < value t.denominator ∧ 0 < t.getValue ∧ LayerOutputResidual.Fits t bound ∧
  (∀ h, 0 < value (v h).denominator ∧
    (v h).getValue = (((net j).heads h).bounds (radii cfg w i j)).V ∧
    LayerOutputResidual.Fits (v h) bound) ∧
  Pins (endRow cfg j w i z s) z s t v

/-- The first budget supplies its actual denominator, not a numerical
oracle. Both encodings share the execution proof. No D=0 call exists. -/
theorem planHeader_exec (cfg : Recognizer net) (j : Fin D) (w : List Bool) (H i : ℕ)
    (hv : cfg.Valid) (he : 0 < cfg.eps) (hi : i < windowLength w H) :
    ∃ z s ticks t v, Result cfg j w H i z s ticks t v ∧
      Exec (planCmd cfg j) (ready (beginRow cfg j w i)) (ready (endRow cfg j w i z s)) ticks := by
  let p := blueprint cfg j
  let a := encode i
  let q := rowQ cfg w i
  let b := (seed cfg j q).denominator
  let g := guardMax a b p.initial p.guards
  have hq : q ≤ Schedule145.peak cfg.encoding w cfg.a H :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left hi _)
  obtain ⟨pd,eq,td,tpos,vs⟩ := blueprint_spec cfg j w i hv he
  have len := seed_length cfg j q
  obtain ⟨z,hz,lz,ticks,ht,run⟩ :=
    program_run p a b (encode q) (baseWidth cfg j) q len pd
  rw [encode_value] at hz
  obtain ⟨rate,sw,zw,fw⟩ := charge p i _ q _ (baseWidth cfg j) b hi hq len
  refine ⟨z,q+g,ticks,p.tau.word a b,(fun h => (p.V h).word a b),?_,run⟩
  exact ⟨ht.trans rate,hz,lz.trans zw,sw,eq,td,tpos,fw none,
    fun h => ⟨(vs h).1,(vs h).2,fw (some h)⟩,target_pins p a b (encode q) z (q+g)⟩

end CoconutDecember.PEJ5NativePlanHeader

namespace CoconutDecember.PEJ5NativePlanHeader.Host

open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot PEJ4NativeRoot
open PEJ5WindowMachineTime.EntryMachine (Ports)
open MachineCost Schedule145

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

variable {n k dim D : ℕ} {net : Fin D → I4.LayerWeights dim}
variable {I W R Y C : Type}

private def locate (p : Work.Key (Reg n k) ↪ W) :
    Work.Key (Reg n k) → Ports (Bank.Aux net I W)
  | .inl .row => .inr (Bank.scheduler 6)
  | .inl .prec => .inr (Bank.scheduler 5)
  | .inl .payload => Bank.operands 1
  | j => Bank.work (p j)

private theorem locations (p : Work.Key (Reg n k) ↪ W) (j : Work.Key (Reg n k)) :
    j = .inl .row ∨ j = .inl .prec ∨ j = .inl .payload ∨
      (locate (net := net) (I := I) p j = Bank.work (p j) ∧
        ∀ i d q : Word, Work.ready (source i d q) j = []) := by
  rcases j with a | a
  · cases a with
    | row => exact .inl rfl
    | prec => exact .inr (.inl rfl)
    | payload => exact .inr (.inr (.inl rfl))
    | _ => exact .inr (.inr (.inr ⟨rfl,fun _ _ _ => rfl⟩))
  · exact .inr (.inr (.inr ⟨rfl,fun _ _ _ => rfl⟩))

/-- Only the three live inputs bypass the private work bank. -/
def hostPins (p : Work.Key (Reg n k) ↪ W) :
    Work.Key (Reg n k) ↪ Ports (Bank.Aux net I W) where
  toFun := locate p
  inj' := by
    intro x y eq
    rcases locations (net := net) (I := I) p x with rfl | rfl | rfl | ⟨hx,_⟩ <;>
      rcases locations (net := net) (I := I) p y with rfl | rfl | rfl | ⟨hy,_⟩
    all_goals try rw [hx] at eq
    all_goals try rw [hy] at eq
    all_goals first
      | rfl
      | exact p.injective (Bank.work.injective eq)
      | exact ((by decide : (6 : Fin 7) ≠ 5) (Sum.inl.inj (Sum.inr.inj eq))).elim
      | exact ((by decide : (5 : Fin 7) ≠ 6) (Sum.inl.inj (Sum.inr.inj eq))).elim
      | cases eq

theorem source_overlay (p : Work.Key (Reg n k) ↪ W) (m : Mem (Ports (Bank.Aux net I W)))
    (i d q : Word) (hq : m (.inr (Bank.scheduler 5)) = q.map some)
    (hi : m (.inr (Bank.scheduler 6)) = i.map some)
    (hden : m (Bank.operands 1) = d.map some)
    (free : ∀ j, m (Bank.work (p j)) = []) :
    overlay (hostPins p) m (Work.ready (source i d q)) = m := by
  have h : Work.ready (source i d q) = m ∘ hostPins p := by
    funext j
    rcases locations (net := net) (I := I) p j with rfl | rfl | rfl | ⟨place,empty⟩
    · exact hi.symm
    · exact hq.symm
    · exact hden.symm
    · change Work.ready (source i d q) j = m (locate p j)
      rw [place,empty,free]
  rw [h,overlay_self]

theorem outside (p : Work.Key (Reg n k) ↪ W) (m : Mem (Ports (Bank.Aux net I W)))
    (out : Mem (Reg n k)) (sameQ : out .prec = m (.inr (Bank.scheduler 5)))
    (sameI : out .row = m (.inr (Bank.scheduler 6)))
    (sameD : out .payload = m (Bank.operands 1))
    (l : Ports (Bank.Aux net I W)) (away : ∀ j, Bank.work (p j) ≠ l) :
    overlay (hostPins p) m (Work.ready out) l = m l := by
  by_cases h : ∃ j, hostPins (net := net) (I := I) p j = l
  · obtain ⟨j,rfl⟩ := h
    rw [overlay_at]
    rcases locations (net := net) (I := I) p j with rfl | rfl | rfl | ⟨place,_⟩
    · exact sameI
    · exact sameQ
    · exact sameD
    · exact (away j place.symm).elim
  · exact overlay_away _ _ _ fun j eq => h ⟨j,eq⟩

def instructions (p : Work.Key (Reg n k) ↪ W) (c : Work.Code (Reg n k))
    (tags : Fin c.span ↪ Y) (ret : Driver.Addr (Driver.Loop (Plan.Stage D (R ⊕ Y)))) :
    Fin c.span → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y)))
      (Driver.CellStore C) :=
  Cmd.block (hostPins p) c (fun j => Bank.layer (tags j)) ret

variable [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
    [Fintype R] [Fintype Y] [Fintype C]

variable (cfg : Recognizer net) (entry : R) (resume : Option (Fin D) → Y)
    (init : Driver.CellStore C) (test : Driver.CellStore C → Bool)
    (pos : R → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))
    (layer : Y → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))

/-- Execute on the original scheduler bank without seeding a second copy of the row,
precision or denominator. The return preserves every port outside the allocated work
area, including the three live sources, the position result and every cache. -/
theorem installed_runs (p : Work.Key (Reg n k) ↪ W) (c : Work.Code (Reg n k))
    (tags : Fin c.span ↪ Y) (ret : Driver.Addr (Driver.Loop (Plan.Stage D (R ⊕ Y))))
    (hcode : ∀ j, layer (tags j) = instructions p c tags ret j)
    (m : Mem (Ports (Bank.Aux net I W))) (saved : Driver.CellStore C)
    {i d q : Word} {out : Mem (Reg n k)} {ticks : ℕ}
    (hexec : Exec c (Work.ready (source i d q)) (Work.ready out) ticks)
    (hq : m (.inr (Bank.scheduler 5)) = q.map some)
    (hi : m (.inr (Bank.scheduler 6)) = i.map some)
    (hden : m (Bank.operands 1) = d.map some)
    (free : ∀ j, m (Bank.work (p j)) = [])
    (keep : out .prec = q.map some ∧ out .row = i.map some ∧ out .payload = d.map some) :
    let returned := overlay (hostPins p) m (Work.ready out)
    Runs (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).step
      ⟨some (Bank.layer (D := D) (R := R) (tags ⟨0,c.span_pos⟩)),(none,saved),m⟩
      ⟨some ret,(none,saved),returned⟩ ticks ∧
    ∀ l, (∀ j, Bank.work (p j) ≠ l) → returned l = m l := by
  have h := Cmd.block_runs (A := Bank.Aux net I W) (hostPins p)
    (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).m
    m saved hexec (fun j => Bank.layer (tags j)) ret (fun j =>
      (Bank.layer_code cfg entry resume init test pos layer (tags j)).trans (hcode j))
  unfold Cmd.atPC at h
  rw [source_overlay p m i d q hq hi hden free] at h
  exact ⟨h,outside p m out (keep.1.trans hq.symm) (keep.2.1.trans hi.symm)
    (keep.2.2.trans hden.symm)⟩

end CoconutDecember.PEJ5NativePlanHeader.Host

namespace CoconutDecember.PEJ5NativePlanHeader
open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot PEJ4NativeRoot PEJ4NativeRoot.Work
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode encode_value)
open PEJ6QuadraticWindowGain GeometricClock

variable {n d D : ℕ} {net : Fin D → I4.LayerWeights d}

open PEJ5WindowMachineTime.EntryMachine (Ports)
open MachineCost Schedule145
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {I W R Y C : Type}
variable [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
    [Fintype R] [Fintype Y] [Fintype C]

variable (cfg : Recognizer net) (entry : R) (resume : Option (Fin D) → Y)
    (init : Driver.CellStore C) (test : Driver.CellStore C → Bool)
    (pos : R → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))
    (layer : Y → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))

/-- Caller interface on the very same table. The caller assigns fresh
work slots, disjoint in particular from its left KV stacks. E0 and E2
are unrestricted, including their old tails. Neither is ever rewritten. -/
theorem planHeader_runs (j : Fin D) (w : List Bool) (H i : ℕ)
    (hv : cfg.Valid) (he : 0 < cfg.eps) (hi : i < windowLength w H)
    (p : Work.Key (Registers cfg j) ↪ W) (tags : Fin (planCmd cfg j).span ↪ Y)
    (ret : Driver.Addr (Driver.Loop (Plan.Stage D (R ⊕ Y))))
    (hcode : ∀ a, layer (tags a) = Host.instructions p (planCmd cfg j) tags ret a)
    (m : Mem (Ports (Bank.Aux net I W))) (saved : Driver.CellStore C)
    (hq : m (.inr (Bank.scheduler 5)) = (encode (rowQ cfg w i)).map some)
    (hrow : m (.inr (Bank.scheduler 6)) = (encode i).map some)
    (hd : m (Bank.operands 1) = (seed cfg j (rowQ cfg w i)).denominator.map some)
    (free : ∀ a, m (Bank.work (p a)) = []) :
    ∃ z s ticks t v, Result cfg j w H i z s ticks t v ∧
      let returned := overlay (Host.hostPins p) m (ready (endRow cfg j w i z s))
      Runs (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).step
        ⟨some (Bank.layer (D := D) (R := R) (tags ⟨0,(planCmd cfg j).span_pos⟩)),(none,saved),m⟩
        ⟨some ret,(none,saved),returned⟩ ticks ∧
      (∀ l, (∀ a, Bank.work (p a) ≠ l) → returned l = m l) ∧
      (∀ a, returned (Host.hostPins p a) = ready (endRow cfg j w i z s) a) := by
  obtain ⟨z,s,ticks,t,v,ok,exec⟩ := planHeader_exec cfg j w H i hv he hi
  have step := Host.installed_runs cfg entry resume init test pos layer p (planCmd cfg j)
    tags ret hcode m saved exec hq hrow hd free ⟨rfl,rfl,rfl⟩
  exact ⟨z,s,ticks,t,v,ok,step.1,step.2,fun _ => overlay_at _ _ _ _⟩

end CoconutDecember.PEJ5NativePlanHeader

namespace CoconutDecember.PEJ5NativePlanHeader
open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot PEJ4NativeRoot PEJ4NativeRoot.Work
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode encode_value)
open PEJ6QuadraticWindowGain GeometricClock

variable {n d D : ℕ} {net : Fin D → I4.LayerWeights d}

open PEJ5WindowMachineTime.EntryMachine (Ports)
open Schedule145

/-- Lengths of the actual two signed tapes and of the additional
single-frame copy, with sign and terminator counted in each field. -/
theorem lane_width {t : RationalWord} {B : ℕ} (ht : LayerOutputResidual.Fits t B) :
    (laneFields t none).length ≤ 2*B+4 ∧
    ∀ b, (laneFields t (some b)).length ≤ B+2 := by
  obtain ⟨hx,hy⟩ := ht
  constructor
  · simp [laneFields,Active.word_eq,field]; omega
  · intro b
    cases b <;> simp [laneFields,Static.signed,Static.splitWord,field] <;> omega

/-- Project directly through the caller's work injection. No scheduler
port or temporary slot is used to pass an answer to the next block. -/
theorem work_pins {I W : Type} {k : ℕ} (p : Work.Key (Reg n k) ↪ W)
    (m : Mem (Ports (Bank.Aux net I W))) (out : Mem (Reg n k))
    {z : Word} {s : ℕ} {t : RationalWord} {v : Fin n → RationalWord}
    (h : Pins out z s t v) :
    let returned := overlay (Host.hostPins p) m (ready out)
    Pins (fun r => returned (Bank.work (p (arg r)))) z s t v := by
  have read := fun r => overlay_at (Host.hostPins p) m (ready out) (arg r)
  obtain ⟨hz,hs,ht,hw,hv⟩ := h
  exact ⟨(read .binary).trans hz,(read .unary).trans hs,
    fun b => (read (.output none (some b))).trans (ht b),
    (read (.output none none)).trans hw,fun a =>
      ⟨(read (.output (some a) none)).trans (hv a).1,
        fun b => (read (.output (some a) (some b))).trans ((hv a).2 b)⟩⟩

end CoconutDecember.PEJ5NativePlanHeader
