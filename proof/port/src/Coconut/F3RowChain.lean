import Coconut.G5AfterTable

namespace Coconut.F3RowChain
open F3CoefficientRun
open ExecutedPrice.RealClock
open ProductCell (Word)
open Inlet (Tape)
open ComputedMomentAccumulator (Records)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-! Per-row cuts on the same deterministic interpreter and the same
actual run. The clocks are sampled at row heads only. Within each row
they are related by the measured cost, without interpolating ticks. -/
section Clock
variable {A N : ℕ} {hit : ℕ → ℕ → ℕ → Prop} {live head : ℕ → Prop}
    {L E : ℕ → ℕ}

structure Schedule (A : ℕ) (hit : ℕ → ℕ → ℕ → Prop) (live head : ℕ → Prop)
    (L E : ℕ → ℕ) (N : ℕ) : Prop where
  zero : L 0=0 ∧ E 0=0
  row : ∀ i ≤ N, hit i (L i) (E i)
  edge : ∀ i < N, L i < L (i+1) ∧ E i < E (i+1) ∧
    E (i+1)-E i ≤ A*(L (i+1)-L i)
  during : ∀ i < N, ∀ t, E i ≤ t → t < E (i+1) →
    live t ∧ (E i < t → ¬head t)

theorem schedule (start : hit 0 0 0)
    (go : ∀ i < N, ∀ l e, hit i l e →
      ∃ d u, 0 < d ∧ 0 < u ∧ u ≤ A*d ∧ hit (i+1) (l+d) (e+u) ∧
        ∀ j < u, live (e+j) ∧ (0 < j → ¬head (e+j))) :
    ∃ L E, Schedule A hit live head L E N := by
  suffices ∀ n ≤ N, ∃ L E, Schedule A hit live head L E n from this N le_rfl
  intro n
  induction n with
  | zero =>
    exact fun _ => ⟨fun _ => 0,fun _ => 0,⟨rfl,rfl⟩,by
      intro i h; obtain rfl := Nat.eq_zero_of_le_zero h; exact start,by simp,by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨l,e,h⟩ := ih (by omega)
    obtain ⟨d,u,pos,hpos,le,stop,run⟩ := go n hn _ _ (h.row n le_rfl)
    let a i := if i ≤ n then l i else l n+d
    let b i := if i ≤ n then e i else e n+u
    have left (i) (hi : i ≤ n) : a i=l i := if_pos hi
    have right (i) (hi : i ≤ n) : b i=e i := if_pos hi
    have al : a (n+1)=l n+d := if_neg (by omega)
    have bl : b (n+1)=e n+u := if_neg (by omega)
    refine ⟨a,b,⟨(left 0 (by omega)).trans h.zero.1,(right 0 (by omega)).trans h.zero.2⟩,?_,?_,?_⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl|lt
      · rw [al,bl]; exact stop
      rw [left i (by omega),right i (by omega)]
      exact h.row i (by omega)
    · intro i hi
      have lo : i ≤ n := by omega
      rw [left i lo,right i lo]
      rcases lo.eq_or_lt with rfl|lt
      · rw [al,bl,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
        exact ⟨by omega,by omega,le⟩
      rw [left _ lt,right _ lt]
      exact h.edge i lt
    · intro i hi t low high
      have lo : i ≤ n := by omega
      rw [right i lo] at low ⊢
      rcases lo.eq_or_lt with rfl|lt
      · rw [bl] at high
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le low
        obtain ⟨v,w⟩ := run j (by omega)
        exact ⟨v,fun hj => w (by omega)⟩
      rw [right _ lt] at high
      exact h.during _ lt _ low high

theorem Schedule.total (s : Schedule A hit live head L E N) {j : ℕ} (h : j ≤ N) :
    j ≤ L j ∧ j ≤ E j ∧ E j ≤ A*L j := by
  induction j with
  | zero => simp [s.zero.1,s.zero.2]
  | succ i ih =>
    obtain ⟨a,b,c⟩ := ih (by omega)
    obtain ⟨d,e,f⟩ := s.edge i h
    rw [Nat.mul_sub] at f
    have g := Nat.mul_le_mul_left A d.le
    omega

theorem Schedule.between (s : Schedule A hit live head L E N)
    {j t : ℕ} (h : j ≤ N) (lt : t < E j) :
    ∃ i < j, E i ≤ t ∧ t < E (i+1) ∧ live t ∧ (head t → t=E i) := by
  induction j with
  | zero => rw [s.zero.2] at lt; omega
  | succ j ih =>
    by_cases lo : t < E j
    · obtain ⟨i,hi,g⟩ := ih (by omega) lo
      exact ⟨i,by omega,g⟩
    obtain ⟨l,a⟩ := s.during j h t (by omega) lt
    refine ⟨j,by omega,by omega,lt,l,?_⟩
    intro hd
    by_contra ne
    exact a (by omega) hd

theorem Schedule.first (s : Schedule A hit live head L E N) (read : ℕ → ℕ)
    (seen : ∀ j ≤ N, head (E j) ∧ read (E j) = 2*j)
    {j : ℕ} (hj : j ≤ N) :
    head (E j) ∧ read (E j)=2*j ∧
      ∀ t < E j, live t ∧ (head t → read t < 2*j) := by
  obtain ⟨h,k⟩ := seen _ hj
  refine ⟨h,k,?_⟩
  intro t lt
  obtain ⟨i,le,_,_,l,e⟩ := s.between hj lt
  refine ⟨l,fun f => ?_⟩
  rw [e f,(seen i (by omega)).2]
  omega
end Clock

end
end Coconut.F3RowChain

namespace Coconut.F3RowChain
open F3CoefficientRun
open ExecutedPrice.RealClock
open ProductCell (Word)
open Inlet (Tape)
open ComputedMomentAccumulator (Records)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-- A physical observation at a row boundary. The measure is the
length of the actual marks, not a row number supplied by a caller. -/
structure Site (β : Type) where
  next : β → β
  safe : β → Prop
  head : β → Prop
  read : β → ℕ
  matchesRow : FactorLoop.PC → Bool → Word → Word → β → Prop
  observe : ∀ {u s x k b}, matchesRow u s x k b → head b ∧ read b=k.length

def call (p : ℕ) (eps K : ℚ) (a : Tape) (u : FactorLoop.PC) (s : Bool) (x k : Word) :
    Control (Link (Resident.Stage p eps K)) := .call (.pull (.rows (.rows a u))) s x k

def drive (p : ℕ) (eps K : ℚ) := step (link (Resident.fetch p eps K))

variable {β : Type} {m : ℕ} {R : Records (m+1)}
variable (d : Site β) (p : ℕ) (eps K : ℚ) (S : FactorLoop.Spelling R)
   (q : Tape) (cells : List Word) (B : ℕ)

def Hit (u₀ : FactorLoop.PC) (b₀ : β) (j l e : ℕ) :=
  ∃ u s x k, FactorLoop.Inv S q cells j u ∧
    List.length k=2*j ∧ List.length x ≤ B+3*j ∧
    (drive p eps K)^[l] (call p eps K (Supply.accFrame p (m+1)) u₀ false [] []) =
      call p eps K (Supply.accFrame p (m+1)) u s x k ∧
    d.matchesRow u s x k (d.next^[e] b₀)

/-- This is the only single-row interface needed for the fold. The
producer's real walk and FactorsAt are supplied *to* the implementation. -/
def One (r w A : ℕ) :=
  ∀ (j : Fin (m+1)) (u v u' : FactorLoop.PC) (f : Factors) (n : ℕ)
    (s : Bool) (x k : Word) (b : β),
    FactorLoop.Inv S q cells j.val u → FactorLoop.Inv S q cells (j.val+1) u' →
    Walk FactorLoop.fetch u n v → FactorLoop.fetch v=.pair u' f → FactorsAt R r w j f →
    k.length=2*j.val → x.length ≤ B+3*j.val → d.matchesRow u s x k b →
    ∃ (l e : ℕ) (z : Bool) (y : Word),
      0 < l ∧ 0 < e ∧ e ≤ A*l ∧ y.length ≤ B+3*(j.val+1) ∧
      (drive p eps K)^[l] (call p eps K (Supply.accFrame p (m+1)) u s x k) =
        call p eps K (Supply.accFrame p (m+1)) u' z y (nextMarks k) ∧
      d.matchesRow u' z y (nextMarks k) (d.next^[e] b) ∧
      ∀ i < e, d.safe (d.next^[i] b) ∧ (0 < i → ¬d.head (d.next^[i] b))

def Rows (u₀ : FactorLoop.PC) (b₀ : β) (A : ℕ) (L E : ℕ → ℕ) :=
  Schedule A (Hit d p eps K S q cells B u₀ b₀)
    (fun i => d.safe (d.next^[i] b₀)) (fun i => d.head (d.next^[i] b₀)) L E (m+1)

variable {d p eps K S q cells B} {A r w prep : ℕ}
  {u₀ : FactorLoop.PC} {b₀ : β} {L E : ℕ → ℕ}

theorem fold (src : FactorSource R r w prep FactorLoop.fetch
    (FactorLoop.Inv S q cells) (FactorLoop.free (m+1) q))
    (one : One d p eps K S q cells B r w A)
    (init : FactorLoop.Inv S q cells 0 u₀)
    (first : d.matchesRow u₀ false [] [] b₀) :
    ∃ L E, Rows d p eps K S q cells B u₀ b₀ A L E := by
  apply schedule
  · exact ⟨u₀,false,[],[],init,rfl,Nat.zero_le _,rfl,first⟩
  rintro i hi l e ⟨u,s,x,k,inv,len,width,atLogic,atReal⟩
  let j : Fin (m+1) := ⟨i,hi⟩
  obtain ⟨n,v,u',f,walk,_,send,facts,after⟩ := src.pair j u inv
  obtain ⟨g,h,z,y,pg,ph,paid,small,logic,real,pre⟩ :=
    one j u v u' f n s x k _ inv after walk send facts len width atReal
  refine ⟨g,h,pg,ph,paid,⟨u',z,y,nextMarks k,after,?_,small,?_,?_⟩,?_⟩
  · simp only [nextMarks,List.length_cons,List.length_reverse,len]
    omega
  · rw [Nat.add_comm l,Function.iterate_add_apply,atLogic]
    exact logic
  · rw [Nat.add_comm e,Function.iterate_add_apply]
    exact real
  · intro t ht
    rw [Nat.add_comm e,Function.iterate_add_apply]
    exact pre t ht

theorem Rows.arrival (g : Rows d p eps K S q cells B u₀ b₀ A L E)
    {j : ℕ} (h : j ≤ m+1) :
    d.head (d.next^[E j] b₀) ∧ d.read (d.next^[E j] b₀)=2*j ∧
    ∀ t < E j, d.safe (d.next^[t] b₀) ∧
      (d.head (d.next^[t] b₀) → d.read (d.next^[t] b₀) < 2*j) := by
  apply Schedule.first g (fun t => d.read (d.next^[t] b₀)) _ h
  intro i hi
  obtain ⟨_,_,_,_,_,len,_,_,atReal⟩ := Schedule.row g i hi
  exact ⟨(d.observe atReal).1,(d.observe atReal).2.trans len⟩

def last (S : FactorLoop.Spelling R) (q : Tape) (cells : List Word) :=
  FactorLoop.PC.head (FactorLoop.constants (m+1) q)
    (FactorLoop.cursor S cells (List.ofFn (fun i : Fin (m+1) => i)) [])

theorem at_last {u : FactorLoop.PC} (h : FactorLoop.Inv S q cells (m+1) u) :
    u = last S q cells := by
  obtain ⟨l,r,eq,len,rfl⟩ := h
  have hr := congrArg List.length eq
  simp only [List.length_append,List.length_ofFn] at hr
  have empty : r=[] := List.length_eq_zero_iff.mp (by omega)
  subst r
  rw [List.append_nil] at eq
  subst l
  rfl

theorem Rows.endpoints (g : Rows d p eps K S q cells B u₀ b₀ A L E) :
    let n := m+1
    let a := Supply.accFrame p n
    let l := L n
    let e := E n
    n ≤ l ∧ n ≤ e ∧ e ≤ A*l ∧
    ∃ (z : Bool) (x k : Word), k.length=2*n ∧ x.length ≤ B+3*n ∧
      (drive p eps K)^[l] (call p eps K a u₀ false [] []) = call p eps K a (last S q cells) z x k ∧
      d.matchesRow (last S q cells) z x k (d.next^[e] b₀) ∧
      ∀ i < e, d.safe (d.next^[i] b₀) ∧
        (d.head (d.next^[i] b₀) → d.read (d.next^[i] b₀) < 2*n) := by
  intro n a l e
  obtain ⟨hl,he,fee⟩ := Schedule.total g le_rfl
  obtain ⟨u,z,x,k,inv,len,width,logic,real⟩ := Schedule.row g _ le_rfl
  rw [at_last inv] at logic real
  exact ⟨hl,he,fee,z,x,k,len,width,logic,real,(g.arrival le_rfl).2.2⟩

end
end Coconut.F3RowChain

namespace Coconut.F3RowChain
open F3CoefficientRun
open ExecutedPrice.RealClock
open ProductCell (Word)
open Inlet (Tape)
open ComputedMomentAccumulator (Records)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {β : Type} {d : Site β} {A n p N l h v t e : ℕ} {eps K : ℚ}
    {u a u' : FactorLoop.PC} {s z : Bool} {x k y : Word} {b c : β}

/-- Lift the producer's pair request to the exact interpreter used in
the terminal delivery. This is the fetch equation used by Dual.pair. -/
theorem request {f : Factors} (hit : FactorLoop.fetch a = .pair u' f) (acc : Tape) :
    Resident.fetch p eps K (.rows (.rows acc a)) = .pair (.rows (.rows acc u')) f := by
  simp [Resident.fetch,Supply.fetch,hit]

theorem advance_walk (walk : Walk FactorLoop.fetch u n a) (acc : Tape) :
    (drive p eps K)^[n] (call p eps K acc u s x k) = call p eps K acc a s x k := by
  induction walk with
  | refl => rfl
  | next eq _ ih =>
    rw [Function.iterate_succ_apply]
    unfold call drive at *
    simp only [step,link,Resident.fetch,Supply.fetch,eq]
    exact ih

/-- The producer has already issued the pair request. Count it only on
the producer side of the physical clock and only on the Dual side of
the logical clock. Here h denotes the transfer length including its
last instruction and t the full measured suffix after dispatch. -/
theorem join_fee (rate : 17 ≤ A) (prep : e ≤ A*(n+1))
    (tail : t ≤ 17*l+(h+(12*v+1))) :
    e+t ≤ A*(n+(l+h+1+(v+1))) := by
  have cap := Nat.mul_le_mul_right (l+h+(v+1)) rate
  rw [show n+(l+h+1+(v+1)) = (n+1)+(l+h+(v+1)) by omega,Nat.mul_add]
  omega

/-- Apply at the actual state reached after dispatch. The first strictly
internal position of the second prefix is its step zero. -/
theorem row_of_dual {B j : ℕ}
    (walk : Walk FactorLoop.fetch u n a) (rate : 17 ≤ A)
    (positive : 0 < e) (prep : e ≤ A*(n+1))
    (dispatch : d.next^[e] b = c)
    (before : ∀ i < e, d.safe (d.next^[i] b) ∧ (0 < i → ¬d.head (d.next^[i] b)))
    (logical : (drive p eps K)^[l+h+1+(v+1)] (call p eps K (Supply.accFrame p N) a s x k) =
      call p eps K (Supply.accFrame p N) u' z y (nextMarks k))
    (width : y.length ≤ B+3*(j+1)) (tail : t ≤ 17*l+(h+(12*v+1)))
    (last : d.matchesRow u' z y (nextMarks k) (d.next^[t] c))
    (after : ∀ i < t, d.safe (d.next^[i] c) ∧ ¬d.head (d.next^[i] c)) :
    ∃ (l' e' : ℕ) (z' : Bool) (y' : Word),
      0 < l' ∧ 0 < e' ∧ e' ≤ A*l' ∧ y'.length ≤ B+3*(j+1) ∧
      (drive p eps K)^[l'] (call p eps K (Supply.accFrame p N) u s x k) =
        call p eps K (Supply.accFrame p N) u' z' y' (nextMarks k) ∧
      d.matchesRow u' z' y' (nextMarks k) (d.next^[e'] b) ∧
      ∀ i < e', d.safe (d.next^[i] b) ∧ (0 < i → ¬d.head (d.next^[i] b)) := by
  have add (i : ℕ) : d.next^[e+i] b = d.next^[i] c := by
    rw [Nat.add_comm,Function.iterate_add_apply,dispatch]
  refine ⟨n+(l+h+1+(v+1)),e+t,z,y,by omega,by omega,join_fee rate prep tail,width,?_,?_,?_⟩
  · rw [Nat.add_comm n,Function.iterate_add_apply,advance_walk walk]
    exact logical
  · rw [add]
    exact last
  intro i hi
  by_cases low : i < e
  · exact before i low
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt low)
  rw [add]
  obtain ⟨ok,skip⟩ := after r (by omega)
  exact ⟨ok,fun _ => skip⟩

end
end Coconut.F3RowChain

namespace Coconut.F3RowChain
open F3CoefficientRun
open ExecutedPrice.RealClock
open ProductCell (Word)
open Inlet (Tape)
open ComputedMomentAccumulator (Records)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open GeneratedLoaderMomentRecords (records)
open ParameterEvaluationPrecision (weightBits)
open D3MomentRecordTape.Configured (Inputs)
open ProductSweep (tape Mirrors Width)
open IntegerProductTable (execute)
open F4ReciprocalBitStream (frame)

variable {β : Type} {m p A B : ℕ} {eps K : ℚ} {d : Site β}
  {b₀ : β} {q : Tape} {cells : List Word}

/-- Use precisely the table and the D.3 bank at Product.on_bank's cut.
There is no new generation of the coefficient cells or the delivery time. -/
theorem from_table (L : BosRead.Layout p) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    {bank : D3MomentRecordTape.Configured.Bank} (loaded : Inputs bank p (m+1))
    (r : Fin (m+1)) (round : Stack.encode q = Stack.encode (ReadDepth.tally r))
    (count : cells.length=m+1+1)
    (wide : Width (ProductPass.span ((records p eps K m).nodeBits+1) (m+1)) cells)
    (corr : Mirrors cells (execute (records p eps K m).nodeBits
        (Array.ofFn (records p eps K m).nodes)).2.1) :
    let n := m+1
    let R := records p eps K m
    let S := Supply.spelling L he hk m
    let port := (RecordRun.pins p eps K).output (D3MomentRecordTape.terminal p eps K n bank.c0)
    let u₀ := FactorLoop.load (FactorLoop.constants n q) port (tape cells)
    let w := Supply.width p n (R.nodeBits+1) r
    One d p eps K S q cells B r w A →
    d.matchesRow u₀ false [] [] b₀ →
    ∃ l e, Rows d p eps K S q cells B u₀ b₀ A l e := by
  intro n R S port u₀ w one start
  have hy (j : Fin n) : R.weightBits j ≤ weightBits p n+2 := by
    rw [← S.ylen]
    simp [S,Supply.spelling,D3MomentRecordTape.ys,D3MomentRecordTape.digits_length,n]
  have src := FactorLoop.source S q cells r _ hy round count wide corr
  exact fold src one (Supply.initial L he hk loaded q cells) start

variable {R : Records (m+1)} {S : FactorLoop.Spelling R}
  {u₀ : FactorLoop.PC} {L E : ℕ → ℕ}

def original (S : FactorLoop.Spelling R) :=
  ProductPass.source ((List.ofFn (fun i : Fin (m+1) => i)).reverse.map S.node)

def clear (S : FactorLoop.Spelling R) (p : ℕ) (q : Tape) (cells : List Word) : Supply.PC :=
  .rows (Supply.accFrame p (m+1))
    (.clear (FactorLoop.constants (m+1) q) (frame R.nodeBits.bits.reverse)
      (original S) (tape cells))

def ready (p n : ℕ) (eps K : ℚ) (q : Tape) (s : Bool) (x k : Word) :
    Control (Link (Resident.Stage p eps K)) :=
  .call (.pull (.rows (Supply.final p n q))) s x k

theorem clear_run {i : ℕ}
    (g : Walk Supply.fetch (clear S p q cells) i (Supply.final p (m+1) q))
    (z : Bool) (x k : Word) :
    (drive p eps K)^[i+1] (call p eps K (Supply.accFrame p (m+1)) (last S q cells) z x k) =
      ready p (m+1) eps K q z x k := by
  have go {u v : Resident.Stage p eps K} {j : ℕ} (h : Walk (Resident.fetch p eps K) u j v) :
      (drive p eps K)^[j] (.call (.pull u) z x k) = .call (.pull v) z x k := by
    induction h with
    | refl => rfl
    | next e _ ih =>
      rw [Function.iterate_succ_apply]
      unfold drive at *
      rw [step,link,e]
      exact ih
  exact go (.next rfl (Resident.rows_walk g))

/-- The empty branch is executed once. It is distinct from the clear
loop's first tick and from the release following its final tick. -/
def Close (d : Site β) (p : ℕ) (S : FactorLoop.Spelling R) (q : Tape)
    (cells : List Word) (exit : Bool → Word → Word → β → Prop) :=
  ∀ (z : Bool) (x k : Word) (b : β),
    k.length = 2*(m+1) → d.matchesRow (last S q cells) z x k b →
    ∃ i t, Walk Supply.fetch (clear S p q cells) i (Supply.final p (m+1) q) ∧
      t ≤ 2*i ∧ exit z x k (d.next^[t] (d.next b)) ∧
      d.safe b ∧ ∀ j < t, d.safe (d.next^[j] (d.next b))

structure Reached (d : Site β) (p n : ℕ) (eps K : ℚ) (q : Tape)
    (u₀ : FactorLoop.PC) (b₀ : β) (exit : Bool → Word → Word → β → Prop)
    (A l e : ℕ) (z : Bool) (x k : Word) : Prop where
  length : k.length=2*n
  logical : (drive p eps K)^[l] (call p eps K (Supply.accFrame p n) u₀ false [] []) =
    ready p n eps K q z x k
  result : exit z x k (d.next^[e] b₀)
  earlier : ∀ i < e, d.safe (d.next^[i] b₀)
  elapsed : 0 < e ∧ e ≤ A*l

theorem Rows.finish {exit : Bool → Word → Word → β → Prop}
    (g : Rows d p eps K S q cells B u₀ b₀ A L E) (rate : 2 ≤ A)
    (leave : Close d p S q cells exit) :
    let n := m+1
    ∃ i t z x k, t ≤ 2*i ∧
      Reached d p n eps K q u₀ b₀ exit A (L n+(i+1)) (E n+(t+1)) z x k := by
  intro n
  obtain ⟨_,_,fee,z,x,k,len,_,logic,real,pre⟩ := g.endpoints
  obtain ⟨i,t,w,le,out,active,inside⟩ := leave z x k _ len real
  refine ⟨i,t,z,x,k,le,len,?_,?_,?_,by omega,?_⟩
  · rw [Nat.add_comm (L n),Function.iterate_add_apply,logic]
    exact clear_run w z x k
  · rw [Nat.add_comm (E n),Function.iterate_add_apply,Function.iterate_succ_apply]
    exact out
  · intro j hj
    by_cases h : j < E n
    · exact (pre _ h).1
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [Nat.add_comm (E n),Function.iterate_add_apply]
    cases r with
    | zero => exact active
    | succ r =>
      rw [Function.iterate_succ_apply]
      exact inside r (by omega)
  · have pay := Nat.mul_le_mul_right (i+1) rate
    change E n ≤ A * L n at fee
    rw [Nat.mul_add A (L n)]
    omega

end
end Coconut.F3RowChain

namespace Coconut.F3RowChain
open F3CoefficientRun
open ExecutedPrice.RealClock
open ProductCell (Word)
open Inlet (Tape)
open ComputedMomentAccumulator (Records)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open ExecutedPrice
open F3CoefficientRun ReferenceLoaderCost ComputedMomentAccumulator
open D3MomentRecordTape (widthCoeff terminal)
open D3MomentRecordTape.Configured (Bank)
open D3MomentRecordTape.Configured.Routed (perRate)
open ParameterEvaluationPrecision (nodeBits weightBits)
open GeneratedLoaderMomentRecords (records)
open G5SharpLoadTime (Program coefficientMacros logN extra waitCount rootTerms rootBits)
open G5SingleClock (Front preWait capture throughCapture)
open G5FixedPrice (Paid Family)
open G2CaptureResidual (bits)
open DecodePrecisionSchedule (queryBits)
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open AfterTable (atCall)

variable {β : Type} {site : Site β} {exit : Bool → Word → Word → β → Prop}
  {u₀ : FactorLoop.PC} {b₀ : β} {e l' : ℕ} {z z' : Bool} {x count x' count' : Word}

/-- The same logical call, including the fields read by the physical
installation. Neither the release duration nor the trigger is reselected. -/
theorem Reached.agree {p n l A : ℕ} {eps K : ℚ} {q : Tape}
    (run : Reached site p n eps K q u₀ b₀ exit A l e z x count)
    (logical : (drive p eps K)^[l'] (call p eps K (Supply.accFrame p n) u₀ false [] []) =
      ready p n eps K q z' x' count') :
    l=l' ∧ z=z' ∧ x=x' ∧ count=count' := by
  exact Release.ready_unique (p:=p) (eps:=eps) (K:=K)
    (a:=.rows (.rows (Supply.accFrame p n) u₀)) (c:=FactorLoop.constants n q)
    (tape:=Supply.accFrame p n) (marks:=List.replicate (slots p n) false)
    run.logical logical

/-- Price the actual timestamp τ(1+i)+e. It is not an independent input.
The same release as the CALL proof supplies the strict unused suffix. -/
theorem Reached.front {m p F G a A B i t raw j₀ d l u b k : ℕ}
    {P : Program} {h : Family} {eps K : ℚ} {τ : ℕ → ℕ}
    {bank : Bank} {q : Inlet.Tape} {ts : List ℕ}
    (r : Fin (m+1)) (base : MomentTiming) (w : ℕ → ℕ)
    (seg : Resident.Segment p eps K (m+1) bank q ts)
    (he : 0<eps) (hk : 0<K) (hp : 0<p)
    (paid : Paid P p F (G5FixedPrice.allowance h p G))
    (stepCap : max A B ≤ 2^(a * bits p G))
    (room : max (reserve eps K a) (a+9) ≤ h.b)
    (cut : τ 0=j₀+d) (fee : d ≤ B*(1+ts.sum)) (marks : Marks τ (1+i) A)
    (run : Reached site p (m+1) eps K q u₀ b₀ exit A l e z x count)
    (logical : (drive p eps K)^[l']
        (call p eps K (Supply.accFrame p (m+1)) u₀ false [] []) =
      ready p (m+1) eps K q z' x' count') :
    let jCut := τ (1+i)+e
    let n := m+1
    let R := records p eps K m
    let tail := t+padTicks (slots p n) raw
    let v := (jCut-τ (1+i))+u+1
    let c := AfterTable.timed (atCall base p n b k) d τ w v
    let out := jCut+u
    let reset := out+1+2+b+1+k+1
    ReferenceLoaderCost.elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w)=i →
    (∀ unit : ℕ, 512*(Supply.envelope p n (R.nodeBits+1)+1)^2 ≤ unit →
      i+tail ≤ macros R r * unit) →
    l'+u<tail →
    exit z' x' count' (site.next^[e] b₀) ∧
    (∀ j < e, site.safe (site.next^[j] b₀)) ∧
    τ (1+i) < jCut ∧ jCut ≤ τ (1+i)+A*l' ∧
    (b ≤ 12*(r.val+(3+Nat.clog 2 n)+queryBits p n+1)^2 →
    k+2 ≤ rootTerms p n*(rootBits p n+1)*(20*(n+2)) →
    Front P p R.nodeBits R.nodes R.weightNumerators R.weightBits r c ∧
    j₀+preWait R.nodeBits R.nodes c=reset ∧
    capture p R.nodeBits R.nodes j₀ c=reset+(waitCount p n+1) ∧
    n+2+j₀+throughCapture R.nodeBits R.nodes c=n+2+(reset+(waitCount p n+1))+1 ∧
    j₀+load n R c=out+1 ∧ c.roundCounter=0 ∧
    c.syntheticAndRound=v ∧ 0<v ∧ v ≤ A*tail ∧
    0<c.productInit ∧ c.productInit ≤ A ∧ τ 1=τ 0+c.productInit ∧
    (∀ j < updates R, let start := 1+offsetOf w j
      start+w j ≤ 1+i ∧ τ (start+w j)=τ start+c.tableWrite j ∧
      w j ≤ c.tableWrite j ∧ c.tableWrite j ≤ A*w j)) := by
  intro jCut n R tail v c out reset time native endCharge
  obtain ⟨rfl,rfl,rfl,rfl⟩ := run.agree logical
  have lt : τ (1+i) < jCut := Nat.lt_add_of_pos_right run.elapsed.1
  have limit : jCut ≤ τ (1+i)+A*l := Nat.add_le_add_left run.elapsed.2 _
  exact ⟨run.result,run.earlier,lt,limit,
    fun word pulses => AfterTable.from_packed (i:=i) (t:=t) (raw:=raw) (u:=u) (b:=b) (k:=k)
      r base w seg he hk hp paid stepCap room cut fee marks lt.le limit time native
        endCharge word pulses⟩

end
end Coconut.F3RowChain

namespace Coconut.F3RowChain
open F3CoefficientRun
open ExecutedPrice.RealClock
open ProductCell (Word)
open Inlet (Tape)
open ComputedMomentAccumulator (Records)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {β : Type} {d : Site β} {p n A l e : ℕ} {eps K : ℚ}
    {q : Tape} {u₀ : FactorLoop.PC} {b₀ : β} {exit : Bool → Word → Word → β → Prop}
    {z : Bool} {x k : Word}

/-- Direct elimination rule for the existential cut of from_packed.
The arbitrary predicate contains its real continuation, including its
remaining tape, routing and clock hypotheses. -/
theorem Reached.bind {time pad : ℕ}
    (g : Reached d p n eps K q u₀ b₀ exit A l e z x k)
    (resume : Bool → Word → Word → ℕ → Prop)
    (install : ∃ i sign bits count u,
      (drive p eps K)^[i] (call p eps K (Supply.accFrame p n) u₀ false [] []) =
        ready p n eps K q sign bits count ∧
      0 < u ∧ i+u < time+pad ∧ resume sign bits count u) :
    ∃ u, 0 < u ∧ l+u < time+pad ∧ resume z x k u ∧
      exit z x k (d.next^[e] b₀) ∧ e+u+1 ≤ A*(time+pad) := by
  obtain ⟨i,b,v,c,u,logical,pos,cost,next⟩ := install
  obtain ⟨rfl,rfl,rfl,rfl⟩ := g.agree logical
  have ha : 1 ≤ A := by
    by_contra! h
    have zero : A=0 := by omega
    have hi := g.elapsed.2
    rw [zero,zero_mul] at hi
    exact (not_lt_of_ge hi) g.elapsed.1
  exact ⟨u,pos,cost,next,g.result,AfterTable.tail_bound cost g.elapsed.2 ha⟩

/-- Direct reading of the irrevocable time cut from the same delivery,
before the signed release program. -/
theorem Reached.delivered {time pad : ℕ} {neg : Bool} {raw word : Word}
    (g : Reached d p n eps K q u₀ b₀ exit A l e z x k)
    (h : Delivered (Resident.fetch p eps K) (.rows (.rows (Supply.accFrame p n) u₀))
      (.rows (Supply.final p n q)) (List.replicate (slots p n) false) time pad neg raw word) :
    ∃ i, l+1+i=time ∧ finishStep^[i] (.drop z x k) = .ready neg raw ∧
      k.length=2*n ∧ e ≤ A*l ∧ exit z x k (d.next^[e] b₀) := by
  obtain ⟨_,_,_,_,i,hit,fee,finish⟩ := Release.pre_call
    (c:=FactorLoop.constants n q) (acc:=Supply.accFrame p n) h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := g.agree hit
  exact ⟨i,fee,finish,g.length,g.elapsed.2,g.result⟩

/-- Shift both endpoints to the table writer's last cut. No fee is
charged by the translation, even when the origin is not zero. -/
theorem Reached.shift {τ : ℕ → ℕ} {i : ℕ} {start : β}
    (g : Reached d p n eps K q u₀ b₀ exit A l e z x k)
    (last : d.next^[τ (1+i)] start = b₀) :
    let jCut := τ (1+i)+e
    τ (1+i) < jCut ∧ jCut ≤ τ (1+i)+A*l ∧
    exit z x k (d.next^[jCut] start) ∧
    ∀ j, τ (1+i) ≤ j → j < jCut → d.safe (d.next^[j] start) := by
  intro jCut
  have go (a : ℕ) : d.next^[τ (1+i)+a] start = d.next^[a] b₀ := by
    rw [Nat.add_comm,Function.iterate_add_apply,last]
  refine ⟨Nat.lt_add_of_pos_right g.elapsed.1,Nat.add_le_add_left g.elapsed.2 _,?_,?_⟩
  · unfold jCut
    rw [go]
    exact g.result
  · intro j lo hi
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [go]
    exact g.earlier a (by unfold jCut at hi; omega)

theorem marks_of_table {τ : ℕ → ℕ} {i : ℕ} (h : Marks τ i 16) (rate : 16 ≤ A) :
    Marks τ i A := by
  constructor
  intro j hj
  obtain ⟨lower,upper⟩ := h.step j hj
  exact ⟨lower,upper.trans (Nat.add_le_add_left rate _)⟩

/-- The table writer started at absolute time origin, e.g. the end of
the D.3 execution. Its local path starts at c, not at position zero of
the full feedback computation. Use only the already paid terminal cut. -/
theorem Reached.append {τ : ℕ → ℕ} {i origin span : ℕ} {c : β}
    (g : Reached d p n eps K q u₀ b₀ exit A l e z x k)
    (atEnd : τ (1+i)=origin+span)
    (arrive : d.next^[span] c=b₀)
    (live : ∀ j < span, d.safe (d.next^[j] c)) :
    let jCut := τ (1+i)+e
    jCut=origin+(span+e) ∧ jCut-origin=span+e ∧
    exit z x k (d.next^[jCut-origin] c) ∧
    (∀ j < jCut-origin, d.safe (d.next^[j] c)) ∧
    jCut-τ (1+i)=e ∧ jCut-τ (1+i) ≤ A*l := by
  intro jCut
  have sub : jCut-origin=span+e := by unfold jCut; omega
  have add (i : ℕ) : d.next^[span+i] c = d.next^[i] b₀ := by
    rw [Nat.add_comm,Function.iterate_add_apply,arrive]
  refine ⟨by unfold jCut; omega, sub, ?_, ?_, Nat.add_sub_cancel_left _ _, ?_⟩
  · rw [sub,add]
    exact g.result
  · intro j hj
    by_cases low : j < span
    · exact live _ low
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt low)
    rw [add]
    exact g.earlier _ (by omega)
  · unfold jCut
    rw [Nat.add_sub_cancel_left]
    exact g.elapsed.2

end
end Coconut.F3RowChain
